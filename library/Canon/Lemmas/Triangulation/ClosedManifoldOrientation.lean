import Canon.Lemmas.LatticeConjectures.CraneYetter.TopFaces
import Canon.Lemmas.Links2.FundamentalChain
import Canon.Lemmas.SpineCalculus.OrientationModel
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.TopManifold.RelativeFundamentalClassInterval
import Canon.Lemmas.Triangulation.SimplicialSingularIso

/-!
# Orientations of a triangulated closed manifold

An orientation of a triangulation gives a sign to every top simplex, such that the signed sum of
the top simplices is a cycle.  For a closed topological manifold, and any triangulation of it, these
signs are an orientation of the manifold.  Their cycle represents a generator of the local homology
at the inner points of the top simplices, hence everywhere.  Conversely a simplicial cycle that
represents the fundamental class has the coefficients `1` and `-1`.

## Main results

* `TriangulationB.Orientation.exists_equiv_rOrientation`: the orientations of the triangulation are
  those of the manifold.
* `TriangulationB.exists_orientation_sign_eq_iff`: the two top simplices on a facet induce opposite
  signs on it.
-/

open AlgebraicTopology Module Set Topology TopManifold
open scoped Manifold

namespace TriangulationB

variable {d n : ℕ} {X : Type} [TopologicalSpace X] {T : TriangulationB X}

/-- Near a point of a chart, a chain whose boundary misses a small neighbourhood is zero in the
local homology at all of its points or at none, and a generator at all of them or at none. -/
theorem exists_nhds_relChainClass_of_mem_source [T2Space X] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (e : OpenPartialHomeomorph X E) {x : X}
    (he : x ∈ e.source) {W : Set X} (hW : W ∈ 𝓝 x) (n : ℕ) :
    ∃ N ∈ 𝓝 x, N ⊆ W ∧ ∀ z : singularChain X n,
      singularChainBoundary X n z ∈ singularChainsIn X Nᶜ (n - 1) → ∀ y ∈ N, ∀ y' ∈ N,
        (relChainClass {y}ᶜ n z = 0 → relChainClass {y'}ᶜ n z = 0) ∧
        (Submodule.span ℤ {relChainClass {y}ᶜ n z} = ⊤ →
          Submodule.span ℤ {relChainClass {y'}ᶜ n z} = ⊤) := by
  obtain ⟨N, hN, hNW, hiso⟩ :=
    homologyAlong.exists_mem_nhds_subset_isIso_restrict (R := ℤ) e he hW
  refine ⟨N, hN, hNW, fun z hz y hy y' hy' => ?_⟩
  have hb : ∀ y (hy : y ∈ N), Function.Bijective
      (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) n).hom := fun y hy =>
    have := hiso y hy n
    CategoryTheory.ConcreteCategory.bijective_of_isIso
      (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) n)
  rw [← restrict_relChainClass (singleton_subset_iff.2 hy) hz,
    ← restrict_relChainClass (singleton_subset_iff.2 hy') hz]
  constructor
  · intro h
    rw [(hb y hy).1 (h.trans (map_zero _).symm), map_zero]
  · exact fun h => (span_singleton_apply_eq_top_iff _ (hb y' hy') _).2
      ((span_singleton_apply_eq_top_iff _ (hb y hy) _).1 h)

/-- The same near every point of a closed manifold. -/
private theorem exists_nhds_relChainClass (hX : IsClosedManifold n X) {x : X} {W : Set X}
    (hW : W ∈ 𝓝 x) :
    ∃ N ∈ 𝓝 x, N ⊆ W ∧ ∀ z : singularChain X n,
      singularChainBoundary X n z ∈ singularChainsIn X Nᶜ (n - 1) → ∀ y ∈ N, ∀ y' ∈ N,
        (relChainClass {y}ᶜ n z = 0 → relChainClass {y'}ᶜ n z = 0) ∧
        (Submodule.span ℤ {relChainClass {y}ᶜ n z} = ⊤ →
          Submodule.span ℤ {relChainClass {y'}ᶜ n z} = ⊤) := by
  have := hX.t2Space
  obtain ⟨e, he⟩ := hX.exists_chart x
  exact exists_nhds_relChainClass_of_mem_source e he hW n

/-- The boundary of a simplex misses its inner points. -/
private theorem singularChainBoundary_single_mem (s : T.Simplex (d + 1))
    {b : stdSimplex ℝ (Fin (d + 2))} (hb : ∀ i, b i ≠ 0) (c : ℤ) :
    singularChainBoundary X (d + 1) (Finsupp.single s.toSSet c) ∈
      singularChainsIn X {s.toSingular b}ᶜ d := by
  rw [singularChainBoundary_single_eq_sum_single]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Simplex.toSSet_δ]
  refine single_mem_singularChainsIn_of_forall_mem _ (fun y hy => ?_) _
  rw [Simplex.toMap_toSSet, mem_singleton_iff, ← s.toSingular_map_succAbove] at hy
  exact s.toSingular_stdFace_ne hb i y hy

/-- The local class of a top simplex with a coefficient is that multiple of its class. -/
theorem relChainClass_single (s : T.Simplex (d + 1))
    {b : stdSimplex ℝ (Fin (d + 2))} (hb : ∀ i, b i ≠ 0) (c : ℤ) :
    relChainClass {s.toSingular b}ᶜ (d + 1) (Finsupp.single s.toSSet c) =
      c • relativeHomology.ofSimplex ℤ univ {s.toSingular b}ᶜ (subset_univ _) (d + 1)
        s.toSingular := by
  rw [SpineCalculus.ofSimplex_univ_eq_relChainClass]
  have h := relChainClass_zsmul (n := d + 1) (singularChainBoundary_single_mem s hb 1) c
  rw [Finsupp.smul_single, smul_eq_mul, mul_one] at h
  exact h

/-- In a triangulated closed manifold the top simplices are maximal, their inner points are dense,
and every facet lies on one of them. -/
private theorem exists_top_simplex (hX : IsClosedManifold (d + 1) X) :
    (∀ s : T.Simplex (d + 1), ∀ t ∈ T.complex.faces, s.1 ⊆ t → t = s.1) ∧
    (∀ {x : X} {U : Set X}, U ∈ 𝓝 x → ∃ (s : T.Simplex (d + 1)) (b : stdSimplex ℝ (Fin (d + 2))),
      (∀ i, b i ≠ 0) ∧ s.toSingular b ∈ U) ∧
    ∀ t : T.Simplex d, ∃ s : T.Simplex (d + 1), t.1 ⊆ s.1 := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X :=
    { atlas := univ
      chartAt := fun x => (hX.exists_chart x).choose
      mem_chart_source := fun x => (hX.exists_chart x).choose_spec
      chart_mem_atlas := fun _ => mem_univ _ }
  refine ⟨?_, ?_, LatticeConjectures.exists_top_superset (I := 𝓡 (d + 1)) T
    finrank_euclideanSpace_fin⟩
  · intro s t ht hst
    have hc : 0 < t.card := Finset.card_pos.2 (T.nonempty_of_mem t ht)
    have h := Simplex.le_finrank (𝓡 (d + 1)) (T := T) (d := t.card - 1)
      ⟨t, ht, (Nat.sub_add_cancel hc).symm⟩
    rw [finrank_euclideanSpace_fin] at h
    exact (Finset.eq_of_subset_of_card_le hst (by rw [s.2.2]; omega)).symm
  · intro x U hU
    have h := exists_simplex_toSingular_mem (I := 𝓡 (d + 1)) T
      (BoundarylessManifold.isInteriorPoint (x := x)) hU
    rw [finrank_euclideanSpace_fin] at h
    obtain ⟨s, b, hb, h⟩ := h
    exact ⟨s, b, fun i => (hb i).ne', h⟩

/-- At an inner point of a simplex a chain of top simplices whose boundary misses the point has the
class of that simplex with its coefficient. -/
theorem relChainClass_sum_single_of_mem {a : T.Simplex (d + 1) → ℤ} (s : T.Simplex (d + 1))
    {b : stdSimplex ℝ (Fin (d + 2))} (hb : ∀ i, b i ≠ 0)
    (ha : singularChainBoundary X (d + 1) (∑ r, Finsupp.single r.toSSet (a r)) ∈
      singularChainsIn X {s.toSingular b}ᶜ d) :
    relChainClass {s.toSingular b}ᶜ (d + 1) (∑ r, Finsupp.single r.toSSet (a r)) =
      relChainClass {s.toSingular b}ᶜ (d + 1) (Finsupp.single s.toSSet (a s)) := by
  classical
  refine relChainClass_eq_of_homologousRel (n := d + 1) ha
    ⟨0, -∑ r ∈ Finset.univ.erase s, Finsupp.single r.toSSet (a r),
      Submodule.neg_mem _ (Submodule.sum_mem _ fun r hr => ?_), ?_⟩
  · refine single_mem_singularChainsIn_of_forall_mem _ (fun y hy => ?_) _
    rw [Simplex.toMap_toSSet] at hy
    exact (Finset.mem_erase.1 hr).1 (Simplex.eq_of_toSingular_eq hb hy)
  · rw [map_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
    abel

/-- At an inner point of a simplex a cycle of top simplices has the class of that simplex with its
coefficient. -/
private theorem relChainClass_sum_single {a : T.Simplex (d + 1) → ℤ}
    (ha : singularChainBoundary X (d + 1) (∑ r, Finsupp.single r.toSSet (a r)) = 0)
    (s : T.Simplex (d + 1)) {b : stdSimplex ℝ (Fin (d + 2))} (hb : ∀ i, b i ≠ 0) :
    relChainClass {s.toSingular b}ᶜ (d + 1) (∑ r, Finsupp.single r.toSSet (a r)) =
      relChainClass {s.toSingular b}ᶜ (d + 1) (Finsupp.single s.toSSet (a s)) :=
  relChainClass_sum_single_of_mem s hb (ha ▸ Submodule.zero_mem _)

/-- A multiple of a free generator generates exactly if the factor is a unit. -/
theorem span_smul_eq_top_iff {H : ModuleCat.{0} ℤ} {g : H} {a : ℤ}
    (h : Function.Bijective fun r : ℤ => r • g) : Submodule.span ℤ {a • g} = ⊤ ↔ IsUnit a := by
  constructor
  · intro ha
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (ha ▸ Submodule.mem_top : g ∈ _)
    have h1 : a * r = 1 := h.1 (((mul_zsmul' g a r).trans
      ((int_smul_eq_zsmul H.isModule r (a • g)).symm.trans hr)).trans (one_zsmul g).symm)
    exact IsUnit.of_mul_eq_one r h1
  · exact fun ha => (congrArg (fun y => Submodule.span ℤ {y})
      (int_smul_eq_zsmul H.isModule a g).symm).trans ((Submodule.span_singleton_smul_eq ha g).trans
        ((Submodule.span_singleton_eq_top_iff ℤ g).2 fun x => (h.2 x).imp fun r hr =>
          (int_smul_eq_zsmul H.isModule r g).trans hr))

/-- The cycle of an orientation generates the local homology at every point. -/
private theorem span_relChainClass (hX : IsClosedManifold (d + 1) X) (oT : T.Orientation (d + 1))
    (x : X) : Submodule.span ℤ {relChainClass {x}ᶜ (d + 1) oT.singularChain} = ⊤ := by
  set G : Set X := {x | Submodule.span ℤ {relChainClass {x}ᶜ (d + 1) oT.singularChain} = ⊤}
  have hnear : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ y' ∈ N, y ∈ G → y' ∈ G := fun x => by
    obtain ⟨N, hN, -, h⟩ := exists_nhds_relChainClass hX (Filter.univ_mem : univ ∈ 𝓝 x)
    exact ⟨N, hN, fun y hy y' hy' => (h _
      (oT.singularChainBoundary_singularChain ▸ Submodule.zero_mem _) y hy y' hy').2⟩
  have hG : IsClopen G := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_),
      isOpen_iff_mem_nhds.2 fun x hx => ?_⟩ <;> obtain ⟨N, hN, h⟩ := hnear x
    · exact Filter.mem_of_superset hN fun y hy hyG => hx (h y hy x (mem_of_mem_nhds hN) hyG)
    · exact Filter.mem_of_superset hN fun y hy => h x (mem_of_mem_nhds hN) y hy hx
  by_contra hx
  obtain ⟨s, b, -, hb⟩ := (exists_top_simplex (T := T) hX).2.1 (hG.compl.isOpen.mem_nhds hx)
  obtain ⟨b₀, hb₀, hgen⟩ := Simplex.exists_bijective_smul_ofSimplex.{0} d
  have hconn : PreconnectedSpace (stdSimplex ℝ (Fin (d + 2))) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (d + 2))).isPreconnected
  have h := (isPreconnected_univ (α := stdSimplex ℝ (Fin (d + 2)))).subset_isClopen
    (hG.preimage s.toSingular.continuous) ⟨b₀, trivial, ?_⟩ (mem_univ b)
  · exact hb h
  · show Submodule.span ℤ {_} = ⊤
    rw [Orientation.singularChain, relChainClass_sum_single
      oT.singularChainBoundary_singularChain s hb₀, relChainClass_single s hb₀]
    exact (span_smul_eq_top_iff (hgen T s ((exists_top_simplex hX).1 s))).2 (oT.sign s).isUnit

/-- Signs are an orientation exactly if they cancel on the simplices of codimension one. -/
private theorem exists_sign_eq_iff_sum (ε : T.Simplex (d + 1) → ℤˣ) [DecidableEq (T.Simplex d)] :
    (∃ oT : T.Orientation (d + 1), oT.sign = ε) ↔ ∀ t : T.Simplex d,
      ∑ s : T.Simplex (d + 1), ∑ i : Fin (d + 2),
        (if s.face i = t then (-1) ^ (i : ℕ) * ((ε s : ℤˣ) : ℤ) else 0) = 0 := by
  have key : ∀ t : T.Simplex d, ∑ s : T.Simplex (d + 1), ∑ i : Fin (d + 2),
      (if s.face i = t then (-1) ^ (i : ℕ) * ((ε s : ℤˣ) : ℤ) else 0) =
      ∑ᶠ s : T.Simplex (d + 1), ∑ i : Fin (d + 2),
        (if s.1.erase (s.vertex i) = t.1 then (-1) ^ (i : ℕ) * ((ε s : ℤˣ) : ℤ) else 0) :=
    fun t => by
      rw [finsum_eq_sum_of_fintype]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
        if_congr (by rw [Subtype.ext_iff]; rfl) rfl rfl
  constructor
  · rintro ⟨oT, rfl⟩ t
    exact (key t).trans (oT.boundary_eq_zero t.1 t.2.1)
  · refine fun h => ⟨⟨ε, fun t ht => ?_⟩, rfl⟩
    by_cases htc : t.card = d + 1
    · exact (key ⟨t, ht, htc⟩).symm.trans (h ⟨t, ht, htc⟩)
    · rw [finsum_eq_sum_of_fintype]
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun i _ => if_neg fun h => htc ?_
      rw [← h, Finset.card_erase_of_mem
        (show s.vertex i ∈ s.1 from Finset.orderEmbOfFin_mem _ _ i), s.2.2]
      rfl

/-- An orientation of the manifold is represented by the cycle of an orientation. -/
private theorem exists_orientation_singularChain (hX : IsClosedManifold (d + 1) X)
    (T : TriangulationB X) (μ : ROrientation ℤ (d + 1) X) :
    ∃ oT : T.Orientation (d + 1), ∀ x,
      relChainClass {x}ᶜ (d + 1) oT.singularChain = (μ.toFun x).val := by
  classical
  have := hX.t2Space
  have := hX.compactSpace
  obtain ⟨z, hz, hzμ⟩ := Published2.FundamentalChain.exists_chain
    ⟨hX.t2Space, hX.exists_isOpen_homeomorph⟩ μ (isCompact_univ (X := X))
  have hz0 : singularBoundarySucc X d z = 0 :=
    eq_zero_of_mem_singularChainsIn_of_disjoint (by simp) hz hz
  obtain ⟨x, c, hx, hxz⟩ := T.isHomologyIso_toSingularChain.surj d z hz0
  have hb : singularChainBoundary X (d + 1) (T.toSingularChain (d + 1) x) = 0 := by
    show singularBoundarySucc X d _ = 0
    rw [← toSingularChain_simplicialBoundary, hx, map_zero]
  have hloc : ∀ y, relChainClass {y}ᶜ (d + 1) (T.toSingularChain (d + 1) x) =
      (μ.toFun y).val := by
    intro y
    rw [← hzμ y (mem_univ y)]
    refine relChainClass_eq_of_homologousRel (n := d + 1) (hb ▸ Submodule.zero_mem _)
      ⟨c, 0, Submodule.zero_mem _, ?_⟩
    rw [hxz]
    simp [singularBoundarySucc]
  have hchain : T.toSingularChain (d + 1) x =
      ∑ s : T.Simplex (d + 1), Finsupp.single s.toSSet (x s) :=
    (Finsupp.sum_fintype _ _ fun _ => Finsupp.single_zero _)
  have hunit : ∀ s, IsUnit (x s) := by
    intro s
    obtain ⟨b₀, hb₀, hgen⟩ := Simplex.exists_bijective_smul_ofSimplex.{0} d
    rw [← span_smul_eq_top_iff (hgen T s ((exists_top_simplex hX).1 s)),
      ← relChainClass_single s hb₀, ← relChainClass_sum_single (hchain ▸ hb) s hb₀, ← hchain, hloc]
    exact (μ.toFun (s.toSingular b₀)).span_eq_top
  obtain ⟨oT, hoT⟩ := (exists_sign_eq_iff_sum fun s => (hunit s).unit).2 fun t => by
    have h := DFunLike.congr_fun hx t
    simp only [simplicialBoundary, linearCombination_eq_sum, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply,
      Finsupp.coe_zero, Pi.zero_apply] at h
    refine (Finset.sum_congr rfl fun s _ => ?_).trans h
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [IsUnit.unit_spec]
    split_ifs <;> ring
  refine ⟨oT, fun y => (congrArg (relChainClass {y}ᶜ (d + 1)) ?_).trans (hloc y)⟩
  rw [hchain, Orientation.singularChain]
  simp [hoT]

/-- **Orientations of a triangulated closed manifold.**  Let `T` be a triangulation of a closed
topological manifold `X` of dimension `d + 1`.  The orientations of `T` correspond one to one to the
orientations of `X`, which choose a generator of `H_(d+1)(X, X ∖ x; ℤ)` at every point `x`: inside
a top simplex `Δ` the generator is the class of `sign Δ • Δ`. -/
theorem Orientation.exists_equiv_rOrientation (hX : IsClosedManifold (d + 1) X)
    (T : TriangulationB X) :
    ∃ e : T.Orientation (d + 1) ≃ ROrientation ℤ (d + 1) X,
      ∀ (oT : T.Orientation (d + 1)) (s : T.Simplex (d + 1)) (b : stdSimplex ℝ (Fin (d + 2))),
        (∀ i, b i ≠ 0) → ((e oT).toFun (s.toSingular b)).val =
          relChainClass {s.toSingular b}ᶜ (d + 1)
            (Finsupp.single s.toSSet ((oT.sign s : ℤˣ) : ℤ)) := by
  let F : T.Orientation (d + 1) → ROrientation ℤ (d + 1) X := fun oT =>
    have h : ∀ y, (homologyAlong.restrict ℤ (singleton_subset_iff.2 (mem_univ y)) (d + 1)).hom
        (relChainClass univᶜ (d + 1) oT.singularChain) =
          relChainClass {y}ᶜ (d + 1) oT.singularChain := fun y =>
      restrict_relChainClass (n := d + 1) _
        (oT.singularChainBoundary_singularChain ▸ Submodule.zero_mem _)
    { toFun := fun x => ⟨relChainClass {x}ᶜ (d + 1) oT.singularChain, span_relChainClass hX oT x⟩
      locally_consistent := fun x => ⟨univ, isOpen_univ, mem_univ x,
        relChainClass univᶜ (d + 1) oT.singularChain,
        fun y _ => h y ▸ span_relChainClass hX oT y, fun y _ => h y⟩ }
  have hF : ∀ (oT : T.Orientation (d + 1)) (s : T.Simplex (d + 1))
      (b : stdSimplex ℝ (Fin (d + 2))), (∀ i, b i ≠ 0) → ((F oT).toFun (s.toSingular b)).val =
        relChainClass {s.toSingular b}ᶜ (d + 1)
          (Finsupp.single s.toSSet ((oT.sign s : ℤˣ) : ℤ)) := fun oT s b hb =>
    relChainClass_sum_single oT.singularChainBoundary_singularChain s hb
  refine ⟨Equiv.ofBijective F ⟨fun oT oT' h => ?_, fun μ => ?_⟩, hF⟩
  · obtain ⟨b₀, hb₀, hgen⟩ := Simplex.exists_bijective_smul_ofSimplex.{0} d
    have hs : oT.sign = oT'.sign := funext fun s => Units.ext <| by
      refine (hgen T s ((exists_top_simplex hX).1 s)).1 ?_
      show _ • _ = _ • _
      rw [← relChainClass_single s hb₀, ← relChainClass_single s hb₀, ← hF oT s b₀ hb₀, h,
        hF oT' s b₀ hb₀]
    cases oT
    cases oT'
    cases hs
    rfl
  · obtain ⟨oT, h⟩ := exists_orientation_singularChain hX T μ
    refine ⟨oT, ?_⟩
    have h' : (F oT).toFun = μ.toFun := funext fun x => by
      have h := h x
      revert h
      cases h' : μ.toFun x
      rintro rfl
      rfl
    revert h'
    cases μ
    cases F oT
    rintro rfl
    rfl

/-- Two top simplices that cancel on a facet leave no room for a third one. -/
private theorem false_of_three_cofaces (hX : IsClosedManifold (d + 1) X)
    {oT : T.Orientation (d + 1)} {t : T.Simplex d} {s₁ s₂ r : T.Simplex (d + 1)}
    (h12 : s₁ ≠ s₂) (h1 : r ≠ s₁) (h2 : r ≠ s₂)
    {i₁ i₂ i₃ : Fin (d + 2)} (hi₁ : s₁.face i₁ = t) (hi₂ : s₂.face i₂ = t) (hi₃ : r.face i₃ = t)
    (hε : (-1) ^ (i₂ : ℕ) * oT.sign s₂ = -((-1) ^ (i₁ : ℕ) * oT.sign s₁)) : False := by
  classical
  have := hX.t2Space
  have hb₀ : ∀ i, (stdSimplex.barycenter : stdSimplex ℝ (Fin (d + 1))) i ≠ 0 := fun i =>
    inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  -- the other `d`-simplices form a closed set that misses the barycentre of `t`
  let K : Set X := ⋃ t' ∈ (Finset.univ.erase t : Finset (T.Simplex d)), Set.range t'.toSingular
  have hK : IsClosed K := Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun t' _ =>
    (isCompact_range t'.toSingular.continuous).isClosed
  have hxK : t.toSingular stdSimplex.barycenter ∉ K := by
    intro hx
    obtain ⟨t', ht', y, hy⟩ := Set.mem_iUnion₂.1 hx
    exact (Finset.mem_erase.1 ht').1 (Simplex.eq_of_toSingular_eq hb₀ hy)
  obtain ⟨N, hN, hNK, hprop⟩ := exists_nhds_relChainClass hX (hK.isOpen_compl.mem_nhds hxK)
  -- points of the neighbourhood inside `s₁` and inside `r`
  obtain ⟨b₁, hb₁, hy₁⟩ := s₁.exists_toSingular_mem_of_face i₁ stdSimplex.barycenter
    (by rw [hi₁]; exact hN)
  obtain ⟨b₃, hb₃, hy₃⟩ := r.exists_toSingular_mem_of_face i₃ stdSimplex.barycenter
    (by rw [hi₃]; exact hN)
  have hface : ∀ (s : T.Simplex (d + 1)) (i : Fin (d + 2)) (a : ℤ), s.face i ≠ t →
      Finsupp.single (s.face i).toSSet a ∈ singularChainsIn X Nᶜ d := by
    intro s i a hne
    refine single_mem_singularChainsIn_of_forall_mem _ (fun y hy => ?_) _
    rw [Simplex.toMap_toSSet] at hy
    exact hNK hy (Set.mem_iUnion₂.2
      ⟨s.face i, Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩, y, rfl⟩)
  have hbd : ∀ (s : T.Simplex (d + 1)) (a : ℤ),
      singularChainBoundary X (d + 1) (Finsupp.single s.toSSet a) =
        ∑ i : Fin (d + 2), Finsupp.single (s.face i).toSSet ((-1) ^ (i : ℕ) * a) := by
    intro s a
    rw [singularChainBoundary_single_eq_sum_single]
    exact Finset.sum_congr rfl fun i _ => by rw [Simplex.toSSet_δ]
  -- the face cancels in the boundary of the sum of the first two simplices
  set c : singularChain X (d + 1) := Finsupp.single s₁.toSSet ((oT.sign s₁ : ℤˣ) : ℤ) +
    Finsupp.single s₂.toSSet ((oT.sign s₂ : ℤˣ) : ℤ) with hcdef
  have hc : singularChainBoundary X (d + 1) c ∈ singularChainsIn X Nᶜ d := by
    have he : (-1 : ℤ) ^ (i₁ : ℕ) * ((oT.sign s₁ : ℤˣ) : ℤ) +
        (-1) ^ (i₂ : ℕ) * ((oT.sign s₂ : ℤˣ) : ℤ) = 0 := by
      have h := congrArg (Units.val : ℤˣ → ℤ) hε
      push_cast at h
      linarith
    rw [hcdef, map_add, hbd, hbd, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
      ← Finset.add_sum_erase Finset.univ
        (fun i => Finsupp.single (s₂.face i).toSSet ((-1) ^ (i : ℕ) * ((oT.sign s₂ : ℤˣ) : ℤ)))
        (Finset.mem_univ i₂),
      hi₁, hi₂, add_add_add_comm, ← Finsupp.single_add, he, Finsupp.single_zero, zero_add]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i hi => hface s₁ i _ fun e => ?_)
      (Submodule.sum_mem _ fun i hi => hface s₂ i _ fun e => ?_)
    · exact (Finset.mem_erase.1 hi).1 (s₁.face_injective (e.trans hi₁.symm))
    · exact (Finset.mem_erase.1 hi).1 (s₂.face_injective (e.trans hi₂.symm))
  have hmem : ∀ {s s' : T.Simplex (d + 1)} {b : stdSimplex ℝ (Fin (d + 2))} (a : ℤ),
      (∀ i, b i ≠ 0) → s ≠ s' → Finsupp.single s'.toSSet a ∈
        singularChainsIn X {s.toSingular b}ᶜ (d + 1) := fun {s s' b} a hb hne => by
    refine single_mem_singularChainsIn_of_forall_mem _ (fun y hy => ?_) _
    rw [Simplex.toMap_toSSet] at hy
    exact hne (Simplex.eq_of_toSingular_eq hb hy).symm
  -- the sum misses the point inside `r`, so its class inside `s₁` is zero
  have h0 := (hprop c hc _ hy₃ _ hy₁).1
    (Published2.FundamentalChain.relChainClass_eq_zero_of_mem
      (Submodule.add_mem _ (hmem _ hb₃ h1) (hmem _ hb₃ h2)))
  -- it is the class of the chain of the orientation, a generator
  have hc₁ : relChainClass {s₁.toSingular b₁}ᶜ (d + 1) c =
      relChainClass {s₁.toSingular b₁}ᶜ (d + 1) oT.singularChain := by
    refine (relChainClass_eq_of_homologousRel (n := d + 1)
      (singularChainBoundary_single_mem s₁ hb₁ _)
      ⟨0, Finsupp.single s₂.toSSet ((oT.sign s₂ : ℤˣ) : ℤ), hmem _ hb₁ h12, ?_⟩).symm.trans
      (relChainClass_sum_single oT.singularChainBoundary_singularChain s₁ hb₁).symm
    rw [map_zero, hcdef]
    abel
  obtain ⟨e, he⟩ := hX.exists_chart (s₁.toSingular b₁)
  exact LocalOrientation.val_ne_zero e he ⟨_, span_relChainClass hX oT (s₁.toSingular b₁)⟩
    (hc₁.symm.trans h0)

/-- **The two sides of a facet.**  Signs `ε` on the top simplices of a triangulated closed manifold
of dimension `d + 1` are an orientation of the triangulation exactly when every `d`-simplex lies on
two top simplices and no more, which induce opposite signs on it: as the `i`-th face of `Δ` it gets
the sign `(-1) ^ i * ε Δ`. -/
theorem exists_orientation_sign_eq_iff (hX : IsClosedManifold (d + 1) X) (T : TriangulationB X)
    (ε : T.Simplex (d + 1) → ℤˣ) :
    (∃ oT : T.Orientation (d + 1), oT.sign = ε) ↔ ∀ t : T.Simplex d,
      ∃ (s s' : T.Simplex (d + 1)) (i i' : Fin (d + 2)), s ≠ s' ∧
        (∀ r : T.Simplex (d + 1), t.1 ⊆ r.1 ↔ r = s ∨ r = s') ∧
        s.face i = t ∧ (-1) ^ (i : ℕ) * ε s = 1 ∧ s'.face i' = t ∧ (-1) ^ (i' : ℕ) * ε s' = -1 := by
  classical
  constructor
  · rintro ⟨oT, rfl⟩ t
    have hsum := (exists_sign_eq_iff_sum oT.sign).1 ⟨oT, rfl⟩ t
    obtain ⟨s₁, h₁⟩ := (exists_top_simplex (T := T) hX).2.2 t
    obtain ⟨i₁, hi₁⟩ := Simplex.exists_face_eq h₁
    -- a second simplex on the face, with the opposite sign
    obtain ⟨s₂, i₂, hi₂, hε⟩ : ∃ (s₂ : T.Simplex (d + 1)) (i₂ : Fin (d + 2)), s₂.face i₂ = t ∧
        (-1) ^ (i₂ : ℕ) * oT.sign s₂ = -((-1) ^ (i₁ : ℕ) * oT.sign s₁) := by
      by_contra! h
      have h0 : ∑ s : T.Simplex (d + 1), ∑ i : Fin (d + 2), (if s.face i = t then (1 : ℤ) else 0) =
          0 := by
        refine (mul_eq_zero_iff_left ((-1) ^ (i₁ : ℕ) * oT.sign s₁).ne_zero).1 (Eq.trans ?_ hsum)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hi
        · have h' := (Int.units_ne_iff_eq_neg.1 (h s i hi)).trans (neg_neg _)
          rw [mul_one, ← h']
          push_cast
          rfl
        · exact mul_zero _
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by split_ifs <;> simp).1
        ((Finset.sum_eq_zero_iff_of_nonneg fun s _ => Finset.sum_nonneg fun i _ => by
          split_ifs <;> simp).1 h0 s₁ (Finset.mem_univ _)) i₁ (Finset.mem_univ _)
      rw [if_pos hi₁] at h1
      exact one_ne_zero h1
    have hne : s₁ ≠ s₂ := by
      rintro rfl
      rw [s₁.face_injective (hi₂.trans hi₁.symm)] at hε
      exact (Int.units_ne_iff_eq_neg.2 hε) rfl
    have hall : ∀ r : T.Simplex (d + 1), t.1 ⊆ r.1 ↔ r = s₁ ∨ r = s₂ := by
      refine fun r => ⟨fun hr => ?_, ?_⟩
      · by_contra! hr12
        obtain ⟨i₃, hi₃⟩ := Simplex.exists_face_eq hr
        exact false_of_three_cofaces hX hne hr12.1 hr12.2 hi₁ hi₂ hi₃ hε
      · rintro (rfl | rfl)
        exacts [h₁, hi₂ ▸ Finset.erase_subset _ _]
    rcases Int.units_eq_one_or ((-1) ^ (i₁ : ℕ) * oT.sign s₁) with h | h
    · exact ⟨s₁, s₂, i₁, i₂, hne, hall, hi₁, h, hi₂, by rw [hε, h]⟩
    · exact ⟨s₂, s₁, i₂, i₁, hne.symm, fun r => (hall r).trans or_comm, hi₂, by rw [hε, h, neg_neg],
        hi₁, h⟩
  · refine fun h => (exists_sign_eq_iff_sum ε).2 fun t => ?_
    obtain ⟨s, s', i, i', hne, hall, hi, hε, hi', hε'⟩ := h t
    have hf : ∀ (s : T.Simplex (d + 1)) (i : Fin (d + 2)), s.face i = t →
        ∑ i : Fin (d + 2), (if s.face i = t then (-1) ^ (i : ℕ) * ((ε s : ℤˣ) : ℤ) else 0) =
          (((-1) ^ (i : ℕ) * ε s : ℤˣ) : ℤ) := fun s i hi => by
      rw [Finset.sum_eq_single i (fun j _ hj => if_neg fun e => hj (s.face_injective
        (e.trans hi.symm))) fun h => absurd (Finset.mem_univ i) h, if_pos hi]
      push_cast
      rfl
    rw [Finset.sum_eq_add s s' hne (fun r _ hr => Finset.sum_eq_zero fun j _ => if_neg fun e => ?_)
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h),
      hf s i hi, hf s' i' hi', hε, hε']
    · simp
    · exact ((hall r).1 (e ▸ Finset.erase_subset _ _)).elim hr.1 hr.2

end TriangulationB
