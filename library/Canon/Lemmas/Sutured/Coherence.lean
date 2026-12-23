/-
Sutured manifolds by coherently oriented sutures.
-/
import Canon.Lemmas.Links2.AttachingCircles.ClassRank
import Canon.Lemmas.Manifold.BoundaryLocallyConnected
import Canon.Lemmas.NormalSurfaces.TorusFamily.Basic
import Canon.Lemmas.Sutured.AnnulusSense
import Canon.Lemmas.Sutured.BoundaryCoordinate

/-!
# Sutured manifolds by coherent orientations

The structure `Sutured.SuturedManifold` orients the sutures by frames.  In Gabai's definition the
parts `R₊` and `R₋` of the boundary are oriented by their normals, which point out of the manifold
on `R₊` and into it on `R₋`, and every boundary circle of `R₊` and `R₋`, with its orientation as a
boundary, has the class of a suture in the first homology of the annuli and tori.  The two
definitions agree.

## Main results

* `Sutured.exists_suturedManifold_iff`: the structure is Gabai's definition.
* `Sutured.SuturedManifold.hasSense_collar`: the collars have positive sense.
* `Sutured.SuturedManifold.curveClass_eq_suture`: the ends of an annulus are homologous to the
  suture.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology StandardForms.Blanchfield

noncomputable section

namespace Sutured

/-- Maps of a longer annulus avoid the closed sets and the annuli which they avoid on the annulus
itself. -/
theorem exists_pos_disjoint {M : Type*} [TopologicalSpace M] [T2Space M] {n : ℕ}
    {a : Fin n → Circle × ℝ → M} (ha : ∀ i, Continuous (a i)) {T : Set M} (hT : IsClosed T)
    (hd : Pairwise fun i j =>
      Disjoint (a i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) (a j '' {p | p.2 ∈ Icc (-1 : ℝ) 1}))
    (hdT : ∀ i, Disjoint (a i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) T) :
    ∃ b > (0 : ℝ), (∀ i p, |p.2| ≤ 1 + b → a i p ∉ T) ∧
      ∀ i j, i ≠ j → ∀ p q, |p.2| ≤ 1 + b → |q.2| ≤ 1 + b → a i p ≠ a j q := by
  let K : Set (Circle × ℝ) := {p | p.2 ∈ Icc (-1 : ℝ) 1}
  have hK : IsCompact K := by
    rw [show K = univ ×ˢ Icc (-1) 1 by ext; simp [K]]
    exact isCompact_univ.prod isCompact_Icc
  have h1 : ∀ i, ∀ᶠ b in 𝓝 (0 : ℝ), ∀ p ∈ K, a i (p.1, (1 + b) * p.2) ∉ T := fun i =>
    hK.eventually_forall_of_forall_eventually fun p hp => by
      refine ((hT.isOpen_compl.preimage ((ha i).comp (f := fun q : ℝ × Circle × ℝ =>
        (q.2.1, (1 + q.1) * q.2.2)) (by fun_prop))).mem_nhds ?_)
      simpa using disjoint_left.1 (hdT i) (mem_image_of_mem _ hp)
  have h2 : ∀ i j, i ≠ j → ∀ᶠ b in 𝓝 (0 : ℝ), ∀ p ∈ K ×ˢ K,
      a i (p.1.1, (1 + b) * p.1.2) ≠ a j (p.2.1, (1 + b) * p.2.2) := fun i j hij =>
    (hK.prod hK).eventually_forall_of_forall_eventually fun p hp => by
      refine (isOpen_ne_fun ((ha i).comp (f := fun q : ℝ × (Circle × ℝ) × Circle × ℝ =>
        (q.2.1.1, (1 + q.1) * q.2.1.2)) (by fun_prop)) ((ha j).comp
          (f := fun q : ℝ × (Circle × ℝ) × Circle × ℝ =>
            (q.2.2.1, (1 + q.1) * q.2.2.2)) (by fun_prop))).mem_nhds ?_
      have := disjoint_left.1 (hd hij) (mem_image_of_mem _ hp.1)
      simpa using fun h => this ⟨p.2, hp.2, h.symm⟩
  obtain ⟨b, ⟨hb1, hb2⟩, hb⟩ := ((((eventually_all.2 h1).and (eventually_all.2 fun i =>
    eventually_all.2 fun j => eventually_imp_distrib_left.2 (h2 i j))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hb0 : 0 < 1 + b := by linarith [show 0 < b from hb]
  have hsc : ∀ p : Circle × ℝ, |p.2| ≤ 1 + b →
      (p.1, p.2 / (1 + b)) ∈ K ∧ (p.1, (1 + b) * (p.2 / (1 + b))) = p := fun p hp =>
    ⟨abs_le.1 (by rw [abs_div, abs_of_pos hb0]; exact (div_le_one hb0).2 hp),
      Prod.ext rfl (mul_div_cancel₀ _ hb0.ne')⟩
  refine ⟨b, hb, fun i p hp => ?_, fun i j hij p q hp hq => ?_⟩
  · have h := hb1 i _ (hsc p hp).1
    rwa [(hsc p hp).2] at h
  · have h := hb2 i j hij (_, _) ⟨(hsc p hp).1, (hsc q hq).1⟩
    rwa [(hsc p hp).2, (hsc q hq).2] at h

/-- The projection of an annulus to the circle, continued by a constant to a disjoint closed
set. -/
theorem exists_circleMap {M : Type*} [TopologicalSpace M] {a : Circle × ℝ → M} (ha : IsEmbedding a)
    {K : Set (Circle × ℝ)} (hK : IsClosed (a '' K)) {X L : Set M} (hL : IsClosed L)
    (hX : X ⊆ a '' K ∪ L) (hd : Disjoint (a '' K) L) :
    ∃ u : C(X, Circle), (∀ x : X, ∀ p ∈ K, (x : M) = a p → u x = p.1) ∧
      ∀ x : X, (x : M) ∉ a '' K → u x = 1 := by
  classical
  let S : Set X := {x | (x : M) ∈ a '' K}
  have hS : IsClopen S := by
    refine ⟨hK.preimage continuous_subtype_val, ?_⟩
    rw [← isClosed_compl_iff, show Sᶜ = Subtype.val ⁻¹' L from ext fun x =>
      ⟨fun h => (hX x.2).resolve_left h, fun h h' => disjoint_left.1 hd h' h⟩]
    exact hL.preimage continuous_subtype_val
  have hf : ContinuousOn (fun x : X => invFun a (x : M)) S := by
    rw [ha.isInducing.continuousOn_iff]
    refine continuous_subtype_val.continuousOn.congr fun x hx => ?_
    obtain ⟨p, -, hp⟩ := hx
    exact invFun_eq ⟨p, hp⟩
  refine ⟨⟨S.piecewise (fun x => (invFun a (x : M)).1) fun _ => 1, continuous_piecewise
    (by simp [hS.frontier_eq]) ?_ continuousOn_const⟩, fun x p hp h => ?_, fun x hx => ?_⟩
  · rw [hS.1.closure_eq]
    exact continuous_fst.comp_continuousOn hf
  · have hx : x ∈ S := ⟨p, hp, h.symm⟩
    rw [ContinuousMap.coe_mk, piecewise_eq_of_mem _ _ _ hx, h, leftInverse_invFun ha.injective]
  · rw [ContinuousMap.coe_mk, piecewise_eq_of_notMem S _ _ hx]

/-- The projection of one of several disjoint annuli to the circle. -/
theorem exists_annulusProjection {M : Type*} [TopologicalSpace M] [T2Space M] {n : ℕ}
    {a : Fin n → Circle × ℝ → M} (ha : ∀ i, IsEmbedding (a i)) {T : Set M} (hT : IsClosed T)
    (hd : Pairwise fun i j =>
      Disjoint (a i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) (a j '' {p | p.2 ∈ Icc (-1 : ℝ) 1}))
    (hdT : Disjoint (⋃ i, a i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) T) (i : Fin n) :
    ∃ u : C(↥((⋃ i, a i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) ∪ T), Circle),
      (∀ (x : ↥((⋃ i, a i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) ∪ T)) (p : Circle × ℝ),
        p.2 ∈ Icc (-1 : ℝ) 1 → (x : M) = a i p → u x = p.1) ∧
      ∀ (x : ↥((⋃ i, a i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) ∪ T)) (j : Fin n) (p : Circle × ℝ),
        j ≠ i → p.2 ∈ Icc (-1 : ℝ) 1 → (x : M) = a j p → u x = 1 := by
  have hK : ∀ i, IsClosed (a i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) := fun i => by
    rw [show {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1) 1 by ext; simp]
    exact ((isCompact_univ.prod isCompact_Icc).image (ha i).continuous).isClosed
  obtain ⟨u, hu, hu'⟩ := exists_circleMap (ha i) (hK i)
    (X := (⋃ i, a i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) ∪ T)
    (L := (⋃ j : {j // j ≠ i}, a j '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) ∪ T)
    ((isClosed_iUnion_of_finite fun j : {j // j ≠ i} => hK j).union hT) (by
      rintro x (hx | hx)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        by_cases h : j = i
        exacts [Or.inl (h ▸ hj), Or.inr (Or.inl (mem_iUnion.2 ⟨⟨j, h⟩, hj⟩))]
      · exact Or.inr (Or.inr hx))
    (disjoint_union_right.2 ⟨disjoint_iUnion_right.2 fun j => hd j.2.symm,
      (disjoint_iUnion_left.1 hdT i)⟩)
  exact ⟨u, fun x p hp h => hu x p hp h, fun x j p hj hp h => hu' x fun hx =>
    disjoint_left.1 (hd hj) ⟨p, hp, h.symm⟩ hx⟩

/-- A compact part of a locally connected set which is closed off from the rest has finitely many
components. -/
theorem finite_image_connectedComponentIn_of_disjoint {M : Type*} [TopologicalSpace M]
    {B T C : Set M} [LocallyConnectedSpace B] (hT : IsCompact T) (hTB : T ⊆ B) (hC : IsClosed C)
    (hB : B ⊆ T ∪ C) (hd : Disjoint T C) : (connectedComponentIn T '' T).Finite := by
  have hi : IsOpenEmbedding (inclusion hTB) := by
    refine ⟨.inclusion hTB, ?_⟩
    rw [range_inclusion, show {x : B | (x : M) ∈ T} = Subtype.val ⁻¹' Cᶜ from ext fun x =>
      ⟨fun h => disjoint_left.1 hd h, fun h => (hB x.2).resolve_right h⟩]
    exact hC.isOpen_compl.preimage continuous_subtype_val
  have := hi.locallyConnectedSpace
  have := isCompact_iff_compactSpace.1 hT
  have : DiscreteTopology (ConnectedComponents T) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
  have := finite_of_compact_of_discrete (X := ConnectedComponents T)
  refine (finite_range fun c : ConnectedComponents T =>
    (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}) : Set M)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨ConnectedComponents.mk ⟨x, hx⟩, by
    rw [connectedComponentIn_eq_image hx]
    exact congrArg _ (connectedComponents_preimage_singleton (x := (⟨x, hx⟩ : T)))⟩

/-- The number of turns of a closed curve round the circle depends on its homology class only. -/
theorem degree_comp_eq_of_curveClass_eq {X : Type} [TopologicalSpace X] {c d : C(Circle, X)}
    (h : curveClass c = curveClass d) (u : C(X, Circle)) :
    Circle.degree (u.comp c) = Circle.degree (u.comp d) := by
  have h1 : ∀ c : C(Circle, X), Hurewicz.circleHomologyOneEquiv
      (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
      ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom u)).hom (curveClass c)) =
      Circle.degree (u.comp c) := fun c =>
    (congrArg _ (Published2.Homology.map_curveClass u c)).trans
      (Published2.Links.AttachingCircles.circleHomologyOneEquiv_curveClass (u.comp c))
  rw [← h1, ← h1, h]

/-- The collars of a sutured manifold have positive sense. -/
theorem SuturedManifold.hasSense_collar {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡∂ 3) M} (γ : SuturedManifold o) (i : Fin γ.numAnnuli) :
    HasSense o (γ.collar i) 1 := by
  have hb : ∀ p, γ.collar i p ∈ (𝓡∂ 3).boundary M := fun p => γ.collar_subset i (mem_range_self p)
  obtain ⟨σ, hσ⟩ := exists_hasSense o (γ.collar i).contMDiff hb (γ.injective_mfderiv_collar i)
  obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing (hb (1, 0))
  have h := (hσ 1 1 id 0 1 (hasDerivAt_id _) _ _ _ (by simp) (fun r => by simp) (fun r => by simp)
    ν hν).1.1 (γ.positive i 1 0 ν hν)
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact hσ
  · norm_num at h

/-- The end of an annulus is homologous to the suture. -/
theorem SuturedManifold.curveClass_eq_suture {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡∂ 3) M} (γ : SuturedManifold o) {i : Fin γ.numAnnuli} {ε : ℤˣ}
    {s δ : C(Circle, ↥(γ.annuli ∪ γ.tori))} (hs : ∀ z, (s z : M) = γ.suture i z)
    (hδ : ∀ z, (δ z : M) = γ.collar i (z, (ε : ℤ))) : curveClass δ = curveClass s := by
  have hmem : ∀ t : unitInterval, ((ε : ℤ) : ℝ) * (1 - t) ∈ Icc (-1 : ℝ) 1 := fun t => by
    have h0 := t.2.1
    have h1 := t.2.2
    rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num <;> constructor <;> linarith
  refine Published2.Homology.curveClass_eq_of_homotopic ⟨⟨⟨fun p =>
    ⟨γ.collar i (p.2, (ε : ℤ) * (1 - (p.1 : ℝ))), Or.inl (mem_iUnion.2 ⟨i, _, hmem p.1, rfl⟩)⟩,
    ((γ.collar_isEmbedding i).continuous.comp (by fun_prop)).subtype_mk _⟩, fun z => ?_,
    fun z => ?_⟩⟩
  · exact Subtype.ext (by simp [hδ])
  · exact Subtype.ext (by simp [hs, SuturedManifold.suture])

/-- **Sutured manifolds by coherent orientations.**  The sets `A`, `T`, `P` and `N` are the annuli,
the tori and the parts `R₊` and `R₋` of a sutured manifold structure on `M` exactly when they are as
in Gabai's definition.

* `A` and `T` are the unions of smooth annuli, given by collars `a i`, and of tori in the boundary
  of `M`, all pairwise disjoint.
* The boundary less the open annuli and the tori is the disjoint union of the closed sets `P` and
  `N`.
* The interior of every annulus contains a suture `s i`, a simple closed curve that is not zero in
  `H₁(A ∪ T; ℤ)`.
* The orientations are coherent: if a boundary circle `δ` of `P ∪ N`, that is the end `ε` of an
  annulus `a i` run through in the sense `κ`, has the boundary orientation, then it has the class of
  a suture in `H₁(A ∪ T; ℤ)`.  The boundary orientation says that a normal `ν` of `P ∪ N`, which
  points out of `M` on `P` and into `M` on `N`, a vector that points out of `P ∪ N` and the velocity
  of `δ` are a positive frame. -/
theorem exists_suturedManifold_iff {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {A T P N : Set M} :
    (∃ γ : SuturedManifold o, γ.annuli = A ∧ γ.tori = T ∧ γ.rPlus = P ∧ γ.rMinus = N) ↔
      ∃ (n : ℕ) (a : Fin n → Circle × ℝ → M) (𝒯 : Set (Set M)) (s : Fin n → C(Circle, ↥(A ∪ T))),
        (∀ i, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (a i) ∧ IsEmbedding (a i) ∧
          (∀ p, Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (a i) p)) ∧
          range (a i) ⊆ (𝓡∂ 3).boundary M) ∧
        (Pairwise fun i j =>
          Disjoint (a i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) (a j '' {p | p.2 ∈ Icc (-1 : ℝ) 1})) ∧
        A = ⋃ i, a i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} ∧
        𝒯.Finite ∧ 𝒯.PairwiseDisjoint id ∧
        (∀ τ ∈ 𝒯, τ ⊆ (𝓡∂ 3).boundary M ∧ Nonempty (τ ≃ₜ Circle × Circle)) ∧
        T = ⋃₀ 𝒯 ∧ Disjoint A T ∧
        IsClosed P ∧ IsClosed N ∧ Disjoint P N ∧
        P ∪ N = (𝓡∂ 3).boundary M \ ((⋃ i, a i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) ∪ T) ∧
        (∀ i, Injective (s i) ∧ (∀ z, (s i z : M) ∈ a i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) ∧
          curveClass (s i) ≠ 0) ∧
        ∀ (i : Fin n) (ε κ : ℤˣ) (δ : C(Circle, ↥(A ∪ T))),
          (∀ z, (δ z : M) = a i (z ^ (κ : ℤ), (ε : ℤ))) →
          (∀ z ν, (δ z : M) ∈ P ∧ Manifold.IsOutwardPointing (𝓡∂ 3) (δ z : M) ν ∨
              (δ z : M) ∈ N ∧ Manifold.IsOutwardPointing (𝓡∂ 3) (δ z : M) (-ν) →
            IsPositiveFrame o (δ z : M)
              ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3)
                  (fun t : ℝ => a i (z ^ (κ : ℤ), (ε : ℤ) * (1 - t))) 0 (1 : ℝ),
                mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun t : ℝ => (δ (z * Circle.exp t) : M)) 0 (1 : ℝ)]) →
          ∃ j, curveClass δ = curveClass (s j) := by
  constructor
  · rintro ⟨γ, rfl, rfl, rfl, rfl⟩
    have hsub : ∀ i, γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} ⊆ γ.annuli := fun i =>
      subset_iUnion (fun i => γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) i
    have hK : ∀ i, IsClosed (γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) := fun i => by
      rw [show {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1) 1 by ext; simp]
      exact ((isCompact_univ.prod isCompact_Icc).image (γ.collar_isEmbedding i).continuous).isClosed
    have hdA : Pairwise fun i j => Disjoint (γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1})
        (γ.collar j '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) := fun i j hij =>
      (γ.collar_disjoint hij).mono (image_subset_range _ _) (image_subset_range _ _)
    have hAT : Disjoint γ.annuli γ.tori := disjoint_iUnion_left.2 fun i =>
      (γ.disjoint_tori_collar i).symm.mono_left (image_subset_range _ _)
    have hTb : γ.tori ⊆ (𝓡∂ 3).boundary M := γ.boundary_eq ▸ fun x hx => Or.inl (Or.inr hx)
    let s : ∀ i : Fin γ.numAnnuli, C(Circle, ↥(γ.annuli ∪ γ.tori)) := fun i =>
      ⟨fun z => ⟨γ.suture i z, Or.inl (hsub i ⟨(z, 0), by simp, rfl⟩)⟩,
        ((γ.collar_isEmbedding i).continuous.comp (by fun_prop)).subtype_mk _⟩
    refine ⟨γ.numAnnuli, fun i => γ.collar i, connectedComponentIn γ.tori '' γ.tori, s, fun i =>
      ⟨(γ.collar i).contMDiff, γ.collar_isEmbedding i, γ.injective_mfderiv_collar i,
        γ.collar_subset i⟩, hdA, rfl, ?_, ?_, ?_, ?_, hAT, γ.isClosed_rPlus, γ.isClosed_rMinus,
      γ.disjoint_rPlus_rMinus, ?_, fun i => ⟨fun z w h => ?_, fun z => ⟨(z, 0), by simp, rfl⟩, ?_⟩,
      fun i ε κ δ hδ hor => ⟨i, ?_⟩⟩
    · have := Manifold.locallyConnectedSpace_boundary (I := 𝓡∂ 3) (M := M)
      refine finite_image_connectedComponentIn_of_disjoint (B := (𝓡∂ 3).boundary M)
        (C := γ.rPlus ∪ γ.rMinus ∪ γ.annuli) γ.isClosed_tori.isCompact hTb
        ((γ.isClosed_rPlus.union γ.isClosed_rMinus).union (isClosed_iUnion_of_finite hK)) ?_
        (disjoint_union_right.2 ⟨γ.disjoint_tori, hAT.symm⟩)
      rw [γ.boundary_eq]
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl hx)
      · exact Or.inl hx
      · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
        exact Or.inr (Or.inr (hsub i ⟨p, ⟨hp.1.le, hp.2.le⟩, rfl⟩))
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      refine disjoint_left.2 fun z hz hz' => hne ?_
      exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(connectedComponentIn_subset _ _).trans hTb, γ.tori_torus x hx⟩
    · refine Subset.antisymm (fun x hx => ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩) ?_
      rintro y ⟨_, ⟨x, hx, rfl⟩, hy⟩
      exact connectedComponentIn_subset _ _ hy
    · rw [γ.boundary_eq]
      ext x
      constructor
      · refine fun h => ⟨Or.inl (Or.inl h), ?_⟩
        rintro (h' | h')
        · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h'
          exact h.elim (fun h => not_le.2 hp.2 ((γ.mem_rPlus_iff i p).1 h))
            fun h => not_le.2 hp.1 ((γ.mem_rMinus_iff i p).1 h)
        · exact disjoint_left.1 γ.disjoint_tori h' h
      · rintro ⟨(h | h) | h, h'⟩
        exacts [h, (h' (Or.inr h)).elim, (h' (Or.inl h)).elim]
    · exact congrArg Prod.fst ((γ.collar_isEmbedding i).injective (congrArg Subtype.val h))
    · obtain ⟨u, hu, -⟩ := exists_annulusProjection γ.collar_isEmbedding γ.isClosed_tori hdA hAT i
      have h1 : u.comp (s i) = ContinuousMap.id Circle := ContinuousMap.ext fun z =>
        hu (s i z) (z, 0) (by simp) rfl
      intro h0
      exact one_ne_zero ((Published2.Homology.zsmul_curveClass_eq_zero_iff h1 1).1
        ((one_smul ℤ _).trans h0))
    · obtain rfl : κ = 1 := by
        have hb : (δ 1 : M) ∈ (𝓡∂ 3).boundary M := hδ 1 ▸ γ.collar_subset i (mem_range_self _)
        obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing hb
        have hend := fun ν => (γ.hasSense_collar i).isPositiveFrame_end_iff (z := 1) (hδ 1)
          (f := fun t : ℝ => (δ (1 * Circle.exp t) : M)) (fun r => hδ _) (fun r => rfl) ν
        rcases Int.units_eq_one_or ε with rfl | rfl
        · exact ((hend ν).1 hν).1 (hor 1 ν (Or.inl ⟨by
            rw [hδ, γ.mem_rPlus_iff]; simp, hν⟩))
        · exact ((hend (-ν)).2 (by rwa [neg_neg])).1 (hor 1 (-ν) (Or.inr ⟨by
            rw [hδ, γ.mem_rMinus_iff]; simp, by rwa [neg_neg]⟩))
      exact γ.curveClass_eq_suture (fun z => rfl) (fun z => by simpa using hδ z)
  · rintro ⟨n, a, 𝒯, s, ha, hdA, rfl, h𝒯, h𝒯d, h𝒯t, rfl, hAT, hP, hN, hPN, hR, hs, hcoh⟩
    have htor : ∀ τ ∈ 𝒯, IsClosed τ ∧ IsPreconnected τ := fun τ hτ => by
      obtain ⟨e⟩ := (h𝒯t τ hτ).2
      have hr : τ = range fun p => (e.symm p : M) := by
        rw [show (fun p => (e.symm p : M)) = Subtype.val ∘ e.symm from rfl, range_comp,
          e.symm.surjective.range_eq, image_univ, Subtype.range_val]
      have hc : Continuous fun p => (e.symm p : M) := continuous_subtype_val.comp e.symm.continuous
      exact ⟨hr ▸ (isCompact_range hc).isClosed, hr ▸ isPreconnected_range hc⟩
    have hT : IsClosed (⋃₀ 𝒯) := sUnion_eq_biUnion ▸ h𝒯.isClosed_biUnion fun τ h => (htor τ h).1
    choose σ hσ using fun i => exists_hasSense o (ha i).1
      (fun p => (ha i).2.2.2 (mem_range_self p)) (ha i).2.2.1
    obtain ⟨b, hb, hbT, hbA⟩ := exists_pos_disjoint (fun i => (ha i).1.continuous) hT hdA
      (disjoint_iUnion_left.1 hAT)
    -- beyond its ends an annulus lies in one of the two parts
    have hout : ∀ i z t, 1 ≤ |t| → |t| ≤ 1 + b → a i (z, t) ∈ P ∪ N := fun i z t h1 h2 => by
      rw [hR]
      refine ⟨(ha i).2.2.2 (mem_range_self _), ?_⟩
      rintro (h | h)
      · obtain ⟨j, q, hq, h⟩ := mem_iUnion.1 h
        by_cases hij : j = i
        · subst hij
          have := (ha j).2.1.injective h
          subst this
          exact not_lt.2 h1 (abs_lt.2 hq)
        · exact hbA j i hij q (z, t) ((abs_lt.2 hq).le.trans (by linarith)) h2 h
      · exact hbT i (z, t) h2 h
    have hend : ∀ i (ε : ℤˣ), (∀ z t, 1 ≤ t → t < 1 + b → a i (z, (ε : ℤ) * t) ∈ P) ∨
        ∀ z t, 1 ≤ t → t < 1 + b → a i (z, (ε : ℤ) * t) ∈ N := fun i ε => by
      have hc : IsPreconnected ((fun p : Circle × ℝ => a i (p.1, (ε : ℤ) * p.2)) ''
          (univ ×ˢ Ico 1 (1 + b))) :=
        (isPreconnected_univ.prod isPreconnected_Ico).image _
          ((ha i).1.continuous.comp (by fun_prop)).continuousOn
      refine (isPreconnected_iff_subset_of_disjoint_closed.1 hc P N hP hN ?_
        (by rw [hPN.inter_eq, inter_empty])).imp
          (fun h z t h1 h2 => h ⟨(z, t), ⟨mem_univ _, h1, h2⟩, rfl⟩)
          fun h z t h1 h2 => h ⟨(z, t), ⟨mem_univ _, h1, h2⟩, rfl⟩
      rintro _ ⟨p, ⟨-, h1, h2⟩, rfl⟩
      have hp : |((ε : ℤ) : ℝ) * p.2| = p.2 := by
        rw [abs_mul, abs_of_pos (lt_of_lt_of_le one_pos h1)]
        rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
      exact hout i _ _ (h1.trans_eq hp.symm) (hp.trans_le h2.le)
    -- an end with its boundary orientation is homologous to the suture of its annulus
    have hdeg : ∀ i, ∃ d : ℤ, ∀ ε κ : ℤˣ, (∀ z, a i (z, (ε : ℤ)) ∈ P) ∧ κ = σ i * ε ∨
        (∀ z, a i (z, (ε : ℤ)) ∈ N) ∧ κ = -(σ i * ε) → (κ : ℤ) = d := fun i => by
      obtain ⟨u, hu, hu'⟩ := exists_annulusProjection (fun i => (ha i).2.1) hT hdA hAT i
      refine ⟨Circle.degree (u.comp (s i)), fun ε κ h => ?_⟩
      have hε : ((ε : ℤ) : ℝ) ∈ Icc (-1 : ℝ) 1 := by
        rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
      let δ : C(Circle, ↥((⋃ i, a i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) ∪ ⋃₀ 𝒯)) :=
        ⟨fun z => ⟨a i (z ^ (κ : ℤ), (ε : ℤ)), Or.inl (mem_iUnion.2 ⟨i, _, hε, rfl⟩)⟩,
          ((ha i).1.continuous.comp (by fun_prop)).subtype_mk _⟩
      obtain ⟨j, hj⟩ := hcoh i ε κ δ (fun z => rfl) fun z ν hν => by
        have := (hσ i).isPositiveFrame_end_iff (z := z) (ε := ε) (κ := κ) (x := (δ z : M)) rfl
          (f := fun t : ℝ => (δ (z * Circle.exp t) : M)) (fun r => rfl) (fun r => rfl) ν
        rcases h with ⟨h, hκ⟩ | ⟨h, hκ⟩
        · exact (this.1 (hν.resolve_right fun h' => disjoint_left.1 hPN (h _) h'.1).2).2 hκ
        · exact (this.2 (hν.resolve_left fun h' => disjoint_left.1 hPN h'.1 (h _)).2).2 hκ
      have h1 := degree_comp_eq_of_curveClass_eq hj u
      have h2 : u.comp δ = ⟨fun z : Circle => z ^ (κ : ℤ), continuous_zpow _⟩ :=
        ContinuousMap.ext fun z => hu (δ z) _ hε rfl
      rw [h2, Circle.degree_zpow] at h1
      by_cases hij : j = i
      · rw [h1, hij]
      · have h3 : u.comp (s j) = ContinuousMap.const Circle 1 := ContinuousMap.ext fun z => by
          obtain ⟨p, hp, h⟩ := (hs j).2.1 z
          exact hu' (s j z) j p hij ⟨hp.1.le, hp.2.le⟩ h.symm
        rw [h3, Circle.degree_const] at h1
        exact (κ.ne_zero h1).elim
    have hη : ∀ i, ∃ η : ℤˣ, (∀ z t, 1 ≤ t → t < 1 + b → a i (z, (η : ℤ) * t) ∈ P) ∧
        ∀ z t, 1 ≤ t → t < 1 + b → a i (z, (η : ℤ) * -t) ∈ N := fun i => by
      obtain ⟨d, hd⟩ := hdeg i
      have hb1 : 1 < 1 + b := by linarith [show 0 < b from hb]
      rcases hend i 1 with h | h <;> rcases hend i (-1) with h' | h'
      · have := (hd 1 _ (Or.inl ⟨fun z => by simpa using h z 1 le_rfl hb1, rfl⟩)).trans
          (hd (-1) _ (Or.inl ⟨fun z => by simpa using h' z 1 le_rfl hb1, rfl⟩)).symm
        rcases Int.units_eq_one_or (σ i) with hσ | hσ <;> simp [hσ] at this
      · exact ⟨1, h, fun z t h1 h2 => by simpa using h' z t h1 h2⟩
      · exact ⟨-1, h', fun z t h1 h2 => by simpa using h z t h1 h2⟩
      · have := (hd 1 _ (Or.inr ⟨fun z => by simpa using h z 1 le_rfl hb1, rfl⟩)).trans
          (hd (-1) _ (Or.inr ⟨fun z => by simpa using h' z 1 le_rfl hb1, rfl⟩)).symm
        rcases Int.units_eq_one_or (σ i) with hσ | hσ <;> simp [hσ] at this
    choose η hηP hηN using hη
    choose c hce hcr hc1 hc2 hcP hcN hco using fun i => exists_collar (ha i).1 (ha i).2.1 (hσ i) hPN
      hb (hηP i) (hηN i) fun z t ht h => (hR ▸ h).2 (Or.inl (mem_iUnion.2 ⟨i, _, abs_lt.1 ht, rfl⟩))
    have hcr' : ∀ i, range (c i) ⊆ range (a i) := fun i => (hcr i).trans (image_subset_range _ _)
    refine ⟨⟨n, c, hce, fun i => (hcr' i).trans (ha i).2.2.2, fun i j hij => ?_, ⋃₀ 𝒯, P, N, hT, hP,
      hN, hPN, ?_, fun i => ?_, ?_, ?_, hcP, hcN, hco⟩, iUnion_congr hc1, rfl, rfl, rfl⟩
    · refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨p, hp, rfl⟩ := hcr i hx
      obtain ⟨q, hq, h⟩ := hcr j hx'
      exact hbA i j hij p q hp hq h.symm
    · rw [hR]
      exact disjoint_left.2 fun x hx hx' => hx'.2 (Or.inr hx)
    · refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨p, hp, rfl⟩ := hcr i hx'
      exact hbT i p hp hx
    · rintro x ⟨τ, hτ, hx⟩
      rw [NormalSurfaces.TorusFamily.connectedComponentIn_sUnion h𝒯 h𝒯d (fun τ h => (htor τ h).1) hτ
        (htor τ hτ).2 hx]
      exact (h𝒯t τ hτ).2
    · rw [hR, iUnion_congr hc2]
      ext x
      constructor
      · intro hx
        by_cases h : x ∈ (⋃ i, a i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) ∪ ⋃₀ 𝒯
        · exact h.elim Or.inr fun h => Or.inl (Or.inr h)
        · exact Or.inl (Or.inl ⟨hx, h⟩)
      · rintro ((h | h) | h)
        · exact h.1
        · obtain ⟨τ, hτ, hx⟩ := h
          exact (h𝒯t τ hτ).1 hx
        · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 h
          exact (ha i).2.2.2 (mem_range_self p)

end Sutured

end
