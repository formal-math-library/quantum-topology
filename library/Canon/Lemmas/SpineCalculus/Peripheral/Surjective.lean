/-
Every singular one-cycle of the truncation surface is the chain of a cycle of fluxes.
-/
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.AlgebraicTopology.SmallSimplices
import Canon.Lemmas.Manifold.SphereFundamentalCycle
import Canon.Lemmas.SingularHomology.Subdivision
import Canon.Lemmas.SpineCalculus.Peripheral.CycleLaws
import Canon.Lemmas.SpineCalculus.Peripheral.Dots
import Canon.Lemmas.SpineCalculus.Peripheral.Slide
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Cellular cycles suffice

A singular cycle of the truncation surface is first made small for the cover by the points near
centres, midpoints and corners.  Each small path is the difference of the segments from its ends
to their dots, so the cycle is a combination of spokes and of segments to corners.  Its boundary
vanishes; the corners then carry no weight and the weights of the spokes are a cycle of fluxes.

## Main results

* `SpineCalculus.exists_peripheralCycle_chainClass_eq`: the surjectivity.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra AlgebraicTopology
open CategoryTheory Simplicial Opposite Finset Equiv Topology

universe u

namespace SpineCalculus

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- A singular point is the singular point at its value. -/
theorem eq_vertexAt (τ : (TopCat.toSSet.obj (TopCat.of M)) _⦋0⦌) :
    τ = SingularSimplex.vertexAt (SingularSimplex.toMap τ (stdSimplex.vertex 0)) :=
  SingularSimplex.ext_toMap fun z => by
    rw [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap, ContinuousMap.const_apply,
      show z = stdSimplex.vertex 0 from Subsingleton.elim _ _]

/-- The boundary of a singular one-simplex is its end less its beginning. -/
theorem singularChainBoundary_single_one (e : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌) :
    singularChainBoundary M 1 (Finsupp.single e 1) =
      Finsupp.single (SingularSimplex.vertexAt (SingularSimplex.toMap e (stdSimplex.vertex 1))) 1 -
        Finsupp.single
          (SingularSimplex.vertexAt (SingularSimplex.toMap e (stdSimplex.vertex 0))) 1 := by
  have hd : ∀ i : Fin 2, (TopCat.toSSet.obj (TopCat.of M)).δ i e =
      SingularSimplex.vertexAt
        (SingularSimplex.toMap e (stdSimplex.vertex (i.succAbove 0))) := fun i => by
    refine (eq_vertexAt _).trans (congrArg SingularSimplex.vertexAt ?_)
    conv_lhs => rw [← SingularSimplex.ofMap_toMap e, SingularSimplex.δ_ofMap,
      SingularSimplex.toMap_ofMap]
    exact congrArg (SingularSimplex.toMap e) (stdSimplex.map_vertex _ _)
  rw [singularChainBoundary_single_succ, Fin.sum_univ_two, hd, hd]
  simp [sub_eq_add_neg]

/-- The boundary of a class of chains. -/
def classBoundary (S : Set M) : singularChain M 1 ⧸ boundariesIn S →ₗ[ℤ] singularChain M 0 :=
  (boundariesIn S).liftQ (singularChainBoundary M 1) <| by
    rintro _ ⟨z, -, rfl⟩
    exact singularChainBoundary_singularChainBoundary 0 z

/-- The boundary of a class is that of its chains. -/
theorem classBoundary_chainClass (S : Set M) (c : singularChain M 1) :
    classBoundary S (chainClass S c) = singularChainBoundary M 1 c :=
  rfl

/-- The boundary of a straight segment. -/
theorem classBoundary_segmentClass (t : T.Tet) (a : Fin 4) (x y : trianglePoints a) :
    classBoundary T.truncationSurface (segmentClass T t a x y) =
      Finsupp.single (SingularSimplex.vertexAt (surfaceMap T ⟨(t, a), y⟩)) 1 -
        Finsupp.single (SingularSimplex.vertexAt (surfaceMap T ⟨(t, a), x⟩)) 1 := by
  rw [segmentClass, classBoundary_chainClass, singularChainBoundary_single_one]
  have hv : ∀ i, SingularSimplex.toMap (triangleSimplex T t a ![x, y]) (stdSimplex.vertex i) =
      surfaceMap T ⟨(t, a), ![x, y] i⟩ := fun i => by
    rw [triangleSimplex, SingularSimplex.toMap_ofMap]
    refine congrArg (fun z => surfaceMap T ⟨(t, a), z⟩) (Subtype.ext ?_)
    show SingularSimplex.affine (fun k => (![x, y] k).1) (stdSimplex.vertex i) = _
    simp [SingularSimplex.affine_apply, stdSimplex.vertex, Pi.single_apply]
  rw [hv, hv]
  simp

variable (T) in
/-- The combinations of spokes. -/
def spokeSpan : Submodule ℤ (singularChain M 1 ⧸ boundariesIn T.truncationSurface) :=
  Submodule.span ℤ (Set.range fun w : T.Tet × Fin 4 × Fin 4 => spoke T w.1 w.2.1 w.2.2)

variable (T) in
/-- The combinations of spokes and of segments to corners. -/
def dotSpan : Submodule ℤ (singularChain M 1 ⧸ boundariesIn T.truncationSurface) :=
  spokeSpan T ⊔ Submodule.span ℤ
    (Set.range fun w : T.Tet × Fin 4 × Fin 4 => toCorner T w.1 w.2.1 w.2.2)

/-- Segments to corners of one vertex differ by spokes. -/
theorem toCorner_sub_mem_spokeSpan (hI : ∀ t a, T.ideal t a) (x y : T.Corner)
    (h : T.vertexAt x = T.vertexAt y) :
    toCorner T x.1.1 x.1.2.1 x.1.2.2 - toCorner T y.1.1 y.1.2.1 y.1.2.2 ∈ spokeSpan T := by
  have hrel := Quot.eqvGen_exact h
  clear h
  induction hrel with
  | rel x y hxy =>
    obtain ⟨⟨t, a, c⟩, hac⟩ := x
    obtain ⟨y, hy'⟩ := y
    obtain ⟨f, ht, ha, hc, hy⟩ := hxy
    dsimp only at ht ha hc hy
    subst ht
    subst hy
    have h1 := spoke_eq hI (T.side (f, false)).1 a (T.side (f, false)).2 c
    have h2 := spoke_eq hI (T.side (f, true)).1 (T.perm f a) (T.side (f, true)).2 (T.perm f c)
    have hg := halfSide_gluing (T := T) (T.side (f, false)).1 (a := a)
      (b := (T.side (f, false)).2) (c := c) ha hac hc.symm
    rw [neighbourSide_side_false, gluingPerm_side_false, T.perm_apex] at hg
    have he : toCorner T (T.side (f, false)).1 a c -
        toCorner T (T.side (f, true)).1 (T.perm f a) (T.perm f c) =
        spoke T (T.side (f, false)).1 a (T.side (f, false)).2 -
          spoke T (T.side (f, true)).1 (T.perm f a) (T.side (f, true)).2 := by
      rw [h1, h2, hg]
      abel
    rw [he]
    exact sub_mem
      (Submodule.subset_span ⟨((T.side (f, false)).1, a, (T.side (f, false)).2), rfl⟩)
      (Submodule.subset_span
        ⟨((T.side (f, true)).1, T.perm f a, (T.side (f, true)).2), rfl⟩)
  | refl x => simp
  | symm x y _ ih => simpa using neg_mem ih
  | trans x y z _ _ ih ih' =>
    have := add_mem ih ih'
    rwa [sub_add_sub_cancel] at this

/-- Combinations of spokes and segments to corners need one corner at each vertex only. -/
theorem exists_weights_of_mem_dotSpan (hI : ∀ t a, T.ideal t a)
    {w : singularChain M 1 ⧸ boundariesIn T.truncationSurface} (hw : w ∈ dotSpan T) :
    ∃ (φ : T.Tet → Fin 4 → Fin 4 → ℤ) (κ : T.CuspVertex → ℤ),
      (∀ t a, φ t a a = 0) ∧
      w = ∑ t, ∑ a, ∑ b, φ t a b • spoke T t a b +
        ∑ v, κ v • toCorner T v.out.1.1 v.out.1.2.1 v.out.1.2.2 := by
  classical
  have hle : dotSpan T ≤ spokeSpan T ⊔ Submodule.span ℤ
      (Set.range fun v : T.CuspVertex => toCorner T v.out.1.1 v.out.1.2.1 v.out.1.2.2) := by
    refine sup_le le_sup_left (Submodule.span_le.2 ?_)
    rintro _ ⟨⟨t, a, c⟩, rfl⟩
    by_cases hac : a = c
    · subst hac
      have h0 : toCorner T t a a = 0 := by
        rw [toCorner, show cornerDot a a = centreDot a from
          Subtype.ext (funext fun d => by simp [cornerDot, centreDot]), segmentClass_self hI]
      show toCorner T t a a ∈ _
      rw [h0]
      exact zero_mem _
    · let v := T.vertexAt ⟨(t, a, c), hac⟩
      have hsub := toCorner_sub_mem_spokeSpan hI ⟨(t, a, c), hac⟩ v.out (Quot.out_eq v).symm
      exact Submodule.mem_sup.2
        ⟨_, hsub, _, Submodule.subset_span ⟨v, rfl⟩, sub_add_cancel _ _⟩
  obtain ⟨w₁, h₁, w₂, h₂, rfl⟩ := Submodule.mem_sup.1 (hle hw)
  obtain ⟨c₁, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 h₁
  obtain ⟨c₂, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 h₂
  refine ⟨fun t a b => if a = b then 0 else c₁ (t, a, b), c₂, fun t a => if_pos rfl, ?_⟩
  refine congrArg (· + _) ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · subst hab
    simp [spoke_self hI]
  · simp [hab]

/-- A dot's segment from the centre lies in the span of spokes and segments to corners. -/
theorem segmentClass_target_mem (hI : ∀ t a, T.ideal t a) {k : Fin 3} {p : SurfacePoint T}
    (hp : p ∈ nearSet T k) :
    segmentClass T p.1.1 p.1.2 (centreDot p.1.2) (target k p) ∈ dotSpan T := by
  obtain ⟨q, hq⟩ := hp
  rw [target_eq hq]
  fin_cases k
  · rw [hq.2, segmentClass_self hI]
    exact zero_mem _
  · obtain ⟨b, -, rfl⟩ := hq
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨(p.1.1, p.1.2, b), rfl⟩)
  · obtain ⟨c, -, rfl⟩ := hq
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨(p.1.1, p.1.2, c), rfl⟩)

variable [T2Space M]

/-- A cycle of the truncation surface is, modulo boundaries, one whose simplices are each near
the dots of one kind. -/
theorem exists_small_chainClass_eq (hI : ∀ t a, T.ideal t a) {c : singularChain M 1}
    (hc : c ∈ singularChainsIn M T.truncationSurface 1)
    (hd : singularChainBoundary M 1 c = 0) :
    ∃ c' : singularChain M 1,
      chainClass T.truncationSurface c' = chainClass T.truncationSurface c ∧
        ∀ e ∈ c'.support, ∃ k, ∀ s,
          ∃ p ∈ nearSet T k, surfaceMap T p = SingularSimplex.toMap e s := by
  classical
  let S := T.truncationSurface
  let ι : C(S, M) := (ContinuousMap.id M).restrict S
  obtain ⟨d, rfl⟩ : ∃ d, singularChainPush 1 ι d = c := hc
  have hd0 : singularChainBoundary ↥S 1 d = 0 := by
    apply singularChainPush_injective 0 (f := ι) Subtype.val_injective
    rw [map_zero]
    exact (singularChainBoundary_singularChainPush 1 ι d).symm.trans hd
  let V : Fin 3 → Set ↥S := fun k => Subtype.val ⁻¹' (surfaceMap T '' nearSet T k)
  have hopen : ∀ k, IsOpen (V k) := fun k => by
    have he : V k = (Subtype.val ⁻¹' (surfaceMap T '' (nearSet T k)ᶜ))ᶜ := by
      refine Set.ext fun y => ⟨?_, fun hy => ?_⟩
      · rintro ⟨p, hp, hpy⟩ ⟨p', hp', hpy'⟩
        exact hp' ((slide_eq_of_surfaceMap_eq k (hpy.trans hpy'.symm)).1.1 hp)
      · obtain ⟨p, hp⟩ := (range_surfaceMap hI).ge y.2
        refine ⟨p, ?_, hp⟩
        by_contra hn
        exact hy ⟨p, hn, hp⟩
    rw [he]
    exact (((isClosedMap_surfaceMap (T := T)) _ (isOpen_nearSet k).isClosed_compl).preimage
      continuous_subtype_val).isOpen_compl
  have hcover : ⋃ W ∈ Set.range V, interior W = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro y
    obtain ⟨p, hp⟩ := (range_surfaceMap hI).ge y.2
    obtain ⟨k, q, hq⟩ := exists_isTarget p.1.2 p.2
    refine Set.mem_biUnion ⟨k, rfl⟩ ?_
    rw [(hopen k).interior_eq]
    exact ⟨p, ⟨q, hq⟩, hp⟩
  obtain ⟨D, -, -, hD⟩ := SingularSubdivision.exists_homotopy_operator
    (X := TopCat.of ↥S) (𝒰 := Set.range V) hcover
  let Tl : singularChain ↥S 1 →ₗ[ℤ] singularChain ↥S 1 :=
    LinearMap.id - SingularHomology.intBoundary _ 1 ∘ₗ D 1 -
      D 0 ∘ₗ SingularHomology.intBoundary _ 0
  have hsmall : ∀ z, ∀ τ ∈ (Tl z).support, ∃ k, ∀ s, SingularSimplex.toMap τ s ∈ V k := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z₁ z₂ h₁ h₂ =>
      intro τ hτ
      rw [map_add] at hτ
      rcases Finset.mem_union.1 (Finsupp.support_add hτ) with h | h
      exacts [h₁ τ h, h₂ τ h]
    | single e n =>
      intro τ hτ
      rw [← Finsupp.smul_single_one e n, map_smul] at hτ
      obtain ⟨W, ⟨k, rfl⟩, hW⟩ := hD 0 e τ (Finsupp.support_smul hτ)
      exact ⟨k, fun s => hW ⟨s, rfl⟩⟩
  have hT : Tl d = d - singularChainBoundary ↥S 2 (D 1 d) := by
    have h0 : SingularHomology.intBoundary (TopCat.toSSet.obj (TopCat.of ↥S)) 0 d = 0 := hd0
    simp only [Tl, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, h0, map_zero,
      sub_zero]
    rfl
  refine ⟨singularChainPush 1 ι (Tl d), ?_, fun e he => ?_⟩
  · rw [chainClass_eq_iff]
    refine ⟨-singularChainPush 2 ι (D 1 d), neg_mem ⟨D 1 d, rfl⟩, ?_⟩
    rw [hT, map_sub, map_neg, singularChainBoundary_singularChainPush]
    abel
  · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support he)
    obtain ⟨k, hk⟩ := hsmall d τ hτ
    exact ⟨k, fun s => hk s⟩

/-- **Every singular one-cycle of the truncation surface is, up to a boundary there, the chain of
a cycle of fluxes.** -/
theorem exists_peripheralCycle_chainClass_eq (hI : ∀ t a, T.ideal t a) {c : singularChain M 1}
    (hc : c ∈ singularChainsIn M T.truncationSurface 1)
    (hd : singularChainBoundary M 1 c = 0) :
    ∃ φ : T.peripheralCycles,
      chainClass T.truncationSurface (T.peripheralChain (ContinuousMap.id M) φ.1) =
        chainClass T.truncationSurface c := by
  classical
  obtain ⟨c', hc', hsmall⟩ := exists_small_chainClass_eq hI hc hd
  -- the segments from the points to the centres
  let pot : singularChain M 0 →ₗ[ℤ] singularChain M 1 ⧸ boundariesIn T.truncationSurface :=
    Finsupp.linearCombination ℤ fun τ =>
      if h : ∃ p, surfaceMap T p = SingularSimplex.toMap τ (stdSimplex.vertex 0) then
        segmentClass T h.choose.1.1 h.choose.1.2 h.choose.2 (centreDot h.choose.1.2) else 0
  have hpiece : ∀ e ∈ c'.support, chainClass T.truncationSurface (Finsupp.single e 1) +
      pot (singularChainBoundary M 1 (Finsupp.single e 1)) ∈ dotSpan T := by
    intro e he
    obtain ⟨k, hk⟩ := hsmall e he
    have hval : ∀ i, ∃ p, surfaceMap T p = SingularSimplex.toMap e (stdSimplex.vertex i) :=
      fun i => (hk _).imp fun p hp => hp.2
    have hpot : ∀ i, ∃ p : SurfacePoint T, p ∈ nearSet T k ∧
        surfaceMap T p = SingularSimplex.toMap e (stdSimplex.vertex i) ∧
        pot (Finsupp.single
            (SingularSimplex.vertexAt (SingularSimplex.toMap e (stdSimplex.vertex i))) 1) =
          segmentClass T p.1.1 p.1.2 p.2 (centreDot p.1.2) := by
      intro i
      have hex : ∃ p, surfaceMap T p = SingularSimplex.toMap (SingularSimplex.vertexAt
          (SingularSimplex.toMap e (stdSimplex.vertex i))) (stdSimplex.vertex 0) := by
        obtain ⟨p, hp⟩ := hval i
        exact ⟨p, by rw [hp, SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap]; rfl⟩
      have hch : surfaceMap T hex.choose = SingularSimplex.toMap e (stdSimplex.vertex i) := by
        rw [hex.choose_spec, SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap]; rfl
      refine ⟨hex.choose, ?_, hch, ?_⟩
      · obtain ⟨p, hp, hp'⟩ := hk (stdSimplex.vertex i)
        exact (slide_eq_of_surfaceMap_eq k (hp'.trans hch.symm)).1.1 hp
      · simp only [pot, Finsupp.linearCombination_single, one_smul, dif_pos hex]
    obtain ⟨p, hpn, hp, hpp⟩ := hpot 0
    obtain ⟨p', hpn', hp', hpp'⟩ := hpot 1
    rw [singularChainBoundary_single_one, map_sub, hpp, hpp',
      chainClass_eq_segmentClass_sub hI k e hk hp hp',
      ← segmentClass_add hI _ _ p.2 (centreDot p.1.2) (target k p),
      ← segmentClass_add hI _ _ p'.2 (centreDot p'.1.2) (target k p')]
    have := sub_mem (segmentClass_target_mem hI hpn) (segmentClass_target_mem hI hpn')
    convert this using 1
    abel
  have hd' : singularChainBoundary M 1 c' = 0 := by
    rw [← classBoundary_chainClass T.truncationSurface, hc', classBoundary_chainClass, hd]
  have hmem : chainClass T.truncationSurface c' ∈ dotSpan T := by
    have hlin : (chainClass T.truncationSurface + pot.comp (singularChainBoundary M 1)) c' =
        ∑ e ∈ c'.support, c' e • ((chainClass T.truncationSurface) (Finsupp.single e 1) +
          pot (singularChainBoundary M 1 (Finsupp.single e 1))) := by
      conv_lhs => rw [← Finsupp.sum_single c', Finsupp.sum, map_sum]
      refine sum_congr rfl fun e _ => ?_
      rw [← Finsupp.smul_single_one e (c' e), map_smul]
      rfl
    have := Submodule.sum_mem (dotSpan T) fun e he => (dotSpan T).smul_mem (c' e) (hpiece e he)
    rw [← hlin] at this
    simpa [LinearMap.add_apply, hd'] using this
  obtain ⟨φ, κ, hdiag, hw⟩ := exists_weights_of_mem_dotSpan hI hmem
  -- the boundary vanishes
  let centre : T.Tet → Fin 4 → M := fun t a => surfaceMap T ⟨(t, a), centreDot a⟩
  let mid : T.Tet → Fin 4 → Fin 4 → M := fun t a b => surfaceMap T ⟨(t, a), midDot a b⟩
  let corner : T.CuspVertex → M := fun v =>
    surfaceMap T ⟨(v.out.1.1, v.out.1.2.1), cornerDot v.out.1.2.1 v.out.1.2.2⟩
  have hbd : ∀ P : M,
      ∑ t, ∑ a, ∑ b, φ t a b *
          ((if mid t a b = P then 1 else 0) - (if centre t a = P then 1 else 0)) +
        ∑ v, κ v * ((if corner v = P then 1 else 0) -
          (if centre v.out.1.1 v.out.1.2.1 = P then 1 else 0)) = 0 := by
    intro P
    have h :=
      congrArg (fun w => classBoundary T.truncationSurface w (SingularSimplex.vertexAt P)) hw
    simp only [classBoundary_chainClass, hd', map_add, map_sum, map_smul, spoke, toCorner,
      classBoundary_segmentClass, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_apply,
      SingularSimplex.vertexAt_injective.eq_iff, smul_eq_mul, Finsupp.zero_apply] at h
    exact h.symm
  -- dots of different kinds differ
  have hne : ∀ {p q : SurfacePoint T} {m n : ℕ}, zeroCount p.2.1 = m → zeroCount q.2.1 = n →
      m ≠ n → surfaceMap T p ≠ surfaceMap T q := fun hp hq hmn h =>
    hmn (hp.symm.trans ((zeroCount_eq_of_surfaceMap_eq h).trans hq))
  have hout : ∀ v : T.CuspVertex, v.out.1.2.1 ≠ v.out.1.2.2 := fun v => v.out.2
  -- no weight at the corners
  have hκ : ∀ v, κ v = 0 := by
    intro v₀
    have h := hbd (corner v₀)
    have h1 : ∀ t a, centre t a ≠ corner v₀ := fun t a =>
      hne (zeroCount_centreDot a) (zeroCount_cornerDot (hout v₀)) (by decide)
    have h2 : ∀ t a b, a ≠ b → mid t a b ≠ corner v₀ := fun t a b hab =>
      hne (zeroCount_midDot hab) (zeroCount_cornerDot (hout v₀)) (by decide)
    have h3 : ∀ v, corner v = corner v₀ → v = v₀ := fun v e => by
      have := vertexAt_eq_of_surfaceMap_cornerDot_eq (x := v.out) (y := v₀.out) e
      exact (Quot.out_eq v).symm.trans (this.trans (Quot.out_eq v₀))
    have hz : ∑ t, ∑ a, ∑ b, φ t a b *
        ((if mid t a b = corner v₀ then 1 else 0) - (if centre t a = corner v₀ then 1 else 0)) =
          0 := sum_eq_zero fun t _ => sum_eq_zero fun a _ => sum_eq_zero fun b _ => by
      by_cases hab : a = b
      · subst hab
        rw [hdiag, zero_mul]
      · rw [if_neg (h2 t a b hab), if_neg (h1 t a), sub_zero, mul_zero]
    rw [hz, zero_add, sum_eq_single v₀ (fun v _ hv => by
      rw [if_neg fun e => hv (h3 v e), if_neg (h1 _ _), sub_zero, mul_zero]) (by simp),
      if_pos rfl, if_neg (h1 _ _), sub_zero, mul_one] at h
    exact h
  simp only [hκ, zero_mul, sum_const_zero, add_zero] at hbd
  have hsum : ∀ t a, ∑ b, φ t a b = 0 := by
    intro t₀ a₀
    have h := hbd (centre t₀ a₀)
    have h2 : ∀ t a b, a ≠ b → mid t a b ≠ centre t₀ a₀ := fun t a b hab =>
      hne (zeroCount_midDot hab) (zeroCount_centreDot a₀) (by decide)
    have hterm : ∀ t a b, φ t a b *
        ((if mid t a b = centre t₀ a₀ then 1 else 0) -
          (if centre t a = centre t₀ a₀ then 1 else 0)) =
        if (t, a) = (t₀, a₀) then -φ t a b else 0 := fun t a b => by
      by_cases hab : a = b
      · subst hab
        simp [hdiag]
      · rw [if_neg (h2 t a b hab)]
        by_cases he : (t, a) = (t₀, a₀)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          simp
        · rw [if_neg he, if_neg fun e => he (eq_of_surfaceMap_centreDot_eq e), sub_zero,
            mul_zero]
    simp only [hterm] at h
    simp only [Prod.mk.injEq, ite_and] at h
    rw [sum_eq_single t₀ (by intro t _ ht; simp [ht]) (by simp),
      sum_eq_single a₀ (by intro a _ ha; simp [ha]) (by simp)] at h
    simpa using h
  refine ⟨⟨φ, peripheralCycle_of_laws hdiag hsum (fun f a ha => ?_)
    fun t a _ hta => absurd (hI t a) hta⟩, ?_⟩
  · set t₀ := (T.side (f, false)).1
    set b₀ := (T.side (f, false)).2
    set t₁ := (T.side (f, true)).1
    set b₁ := (T.side (f, true)).2
    have hb1 : T.perm f a ≠ b₁ := by
      rw [show b₁ = T.perm f b₀ from (T.perm_apex f).symm]
      exact (T.perm f).injective.ne ha
    have hmid : mid t₀ a b₀ = mid t₁ (T.perm f a) b₁ := by
      refine surfaceMap_glue f a _ _ (midDot_apply_apex ha.symm) ?_
      rw [show b₁ = T.perm f b₀ from (T.perm_apex f).symm, midDot_map]
    have hpair : (t₁, T.perm f a, b₁) ≠ (t₀, a, b₀) := fun e => by
      have he : T.side (f, true) = T.side (f, false) :=
        Prod.ext (congrArg (·.1) e) (congrArg (·.2.2) e)
      simpa using T.side.injective he
    have hterm : ∀ w : T.Tet × Fin 4 × Fin 4, φ w.1 w.2.1 w.2.2 *
        ((if mid w.1 w.2.1 w.2.2 = mid t₀ a b₀ then 1 else 0) -
          (if centre w.1 w.2.1 = mid t₀ a b₀ then 1 else 0)) =
        if w ∈ ({(t₀, a, b₀), (t₁, T.perm f a, b₁)} : Finset _) then φ w.1 w.2.1 w.2.2
        else 0 := by
      rintro ⟨t, a', b⟩
      by_cases hab : a' = b
      · subst hab
        simp [hdiag]
      · rw [if_neg (show centre t a' ≠ mid t₀ a b₀ from
          hne (zeroCount_centreDot a') (zeroCount_midDot ha) (by decide)), sub_zero]
        by_cases hw : (t, a', b) ∈ ({(t₀, a, b₀), (t₁, T.perm f a, b₁)} : Finset _)
        · rw [if_pos hw, if_pos, mul_one]
          simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hw
          rcases hw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · rfl
          · exact hmid.symm
        · rw [if_neg hw, if_neg fun e => hw ?_, mul_zero]
          have := eq_of_surfaceMap_midDot_eq ha hab e.symm
          rw [neighbourSide_side_false, gluingPerm_side_false, T.perm_apex] at this
          simp only [mem_insert, mem_singleton]
          exact this.imp Eq.symm Eq.symm
    have h := hbd (mid t₀ a b₀)
    rw [show (∑ t, ∑ a', ∑ b, φ t a' b * ((if mid t a' b = mid t₀ a b₀ then 1 else 0) -
        (if centre t a' = mid t₀ a b₀ then 1 else 0))) =
      ∑ w : T.Tet × Fin 4 × Fin 4, φ w.1 w.2.1 w.2.2 *
        ((if mid w.1 w.2.1 w.2.2 = mid t₀ a b₀ then 1 else 0) -
          (if centre w.1 w.2.1 = mid t₀ a b₀ then 1 else 0)) by
      simp only [Fintype.sum_prod_type]] at h
    rw [sum_congr rfl fun w _ => hterm w, ← sum_filter, filter_mem_eq_inter, univ_inter,
      sum_pair hpair.symm] at h
    dsimp only at h
    linarith
  · rw [chainClass_peripheralChain hI, ← hc', hw]
    simp [hκ]

end SpineCalculus

end
