/-
The number of vanishing coordinates of a point of a quadrant is invariant under `C¹` changes of
corner charts.
-/
import Canon.Geometry.Manifold.Corners
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Invariance of the corner index

A point `y` of the closed quadrant `ℝ^m_+` has a *corner index*: the number of its coordinates
that vanish.  A homeomorphism between open subsets of the quadrant that is differentiable with
differentiable inverse preserves it.  The reason is that the derivative at `y` carries the cone of
inward vectors at `y` (those `v` with `0 ≤ v i` whenever `y i = 0`) into the cone of inward
vectors at the image point, and so does the derivative of the inverse; the largest linear subspace
contained in the cone of inward vectors at `y` has codimension the corner index of `y`.

## Main statements

* `EuclideanQuadrant.card_zero_eq_of_hasFDerivWithinAt`: the statement for maps of the vector
  space `ℝ^m` that are differentiable within the quadrant, with inverse of the same kind.
* `OpenPartialHomeomorph.card_zero_eq_of_mem_contDiffGroupoid`: a `C^n` transition map between
  corner charts, `n ≠ 0`, preserves the number of vanishing coordinates.
* `OpenPartialHomeomorph.cornerIndex_eq_of_mem_maximalAtlas`: two charts of the maximal `C^n` atlas
  of a manifold with corners, `n ≠ 0`, have the same index at a common point of their domains.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace EuclideanQuadrant

variable {m : ℕ}

/-- From a point `y` of the closed quadrant, a small step `t • v` with `t > 0` stays in the
quadrant when `v` points inwards: `0 ≤ v i` for every `i` with `y i = 0`. -/
theorem eventually_add_smul_mem {y v : EuclideanSpace ℝ (Fin m)} (hy : ∀ i, 0 ≤ y i)
    (hv : ∀ i, y i = 0 → 0 ≤ v i) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 ≤ (y + t • v) i := by
  rw [eventually_all]
  intro i
  rcases (hy i).eq_or_lt with h0 | hpos
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← h0, zero_add]
    exact mul_nonneg ht'.le (hv i h0.symm)
  · have hc : Tendsto (fun t : ℝ => y i + t * v i) (𝓝 0) (𝓝 (y i + 0 * v i)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    rw [zero_mul, add_zero] at hc
    filter_upwards [nhdsWithin_le_nhds (hc.eventually (lt_mem_nhds hpos))] with t ht
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using ht.le

/-- Let `φ` map a neighbourhood `D` of `y` in the closed quadrant into the closed quadrant, and
let it be differentiable at `y` within `D`, with derivative `A`.  Then `A` carries inward vectors
at `y` to inward vectors at `φ y`: if `0 ≤ v i` whenever `y i = 0`, then `0 ≤ (A v) j` whenever
`(φ y) j = 0`. -/
theorem apply_nonneg_of_hasFDerivWithinAt {φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin m))} (hA : HasFDerivWithinAt φ A D y) (hy : ∀ i, 0 ≤ y i)
    (hD : D ∈ 𝓝[{u : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ u i}] y)
    (hφ : ∀ u ∈ D, ∀ j, 0 ≤ φ u j) {v : EuclideanSpace ℝ (Fin m)}
    (hv : ∀ i, y i = 0 → 0 ≤ v i) {j : Fin m} (hj : φ y j = 0) : 0 ≤ A v j := by
  have hd0 : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, y + t • v ∈ D := by
    have hto : Tendsto (fun t : ℝ => y + t • v) (𝓝[>] 0)
        (𝓝[{u : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ u i}] y) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_add_smul_mem hy hv⟩
      simpa using tendsto_const_nhds.add hd0
    exact hto.eventually hD
  have hcd : Tendsto (fun t : ℝ => t⁻¹ • t • v) (𝓝[>] 0) (𝓝 v) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    rw [smul_smul, inv_mul_cancel₀ ht'.ne', one_smul]
  have hlim := hA.lim (l := 𝓝[>] (0 : ℝ)) (c := fun t => t⁻¹) hd0 hmem hcd
  have hj' : Tendsto (fun t : ℝ => (t⁻¹ • (φ (y + t • v) - φ y)) j) (𝓝[>] 0) (𝓝 (A v j)) :=
    ((PiLp.continuous_apply 2 _ j).tendsto _).comp hlim
  refine ge_of_tendsto hj' ?_
  filter_upwards [hmem, self_mem_nhdsWithin] with t ht ht0
  have ht' : (0 : ℝ) < t := ht0
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hj, sub_zero]
  exact mul_nonneg (inv_nonneg.2 ht'.le) (hφ _ ht j)

/-- The linear subspace of the vectors of `ℝ^m` that vanish in every coordinate in which the
point `y` vanishes has dimension `m` minus the number of vanishing coordinates of `y`. -/
theorem finrank_ker_add_card_zero (y : EuclideanSpace ℝ (Fin m)) :
    Module.finrank ℝ (LinearMap.ker
        (LinearMap.funLeft ℝ ℝ (Subtype.val : {i : Fin m // y i = 0} → Fin m) ∘ₗ
          (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap)) +
      (Finset.univ.filter fun i : Fin m => y i = 0).card = m := by
  have hsurj : Function.Surjective
      (LinearMap.funLeft ℝ ℝ (Subtype.val : {i : Fin m // y i = 0} → Fin m) ∘ₗ
        (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap) := by
    intro w
    refine ⟨WithLp.toLp 2 (Function.extend Subtype.val w 0), ?_⟩
    funext i
    exact Subtype.val_injective.extend_apply w 0 i
  have h := (LinearMap.funLeft ℝ ℝ (Subtype.val : {i : Fin m // y i = 0} → Fin m) ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    finrank_euclideanSpace, Fintype.card_fin, Fintype.card_subtype] at h
  rw [add_comm]
  exact h

/-- **Invariance of the corner index, linear form.**  Let `y` and `z` be points of `ℝ^m` and let
`A`, `B` be mutually inverse linear maps such that `A` carries inward vectors at `y` to inward
vectors at `z` and `B` carries inward vectors at `z` to inward vectors at `y`.  Then `y` and `z`
have the same number of vanishing coordinates. -/
theorem card_zero_eq_of_inward {y z : EuclideanSpace ℝ (Fin m)}
    {A B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hBA : ∀ v, B (A v) = v) (hAB : ∀ w, A (B w) = w)
    (hA : ∀ v : EuclideanSpace ℝ (Fin m), (∀ i, y i = 0 → 0 ≤ v i) → ∀ j, z j = 0 → 0 ≤ A v j)
    (hB : ∀ w : EuclideanSpace ℝ (Fin m), (∀ j, z j = 0 → 0 ≤ w j) → ∀ i, y i = 0 → 0 ≤ B w i) :
    (Finset.univ.filter fun i : Fin m => y i = 0).card =
      (Finset.univ.filter fun j : Fin m => z j = 0).card := by
  set P : ∀ u : EuclideanSpace ℝ (Fin m),
      EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ({i : Fin m // u i = 0} → ℝ) := fun u =>
    LinearMap.funLeft ℝ ℝ (Subtype.val : {i : Fin m // u i = 0} → Fin m) ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap with hP
  have hker : ∀ (u v : EuclideanSpace ℝ (Fin m)),
      v ∈ LinearMap.ker (P u) ↔ ∀ i, u i = 0 → v i = 0 := by
    intro u v
    rw [LinearMap.mem_ker]
    constructor
    · intro h i hi
      exact congrFun h ⟨i, hi⟩
    · intro h
      funext i
      exact h i.1 i.2
  -- the two derivatives carry vectors vanishing on the zero coordinates to such vectors
  have hA0 : ∀ v : EuclideanSpace ℝ (Fin m), (∀ i, y i = 0 → v i = 0) →
      ∀ j, z j = 0 → A v j = 0 := by
    intro v hv j hj
    have h1 := hA v (fun i hi => (hv i hi).ge) j hj
    have h2 := hA (-v) (fun i hi => by simp [hv i hi]) j hj
    rw [map_neg, PiLp.neg_apply] at h2
    exact le_antisymm (by linarith) h1
  have hB0 : ∀ w : EuclideanSpace ℝ (Fin m), (∀ j, z j = 0 → w j = 0) →
      ∀ i, y i = 0 → B w i = 0 := by
    intro w hw i hi
    have h1 := hB w (fun j hj => (hw j hj).ge) i hi
    have h2 := hB (-w) (fun j hj => by simp [hw j hj]) i hi
    rw [map_neg, PiLp.neg_apply] at h2
    exact le_antisymm (by linarith) h1
  have hmap : (LinearMap.ker (P y)).map A.toLinearMap = LinearMap.ker (P z) := by
    ext w
    rw [Submodule.mem_map, hker]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hA0 v ((hker y v).1 hv)
    · intro hw
      exact ⟨B w, (hker y (B w)).2 (hB0 w hw), hAB w⟩
  have hinj : Function.Injective A.toLinearMap := fun v v' h => by
    have h' : A v = A v' := h
    rw [← hBA v, ← hBA v', h']
  have hfin : Module.finrank ℝ (LinearMap.ker (P y)) = Module.finrank ℝ (LinearMap.ker (P z)) := by
    rw [← hmap]
    exact (Submodule.equivMapOfInjective A.toLinearMap hinj (LinearMap.ker (P y))).finrank_eq
  have hy : Module.finrank ℝ (LinearMap.ker (P y)) +
      (Finset.univ.filter fun i : Fin m => y i = 0).card = m := finrank_ker_add_card_zero y
  have hz : Module.finrank ℝ (LinearMap.ker (P z)) +
      (Finset.univ.filter fun j : Fin m => z j = 0).card = m := finrank_ker_add_card_zero z
  omega

/-- **Invariance of the corner index, differentiable form.**  Let `D` and `D'` be neighbourhoods
of `y` and of `φ y` in the closed quadrant of `ℝ^m`, let `φ` map `D` into `D'` and `ψ` map `D'`
into `D`, inverse to each other there, and let `φ` be differentiable at `y` within `D` and `ψ` at
`φ y` within `D'`.  Then `y` and `φ y` have the same number of vanishing coordinates. -/
theorem card_zero_eq_of_hasFDerivWithinAt
    {φ ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {A B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {y : EuclideanSpace ℝ (Fin m)} {D D' : Set (EuclideanSpace ℝ (Fin m))}
    (hyD : y ∈ D) (hD : D ∈ 𝓝[{u : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ u i}] y)
    (hD' : D' ∈ 𝓝[{u : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ u i}] (φ y))
    (hDQ : ∀ u ∈ D, ∀ i, 0 ≤ u i) (hDQ' : ∀ u ∈ D', ∀ i, 0 ≤ u i)
    (hφ : MapsTo φ D D') (hψ : MapsTo ψ D' D)
    (hψφ : ∀ u ∈ D, ψ (φ u) = u) (hφψ : ∀ u ∈ D', φ (ψ u) = u)
    (hu : UniqueDiffWithinAt ℝ D y) (hu' : UniqueDiffWithinAt ℝ D' (φ y))
    (hA : HasFDerivWithinAt φ A D y) (hB : HasFDerivWithinAt ψ B D' (φ y)) :
    (Finset.univ.filter fun i : Fin m => y i = 0).card =
      (Finset.univ.filter fun j : Fin m => φ y j = 0).card := by
  have hψy : ψ (φ y) = y := hψφ y hyD
  have hB' : HasFDerivWithinAt ψ B D' (φ y) := hB
  have hA' : HasFDerivWithinAt φ A D (ψ (φ y)) := by rw [hψy]; exact hA
  -- the chain rule and uniqueness of derivatives within `D` and `D'`
  have hBA : B.comp A = ContinuousLinearMap.id ℝ _ := by
    have h1 : HasFDerivWithinAt (ψ ∘ φ) (B.comp A) D y := hB.comp y hA hφ
    have h2 : HasFDerivWithinAt (ψ ∘ φ) (ContinuousLinearMap.id ℝ _) D y :=
      (hasFDerivWithinAt_id y D).congr (fun u hu => hψφ u hu) (hψφ y hyD)
    exact hu.eq h1 h2
  have hAB : A.comp B = ContinuousLinearMap.id ℝ _ := by
    have h1 : HasFDerivWithinAt (φ ∘ ψ) (A.comp B) D' (φ y) := hA'.comp (φ y) hB' hψ
    have h2 : HasFDerivWithinAt (φ ∘ ψ) (ContinuousLinearMap.id ℝ _) D' (φ y) :=
      (hasFDerivWithinAt_id (φ y) D').congr (fun u hu => hφψ u hu) (hφψ (φ y) (hφ hyD))
    exact hu'.eq h1 h2
  refine card_zero_eq_of_inward (A := A) (B := B)
    (fun v => by simpa using congrArg (fun L : _ →L[ℝ] _ => L v) hBA)
    (fun w => by simpa using congrArg (fun L : _ →L[ℝ] _ => L w) hAB) ?_ ?_
  · intro v hv j hj
    exact apply_nonneg_of_hasFDerivWithinAt hA (hDQ y hyD) hD (fun u hu => hDQ' _ (hφ hu)) hv hj
  · intro w hw i hi
    have hi' : ψ (φ y) i = 0 := by rw [hψy]; exact hi
    have hD2 : D ∈ 𝓝[{u : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ u i}] (ψ (φ y)) := by
      rw [hψy]; exact hD
    exact apply_nonneg_of_hasFDerivWithinAt hB (hDQ' _ (hφ hyD)) hD'
      (fun u hu => hDQ _ (hψ hu)) hw hi'

end EuclideanQuadrant

namespace OpenPartialHomeomorph

variable {m : ℕ}

/-- A transition map between corner charts that is of class `C^n` with inverse of class `C^n`,
`n ≠ 0`, preserves the number of vanishing coordinates of each point of its domain. -/
theorem card_zero_eq_of_mem_contDiffGroupoid {n : WithTop ℕ∞} (hn : n ≠ 0)
    {f : OpenPartialHomeomorph (EuclideanQuadrant m) (EuclideanQuadrant m)}
    (hf : f ∈ contDiffGroupoid n (modelWithCornersEuclideanQuadrant m)) {y : EuclideanQuadrant m}
    (hy : y ∈ f.source) :
    (Finset.univ.filter fun i : Fin m => y.1 i = 0).card =
      (Finset.univ.filter fun j : Fin m => (f y).1 j = 0).card := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hf
  obtain ⟨h1, h2⟩ := hf
  set I := modelWithCornersEuclideanQuadrant m with hI
  change ContDiffOn ℝ n (I ∘ f ∘ I.symm) (I.symm ⁻¹' f.source ∩ range I) at h1
  change ContDiffOn ℝ n (I ∘ f.symm ∘ I.symm)
    (I.symm ⁻¹' f.target ∩ range I) at h2
  have hrange : range I = {u : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ u i} :=
    range_euclideanQuadrant m
  set φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := I ∘ f ∘ I.symm with hφ
  set ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    I ∘ f.symm ∘ I.symm with hψ
  set D : Set (EuclideanSpace ℝ (Fin m)) := I.symm ⁻¹' f.source ∩ range I with hD
  set D' : Set (EuclideanSpace ℝ (Fin m)) := I.symm ⁻¹' f.target ∩ range I with hD'
  have hyD : I y ∈ D := ⟨by simpa [I.left_inv] using hy, mem_range_self y⟩
  have hφy : φ (I y) = I (f y) := by simp [hφ, I.left_inv]
  have hfyD' : I (f y) ∈ D' :=
    ⟨by simpa [I.left_inv] using f.map_source hy, mem_range_self _⟩
  have hmaps : MapsTo φ D D' := by
    intro u hu
    refine ⟨?_, mem_range_self _⟩
    show I.symm (I (f (I.symm u))) ∈ f.target
    rw [I.left_inv]
    exact f.map_source hu.1
  have hmaps' : MapsTo ψ D' D := by
    intro u hu
    refine ⟨?_, mem_range_self _⟩
    show I.symm (I (f.symm (I.symm u))) ∈ f.source
    rw [I.left_inv]
    exact f.map_target hu.1
  have hψφ : ∀ u ∈ D, ψ (φ u) = u := by
    intro u hu
    show I (f.symm (I.symm (I (f (I.symm u))))) = u
    rw [I.left_inv, f.left_inv hu.1, I.right_inv hu.2]
  have hφψ : ∀ u ∈ D', φ (ψ u) = u := by
    intro u hu
    show I (f (I.symm (I (f.symm (I.symm u))))) = u
    rw [I.left_inv, f.right_inv hu.1, I.right_inv hu.2]
  have hnhds : ∀ {s : Set (EuclideanQuadrant m)} (_ : IsOpen s) {u : EuclideanSpace ℝ (Fin m)}
      (_ : u ∈ I.symm ⁻¹' s ∩ range I),
      I.symm ⁻¹' s ∩ range I ∈
        𝓝[{u : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ u i}] u := by
    intro s hs u hu
    rw [← hrange, inter_comm]
    exact inter_mem_nhdsWithin _ ((hs.preimage I.continuous_symm).mem_nhds hu.1)
  have hQ : ∀ {s : Set (EuclideanQuadrant m)}, ∀ u ∈ I.symm ⁻¹' s ∩ range I,
      ∀ i, 0 ≤ u i := by
    intro s u hu
    have := hu.2
    rw [hrange] at this
    exact this
  have hA := ((h1.differentiableOn hn) _ hyD).hasFDerivWithinAt
  have hB := ((h2.differentiableOn hn) _ hfyD').hasFDerivWithinAt
  rw [← hφy] at hB hfyD'
  have key := EuclideanQuadrant.card_zero_eq_of_hasFDerivWithinAt hyD
    (hnhds f.open_source hyD) (hnhds f.open_target hfyD') hQ hQ hmaps hmaps' hψφ hφψ
    (I.uniqueDiffOn_preimage f.open_source _ hyD)
    (I.uniqueDiffOn_preimage f.open_target _ hfyD') hA hB
  rw [hφy] at key
  exact key

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant m) X]

/-- **Chart independence of the corner index.**  On a manifold with corners, two charts of the
maximal `C^n` atlas, `n ≠ 0`, have the same index at every common point of their domains: the
number of vanishing coordinates of the image of the point is the same in both charts. -/
theorem cornerIndex_eq_of_mem_maximalAtlas {n : WithTop ℕ∞} (hn : n ≠ 0)
    {e e' : OpenPartialHomeomorph X (EuclideanQuadrant m)}
    (he : e ∈ IsManifold.maximalAtlas (modelWithCornersEuclideanQuadrant m) n X)
    (he' : e' ∈ IsManifold.maximalAtlas (modelWithCornersEuclideanQuadrant m) n X)
    {x : X} (hx : x ∈ e.source) (hx' : x ∈ e'.source) : e.cornerIndex x = e'.cornerIndex x := by
  have hf := IsManifold.compatible_of_mem_maximalAtlas he he'
  have hy : e x ∈ (e.symm.trans e').source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨e.map_source hx, by
      show e.symm (e x) ∈ e'.source
      rw [e.left_inv hx]
      exact hx'⟩
  have key := card_zero_eq_of_mem_contDiffGroupoid hn hf hy
  have hfy : (e.symm.trans e') (e x) = e' x := by
    show e' (e.symm (e x)) = e' x
    rw [e.left_inv hx]
  rw [hfy] at key
  exact key

end OpenPartialHomeomorph
