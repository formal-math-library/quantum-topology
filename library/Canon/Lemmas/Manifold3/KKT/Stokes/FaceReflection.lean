/-
The reflection of a vertex in the offsets of its block.
-/
import Canon.Lemmas.Manifold3.KKT.Stokes.FaceShape
import Canon.Lemmas.Manifold3.KKT.Stokes.FaceLimit

/-!
# The reflection of a vertex in the offsets of its block

A vertex `v` of a finite block is moved to `a + b - v` for two members `a` and `b` of the block.
This is an involution of the offsets that keeps the places of the blocks, reverses orientation and
exchanges the differences from `v` to `a` and `b` with their signs.

## Main definitions

* `Manifold3.KKT.BlockMap.reflect`: the reflection.

## Main results

* `Manifold3.KKT.BlockMap.det_reflect`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Jacobi.PointClusters

noncomputable section

namespace Manifold3.KKT

namespace BlockMap

variable {m : ℕ} {ι : Type*} [DecidableEq ι] {cl : Option (Fin m) → ι} (f : BlockMap cl)

omit [DecidableEq ι] in
theorem offset_dilation (a : Option (Fin m)) (r : ℝ) (q : Fin m → R3) :
    f.offset a (f.dilation r q) = r • f.offset a q := by
  cases a with
  | none => simp [offset, first_none]
  | some v =>
    by_cases h : f.first (some v) = some v
    · simp [offset, h]
    · rw [offset, if_neg h, position_apply, position_apply]
      simp [dilation, h]

omit [DecidableEq ι] in
theorem offsetVector_dilation (c : Option (Fin m) × Option (Fin m)) (r : ℝ) (q : Fin m → R3) :
    f.offsetVector c (f.dilation r q) = r • f.offsetVector c q := by
  simp [offsetVector, offset_dilation, smul_sub]

omit [DecidableEq ι] in
theorem position_dilation (a : Option (Fin m)) (r : ℝ) (q : Fin m → R3) :
    position (f.first a) (f.dilation r q) = position (f.first a) q := by
  have h := f.idem a
  cases ha : f.first a with
  | none => simp [position_apply]
  | some u =>
    rw [ha] at h
    simp [position_apply, dilation, h]

omit [DecidableEq ι] in
theorem scaleMap_zero_eq {g : (Fin m → R3) → Fin m → R3} {q : Fin m → R3}
    (h : ∀ a, position (f.first a) (g q) = position (f.first a) q) :
    f.scaleMap 0 (g q) = f.scaleMap 0 q := by
  funext v
  simp [scaleMap, h]

/-- Almost all offsets have no two points of a block at one place. -/
theorem ae_block_ne : ∀ᵐ q : Fin m → R3, ∀ c ∈ f.blockPairs, f.offsetVector c q ≠ 0 := by
  refine (ae_ball_iff f.blockPairs.countable_toSet).2 fun c hc => ?_
  rw [ae_iff]
  simp only [not_not]
  obtain ⟨hc', he⟩ := Finset.mem_filter.1 hc
  obtain ⟨hne, -⟩ := (mem_clusterPairs cl).1 hc'
  refine Measure.addHaar_submodule volume
    (LinearMap.ker (f.offsetVector c : (Fin m → R3) →ₗ[ℝ] R3)) fun htop => ?_
  have hz : ∀ q, f.offsetVector c q = 0 := fun q => by
    have : q ∈ LinearMap.ker (f.offsetVector c : (Fin m → R3) →ₗ[ℝ] R3) :=
      htop ▸ Submodule.mem_top
    exact this
  have hone : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : R3) ≠ 0 := by simp
  -- one of the two is not the first of the block and can be moved alone
  obtain ⟨u, hu, hmove⟩ : ∃ u : Fin m, f.first (some u) ≠ some u ∧
      (c.1 = some u ∨ c.2 = some u) := by
    by_cases h1 : f.first c.1 = c.1
    · have h2 : f.first c.2 ≠ c.2 := fun h2 => hne (by rw [← h1, he, h2])
      obtain ⟨u, hu⟩ : ∃ u, c.2 = some u := Option.ne_none_iff_exists'.1 fun e =>
        h2 (by rw [e, first_none])
      exact ⟨u, hu ▸ h2, Or.inr hu⟩
    · obtain ⟨u, hu⟩ : ∃ u, c.1 = some u := Option.ne_none_iff_exists'.1 fun e =>
        h1 (by rw [e, first_none])
      exact ⟨u, hu ▸ h1, Or.inl hu⟩
  have hoff : ∀ a, f.offset a (Pi.single u (EuclideanSpace.single 0 1)) =
      if a = some u then (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : R3) else 0 := fun a => by
    cases a with
    | none => simp [offset, first_none]
    | some x =>
      by_cases hx : f.first (some x) = some x
      · have : x ≠ u := fun e => hu (e ▸ hx)
        simp [offset, hx, this]
      · rw [offset, if_neg hx, position_apply]
        simp [Pi.single_apply]
  have h := hz (Pi.single u (EuclideanSpace.single 0 1))
  simp only [offsetVector, sub_apply, hoff] at h
  rcases hmove with e | e
  · rw [if_pos e, if_neg fun e2 => hne (e.trans e2.symm), sub_zero] at h
    exact hone h
  · rw [if_pos e, if_neg fun e1 => hne (e1.trans e.symm), zero_sub, neg_eq_zero] at h
    exact hone h

/-- The vertex `v` moved to `a + b - v` in the offsets of its block. -/
def reflect (v a b : Fin m) : (Fin m → R3) →L[ℝ] Fin m → R3 :=
  ContinuousLinearMap.id ℝ (Fin m → R3) + (f.relShift v).comp
    (f.offsetVector (some a, some v) + f.offsetVector (some b, some v))

variable {v a b : Fin m} (hv : f.first (some v) ≠ none)
  (ha : f.first (some a) = f.first (some v)) (hb : f.first (some b) = f.first (some v))
  (hav : a ≠ v) (hbv : b ≠ v)

omit [DecidableEq ι] in
theorem position_reflect (x : Option (Fin m)) (q : Fin m → R3) :
    position (f.first x) (f.reflect v a b q) = position (f.first x) q := by
  simp [reflect, f.position_relShift]

include hv

omit [DecidableEq ι] in
theorem offsetVector_reflect {x y : Option (Fin m)} (hxy : f.first x = f.first y)
    (q : Fin m → R3) : f.offsetVector (x, y) (f.reflect v a b q) = f.offsetVector (x, y) q +
      ((if x = some v then f.offsetVector (some a, some v) q + f.offsetVector (some b, some v) q
          else 0) -
        if y = some v then f.offsetVector (some a, some v) q + f.offsetVector (some b, some v) q
          else 0) := by
  simp only [reflect, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    map_add (f.offsetVector (x, y)), f.offsetVector_relShift hv hxy]

omit hv [DecidableEq ι] in
theorem reflect_movedPart (q : Fin m → R3) :
    f.movedPart (f.reflect v a b q) = f.reflect v a b (f.movedPart q) := by
  have hmr : ∀ c, f.movedPart (f.relShift v c) = f.relShift v c := fun c => funext fun u => by
    by_cases h : f.first (some u) = some u <;> simp [movedPart, dilation, relShift, h]
  simp only [reflect, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    map_add, hmr, offsetVector, sub_apply, offset_movedPart]

include ha hb hav hbv

omit [DecidableEq ι] in
theorem reflect_reflect (q : Fin m → R3) : f.reflect v a b (f.reflect v a b q) = q := by
  have h1 := f.offsetVector_reflect (a := a) (b := b) hv ha q
  have h2 := f.offsetVector_reflect (a := a) (b := b) hv hb q
  simp only [Option.some_inj, if_neg hav, if_neg hbv, if_true, zero_sub] at h1 h2
  rw [reflect]
  simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
  rw [show q + (f.relShift v) (f.offsetVector (some a, some v) q +
    f.offsetVector (some b, some v) q) = f.reflect v a b q from rfl, h1, h2]
  have e : ∀ x y : R3, x + -(x + y) + (y + -(x + y)) = -(x + y) := fun x y => by abel
  rw [e, map_neg, reflect]
  simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
  abel

omit [DecidableEq ι] in
theorem det_reflect : (f.reflect v a b).det = -1 := by
  show LinearMap.det (LinearMap.id + (f.relShift v : R3 →ₗ[ℝ] Fin m → R3) ∘ₗ
    ((f.offsetVector (some a, some v) + f.offsetVector (some b, some v) :
      (Fin m → R3) →L[ℝ] R3) : (Fin m → R3) →ₗ[ℝ] R3)) = _
  rw [det_id_add_comp_comm]
  have e : LinearMap.id + ((f.offsetVector (some a, some v) + f.offsetVector (some b, some v) :
      (Fin m → R3) →L[ℝ] R3) : (Fin m → R3) →ₗ[ℝ] R3) ∘ₗ
        (f.relShift v : R3 →ₗ[ℝ] Fin m → R3) = (-1 : ℝ) • (LinearMap.id : R3 →ₗ[ℝ] R3) := by
    refine LinearMap.ext fun c => ?_
    simp [f.offsetVector_relShift hv ha, f.offsetVector_relShift hv hb, hav, hbv]
  rw [e, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
  norm_num

end BlockMap

end Manifold3.KKT

end
