/-
Orientations by bases and by volume forms, and their boundary orientations.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Induced
import Canon.Lemmas.Manifold.OrientedBoundary
import Canon.Lemmas.Manifold.Orientation.OfForm

/-!
# Orientations by bases and by volume forms

An orientation of a manifold is given by the positive bases of its tangent spaces or by a volume
form up to positive factors.  A volume form makes those bases positive on which it is positive.
Two forms give the same orientation exactly when they agree up to positive factors, and the
boundary orientations of the two kinds, both with an outward vector in front, agree.

## Main results

* `SharedLemmasB.OrientationForms.orientationOf`: the orientation of a volume form.
* `SharedLemmasB.OrientationForms.basis_orientation_eq_iff`: its positive bases.
* `SharedLemmasB.OrientationForms.orientationOf_eq_iff`: forms with the same orientation.
* `SharedLemmasB.OrientationForms.isInducedOnBoundary_iff`: the boundary orientations of the two
  kinds agree.
-/

open scoped Manifold ContDiff Topology
open Manifold Module

namespace SharedLemmasB.OrientationForms

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

/-- A volume form with its arguments numbered by the dimension of the model space. -/
noncomputable def topForm (α : VolumeForm I M n) (x : M) :
    TangentSpace I x [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ :=
  (α.toFun x).domDomCongr (finCongr α.finrank_eq.symm)

/-- The form with renumbered arguments is not zero. -/
theorem topForm_ne_zero (α : VolumeForm I M n) (x : M) : topForm α x ≠ 0 := fun h =>
  α.ne_zero x ((AlternatingMap.domDomCongr_eq_zero_iff _ _).1 h)

/-- The orientation of a manifold by a volume form. -/
noncomputable def orientationOf (α : VolumeForm I M n) : Manifold.Orientation I M where
  toFun x := rayOfNeZero ℝ (topForm α x) (topForm_ne_zero α x)
  locally_const := eventually_map_tangentCoordChange_rayOfNeZero _ (topForm_ne_zero α)
    fun x₀ v => ((α.contMDiffOn_coord x₀ fun i => v (Fin.cast α.finrank_eq.symm i)).contMDiffAt
      ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀))).continuousAt

/-- A basis of a tangent space is positive for the orientation of a volume form exactly when the
form is positive on it. -/
theorem basis_orientation_eq_iff (α : VolumeForm I M n) (x : M)
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) :
    b.orientation = (orientationOf α).toFun x ↔
      0 < α.toFun x fun i => b (Fin.cast α.finrank_eq.symm i) :=
  b.orientation_eq_rayOfNeZero_iff _ (topForm_ne_zero α x)

/-- Two volume forms give the same orientation exactly when they agree up to positive factors. -/
theorem orientationOf_eq_iff (α β : VolumeForm I M n) :
    orientationOf α = orientationOf β ↔
      (Quotient.mk _ α : FormOrientation I M n) = Quotient.mk _ β := by
  have key (x : M) : (orientationOf α).toFun x = (orientationOf β).toFun x ↔
      SameRay ℝ (α.toFun x) (β.toFun x) := by
    refine (ray_eq_iff (topForm_ne_zero α x) (topForm_ne_zero β x)).trans ?_
    exact SameRay.sameRay_map_iff (AlternatingMap.domDomCongrₗ ℝ (finCongr α.finrank_eq.symm))
  constructor
  · exact fun h => Quotient.sound fun x => (key x).1 (congrArg (·.toFun x) h)
  · intro h
    have h' := funext fun x => (key x).2 (Quotient.exact h x)
    revert h'
    generalize orientationOf α = o
    generalize orientationOf β = o'
    cases o
    cases o'
    rintro rfl
    rfl

end

/-- The value of an alternating form of top degree on a vector followed by the last vectors of a
basis is proportional to the value at this vector of a functional that vanishes on the last vectors
of the basis. -/
theorem mul_apply_update {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (a : V [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) (c : Basis (Fin (m + 1)) ℝ V) (ℓ : V →ₗ[ℝ] ℝ)
    (hℓ : ∀ i : Fin m, ℓ (c i.succ) = 0) (v : V) :
    ℓ (c 0) * a (Function.update c 0 v) = ℓ v * a c := by
  have key : ℓ (c 0) • a.toMultilinearMap.toLinearMap c 0 = a c • ℓ := by
    refine c.ext fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [MultilinearMap.toLinearMap_apply, mul_comm]
    · have h : a (Function.update c 0 (c j.succ)) = 0 :=
        a.map_eq_zero_of_eq _ (i := 0) (j := j.succ) (by simp [Fin.succ_ne_zero])
          (Fin.succ_ne_zero j).symm
      simp [MultilinearMap.toLinearMap_apply, hℓ, h]
  have h := LinearMap.congr_fun key v
  simpa [MultilinearMap.toLinearMap_apply, mul_comm] using h

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]

/-- The outward vector of the half-space followed by the images of tangent vectors of the
boundary. -/
noncomputable def front (f : N → M) (y : N) (w : Fin (n - 1) → TangentSpace I y) :
    Fin n → TangentSpace (𝓡∂ n) (f y) := fun j : Fin n =>
  if hj : (j : ℕ) = 0 then (-EuclideanSpace.single (⟨0, Nat.pos_of_neZero n⟩ : Fin n) (1 : ℝ) :
      TangentSpace (𝓡∂ n) (f y))
    else mfderiv I (𝓡∂ n) f y (w ⟨(j : ℕ) - 1, by omega⟩)

/-- On a basis of a tangent space of `M` with an outward vector followed by the images of a basis of
the boundary, a volume form is a positive multiple of its value on the standard outward vector
followed by these images. -/
theorem exists_apply_eq_mul_front {f : N → M} (hf : ContMDiff I (𝓡∂ n) 1 f)
    (hr : Set.range f = (𝓡∂ n).boundary M) (α : VolumeForm (𝓡∂ n) M n) (β : VolumeForm I N (n - 1))
    (h : finrank ℝ E + 1 = finrank ℝ (EuclideanSpace ℝ (Fin n))) (y : N)
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I y))
    (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡∂ n) (f y)))
    (h0 : IsOutwardPointing (𝓡∂ n) (f y) (c (Fin.cast h 0)))
    (hi : ∀ i : Fin (finrank ℝ E), c (Fin.cast h i.succ) = mfderiv I (𝓡∂ n) f y (b i)) :
    ∃ k : ℝ, 0 < k ∧ (α.toFun (f y) fun i => c (Fin.cast α.finrank_eq.symm i)) =
      k * α.toFun (f y) (front f y fun i => b (Fin.cast β.finrank_eq.symm i)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hb : (𝓡∂ (m + 1)).IsBoundaryPoint (f y) := by
    have : f y ∈ (𝓡∂ (m + 1)).boundary M := hr ▸ Set.mem_range_self y
    exact this
  let ℓ : TangentSpace (𝓡∂ (m + 1)) (f y) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin (m + 1))).toLinearMap
  let c' : Basis (Fin (m + 1)) ℝ (TangentSpace (𝓡∂ (m + 1)) (f y)) :=
    c.reindex (finCongr finrank_euclideanSpace_fin)
  have hc' (i : Fin (m + 1)) : c' i = c (Fin.cast finrank_euclideanSpace_fin.symm i) := by
    simp [c']
  have hsucc (j : Fin m) : c' j.succ =
      mfderiv I (𝓡∂ (m + 1)) f y (b (Fin.cast β.finrank_eq.symm j)) := by
    rw [hc', ← hi]
    rfl
  have hℓ (j : Fin m) : ℓ (c' j.succ) = 0 := by
    rw [hsucc]
    exact mfderiv_apply_zero_eq_zero ((hf y).mdifferentiableAt one_ne_zero)
      BoundarylessManifold.isInteriorPoint hb _
  have hneg : ℓ (c' 0) < 0 := by
    rw [hc']
    exact ((isOutwardPointing_iff_apply_zero_neg _ _).1 h0).2
  let w : Fin m → TangentSpace I y := fun i => b (Fin.cast β.finrank_eq.symm i)
  have hfront : front f y w = Function.update c' 0 (front f y w 0) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [Function.update_self]
    · rw [Function.update_of_ne (Fin.succ_ne_zero j), hsucc]
      rfl
  have hν : ℓ (front f y w 0) = -1 := by
    change (-EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) :
      EuclideanSpace ℝ (Fin (m + 1))) 0 = -1
    simp
  have key := mul_apply_update (α.toFun (f y)) c' ℓ hℓ (front f y w 0)
  rw [hν, ← hfront] at key
  refine ⟨-ℓ (c' 0), neg_pos.2 hneg, ?_⟩
  rw [show (fun i => c (Fin.cast α.finrank_eq.symm i)) = c' from funext fun i => (hc' i).symm]
  change α.toFun (f y) c' = -ℓ (c' 0) * α.toFun (f y) (front f y w)
  linarith

omit [FiniteDimensional ℝ E] [IsManifold I ∞ N] [BoundarylessManifold I N] in
/-- The value of a volume form of `M` on the standard outward vector followed by tangent vectors
of the boundary is an alternating form in these tangent vectors. -/
theorem exists_alternatingMap_eq_front (f : N → M) (α : VolumeForm (𝓡∂ n) M n) (y : N) :
    ∃ φ : TangentSpace I y [⋀^Fin (n - 1)]→ₗ[ℝ] ℝ, ∀ w, φ w = α.toFun (f y) (front f y w) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  refine ⟨((α.toFun (f y)).curryLeft (-EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)))).compLinearMap (mfderiv I (𝓡∂ (m + 1)) f y).toLinearMap,
    fun w => congrArg (α.toFun (f y)) (funext fun j => ?_)⟩
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · rfl

/-- The class of a volume form of `N` is induced on the boundary of `M` by that of a volume form
of `M` exactly when `N`, with the orientation of its form, is the oriented boundary of `M`, and
the embedding is smooth. -/
theorem isInducedOnBoundary_iff (f : N → M) (α : VolumeForm (𝓡∂ n) M n)
    (β : VolumeForm I N (n - 1)) :
    FormOrientation.IsInducedOnBoundary f (Quotient.mk _ α) (Quotient.mk _ β) ↔
      ContMDiff I (𝓡∂ n) ∞ f ∧ (orientationOf β).IsBoundary f (orientationOf α) := by
  constructor
  · rintro ⟨hf, hemb, hinj, hr, α₀, β₀, hα, hβ, hpos⟩
    have hf1 : ContMDiff I (𝓡∂ n) 1 f := hf.of_le (by exact_mod_cast le_top)
    refine ⟨hf, ?_⟩
    rw [← (orientationOf_eq_iff α₀ α).2 hα, ← (orientationOf_eq_iff β₀ β).2 hβ]
    have h : finrank ℝ E + 1 = finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [finrank_euclideanSpace_fin, β.finrank_eq]
      exact Nat.sub_add_cancel (Nat.pos_of_neZero n)
    refine ⟨hf1, hemb, hr, hinj, h, fun y b c h0 hi => ?_⟩
    obtain ⟨k, hk, hc⟩ := exists_apply_eq_mul_front hf1 hr α₀ β₀ h y b c h0 hi
    obtain ⟨l, hl, hw⟩ := hpos y
    have hw' := hw fun i => b (Fin.cast β₀.finrank_eq.symm i)
    rw [basis_orientation_eq_iff, basis_orientation_eq_iff, hc, mul_pos_iff_of_pos_left hk]
    exact ((congrArg (0 < ·) hw').trans (propext (mul_pos_iff_of_pos_left hl))).symm.to_iff
  · rintro ⟨hf, hf1, hemb, hr, hinj, h, hor⟩
    refine ⟨hf, hemb, hinj, hr, α, β, rfl, rfl, fun y => ?_⟩
    have hb : (𝓡∂ n).IsBoundaryPoint (f y) := by
      have : f y ∈ (𝓡∂ n).boundary M := hr ▸ Set.mem_range_self y
      exact this
    let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I y) := Module.finBasis ℝ E
    have hy : I.IsInteriorPoint y := BoundarylessManifold.isInteriorPoint
    obtain ⟨c, h0, hi⟩ := exists_basis_isOutwardPointing ((hf1 y).mdifferentiableAt one_ne_zero)
      hy hb (hinj y) h b
    obtain ⟨k, hk, hc⟩ := exists_apply_eq_mul_front hf1 hr α β h y b c h0 hi
    obtain ⟨φ, hφ⟩ := exists_alternatingMap_eq_front (I := I) f α y
    have hbc := hor y b c h0 hi
    rw [basis_orientation_eq_iff, basis_orientation_eq_iff, hc, mul_pos_iff_of_pos_left hk,
      ← hφ] at hbc
    let b' : Basis (Fin (n - 1)) ℝ (TangentSpace I y) := b.reindex (finCongr β.finrank_eq)
    have hb' : (fun i => b (Fin.cast β.finrank_eq.symm i)) = b' := by
      funext i
      simp [b']
    rw [hb'] at hbc
    have hβ0 : β.toFun y b' ≠ 0 := (β.toFun y).map_basis_ne_zero_iff b' |>.2 (β.ne_zero y)
    have hφ0 : φ b' ≠ 0 := by
      rw [← hb', hφ]
      intro h0'
      rw [h0', mul_zero] at hc
      refine (α.toFun (f y)).map_basis_ne_zero_iff (c.reindex (finCongr α.finrank_eq)) |>.2
        (α.ne_zero (f y)) ((congrArg (α.toFun (f y)) (funext fun i => ?_)).trans hc)
      simp
    have hφβ : φ = (φ b' / β.toFun y b') • β.toFun y := by
      refine (φ.eq_smul_basis_det b').trans (Eq.trans ?_
        (congrArg (_ • ·) ((β.toFun y).eq_smul_basis_det b').symm))
      rw [smul_smul, div_mul_cancel₀ _ hβ0]
    refine ⟨φ b' / β.toFun y b', ?_, fun w => ?_⟩
    · rcases lt_or_gt_of_ne hβ0 with hlt | hgt
      · exact div_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.1 fun hp => hlt.not_gt (hbc.2 hp)) hφ0)
          hlt
      · exact div_pos (hbc.1 hgt) hgt
    · exact (hφ w).symm.trans (congrArg (· w) hφβ)

end SharedLemmasB.OrientationForms
