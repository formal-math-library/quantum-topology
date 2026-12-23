/-
The chamber of small perturbations and the wall.
-/
import Canon.Lemmas.SeibergWitten.CurvatureAffine
import Canon.Lemmas.SeibergWitten.HalfTurnPillowWallPoint
import Canon.Lemmas.SeibergWitten.HalfTurnWallClass
import Canon.SeibergWitten.SmallPerturbation

/-!
# The chamber of small perturbations and the wall

The chamber of small perturbations (`SeibergWitten.smallPerturbations`) is described by the
wall, the set of the closed two-forms which are not restricted perturbations.

* `SeibergWitten.mem_smallPerturbations_iff_of_notMem_restrictedPerturbations`: for a point `w`
  of the wall, a closed form `η` is small if and only if the zero form lies off the wall and
  `η + s • w` lies on the wall for some `s > 0`.
* `SeibergWitten.smallPerturbations_eq_of_restrictedPerturbations_eq`: two frames and fields
  with the same closed forms, the same restricted perturbations and a point on the wall have
  the same small perturbations.
* `SeibergWitten.mem_smallPerturbations_iff_of_wall_eq_affine`: where the wall is an affine
  hyperplane `p = a` with `a ≠ 0`, the small perturbations are the closed forms with
  `p η / a < 1`.
* `SeibergWitten.mem_smallPerturbations_halfTurn_iff_of_homologous_pillowField`: on the
  half-turn manifold, for the class of the pillowcase field, the small perturbations are the
  closed forms whose period is less than the integral of the Jacobian of the field, for every
  positively oriented frame and every smooth field of the class.
-/

open Set Manifold MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten

section General

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {u : (x : M) → TangentSpace I x}
  {k : ℕ}

/-- **Small perturbations and the wall.**  Let `w` be a point of the wall: a closed two-form of
class `L²_k` which is not a restricted perturbation, so that `F_B + i w = 0` for a gauge field
`B` and the class of `w` is minus the class of `F_A / i`.  A two-form `η` is a small
perturbation if and only if it is closed of class `L²_k`, the zero form lies off the wall, and
`η + s • w` lies on the wall for some `s > 0`: the class of `F_A + i η` is then `s` times the
class of `F_A`. -/
theorem mem_smallPerturbations_iff_of_notMem_restrictedPerturbations
    {w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hw : w ∈ closedTwoForms he k)
    (hw' : w ∉ restrictedPerturbations he u k)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ smallPerturbations he u k ↔
      η ∈ closedTwoForms he k ∧
        (0 : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) ∈ restrictedPerturbations he u k ∧
        ∃ s : ℝ, 0 < s ∧ η + s • w ∉ restrictedPerturbations he u k := by
  obtain ⟨b, hb⟩ : ∃ b : ↥(frameSobolevJets (Fin 3 → ℝ) he), ∀ᵐ x ∂frameVolume e, ∀ i : Fin 3,
      curvature he u x (b.1 x).1 (b.1 x).2 (i + 1) (i + 2)
        + w x ![e (i + 1) x, e (i + 2) x] = 0 := by
    by_contra hne
    exact hw' ⟨hw, hne⟩
  constructor
  · rintro ⟨hη, h0, s, hs, a, a', h⟩
    refine ⟨hη, h0, s, hs, fun hP => hP.2 ?_⟩
    obtain ⟨c, hc⟩ := exists_frameSobolevJets_mul_curvature_eq he u a a' b a
      (c₁ := 1) (c₂ := -s) (c₃ := s) (c₄ := 0) (by
        intro h1
        linarith)
    refine ⟨c, ?_⟩
    filter_upwards [h, hb, hc] with x hx hbx hcx i
    have e₁ := hx i
    have e₂ := hbx i
    have e₃ := hcx (i + 1) (i + 2)
    change _ + (η x ![e (i + 1) x, e (i + 2) x] + s * w x ![e (i + 1) x, e (i + 2) x]) = 0
    linear_combination e₃ + e₁ + s * e₂
  · rintro ⟨hη, h0, s, hs, hn⟩
    have hcl : η + s • w ∈ closedTwoForms he k := by
      have h1 := smul_add_smul_mem_closedTwoForms 1 s hη hw
      rwa [one_smul] at h1
    obtain ⟨c, hc⟩ : ∃ c : ↥(frameSobolevJets (Fin 3 → ℝ) he), ∀ᵐ x ∂frameVolume e,
        ∀ i : Fin 3, curvature he u x (c.1 x).1 (c.1 x).2 (i + 1) (i + 2)
          + (η + s • w) x ![e (i + 1) x, e (i + 2) x] = 0 := by
      by_contra hne
      exact hn ⟨hcl, hne⟩
    refine ⟨hη, h0, s, hs, c, b, ?_⟩
    filter_upwards [hb, hc] with x hbx hcx i
    have e₁ := hbx i
    have e₂ := hcx i
    change _ + (η x ![e (i + 1) x, e (i + 2) x] + s * w x ![e (i + 1) x, e (i + 2) x]) = 0
      at e₂
    linear_combination e₂ - s * e₁

/-- **The small perturbations are determined by the wall.**  Two frames and vector fields, in
Sobolev classes `k` and `k'`, which have the same closed two-forms and the same restricted
perturbations, with a point on the wall, have the same small perturbations. -/
theorem smallPerturbations_eq_of_restrictedPerturbations_eq
    {e' : Fin 3 → (x : M) → TangentSpace I x}
    {he' : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
    {u' : (x : M) → TangentSpace I x} {k' : ℕ}
    (hc : closedTwoForms he k = closedTwoForms he' k')
    (hP : restrictedPerturbations he u k = restrictedPerturbations he' u' k')
    {w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hw : w ∈ closedTwoForms he k)
    (hw' : w ∉ restrictedPerturbations he u k) :
    smallPerturbations he u k = smallPerturbations he' u' k' := by
  ext η
  rw [mem_smallPerturbations_iff_of_notMem_restrictedPerturbations hw hw',
    mem_smallPerturbations_iff_of_notMem_restrictedPerturbations (hc ▸ hw) (hP ▸ hw'), hc, hP]

/-- **The chamber of small perturbations as a half-space.**  Suppose that the wall is the affine
hyperplane `p = a` of the space of closed two-forms of the Sobolev class, with `a ≠ 0`, so that
it does not pass through zero: a function `p` on two-forms with `p 0 = 0` is such that a closed
form is a restricted perturbation exactly when `p η ≠ a`, and `p (η + s • w) = p η + s * a` for
the closed forms `η`, the real numbers `s` and a closed form `w`, which then lies on the wall.
Then the small perturbations are the closed forms `η` with `p η / a < 1`: the class of
`F_A + i η` is the multiple `1 - p η / a` of the class of `F_A`. -/
theorem mem_smallPerturbations_iff_of_wall_eq_affine
    (p : ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) → ℝ) {a : ℝ} (ha : a ≠ 0)
    (h0 : p 0 = 0)
    (hwall : ∀ b ∈ closedTwoForms he k, b ∈ restrictedPerturbations he u k ↔ p b ≠ a)
    {w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hw : w ∈ closedTwoForms he k)
    (hline : ∀ b ∈ closedTwoForms he k, ∀ s : ℝ, p (b + s • w) = p b + s * a)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ smallPerturbations he u k ↔ η ∈ closedTwoForms he k ∧ p η / a < 1 := by
  have hz : (0 : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) ∈ closedTwoForms he k := by
    have h := sub_mem_closedTwoForms hw hw
    rwa [sub_self] at h
  have hpw : p w = a := by
    have h := hline 0 hz 1
    rwa [one_smul, zero_add, h0, zero_add, one_mul] at h
  have hw' : w ∉ restrictedPerturbations he u k := fun h => (hwall w hw).1 h hpw
  have h0P : (0 : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) ∈
      restrictedPerturbations he u k := (hwall 0 hz).2 (by rw [h0]; exact ha.symm)
  rw [mem_smallPerturbations_iff_of_notMem_restrictedPerturbations hw hw']
  refine and_congr_right fun hη => ?_
  have hcl : ∀ s : ℝ, η + s • w ∈ closedTwoForms he k := fun s => by
    have h1 := smul_add_smul_mem_closedTwoForms 1 s hη hw
    rwa [one_smul] at h1
  constructor
  · rintro ⟨-, s, hs, hn⟩
    have h1 : p (η + s • w) = a := by
      by_contra hne
      exact hn ((hwall _ (hcl s)).2 hne)
    rw [hline η hη s] at h1
    have h2 : p η / a = 1 - s := by
      field_simp
      linarith
    rw [h2]
    linarith
  · intro h
    refine ⟨h0P, 1 - p η / a, by linarith, fun hP => (hwall _ (hcl _)).1 hP ?_⟩
    rw [hline η hη]
    field_simp
    ring

end General

section HalfTurn

/-- **The small perturbations of the pillowcase field of the half-turn manifold.**  The
half-turn manifold is a closed three-manifold with first Betti number one, and the class of the
spin-c structure of its pillowcase field is not torsion.  For this spin-c structure, with the
twisted frame `e`, the small perturbations are the closed two-forms of the Sobolev class whose
period, the integral of `η (e 1, e 2)`, is less than the integral of the Jacobian of the
direction of the field, a positive number: an open half-space, bounded by the wall. -/
theorem mem_smallPerturbations_halfTurnPillowField_iff_integral_lt
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) (k : ℕ)
    (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ smallPerturbations hframe halfTurnPillowField k ↔
      η ∈ closedTwoForms hframe k ∧
        ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame <
          ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame := by
  have hω := frameTwoForm_halfTurnPillowJacobian_mem_closedTwoForms hframe k
  have ha := integral_halfTurnPillowJacobian_pos
  have hJ : Integrable halfTurnPillowJacobian (frameVolume HalfTurn.frame) :=
    contMDiff_halfTurnPillowJacobian.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hωa : ∀ Q : HalfTurn, frameTwoForm hframe
      (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0) Q
        ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] = halfTurnPillowJacobian Q := by
    intro Q
    have h1 := frameTwoForm_apply_succ hframe
      (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0) Q 0
    simp only [if_true] at h1
    exact h1
  rw [mem_smallPerturbations_iff_of_wall_eq_affine
    (fun η => ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame)
    ha.ne' (integral_zero _ _)
    (fun b hb => by
      rw [mem_restrictedPerturbations_halfTurnPillowField_iff]
      exact and_iff_right hb) hω
    (fun b hb s => by
      have h1 : (fun Q => (b + s • frameTwoForm hframe
          (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0)) Q
            ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]) = fun Q =>
          b Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] + s * halfTurnPillowJacobian Q := by
        funext Q
        rw [← hωa Q]
        rfl
      rw [h1, integral_add (integrable_apply_halfTurn hb 1 2) (hJ.const_mul s),
        integral_const_mul])]
  exact and_congr_right fun _ => div_lt_one ha

/-- **The small perturbations of the class of the pillowcase field, for every frame and
field.**  On the half-turn manifold with its standard orientation, let `e'` be a smooth frame,
positively oriented at every point, orthonormal for any metric, and `u` a smooth vector field
without zeros homologous to the pillowcase field.  The chamber of small perturbations for `e'`
and `u` is the one for the twisted frame and the pillowcase field: it depends on the
orientation and the smooth Euler structure only. -/
theorem smallPerturbations_halfTurn_eq_of_homologous_pillowField
    {e' : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (ho' : ∀ Q, ((he'.toBasisAt (mem_univ Q)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = HalfTurn.orientation.toFun Q)
    {u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn))) (hu0 : ∀ Q, u Q ≠ 0)
    (h : SmoothEulerStructure.Homologous (𝓡 3) u halfTurnPillowField) (k : ℕ) :
    smallPerturbations he' u k =
      smallPerturbations HalfTurn.isLocalFrameOn_frame halfTurnPillowField k := by
  have hframe := HalfTurn.isLocalFrameOn_frame
  have hP := restrictedPerturbations_halfTurn_eq_of_homologous he' ho' hu hu0
    contMDiff_halfTurnPillowField halfTurnPillowField_ne_zero h k
  have hc := closedTwoForms_eq_of_frames he' hframe k
  have hω := frameTwoForm_halfTurnPillowJacobian_mem_closedTwoForms hframe k
  have hω' := frameTwoForm_halfTurnPillowJacobian_notMem_restrictedPerturbations hframe k
  exact smallPerturbations_eq_of_restrictedPerturbations_eq hc hP (hc ▸ hω) (hP ▸ hω')

/-- **The small perturbations of the class of the pillowcase field: an open half-space.**  On
the half-turn manifold with its standard orientation, let `e'` be a smooth frame, positively
oriented at every point, and `u` a smooth vector field without zeros homologous to the
pillowcase field.  A two-form is a small perturbation for `e'` and `u` if and only if it is a
closed two-form of the Sobolev class for the twisted frame `e` whose period, the integral of
`η (e 1, e 2)`, is less than the integral of the Jacobian of the direction of the pillowcase
field. -/
theorem mem_smallPerturbations_halfTurn_iff_of_homologous_pillowField
    {e' : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (ho' : ∀ Q, ((he'.toBasisAt (mem_univ Q)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = HalfTurn.orientation.toFun Q)
    {u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn))) (hu0 : ∀ Q, u Q ≠ 0)
    (h : SmoothEulerStructure.Homologous (𝓡 3) u halfTurnPillowField) (k : ℕ)
    (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ smallPerturbations he' u k ↔
      η ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k ∧
        ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame <
          ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame := by
  rw [smallPerturbations_halfTurn_eq_of_homologous_pillowField he' ho' hu hu0 h k,
    mem_smallPerturbations_halfTurnPillowField_iff_integral_lt]

end HalfTurn

end SeibergWitten
