/-
Singular curves under diffeomorphisms of space.
-/
import Canon.Lemmas.PLAlexander.Plane
import Canon.Lemmas.Vassiliev.RegularDir
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Singular curves under diffeomorphisms that commute with the translations along a direction

The image of a singular closed curve of `ℝ³` under a diffeomorphism is a singular closed curve
with the same parameters of the double points.  If the diffeomorphism commutes with the
translations along a direction `e`, it carries a curve for which `e` is regular to such a curve.

## Main results

* `Vassiliev.IsSingCurve.comp_diffeo`, `Vassiliev.IsSingCurve.comp_diffeomorph`: the image of a
  singular curve.
* `Vassiliev.IsRegularDir.comp_diffeo`, `Vassiliev.IsRegularDir.comp_diffeomorph`: the image of a
  singular curve with a regular direction.
-/

open scoped ContDiff Manifold

namespace Vassiliev

variable {k : ℕ}

open PolyLink (R3)

/-- The velocity of the image of a curve under a smooth map. -/
theorem deriv_comp_smooth {Ψ : R3 → R3} (hΨ : ContDiff ℝ ∞ Ψ) {κ : ℝ → R3}
    (hκ : ContDiff ℝ ∞ κ) (t : ℝ) :
    deriv (Ψ ∘ κ) t = fderiv ℝ Ψ (κ t) (deriv κ t) :=
  fderiv_comp_deriv t ((hΨ.differentiable (by simp)) _) ((hκ.differentiable (by simp)) t)

/-- The images of linearly independent vectors under an injective linear map. -/
theorem linearIndependent_pair_map {D : R3 →L[ℝ] R3} (hD : Function.Injective D) {x y : R3}
    (h : LinearIndependent ℝ ![x, y]) : LinearIndependent ℝ ![D x, D y] := by
  have h1 := h.map' (D : R3 →ₗ[ℝ] R3) (LinearMap.ker_eq_bot.2 hD)
  have h2 : (⇑(D : R3 →ₗ[ℝ] R3) ∘ ![x, y]) = ![D x, D y] := by
    funext i
    fin_cases i <;> rfl
  rwa [h2] at h1

/-- The images of three linearly independent vectors under an injective linear map. -/
theorem linearIndependent_triple_map {D : R3 →L[ℝ] R3} (hD : Function.Injective D) {x y z : R3}
    (h : LinearIndependent ℝ ![x, y, z]) : LinearIndependent ℝ ![D x, D y, D z] := by
  have h1 := h.map' (D : R3 →ₗ[ℝ] R3) (LinearMap.ker_eq_bot.2 hD)
  have h2 : (⇑(D : R3 →ₗ[ℝ] R3) ∘ ![x, y, z]) = ![D x, D y, D z] := by
    funext i
    fin_cases i <;> rfl
  rwa [h2] at h1

/-- **The image of a singular curve under a diffeomorphism** is a singular curve with the same
parameters of the double points. -/
theorem IsSingCurve.comp_diffeo {κ : ℝ → R3} {a b : Fin k → ℝ} (hκ : IsSingCurve κ a b)
    {Ψ : R3 → R3} (hΨ : ContDiff ℝ ∞ Ψ) (hinj : Function.Injective Ψ)
    (hD : ∀ x, Function.Injective (fderiv ℝ Ψ x)) : IsSingCurve (Ψ ∘ κ) a b := by
  obtain ⟨h1, h2, h3, h4⟩ := hκ
  refine ⟨hΨ.comp h1, fun t => ?_, fun s t => ?_, fun j => ?_⟩
  · rw [deriv_comp_smooth hΨ h1]
    intro h0
    exact h2 t (hD _ (by rw [h0, map_zero]))
  · rw [← h3 s t]
    exact hinj.eq_iff
  · rw [deriv_comp_smooth hΨ h1, deriv_comp_smooth hΨ h1]
    have hab : κ (a j) = κ (b j) :=
      (h3 (a j) (b j)).2 (Or.inr ⟨j, Or.inl ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩⟩)
    rw [← hab]
    exact linearIndependent_pair_map (hD _) (h4 j)

/-- The differential of a map that commutes with the translations along `e` fixes `e`. -/
theorem fderiv_apply_dir {Ψ : R3 → R3} (hΨ : ContDiff ℝ ∞ Ψ) {e : R3}
    (he : ∀ (x : R3) (r : ℝ), Ψ (x + r • e) = Ψ x + r • e) (x : R3) : fderiv ℝ Ψ x e = e := by
  have hd : DifferentiableAt ℝ Ψ x := (hΨ.differentiable (by simp)) x
  rw [← hd.lineDeriv_eq_fderiv]
  unfold lineDeriv
  simp only [he x]
  have : HasDerivAt (fun t : ℝ => Ψ x + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (Ψ x)
  exact this.deriv

/-- The differential of a map that commutes with the translations along `e` is the same at all
points of a line in the direction `e`. -/
theorem fderiv_add_dir {Ψ : R3 → R3} {e : R3}
    (he : ∀ (x : R3) (r : ℝ), Ψ (x + r • e) = Ψ x + r • e) (x : R3) (r : ℝ) :
    fderiv ℝ Ψ (x + r • e) = fderiv ℝ Ψ x := by
  have h1 : (fun y => Ψ (y + r • e)) = fun y => Ψ y + r • e := funext fun y => he y r
  have h2 : fderiv ℝ (fun y => Ψ (y + r • e)) x = fderiv ℝ Ψ (x + r • e) :=
    fderiv_comp_add_right (r • e)
  rw [← h2, h1, fderiv_add_const]

/-- **The image of a singular curve with a regular direction** under a diffeomorphism that
commutes with the translations along the direction has the same regular direction. -/
theorem IsRegularDir.comp_diffeo {κ : ℝ → R3} {a b : Fin k → ℝ} {e : R3}
    (hκ : IsSingCurve κ a b) (hreg : IsRegularDir κ a b e)
    {Ψ : R3 → R3} (hΨ : ContDiff ℝ ∞ Ψ) (hinj : Function.Injective Ψ)
    (hD : ∀ x, Function.Injective (fderiv ℝ Ψ x))
    (he : ∀ (x : R3) (r : ℝ), Ψ (x + r • e) = Ψ x + r • e) :
    IsRegularDir (Ψ ∘ κ) a b e := by
  obtain ⟨h1, h2, h3, h4⟩ := hκ
  obtain ⟨r1, r2, r3, r4, r5⟩ := hreg
  have hdiff : ∀ s t (r : ℝ), (Ψ ∘ κ) s - (Ψ ∘ κ) t = r • e ↔ κ s - κ t = r • e := by
    intro s t r
    simp only [Function.comp_apply]
    constructor
    · intro h
      have h5 : Ψ (κ s) = Ψ (κ t + r • e) := by
        rw [he, ← h]; abel
      rw [hinj h5]; abel
    · intro h
      have h5 : κ s = κ t + r • e := by rw [← h]; abel
      rw [h5, he]; abel
  refine ⟨fun t => ?_, fun j => ?_, fun s t r hr hst => ?_, fun s j r hr => ?_,
    fun s t u r r' hr hr' hrr hst => ?_⟩
  · rw [deriv_comp_smooth hΨ h1]
    have h6 := linearIndependent_pair_map (hD (κ t)) (r1 t)
    rwa [fderiv_apply_dir hΨ he] at h6
  · rw [deriv_comp_smooth hΨ h1, deriv_comp_smooth hΨ h1]
    have hab : κ (a j) = κ (b j) :=
      (h3 (a j) (b j)).2 (Or.inr ⟨j, Or.inl ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩⟩)
    rw [← hab]
    have h6 := linearIndependent_triple_map (hD (κ (a j))) (r2 j)
    rwa [fderiv_apply_dir hΨ he] at h6
  · have hst' := (hdiff s t r).1 hst
    rw [deriv_comp_smooth hΨ h1, deriv_comp_smooth hΨ h1]
    have h5 : κ s = κ t + r • e := by rw [← hst']; abel
    rw [h5, fderiv_add_dir he]
    have h6 := linearIndependent_triple_map (hD (κ t)) (r3 s t r hr hst')
    rwa [fderiv_apply_dir hΨ he] at h6
  · intro h
    exact r4 s j r hr ((hdiff s (a j) r).1 h)
  · intro h
    exact r5 s t u r r' hr hr' hrr ((hdiff s t r).1 hst) ((hdiff t u r').1 h)

/-- A linear map of positive determinant is injective. -/
theorem injective_of_det_pos {D : R3 →L[ℝ] R3} (h : 0 < D.det) : Function.Injective D := by
  have h2 : Function.Injective (D.toContinuousLinearEquivOfDetNeZero h.ne') :=
    ContinuousLinearEquiv.injective _
  exact h2

/-- The image of a singular curve under an orientation-preserving diffeomorphism of 3-space. -/
theorem IsSingCurve.comp_diffeomorph {κ : ℝ → R3} {a b : Fin k → ℝ} (hκ : IsSingCurve κ a b)
    (Ψ : R3 ≃ₘ^∞⟮𝓘(ℝ, R3), 𝓘(ℝ, R3)⟯ R3) (hdet : ∀ x, 0 < (fderiv ℝ Ψ x).det) :
    IsSingCurve (Ψ ∘ κ) a b :=
  hκ.comp_diffeo (contMDiff_iff_contDiff.1 Ψ.contMDiff) Ψ.injective
    fun x => injective_of_det_pos (hdet x)

/-- The image of a singular curve with a regular direction `e` under an orientation-preserving
diffeomorphism of 3-space that commutes with the translations along `e`. -/
theorem IsRegularDir.comp_diffeomorph {κ : ℝ → R3} {a b : Fin k → ℝ} {e : R3}
    (hκ : IsSingCurve κ a b) (hreg : IsRegularDir κ a b e)
    (Ψ : R3 ≃ₘ^∞⟮𝓘(ℝ, R3), 𝓘(ℝ, R3)⟯ R3) (hdet : ∀ x, 0 < (fderiv ℝ Ψ x).det)
    (he : ∀ (x : R3) (r : ℝ), Ψ (x + r • e) = Ψ x + r • e) : IsRegularDir (Ψ ∘ κ) a b e :=
  hreg.comp_diffeo hκ (contMDiff_iff_contDiff.1 Ψ.contMDiff) Ψ.injective
    (fun x => injective_of_det_pos (hdet x)) he

end Vassiliev
