/-
A circle fibration of the boundary of a solid torus extends over it unless a fibre is a meridian.
-/
import Canon.Bridge.Proofs.Topology.TorusMeridianExtension
import Canon.Manifold3.SeifertFibred
import Canon.Manifold3.TorusDecomposition.Proofs.BandFibration

/-!
# Filling a fibred torus by a fibred solid torus

Let a homeomorphism of the torus carry the circles `{u} × S¹` to a fibration of the boundary of
the solid torus `D² × S¹` by circles that wind a non-zero number of times around the core.  Then
a homeomorphism of the solid torus carries this fibration to the boundary fibres of a fibred solid
torus, so the fibration extends over the solid torus with one fibred solid torus as a piece.

The fibration differs from a linear one by a homeomorphism of the torus homotopic to the
identity.  Such a homeomorphism is isotopic to a diffeomorphism, which is isotopic to the
identity by Baer's theorem, and both isotopies extend over the solid torus.

## Main results

* `NormalSurfaces.TorusFamily.exists_homeomorph_extension_of_homotopic_id`: a homeomorphism of
  the torus homotopic to the identity extends over the solid torus.
* `NormalSurfaces.TorusFamily.exists_fibredSolidTorus_of_boundary`: the filling.
-/

open scoped Manifold ContDiff unitInterval
open Set Metric Topology SolidTorusExtension

noncomputable section

namespace NormalSurfaces.TorusFamily

/-- The end of an isotopy of the torus, read from either side, extends over the solid torus. -/
theorem exists_homeomorph_of_areIsotopic {f g : Circle × Circle ≃ₜ Circle × Circle}
    (h : Canon.AreIsotopic f g) :
    ∃ g₀ : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle, ∀ u v : Circle,
      g₀ (circleToDisc u, v) =
        (circleToDisc (g (f.symm (u, v))).1, (g (f.symm (u, v))).2) := by
  obtain ⟨F, hF1, hF0, hFe⟩ := h
  obtain ⟨g₀, -, hg₀⟩ := exists_homeomorph_of_isotopy (fun p => (F (p.1, f.symm p.2)).2)
    (by fun_prop)
    (fun t => ⟨fun x y e => f.symm.injective (congrArg Prod.snd (F.injective (Prod.ext
      ((hF1 (t, f.symm x)).trans (hF1 (t, f.symm y)).symm) e))), fun y => by
        obtain ⟨⟨s, x⟩, hx⟩ := F.surjective (t, y)
        obtain rfl : s = t := (hF1 (s, x)).symm.trans (congrArg Prod.fst hx)
        exact ⟨f x, by simp [hx]⟩⟩)
    (fun x => by simp [hF0])
  exact ⟨g₀, fun u v => by simp [hg₀, hFe]⟩

/-- A homeomorphism of the torus homotopic to the identity extends over the solid torus. -/
theorem exists_homeomorph_extension_of_homotopic_id (ψ : Circle × Circle ≃ₜ Circle × Circle)
    (h : (ψ : C(Circle × Circle, Circle × Circle)).Homotopic
      (ContinuousMap.id (Circle × Circle))) :
    ∃ g₀ : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle, ∀ u v : Circle,
      g₀ (circleToDisc u, v) = (circleToDisc (ψ (u, v)).1, (ψ (u, v)).2) := by
  obtain ⟨F, hF, hF0, hFe⟩ := exists_isotopy_of_homotopic_id ψ h
  exact exists_homeomorph_of_areIsotopic (f := Homeomorph.refl _) ⟨F, hF, hF0, hFe⟩

/-- **Filling.**  A fibration of the boundary of the solid torus by the images of the circles
`{u} × S¹` is carried by a homeomorphism of the solid torus to the boundary fibres of a fibred
solid torus, if these circles wind a non-zero number of times around the core. -/
theorem exists_fibredSolidTorus_of_boundary (φ : Circle × Circle ≃ₜ Circle × Circle)
    (hdeg : Circle.degree (ContinuousMap.snd.comp
      ((φ : C(Circle × Circle, Circle × Circle)).comp Torus.loopSnd)) ≠ 0) :
    ∃ p q : ℤ, IsCoprime p q ∧ q ≠ 0 ∧
      ∃ e : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle, ∀ x y,
        Manifold3.fibredSolidTorus p q (e (circleToDisc (φ x).1, (φ x).2))
          (e (circleToDisc (φ y).1, (φ y).2)) ↔ x.1 = y.1 := by
  obtain ⟨A, hA, -⟩ := Torus.exists_homotopic_monomialMap
    (φ : C(Circle × Circle, Circle × Circle))
  obtain ⟨B, hB, -⟩ := Torus.exists_homotopic_monomialMap
    (φ.symm : C(Circle × Circle, Circle × Circle))
  have hAB : A * B = 1 := Torus.monomialMap_homotopic_iff.1 (by
    rw [Torus.monomialMap_mul, Torus.monomialMap_one]
    have h := hA.comp hB
    rw [show (φ : C(Circle × Circle, Circle × Circle)).comp
      (φ.symm : C(Circle × Circle, Circle × Circle)) = ContinuousMap.id _ from
        ContinuousMap.ext φ.apply_symm_apply] at h
    exact h.symm)
  let U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ := ⟨A, B, hAB, mul_eq_one_comm.1 hAB⟩
  have hq : A 1 1 ≠ 0 := by
    have h11 := congrFun (Torus.loopClass_comp_of_homotopic hA Torus.loopSnd) 1
    rw [Torus.loopClass_loopSnd, Torus.loopClass_one] at h11
    intro h0
    exact hdeg (h11.trans (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0]))
  have hpq : IsCoprime (A 0 1) (A 1 1) := by
    have h := congrFun (congrFun (mul_eq_one_comm.1 hAB : B * A = 1) 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h
    exact ⟨B 1 0, B 1 1, h⟩
  -- the homeomorphism taking the fibration to the linear one
  let ψ := φ.symm.trans (Torus.monomialHomeo U)
  have hψ : (ψ : C(Circle × Circle, Circle × Circle)).Homotopic
      (ContinuousMap.id (Circle × Circle)) := by
    have h := (ContinuousMap.Homotopic.refl (Torus.monomialMap A)).comp hB
    rw [← Torus.monomialMap_mul, hAB, Torus.monomialMap_one] at h
    refine ContinuousMap.Homotopic.trans ?_ h
    rw [show (ψ : C(Circle × Circle, Circle × Circle)) = (Torus.monomialMap A).comp
      (φ.symm : C(Circle × Circle, Circle × Circle)) from
        ContinuousMap.ext fun x => by simp [ψ, Torus.monomialHomeo_apply, U]]
  obtain ⟨g₀, hg₀⟩ := exists_homeomorph_extension_of_homotopic_id ψ hψ
  refine ⟨A 0 1, A 1 1, hpq, hq, g₀, fun x y => ?_⟩
  have hψφ : ∀ z, ψ (φ z) = Torus.monomialMap A z := fun z => by
    simp [ψ, Torus.monomialHomeo_apply, U]
  -- a motion of the second coordinate is a motion along the linear fibres
  have hmove : ∀ (θ : Circle) (z : Circle × Circle), Torus.monomialMap A (z.1, θ * z.2) =
      (θ ^ A 0 1 * (Torus.monomialMap A z).1, θ ^ A 1 1 * (Torus.monomialMap A z).2) := by
    intro θ z
    simp only [Torus.monomialMap_apply, mul_zpow]
    ext <;> simp [mul_left_comm]
  simp only [hg₀, Prod.mk.eta, hψφ]
  constructor
  · rintro ⟨θ, h₁, h₂⟩
    have h : Torus.monomialMap A y = Torus.monomialMap A (x.1, θ * x.2) := by
      rw [hmove]
      exact Prod.ext (Circle.ext (by simpa [circleToDisc] using h₁)) h₂
    have hinj : Function.Injective (Torus.monomialMap A) := by
      intro a b hab
      exact (Torus.monomialHomeo U).injective (by simpa [Torus.monomialHomeo_apply, U] using hab)
    exact (congrArg Prod.fst (hinj h)).symm
  · intro hxy
    have hy : y = (x.1, (y.2 / x.2) * x.2) := Prod.ext hxy.symm (div_mul_cancel _ _).symm
    have hm := hmove (y.2 / x.2) x
    rw [← hy] at hm
    exact ⟨y.2 / x.2, by simp [circleToDisc, hm], by simp [hm]⟩

end NormalSurfaces.TorusFamily
