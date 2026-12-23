/-
A fibred product between two fibrations of a torus with one slope.
-/
import Canon.Bridge.Proofs.Topology.TorusMeridianExtension
import Canon.Lemmas.Manifold3.SeifertProduct
import Canon.Lemmas.Manifold3.ThickenedTorus
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph

/-!
# A fibred band between two circle fibrations of a torus

Two fibrations of a torus by circles with one slope are the ends of a Seifert fibration of the
product of the torus with the interval.

Route: the coordinates of the two fibrations differ by a triangular linear map and a
homeomorphism homotopic to the identity, which is isotopic to it by Baer's theorem; the isotopy
carries the product fibration.

## Main results

* `NormalSurfaces.TorusFamily.exists_isotopy_of_homotopic_id`: homotopic to the identity implies
  isotopic to it, on the torus.
* `NormalSurfaces.TorusFamily.exists_seifertFibration_band`: the fibred band.
-/

open scoped Manifold ContDiff unitInterval
open Set Topology

noncomputable section

namespace NormalSurfaces.TorusFamily

/-- A homeomorphism of the torus homotopic to the identity is the end of a level preserving
homeomorphism of the thickened torus that starts at the identity. -/
theorem exists_isotopy_of_homotopic_id (ψ : Circle × Circle ≃ₜ Circle × Circle)
    (h : (ψ : C(Circle × Circle, Circle × Circle)).Homotopic
      (ContinuousMap.id (Circle × Circle))) :
    ∃ F : I × (Circle × Circle) ≃ₜ I × (Circle × Circle), (∀ p, (F p).1 = p.1) ∧
      (∀ x, F (0, x) = (0, x)) ∧ ∀ x, F (1, x) = (1, ψ x) := by
  let e := Canon.FlatTorus.torusDiffeomorph
  obtain ⟨Φ, hΦ⟩ := Canon.exists_diffeomorph_areIsotopic
    ((e.toHomeomorph.trans ψ).trans e.toHomeomorph.symm)
  -- a diffeomorphism of the torus isotopic to `ψ`
  let φ : Circle × Circle ≃ₜ Circle × Circle :=
    (e.toHomeomorph.symm.trans Φ.toHomeomorph).trans e.toHomeomorph
  have hiso : Canon.AreIsotopic ψ φ := by
    obtain ⟨F, hF1, hF0, hFe⟩ := hΦ
    let P := (Homeomorph.refl I).prodCongr e.toHomeomorph
    exact ⟨(P.symm.trans F).trans P, fun p => by simp [P, hF1],
      fun x => by simp [P, hF0], fun x => by simp [P, hFe, φ]⟩
  obtain ⟨K, hK1, hK0, hKe⟩ := hiso
  have hhom : (φ : C(Circle × Circle, Circle × Circle)).Homotopic
      (ContinuousMap.id (Circle × Circle)) :=
    ContinuousMap.Homotopic.trans
      ⟨{ toFun := fun p => (K (unitInterval.symm p.1, p.2)).2
         continuous_toFun := by fun_prop
         map_zero_left := fun x => by simp [hKe]
         map_one_left := fun x => by simp [hK0] }⟩ h
  obtain ⟨G, hG1, hG0, hGe⟩ := Canon.areIsotopic_refl_of_homotopic_id φ
    (e.contMDiff.comp (Φ.contMDiff.comp e.symm.contMDiff))
    (e.contMDiff.comp (Φ.symm.contMDiff.comp e.symm.contMDiff)) hhom
  have hKs : ∀ p, (K.symm p).1 = p.1 := fun p => by
    rw [← hK1 (K.symm p), K.apply_symm_apply]
  refine ⟨(G.trans K.symm).trans ((Homeomorph.refl I).prodCongr ψ),
    fun p => (hKs _).trans (hG1 p), fun x => ?_, fun x => ?_⟩
  · have h0 : K.symm (0, x) = (0, ψ.symm x) := K.symm_apply_eq.2 (by simp [hK0])
    simp [hG0, h0]
  · have h1 : K.symm (1, φ x) = (1, x) := K.symm_apply_eq.2 (hKe x).symm
    simp [hGe, h1]

variable {T : Type} [TopologicalSpace T]

/-- Two parametrisations of a torus in which one loop has the class of a circle `{u} × S¹`, up
to sign, give fibrations of the ends of the thickened torus by these circles, and these extend to
a Seifert fibration of the thickened torus with fibres in the levels. -/
theorem exists_seifertFibration_band (h₀ h₁ : Circle × Circle ≃ₜ T) (γ : C(Circle, T))
    (hγ₀ : Torus.loopClass ((h₀.symm : C(T, Circle × Circle)).comp γ) = ![0, 1] ∨
      Torus.loopClass ((h₀.symm : C(T, Circle × Circle)).comp γ) = -![0, 1])
    (hγ₁ : Torus.loopClass ((h₁.symm : C(T, Circle × Circle)).comp γ) = ![0, 1] ∨
      Torus.loopClass ((h₁.symm : C(T, Circle × Circle)).comp γ) = -![0, 1]) :
    ∃ S : Manifold3.SeifertFibration (I × T),
      (∀ a b, S.fibres.r (0, h₀ a) (0, h₀ b) ↔ a.1 = b.1) ∧
        (∀ a b, S.fibres.r (1, h₁ a) (1, h₁ b) ↔ a.1 = b.1) ∧
          ∀ x y, S.fibres.r x y → x.1 = y.1 := by
  set g := h₁.trans h₀.symm with hg
  obtain ⟨A, hA, -⟩ := Torus.exists_homotopic_monomialMap
    (g : C(Circle × Circle, Circle × Circle))
  obtain ⟨B, hB, -⟩ := Torus.exists_homotopic_monomialMap
    (g.symm : C(Circle × Circle, Circle × Circle))
  have hAB : A * B = 1 := Torus.monomialMap_homotopic_iff.1 (by
    rw [Torus.monomialMap_mul, Torus.monomialMap_one]
    have h := hA.comp hB
    rw [show (g : C(Circle × Circle, Circle × Circle)).comp
      (g.symm : C(Circle × Circle, Circle × Circle)) = ContinuousMap.id _ from
        ContinuousMap.ext g.apply_symm_apply] at h
    exact h.symm)
  let U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ := ⟨A, B, hAB, mul_eq_one_comm.1 hAB⟩
  -- the linear part fixes the slope
  have h01 : A 0 1 = 0 := by
    have h := Torus.loopClass_comp_of_homotopic hA ((h₁.symm : C(T, Circle × Circle)).comp γ)
    rw [show (g : C(Circle × Circle, Circle × Circle)).comp
        ((h₁.symm : C(T, Circle × Circle)).comp γ) = (h₀.symm : C(T, Circle × Circle)).comp γ from
      ContinuousMap.ext fun z => by simp [hg]] at h
    have h0 := congrFun h 0
    rcases hγ₁ with e₁ | e₁ <;> rcases hγ₀ with e₀ | e₀ <;> rw [e₁, e₀] at h0 <;>
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0.symm
  have h00 : A 0 0 = 1 ∨ A 0 0 = -1 := by
    refine Int.eq_one_or_neg_one_of_mul_eq_one (v := B 0 0) ?_
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h01] using congrFun (congrFun hAB 0) 0
  let M := Torus.monomialHomeo U
  have hM : ∀ a b, (M a).1 = (M b).1 ↔ a.1 = b.1 := fun a b => by
    rcases h00 with e | e <;>
      simp [M, Torus.monomialHomeo_apply, Torus.monomialMap_apply, U, h01, e]
  -- the rest is isotopic to the identity
  obtain ⟨F, hF1, hF0, hFe⟩ := exists_isotopy_of_homotopic_id (M.symm.trans g) (by
    have hBm : (M.symm : C(Circle × Circle, Circle × Circle)) = Torus.monomialMap B :=
      ContinuousMap.ext fun x => M.symm_apply_eq.2 (by
        simp [M, Torus.monomialHomeo_apply, U, ← ContinuousMap.comp_apply,
          ← Torus.monomialMap_mul, hAB, Torus.monomialMap_one])
    have h := hA.comp (ContinuousMap.Homotopic.refl (Torus.monomialMap B))
    rw [← Torus.monomialMap_mul, hAB, Torus.monomialMap_one, ← hBm] at h
    exact h)
  let Φ : I × (Circle × Circle) ≃ₜ I × T :=
    (((Homeomorph.refl I).prodCongr M).trans F).trans ((Homeomorph.refl I).prodCongr h₀)
  let R : (Circle × I) × Circle ≃ₜ I × (Circle × Circle) :=
    ((Homeomorph.prodComm Circle I).prodCongr (Homeomorph.refl Circle)).trans
      (Homeomorph.prodAssoc I Circle Circle)
  let P := Manifold3.SeifertFibration.prodCircle Manifold3.ThickenedTorus.hasDiscNhds_annulus
    Manifold3.ThickenedTorus.isOrientableManifold
  have hlev : ∀ z, (R.trans Φ z).1 = z.1.2 := fun z => by
    simp [R, Φ, Homeomorph.prodAssoc, hF1]
  refine ⟨P.map (R.trans Φ), fun a b => ?_, fun a b => ?_, fun x y h => ?_⟩
  · have key : ∀ c, (R.trans Φ).symm (0, h₀ c) = (((M.symm c).1, 0), (M.symm c).2) := fun c =>
      (R.trans Φ).symm_apply_eq.2 (by simp [R, Φ, Homeomorph.prodAssoc, hF0])
    change ((R.trans Φ).symm (0, h₀ a)).1 = ((R.trans Φ).symm (0, h₀ b)).1 ↔ _
    rw [key, key, Prod.ext_iff, and_iff_left rfl, ← hM, M.apply_symm_apply, M.apply_symm_apply]
  · have key : ∀ c, (R.trans Φ).symm (1, h₁ c) = ((c.1, 1), c.2) := fun c =>
      (R.trans Φ).symm_apply_eq.2 (by simp [R, Φ, Homeomorph.prodAssoc, hFe, hg])
    change ((R.trans Φ).symm (1, h₁ a)).1 = ((R.trans Φ).symm (1, h₁ b)).1 ↔ _
    rw [key, key, Prod.ext_iff, and_iff_left rfl]
  · rw [← (R.trans Φ).apply_symm_apply x, ← (R.trans Φ).apply_symm_apply y, hlev, hlev]
    exact congrArg Prod.snd (h : ((R.trans Φ).symm x).1 = ((R.trans Φ).symm y).1)

end NormalSurfaces.TorusFamily
