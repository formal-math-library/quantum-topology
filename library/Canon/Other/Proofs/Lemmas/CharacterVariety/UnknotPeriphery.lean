import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Lemmas.Knot.Unknot.Group
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Class
import Canon.Other.Proofs.Lemmas.Manifold.StandardTubeOrientation
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The peripheral pair of the unknot

The standard tube about the great circle is Seifert framed and orientation preserving, its
longitude is trivial in the group of the complement and its meridian takes every diagonal value
in representations into `SL(2, ℂ)`.
-/

noncomputable section

open scoped MatrixGroups
open Matrix Topology

namespace Canon.UnknotPeriphery

/-- The complement of the core of the standard tube is the open solid torus. -/
def unknotComplement : Circle × ℂ ≃ₜ ↥(tubeCore standardTube)ᶜ :=
  standardCircleComplHomeomorph.trans
    (Homeomorph.setCongr (congrArg Compl.compl tubeCore_standardTube.symm))

theorem meridianLoop_eq (w : Circle) :
    unknotComplement (w, 1) = isTube_standardTube.meridianLoop w := by
  apply Subtype.ext
  show planeSwap (standardTubeMap (w, 1)) = standardTubeMap (1, (w : ℂ))
  ext i
  fin_cases i <;> simp [planeSwap, standardTubeMap, SphereThree.mk']

theorem longitudeLoop_eq :
    isTube_standardTube.longitudeLoop =
      (ContinuousMap.mk fun w : ℂ => unknotComplement (1, w)).comp
        (ContinuousMap.mk fun z : Circle => (z : ℂ)) := by
  refine ContinuousMap.ext fun z => Subtype.ext ?_
  show standardTubeMap (z, (1 : Circle)) = planeSwap (standardTubeMap (1, (z : ℂ)))
  ext i
  fin_cases i <;> simp [planeSwap, standardTubeMap, SphereThree.mk']

theorem longitudeClass_eq_one : isTube_standardTube.longitudeClass = 1 := by
  show curveClass isTube_standardTube.longitudeLoop = 1
  have key : ∀ γ : C(Circle, ↥(tubeCore standardTube)ᶜ),
      γ = (ContinuousMap.mk fun w : ℂ => unknotComplement (1, w)).comp
        (ContinuousMap.mk fun z : Circle => (z : ℂ)) → curveClass γ = 1 := by
    rintro γ rfl
    have h : curveClass (ContinuousMap.mk fun z : Circle => (z : ℂ)) = 1 := Subsingleton.elim _ _
    exact (congrArg (FundamentalGroup.map
      (ContinuousMap.mk fun w : ℂ => unknotComplement (1, w)) _) h).trans (map_one _)
  exact key _ longitudeLoop_eq

theorem isSeifertFramed_standardTube : IsSeifertFramed standardTube :=
  ⟨isTube_standardTube, by
    rw [longitudeLoop_eq]
    exact isNullHomologousCurve_of_factor _ _⟩

theorem isOrientationPreservingTube_standardTube : IsOrientationPreservingTube standardTube :=
  ⟨standardTubeMap, isOpenEmbedding_standardTubeMap, fun _ => rfl,
    fun v _ => isOrientationPreservingAt_standardTubeChart v⟩

theorem diag_exp_mul (x y : ℂ) :
    (!![Complex.exp (x + y), 0; 0, Complex.exp (-(x + y))] : Matrix (Fin 2) (Fin 2) ℂ) =
      !![Complex.exp x, 0; 0, Complex.exp (-x)] * !![Complex.exp y, 0; 0, Complex.exp (-y)] := by
  rw [mul_fin_two, neg_add, Complex.exp_add, Complex.exp_add]
  simp

theorem exists_hom_exp : ∃ D : Multiplicative ℂ →* SL(2, ℂ), ∀ x,
    (D x).1 = !![Complex.exp x.toAdd, 0; 0, Complex.exp (-x.toAdd)] :=
  ⟨MonoidHom.mk'
    (fun x => ⟨!![Complex.exp x.toAdd, 0; 0, Complex.exp (-x.toAdd)],
      by rw [det_fin_two_of, ← Complex.exp_add]; simp⟩)
    (fun x y => Subtype.ext (diag_exp_mul x.toAdd y.toAdd)), fun _ => rfl⟩

theorem exists_hom_diag (c : ℂ) (S : AddSubgroup ℝ) :
    ∃ D : Multiplicative S →* SL(2, ℂ), ∀ a, (D a).1 =
      !![Complex.exp (c * ((Multiplicative.toAdd a : S) : ℝ)), 0;
        0, Complex.exp (-(c * ((Multiplicative.toAdd a : S) : ℝ)))] := by
  obtain ⟨D, hD⟩ := exists_hom_exp
  exact ⟨D.comp (AddMonoidHom.toMultiplicative
    ((AddMonoidHom.mulLeft c).comp (Complex.ofRealHom.toAddMonoidHom.comp S.subtype))),
    fun a => hD _⟩

/-- Every non-zero number is the eigenvalue of the unknot's meridian in some representation. -/
theorem exists_rep_meridian (m : ℂ) (hm : m ≠ 0) :
    ∃ ρ : FundamentalGroup ↥(tubeCore standardTube)ᶜ
        (isTube_standardTube.torusToCompl (1, 1)) →* SL(2, ℂ),
      (ρ isTube_standardTube.meridianClass).1 = !![m, 0; 0, m⁻¹] := by
  let γ := isTube_standardTube.meridianLoop
  let π : C(↥(tubeCore standardTube)ᶜ, Circle) :=
    ⟨fun q => (unknotComplement.symm q).1, by fun_prop⟩
  have hπ : ∀ w, π (γ w) = w := fun w => by
    show (unknotComplement.symm (γ w)).1 = w
    rw [← meridianLoop_eq, Homeomorph.symm_apply_apply]
  have he : Circle.exp (0 : ℝ) = π (γ 1) := by simp [hπ]
  let Φ := (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite
    (x := π (γ 1)) ⟨0, he⟩).comp (FundamentalGroup.map π (γ 1))
  have hΦ : ((Multiplicative.toAdd (Φ (curveClass γ)).unop : _) : ℝ) = 2 * Real.pi := by
    have h2 : ∀ (g : C(Circle, Circle)) (hg : g = ContinuousMap.id Circle)
        (he' : Circle.exp (0 : ℝ) = g 1),
        (Circle.isCoveringMap_exp.monodromy
          (FundamentalGroup.map g 1 (FundamentalGroup.fromPath ⟦circlePath⟧))
          ⟨0, he'⟩ : ℝ) = 2 * Real.pi := by
      rintro g rfl he'
      exact monodromy_circlePath
    have h3 := h2 (π.comp γ) (ContinuousMap.ext hπ) he
    have h4 := Circle.isAddQuotientCoveringMap_exp.unop_fundamentalGroupToMulOpposite_smul
      (γ := FundamentalGroup.map (π.comp γ) 1 (FundamentalGroup.fromPath ⟦circlePath⟧))
      (e := ⟨0, he⟩)
    exact (add_zero _).symm.trans (h4.trans h3)
  have h2π : Complex.log m / (2 * Real.pi) * ((2 * Real.pi : ℝ) : ℂ) = Complex.log m := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [Real.pi_ne_zero]
  obtain ⟨D, hD⟩ := exists_hom_diag (Complex.log m / (2 * Real.pi))
    (AddSubgroup.zmultiples (2 * Real.pi))
  let U : (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)))ᵐᵒᵖ →*
      Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)) :=
    { toFun := MulOpposite.unop, map_one' := rfl, map_mul' := fun a b => mul_comm _ _ }
  refine ⟨D.comp (U.comp Φ), ?_⟩
  have e : ∀ a, (D (U a)).1 = _ := fun a => hD _
  refine (e (Φ (curveClass γ))).trans ?_
  rw [show U (Φ (curveClass γ)) = (Φ (curveClass γ)).unop from rfl, hΦ, Complex.exp_neg, h2π,
    Complex.exp_log hm]

/-- In the cyclic group of the great circle a null-homologous longitude is trivial. -/
theorem longitudeClass_eq_one_of_seifert {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    (hS : IsSeifertFramed τ) (hK : tubeCore τ = standardCircle) : hτ.longitudeClass = 1 := by
  have h : ∀ (K : Set SphereThree) (x : ↥Kᶜ), K = Knot.unknot.1.sphereImage →
      ∃ t : knotGroup K x, ∀ γ, γ ∈ Subgroup.zpowers t := by
    rintro K x rfl
    exact Knot.exists_generator_unknot x
  obtain ⟨t, ht⟩ := h (tubeCore τ) (hτ.torusToCompl (1, 1)) (hK.trans Knot.sphereImage_unknot.symm)
  obtain ⟨hτ', hnull⟩ := hS
  have hker : hτ.longitudeClass ∈ commutator (knotGroup (tubeCore τ) (hτ.torusToCompl (1, 1))) := by
    rw [← Abelianization.ker_of, MonoidHom.mem_ker]
    exact hnull
  have hc : commutator (knotGroup (tubeCore τ) (hτ.torusToCompl (1, 1))) = ⊥ := by
    rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro x _
    rw [Subgroup.mem_centralizer_iff]
    intro y _
    obtain ⟨i, rfl⟩ := ht x
    obtain ⟨j, rfl⟩ := ht y
    exact ((Commute.refl t).zpow_zpow j i).eq
  rw [hc, Subgroup.mem_bot] at hker
  exact hker

end Canon.UnknotPeriphery
