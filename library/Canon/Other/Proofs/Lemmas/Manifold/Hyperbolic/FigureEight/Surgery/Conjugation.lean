import Canon.Other.Proofs.Lemmas.Knot.Tube.BoundarySlopeTransport
import Canon.Other.Proofs.Lemmas.Manifold.FillingTransfer
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CyclicGroup
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Surgery.Truncation

/-!
# The mirror symmetry of the truncated core

Complex conjugation followed by the translation by `ω` normalises the figure-eight group: the
figure-eight knot is amphichiral. It keeps the truncated core and, up to a rotation of the cusp
torus, reverses the longitude and keeps the meridian, so mirror slopes give the same fillings.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.Surgery.mirror`
* `Canon.UpperHalfSpace3.FigureEight.Surgery.isDehnFilling_mirror`
-/

noncomputable section

open Set Topology Real
open scoped MatrixGroups unitInterval

namespace Canon.UpperHalfSpace3.FigureEight.Surgery

open EisensteinInt
open scoped QuadraticAlgebra

/-- Complex conjugation followed by the translation by `ω`. -/
def mirror : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 :=
  toIsometryEquiv (translationMatrix omegaComplex) * conjugation

/-- The mirror conjugates the base and translates it by `ω`. -/
theorem mirror_base (p : UpperHalfSpace3) :
    (mirror p).base = starRingEnd ℂ p.base + omegaComplex := by
  show (translationMatrix omegaComplex • conjugation p).base = _
  rw [translationMatrix_smul_base]
  rfl

/-- The mirror keeps heights. -/
theorem mirror_height (p : UpperHalfSpace3) : (mirror p).height = p.height := by
  show (translationMatrix omegaComplex • conjugation p).height = _
  rw [translationMatrix_smul_height]
  rfl

/-- Twice the mirror is the inverse of the meridian. -/
theorem mirror_mul_mirror : mirror * mirror = toIsometry meridian⁻¹ := by
  rw [map_inv, eq_inv_iff_mul_eq_one]
  have h : toSL meridian = translationMatrix 1 := by
    ext a b
    rw [toSL_apply]
    fin_cases a <;> fin_cases b <;> simp [meridian, translation, translationMatrix]
  refine IsometryEquiv.ext fun p => UpperHalfSpace3.ext ?_ ?_
  · show (mirror (mirror (toIsometry meridian p))).base = p.base
    rw [mirror_base, mirror_base]
    change starRingEnd ℂ (starRingEnd ℂ (toSL meridian • p).base + omegaComplex) + omegaComplex = _
    rw [h, translationMatrix_smul_base, map_add, Complex.conj_conj]
    apply Complex.ext <;> simp [omegaComplex]
    ring
  · show (mirror (mirror (toIsometry meridian p))).height = p.height
    rw [mirror_height, mirror_height]
    change (toSL meridian • p).height = _
    rw [h, translationMatrix_smul_height]

/-- The mirror image of the second meridian. -/
def mirroredMeridian : SL(2, EisensteinInt) :=
  ⟨!![0, ⟨0, 1⟩; ⟨1, 1⟩, 2], by simp only [Matrix.det_fin_two]; decide +kernel⟩

/-- Matrices that correspond under conjugation and the translation correspond under the mirror. -/
theorem mirror_conj {g g' : SL(2, EisensteinInt)}
    (h : translationMatrix omegaComplex * Matrix.SpecialLinearGroup.map (starRingEnd ℂ) (toSL g) =
      toSL g' * translationMatrix omegaComplex) :
    mirror * toIsometry g * mirror⁻¹ = toIsometry g' := by
  rw [mul_inv_eq_iff_eq_mul]
  refine IsometryEquiv.ext fun p => ?_
  show translationMatrix omegaComplex • conjugation (toSL g • p) =
    toSL g' • translationMatrix omegaComplex • conjugation p
  rw [conjugation_smul, ← mul_smul, ← mul_smul, h]

/-- The mirror normalises the figure-eight group. -/
theorem mem_figureEightGroup_iff (x : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :
    x ∈ figureEightGroup ↔ mirror⁻¹ * x * mirror ∈ figureEightGroup := by
  have hmer : mirror * toIsometry meridian * mirror⁻¹ = toIsometry meridian := mirror_conj (by
    refine Matrix.SpecialLinearGroup.ext _ _ fun a b => ?_
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.map_apply_coe,
      RingHom.mapMatrix_apply, Matrix.map_apply, toSL_apply]
    fin_cases a <;> fin_cases b <;>
      simp [translationMatrix, meridian, translation, add_comm])
  have hsec : mirror * toIsometry secondMeridian * mirror⁻¹ = toIsometry mirroredMeridian :=
    mirror_conj (by
      refine Matrix.SpecialLinearGroup.ext _ _ fun a b => ?_
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.map_apply_coe,
        RingHom.mapMatrix_apply, Matrix.map_apply, toSL_apply]
      fin_cases a <;> fin_cases b <;>
        apply Complex.ext <;>
        simp [translationMatrix, secondMeridian, mirroredMeridian, toComplex_re, toComplex_im,
          omegaComplex] <;>
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)])
  have hle : ∀ y ∈ figureEightGroup, mirror * y * mirror⁻¹ ∈ figureEightGroup := by
    have : figureEightGroup ≤ figureEightGroup.comap (MulAut.conj mirror).toMonoidHom := by
      conv_lhs => rw [figureEightGroup]
      refine (Subgroup.closure_le _).2 ?_
      rintro y (rfl | rfl) <;> show mirror * _ * mirror⁻¹ ∈ figureEightGroup
      · rw [hmer]
        exact map_riley ▸ Subgroup.mem_map_of_mem _ meridian_mem
      · rw [hsec]
        exact map_riley ▸ Subgroup.mem_map_of_mem _
          ((mem_riley_iff mirroredMeridian).2 (by decide +kernel))
    exact fun y hy => this hy
  have hsq : mirror * mirror ∈ figureEightGroup := by
    rw [mirror_mul_mirror]
    exact map_riley ▸ Subgroup.mem_map_of_mem _ (inv_mem meridian_mem)
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [show mirror⁻¹ * x * mirror = (mirror * mirror)⁻¹ * (mirror * x * mirror⁻¹) *
      (mirror * mirror) by group]
    exact mul_mem (mul_mem (inv_mem hsq) (hle x hx)) hsq
  · rw [show x = mirror * (mirror⁻¹ * x * mirror) * mirror⁻¹ by group]
    exact hle _ hx

/-- The mirror on the orbit space. -/
def mirrorOrbit : OrbitSpace ≃ₜ OrbitSpace := orbitHomeomorph mirror mem_figureEightGroup_iff

/-- The mirror on orbits. -/
theorem mirrorOrbit_orbit (p : UpperHalfSpace3) : mirrorOrbit (orbit p) = orbit (mirror p) :=
  orbitHomeomorph_mk mirror mem_figureEightGroup_iff p

/-- The mirror keeps the core. -/
theorem mem_truncatedCore_iff (x : OrbitSpace) :
    x ∈ truncatedCore ↔ mirrorOrbit x ∈ truncatedCore := by
  obtain ⟨p, rfl⟩ : ∃ p, orbit p = x := Quotient.mk''_surjective x
  rw [mirrorOrbit_orbit, orbit_mem_truncatedCore, orbit_mem_truncatedCore]
  constructor
  · intro h γ
    have := h (conjugatePreimage mirror mem_figureEightGroup_iff γ)
    have e := conjugateElement_smul mirror mem_figureEightGroup_iff
      (conjugatePreimage mirror mem_figureEightGroup_iff γ) p
    rw [show conjugateElement mirror mem_figureEightGroup_iff
      (conjugatePreimage mirror mem_figureEightGroup_iff γ) = γ from Subtype.ext (by
        show mirror * (mirror⁻¹ * γ.1 * mirror⁻¹⁻¹) * mirror⁻¹ = γ.1
        group)] at e
    rwa [e, mirror_height]
  · intro h γ
    have := h (conjugateElement mirror mem_figureEightGroup_iff γ)
    rwa [conjugateElement_smul, mirror_height] at this

/-- The mirror on the torus: the longitude reversed, then both factors rotated. -/
def torusMirror : Torus ≃ₜ Torus :=
  ((Homeomorph.inv Circle).prodCongr (Homeomorph.refl Circle)).trans
    ((Homeomorph.mulRight (Circle.exp (π / 2))).prodCongr (Homeomorph.mulRight (Circle.exp (-π))))

/-- The mirror carries the cusp torus to itself by `torusMirror`. -/
theorem mirrorOrbit_cuspTorus (z : Torus) :
    mirrorOrbit (cuspTorus z) = (cuspTorus (torusMirror z) : OrbitSpace) := by
  obtain ⟨⟨s, t⟩, rfl⟩ := Gaussian.isOpenQuotientMap_torusExp.surjective z
  have h : torusMirror (Gaussian.torusExp (s, t)) = Gaussian.torusExp (-s + 1 / 4, t - 1 / 2) := by
    refine Prod.ext ?_ ?_ <;>
    · simp only [torusMirror, Gaussian.torusExp, Homeomorph.trans_apply,
        Homeomorph.coe_prodCongr, Prod.map_apply, Homeomorph.refl_apply, id_eq,
        Homeomorph.coe_mulRight, Homeomorph.coe_inv, ← Circle.exp_neg,
        ← Circle.exp_add]
      congr 1
      ring
  rw [coe_cuspTorus_torusExp, h, coe_cuspTorus_torusExp, mirrorOrbit_orbit]
  refine congrArg orbit (UpperHalfSpace3.ext ?_ ?_)
  · rw [mirror_base]
    apply Complex.ext <;> simp [horospherePoint, toComplex_longitude, omegaComplex] <;> ring
  · rw [mirror_height]
    rfl

/-- Fillings of the core along mirror slopes are the same. -/
theorem isDehnFilling_mirror (N : Type*) [TopologicalSpace N] (p q : ℤ) (h : IsCoprime p q)
    (h' : IsCoprime p (-q))
    (hN : IsDehnFilling (fun _ : Unit => cuspTorus) (fun _ => Slope.ofCoprime p q h) N) :
    IsDehnFilling (fun _ : Unit => cuspTorus) (fun _ => Slope.ofCoprime p (-q) h') N := by
  refine hN.transfer (mirrorOrbit.subtype mem_truncatedCore_iff) (fun _ => torusMirror)
    (fun _ z => Subtype.ext (mirrorOrbit_cuspTorus z)) fun _ C hC => ?_
  let flip : Torus ≃ₜ Torus := (Homeomorph.inv Circle).prodCongr (Homeomorph.refl Circle)
  let rot : Torus ≃ₜ Torus :=
    (Homeomorph.mulRight (Circle.exp (π / 2))).prodCongr (Homeomorph.mulRight (Circle.exp (-π)))
  have hflip : flip '' range (torusCurve p q) = range (torusCurve p (-q)) := by
    rw [← range_comp]
    refine congrArg range (funext fun u => ?_)
    simp [flip, torusCurve, zpow_neg]
  have hrot : AreIsotopic (Homeomorph.refl Torus) rot :=
    ⟨{ toFun := fun x =>
          (x.1, (x.2.1 * Circle.exp (x.1 * (π / 2)), x.2.2 * Circle.exp (x.1 * -π)))
       invFun := fun x =>
          (x.1, (x.2.1 * (Circle.exp (x.1 * (π / 2)))⁻¹, x.2.2 * (Circle.exp (x.1 * -π))⁻¹))
       left_inv := fun x => by simp
       right_inv := fun x => by simp
       continuous_toFun := by fun_prop
       continuous_invFun := by fun_prop }, fun _ => rfl, fun x => by simp,
      fun x => by simp [rot, Prod.map_def]⟩
  rw [show ⇑torusMirror = rot ∘ flip from rfl, image_comp]
  exact (hC.map_ofCoprime flip hflip).image hrot

end Canon.UpperHalfSpace3.FigureEight.Surgery

end
