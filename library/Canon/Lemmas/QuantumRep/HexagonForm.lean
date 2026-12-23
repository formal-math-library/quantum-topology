/-
A holomorphic one-form on the hexagon's surface that is multiplied with a cube root of unity.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Harmonic
import Canon.Lemmas.QuantumRep.RightAngledHexagonCover
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A twisted one-form on the hexagon's surface

The group of genus two of the right-angled hexagon acts on the complex line by affine maps: `b₁` by
a rotation of order three, `a₂` by the translation `z ↦ z + 1`, the others trivially.  By the
twisted Hodge theorem there is a harmonic map of the upper half-plane to the line that is
equivariant for this action.  Its differential is the sum of a holomorphic and an antiholomorphic
form, and one of the two has an integral that is not zero from `i` to its translate by `a₂`.

## Main results

* `QuantumRep.SUn.Hexagon.isProperCocompact_surfaceRep`: the group acts properly and cocompactly.
* `QuantumRep.SUn.Hexagon.exists_hexagonForm`: the holomorphic one-form.
-/

open FlatConnection LowDimensionalTopology.TwistedHodge Set UpperHalfPlane
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace QuantumRep.SUn.Hexagon

/-- The values on the surface group are those on the central extension. -/
theorem exists_extensionRep_eq (x : SurfaceTwo) :
    ∃ y : SurfaceGroupExtension 2, extensionRep y = surfaceRep x := by
  induction x using PresentedGroup.induction_on with
  | _ v =>
    exact ⟨PresentedGroup.mk _ (FreeGroup.map some v), DFunLike.congr_fun
      (f := (extensionRep.comp (PresentedGroup.mk (surfaceExtensionRels 2))).comp
        (FreeGroup.map some)) (g := surfaceRep.comp (PresentedGroup.mk _))
      (FreeGroup.ext_hom _ _ fun x =>
        (extensionRep_of x).trans (PresentedGroup.toGroup.of genMatrix_relation).symm) v⟩

/-- The group of the hexagon acts properly and cocompactly. -/
theorem isProperCocompact_surfaceRep : IsProperCocompact surfaceRep := by
  have hinj : Function.Injective surfaceRep := (injective_iff_map_eq_one _).2 fun x hx =>
    eq_one_of_surfaceRep_smul_mem_interior fun i => by
      rw [hx, one_smul]
      exact side_centrePoint i
  have hrange : surfaceRep.range = extensionRep.range := by
    refine le_antisymm ?_ fun _ ⟨y, hy⟩ => ⟨SurfaceGroupExtension.toSurfaceGroup 2 y, hy⟩
    rintro _ ⟨x, rfl⟩
    exact exists_extensionRep_eq x
  have : DiscreteTopology surfaceRep.range := hrange ▸ discreteTopology_range_extensionRep
  refine ⟨fun K L hK hKU hL hLU => ?_, ?_⟩
  · have hK' := isEmbedding_coe.isCompact_preimage' hK (by rwa [range_coe])
    have hL' := isEmbedding_coe.isCompact_preimage' hL (by rwa [range_coe])
    refine ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := surfaceRep.range)
      hK' hL').preimage (f := fun γ => (⟨surfaceRep γ, γ, rfl⟩ : surfaceRep.range))
      (fun _ _ _ _ e => hinj (congrArg Subtype.val e))).subset ?_
    rintro γ ⟨z, hz, hzL⟩
    lift z to ℍ using hKU hz
    rw [moebius_coe] at hzL
    exact ⟨_, ⟨z, hz, rfl⟩, hzL⟩
  · obtain ⟨K, hK, hcover⟩ := exists_isCompact_cover
    refine ⟨(↑) '' K, hK.image continuous_coe, ?_, fun z hz => ?_⟩
    · rintro _ ⟨z, -, rfl⟩
      exact z.im_pos
    · lift z to ℍ using hz
      obtain ⟨y, hy⟩ := hcover z
      refine ⟨SurfaceGroupExtension.toSurfaceGroup 2 y, ?_⟩
      rw [moebius_coe]
      exact ⟨_, hy, rfl⟩

/-- **A twisted one-form**: on the upper half-plane there is a holomorphic one-form `φ dz` that is
multiplied with a primitive cube root of unity by `b₁` and kept by the other generators of the
group of the hexagon, and whose integral from `i` to its translate by `a₂` is `i`. -/
theorem exists_hexagonForm : ∃ (ω : ℂ) (φ F : ℂ → ℂ), IsPrimitiveRoot ω 3 ∧
    (∀ z : ℂ, 0 < z.im → HasDerivAt F (φ z) z) ∧ DifferentiableOn ℂ φ {z | 0 < z.im} ∧
    (∀ (x : Fin 2 × Fin 2) (z : ℍ),
      ((((genMatrix x).1 1 0 : ℂ) * z + ((genMatrix x).1 1 1 : ℂ)) ^ 2)⁻¹ *
        φ (genMatrix x • z : ℍ) = (if x = (0, 1) then ω else 1) * φ z) ∧
    F (genMatrix (1, 0) • UpperHalfPlane.I : ℍ) - F Complex.I = Complex.I := by
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω 3 := ⟨_, Complex.isPrimitiveRoot_exp 3 (by simp)⟩
  -- the affine action of the surface group on the line
  let u : ℂ ≃ₗᵢ[ℂ] ℂ := ⟨LinearEquiv.smulOfNeZero ℂ ℂ ω (hω.ne_zero (by simp)), fun z => by
    simp [hω.norm'_eq_one (by simp)]⟩
  have hu (z : ℂ) : u z = ω * z := rfl
  let T : Fin 2 × Fin 2 → Equiv.Perm ℂ := fun x =>
    if x = (0, 1) then u.toEquiv else if x = (1, 0) then Equiv.addRight 1 else 1
  let S : Fin 2 × Fin 2 → (ℂ ≃ₗᵢ[ℂ] ℂ) := fun x => if x = (0, 1) then u else 1
  have hT : ∀ r ∈ ({FreeGroup.mk (surfaceWord 2)} : Set (FreeGroup (Fin 2 × Fin 2))),
      FreeGroup.lift T r = 1 := by
    rintro r rfl
    simpa [FreeGroup.lift_mk, surfaceWord, List.finRange_succ, T] using
      mul_inv_cancel (Equiv.addRight (1 : ℂ))
  have hS : ∀ r ∈ ({FreeGroup.mk (surfaceWord 2)} : Set (FreeGroup (Fin 2 × Fin 2))),
      FreeGroup.lift S r = 1 := by
    rintro r rfl
    simp [FreeGroup.lift_mk, surfaceWord, List.finRange_succ, S]
  set Φ := PresentedGroup.toGroup hT
  set R := PresentedGroup.toGroup hS
  have hΦof (x : Fin 2 × Fin 2) : Φ (PresentedGroup.of x) = T x := PresentedGroup.toGroup.of hT
  have hRof (x : Fin 2 × Fin 2) : R (PresentedGroup.of x) = S x := PresentedGroup.toGroup.of hS
  have hSof (x : Fin 2 × Fin 2) (z : ℂ) : S x z = (if x = (0, 1) then ω else 1) * z := by
    simp only [S]
    split_ifs <;> simp [hu]
  have hgen (x : Fin 2 × Fin 2) (z : ℂ) :
      Φ (PresentedGroup.of x) z = Φ (PresentedGroup.of x) 0 + R (PresentedGroup.of x) z := by
    rw [hΦof, hRof]
    simp only [T, S]
    split_ifs <;> simp [add_comm]
  have hinv {γ : SurfaceTwo} (h : ∀ z, Φ γ z = Φ γ 0 + R γ z) (z : ℂ) :
      Φ γ⁻¹ z = Φ γ⁻¹ 0 + R γ⁻¹ z := by
    have e (w : ℂ) : R γ (Φ γ⁻¹ w) = w - Φ γ 0 := by
      rw [eq_sub_iff_add_eq', ← h, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        Equiv.Perm.one_apply]
    have e' : R γ (R γ⁻¹ z) = z := by
      rw [← LinearIsometryEquiv.trans_apply, ← LinearIsometryEquiv.mul_def, ← map_mul,
        mul_inv_cancel, map_one]
      rfl
    refine (R γ).injective ?_
    rw [map_add, e, e, e']
    ring
  have haff (γ : SurfaceTwo) (z : ℂ) : Φ γ z = Φ γ 0 + R γ z := by
    induction γ using PresentedGroup.induction_on with
    | _ w =>
      induction w using FreeGroup.induction_on generalizing z with
      | C1 => simp
      | of x => exact hgen x z
      | inv_of x _ => exact hinv (hgen x) z
      | mul u v hu hv =>
        rw [map_mul, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hu, hv,
          hu (Φ (PresentedGroup.mk _ v) 0), map_add, add_assoc]
        rfl
  obtain ⟨P, hPe, hP, hPh, hPa⟩ := exists_harmonic_equivariant (R := R) (c := fun γ => Φ γ 0)
    isProperCocompact_surfaceRep fun γ δ => by
      rw [map_mul, Equiv.Perm.mul_apply, haff]
  have hP1 : ContDiffOn ℝ 1 P upperHalfPlaneSet := hP.of_le (by simp)
  have hι (x : Fin 2 × Fin 2) : surfaceRep (PresentedGroup.of x) = genMatrix x :=
    PresentedGroup.toGroup.of _
  -- the two holomorphic forms of the harmonic map and their primitives
  have hPb : DifferentiableOn ℂ (fun z => conj (dzbar P z)) upperHalfPlaneSet :=
    (hPa 1).congr fun z _ => by simp
  obtain ⟨F, hF⟩ := (convex_halfSpace_im_gt 0).exists_forall_hasDerivWithinAt hPh
  obtain ⟨G, hG⟩ := (convex_halfSpace_im_gt 0).exists_forall_hasDerivWithinAt hPb
  replace hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (dz P z) z := fun z hz =>
    (hF z hz).hasDerivAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  replace hG : ∀ z : ℂ, 0 < z.im → HasDerivAt G (conj (dzbar P z)) z := fun z hz =>
    (hG z hz).hasDerivAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  set b : ℍ := genMatrix (1, 0) • UpperHalfPlane.I
  have hsum : F b - F Complex.I + conj (G b - G Complex.I) = 1 := by
    have hd : ∀ z ∈ upperHalfPlaneSet, HasFDerivAt (fun w => F w + conj (G w) - P w)
        (0 : ℂ →L[ℝ] ℂ) z := fun z hz => by
      refine ((((hF z hz).hasFDerivAt.restrictScalars ℝ).add (Complex.conjCLE.hasFDerivAt.comp z
        ((hG z hz).hasFDerivAt.restrictScalars ℝ))).sub
          ((hP1.differentiableOn one_ne_zero).differentiableAt
            (isOpen_upperHalfPlaneSet.mem_nhds hz)).hasFDerivAt).congr_fderiv ?_
      ext v
      simp [fderiv_apply_eq_dz]
    have e := isOpen_upperHalfPlaneSet.is_const_of_fderiv_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).fderiv) b.im_pos UpperHalfPlane.I.im_pos
    have e2 := hPe (PresentedGroup.of (1, 0)) _ UpperHalfPlane.I.im_pos
    rw [hι, moebius_coe, ← haff, hΦof] at e2
    replace e2 : P b = P Complex.I + 1 := by simpa [T] using e2
    rw [UpperHalfPlane.coe_I] at e
    rw [map_sub]
    linear_combination e + e2
  have htw (x : Fin 2 × Fin 2) (z : ℍ) := hPe.dz_moebius hP1 (PresentedGroup.of x) z.im_pos
  simp only [hι, (hasDerivAt_moebius _ (UpperHalfPlane.im_pos _)).deriv, moebius_coe, hRof, hSof,
    smul_eq_mul] at htw
  by_cases h0 : F b - F Complex.I = 0
  · refine ⟨conj ω, fun z => Complex.I * conj (dzbar P z), fun z => Complex.I * G z, ?_,
      fun z hz => (hG z hz).const_mul _, hPb.const_mul _, fun x z => ?_, ?_⟩
    · exact hω.map_of_injective (f := starRingEnd ℂ) (starRingEnd ℂ).injective
    · have e := congrArg conj (htw x z).2
      simp only [map_mul, Complex.conj_conj, apply_ite conj, map_one] at e
      linear_combination Complex.I * e
    · rw [h0, zero_add] at hsum
      have := congrArg conj hsum
      rw [Complex.conj_conj, map_one] at this
      linear_combination Complex.I * this
  · refine ⟨ω, fun z => Complex.I / (F b - F Complex.I) * dz P z,
      fun z => Complex.I / (F b - F Complex.I) * F z, hω,
      fun z hz => (hF z hz).const_mul _, hPh.const_mul _, fun x z => ?_, ?_⟩
    · linear_combination Complex.I / (F b - F Complex.I) * (htw x z).1
    · field_simp

end QuantumRep.SUn.Hexagon
