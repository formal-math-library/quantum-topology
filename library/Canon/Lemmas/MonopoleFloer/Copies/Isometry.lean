/-
Isomorphisms of pairs which carry the gradients of monopole Floer theory to each other.
-/
import Canon.Lemmas.MonopoleFloer.Conjugate.Basic
import Canon.Lemmas.MonopoleFloer.ConjugateHessian
import Canon.Lemmas.MonopoleFloer.Copies.PairIso
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.Pointwise
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.ChangeOfFrame
import Canon.Lemmas.SeibergWitten.LargeField.RotatedVacuum

/-!
# Isometries and pairs

The pairs of monopole Floer theory correspond to each other for fields which give the same spin-c
structure, in frames which differ by rotations, and along a diffeomorphism.  These bijections carry
the gradients of the Chern-Simons-Dirac functional to each other.

## Main definitions

* `FurtherProofs.MonopoleKnot.PairIso.conjugate`: other fields.
* `FurtherProofs.MonopoleKnot.PairIso.rotate`: other frames.
* `FurtherProofs.MonopoleKnot.PairIso.carry`: another manifold.

## Main results

* `FurtherProofs.MonopoleKnot.PairIso.carriesGradient_conjugate`,
  `FurtherProofs.MonopoleKnot.PairIso.carriesGradient_rotate`,
  `FurtherProofs.MonopoleKnot.PairIso.carriesGradient_carry`: the gradients.
-/

open scoped Manifold ContDiff Quaternion Matrix RealInnerProductSpace
open Set Manifold MonopoleFloer SeibergWitten
open SeibergWitten.LargeField (rotatedField)

noncomputable section

namespace FurtherProofs.MonopoleKnot.PairIso

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

section Conjugate

variable {u u' : (x : Y) → TangentSpace (𝓡 3) x} {g : Y → ℍ[ℝ]}
  {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

variable (u) in
/-- Right multiplication of the spinors by unit quaternions. -/
def conjugate (hg : ∀ y, Quaternion.normSq (g y) = 1) : PairIso Y Y where
  map := .refl Y
  form _ := .refl ℝ _
  spinor y := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => p * g y
      map_add' := fun p p' => add_mul p p' _
      map_smul' := fun c p => smul_mul_assoc c p _
      invFun := fun p => p * star (g y)
      left_inv := fun p => by
        dsimp only
        rw [mul_assoc, Quaternion.self_mul_star, hg, Quaternion.coe_one, mul_one]
      right_inv := fun p => by
        dsimp only
        rw [mul_assoc, Quaternion.star_mul_self, hg, Quaternion.coe_one, mul_one] }
  base := conjugationForm he u g

theorem pair_conjugate (hg : ∀ y, Quaternion.normSq (g y) = 1) (x : MonopoleFloer.Field Y) :
    (conjugate he u hg).pair x = conjugateField he u g x :=
  Prod.ext rfl (funext fun _ => add_zero _)

variable {he}

/-- **Conjugate fields.** -/
theorem carriesGradient_conjugate (h : AreConjugate he g u u' q q') :
    (conjugate he u h.normSq_eq_one).CarriesGradient he u q he u' q' where
  isSmoothField_pair_iff x := by
    rw [pair_conjugate]
    refine ⟨fun hx => ?_, fun hx => hx.conjugateField h.contMDiff_direction h.contMDiff⟩
    have h1 := hx.conjugateField h.symm.contMDiff_direction h.symm.contMDiff
    rwa [h.conjugateField_conjugateField] at h1
  gradient_pair x hx := by
    rw [pair_conjugate]
    exact gradient_conjugateField h.contMDiff_direction h.field_ne_zero h.contMDiff
      h.normSq_eq_one h.imQ_direction hx (h.perturbation x)
  orbitAdjoint_variation x v _ := by
    rw [pair_conjugate]
    exact orbitAdjoint_conjugateField h.normSq_eq_one h.imQ_direction v
  comp_mem_gaugeGroup_iff _ := Iff.rfl
  gaugeField_pair θ _ x := by
    rw [pair_conjugate, pair_conjugate]
    exact (conjugateField_gaugeField h.normSq_eq_one h.imQ_direction θ).symm

end Conjugate

section Rotate

variable {e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

variable (e' u) in
/-- Rotations of the frame. -/
def rotate (hA : ∀ y, frameMatrix he e' y * (frameMatrix he e' y)ᵀ = 1) : PairIso Y Y where
  map := .refl Y
  form y := (Matrix.toLin'OfInv (mul_eq_one_comm.1 (hA y)) (hA y)).toContinuousLinearEquiv
  spinor y := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => rotQ (frameMatrix he e' y) p
      map_add' := fun p p' => rotQ_add _ p p'
      map_smul' := fun c p => rotQ_smul _ c p
      invFun := fun p => rotQ (frameMatrix he e' y)ᵀ p
      left_inv := fun p => rotQ_rotQ_of_mul_eq_one (mul_eq_one_comm.1 (hA y)) p
      right_inv := fun p => rotQ_rotQ_of_mul_eq_one (hA y) p }
  base y := -frameMatrix he e' y *ᵥ fun n => frameRotationForm he e' u n y

theorem pair_rotate (hA : ∀ y, frameMatrix he e' y * (frameMatrix he e' y)ᵀ = 1)
    (x : MonopoleFloer.Field Y) : (rotate he e' u hA).pair x = rotatedField he e' u x := by
  refine Prod.ext (funext fun y => funext fun m => ?_) (funext fun y => add_zero _)
  show (frameMatrix he e' y *ᵥ x.1 y) m +
    (-frameMatrix he e' y *ᵥ fun n => frameRotationForm he e' u n y) m =
      ∑ n, frameMatrix he e' y m n * (x.1 y n - frameRotationForm he e' u n y)
  simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => by ring

variable (hA : ∀ y, frameMatrix he e' y * (frameMatrix he e' y)ᵀ = 1)
  (hdet : ∀ y, (frameMatrix he e' y).det = 1)
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include he' hdet hu hu0 in
variable {he} in
/-- **Rotated frames.** -/
theorem carriesGradient_rotate [T2Space Y] [SigmaCompactSpace Y]
    (hq : ∀ x, IsSmoothField x →
      q' (rotatedField he e' u x) = (rotate he e' u hA).variation (q x)) :
    (rotate he e' u hA).CarriesGradient he u q he' u q' := by
  set F := rotate he e' u hA
  have hF (x : MonopoleFloer.Field Y) : F.pair x = rotatedField he e' u x := pair_rotate he hA x
  -- smooth pairs
  have hB : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) ∞ fun y j l => frameMatrix he e' y j l :=
    contMDiff_frameMatrix_pi he he'
  have hB' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) ∞ fun y j l => frameMatrix he e' y l j :=
    contMDiff_pi_space.2 fun j => contMDiff_pi_space.2 fun l => contMDiff_frameMatrix he he' l j
  have h1 {B : Y → Fin 3 → Fin 3 → ℝ} (hB : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) ∞ B)
      {φ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => rotQ (Matrix.of (B y)) (φ y) :=
    ((reQL.contMDiff.comp hφ).add (contMDiff_bilin rotImL hB hφ)).congr fun y =>
      rotQ_eq_reQL_add_rotImL _ _
  have h2 {B : Y → Fin 3 → Fin 3 → ℝ} (hB : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) ∞ B)
      {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) :
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y => Matrix.of (B y) *ᵥ a y :=
    contMDiff_pi_space.2 fun j => (contMDiff_finsetSum (t := Finset.univ) fun l _ =>
      (contMDiff_pi_space.1 (contMDiff_pi_space.1 hB j) l).mul
        (contMDiff_pi_space.1 ha l)).congr fun y => rfl
  have h3 {v : MonopoleFloer.Field Y} : IsSmoothField (F.variation v) ↔ IsSmoothField v :=
    ⟨fun hv => ⟨(h2 hB' hv.1).congr fun y => ((F.form y).symm_apply_apply _).symm,
      (h1 hB' hv.2).congr fun y => ((F.spinor y).symm_apply_apply _).symm⟩,
        fun hv => ⟨h2 hB hv.1, h1 hB hv.2⟩⟩
  have h4 (x : MonopoleFloer.Field Y) (hx : IsSmoothField x) : IsSmoothField (F.pair x) :=
    hF x ▸ ⟨fun y => (SeibergWitten.LargeField.contMDiffAt_rotatedField he he' hu hu0 (hx.1 y)
      (hx.2 y)).1, fun y => (SeibergWitten.LargeField.contMDiffAt_rotatedField he he' hu hu0
        (hx.1 y) (hx.2 y)).2⟩
  have h5 (x : MonopoleFloer.Field Y) : IsSmoothField (F.pair x) ↔ IsSmoothField x := by
    refine ⟨fun hx => h3.1 ?_, h4 x⟩
    have h0 := h4 0 ⟨contMDiff_const, contMDiff_const⟩
    have h6 := isSmoothField_add_smul hx h0 (-1)
    rw [← zero_add x, F.pair_add] at h6
    simpa using h6
  refine ⟨h5, fun x hx => ?_, fun x v hv => ?_, fun _ => Iff.rfl, fun θ hθ x => ?_⟩
  · have h6 (y : Y) : rotatedJet he e' u y (doubledJet e x y) = doubledJet e' (F.pair x) y := by
      have h7 (z : Y) : (rotQ (frameMatrix he e' z) ((2 : ℝ) • x.2 z), fun m =>
          ∑ n, frameMatrix he e' z m n * (x.1 z n - frameRotationForm he e' u n z)) =
            ((2 : ℝ) • (F.pair x).2 z, (F.pair x).1 z) := by
        rw [hF, rotQ_smul]
        rfl
      refine Prod.ext (h7 y) (funext fun i => ?_)
      exact (frameDeriv_rotatedConfiguration he he' hA hu hu0
        (w := fun y => ((2 : ℝ) • x.2 y, x.1 y)) ((((2 : ℝ) •
          ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hx.2).prodMk_space hx.1 y) i).symm.trans
            (congrArg (frameDeriv e' i · y) (funext h7))
    have h7 (y : Y) := seibergWittenAt_rotatedJet he he' hA hdet hu hu0 0 y (doubledJet e x y)
    simp only [h6, seibergWittenAt_doubledJet he' u (h4 x hx), seibergWittenAt_doubledJet he u hx]
      at h7
    rw [FurtherProofs.MonopoleKnot.gradient_eq_add, hF, hq x hx, ← hF,
      FurtherProofs.MonopoleKnot.gradient_eq_add he u q x, F.variation_add]
    refine congrArg (· + F.variation (q x)) (Prod.ext (funext fun y => ?_) (funext fun y => ?_))
    · refine neg_injective ((congrArg Prod.snd (h7 y)).trans (funext fun i => ?_))
      show ∑ l, frameMatrix he e' y i l * _ = -(frameMatrix he e' y *ᵥ _) i
      simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      rfl
    · refine smul_right_injective _ (two_ne_zero (α := ℝ)) (neg_injective
        ((congrArg Prod.fst (h7 y)).trans ?_))
      show rotQ (frameMatrix he e' y) _ = -((2 : ℝ) • rotQ (frameMatrix he e' y) _)
      rw [← rotQ_smul, ← neg_one_smul ℝ (rotQ _ _), ← rotQ_smul, neg_one_smul]
      rfl
  · let _ : MeasurableSpace Y := borel Y
    have _ : BorelSpace Y := ⟨rfl⟩
    funext y
    rw [hF]
    refine congrArg₂ (1 / 2 * · + ·) ?_ ?_
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (· + _)
        (FlowAsymptotics.frameDeriv_mulVec he he' hv.1 i i y)) ?_
      exact sum_frameDeriv_add_frameDivergence_mul_of_rotation he he' hA hdet
        y (v.1 y) fun i l => frameDeriv e i (fun z => v.1 z l) y
    have h6 (p q : ℍ[ℝ]) :
        ⟪rotQ (frameMatrix he e' y) p, rotQ (frameMatrix he e' y) q⟫ = ⟪p, q⟫ := by
      rw [Quaternion.inner_def, ← rotQ_star, ← rotQ_mul (hA y) (hdet y), rotQ_re,
        Quaternion.inner_def]
    show ⟪spinorSMul (direction he' u y) Complex.I (rotQ (frameMatrix he e' y) (x.2 y)),
      rotQ (frameMatrix he e' y) (v.2 y)⟫ = _
    rw [direction_eq_mulVec he he' (hA y), ← rotQ_spinorSMul (hA y) (hdet y), h6]
    rfl
  · rw [hF, hF]
    refine Prod.ext (funext fun y => funext fun m => ?_) (funext fun y => ?_)
    · show ∑ n, frameMatrix he e' y m n * (x.1 y n - frameRotationForm he e' u n y) -
        2 * ((θ y)⁻¹ * frameDeriv e' m θ y).im = ∑ n, frameMatrix he e' y m n *
          (x.1 y n - 2 * ((θ y)⁻¹ * frameDeriv e n θ y).im - frameRotationForm he e' u n y)
      rw [frameDeriv_eq_sum_frameMatrix_smul he e', Finset.mul_sum, Complex.im_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_smul_comm, Complex.smul_im, smul_eq_mul]
      ring
    · show spinorSMul (direction he' u y) (θ y) (rotQ (frameMatrix he e' y) (x.2 y)) =
        rotQ (frameMatrix he e' y) (spinorSMul (direction he u y) (θ y) (x.2 y))
      rw [direction_eq_mulVec he he' (hA y), rotQ_spinorSMul (hA y) (hdet y)]

end Rotate

section Carry

variable {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  (f : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y')

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Pairs are carried along by a diffeomorphism. -/
def carry : PairIso Y Y' where
  map := f.symm.toEquiv
  form _ := .refl ℝ _
  spinor _ := .refl ℝ _
  base := 0

omit [IsManifold (𝓡 3) ∞ Y] in
theorem pair_carry (x : MonopoleFloer.Field Y) :
    (carry f).pair x = (x.1 ∘ f.symm, x.2 ∘ f.symm) :=
  add_zero _

variable [IsManifold (𝓡 3) ∞ Y'] {e' : Fin 3 → (x : Y') → TangentSpace (𝓡 3) x}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {u' : (x : Y') → TangentSpace (𝓡 3) x}
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {q' : MonopoleFloer.Field Y' → MonopoleFloer.Field Y'}
  (hf : ∀ i y, mfderiv (𝓡 3) (𝓡 3) f y (e i y) = e' i (f y))
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hd : ∀ y, direction he' u' (f y) = direction he u y)

include hf hu hu0 hd in
variable {he f} in
/-- **Carried frames.** -/
theorem carriesGradient_carry
    (hq : ∀ x, IsSmoothField x → q' ((carry f).variation x) = (carry f).variation (q x)) :
    (carry f).CarriesGradient he u q he' u' q' := by
  have h0 : IsFrameIdentification e' e f.symm.toHomeomorph.toOpenPartialHomeomorph :=
    (⟨f.contMDiff.contMDiffOn, f.symm.contMDiff.contMDiffOn, fun y _ i => hf i y⟩ :
      IsFrameIdentification e e' f.toHomeomorph.toOpenPartialHomeomorph).symm
  have hd' (y : Y') : direction he' u' y = direction he u (f.symm y) := by
    rw [← hd, f.apply_symm_apply]
  have h1 (x : MonopoleFloer.Field Y) : (carry f).pair x = (carry f).variation x := add_zero _
  have h2 (x : MonopoleFloer.Field Y) (hx : IsSmoothField x) :
      IsSmoothField ((carry f).pair x) := by
    rw [pair_carry]
    exact ⟨hx.1.comp f.symm.contMDiff, hx.2.comp f.symm.contMDiff⟩
  refine ⟨fun x => ⟨fun hx => ?_, h2 x⟩, fun x hx => ?_, fun x v hv => ?_, fun g => ?_,
    fun g hg x => ?_⟩
  · rw [pair_carry] at hx
    exact ⟨(hx.1.comp f.contMDiff).congr fun y => congrArg x.1 (f.symm_apply_apply y).symm,
      (hx.2.comp f.contMDiff).congr fun y => congrArg x.2 (f.symm_apply_apply y).symm⟩
  · have h3 (y : Y') : doubledJet e' ((carry f).pair x) y = doubledJet e x (f.symm y) := by
      rw [pair_carry]
      exact Prod.ext rfl (funext fun i => h0.frameDeriv_comp (mem_univ y) i
        (MDifferentiableAt.prodMk_space ((hx.2.mdifferentiableAt (by simp)).const_smul (2 : ℝ))
          (hx.1.mdifferentiableAt (by simp))))
    have h4 (y : Y') := Cylinder.seibergWittenAt_of_identification (he := he) (he' := he') (η := 0)
      (η' := 0) h0 ⟨hu, hu0⟩ (fun x _ => hd' x) (mem_univ y) (fun _ => rfl)
        (doubledJet e' ((carry f).pair x) y)
    have h5 (y : Y') := (seibergWittenAt_doubledJet he' u' (h2 x hx) y).symm.trans
      ((h4 y).trans ((congrArg (seibergWittenAt he u 0 (f.symm y)) (h3 y)).trans
        (seibergWittenAt_doubledJet he u hx (f.symm y))))
    rw [FurtherProofs.MonopoleKnot.gradient_eq_add, h1, hq x hx, ← h1,
      FurtherProofs.MonopoleKnot.gradient_eq_add he u q x, (carry f).variation_add]
    exact congrArg (· + (carry f).variation (q x)) (Prod.ext
      (funext fun y => neg_injective (congrArg Prod.snd (h5 y)))
      (funext fun y => smul_right_injective _ (two_ne_zero (α := ℝ))
        (neg_injective (congrArg Prod.fst (h5 y)))))
  · funext y
    have h3 (i : Fin 3) : frameDeriv e' i (fun z => v.1 (f.symm z) i) y =
        frameDeriv e i (fun z => v.1 z i) (f.symm y) :=
      h0.frameDeriv_comp (f := fun z => v.1 z i) (mem_univ y) i
        ((contMDiff_pi_space.1 hv.1 i).mdifferentiableAt (by simp))
    have h4 (i : Fin 3) : frameDivergence he' i y = frameDivergence he i (f.symm y) :=
      h0.frameDivergence_eq (mem_univ y) i
    have h5 : (carry f).variation v = (v.1 ∘ f.symm, v.2 ∘ f.symm) := rfl
    have h6 : (carry f).map = f.symm.toEquiv := rfl
    rw [pair_carry, h5, h6]
    simp only [orbitAdjoint, Function.comp_apply, hd', h3, h4]
    rfl
  · refine ⟨fun h => ⟨(h.1.comp f.contMDiff).congr fun y => congrArg g
      (f.symm_apply_apply y).symm, fun y => ?_⟩, fun h => ⟨h.1.comp f.symm.contMDiff, fun y =>
        h.2 _⟩⟩
    exact (congrArg (‖g ·‖) (f.symm_apply_apply y).symm).trans (h.2 (f y))
  · rw [pair_carry, pair_carry]
    refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
    · have h3 : frameDeriv e' k (g ∘ f.symm) y = frameDeriv e k g (f.symm y) :=
        h0.frameDeriv_comp (mem_univ y) k (hg.1.mdifferentiableAt (by simp))
      exact congrArg (fun z => x.1 (f.symm y) k - 2 * ((g (f.symm y))⁻¹ * z).im) h3
    · exact congrArg (fun n => spinorSMul n (g (f.symm y)) (x.2 (f.symm y))) (hd' y)

end Carry

end FurtherProofs.MonopoleKnot.PairIso
