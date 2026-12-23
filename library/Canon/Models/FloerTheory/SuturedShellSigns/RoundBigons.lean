/-
Lemmas only: the half disc mapped onto the two bigons between the circles about `± 1`.
-/
import Canon.Lemmas.FloerApplications.Sutured.OpenSubsetReps
import Canon.Lemmas.FloerTheory.SuturedShellSigns.PulledBackPath
import Canon.Lemmas.HeegaardFloer.BigonModuli
import Canon.Sutured.Models.ShellBigon
import Canon.Sutured.Models.ShellEquator

/-!
# The round bigons

With `p = √2 ± (-1 + i)` and `q = √2 ∓ (-1 + i)` the map `z ↦ i (p z + q) / (q z + p)` takes `-1`,
`1` to `-i`, `i`, the real axis to the circle `|w - 1| = √2` and the unit circle to
`|w + 1| = √2`, so the upper half disc to one of the two bigons between them.  Followed by a
diffeomorphism of the annulus it is an embedding of an open set of the plane in the first
symmetric product that carries the complex structure to the pulled-back one.

## Main definitions and results

* `FloerTheory.SuturedShellSigns.RoundBigons.map`: the two maps.
* `FloerTheory.SuturedShellSigns.RoundBigons.embedding`: the embedding.
* `FloerTheory.SuturedShellSigns.RoundBigons.intertwines_embedding`: it carries the structures.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.ModuliTransport Sutured.Shell
open FloerTheory.SuturedShellSigns.PointPath

noncomputable section

namespace FloerTheory.SuturedShellSigns.RoundBigons

attribute [local instance 50] FirstPower.chartedSpace
attribute [local instance] FirstPower.isManifold

/-- The sign of the bigon: `1` for the one about `1`, `-1` for the one about `-1`. -/
def side (s : Bool) : ℂ := if s then -1 else 1

/-- The first coefficient. -/
def coeffP (s : Bool) : ℂ := (√2 : ℝ) + side s * (-1 + Complex.I)

/-- The second coefficient. -/
def coeffQ (s : Bool) : ℂ := (√2 : ℝ) - side s * (-1 + Complex.I)

/-- The numerator. -/
def numer (s : Bool) (z : ℂ) : ℂ := Complex.I * (coeffP s * z + coeffQ s)

/-- The denominator. -/
def denom (s : Bool) (z : ℂ) : ℂ := coeffQ s * z + coeffP s

/-- The map of the half disc onto a bigon. -/
def map (s : Bool) (z : ℂ) : ℂ := numer s z / denom s z

/-- Its inverse. -/
def inv (s : Bool) (w : ℂ) : ℂ :=
  (coeffP s * w - Complex.I * coeffQ s) / (Complex.I * coeffP s - coeffQ s * w)

theorem sqrtTwo_mul_sqrtTwo : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt zero_le_two

theorem det_ne_zero (s : Bool) : coeffP s * coeffP s - coeffQ s * coeffQ s ≠ 0 := by
  have e : coeffP s * coeffP s - coeffQ s * coeffQ s =
      4 * (√2 : ℝ) * side s * (-1 + Complex.I) := by simp only [coeffP, coeffQ]; ring
  rw [e]
  have h1 : (-1 + Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.im h
  cases s <;> simp [side, h1]

theorem inv_map {s : Bool} {z : ℂ} (hz : denom s z ≠ 0) : inv s (map s z) = z := by
  have hd : Complex.I * coeffP s - coeffQ s * map s z =
      Complex.I * (coeffP s * coeffP s - coeffQ s * coeffQ s) / denom s z := by
    rw [map, eq_div_iff hz, sub_mul, mul_assoc (coeffQ s), div_mul_cancel₀ _ hz, numer, denom]
    ring
  have hn : coeffP s * map s z - Complex.I * coeffQ s =
      Complex.I * (coeffP s * coeffP s - coeffQ s * coeffQ s) * z / denom s z := by
    rw [map, eq_div_iff hz, sub_mul, mul_assoc (coeffP s), div_mul_cancel₀ _ hz, numer, denom]
    ring
  rw [inv, hd, hn, div_div_div_cancel_right₀ hz,
    mul_div_cancel_left₀ _ (mul_ne_zero Complex.I_ne_zero (det_ne_zero s))]

theorem denom_inv {s : Bool} {w : ℂ} (hw : Complex.I * coeffP s - coeffQ s * w ≠ 0) :
    denom s (inv s w) = Complex.I * (coeffP s * coeffP s - coeffQ s * coeffQ s) /
      (Complex.I * coeffP s - coeffQ s * w) := by
  rw [denom, inv, eq_div_iff hw, add_mul, mul_assoc (coeffQ s), div_mul_cancel₀ _ hw]
  ring

theorem map_inv {s : Bool} {w : ℂ} (hw : Complex.I * coeffP s - coeffQ s * w ≠ 0) :
    map s (inv s w) = w := by
  have hn : numer s (inv s w) = Complex.I * (coeffP s * coeffP s - coeffQ s * coeffQ s) * w /
      (Complex.I * coeffP s - coeffQ s * w) := by
    rw [numer, inv, eq_div_iff hw, mul_assoc Complex.I, add_mul, mul_assoc (coeffP s),
      div_mul_cancel₀ _ hw]
    ring
  rw [map, denom_inv hw, hn, div_div_div_cancel_right₀ hw,
    mul_div_cancel_left₀ _ (mul_ne_zero Complex.I_ne_zero (det_ne_zero s))]

/-- The real axis goes to the circle about `1`. -/
theorem normSq_numer_sub (s : Bool) (z : ℂ) :
    Complex.normSq (numer s z - denom s z) - 2 * Complex.normSq (denom s z) =
      -16 * √2 * (side s).re * z.im := by
  cases s <;>
    simp [numer, denom, coeffP, coeffQ, side, Complex.normSq_apply] <;> ring

/-- The unit circle goes to the circle about `-1`. -/
theorem normSq_numer_add (s : Bool) (z : ℂ) :
    Complex.normSq (numer s z + denom s z) - 2 * Complex.normSq (denom s z) =
      -8 * √2 * (side s).re * (Complex.normSq z - 1) := by
  cases s <;>
    simp [numer, denom, coeffP, coeffQ, side, Complex.normSq_apply] <;> ring

theorem side_re_ne_zero (s : Bool) : (side s).re ≠ 0 := by cases s <;> simp [side]

theorem normSq_map_sub_eq_two_iff {s : Bool} {z : ℂ} (hz : denom s z ≠ 0) :
    Complex.normSq (map s z - (1 : ℝ)) = 2 ↔ z.im = 0 := by
  have h : Complex.normSq (map s z - (1 : ℝ)) - 2 =
      -16 * √2 * (side s).re * z.im / Complex.normSq (denom s z) := by
    rw [← normSq_numer_sub, map, Complex.ofReal_one, div_sub_one hz, Complex.normSq_div,
      sub_div, mul_div_cancel_right₀ _ (Complex.normSq_pos.2 hz).ne']
  rw [← sub_eq_zero, h]
  simp [side_re_ne_zero, (Complex.normSq_pos.2 hz).ne']

theorem normSq_map_add_eq_two_iff {s : Bool} {z : ℂ} (hz : denom s z ≠ 0) :
    Complex.normSq (map s z - ((-1 : ℝ) : ℂ)) = 2 ↔ ‖z‖ = 1 := by
  have h : Complex.normSq (map s z - ((-1 : ℝ) : ℂ)) - 2 =
      -8 * √2 * (side s).re * (Complex.normSq z - 1) / Complex.normSq (denom s z) := by
    rw [← normSq_numer_add, map, Complex.ofReal_neg, Complex.ofReal_one, sub_neg_eq_add,
      div_add_one hz, Complex.normSq_div, sub_div,
      mul_div_cancel_right₀ _ (Complex.normSq_pos.2 hz).ne']
  rw [← sub_eq_zero, h, ← pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero,
    ← Complex.normSq_eq_norm_sq]
  simp [side_re_ne_zero, (Complex.normSq_pos.2 hz).ne', sub_eq_zero]

/-- **On the closed upper half disc neither numerator nor denominator vanishes.** -/
theorem ne_zero_of_mem_halfDisc (s : Bool) {z : ℂ} (hn : ‖z‖ ≤ 1) (him : 0 ≤ z.im) :
    denom s z ≠ 0 ∧ numer s z ≠ 0 := by
  have h2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  have h1 : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg z) hn
  have hP : Complex.normSq (coeffP s) = 4 - 2 * √2 * (side s).re := by
    cases s <;> simp [coeffP, side, Complex.normSq_apply] <;>
      nlinarith [sqrtTwo_mul_sqrtTwo]
  have hQ : Complex.normSq (coeffQ s) = 4 + 2 * √2 * (side s).re := by
    cases s <;> simp [coeffQ, side, Complex.normSq_apply] <;>
      nlinarith [sqrtTwo_mul_sqrtTwo]
  have him' : (coeffP s * (starRingEnd ℂ) (coeffQ s)).im = 2 * √2 * (side s).re := by
    cases s <;> simp [coeffP, coeffQ, side] <;> ring
  constructor
  · intro h
    rw [denom] at h
    have e : z * Complex.normSq (coeffQ s) = -(coeffP s * (starRingEnd ℂ) (coeffQ s)) := by
      rw [Complex.normSq_eq_conj_mul_self]
      linear_combination (starRingEnd ℂ) (coeffQ s) * h
    have e1 := congrArg Complex.im e
    have e2 : Complex.normSq z * Complex.normSq (coeffQ s) = Complex.normSq (coeffP s) := by
      rw [← map_mul, show z * coeffQ s = -coeffP s by linear_combination h, Complex.normSq_neg]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Complex.neg_im, him'] at e1
    rw [hP, hQ] at e2
    rw [hQ] at e1
    cases s <;> simp [side] at e1 e2 <;> nlinarith [sqrtTwo_mul_sqrtTwo]
  · intro h
    have h0 : coeffP s * z + coeffQ s = 0 := (mul_eq_zero.1 h).resolve_left Complex.I_ne_zero
    have e : z * Complex.normSq (coeffP s) =
        -(starRingEnd ℂ) (coeffP s * (starRingEnd ℂ) (coeffQ s)) := by
      rw [Complex.normSq_eq_conj_mul_self, map_mul, Complex.conj_conj]
      linear_combination (starRingEnd ℂ) (coeffP s) * h0
    have e1 := congrArg Complex.im e
    have e2 : Complex.normSq z * Complex.normSq (coeffP s) = Complex.normSq (coeffQ s) := by
      rw [← map_mul, show z * coeffP s = -coeffQ s by linear_combination h0, Complex.normSq_neg]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Complex.neg_im, Complex.conj_im, him', neg_neg] at e1
    rw [hP, hQ] at e2
    rw [hP] at e1
    cases s <;> simp [side] at e1 e2 <;> nlinarith [sqrtTwo_mul_sqrtTwo]

theorem map_neg_one (s : Bool) : map s (-1) = -Complex.I := by
  have h : denom s (-1) ≠ 0 := (ne_zero_of_mem_halfDisc s (by simp) (by simp)).1
  rw [map, div_eq_iff h, numer, denom]
  ring

theorem map_one (s : Bool) : map s 1 = Complex.I := by
  have h : denom s 1 ≠ 0 := (ne_zero_of_mem_halfDisc s (by simp) (by simp)).1
  rw [map, div_eq_iff h, numer, denom]
  ring

/-! ### The open sets and the embedding -/

/-- The plane less the pole, the zero and `-i`. -/
def planeOpens (s : Bool) : TopologicalSpace.Opens (Fin 1 → ℂ) :=
  ⟨{z | denom s (z 0) ≠ 0 ∧ numer s (z 0) ≠ 0 ∧ z 0 ≠ -Complex.I}, by
    refine (isOpen_ne_fun (f := fun z : Fin 1 → ℂ => denom s (z 0)) ?_ continuous_const).inter
      ((isOpen_ne_fun (f := fun z : Fin 1 → ℂ => numer s (z 0)) ?_ continuous_const).inter
        (isOpen_ne_fun (continuous_apply 0) continuous_const)) <;>
    · simp only [denom, numer]
      fun_prop⟩

variable (Φ : Equator ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Equator)

/-- The points of the product over the image of the plane set. -/
def targetOpens (s : Bool) : TopologicalSpace.Opens (SymmetricProductSpace Equator 1) :=
  ⟨(fun x => (Φ (singleDiffeo.symm x) : ℂ)) ⁻¹'
    {w | Complex.I * coeffP s - coeffQ s * w ≠ 0 ∧ inv s w ≠ -Complex.I}, by
    have hsub : IsOpen {w : ℂ | Complex.I * coeffP s - coeffQ s * w ≠ 0 ∧
        inv s w ≠ -Complex.I} := by
      have hU : IsOpen {w : ℂ | Complex.I * coeffP s - coeffQ s * w ≠ 0} :=
        isOpen_ne_fun (by fun_prop) continuous_const
      refine ContinuousOn.isOpen_inter_preimage ?_ hU isOpen_compl_singleton
      exact ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => hw
    exact hsub.preimage (continuous_subtype_val.comp
      (Φ.continuous.comp singleDiffeo.symm.continuous))⟩

/-- The map of the plane set into the annulus. -/
def annulusMap (s : Bool) (z : planeOpens s) : Equator :=
  ⟨map s (z.1 0), div_ne_zero z.2.2.1 z.2.1⟩

theorem differentiableAt_map (s : Bool) {z : Fin 1 → ℂ} (hz : z ∈ planeOpens s) :
    DifferentiableAt ℂ (fun v : Fin 1 → ℂ => map s (v 0)) z := by
  have h1 : DifferentiableAt ℂ (fun v : Fin 1 → ℂ => numer s (v 0)) z := by
    simp only [numer]; fun_prop
  have h2 : DifferentiableAt ℂ (fun v : Fin 1 → ℂ => denom s (v 0)) z := by
    simp only [denom]; fun_prop
  show DifferentiableAt ℂ (fun v : Fin 1 → ℂ => numer s (v 0) / denom s (v 0)) z
  simp only [div_eq_mul_inv]
  exact h1.fun_mul (h2.inv hz.1)

theorem contMDiff_annulusMap (s : Bool) :
    ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) ∞ (annulusMap s) := fun z => by
  refine (ContMDiffAt.subtypeVal_comp_iff equatorOpens (annulusMap s) z).1 ?_
  have h1 : ContDiffAt ℝ ∞ (fun v : Fin 1 → ℂ => numer s (v 0)) z.1 := by
    simp only [numer]; fun_prop
  have h2 : ContDiffAt ℝ ∞ (fun v : Fin 1 → ℂ => denom s (v 0)) z.1 := by
    simp only [denom]; fun_prop
  exact (h1.mul (h2.inv z.2.1)).contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt

/-- **The embedding** of the plane set in the first symmetric product. -/
def embedding (s : Bool) :
    planeOpens s ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℂ), 𝓘(ℝ, Fin 1 → ℂ)⟯ targetOpens Φ s where
  toFun z := ⟨single (Φ.symm (annulusMap s z)), by
    have hd : Complex.I * coeffP s - coeffQ s * map s (z.1 0) ≠ 0 := fun h => by
      have e : Complex.I * coeffP s * denom s (z.1 0) - coeffQ s * numer s (z.1 0) = 0 := by
        rw [map, mul_div_assoc', sub_eq_zero, eq_div_iff z.2.1] at h
        rw [h, sub_self]
      refine mul_ne_zero Complex.I_ne_zero (det_ne_zero s) ?_
      rw [← e, numer, denom]
      ring
    show Complex.I * coeffP s -
        coeffQ s * (Φ (entry (single (Φ.symm (annulusMap s z)))) : ℂ) ≠ 0 ∧
      inv s (Φ (entry (single (Φ.symm (annulusMap s z)))) : ℂ) ≠ -Complex.I
    rw [entry_single, Φ.apply_symm_apply]
    exact ⟨hd, by
      show inv s (map s (z.1 0)) ≠ _
      rw [inv_map z.2.1]
      exact z.2.2.2⟩⟩
  invFun x := ⟨fun _ => inv s (Φ (singleDiffeo.symm x.1) : ℂ), by
    obtain ⟨h, h'⟩ := x.2
    refine ⟨fun hd => ?_, fun hn => ?_, h'⟩
    · rw [denom_inv h] at hd
      exact div_ne_zero (mul_ne_zero Complex.I_ne_zero (det_ne_zero s)) h hd
    · have := map_inv h
      rw [map, hn, zero_div] at this
      exact (Φ (singleDiffeo.symm x.1)).ne_zero this.symm⟩
  left_inv z := Subtype.ext (funext fun k => by
    show inv s (Φ (entry (single (Φ.symm (annulusMap s z)))) : ℂ) = z.1 k
    rw [entry_single, Φ.apply_symm_apply, Subsingleton.elim k 0]
    exact inv_map z.2.1)
  right_inv x := Subtype.ext (by
    show single (Φ.symm _) = x.1
    refine (congrArg (fun w => single (Φ.symm w))
      (Subtype.ext (map_inv x.2.1) : _ = Φ (singleDiffeo.symm x.1))).trans ?_
    rw [Φ.symm_apply_apply]
    exact single_entry x.1)
  contMDiff_toFun := fun z => (ContMDiffAt.subtypeVal_comp_iff (targetOpens Φ s) _ z).1
    ((singleDiffeo.contMDiff.comp (Φ.symm.contMDiff.comp (contMDiff_annulusMap s))) z)
  contMDiff_invFun := fun x => by
    refine (ContMDiffAt.subtypeVal_comp_iff (planeOpens s) _ x).1 ?_
    have hf : ContDiffAt ℝ ∞ (fun (w : ℂ) (_ : Fin 1) => inv s w)
        (Φ (singleDiffeo.symm x.1) : ℂ) :=
      contDiffAt_pi.2 fun _ => ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const).mul
        ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).inv x.2.1)
    exact hf.contMDiffAt.comp
      (f := fun x : targetOpens Φ s => (Φ (singleDiffeo.symm x.1) : ℂ)) x
      ((contMDiff_subtype_val.comp
      (Φ.contMDiff.comp (singleDiffeo.symm.contMDiff.comp contMDiff_subtype_val))) x)

theorem coe_embedding (s : Bool) (z : planeOpens s) :
    (embedding Φ s z : SymmetricProductSpace Equator 1) = single (Φ.symm (annulusMap s z)) :=
  rfl

/-- The derivative of the map into the annulus, on the model spaces. -/
def annulusDeriv (s : Bool) (z : planeOpens s) : (Fin 1 → ℂ) →L[ℝ] ℂ :=
  mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) (annulusMap s) z

/-- The derivative of the map into the annulus commutes with multiplication by `i`. -/
theorem annulusDeriv_smul_I (s : Bool) (z : planeOpens s) (v : Fin 1 → ℂ) :
    annulusDeriv s z (Complex.I • v) = Complex.I * annulusDeriv s z v := by
  have hd := differentiableAt_map s z.2
  have h1 := mfderiv_comp z
    ((contMDiff_subtype_val (n := ∞) (annulusMap s z)).mdifferentiableAt (by simp))
    ((contMDiff_annulusMap s z).mdifferentiableAt (by simp))
  rw [FarFloer.Sutured.mfderiv_opens_val] at h1
  have h2 : mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) (annulusMap s) z =
      (fderiv ℂ (fun v : Fin 1 → ℂ => map s (v 0)) z.1).restrictScalars ℝ := by
    rw [← hd.fderiv_restrictScalars ℝ, ← mfderiv_eq_fderiv,
      ← FarFloer.Sutured.mfderiv_comp_opens_val (planeOpens s) _ z]
    exact h1.symm.trans rfl
  rw [annulusDeriv, h2]
  exact (fderiv ℂ (fun v : Fin 1 → ℂ => map s (v 0)) z.1).map_smul Complex.I v

/-- **The embedding carries multiplication by `i` to the pulled-back structure.** -/
theorem intertwines_embedding (s : Bool) :
    Intertwines (embedding Φ s)
      (FarFloer.Sutured.restrictPath (planeOpens s) PlaneModel.standardStructure)
      (FarFloer.Sutured.restrictPath (targetOpens Φ s) (pullPath Φ)) := fun τ z v₀ => by
  obtain ⟨v, rfl⟩ : ∃ v : Fin 1 → ℂ, v = v₀ := ⟨v₀, rfl⟩
  set A : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
    mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (embedding Φ s) z
  set B : (Fin 1 → ℂ) →L[ℝ] ℂ := annulusDeriv s z
  set x : SymmetricProductSpace Equator 1 := (embedding Φ s z : SymmetricProductSpace Equator 1)
  have hA : ∀ u : Fin 1 → ℂ, symDeriv Φ x (A u) = singleDeriv (annulusMap s z) (B u) := by
    intro u
    have e : (symDiffeo Φ : _ → SymmetricProductSpace Equator 1) ∘
        (Subtype.val : targetOpens Φ s → SymmetricProductSpace Equator 1) ∘ embedding Φ s =
        single ∘ annulusMap s := funext fun y => by
      show symDiffeo Φ (single (Φ.symm (annulusMap s y))) = single (annulusMap s y)
      rw [symDiffeo_single, Φ.apply_symm_apply]
    have hv := (contMDiff_subtype_val (I := 𝓘(ℝ, Fin 1 → ℂ)) (n := ∞)
      (embedding Φ s z)).mdifferentiableAt (by simp)
    have hE := (embedding Φ s).mdifferentiable (by simp) z
    have h0 := mfderiv_comp z hv hE
    rw [FarFloer.Sutured.mfderiv_opens_val] at h0
    have h1 := mfderiv_comp z ((symDiffeo Φ).mdifferentiable (by simp) x) (hv.comp z hE)
    have hs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) (single (S := Equator))
        (annulusMap s z) := (singleDiffeo (S := Equator)).mdifferentiable (by simp) _
    have h2 := mfderiv_comp z hs ((contMDiff_annulusMap s z).mdifferentiableAt (by simp))
    have h3 : mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)
        ((symDiffeo Φ : _ → SymmetricProductSpace Equator 1) ∘
          (Subtype.val : targetOpens Φ s → SymmetricProductSpace Equator 1) ∘ embedding Φ s) z =
        mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (single ∘ annulusMap s) z := by rw [e]
    refine Eq.trans ?_ (DFunLike.congr_fun (h1.symm.trans (h3.trans h2)) u)
    exact congrArg (symDeriv Φ x) (DFunLike.congr_fun h0 u).symm
  refine (symDeriv Φ x).injective ?_
  show symDeriv Φ x (A (Complex.I • v)) =
    symDeriv Φ x ((symDeriv Φ x).symm (Complex.I • symDeriv Φ x (A v)))
  refine (hA (Complex.I • v)).trans ?_
  rw [annulusDeriv_smul_I s z v,
    singleDeriv_mul_I, ← hA]
  exact ((symDeriv Φ x).apply_symm_apply _).symm

end FloerTheory.SuturedShellSigns.RoundBigons
