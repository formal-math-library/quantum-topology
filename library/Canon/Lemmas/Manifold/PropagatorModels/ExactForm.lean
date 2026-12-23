/-
Gauss's propagator changed by an exact form.
-/
import Canon.Lemmas.Manifold.PropagatorModels.GaussForm
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Gauss's propagator changed by an exact form

Let `r` be the product of the distances of a pair of points of three-space, in inverted coordinates,
from the places where a configuration degenerates.  Gauss's form plus the exact form
`d(f r ^ n) ∧ d(x₀ - y₀)` is a propagator for every smooth function `f` of two points that does not
change under their exchange and every `n ≥ 1`.  With a real power of `r` it is one only if the
exponent is a natural number: otherwise the form extends to the boundary, with as many derivatives
as the exponent allows, but not smoothly.

## Main results

* `Manifold.PropagatorSanity.isPropagator_corrected`
* `Manifold.PropagatorSanity.isPropagator_corrected_rpow_iff`
-/

noncomputable section

namespace Manifold.PropagatorSanity

open Set Module EuclideanGeometry
open scoped Manifold ContDiff RealInnerProductSpace

/-- A real power of the positive numbers below one extends smoothly to zero only if the exponent is
a natural number. -/
theorem exists_nat_eq_of_contDiffOn_rpow {g : ℝ → ℝ} {b : ℝ} (hg : ContDiffOn ℝ ∞ g (Ico 0 1))
    (h : ∀ s ∈ Ioo (0 : ℝ) 1, g s = s ^ b) : ∃ n : ℕ, b = n := by
  obtain ⟨m, hm⟩ := exists_nat_gt b
  induction m generalizing g b with
  | zero =>
    have hne : (nhdsWithin (0 : ℝ) (Ioo 0 1)).NeBot := left_nhdsWithin_Ioo_neBot one_pos
    have h₁ : Filter.Tendsto g (nhdsWithin 0 (Ioo 0 1)) (nhds (g 0)) :=
      (hg.continuousOn 0 ⟨le_rfl, one_pos⟩).mono_left (nhdsWithin_mono _ Ioo_subset_Ico_self)
    have h₂ := (tendsto_rpow_neg_nhdsGT_zero (by simpa using hm)).mono_left
      (nhdsWithin_mono (0 : ℝ) fun s (hs : s ∈ Ioo (0 : ℝ) 1) => hs.1)
    refine absurd (h₂.congr' ?_) (not_tendsto_atTop_of_tendsto_nhds h₁)
    filter_upwards [self_mem_nhdsWithin] with s hs using (h s hs).symm
  | succ m ih =>
    rcases eq_or_ne b 0 with rfl | hb
    · exact ⟨0, by simp⟩
    have hd : ContDiffOn ℝ ∞ (fun s => b⁻¹ * derivWithin g (Ico 0 1) s) (Ico 0 1) :=
      contDiffOn_const.mul (hg.derivWithin (uniqueDiffOn_Ico 0 1) le_rfl)
    obtain ⟨n, hn⟩ := ih (b := b - 1) hd (fun s hs => by
      have he : g =ᶠ[nhds s] fun s => s ^ b := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using h t ht
      rw [derivWithin_of_mem_nhds (Ico_mem_nhds hs.1 hs.2), he.deriv_eq,
        (Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')).deriv]
      field_simp) (by push_cast at hm; linarith)
    exact ⟨n + 1, by push_cast; linarith⟩

/-- The difference of the first coordinates of two points. -/
def difference : E × E →L[ℝ] ℝ :=
  (EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)

/-- The exterior product of two linear forms. -/
def wedgeForm {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (ℓ m : P →L[ℝ] ℝ) :
    P [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    (ℓ.smulRight (ContinuousAlternatingMap.ofSubsingleton ℝ P ℝ (0 : Fin 1) m))

theorem wedgeForm_apply {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (ℓ m : P →L[ℝ] ℝ)
    (u v : P) : wedgeForm ℓ m ![u, v] = ℓ u * m v - ℓ v * m u := by
  simp [wedgeForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
    Fin.removeNth]
  ring

/-- Gauss's form plus the exact form `dh ∧ d(x₀ - y₀)`. -/
def corrected (h : E × E → ℝ) (p : E × E) : TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ :=
  show (E × E) [⋀^Fin 2]→L[ℝ] ℝ from pullSolid gap p + wedgeForm (fderiv ℝ h p) difference

theorem formInChartB_corrected (h : E × E → ℝ) (p₀ : E × E) :
    formInChartB ((𝓡 3).prod (𝓡 3)) p₀ (corrected h) =
      fun z => pullSolid gap z + wedgeForm (fderiv ℝ h z) difference := by
  funext z
  unfold formInChartB
  rw [show (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm z = z by simp [chartAt_self_eq]]
  ext v
  simp [corrected, chartAt_self_eq, fderivWithin_id]
  rfl

/-- The exact form does not change a boundary value when the function is smooth up to the face and
constant on it. -/
theorem hasBoundaryValue_corrected {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    {Q : P → E × E} {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ} {G : P → E} {h : E × E → ℝ}
    {H : P → ℝ} (hG : HasBoundaryValue gaussForm Q dom depth G) (hQ : ContDiff ℝ ∞ Q)
    (hH : ∀ q ∈ dom, ContDiffAt ℝ ∞ H q)
    (hin : ∀ q ∈ dom, (∀ i, 0 < depth i q) →
      DifferentiableAt ℝ h (Q q) ∧ (fun x => h (Q x)) =ᶠ[nhds q] H)
    (hface : ∀ i, ∀ q ∈ dom, depth i q = 0 → ∀ a, depth i a = 0 → fderiv ℝ H q a = 0) :
    HasBoundaryValue (corrected h) Q dom depth G := by
  obtain ⟨F, hF, hFin, hb⟩ := hG
  let pulled : P → P [⋀^Fin 2]→L[ℝ] ℝ := fun q =>
    wedgeForm (fderiv ℝ H q) (difference.comp (fderiv ℝ Q q))
  have hpulled : ∀ q ∈ dom, ContDiffAt ℝ ∞ pulled q := fun q hq =>
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ P ℝ).contDiff.contDiffAt.comp q
      (((hH q hq).fderiv_right le_rfl).smulRight
        ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := P) (F := ℝ)
          (0 : Fin 1)).contDiff.contDiffAt.comp q
            (contDiffAt_const.clm_comp (hQ.fderiv_right le_rfl).contDiffAt)))
  have e : ∀ v : Fin 2 → P, v = ![v 0, v 1] := fun v => by ext i : 1; fin_cases i <;> rfl
  refine ⟨F + pulled, hF.add fun q hq => (hpulled q hq).contDiffWithinAt, fun q hq hpos => ?_,
    fun i q hq h0 a b ha hb' => ?_⟩
  · have hd := hQ.differentiable (by simp) q
    simp only [Pi.add_apply, hFin q hq hpos, mfderiv_pair hd]
    obtain ⟨hh, heq⟩ := hin q hq hpos
    have hcomp : fderiv ℝ H q = (fderiv ℝ h (Q q)).comp (fderiv ℝ Q q) := by
      rw [← heq.fderiv_eq]
      exact (hh.hasFDerivAt.comp q hd.hasFDerivAt).fderiv
    have hp : pulled q = (wedgeForm (fderiv ℝ h (Q q)) difference).compContinuousLinearMap
        (fderiv ℝ Q q) := by
      ext v
      have e' : ⇑(fderiv ℝ Q q) ∘ ![v 0, v 1] = ![fderiv ℝ Q q (v 0), fderiv ℝ Q q (v 1)] := by
        ext i : 1; fin_cases i <;> rfl
      rw [e v, ContinuousAlternatingMap.compContinuousLinearMap_apply, e', wedgeForm_apply]
      simp only [wedgeForm_apply, hcomp]
      rfl
    rw [hp]
    rfl
  · rw [← hb i q hq h0 a b ha hb']
    show F q ![a, b] + wedgeForm (fderiv ℝ H q) (difference.comp (fderiv ℝ Q q)) ![a, b] = _
    rw [wedgeForm_apply, hface i q hq h0 a ha, hface i q hq h0 b hb']
    simp

/-- The pairs of distinct points other than the point at infinity. -/
def pairsOff : Set (E × E) := {p | p.1 ≠ p.2 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0}

theorem isOpen_pairsOff : IsOpen pairsOff :=
  (isOpen_ne_fun continuous_fst continuous_snd).inter
    ((isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const))

theorem contDiffAt_wedgeForm {h : E × E → ℝ} {p : E × E} (hh : ContDiffAt ℝ ∞ h p) :
    ContDiffAt ℝ ∞ (fun z => wedgeForm (fderiv ℝ h z) difference) p :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (E × E) ℝ).contDiff.contDiffAt.comp p
    ((hh.fderiv_right le_rfl).smulRight contDiffAt_const)

theorem smooth_corrected {h : E × E → ℝ} (hh : ∀ p ∈ pairsOff, ContDiffAt ℝ ∞ h p) (p₀ : E × E) :
    ContDiffOn ℝ ∞ (formInChartB ((𝓡 3).prod (𝓡 3)) p₀ (corrected h))
    ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).target ∩
      (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm ⁻¹' {p | p.1 ≠ p.2 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0}) := by
  rw [formInChartB_corrected, ← formInChartB_gaussForm p₀]
  refine (smooth_gaussForm p₀).add fun z hz => (contDiffAt_wedgeForm (hh z ?_)).contDiffWithinAt
  simpa [extChartAt_prod, chartAt_self_eq, pairsOff] using hz.2

theorem closed_corrected {h : E × E → ℝ} (hh : ∀ p ∈ pairsOff, ContDiffAt ℝ ∞ h p) {p : E × E}
    (hp : p.1 ≠ p.2) (h₁ : p.1 ≠ 0) (h₂ : p.2 ≠ 0) :
    extDeriv ((𝓡 3).prod (𝓡 3)) (corrected h) p = 0 := by
  have hr : Set.range ((𝓡 3).prod (𝓡 3)) = univ := by simp [modelWithCornersSelf_coe]
  have he : extChartAt ((𝓡 3).prod (𝓡 3)) p p = p := by simp [chartAt_self_eq]
  have hgauss := closed_gaussForm hp h₁ h₂
  unfold extDeriv at hgauss ⊢
  rw [formInChartB_gaussForm, hr, he, extDerivWithin_univ] at hgauss
  rw [formInChartB_corrected, hr, he, extDerivWithin_univ]
  replace hgauss : _root_.extDeriv (pullSolid gap) p = 0 := hgauss
  show _root_.extDeriv (fun z => pullSolid gap z + wedgeForm (fderiv ℝ h z) difference) p = 0
  let θ : E × E → (E × E) [⋀^Fin 1]→L[ℝ] ℝ := fun z => h z •
    ContinuousAlternatingMap.ofSubsingleton ℝ (E × E) ℝ (0 : Fin 1) difference
  have hev : (fun z => wedgeForm (fderiv ℝ h z) difference) =ᶠ[nhds p] _root_.extDeriv θ := by
    filter_upwards [isOpen_pairsOff.mem_nhds ⟨hp, h₁, h₂⟩] with z hz
    unfold wedgeForm _root_.extDeriv
    exact congrArg _ ((((hh z hz).differentiableAt (by simp)).hasFDerivAt.smul_const
      (ContinuousAlternatingMap.ofSubsingleton ℝ (E × E) ℝ (0 : Fin 1) difference)).fderiv).symm
  have hz : _root_.extDeriv (fun z => wedgeForm (fderiv ℝ h z) difference) p = 0 := by
    rw [hev.extDeriv_eq]
    exact extDeriv_extDeriv_apply ((hh p ⟨hp, h₁, h₂⟩).smul contDiffAt_const)
      (by simp; exact WithTop.coe_le_coe.2 le_top)
  rw [extDeriv_fun_add ((contDiffAt_pullSolid (contDiffAt_gap h₁ h₂)
      (gap_ne_zero hp)).differentiableAt (by simp))
        ((contDiffAt_wedgeForm (hh p ⟨hp, h₁, h₂⟩)).differentiableAt (by simp)), hgauss, hz,
    add_zero]

theorem antisymm_corrected {h : E × E → ℝ} (hh : ∀ p : E × E, h p.swap = h p) {x y : E}
    (hx : x ≠ 0) (hy : y ≠ 0) (a b a' b' : E) :
    corrected h (y, x) ![(b, a), (b', a')] = -corrected h (x, y) ![(a, b), (a', b')] := by
  have hs : ∀ u w : E, fderiv ℝ h (y, x) (u, w) = fderiv ℝ h (x, y) (w, u) := by
    intro u w
    have hc : h = h ∘ ContinuousLinearEquiv.prodComm ℝ E E := funext fun p => (hh p).symm
    conv_lhs => rw [hc]
    rw [ContinuousLinearEquiv.comp_right_fderiv]
    rfl
  show gaussForm (y, x) ![(b, a), (b', a')] +
      wedgeForm (fderiv ℝ h (y, x)) difference ![(b, a), (b', a')] =
    -(gaussForm (x, y) ![(a, b), (a', b')] +
      wedgeForm (fderiv ℝ h (x, y)) difference ![(a, b), (a', b')])
  rw [antisymm_gaussForm hx hy, wedgeForm_apply, wedgeForm_apply, hs, hs]
  simp [difference]
  ring

/-- The product of the distances of a pair from the places where a configuration degenerates: either
point at infinity, or the two points equal. -/
def spread (p : E × E) : ℝ := ‖p.1‖ * ‖p.2‖ * ‖p.1 - p.2‖

theorem spread_pos {p : E × E} (hp : p ∈ pairsOff) : 0 < spread p :=
  mul_pos (mul_pos (norm_pos_iff.2 hp.2.1) (norm_pos_iff.2 hp.2.2))
    (norm_pos_iff.2 (sub_ne_zero.2 hp.1))

theorem contDiffAt_spread {p : E × E} (hp : p ∈ pairsOff) : ContDiffAt ℝ ∞ spread p :=
  ((contDiffAt_fst.norm ℝ hp.2.1).mul (contDiffAt_snd.norm ℝ hp.2.2)).mul
    ((contDiffAt_fst.sub contDiffAt_snd).norm ℝ (sub_ne_zero.2 hp.1))

theorem contDiffAt_norm_mul {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {u v w : P → E}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) {q : P} (hu0 : u q ≠ 0)
    (hv0 : v q ≠ 0) (hw0 : w q ≠ 0) : ContDiffAt ℝ ∞ (fun x => ‖u x‖ * ‖v x‖ * ‖w x‖) q :=
  ((hu.contDiffAt.norm ℝ hu0).mul (hv.contDiffAt.norm ℝ hv0)).mul (hw.contDiffAt.norm ℝ hw0)

/-- The boundary value of Gauss's form is not changed by an exact form whose function is divisible
by the product of the distances. -/
theorem hasBoundaryValue_spread {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    {Q : P → E × E} {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ} {G : P → E} {f : E × E → ℝ}
    (hf : ContDiff ℝ ∞ f) {n : ℕ} (hn : n ≠ 0) (hG : HasBoundaryValue gaussForm Q dom depth G)
    (hQ : ContDiff ℝ ∞ Q) (m : P → ℝ) (u v w : P → E) (hm : ContDiff ℝ ∞ m)
    (hmd : ∀ i, ∃ c : P → ℝ, Differentiable ℝ c ∧ ∀ q, m q = depth i q * c q)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (h0 : ∀ q ∈ dom, u q ≠ 0 ∧ v q ≠ 0 ∧ w q ≠ 0)
    (hpos : ∀ q, (∀ i, 0 < depth i q) → 0 < m q)
    (hs : ∀ q, (∀ i, 0 < depth i q) → spread (Q q) = m q * (‖u q‖ * ‖v q‖ * ‖w q‖)) :
    HasBoundaryValue (corrected fun p => f p * spread p ^ n) Q dom depth G := by
  have hC : ∀ q ∈ dom, ContDiffAt ℝ ∞ (fun x => ‖u x‖ * ‖v x‖ * ‖w x‖) q := fun q hq =>
    contDiffAt_norm_mul hu hv hw (h0 q hq).1 (h0 q hq).2.1 (h0 q hq).2.2
  generalize hCd : (fun x => ‖u x‖ * ‖v x‖ * ‖w x‖) = C at hC
  have hs' : ∀ q, (∀ i, 0 < depth i q) → spread (Q q) = m q * C q := fun q hq =>
    (hs q hq).trans (congrArg (m q * ·) (congrFun hCd q))
  have hC0 : ∀ q ∈ dom, 0 < C q := fun q hq => by
    rw [← hCd]
    exact mul_pos (mul_pos (norm_pos_iff.2 (h0 q hq).1) (norm_pos_iff.2 (h0 q hq).2.1))
      (norm_pos_iff.2 (h0 q hq).2.2)
  refine hasBoundaryValue_corrected (H := fun q => f (Q q) * (m q * C q) ^ n) hG hQ
    (fun q hq => ((hf.comp hQ).contDiffAt).mul ((hm.contDiffAt.mul (hC q hq)).pow n))
    (fun q hq hq' => ⟨?_, ?_⟩) fun i q hq h0 a ha => ?_
  · have hp : Q q ∈ pairsOff := by
      have h' : 0 < spread (Q q) := by
        rw [hs' q hq']
        exact mul_pos (hpos q hq') (hC0 q hq)
      refine ⟨fun h => h'.ne' (by simp [spread, h]), fun h => h'.ne' (by simp [spread, h]),
        fun h => h'.ne' (by simp [spread, h])⟩
    exact ((hf.differentiable (by simp)) _).mul
      (((contDiffAt_spread hp).differentiableAt (by simp)).pow n)
  · filter_upwards [Filter.eventually_all.2 fun i =>
      (depth i).continuous.continuousAt.eventually (lt_mem_nhds (hq' i))] with x hx
    rw [hs' x hx]
  · obtain ⟨c, hc, hmc⟩ := hmd i
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have he : (fun q => f (Q q) * (m q * C q) ^ (k + 1)) =
        fun q => depth i q * (f (Q q) * (c q * C q * (m q * C q) ^ k)) := by
      funext x
      rw [pow_succ]
      nth_rw 2 [hmc x]
      ring
    have hK : DifferentiableAt ℝ (fun q => f (Q q) * (c q * C q * (m q * C q) ^ k)) q :=
      ((hf.comp hQ).differentiable (by simp) q).mul
        (((hc q).mul ((hC q hq).differentiableAt (by simp))).mul
          (((hm.differentiable (by simp) q).mul ((hC q hq).differentiableAt (by simp))).pow k))
    rw [he, show fderiv ℝ (fun q => depth i q * (f (Q q) * (c q * C q * (m q * C q) ^ k))) q = _
      from ((depth i).hasFDerivAt.mul hK.hasFDerivAt).fderiv]
    simp [h0, ha]

section Faces

variable {f : E × E → ℝ} (hf : ContDiff ℝ ∞ f) {n : ℕ} (hn : n ≠ 0)
include hf hn

theorem hasDiagonalValue_spread (x₀ : E) :
    HasDiagonalValue (corrected fun p => f p * spread p ^ n) (id : E → E) translations x₀ := by
  have hQ : (fun q : E × ℝ × E => ((extChartAt (𝓡 3) x₀).symm (polarMap q).1,
      (extChartAt (𝓡 3) x₀).symm (polarMap q).2)) = fun q => (q.1, q.1 + q.2.1 • q.2.2) := by
    simp only [extChartAt_symm_flat, polarMap]
  have h := hasDiagonalValue_gaussForm x₀
  unfold HasDiagonalValue at h ⊢
  rw [hQ] at h ⊢
  refine hasBoundaryValue_spread hf hn h (by fun_prop) (fun q => q.2.1) (fun q => q.1)
    (fun q => q.1 + q.2.1 • q.2.2) (fun q => q.2.2) (by fun_prop)
    (fun i => ⟨fun _ => 1, differentiable_const _, fun q => (mul_one _).symm⟩) (by fun_prop)
    (by fun_prop) (by fun_prop) (fun q hq => ⟨?_, ?_, hq.1.2.2.2⟩) (fun q hpos => hpos 0)
    fun q hpos => ?_
  · simpa [chartAt_self_eq, polarMap] using hq.2.1
  · simpa [chartAt_self_eq, polarMap] using hq.2.2
  · have ht : 0 < q.2.1 := hpos 0
    simp only [spread, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.le]
    ring

theorem hasFirstInfinityValue_spread (x₀ : E) :
    HasFirstInfinityValue (corrected fun p => f p * spread p ^ n) (id : E → E) 1 x₀ := by
  have hQ : (fun q : ℝ × E × E => (id (q.1 • q.2.1), (extChartAt (𝓡 3) x₀).symm q.2.2)) =
      fun q => (q.1 • q.2.1, q.2.2) := by
    simp only [extChartAt_symm_flat, id]
  have h := hasFirstInfinityValue_gaussForm x₀
  unfold HasFirstInfinityValue at h ⊢
  rw [hQ] at h ⊢
  refine hasBoundaryValue_spread hf hn h (by fun_prop) (fun q => q.1) (fun q => q.2.1)
    (fun q => q.2.2) (fun q => q.1 • q.2.1 - q.2.2) (by fun_prop)
    (fun i => ⟨fun _ => 1, differentiable_const _, fun q => (mul_one _).symm⟩) (by fun_prop)
    (by fun_prop) (by fun_prop) (fun q hq => ⟨hq.2.1, ?_, sub_ne_zero.2 fun he => ?_⟩)
    (fun q hpos => hpos 0) fun q hpos => ?_
  · simpa [chartAt_self_eq] using hq.2.2.2.2.1
  · exact hq.2.2.2.2.2 (by simp [chartAt_self_eq, he])
  · have hs : 0 < q.1 := hpos 0
    simp only [spread, norm_smul, Real.norm_of_nonneg hs.le]
    ring

theorem hasInfinityValue_spread :
    HasInfinityValue (corrected fun p => f p * spread p ^ n) (id : E → E) 1 := by
  refine hasBoundaryValue_spread hf hn hasInfinityValue_gaussForm (by simp only [id]; fun_prop)
    (fun q => q.1 ^ 3 * q.2.1) (fun q => q.2.2.1) (fun q => q.2.2.1 + q.2.1 • q.2.2.2)
    (fun q => q.2.2.2) (by fun_prop) (fun i => ?_) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun q hq => ⟨hq.2.2.1, hq.2.2.2.2.1, hq.2.2.2.1⟩)
    (fun q hpos => mul_pos (pow_pos (hpos 0) 3) (hpos 1)) fun q hpos => ?_
  · fin_cases i
    · exact ⟨fun q => q.1 ^ 2 * q.2.1, by fun_prop,
        fun q => (by ring : q.1 ^ 3 * q.2.1 = q.1 * (q.1 ^ 2 * q.2.1))⟩
    · exact ⟨fun q => q.1 ^ 3, by fun_prop, fun q => mul_comm _ _⟩
  · have hs : 0 < q.1 := hpos 0
    have ht : 0 < q.2.1 := hpos 1
    simp only [spread, id, ← smul_sub, sub_add_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le]
    ring

theorem hasFasterInfinityValue_spread :
    HasFasterInfinityValue (corrected fun p => f p * spread p ^ n) (id : E → E) 1 := by
  refine hasBoundaryValue_spread hf hn hasFasterInfinityValue_gaussForm
    (by simp only [id]; fun_prop) (fun q => q.1 ^ 3 * q.2.1) (fun q => q.2.2.1)
    (fun q => q.2.2.2) (fun q => q.2.1 • q.2.2.1 - q.2.2.2) (by fun_prop) (fun i => ?_)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun q hq => ⟨hq.2.2.1, hq.2.2.2.1, sub_ne_zero.2 hq.2.2.2.2.1⟩)
    (fun q hpos => mul_pos (pow_pos (hpos 0) 3) (hpos 1)) fun q hpos => ?_
  · fin_cases i
    · exact ⟨fun q => q.1 ^ 2 * q.2.1, by fun_prop,
        fun q => (by ring : q.1 ^ 3 * q.2.1 = q.1 * (q.1 ^ 2 * q.2.1))⟩
    · exact ⟨fun q => q.1 ^ 3, by fun_prop, fun q => mul_comm _ _⟩
  · have hs : 0 < q.1 := hpos 0
    have ht : 0 < q.2.1 := hpos 1
    simp only [spread, id, mul_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg hs.le,
      Real.norm_of_nonneg ht.le]
    ring

/-- Gauss's form plus the exact form `d(f r ^ n) ∧ d(x₀ - y₀)`, where `r` is the product of the
distances and `f` a smooth function of two points that does not change under their exchange, is a
propagator. -/
theorem isPropagator_corrected (hs : ∀ p : E × E, f p.swap = f p) :
    IsPropagator invertedOrientation (id : E → E) 1 translations
      (corrected fun p => f p * spread p ^ n) := by
  have hh : ∀ p ∈ pairsOff, ContDiffAt ℝ ∞ (fun p => f p * spread p ^ n) p := fun p hp =>
    hf.contDiffAt.mul ((contDiffAt_spread hp).pow n)
  refine ⟨translations_isStandardAtInfinity, smooth_corrected hh,
    fun p h h₁ h₂ => closed_corrected hh h h₁ h₂,
    fun x y _ hx hy a b a' b' => antisymm_corrected (fun p => ?_) hx hy a b a' b',
    fun x₀ => ⟨hasDiagonalValue_spread hf hn x₀, hasFirstInfinityValue_spread hf hn x₀⟩,
    hasInfinityValue_spread hf hn, hasFasterInfinityValue_spread hf hn⟩
  simp only [hs, spread, Prod.fst_swap, Prod.snd_swap, norm_sub_rev p.2 p.1, mul_comm ‖p.2‖]

end Faces

/-- A real power of the product of the distances is homogeneous of three times its exponent. -/
theorem fderiv_spread_rpow {p : E × E} (hp : p ∈ pairsOff) (b : ℝ) :
    fderiv ℝ (fun p => spread p ^ b) p p = 3 * b * spread p ^ b := by
  have hs := spread_pos hp
  have hd : DifferentiableAt ℝ (fun p => spread p ^ b) p :=
    ((contDiffAt_spread hp).differentiableAt (by simp)).rpow_const (Or.inl hs.ne')
  have h₁ : HasDerivAt (fun t : ℝ => spread (t • p) ^ b)
      (fderiv ℝ (fun p => spread p ^ b) p p) 1 := by
    have h := (hasDerivAt_id (1 : ℝ)).smul_const p
    have hd' : HasFDerivAt (fun p => spread p ^ b) (fderiv ℝ (fun p => spread p ^ b) p)
        (id (1 : ℝ) • p) := by simpa using hd.hasFDerivAt
    rw [one_smul] at h
    exact hd'.comp_hasDerivAt (1 : ℝ) h
  have h₂ : HasDerivAt (fun t : ℝ => (t ^ 3 * spread p) ^ b) (3 * b * spread p ^ b) 1 := by
    have h := ((((hasDerivAt_id (1 : ℝ)).pow 3).mul_const (spread p)).rpow_const (p := b)
      (Or.inl (by simpa using hs.ne')))
    refine h.congr_deriv ?_
    simp [Real.rpow_sub_one hs.ne']
    field_simp
  refine h₁.unique (h₂.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds one_pos] with t ht
  congr 1
  simp only [spread, Prod.smul_fst, Prod.smul_snd, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le]
  ring

/-- Gauss's form plus the exact form `d(r ^ b) ∧ d(x₀ - y₀)`, where `r` is the product of the
distances, is a propagator exactly if the exponent `b` is a natural number: otherwise the form does
not extend smoothly to the boundary. -/
theorem isPropagator_corrected_rpow_iff (b : ℝ) :
    IsPropagator invertedOrientation (id : E → E) 1 translations
      (corrected fun p => spread p ^ b) ↔ ∃ n : ℕ, b = n := by
  constructor
  · rintro ⟨-, -, -, -, hx, -⟩
    rcases eq_or_ne b 0 with rfl | hb
    · exact ⟨0, by simp⟩
    obtain ⟨F, hF, hin, -⟩ := (hx 0).2
    obtain ⟨F₁, hF₁, hin₁, -⟩ := hasFirstInfinityValue_gaussForm 0
    let e₁ : E := EuclideanSpace.single 1 1
    let e₂ : E := EuclideanSpace.single 2 1
    let c : ℝ → ℝ × E × E := fun s => (s, e₁, e₂)
    let u : ℝ × E × E := (0, e₁, e₂)
    let v : ℝ × E × E := (0, 0, -EuclideanSpace.single 0 1)
    have hne : ∀ s : ℝ, s • e₁ - e₂ ≠ 0 := fun s h => by
      simpa [e₁, e₂] using congrArg (fun x : E => x 2) h
    have hmem : ∀ s ∈ Ico (0 : ℝ) 1, c s ∈ {q : ℝ × E × E | 0 ≤ q.1 ∧ q.2.1 ≠ 0 ∧
        ‖q.1 • q.2.1‖ < 1 ∧ q.2.2 ∈ (extChartAt (𝓡 3) (0 : E)).target ∧
        (extChartAt (𝓡 3) (0 : E)).symm q.2.2 ≠ id 0 ∧
        (extChartAt (𝓡 3) (0 : E)).symm q.2.2 ≠ id (q.1 • q.2.1)} := fun s hs => by
      refine ⟨hs.1, by simp [c, e₁], by simpa [c, e₁, norm_smul, abs_of_nonneg hs.1] using hs.2,
        by simp [chartAt_self_eq], by simp [chartAt_self_eq, c, e₂], fun h => hne s ?_⟩
      rw [sub_eq_zero]
      simpa [chartAt_self_eq, c] using h.symm
    have hc : ContDiffOn ℝ ∞ c (Ico 0 1) := by fun_prop
    have hsmooth : ∀ F' : ℝ × E × E → (ℝ × E × E) [⋀^Fin 2]→L[ℝ] ℝ, ContDiffOn ℝ ∞ F' _ →
        ContDiffOn ℝ ∞ (fun s => F' (c s) ![u, v]) (Ico 0 1) := fun F' hF' =>
      (ContinuousAlternatingMap.apply ℝ (ℝ × E × E) ℝ ![u, v]).contDiff.comp_contDiffOn
        (hF'.comp hc hmem)
    have hval : ∀ s ∈ Ioo (0 : ℝ) 1, F (c s) ![u, v] - F₁ (c s) ![u, v] =
        3 * b * (s * ‖s • e₁ - e₂‖) ^ b := fun s hs => by
      let Q : ℝ × E × E → E × E := fun q => (q.1 • q.2.1, q.2.2)
      have hQ : (fun q : ℝ × E × E => (id (q.1 • q.2.1), (extChartAt (𝓡 3) (0 : E)).symm q.2.2)) =
          Q := by
        simp only [extChartAt_symm_flat, id, Q]
      have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E × E) (p := c s)
      have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := E × E) (p := c s)
      have hd : HasFDerivAt Q _ (c s) := (h₁.smul h₂.fst).prodMk h₂.snd
      have hp : Q (c s) ∈ pairsOff := ⟨sub_ne_zero.1 (hne s),
        smul_ne_zero hs.1.ne' (by simp [c, e₁]), by simp [Q, c, e₂]⟩
      have hu : fderiv ℝ Q (c s) u = Q (c s) := by
        rw [show fderiv ℝ Q (c s) = _ from hd.fderiv]
        simp [u, c, Q]
      have hv : fderiv ℝ Q (c s) v = (0, -EuclideanSpace.single 0 1) := by
        rw [show fderiv ℝ Q (c s) = _ from hd.fderiv]
        simp [v]
      have hpos : ∀ i, 0 < firstDepth (E × E) i (c s) := fun _ => hs.1
      have hs' := hmem s ⟨hs.1.le, hs.2⟩
      rw [hin _ hs' hpos, hin₁ _ hs' hpos, hQ, mfderiv_pair hd.differentiableAt]
      have e : ⇑(fderiv ℝ Q (c s)) ∘ ![u, v] = ![Q (c s), (0, -EuclideanSpace.single 0 1)] := by
        ext i : 1
        fin_cases i
        exacts [hu, hv]
      show (pullSolid gap (Q (c s)) + wedgeForm (fderiv ℝ (fun p => spread p ^ b) (Q (c s)))
          difference) (⇑(fderiv ℝ Q (c s)) ∘ ![u, v]) -
        pullSolid gap (Q (c s)) (⇑(fderiv ℝ Q (c s)) ∘ ![u, v]) = _
      rw [ContinuousAlternatingMap.add_apply, add_sub_cancel_left, e, wedgeForm_apply,
        fderiv_spread_rpow hp]
      simp [difference, Q, c, spread, e₁, e₂, norm_smul, abs_of_pos hs.1]
    refine exists_nat_eq_of_contDiffOn_rpow (b := b) (g := fun s => (F (c s) ![u, v] -
      F₁ (c s) ![u, v]) * ((3 * b)⁻¹ * ‖s • e₁ - e₂‖ ^ (-b))) (((hsmooth F hF).sub
        (hsmooth F₁ hF₁)).mul (contDiffOn_const.mul ?_)) fun s hs => ?_
    · exact ContDiff.contDiffOn (ContDiff.rpow_const_of_ne
        (ContDiff.norm ℝ (by fun_prop) hne) fun s => norm_ne_zero_iff.2 (hne s))
    · have hn : 0 < ‖s • e₁ - e₂‖ := norm_pos_iff.2 (hne s)
      rw [hval s hs, Real.mul_rpow hs.1.le hn.le, Real.rpow_neg hn.le]
      have := (Real.rpow_pos_of_pos hn b).ne'
      field_simp
  · rintro ⟨n, rfl⟩
    simp only [Real.rpow_natCast]
    rcases eq_or_ne n 0 with rfl | hn
    · have h : corrected (fun p => spread p ^ 0) = gaussForm := by
        funext p
        have h0 : fderiv ℝ (fun p => spread p ^ 0) p = 0 := by simp
        unfold corrected
        rw [h0]
        ext v
        obtain ⟨a, b, rfl⟩ : ∃ a b, v = ![a, b] := ⟨v 0, v 1, by ext i : 1; fin_cases i <;> rfl⟩
        show pullSolid gap p ![a, b] + wedgeForm 0 difference ![a, b] = pullSolid gap p ![a, b]
        simp [wedgeForm_apply]
      rw [h]
      exact gaussForm_isPropagator
    · simpa using isPropagator_corrected (f := fun _ => 1) contDiff_const hn fun _ => rfl

end Manifold.PropagatorSanity
