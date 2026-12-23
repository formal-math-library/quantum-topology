/-
The scaled model knot solution is smooth on the closed hemisphere.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Export
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Remainder

/-!
# Smoothness of the scaled model solution up to the edge

Near a boundary point off the knot the potential of the model solution is `log y · t₀` and a
function that is smooth there.  So the functions `y A` and `y Φ` of the direction of `(x¹, x², y)`
are smooth on the closed hemisphere, edge included.

## Main result

* `KapustinWitten.exists_contDiffAt_scaled_modelKnotSolution`: that smoothness.
-/

open Matrix Set Filter
open scoped Matrix.Norms.Frobenius Topology ContDiff

universe u

noncomputable section

namespace KapustinWitten

/-- The quotient `sinh σ / σ` is a smooth function with the value one at zero. -/
theorem exists_sinh_eq_mul :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g 0 = 1 ∧ ∀ σ, Real.sinh σ = σ * g σ := by
  refine ⟨fun σ => Hadamard.meanFDeriv Real.sinh σ 1,
    (Hadamard.contDiff_meanFDeriv Real.contDiff_sinh).clm_apply contDiff_const, ?_, fun σ => ?_⟩
  · simp [Hadamard.meanFDeriv_zero]
  · have h := Hadamard.meanFDeriv_apply Real.contDiff_sinh σ
    rw [Real.sinh_zero, sub_zero] at h
    rw [← h, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

variable {n : Type u} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ} {H : Matrix n n ℂ} {ι : Type u} [Fintype ι] {e : ι → Matrix n n ℂ}
  {Λ : ι → Matrix n n ℂ →ₗ[ℝ] ℝ} {m : ι → ℕ} {h : ι → Matrix n n ℂ}

omit [DecidableEq n] in
/-- **The potential near the boundary off the knot** is `log y · t₀` and a smooth function. -/
theorem exists_potential_remainder {q w : ℝ → Matrix n n ℂ} {t₀ : Matrix n n ℂ}
    (hw : ContDiffAt ℝ ∞ w 0) (hq : ∀ᶠ s in 𝓝[>] 0, q s = Real.log s • t₀ + w s) :
    ∃ R : Coord → Matrix n n ℂ, ∀ z : Coord, z 3 = 0 → z 1 ^ 2 + z 2 ^ 2 ≠ 0 →
      ContDiffAt ℝ ∞ R z ∧ ∀ᶠ y in 𝓝 z, 0 < y 3 →
        profilePotential (t₀ + H) q y = Real.log (y 3) • t₀ + R y := by
  obtain ⟨g, hg, hg0, hsinh⟩ := exists_sinh_eq_mul
  refine ⟨fun z => (Real.log (z 1 ^ 2 + z 2 ^ 2) / 2) • H +
    (w (knotAngle z) - Real.log (g (knotAngle z)) • t₀), fun z hz hr => ?_⟩
  have hs : 0 < z 1 ^ 2 + z 2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hr)
  have hd : 0 < z 3 + axisDist z := by
    rw [hz, zero_add]; exact Real.sqrt_pos.2 (by positivity)
  have h0 : knotAngle z = 0 := by
    rw [knotAngle, axisDist, hz, zero_add, zero_pow two_ne_zero, add_zero, Real.log_sqrt hs.le,
      sub_self]
  have hlr : ContDiffAt ℝ ∞ (fun z : Coord => Real.log (z 1 ^ 2 + z 2 ^ 2) / 2) z :=
    ((show ContDiffAt ℝ ∞ (fun z : Coord => z 1 ^ 2 + z 2 ^ 2) z by fun_prop).log hr).div_const 2
  have hσ : ContDiffAt ℝ ∞ knotAngle z := by
    have h1 : ContDiffAt ℝ ∞ axisDist z :=
      (show ContDiffAt ℝ ∞ (fun z : Coord => z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) z by fun_prop).sqrt
        (by positivity)
    exact (((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt.add h1).log hd.ne').sub hlr
  have hgσ : ContDiffAt ℝ ∞ (fun z => Real.log (g (knotAngle z))) z :=
    (hg.contDiffAt.comp z hσ).log (by simp [h0, hg0])
  refine ⟨(hlr.smul contDiffAt_const).add (((h0 ▸ hw : ContDiffAt ℝ ∞ w (knotAngle z)).comp z
    hσ).sub (hgσ.smul contDiffAt_const)), ?_⟩
  filter_upwards [(h0 ▸ hσ.continuousAt.tendsto :
      Tendsto knotAngle (𝓝 z) (𝓝 0)).eventually (eventually_nhdsWithin_iff.1 hq),
    (show Continuous fun z : Coord => z 1 ^ 2 + z 2 ^ 2 by fun_prop).continuousAt.eventually_ne hr]
    with y hy hyr hy3
  have hσy := knotAngle_pos hy3 hyr
  have hrr := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hyr) :
    0 < y 1 ^ 2 + y 2 ^ 2)
  have h1 : y 3 = Real.sqrt (y 1 ^ 2 + y 2 ^ 2) * (knotAngle y * g (knotAngle y)) := by
    rw [← hsinh, sinh_knotAngle hy3 hyr, mul_div_cancel₀ _ hrr.ne']
  have hgy : g (knotAngle y) ≠ 0 := fun h => hy3.ne' (by rw [h1, h, mul_zero, mul_zero])
  have h2 : Real.log (y 3) = Real.log (y 1 ^ 2 + y 2 ^ 2) / 2 +
      (Real.log (knotAngle y) + Real.log (g (knotAngle y))) := by
    rw [h1, Real.log_mul hrr.ne' (mul_ne_zero hσy.ne' hgy), Real.log_mul hσy.ne' hgy,
      Real.log_sqrt (by positivity)]
  rw [profilePotential, hy hσy, h2]
  module

/-- **The fields near the boundary off the knot.**  If the potential `Q` is `log y · t₀` and a
function `R`, the fields times `y` are given by `R`. -/
theorem smul_knotFields_eq (D : RootData G t H e Λ m h) {Q R : Coord → Matrix n n ℂ} {z : Coord}
    (hz : 0 < z 3) (hR : DifferentiableAt ℝ R z)
    (hQ : Q =ᶠ[𝓝 z] fun y => Real.log (y 3) • t 0 + R y) :
    z 3 • knotConnection Q z = z 3 • knotConnection R z ∧
      z 3 • knotHiggs e Λ m Q z = ![t 0 + z 3 • fderiv ℝ R z (Pi.single 3 1),
        skewPart n (rootField e Λ m R z), crossPart n (rootField e Λ m R z), 0] := by
  have hd : ∀ μ, z 3 • fderiv ℝ Q z (Pi.single μ 1) =
      (if μ = 3 then t 0 else 0) + z 3 • fderiv ℝ R z (Pi.single μ 1) := by
    intro μ
    have hlog : DifferentiableAt ℝ (fun y : Coord => Real.log (y 3) • t 0) z :=
      ((differentiableAt_apply 3 z).log hz.ne').smul_const _
    have h3 : HasDerivAt (fun s : ℝ => Real.log ((z + s • (Pi.single μ 1 : Coord)) 3))
        ((Pi.single μ 1 : Coord) 3 / z 3) 0 := by
      simpa using (hasDerivAt_coordLine z μ 3).log (by simpa using hz.ne')
    rw [(DFunLike.congr_fun hQ.fderiv_eq _).trans (fderiv_eq_of_hasDerivAt_coordLine
      (hlog.fun_add hR) ((h3.smul_const (t 0)).add (hasDerivAt_comp_coordLine hR μ))), smul_add,
      smul_smul, mul_div_cancel₀ _ hz.ne']
    congr 1
    split_ifs with h
    · simp [h]
    · simp [Pi.single_eq_of_ne (Ne.symm h)]
  have hW : z 3 • rootField e Λ m Q z = rootField e Λ m R z := by
    simp only [rootField, Finset.smul_sum, ← Complex.coe_smul, smul_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [hQ.self_of_nhds, map_add, map_smul, D.degree, smul_eq_mul, mul_one, neg_add, Real.exp_add,
      Real.exp_neg, Real.exp_log hz]
    push_cast
    have : (z 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz.ne'
    field_simp
  constructor <;> funext μ
  · fin_cases μ <;> simp [knotConnection, hd]
  · fin_cases μ <;> simp [knotHiggs, hd, ← hW]

omit [DecidableEq n] in
/-- The component across the knot is smooth where the potential is. -/
theorem contDiffAt_rootField {R : Coord → Matrix n n ℂ} {z : Coord} (hR : ContDiffAt ℝ ∞ R z) :
    ContDiffAt ℝ ∞ (rootField e Λ m R) z := by
  refine ContDiffAt.sum fun a _ => ((ContDiffAt.pow ?_ (m a)).mul
    (Complex.ofRealCLM.contDiff.contDiffAt.comp z
      ((LinearMap.toContinuousLinearMap (Λ a)).contDiff.contDiffAt.comp z hR).neg.exp)).smul
        contDiffAt_const
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (1 : Fin 4))).contDiffAt.add
    ((Complex.ofRealCLM.contDiff.comp
      (contDiff_apply ℝ ℝ (2 : Fin 4))).mul contDiff_const).contDiffAt

/-- **The scaled model solution is smooth on the closed hemisphere.**  For every model solution of a
label `y A` and `y Φ` are smooth functions of the direction of `(x¹, x², y)`, edge included. -/
theorem exists_contDiffAt_scaled_modelKnotSolution (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hH : IsKnotLabel G t H)
    {A Φ : Coord → Fin 4 → Matrix n n ℂ} (hmod : IsModelKnotSolution G t H A Φ) :
    ∃ a f : (Fin 3 → ℝ) → Fin 4 → Matrix n n ℂ,
      (∀ w, ∑ c, w c ^ 2 = 1 → 0 ≤ w 2 → ContDiffAt ℝ ∞ a w ∧ ContDiffAt ℝ ∞ f w) ∧
      ∀ z : Coord, 0 < z 3 → z 3 • A z = a ((axisDist z)⁻¹ • Fin.tail z) ∧
        z 3 • Φ z = f ((axisDist z)⁻¹ • Fin.tail z) := by
  obtain ⟨ι, _, e, Λ, m, h, D⟩ := exists_rootData hG ht hH
  obtain ⟨Q, q, -, -, hfields, hoff, hq, h0, -⟩ :=
    exists_profile_of_isModelKnotSolution hG ht D hH hmod
  obtain ⟨u, hu, hue⟩ := exists_profile_remainder hG ht D hq h0
  obtain ⟨R, hR⟩ := exists_potential_remainder (H := H) hu hue
  obtain ⟨a₀, f₀, -, -, hsc⟩ := exists_scaled_modelKnotSolution hG ht hH hmod
  let lift : (Fin 3 → ℝ) → Coord := fun w => Fin.cons 0 w
  have hlift : ContDiff ℝ ∞ lift := contDiff_pi.2 fun μ => by
    refine Fin.cases ?_ (fun c => ?_) μ <;> simp [lift] <;> fun_prop
  let EA : (Fin 3 → ℝ) → Fin 4 → Matrix n n ℂ := fun w => w 2 • knotConnection R (lift w)
  let EΦ : (Fin 3 → ℝ) → Fin 4 → Matrix n n ℂ := fun w =>
    ![t 0 + w 2 • fderiv ℝ R (lift w) (Pi.single 3 1), skewPart n (rootField e Λ m R (lift w)),
      crossPart n (rootField e Λ m R (lift w)), 0]
  -- both expressions agree near the edge
  have hev : ∀ w : Fin 3 → ℝ, w 0 ^ 2 + w 1 ^ 2 ≠ 0 → w 2 = 0 → ∀ᶠ w' in 𝓝 w, 0 < w' 2 →
      w' 2 • A (lift w') = EA w' ∧ w' 2 • Φ (lift w') = EΦ w' := by
    intro w hr h2
    obtain ⟨hRz, hQz⟩ := hR (lift w) h2 hr
    have hopen : IsOpen {y : Coord | y 1 ^ 2 + y 2 ^ 2 ≠ 0} :=
      isOpen_ne_fun (by fun_prop) continuous_const
    have h1 : ∀ᶠ y in 𝓝 (lift w), DifferentiableAt ℝ R y ∧
        (0 < y 3 → Q =ᶠ[𝓝 y] fun y => Real.log (y 3) • t 0 + R y) := by
      filter_upwards [(hRz.of_le (m := 1) (by simp)).eventually (by simp), hQz.eventually_nhds,
        hopen.eventually_mem hr] with y hy1 hy2 hy3
      refine ⟨hy1.differentiableAt one_ne_zero, fun hy => ?_⟩
      filter_upwards [hy2, isOpen_upper.mem_nhds hy, hopen.mem_nhds hy3] with y' h1 h2 h3
      rw [hoff y' h2 h3, h1 h2]
    filter_upwards [(hlift.continuous.tendsto w).eventually h1] with w' hw' h2'
    have hk := smul_knotFields_eq D (z := lift w') h2' hw'.1 (hw'.2 h2')
    rw [(hfields (lift w') h2').1, (hfields (lift w') h2').2]
    exact hk
  have hE : ∀ w : Fin 3 → ℝ, w 0 ^ 2 + w 1 ^ 2 ≠ 0 → w 2 = 0 →
      ContDiffAt ℝ ∞ EA w ∧ ContDiffAt ℝ ∞ EΦ w := by
    intro w hr h2
    have hRz := (hR (lift w) h2 hr).1
    have hy : ContDiffAt ℝ ∞ (fun w : Fin 3 → ℝ => w 2) w := by fun_prop
    have hd : ∀ μ, ContDiffAt ℝ ∞ (fun w => fderiv ℝ R (lift w) (Pi.single μ 1)) w := fun μ =>
      ((hRz.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const).comp w hlift.contDiffAt
    have hW : ContDiffAt ℝ ∞ (fun w => rootField e Λ m R (lift w)) w :=
      (contDiffAt_rootField hRz).comp w hlift.contDiffAt
    refine ⟨hy.smul (contDiffAt_pi.2 fun μ => ?_), contDiffAt_pi.2 fun μ => ?_⟩
    · fin_cases μ <;> simp [knotConnection]
      exacts [contDiffAt_const, hd 2, (hd 1).neg, contDiffAt_const]
    · fin_cases μ <;> simp [EΦ]
      exacts [contDiffAt_const.add (hy.smul (hd 3)), (skewPart n).contDiff.contDiffAt.comp w hW,
        (crossPart n).contDiff.contDiffAt.comp w hW, contDiffAt_const]
  refine ⟨fun w => if 0 < w 2 then w 2 • A (lift w) else EA w,
    fun w => if 0 < w 2 then w 2 • Φ (lift w) else EΦ w, fun w hw h2 => ?_, fun z hz => ?_⟩
  · rcases h2.lt_or_eq with h2 | h2
    · have hpos : ∀ᶠ w' : Fin 3 → ℝ in 𝓝 w, 0 < w' 2 :=
        (isOpen_lt continuous_const (continuous_apply 2)).mem_nhds h2
      have hy : ContDiffAt ℝ ∞ (fun w : Fin 3 → ℝ => w 2) w := by fun_prop
      have hn := isOpen_upper.mem_nhds (show lift w ∈ {z : Coord | 0 < z 3} from h2)
      exact ⟨(hy.smul ((hmod.2.1.contDiffAt hn).comp w hlift.contDiffAt)).congr_of_eventuallyEq
          (hpos.mono fun w' h => if_pos h),
        (hy.smul ((hmod.2.2.1.contDiffAt hn).comp w hlift.contDiffAt)).congr_of_eventuallyEq
          (hpos.mono fun w' h => if_pos h)⟩
    · have hr : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by
        rw [Fin.sum_univ_three, ← h2] at hw
        simp at hw
        simp [hw]
      have he := hev w hr h2.symm
      exact ⟨(hE w hr h2.symm).1.congr_of_eventuallyEq (he.mono fun w' h => by
          dsimp only; split_ifs with h'; exacts [(h h').1, rfl]),
        (hE w hr h2.symm).2.congr_of_eventuallyEq (he.mono fun w' h => by
          dsimp only; split_ifs with h'; exacts [(h h').2, rfl])⟩
  · have hd := axisDist_pos hz
    set w := (axisDist z)⁻¹ • Fin.tail z with hw
    have hw2 : 0 < w 2 := mul_pos (inv_pos.2 hd) hz
    have hn : axisDist (lift w) = 1 := by
      refine (Real.sqrt_eq_one).2 ?_
      show ((axisDist z)⁻¹ * z 1) ^ 2 + ((axisDist z)⁻¹ * z 2) ^ 2 + ((axisDist z)⁻¹ * z 3) ^ 2 = 1
      rw [mul_pow, mul_pow, mul_pow, ← mul_add, ← mul_add, ← axisDist_sq, ← mul_pow,
        inv_mul_cancel₀ hd.ne', one_pow]
    have h1 := hsc (lift w) hw2
    rw [hn, inv_one, one_smul] at h1
    dsimp only
    rw [if_pos hw2, if_pos hw2, (hsc z hz).1, (hsc z hz).2]
    exact ⟨h1.1.symm, h1.2.symm⟩

end KapustinWitten

end
