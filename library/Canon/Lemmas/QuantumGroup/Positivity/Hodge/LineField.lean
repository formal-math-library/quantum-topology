/-
Smooth lines over a chart atlas and the product relation of orthogonal lines.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Cut
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.PairPotential

/-!
# Smooth lines over a chart atlas

A line field gives in every chart a smooth vector without zero; at the same point of two charts
the vectors differ by a holomorphic factor, while the vectors themselves need not be holomorphic
(orthogonal projections of holomorphic frames are examples).  Its curvature `dd^c log ‖v‖²` is a
closed global form of degree two.  If a line lies in the span of pairwise orthogonal lines, the
product of the differences of its curvature and theirs is exact.

## Main definitions and results

* `HodgeRiemann.ChartAtlas.LineField`: the line fields.
* `HodgeRiemann.ChartAtlas.LineField.curvature`: the curvature.
* `HodgeRiemann.ChartAtlas.LineField.isClosedTwoForm_curvature`: it is global, closed, of degree
  two.
* `HodgeRiemann.ChartAtlas.LineField.exists_isGlobal_extD_eq_prod_curvature_sub`: the relation.
-/

open Filter
open scoped ContDiff Topology InnerProductSpace ComplexConjugate

noncomputable section

namespace HodgeRiemann.ChartAtlas

variable {ι : Type} [Fintype ι] {d : ℕ}

/-- Lines in `F` given by smooth vectors in the charts, well defined up to holomorphic factors. -/
structure LineField (X : ChartAtlas ι d) (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] where
  /-- The vector of the line in a chart. -/
  vec : ι → (Fin d → ℂ) → F
  contDiff_vec : ∀ σ, ContDiff ℝ ∞ (vec σ)
  ne_zero : ∀ σ z, vec σ z ≠ 0
  exists_factor : ∀ σ τ, ∀ z ∈ X.dom σ τ, ∃ a : (Fin d → ℂ) → ℂ, ContDiffAt ℂ 2 a z ∧
    (vec τ ∘ X.trans σ τ) =ᶠ[𝓝 z] fun y => a y • vec σ y

namespace LineField

variable {X : ChartAtlas ι d} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (L M : X.LineField F)

/-- The logarithm of the square of the norm of the vector in a chart. -/
def logNormSq (σ : ι) (z : Fin d → ℂ) : ℝ := Real.log (‖L.vec σ z‖ ^ 2)

theorem contDiff_logNormSq (σ : ι) : ContDiff ℝ ∞ (L.logNormSq σ) :=
  ((L.contDiff_vec σ).norm_sq ℂ).log fun z => pow_ne_zero 2 (norm_ne_zero_iff.2 (L.ne_zero σ z))

theorem contDiffAt_two_trans {σ τ : ι} {z : Fin d → ℂ} (hz : z ∈ X.dom σ τ) :
    ContDiffAt ℂ 2 (X.trans σ τ) z :=
  ((X.holomorphic σ τ).contDiffAt ((X.isOpen_dom σ τ).mem_nhds hz)).of_le
    (WithTop.coe_le_coe.mpr le_top)

theorem factor_ne_zero {σ τ : ι} {z : Fin d → ℂ} {a : (Fin d → ℂ) → ℂ}
    (h : (L.vec τ ∘ X.trans σ τ) =ᶠ[𝓝 z] fun y => a y • L.vec σ y) : a z ≠ 0 := fun ha =>
  L.ne_zero τ (X.trans σ τ z) (by simpa [ha] using h.self_of_nhds)

theorem logNormSq_trans {σ τ : ι} {z : Fin d → ℂ} {a : (Fin d → ℂ) → ℂ}
    (ha : ContinuousAt a z) (h : (L.vec τ ∘ X.trans σ τ) =ᶠ[𝓝 z] fun y => a y • L.vec σ y) :
    (L.logNormSq τ ∘ X.trans σ τ) =ᶠ[𝓝 z]
      fun y => L.logNormSq σ y + Real.log (‖a y‖ ^ 2) := by
  filter_upwards [h, ha.eventually_ne (L.factor_ne_zero h)] with y hy hy'
  rw [Function.comp_apply, logNormSq, show L.vec τ (X.trans σ τ y) = a y • L.vec σ y from hy,
    norm_smul, mul_pow, Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 hy'))
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (L.ne_zero σ y))), add_comm, logNormSq]

/-- The curvature of a line field. -/
def curvature (σ : ι) : (Fin d → ℂ) → Form d := ddForm (L.logNormSq σ)

theorem contDiffAt_logNormSq_two (σ : ι) (z : Fin d → ℂ) :
    ContDiffAt ℝ 2 (L.logNormSq σ) z :=
  ((L.contDiff_logNormSq σ).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt

theorem isGlobal_curvature : X.IsGlobal L.curvature := by
  refine ⟨fun σ => contDiff_iff_contDiffAt.2 fun z =>
    contDiffAt_ddForm (L.contDiff_logNormSq σ).contDiffAt, fun σ τ z hz => ?_⟩
  obtain ⟨a, ha, he⟩ := L.exists_factor σ τ z hz
  have h0 := L.factor_ne_zero he
  rw [curvature, curvature,
    ← ddForm_comp (L.contDiffAt_logNormSq_two τ _) (contDiffAt_two_trans hz),
    ddForm_congr (L.logNormSq_trans ha.continuousAt he),
    ddForm_add (L.contDiffAt_logNormSq_two σ z)
      (((ha.restrict_scalars ℝ).norm_sq ℂ).log (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))),
    show (fun y => Real.log (‖a y‖ ^ 2)) = fun y => Real.log (Complex.normSq (a y)) by
      simp only [Complex.normSq_eq_norm_sq],
    ddForm_log_normSq_eq_zero ha h0, add_zero]

theorem curvature_mem_gr : L.curvature ∈ gr 2 := fun σ z =>
  ddForm_mem_gr (L.contDiffAt_logNormSq_two σ z)

theorem extD_curvature : extD L.curvature = 0 :=
  funext fun σ => funext fun _ => Form.extD_extD
    (contDiffAt_dcForm ((L.contDiff_logNormSq σ).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)

theorem isClosedTwoForm_curvature : X.IsClosedTwoForm L.curvature :=
  ⟨L.isGlobal_curvature, L.curvature_mem_gr, L.extD_curvature⟩

/-- The square of the cosine of the angle between two lines. -/
def weight (σ : ι) (z : Fin d → ℂ) : ℝ :=
  ‖⟪L.vec σ z, M.vec σ z⟫_ℂ‖ ^ 2 / (‖L.vec σ z‖ ^ 2 * ‖M.vec σ z‖ ^ 2)

theorem contDiff_weight (σ : ι) : ContDiff ℝ ∞ (L.weight M σ) :=
  (((L.contDiff_vec σ).inner ℂ (M.contDiff_vec σ)).norm_sq ℂ).div
    (((L.contDiff_vec σ).norm_sq ℂ).mul ((M.contDiff_vec σ).norm_sq ℂ))
    fun z => mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (L.ne_zero σ z)))
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (M.ne_zero σ z)))

theorem weight_trans {σ τ : ι} {z : Fin d → ℂ} (hz : z ∈ X.dom σ τ) :
    L.weight M τ (X.trans σ τ z) = L.weight M σ z := by
  obtain ⟨a, -, ha⟩ := L.exists_factor σ τ z hz
  obtain ⟨b, -, hb⟩ := M.exists_factor σ τ z hz
  have ha' : L.vec τ (X.trans σ τ z) = a z • L.vec σ z := ha.self_of_nhds
  have hb' : M.vec τ (X.trans σ τ z) = b z • M.vec σ z := hb.self_of_nhds
  have ha0 := norm_ne_zero_iff.2 (L.factor_ne_zero ha)
  have hb0 := norm_ne_zero_iff.2 (M.factor_ne_zero hb)
  simp only [weight, ha', hb', inner_smul_left, inner_smul_right, norm_smul, norm_mul,
    RCLike.norm_conj]
  field_simp

theorem inner_ne_zero_of_weight_pos {σ : ι} {z : Fin d → ℂ} (h : 0 < L.weight M σ z) :
    ⟪L.vec σ z, M.vec σ z⟫_ℂ ≠ 0 := fun h0 => by simp [weight, h0] at h

/-- The primitive of the difference of two curvatures where the lines are not orthogonal. -/
def potential (σ : ι) : (Fin d → ℂ) → Form d :=
  pairPotential (L.logNormSq σ) (M.logNormSq σ) fun z => ⟪L.vec σ z, M.vec σ z⟫_ℂ

theorem contDiffOn_potential (σ : ι) :
    ContDiffOn ℝ ∞ (L.potential M σ) {z | 0 < L.weight M σ z} := fun _ hz =>
  (contDiffAt_pairPotential (L.contDiff_logNormSq σ).contDiffAt
    (M.contDiff_logNormSq σ).contDiffAt
    ((L.contDiff_vec σ).inner ℂ (M.contDiff_vec σ)).contDiffAt
    (L.inner_ne_zero_of_weight_pos M hz)).contDiffWithinAt

theorem potential_trans {σ τ : ι} {z : Fin d → ℂ} (hz : z ∈ X.dom σ τ)
    (hpos : 0 < L.weight M σ z) :
    Form.pullback (fderiv ℝ (X.trans σ τ) z).toLinearMap (L.potential M τ (X.trans σ τ z)) =
      L.potential M σ z := by
  obtain ⟨a, ha, hea⟩ := L.exists_factor σ τ z hz
  obtain ⟨b, hb, heb⟩ := M.exists_factor σ τ z hz
  refine pairPotential_eq_pullback ((contDiffAt_two_trans hz).differentiableAt two_ne_zero)
    (ha.differentiableAt two_ne_zero) (hb.differentiableAt two_ne_zero) (L.factor_ne_zero hea)
    (M.factor_ne_zero heb) (L.inner_ne_zero_of_weight_pos M hpos)
    ((L.contDiff_logNormSq σ).differentiable (by simp) z)
    ((M.contDiff_logNormSq σ).differentiable (by simp) z)
    (((L.contDiff_vec σ).inner ℂ (M.contDiff_vec σ)).differentiable (by simp) z)
    ((L.contDiff_logNormSq τ).differentiable (by simp) _)
    ((M.contDiff_logNormSq τ).differentiable (by simp) _)
    (((L.contDiff_vec τ).inner ℂ (M.contDiff_vec τ)).differentiable (by simp) _)
    (L.logNormSq_trans ha.continuousAt hea) (M.logNormSq_trans hb.continuousAt heb) ?_
  filter_upwards [hea, heb] with y h1 h2
  simp only [Function.comp_apply] at h1 h2 ⊢
  rw [h1, h2, inner_smul_left, inner_smul_right]
  ring

theorem extD_potential {σ : ι} {z : Fin d → ℂ} (h : 0 < L.weight M σ z) :
    Form.extD (L.potential M σ) z = L.curvature σ z - M.curvature σ z :=
  extD_pairPotential (L.contDiffAt_logNormSq_two σ z) (M.contDiffAt_logNormSq_two σ z)
    ((((L.contDiff_vec σ).inner ℂ (M.contDiff_vec σ)).of_le
      (WithTop.coe_le_coe.mpr le_top)).contDiffAt) (L.inner_ne_zero_of_weight_pos M h)

/-- The weights of a line in the span of pairwise orthogonal lines have sum one. -/
theorem sum_weight {κ : Type*} [Fintype κ] (N : κ → X.LineField F) {σ : ι} {z : Fin d → ℂ}
    (horth : Pairwise fun b c => ⟪(N b).vec σ z, (N c).vec σ z⟫_ℂ = 0)
    (hspan : L.vec σ z ∈ Submodule.span ℂ (Set.range fun b => (N b).vec σ z)) :
    ∑ b, L.weight (N b) σ z = 1 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hspan
  have hb : ∀ b, ⟪(N b).vec σ z, L.vec σ z⟫_ℂ = c b * (‖(N b).vec σ z‖ ^ 2 : ℝ) := by
    intro b
    rw [← hc, inner_sum, Finset.sum_eq_single b (fun e _ he => by
      rw [inner_smul_right, horth he.symm, mul_zero]) (fun h => absurd (Finset.mem_univ b) h),
      inner_smul_right, inner_self_eq_norm_sq_to_K]
    norm_num
  have hL : ‖L.vec σ z‖ ^ 2 = ∑ b, ‖c b‖ ^ 2 * ‖(N b).vec σ z‖ ^ 2 := by
    have h : ((‖L.vec σ z‖ ^ 2 : ℝ) : ℂ) =
        ((∑ b, ‖c b‖ ^ 2 * ‖(N b).vec σ z‖ ^ 2 : ℝ) : ℂ) := by
      calc ((‖L.vec σ z‖ ^ 2 : ℝ) : ℂ) = ⟪L.vec σ z, L.vec σ z⟫_ℂ := by
            rw [inner_self_eq_norm_sq_to_K]
            norm_num
        _ = ∑ b, conj (c b) * ⟪(N b).vec σ z, L.vec σ z⟫_ℂ := by
            have key : ⟪∑ b, c b • (N b).vec σ z, L.vec σ z⟫_ℂ =
                ∑ b, conj (c b) * ⟪(N b).vec σ z, L.vec σ z⟫_ℂ := by
              simp only [sum_inner, inner_smul_left]
            rwa [hc] at key
        _ = _ := by
            push_cast
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [hb, ← mul_assoc, Complex.conj_mul']
            norm_num
    exact_mod_cast h
  have hw : ∀ b, L.weight (N b) σ z =
      ‖c b‖ ^ 2 * ‖(N b).vec σ z‖ ^ 2 / ‖L.vec σ z‖ ^ 2 := fun b => by
    have := norm_ne_zero_iff.2 ((N b).ne_zero σ z)
    rw [weight, norm_inner_symm, hb, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)]
    field_simp
  rw [Finset.sum_congr rfl fun b _ => hw b, ← Finset.sum_div, ← hL,
    div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 (L.ne_zero σ z)))]

/-- **A line in the span of pairwise orthogonal lines**: the product of the differences of the
curvatures is exact. -/
theorem exists_isGlobal_extD_eq_prod_curvature_sub {n : ℕ} (N : Fin n → X.LineField F)
    (horth : ∀ σ z, Pairwise fun b c => ⟪(N b).vec σ z, (N c).vec σ z⟫_ℂ = 0)
    (hspan : ∀ σ z, L.vec σ z ∈ Submodule.span ℂ (Set.range fun b => (N b).vec σ z)) :
    ∃ η, X.IsGlobal η ∧
      extD η = (List.ofFn fun b => L.curvature - (N b).curvature).prod :=
  exists_isGlobal_extD_eq_prod
    (fun b => ⟨X.globalForms.sub_mem L.isGlobal_curvature (N b).isGlobal_curvature,
      sub_mem L.curvature_mem_gr (N b).curvature_mem_gr,
      by rw [X.extD_sub L.isGlobal_curvature (N b).isGlobal_curvature, L.extD_curvature,
        (N b).extD_curvature, sub_zero]⟩)
    (g := fun b => L.weight (N b)) (fun b σ => L.contDiff_weight (N b) σ)
    (fun b _ _ _ hz => L.weight_trans (N b) hz)
    (fun σ z => L.sum_weight N (horth σ z) (hspan σ z))
    (α := fun b => L.potential (N b)) (fun b σ => L.contDiffOn_potential (N b) σ)
    (fun b _ _ _ hz h => L.potential_trans (N b) hz h)
    (fun _ _ _ _ => pairPotential_mem_gr _ _ _ _)
    fun b _ _ h => L.extD_potential (N b) h

end LineField

end HodgeRiemann.ChartAtlas
