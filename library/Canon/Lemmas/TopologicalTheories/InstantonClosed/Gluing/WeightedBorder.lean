/-
A bordered equation with a parameter column, in weighted paths.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingSolution
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingOrientation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParameterRow

/-!
# A parameter column and a weight

Let an equation on the cylinder with a column for one parameter be onto, with one line of
solutions, and let the column vanish outside a bounded interval of times.  Then, for small
weights, the equation for the weighted paths is uniquely solvable when bordered by any functional
which does not vanish on the line, read back without the weight.

* `FarTopology.InstantonClosed.exists_weightedBorder`: the bordered inverse in weighted paths.
-/

open Set Filter Topology Real
open scoped RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H}

/-- The bordered inverse of an equation with a column which is onto, its solutions without right
hand side parametrised by a functional. -/
theorem exists_columnInverse_of_line (hA : ∀ φ, Continuous fun t => A t φ)
    (B : ℝ →ᵇ (H →L[ℝ] H)) (col : ℝ →ᵇ H)
    (honto : ∀ f : ℝ →ᵇ H, ∃ z : ℝ × (ℝ →ᵇ H), IsWeakPath i A B ⇑(f - z.1 • col) z.2)
    {z₀ : ℝ × (ℝ →ᵇ H)} (hz₀ : IsWeakPath i A B ⇑(-(z₀.1 • col)) z₀.2)
    (hline : ∀ z : ℝ × (ℝ →ᵇ H),
      IsWeakPath i A B ⇑(-(z.1 • col)) z.2 → ∃ c : ℝ, z = c • z₀)
    (l : ℝ × (ℝ →ᵇ H) →L[ℝ] ℝ) (hl : l z₀ ≠ 0) :
    ∃ R : (ℝ →ᵇ H) × ℝ →L[ℝ] ℝ × (ℝ →ᵇ H),
      ∀ (f : (ℝ →ᵇ H) × ℝ) (z : ℝ × (ℝ →ᵇ H)),
        (IsWeakPath i A B ⇑(f.1 - z.1 • col) z.2 ∧ l z = f.2) ↔ z = R f := by
  have hex : ∀ f : (ℝ →ᵇ H) × ℝ, ∃! z : ℝ × (ℝ →ᵇ H),
      IsWeakPath i A B ⇑(f.1 - z.1 • col) z.2 ∧ l z = f.2 := fun f => by
    obtain ⟨v, hv⟩ := honto f.1
    refine ⟨v + ((f.2 - l v) / l z₀) • z₀, ⟨?_, by simp [hl]⟩, fun u hu => ?_⟩
    · convert hv.add (hz₀.smul ((f.2 - l v) / l z₀)) using 1
      · funext t
        simp
        module
      · funext t
        simp
    · have h := hu.1.sub hv
      obtain ⟨c, hc⟩ := hline (u - v) (by
        convert h using 1
        · funext t
          simp
          module
        · funext t
          simp)
      have hlc : l u - l v = c * l z₀ := by rw [← map_sub, hc, map_smul, smul_eq_mul]
      rw [hu.2] at hlc
      rw [hlc, mul_div_cancel_right₀ c hl, ← hc, add_sub_cancel]
  choose g hg huniq using hex
  set L : (ℝ →ᵇ H) × ℝ →ₗ[ℝ] ℝ × (ℝ →ᵇ H) :=
    { toFun := g
      map_add' := fun w w' => (huniq _ _ ⟨by
        convert (hg w).1.add (hg w').1 using 1
        · funext t
          simp
          module
        · funext t
          simp, by rw [map_add, (hg w).2, (hg w').2]; rfl⟩).symm
      map_smul' := fun c w => (huniq _ _ ⟨by
        convert (hg w).1.smul c using 1
        · funext t
          simp
          module
        · funext t
          simp, by rw [map_smul, (hg w).2]; rfl⟩).symm }
  refine ⟨ContinuousLinearMap.ofSeqClosedGraph (g := L) fun u x y hu hy => ?_,
    fun w v => ⟨huniq w v, fun hv => hv ▸ hg w⟩⟩
  refine huniq x y ⟨mem_weakGraph.1 ((isClosed_weakGraph hA B).mem_of_tendsto
    ((((continuous_fst.tendsto x).comp hu).sub ((((continuous_fst.tendsto y).comp hy)).smul
      (tendsto_const_nhds (x := col)))).prodMk_nhds ((continuous_snd.tendsto y).comp hy))
    (Eventually.of_forall fun n => (hg (u n)).1)), ?_⟩
  exact tendsto_nhds_unique ((l.continuous.tendsto y).comp hy)
    (((continuous_snd.tendsto x).comp hu).congr fun n => ((hg (u n)).2).symm)

omit [CompleteSpace H] in
/-- Another functional which does not vanish on the line borders the same equation. -/
theorem exists_columnInverse_reborder {B : ℝ → H →L[ℝ] H} {col : ℝ →ᵇ H}
    {l : ℝ × (ℝ →ᵇ H) →L[ℝ] ℝ} {R : (ℝ →ᵇ H) × ℝ →L[ℝ] ℝ × (ℝ →ᵇ H)}
    (hR : ∀ (f : (ℝ →ᵇ H) × ℝ) (z : ℝ × (ℝ →ᵇ H)),
      (IsWeakPath i A B ⇑(f.1 - z.1 • col) z.2 ∧ l z = f.2) ↔ z = R f)
    (l' : ℝ × (ℝ →ᵇ H) →L[ℝ] ℝ) (hl' : l' (R (0, 1)) ≠ 0) :
    ∃ R' : (ℝ →ᵇ H) × ℝ →L[ℝ] ℝ × (ℝ →ᵇ H),
      (∀ (f : (ℝ →ᵇ H) × ℝ) (z : ℝ × (ℝ →ᵇ H)),
        (IsWeakPath i A B ⇑(f.1 - z.1 • col) z.2 ∧ l' z = f.2) ↔ z = R' f) ∧
      R' (0, 1) = (l' (R (0, 1)))⁻¹ • R (0, 1) := by
  set z₁ := R (0, 1) with hz₁
  set P : (ℝ →ᵇ H) × ℝ →L[ℝ] ℝ × (ℝ →ᵇ H) :=
    R ∘L (ContinuousLinearMap.inl ℝ _ ℝ) ∘L ContinuousLinearMap.fst ℝ (ℝ →ᵇ H) ℝ with hP
  refine ⟨P + ((l' z₁)⁻¹ • (ContinuousLinearMap.snd ℝ (ℝ →ᵇ H) ℝ - l' ∘L P)).smulRight z₁,
    fun f z => ?_, ?_⟩
  · have hsplit : R (f.1, l z) = R (f.1, 0) + l z • z₁ := by
      rw [hz₁, ← map_smul, ← map_add]
      simp
    show _ ↔ z = R (f.1, 0) + ((l' z₁)⁻¹ * (f.2 - l' (R (f.1, 0)))) • z₁
    constructor
    · rintro ⟨h1, h2⟩
      have hz := (hR (f.1, l z) z).1 ⟨h1, rfl⟩
      rw [hsplit] at hz
      have h3 := congrArg l' hz
      rw [h2, map_add, map_smul, smul_eq_mul] at h3
      rw [show (l' z₁)⁻¹ * (f.2 - l' (R (f.1, 0))) = l z by rw [h3]; field_simp; ring]
      exact hz
    · rintro rfl
      set c := (l' z₁)⁻¹ * (f.2 - l' (R (f.1, 0))) with hc
      refine ⟨((hR (f.1, c) _).2 (by rw [hz₁, ← map_smul, ← map_add]; simp)).1, ?_⟩
      rw [map_add, map_smul, smul_eq_mul, hc]
      field_simp
      ring
  · simp [P, show ((0, 0) : (ℝ →ᵇ H) × ℝ) = 0 from rfl]

/-- A bordered equation with a column stays uniquely solvable when the term of order zero and the
column move a little. -/
theorem exists_columnInverse_near {B B' : ℝ →ᵇ (H →L[ℝ] H)} {col col' : ℝ →ᵇ H}
    {l : ℝ × (ℝ →ᵇ H) →L[ℝ] ℝ} {R : (ℝ →ᵇ H) × ℝ →L[ℝ] ℝ × (ℝ →ᵇ H)}
    (hR : ∀ (f : (ℝ →ᵇ H) × ℝ) (z : ℝ × (ℝ →ᵇ H)),
      (IsWeakPath i A B ⇑(f.1 - z.1 • col) z.2 ∧ l z = f.2) ↔ z = R f)
    (hsmall : (‖B' - B‖ + ‖col' - col‖) * ‖R‖ ≤ 1 / 2) :
    ∃ R' : (ℝ →ᵇ H) × ℝ →L[ℝ] ℝ × (ℝ →ᵇ H),
      ∀ (f : (ℝ →ᵇ H) × ℝ) (z : ℝ × (ℝ →ᵇ H)),
        (IsWeakPath i A B' ⇑(f.1 - z.1 • col') z.2 ∧ l z = f.2) ↔ z = R' f := by
  set D : ℝ × (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) :=
    mulOp (B' - B) ∘L ContinuousLinearMap.snd ℝ ℝ _ +
      (ContinuousLinearMap.fst ℝ ℝ (ℝ →ᵇ H)).smulRight (col' - col) with hD
  have hDn : ∀ z, ‖D z‖ ≤ (‖B' - B‖ + ‖col' - col‖) * ‖z‖ := fun z => by
    show ‖mulOp (B' - B) z.2 + z.1 • (col' - col)‖ ≤ _
    rw [add_mul]
    refine (norm_add_le _ _).trans (add_le_add (((mulOp (B' - B)).le_opNorm _).trans
      (mul_le_mul (norm_mulOp_le _) (norm_snd_le z) (norm_nonneg _) (norm_nonneg (B' - B)))) ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_fst_le z) (norm_nonneg _)
  set E : (ℝ →ᵇ H) × ℝ →L[ℝ] (ℝ →ᵇ H) × ℝ :=
    ContinuousLinearMap.inl ℝ (ℝ →ᵇ H) ℝ ∘L D ∘L R with hE
  have hlt : ‖-E‖ < 1 := by
    rw [ContinuousLinearMap.opNorm_neg]
    refine (E.opNorm_le_bound (by positivity) fun w => ?_).trans_lt
      (hsmall.trans_lt (by norm_num))
    show ‖((D (R w), 0) : (ℝ →ᵇ H) × ℝ)‖ ≤ _
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), mul_assoc]
    exact (hDn _).trans (mul_le_mul_of_nonneg_left (R.le_opNorm _) (by positivity))
  set U := Units.oneSub (-E) hlt
  have hU : ∀ z, (U : (ℝ →ᵇ H) × ℝ →L[ℝ] (ℝ →ᵇ H) × ℝ) z = z + E z := fun z => by simp [U]
  set V : (ℝ →ᵇ H) × ℝ →L[ℝ] (ℝ →ᵇ H) × ℝ := ↑U⁻¹
  have hV : ∀ w, V w + E (V w) = w := fun w => by
    rw [← hU, ← mul_apply_eq_comp, U.mul_inv, one_apply_eq_self]
  refine ⟨R ∘L V, fun f z => ⟨fun ⟨hv, hl⟩ => ?_, ?_⟩⟩
  · have h : IsWeakPath i A B ⇑((f.1 - D z) - z.1 • col) z.2 := by
      convert hv.change (⇑B) using 1
      funext t
      simp [D]
      module
    have h' := (hR (f.1 - D z, f.2) z).1 ⟨h, hl⟩
    set w : (ℝ →ᵇ H) × ℝ := (f.1 - D z, f.2)
    have hw : (U : (ℝ →ᵇ H) × ℝ →L[ℝ] (ℝ →ᵇ H) × ℝ) w = f := by
      rw [hU]
      refine Prod.ext ?_ ?_
      · show f.1 - D z + D (R w) = f.1
        rw [← h', sub_add_cancel]
      · show f.2 + 0 = f.2
        rw [add_zero]
    show z = R (V f)
    rw [← hw, ← mul_apply_eq_comp, U.inv_mul, one_apply_eq_self]
    exact h'
  · rintro rfl
    obtain ⟨h1, h2⟩ := (hR (V f) _).2 rfl
    refine ⟨?_, h2.trans (by simpa [E] using congrArg Prod.snd (hV f))⟩
    show IsWeakPath i A B' ⇑(f.1 - (R (V f)).1 • col') (R (V f)).2
    convert h1.change (⇑B') using 1
    funext t
    have h := congrArg (fun z : (ℝ →ᵇ H) × ℝ => z.1 t) (hV f)
    simp [E, D] at h ⊢
    rw [← h]
    module

/-- **The weighted bordered inverse**: an equation with a column vanishing outside a bounded
interval, onto with one line of solutions, is for small weights uniquely solvable in weighted
paths bordered by a functional which does not vanish on the line, and the kernel vector on which
the functional is one is the point of the line on which it is one. -/
theorem exists_weightedBorder (hA : ∀ φ, Continuous fun t => A t φ)
    (B : ℝ →ᵇ (H →L[ℝ] H)) (col : ℝ →ᵇ H) {L : ℝ} (hcol : ∀ t, L ≤ |t| → col t = 0)
    (honto : ∀ f : ℝ →ᵇ H, ∃ z : ℝ × (ℝ →ᵇ H), IsWeakPath i A B ⇑(f - z.1 • col) z.2)
    {z₀ : ℝ × (ℝ →ᵇ H)} (hz₀ : IsWeakPath i A B ⇑(-(z₀.1 • col)) z₀.2)
    (hline : ∀ z : ℝ × (ℝ →ᵇ H),
      IsWeakPath i A B ⇑(-(z.1 • col)) z.2 → ∃ c : ℝ, z = c • z₀)
    (Q : (ℝ →ᵇ H) →L[ℝ] ℝ) (b : ℝ) (hQ : Q z₀.2 + b * z₀.1 ≠ 0) :
    ∃ δ₀ > 0, ∀ δ, 0 ≤ δ → δ < δ₀ → ∃ (Bw : ℝ →ᵇ (H →L[ℝ] H)) (colw : ℝ →ᵇ H)
      (W : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) (R : (ℝ →ᵇ H) × ℝ →L[ℝ] ℝ × (ℝ →ᵇ H)),
      (∀ t, Bw t = B t - (δ * tanh t) • ContinuousLinearMap.id ℝ H) ∧
      (∀ t, colw t = exp (δ * log (cosh t)) • col t) ∧
      (∀ v t, W v t = exp (-(δ * log (cosh t))) • v t) ∧
      (∀ f (z : ℝ × (ℝ →ᵇ H)), (IsWeakPath i A Bw (fun t => f.1 t - z.1 • colw t) z.2 ∧
        Q (W z.2) + b * z.1 = f.2) ↔ z = R f) ∧
      (Q z₀.2 + b * z₀.1) • ((R (0, 1)).1, W (R (0, 1)).2) = z₀ := by
  set l : ℝ × (ℝ →ᵇ H) →L[ℝ] ℝ :=
    Q ∘L ContinuousLinearMap.snd ℝ ℝ _ + b • ContinuousLinearMap.fst ℝ ℝ (ℝ →ᵇ H) with hldef
  have hl : ∀ z, l z = Q z.2 + b * z.1 := fun z => rfl
  obtain ⟨R₀, hR₀⟩ :=
    exists_columnInverse_of_line hA B col honto hz₀ hline l (by rwa [hl])
  obtain ⟨δ₀, hδ₀, hδR⟩ : ∃ δ₀ > 0, ∀ δ, 0 ≤ δ → δ < δ₀ →
      (δ + (exp (δ * log (cosh L)) - 1) * ‖col‖) * ‖R₀‖ ≤ 1 / 2 := by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
      (((show Continuous fun δ : ℝ => (δ + (exp (δ * log (cosh L)) - 1) * ‖col‖) * ‖R₀‖ by
        fun_prop).tendsto' 0 0 (by simp)).eventually
          (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
    exact ⟨ε, hε, fun δ h0 h1 => h (by simpa [abs_of_nonneg h0] using h1)⟩
  refine ⟨δ₀, hδ₀, fun δ hδ0 hδ1 => ?_⟩
  set φ : ℝ → ℝ := fun t => δ * log (cosh t) with hφdef
  have hφ : ∀ t, HasDerivAt φ (δ * tanh t) t := fun t => (hasDerivAt_log_cosh t).const_mul δ
  have hφ0 : ∀ t, 0 ≤ φ t := fun t => mul_nonneg hδ0 (log_nonneg (one_le_cosh t))
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt
  have htanh : Continuous tanh := by
    simp_rw [funext tanh_eq_sinh_div_cosh]
    exact continuous_sinh.div continuous_cosh fun t => (cosh_pos t).ne'
  set T : ℝ →ᵇ (H →L[ℝ] H) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => (δ * tanh t) • ContinuousLinearMap.id ℝ H)
    ((continuous_const.mul htanh).smul continuous_const) δ fun t => by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hδ0]
      exact (mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le).trans
        (mul_le_of_le_one_right hδ0 (abs_tanh_lt_one t).le) with hT
  have hle : ∀ t, exp (-φ t) ≤ 1 := fun t => exp_le_one_iff.2 (neg_nonpos.2 (hφ0 t))
  set w : ℝ →ᵇ (H →L[ℝ] H) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => exp (-φ t) • ContinuousLinearMap.id ℝ H)
    ((continuous_exp.comp hφc.neg).smul continuous_const) 1 fun t => by
      rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_one₀ (hle t) (norm_nonneg _) ContinuousLinearMap.norm_id_le with hw
  have hdiff : ∀ t, ‖exp (φ t) • col t - col t‖ ≤ (exp (δ * log (cosh L)) - 1) * ‖col‖ := by
    intro t
    have he : 1 ≤ exp (δ * log (cosh L)) :=
      one_le_exp (mul_nonneg hδ0 (log_nonneg (one_le_cosh L)))
    rcases le_total L |t| with ht | ht
    · simp [hcol t ht, mul_nonneg (sub_nonneg.2 he) (norm_nonneg col)]
    · have hL : φ t ≤ δ * log (cosh L) := mul_le_mul_of_nonneg_left (log_le_log (cosh_pos t)
        (cosh_le_cosh.2 (ht.trans (le_abs_self L)))) hδ0
      rw [show exp (φ t) • col t - col t = (exp (φ t) - 1) • col t by module, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.2 (one_le_exp (hφ0 t)))]
      exact mul_le_mul (sub_le_sub_right (exp_le_exp.2 hL) 1) (col.norm_coe_le_norm t)
        (norm_nonneg _) (sub_nonneg.2 he)
  set cd : ℝ →ᵇ H := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => exp (φ t) • col t - col t)
    (((continuous_exp.comp hφc).smul col.continuous).sub col.continuous) _ hdiff with hcd
  obtain ⟨R₁, hR₁⟩ := exists_columnInverse_near (B' := B - T) (col' := col + cd) hR₀
    ((mul_le_mul_of_nonneg_right (add_le_add (by
        rw [sub_sub_cancel_left, norm_neg]
        exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hδ0 _) (by
        rw [add_sub_cancel_left]
        exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
          ((norm_nonneg _).trans (hdiff 0)) _)) (norm_nonneg _)).trans (hδR δ hδ0 hδ1))
  set z₁ := R₁ (0, 1) with hz₁
  obtain ⟨h1, h2⟩ := (hR₁ (0, 1) z₁).2 rfl
  have hback : IsWeakPath i A B ⇑(-(z₁.1 • col)) (mulOp w z₁.2) := by
    refine IsWeakPath.of_expSmul hφ ?_
    convert h1 using 1
    · funext t
      simp [T]
    · funext t
      simp [cd]
      module
    · funext t
      simp [w, smul_smul, ← exp_add]
  obtain ⟨c, hc⟩ := hline (z₁.1, mulOp w z₁.2) hback
  have hc1 : z₁.1 = c * z₀.1 := congrArg Prod.fst hc
  have hc2 : mulOp w z₁.2 = c • z₀.2 := congrArg Prod.snd hc
  have hc0 : c ≠ 0 := fun h0 => by
    have hv : z₁.2 = 0 := by
      ext t
      have h := congrArg (fun v : ℝ →ᵇ H => v t) hc2
      simp [w, h0] at h ⊢
      exact h
    rw [hl, hv, hc1, h0] at h2
    simp at h2
  obtain ⟨R, hR, hR01⟩ := exists_columnInverse_reborder hR₁
    (Q ∘L mulOp w ∘L ContinuousLinearMap.snd ℝ ℝ _ + b • ContinuousLinearMap.fst ℝ ℝ (ℝ →ᵇ H))
    (by
      show Q (mulOp w z₁.2) + b * z₁.1 ≠ 0
      rw [hc2, hc1, map_smul, smul_eq_mul, mul_left_comm, ← mul_add]
      exact mul_ne_zero hc0 hQ)
  refine ⟨B - T, col + cd, mulOp w, R, fun t => by simp [T], fun t => by simp [cd, φ],
    fun v t => by simp [w, φ], fun f z => hR f z, ?_⟩
  have hlz : Q (mulOp w z₁.2) + b * z₁.1 = c * (Q z₀.2 + b * z₀.1) := by
    rw [hc2, hc1, map_smul, smul_eq_mul]
    ring
  rw [hR01]
  show (Q z₀.2 + b * z₀.1) • ((Q (mulOp w z₁.2) + b * z₁.1)⁻¹ • z₁.1,
    mulOp w ((Q (mulOp w z₁.2) + b * z₁.1)⁻¹ • z₁.2)) = z₀
  rw [map_smul, hlz, hc1, hc2, Prod.smul_mk, smul_smul, smul_smul, smul_smul, smul_eq_mul]
  refine Prod.ext ?_ ?_
  · field_simp
  · convert one_smul ℝ z₀.2 using 2
    field_simp

end FarTopology.InstantonClosed

end
