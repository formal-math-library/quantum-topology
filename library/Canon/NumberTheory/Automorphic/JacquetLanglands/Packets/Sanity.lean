import Canon.NumberTheory.Automorphic.JacquetLanglands.Packets
import Mathlib.Topology.Instances.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.RepresentationTheory.Tannaka

open MeasureTheory Matrix.GeneralLinearGroup
open scoped ENNReal RestrictedProduct TensorProduct Pointwise ComplexConjugate InnerProductSpace

noncomputable section

namespace AutomorphicForm

/-- `rightRegular` is Mathlib's `TannakaDuality.FiniteGroup.rightRegular` (for `G : Type`).
Catalogue: nt-con-the-space-a0-and-the-representation-0-of-ga. -/
theorem rightRegular_eq_tannaka {G : Type} [Group G] :
    (rightRegular : Representation ℂ G (G → ℂ)) = TannakaDuality.FiniteGroup.rightRegular :=
  rfl

section Closure

variable {G : Type*} [Group G] [MeasurableSpace G] {H : Subgroup G}
  (μ : Measure (Quotient (QuotientGroup.rightRel H))) (W : Submodule ℂ (G → ℂ))

/-- Members of `X ∩ W` lie in the closure (approximated by themselves).
Catalogue: nt-con-the-space-a0-and-the-representation-0-of-ga. -/
theorem mem_l2Closure_of_mem {X : Set (G → ℂ)} {φ : G → ℂ} (hX : φ ∈ X) (hW : φ ∈ W) :
    φ ∈ l2Closure μ W X :=
  ⟨hW, fun ε hε => ⟨φ, Submodule.subset_span ⟨hX, hW⟩, 0, measurable_const,
    fun q => by simp only [sub_self, enorm_zero, Pi.zero_apply, le_refl], by simpa using hε⟩⟩

/-- Degenerate case: for the zero measure the closure of any `X` is the whole ambient `W` (it is
not the algebraic span of `X ∩ W`).
Catalogue: nt-con-the-space-a0-and-the-representation-0-of-ga. -/
theorem l2Closure_zero_measure (X : Set (G → ℂ)) :
    l2Closure (0 : Measure (Quotient (QuotientGroup.rightRel H))) W X = W :=
  le_antisymm (fun _ h => h.1) fun _ hφ => ⟨hφ, fun ε hε => ⟨0, zero_mem _, fun _ => ∞,
    measurable_const, fun _ => le_top, by simpa using hε⟩⟩

/-- The closure of `∅` consists of `L²`-null functions: `∫ |φ|² dμ = 0` on `H\G`.
Catalogue: nt-con-the-space-a0-and-the-representation-0-of-ga. -/
theorem lintegral_eq_zero_of_mem_l2Closure_empty {φ : G → ℂ} (hφ : φ ∈ l2Closure μ W ∅) :
    ∫⁻ q, ‖φ (Quotient.out q)‖ₑ ^ 2 ∂μ = 0 := by
  by_contra h
  obtain ⟨ψ, hψ, Φ, -, hle, hlt⟩ := hφ.2 _ (pos_iff_ne_zero.2 h)
  rw [Set.empty_inter, Submodule.span_empty, Submodule.mem_bot] at hψ
  subst hψ
  refine lt_irrefl _ (lt_of_le_of_lt (lintegral_mono fun q => ?_) hlt)
  simpa only [Pi.zero_apply, sub_zero] using pow_le_pow_left' (hle q) 2

/-- The closure is `L²`-continuous: a `φ` in the closure of `X` is orthogonal to every
square-integrable `g` on `H\G` that is orthogonal to `span (X ∩ W)` (false for an `L¹` closure:
an `L²`-closed hyperplane `ker ⟪·, g⟫` with `g ∉ L^∞` is `L¹`-dense).
Catalogue: nt-con-the-space-a0-and-the-representation-0-of-ga. -/
theorem integral_mul_eq_zero_of_mem_l2Closure {X : Set (G → ℂ)} {φ : G → ℂ}
    (hφ : φ ∈ l2Closure μ W X) (hφm : AEStronglyMeasurable (fun q => φ (Quotient.out q)) μ)
    {g : Quotient (QuotientGroup.rightRel H) → ℂ} (hg : Measurable g)
    (hg2 : ∫⁻ q, ‖g q‖ₑ ^ 2 ∂μ ≠ ∞)
    (horth : ∀ ψ ∈ Submodule.span ℂ (X ∩ W),
      Integrable (fun q => ψ (Quotient.out q) * g q) μ ∧ ∫ q, ψ (Quotient.out q) * g q ∂μ = 0) :
    ∫ q, φ (Quotient.out q) * g q ∂μ = 0 := by
  set I := ∫⁻ q, ‖g q‖ₑ ^ 2 ∂μ
  have hcs : ∀ Φ : Quotient (QuotientGroup.rightRel H) → ℝ≥0∞, Measurable Φ →
      (∫⁻ q, Φ q * ‖g q‖ₑ ∂μ) ^ 2 ≤ (∫⁻ q, Φ q ^ 2 ∂μ) * I := by
    intro Φ hΦ
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hΦ.aemeasurable
      hg.enorm.aemeasurable
    simp only [Pi.mul_apply] at h
    calc (∫⁻ q, Φ q * ‖g q‖ₑ ∂μ) ^ 2
        ≤ ((∫⁻ q, Φ q ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
            (∫⁻ q, ‖g q‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ 2 := pow_le_pow_left' h 2
      _ = (∫⁻ q, Φ q ^ 2 ∂μ) * I := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (_ ^ (1 / (2 : ℝ))),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num
        simp only [I, ← ENNReal.rpow_natCast, Nat.cast_ofNat]
  have hbound : ∀ ε : ℝ≥0∞, 0 < ε →
      Integrable (fun q => φ (Quotient.out q) * g q) μ ∧
      ‖∫ q, φ (Quotient.out q) * g q ∂μ‖ₑ ^ 2 ≤ ε * I := by
    intro ε hε
    obtain ⟨ψ, hψ, Φ, hΦ, hle, hlt⟩ := hφ.2 ε hε
    obtain ⟨hiψ, h0⟩ := horth ψ hψ
    have hfin : ∫⁻ q, Φ q * ‖g q‖ₑ ∂μ ≠ ∞ := by
      have h := hcs Φ hΦ
      have : (∫⁻ q, Φ q ^ 2 ∂μ) * I ≠ ∞ := ENNReal.mul_ne_top (ne_top_of_lt hlt) hg2
      exact fun htop => this (top_le_iff.1 (by simpa [htop] using h))
    have hpt : ∀ q, ‖φ (Quotient.out q) * g q - ψ (Quotient.out q) * g q‖ₑ ≤ Φ q * ‖g q‖ₑ :=
      fun q => by
        rw [← sub_mul, enorm_mul]
        exact mul_le_mul_left (hle q) _
    have hid : Integrable (fun q => φ (Quotient.out q) * g q - ψ (Quotient.out q) * g q) μ :=
      ⟨(hφm.mul hg.aestronglyMeasurable).sub hiψ.1,
        lt_of_le_of_lt (lintegral_mono hpt) hfin.lt_top⟩
    have hi : Integrable (fun q => φ (Quotient.out q) * g q) μ := by
      refine (hid.add hiψ).congr (Filter.Eventually.of_forall fun q => ?_)
      simp only [Pi.add_apply, sub_add_cancel]
    refine ⟨hi, ?_⟩
    have heq : ∫ q, φ (Quotient.out q) * g q ∂μ =
        ∫ q, (φ (Quotient.out q) * g q - ψ (Quotient.out q) * g q) ∂μ := by
      rw [integral_sub hi hiψ, h0, sub_zero]
    rw [heq]
    calc ‖∫ q, (φ (Quotient.out q) * g q - ψ (Quotient.out q) * g q) ∂μ‖ₑ ^ 2
        ≤ (∫⁻ q, Φ q * ‖g q‖ₑ ∂μ) ^ 2 :=
          pow_le_pow_left' ((enorm_integral_le_lintegral_enorm _).trans (lintegral_mono hpt)) 2
      _ ≤ (∫⁻ q, Φ q ^ 2 ∂μ) * I := hcs Φ hΦ
      _ ≤ ε * I := mul_le_mul_left hlt.le _
  by_cases hI : I = 0
  · have h := (hbound 1 one_pos).2
    rw [hI, mul_zero, nonpos_iff_eq_zero, pow_eq_zero_iff two_ne_zero, enorm_eq_zero] at h
    exact h
  have hsq : ‖∫ q, φ (Quotient.out q) * g q ∂μ‖ₑ ^ 2 = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) zero_le
    have h := (hbound (δ / I) (ENNReal.div_pos (by exact_mod_cast hδ.ne') hg2)).2
    rwa [ENNReal.div_mul_cancel hI hg2, ← zero_add (δ : ℝ≥0∞)] at h
  rwa [pow_eq_zero_iff two_ne_zero, enorm_eq_zero] at hsq

end Closure

section CuspidalPlus

variable (F A : Type*) [Field F] [CommRing A] [Algebra F A] [MeasurableSpace (GL (Fin 2) A)]
  [MeasurableSpace A] (η : Aˣ →* Circle)
  (μ : Measure (Quotient (QuotientGroup.rightRel (gl2RationalCentre F A))))
  (ν : Measure (GL (Fin 2) A)) (dx : Measure (A ⧸ (algebraMap F A).range.toAddSubgroup))

omit [MeasurableSpace A] in
/-- On `A(η)` the centre acts through `η` under `ρ`: `ρ(a)φ = η(a)φ` (right, not left, translation).
Catalogue: nt-con-the-space-a0-and-the-representation-0-of-ga. -/
theorem rightRegular_scalar_of_mem_gl2L2 {φ : GL (Fin 2) A → ℂ} (hφ : φ ∈ gl2L2 F A η μ)
    (a : Aˣ) : rightRegular (scalar (Fin 2) a) φ = (η a : ℂ) • φ := by
  obtain ⟨-, -, hη, -⟩ := hφ
  funext g
  show φ (g * scalar (Fin 2) a) = (η a : ℂ) * φ g
  rw [← scalar_commute, hη]

/-- Cusp forms lie in `A₀⁺(η)`.
Catalogue: nt-con-the-space-a0-and-the-representation-0-of-ga. -/
theorem gl2Cuspidal_le_gl2CuspidalPlus :
    gl2Cuspidal F A η μ ν dx ≤ gl2CuspidalPlus F η μ ν dx := fun _ hφ =>
  mem_l2Closure_of_mem μ _ (Or.inl hφ) (Submodule.mem_inf.1 hφ).1

omit [MeasurableSpace A] in
/-- For `χ` trivial on `F^×` with `χ² = η`, `χ ∘ det` (measurable) lies in `A(η)` when
`μ` is finite. -/
theorem det_mem_gl2L2 [IsFiniteMeasure μ] (χ : Aˣ →* Circle)
    (hF : χ.comp (Units.map (algebraMap F A).toMonoidHom) = 1) (hχ : χ ^ 2 = η)
    (hm : Measurable fun g : GL (Fin 2) A => (χ (det g) : ℂ)) :
    (fun g : GL (Fin 2) A => (χ (det g) : ℂ)) ∈ gl2L2 F A η μ := by
    refine ⟨hm, fun γ hγ g => ?_, fun a g => ?_, fun _ => 1, memLp_const 1, fun g => ?_⟩
    · obtain ⟨γ, rfl⟩ := hγ
      have h1 : χ (Units.map (algebraMap F A) (det γ)) = 1 := DFunLike.congr_fun hF (det γ)
      have h3 : χ (det (map (algebraMap F A) γ * g)) = χ (det g) := by
        rw [map_mul, map_mul, Matrix.GeneralLinearGroup.map_det, h1, one_mul]
      exact congrArg (fun z : Circle => (z : ℂ)) h3
    · have h2 : χ (det (scalar (Fin 2) a * g)) = η a * χ (det g) := by
        rw [map_mul, map_mul, det_scalar, Fintype.card_fin, map_pow, ← hχ, MonoidHom.pow_apply]
      exact (congrArg (fun z : Circle => (z : ℂ)) h2).trans (Circle.coe_mul _ _)
    · rw [Circle.norm_coe]

/-- For `χ` a character of `F^×\I` with `χ² = η` (and `μ` finite), `g ↦ χ(det g)` lies in `A₀⁺(η)`.
Catalogue: nt-con-the-space-a0-and-the-representation-0-of-ga. -/
theorem det_mem_gl2CuspidalPlus [IsFiniteMeasure μ] (χ : Aˣ →* Circle)
    (hF : χ.comp (Units.map (algebraMap F A).toMonoidHom) = 1) (hχ : χ ^ 2 = η)
    (hm : Measurable fun g : GL (Fin 2) A => (χ (det g) : ℂ)) :
    (fun g : GL (Fin 2) A => (χ (det g) : ℂ)) ∈ gl2CuspidalPlus F η μ ν dx :=
  mem_l2Closure_of_mem μ _ (Or.inr ⟨χ, hF, hχ, trivial, hm, rfl⟩) (det_mem_gl2L2 F A η μ χ hF hχ hm)

/-- Non-instance: if `χ ∘ det ∈ A₀⁺(η)` then `χ² = η`; a character with `χ² ≠ η` is excluded.
Catalogue: nt-con-the-space-a0-and-the-representation-0-of-ga. -/
theorem sq_eq_of_det_mem_gl2CuspidalPlus (χ : Aˣ →* Circle)
    (h : (fun g : GL (Fin 2) A => (χ (det g) : ℂ)) ∈ gl2CuspidalPlus F η μ ν dx) :
    χ ^ 2 = η := by
  obtain ⟨-, -, hη, -⟩ := h.1
  ext1 a
  have h1 : χ (det (scalar (Fin 2) a * 1)) = η a * χ (det 1) :=
    Circle.coe_injective (by rw [Circle.coe_mul]; exact hη a 1)
  simpa [det_scalar, MonoidHom.pow_apply] using h1

end CuspidalPlus

section Packet

variable {G : Type*} [Group G] [MeasurableSpace G] {H : Subgroup G}
  (μ : Measure (Quotient (QuotientGroup.rightRel H))) (W : Submodule ℂ (G → ℂ))
  {V : Type*} {L : V → Type*} [∀ v, Group (L v)] (comp : ∀ v, G →* L v)
  {U : V → Type*} [∀ v, SeminormedAddCommGroup (U v)] [∀ v, NormedSpace ℂ (U v)]
  (σ : ∀ v, Representation ℂ (L v) (U v)) (u : ∀ v, U v)

/-- Degenerate case: with no ramified places the packet is the whole ambient space `W`.
Catalogue: nt-con-the-packets-m-and-n-of-cusp-forms-matching-prescribed-local. -/
theorem packet_empty : packet μ W comp ∅ σ u = W := by
  simp [packet]

/-- Prescribing more local components shrinks the packet.
Catalogue: nt-con-the-packets-m-and-n-of-cusp-forms-matching-prescribed-local. -/
theorem packet_anti {S S' : Finset V} (h : S ⊆ S') :
    packet μ W comp S' σ u ≤ packet μ W comp S σ u :=
  inf_le_inf_left _ (biInf_mono fun _ hv => h hv)

/-- The image `T u_v` of the fixed vector under a bounded `G_v`-intertwiner `T : σ_v → W` lies in
the packet for `S = {v}`.
Catalogue: nt-con-the-packets-m-and-n-of-cusp-forms-matching-prescribed-local. -/
theorem intertwiner_mem_packet_singleton (v : V) (T : U v →ₗ[ℂ] G → ℂ) (hW : ∀ x, T x ∈ W)
    (hb : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x, ∫⁻ q, ‖T x (Quotient.out q)‖ₑ ^ 2 ∂μ ≤ C * ‖x‖ₑ ^ 2)
    (hT : ∀ g, (∀ w, w ≠ v → comp w g = 1) → ∀ x,
      T (σ v (comp v g) x) = rightRegular g (T x)) :
    T (u v) ∈ packet μ W comp {v} σ u := by
  refine Submodule.mem_inf.2 ⟨hW _, (Submodule.mem_iInf _).2 fun w =>
    (Submodule.mem_iInf _).2 fun hw => ?_⟩
  obtain rfl := Finset.mem_singleton.1 hw
  exact mem_l2Closure_of_mem μ W ⟨T, hW, hb, hT, rfl⟩ (hW _)

/-- Exclusion: a square-integrable `φ` (`φ ∘ out` measurable) that is `L²`-orthogonal to every
`T u_v` (`T` a bounded `G_v`-intertwiner `σ_v → W`) and lies in the packet for `S = {v}` is
`L²`-null, `∫ |φ|² dμ = 0` on `H\G` (false for `packet := W`, e.g. when `u_v = 0`).
Catalogue: nt-con-the-packets-m-and-n-of-cusp-forms-matching-prescribed-local. -/
theorem packet_excludes (v : V) {φ : G → ℂ} (hφ : φ ∈ packet μ W comp {v} σ u)
    (hm : Measurable fun q : Quotient (QuotientGroup.rightRel H) => φ (Quotient.out q))
    (hφ2 : ∫⁻ q, ‖φ (Quotient.out q)‖ₑ ^ 2 ∂μ ≠ ∞)
    (horth : ∀ T : U v →ₗ[ℂ] G → ℂ, (∀ x, T x ∈ W) →
      (∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x, ∫⁻ q, ‖T x (Quotient.out q)‖ₑ ^ 2 ∂μ ≤ C * ‖x‖ₑ ^ 2) →
      (∀ g, (∀ w, w ≠ v → comp w g = 1) → ∀ x, T (σ v (comp v g) x) = rightRegular g (T x)) →
      Integrable (fun q => T (u v) (Quotient.out q) * conj (φ (Quotient.out q))) μ ∧
        ∫ q, T (u v) (Quotient.out q) * conj (φ (Quotient.out q)) ∂μ = 0) :
    ∫⁻ q, ‖φ (Quotient.out q)‖ₑ ^ 2 ∂μ = 0 := by
  have hcl := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (Submodule.mem_inf.1 hφ).2 v)
    (Finset.mem_singleton_self v)
  have hg : Measurable fun q => conj (φ (Quotient.out q)) :=
    Complex.continuous_conj.measurable.comp hm
  have hg2 : ∫⁻ q, ‖conj (φ (Quotient.out q))‖ₑ ^ 2 ∂μ ≠ ∞ := by
    simpa only [RCLike.enorm_conj] using hφ2
  have h0 := integral_mul_eq_zero_of_mem_l2Closure μ W hcl hm.aestronglyMeasurable hg hg2
    fun ψ hψ => by
      induction hψ using Submodule.span_induction with
      | mem ψ hψ =>
        obtain ⟨⟨T, hW, hb, hT, rfl⟩, -⟩ := hψ
        exact horth T hW hb hT
      | zero =>
        simp only [Pi.zero_apply, zero_mul, integral_zero]
        exact ⟨integrable_zero _ _ _, trivial⟩
      | add ψ₁ ψ₂ _ _ h₁ h₂ =>
        simp only [Pi.add_apply, add_mul]
        exact ⟨h₁.1.add h₂.1, by rw [integral_add h₁.1 h₂.1, h₁.2, h₂.2, add_zero]⟩
      | smul c ψ _ h =>
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
        exact ⟨h.1.const_mul c, by rw [integral_const_mul, h.2, mul_zero]⟩
  have hnn : ∀ q : Quotient (QuotientGroup.rightRel H),
      φ (Quotient.out q) * conj (φ (Quotient.out q)) = ((‖φ (Quotient.out q)‖ ^ 2 : ℝ) : ℂ) :=
    fun q => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [hnn] at h0
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at h0
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun q => by positivity)
    (hm.norm.pow_const 2).aestronglyMeasurable, ENNReal.toReal_eq_zero_iff] at h0
  have he : ∀ q : Quotient (QuotientGroup.rightRel H),
      ENNReal.ofReal (‖φ (Quotient.out q)‖ ^ 2) = ‖φ (Quotient.out q)‖ₑ ^ 2 :=
    fun q => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [he] at h0
  exact h0.resolve_right hφ2

end Packet

section GlobalPackets

variable (F : Type*) [Field F] {V : Type*} (K : V → Type*) [∀ v, Field (K v)]
  (O : ∀ v, Subring (K v)) {L : V → Type*} [∀ v, Group (L v)] (ν : ∀ v, L v →* (K v)ˣ)
  (S : Finset V) {U' : V → Type*} [∀ v, SeminormedAddCommGroup (U' v)]
  [∀ v, NormedSpace ℂ (U' v)] (σ' : ∀ v, Representation ℂ (L v) (U' v))
  [Algebra F (Πʳ v, [K v, O v])] [MeasurableSpace (GL (Fin 2) (Πʳ v, [K v, O v]))]
  [MeasurableSpace (Πʳ v, [K v, O v])] (η : (Πʳ v, [K v, O v])ˣ →* Circle)
  (μ : Measure (Quotient (QuotientGroup.rightRel (gl2RationalCentre F (Πʳ v, [K v, O v])))))
  (dg : Measure (GL (Fin 2) (Πʳ v, [K v, O v])))
  (dx : Measure ((Πʳ v, [K v, O v]) ⧸ (algebraMap F (Πʳ v, [K v, O v])).range.toAddSubgroup))
  {U : V → Type*} [∀ v, SeminormedAddCommGroup (U v)] [∀ v, NormedSpace ℂ (U v)]
  (σ : ∀ v, Representation ℂ (GL (Fin 2) (K v)) (U v)) (u : ∀ v, U v)

/-- If some `σ'_v` is not one-dimensional, `N = M`.
Catalogue: nt-con-the-packets-m-and-n-of-cusp-forms-matching-prescribed-local. -/
theorem gl2PacketN_of_not_oneDim (h : ∃ v ∈ S, Module.finrank ℂ (U' v) ≠ 1) :
    gl2PacketN F K O ν S σ' η μ dg dx σ u =
      packet μ (gl2Cuspidal F _ η μ dg dx) (gl2Component K O) S σ u := by
  simp only [gl2PacketN]
  rw [if_neg fun h' => let ⟨v, hv, hne⟩ := h; hne (h' v hv)]

/-- If every `σ'_v` is one-dimensional, `M ⊆ N`.
Catalogue: nt-con-the-packets-m-and-n-of-cusp-forms-matching-prescribed-local. -/
theorem packet_le_gl2PacketN (h : ∀ v ∈ S, Module.finrank ℂ (U' v) = 1) :
    packet μ (gl2Cuspidal F _ η μ dg dx) (gl2Component K O) S σ u ≤
      gl2PacketN F K O ν S σ' η μ dg dx σ u := by
  intro φ hφ
  simp only [gl2PacketN]
  rw [if_pos h]
  exact mem_l2Closure_of_mem μ _ (Or.inl hφ)
    (Submodule.mem_inf.1 (Submodule.mem_inf.1 hφ).1).1

/-- If every `σ'_v` is one-dimensional, `χ ∘ det` lies in `N` for `χ` a character of `F^×\I` with
`χ² = η` and `σ'_v = χ_v ∘ ν` on `S` (`μ` finite, `χ ∘ det` measurable).
Catalogue: nt-con-the-packets-m-and-n-of-cusp-forms-matching-prescribed-local. -/
theorem det_mem_gl2PacketN [IsFiniteMeasure μ] (h : ∀ v ∈ S, Module.finrank ℂ (U' v) = 1)
    (χ : (Πʳ v, [K v, O v])ˣ →* Circle)
    (hF : χ.comp (Units.map (algebraMap F (Πʳ v, [K v, O v])).toMonoidHom) = 1) (hχ : χ ^ 2 = η)
    (ht : IsLocalTwist K O ν S σ' χ)
    (hm : Measurable fun g : GL (Fin 2) (Πʳ v, [K v, O v]) => (χ (det g) : ℂ)) :
    (fun g : GL (Fin 2) (Πʳ v, [K v, O v]) => (χ (det g) : ℂ)) ∈
      gl2PacketN F K O ν S σ' η μ dg dx σ u := by
  simp only [gl2PacketN]
  rw [if_pos h]
  exact mem_l2Closure_of_mem μ _ (Or.inr ⟨χ, hF, hχ, ht, hm, rfl⟩)
    (det_mem_gl2L2 F _ η μ χ hF hχ hm)

variable (M : Type*) [Ring M] [Algebra F M] [MeasurableSpace ((Πʳ v, [K v, O v]) ⊗[F] M)ˣ]
  (μ' : Measure (Quotient
    (QuotientGroup.rightRel (innerFormRationalCentre F (Πʳ v, [K v, O v]) M))))
  (comp : ∀ v, ((Πʳ v, [K v, O v]) ⊗[F] M)ˣ →* L v)
  (νA : ((Πʳ v, [K v, O v]) ⊗[F] M)ˣ →* (Πʳ v, [K v, O v])ˣ) (u' : ∀ v, U' v)

omit [MeasurableSpace (GL (Fin 2) (Πʳ v, [K v, O v]))] [MeasurableSpace (Πʳ v, [K v, O v])] in
/-- If some `σ'_v` is not one-dimensional, `M' = N'`.
Catalogue: nt-con-the-packets-n-and-m-of-automorphic-forms-on-g-f-g-a-matching. -/
theorem innerFormPacketM_of_not_oneDim (h : ∃ v ∈ S, Module.finrank ℂ (U' v) ≠ 1) :
    innerFormPacketM F K O ν S σ' M η μ' comp νA u' =
      packet μ' (innerFormL2 F (Πʳ v, [K v, O v]) M η μ') comp S σ' u' := by
  simp only [innerFormPacketM]
  rw [if_neg fun h' => let ⟨v, hv, hne⟩ := h; hne (h' v hv)]

omit [MeasurableSpace (GL (Fin 2) (Πʳ v, [K v, O v]))] [MeasurableSpace (Πʳ v, [K v, O v])] in
/-- If every `σ'_v` is one-dimensional, a vector of `N'` orthogonal to every `χ ∘ ν` lies in `M'`.
Catalogue: nt-con-the-packets-n-and-m-of-automorphic-forms-on-g-f-g-a-matching. -/
theorem mem_innerFormPacketM_of_orthogonal (h : ∀ v ∈ S, Module.finrank ℂ (U' v) = 1)
    {φ : ((Πʳ v, [K v, O v]) ⊗[F] M)ˣ → ℂ}
    (hφ : φ ∈ packet μ' (innerFormL2 F (Πʳ v, [K v, O v]) M η μ') comp S σ' u')
    (ho : ∀ ψ ∈ normCharacters F νA η (IsLocalTwist K O ν S σ'),
      Integrable (fun q => φ (Quotient.out q) * conj (ψ (Quotient.out q))) μ' ∧
      ∫ q, φ (Quotient.out q) * conj (ψ (Quotient.out q)) ∂μ' = 0) :
    φ ∈ innerFormPacketM F K O ν S σ' M η μ' comp νA u' := by
  simp only [innerFormPacketM]
  rw [if_pos h]
  exact Submodule.mem_inf.2 ⟨hφ, ho⟩

omit [MeasurableSpace (GL (Fin 2) (Πʳ v, [K v, O v]))] [MeasurableSpace (Πʳ v, [K v, O v])] in
/-- `M' ⊆ N'`.
Catalogue: nt-con-the-packets-n-and-m-of-automorphic-forms-on-g-f-g-a-matching. -/
theorem innerFormPacketM_le_packet :
    innerFormPacketM F K O ν S σ' M η μ' comp νA u' ≤
      packet μ' (innerFormL2 F (Πʳ v, [K v, O v]) M η μ') comp S σ' u' := by
  simp only [innerFormPacketM]
  split_ifs
  · exact inf_le_left
  · exact le_rfl

omit [MeasurableSpace (GL (Fin 2) (Πʳ v, [K v, O v]))] [MeasurableSpace (Πʳ v, [K v, O v])] in
/-- Non-instance: if every `σ'_v` is one-dimensional and `μ'` is finite and non-zero, `χ ∘ ν_A` is
not in `M'` for `χ` a character of `F^×\I` with `χ² = η` and `σ'_v = χ_v ∘ ν` on `S`: the
orthogonal complement removes it.
Catalogue: nt-con-the-packets-n-and-m-of-automorphic-forms-on-g-f-g-a-matching. -/
theorem comp_notMem_innerFormPacketM [IsFiniteMeasure μ'] (hμ : μ' ≠ 0)
    (h : ∀ v ∈ S, Module.finrank ℂ (U' v) = 1) (χ : (Πʳ v, [K v, O v])ˣ →* Circle)
    (hF : χ.comp (Units.map (algebraMap F (Πʳ v, [K v, O v])).toMonoidHom) = 1) (hχ : χ ^ 2 = η)
    (ht : IsLocalTwist K O ν S σ' χ) (hm : Measurable fun g => (χ (νA g) : ℂ)) :
    (fun g => (χ (νA g) : ℂ)) ∉ innerFormPacketM F K O ν S σ' M η μ' comp νA u' := by
  intro hmem
  simp only [innerFormPacketM] at hmem
  rw [if_pos h] at hmem
  obtain ⟨-, h0⟩ := (Submodule.mem_inf.1 hmem).2 _ ⟨χ, hF, hχ, ht, hm, rfl⟩
  have h1 : ∀ z : Circle, (z : ℂ) * conj (z : ℂ) = 1 := fun z => by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  simp only [h1, integral_const] at h0
  rw [Complex.real_smul, mul_one] at h0
  have hne : μ'.real Set.univ ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨Measure.measure_univ_ne_zero.2 hμ, measure_ne_top _ _⟩
  exact hne (by exact_mod_cast h0)

end GlobalPackets

section TwoPlace

variable (k : Type*) [Field k]

/-- Two places `false`, `true`, both with local field `k`. -/
abbrev K2 (_ : Bool) : Type _ := k

/-- The integer rings of `K2` (all of `k`). -/
abbrev O2 : ∀ v, Subring (K2 k v) := fun _ => ⊤

/-- The idèle equal to `s` at `false` and `t` at `true`. -/
def twoPlaceIdele (s t : kˣ) : (Πʳ v, [K2 k v, O2 k v])ˣ where
  val := ⟨fun v => if v then (t : k) else s, Filter.Eventually.of_forall fun _ => Subring.mem_top _⟩
  inv := ⟨fun v => if v then ((t⁻¹ : kˣ) : k) else ((s⁻¹ : kˣ) : k),
    Filter.Eventually.of_forall fun _ => Subring.mem_top _⟩
  val_inv := by ext v; cases v <;> exact Units.mul_inv _
  inv_val := by ext v; cases v <;> exact Units.inv_mul _

/-- The character `a ↦ χ₁(a_true)` of the idèles (trivial at the place `false`). -/
def placeTrueChar (χ₁ : kˣ →* Circle) : (Πʳ v, [K2 k v, O2 k v])ˣ →* Circle :=
  χ₁.comp (Units.map (RestrictedProduct.evalRingHom (K2 k) true).toMonoidHom)

/-- With `S = {false}`, `σ'` trivial and `χ` non-trivial only at `true`, `IsLocalTwist` holds: the
idèle in the condition is localised at `false`, so `a_true = 1`.
Catalogue: nt-con-the-packets-m-and-n-of-cusp-forms-matching-prescribed-local. -/
theorem isLocalTwist_placeTrueChar (χ₁ : kˣ →* Circle) :
    IsLocalTwist (K2 k) (O2 k) (fun _ => MonoidHom.id kˣ) {false}
      (fun _ => (1 : Representation ℂ kˣ ℂ)) (placeTrueChar k χ₁) := by
  intro v hv h a _ ha
  obtain rfl := Finset.mem_singleton.1 hv
  have h1 : Units.map (RestrictedProduct.evalRingHom (K2 k) true).toMonoidHom a = 1 :=
    Units.ext (by simpa using ha true (by decide))
  rw [placeTrueChar, MonoidHom.comp_apply, h1, map_one, Circle.coe_one, one_smul]
  rfl

/-- Without the localisation `a_w = 1` (`w ≠ v`) the condition fails for the same data when `χ₁`
is non-trivial: the idèle `(1, t)` has `a_false = ν(1)` and `χ(a) = χ₁(t) ≠ 1`.
Catalogue: nt-con-the-packets-m-and-n-of-cusp-forms-matching-prescribed-local. -/
theorem not_forall_twist_of_ne_one (χ₁ : kˣ →* Circle) (t : kˣ) (ht : χ₁ t ≠ 1) :
    ¬ ∀ v ∈ ({false} : Finset Bool), ∀ (h : kˣ) (a : (Πʳ v, [K2 k v, O2 k v])ˣ),
      (a : Πʳ v, [K2 k v, O2 k v]) v = (MonoidHom.id kˣ h : k) →
      (1 : Representation ℂ kˣ ℂ) h = (placeTrueChar k χ₁ a : ℂ) • LinearMap.id := by
  intro hall
  have h := LinearMap.congr_fun
    (hall false (Finset.mem_singleton_self _) 1 (twoPlaceIdele k 1 t) rfl) 1
  have hχ : placeTrueChar k χ₁ (twoPlaceIdele k 1 t) = χ₁ t := by
    rw [placeTrueChar, MonoidHom.comp_apply]
    congr 1
  simp only [hχ] at h
  simp at h
  exact ht (Circle.coe_injective (by simpa using h.symm))

end TwoPlace

section Hecke

/-- With no places, `Ĝ_S` is trivial and the empty product `1` lies in `B`.
Catalogue: nt-con-the-algebra-b-of-test-functions-on-the-complementary-adelic. -/
theorem one_mem_heckeAlgebraAway_of_isEmpty {V : Type*} [IsEmpty V] (K : V → Type*)
    [∀ v, Field (K v)] [∀ v, TopologicalSpace (K v)] (O : ∀ v, Subring (K v)) (S : Finset V)
    (η : ∀ v, (K v)ˣ →* ℂˣ) (Kv : ∀ v, Subgroup (GL (Fin 2) (K v)))
    (smooth : ∀ v, Set (GL (Fin 2) (K v) → ℂ)) :
    (fun _ => 1) ∈ heckeAlgebraAway K O S η Kv smooth :=
  Submodule.subset_span ⟨fun _ _ => 0, fun v => isEmptyElim v,
    Filter.Eventually.of_forall fun v => isEmptyElim v, funext fun _ => by
      rw [finprod_of_isEmpty]⟩

/-- `7` is prime. -/
instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- One place, with local field `𝔽₇` (discrete topology) and `O = 𝔽₇`. -/
def K7 (_ : Unit) : Type := ZMod 7

/-- `K7 v` is the field `𝔽₇`. -/
instance (v : Unit) : Field (K7 v) := inferInstanceAs (Field (ZMod 7))
/-- `K7 v` is finite. -/
instance (v : Unit) : Fintype (K7 v) := inferInstanceAs (Fintype (ZMod 7))
/-- `K7 v` has decidable equality. -/
instance (v : Unit) : DecidableEq (K7 v) := inferInstanceAs (DecidableEq (ZMod 7))
/-- `K7 v` is discrete. -/
instance (v : Unit) : TopologicalSpace (K7 v) := ⊥
/-- `K7 v` is discrete. -/
instance (v : Unit) : DiscreteTopology (K7 v) := ⟨rfl⟩

/-- The integer rings of `K7`. -/
abbrev O7 : ∀ v, Subring (K7 v) := fun _ => ⊤

/-- `M₂(K7 v)` is discrete. -/
instance (v : Unit) : DiscreteTopology (Matrix (Fin 2) (Fin 2) (K7 v)) :=
  inferInstanceAs (DiscreteTopology (Fin 2 → Fin 2 → K7 v))

/-- Over one place `𝔽₇` with `S = ∅`, `g ↦ ω⁻¹(det g)` lies in `B` for `η = ω²` (it transforms by
`η⁻¹`, not `η`, under the centre; `ω` of order `3` separates the two).
Catalogue: nt-con-the-algebra-b-of-test-functions-on-the-complementary-adelic. -/
theorem det_inv_mem_heckeAlgebraAway (ω : (K7 ())ˣ →* ℂˣ) :
    (fun g : gl2AwayFrom K7 O7 ∅ => ∏ᶠ (v : Unit) (_ : v ∉ (∅ : Finset Unit)),
      (((ω (det (gl2Component K7 O7 v g.1)))⁻¹ : ℂˣ) : ℂ)) ∈
      heckeAlgebraAway K7 O7 ∅ (fun _ => ω ^ 2) (fun _ => ⊤) (fun _ => Set.univ) := by
  refine Submodule.subset_span ⟨fun _ g => (((ω (det g))⁻¹ : ℂˣ) : ℂ), fun v _ =>
    ⟨fun a g => ?_, inferInstance, ⟨Set.univ, isCompact_univ, fun g _ =>
      Set.mem_mul.2 ⟨scalar (Fin 2) 1, ⟨1, rfl⟩, g, trivial, by simp⟩⟩, fun _ => trivial,
      fun _ => IsLocallyConstant.of_discrete _⟩,
    Filter.eventually_cofinite.2 (Set.toFinite _), rfl⟩
  have h : (ω (det (scalar (Fin 2) a * g)))⁻¹ = ((ω ^ 2) a)⁻¹ * (ω (det g))⁻¹ := by
    rw [map_mul, map_mul, det_scalar, Fintype.card_fin, map_pow, MonoidHom.pow_apply, mul_inv]
  show (((ω (det (scalar (Fin 2) a * g)))⁻¹ : ℂˣ) : ℂ) =
    (((ω ^ 2) a)⁻¹ : ℂˣ) * (((ω (det g))⁻¹ : ℂˣ) : ℂ)
  rw [h, Units.val_mul]

variable {V : Type*} (K : V → Type*) [∀ v, Field (K v)] [∀ v, TopologicalSpace (K v)]
  (O : ∀ v, Subring (K v)) (S : Finset V) (η : ∀ v, (K v)ˣ →* ℂˣ)
  (Kv : ∀ v, Subgroup (GL (Fin 2) (K v))) (smooth : ∀ v, Set (GL (Fin 2) (K v) → ℂ))
  {G' : Type*} [Group G'] (θ : G' ≃* gl2AwayFrom K O S)

/-- `f ∈ B` gives `f ∘ θ ∈ B'`.
Catalogue: nt-con-the-algebra-b-of-test-functions-on-s-identified-with-b. -/
theorem comp_mem_heckeAlgebraAwayInner {f : gl2AwayFrom K O S → ℂ}
    (hf : f ∈ heckeAlgebraAway K O S η Kv smooth) :
    f ∘ θ ∈ heckeAlgebraAwayInner K O S η Kv smooth θ := by
  refine Submodule.mem_comap.2 ?_
  convert hf using 1
  funext g
  simp [LinearMap.funLeft]

/-- `f' ∈ B'` gives `f' ∘ θ⁻¹ ∈ B`: `B'` is no larger than `B`.
Catalogue: nt-con-the-algebra-b-of-test-functions-on-s-identified-with-b. -/
theorem comp_symm_mem_heckeAlgebraAway {f : G' → ℂ}
    (hf : f ∈ heckeAlgebraAwayInner K O S η Kv smooth θ) :
    f ∘ θ.symm ∈ heckeAlgebraAway K O S η Kv smooth :=
  Submodule.mem_comap.1 hf

end Hecke

section HeckeExtra

/-- With every place prescribed (`S = V` finite), `Ĝ_S` is trivial (`G_S` would be everything).
Catalogue: nt-con-the-algebra-b-of-test-functions-on-the-complementary-adelic. -/
theorem gl2AwayFrom_univ {V : Type*} [Fintype V] (K : V → Type*) [∀ v, Field (K v)]
    (O : ∀ v, Subring (K v)) : gl2AwayFrom K O Finset.univ = ⊥ := by
  refine eq_bot_iff.2 fun g hg => Subgroup.mem_bot.2 ?_
  have hv : ∀ v, gl2Component K O v g = 1 := fun v =>
    Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hg v) (Finset.mem_univ v)
  ext i j v
  have h := congrArg (fun m : GL (Fin 2) (K v) => (m : Matrix (Fin 2) (Fin 2) (K v)) i j) (hv v)
  by_cases hij : i = j <;>
    simpa [Matrix.GeneralLinearGroup.map_apply, Matrix.one_apply, hij] using h

/-- With no places, `1 ∈ B'` for any identification `θ`.
Catalogue: nt-con-the-algebra-b-of-test-functions-on-s-identified-with-b. -/
theorem one_mem_heckeAlgebraAwayInner_of_isEmpty {V : Type*} [IsEmpty V] (K : V → Type*)
    [∀ v, Field (K v)] [∀ v, TopologicalSpace (K v)] (O : ∀ v, Subring (K v)) (S : Finset V)
    (η : ∀ v, (K v)ˣ →* ℂˣ) (Kv : ∀ v, Subgroup (GL (Fin 2) (K v)))
    (smooth : ∀ v, Set (GL (Fin 2) (K v) → ℂ)) {G' : Type*} [Group G']
    (θ : G' ≃* gl2AwayFrom K O S) :
    (fun _ => 1) ∈ heckeAlgebraAwayInner K O S η Kv smooth θ :=
  Submodule.mem_comap.2 (one_mem_heckeAlgebraAway_of_isEmpty K O S η Kv smooth)

/-- On the `𝔽₇` model with `θ = id`, `g ↦ ω⁻¹(det g)` lies in `B'` for `η = ω²`.
Catalogue: nt-con-the-algebra-b-of-test-functions-on-s-identified-with-b. -/
theorem det_inv_mem_heckeAlgebraAwayInner (ω : (K7 ())ˣ →* ℂˣ) :
    (fun g : gl2AwayFrom K7 O7 ∅ => ∏ᶠ (v : Unit) (_ : v ∉ (∅ : Finset Unit)),
      (((ω (det (gl2Component K7 O7 v g.1)))⁻¹ : ℂˣ) : ℂ)) ∈
      heckeAlgebraAwayInner K7 O7 ∅ (fun _ => ω ^ 2) (fun _ => ⊤) (fun _ => Set.univ)
        (MulEquiv.refl _) :=
  Submodule.mem_comap.2 (det_inv_mem_heckeAlgebraAway ω)

end HeckeExtra

section MatrixCoeff

variable {L : Type*} [Group L] [MeasurableSpace L] {Z : Subgroup L}
  (μ : Measure (Quotient (QuotientGroup.rightRel Z)))

/-- For the trivial representation on `ℂ`, `ξ' = d = μ(Z\G)⁻¹`: the formal degree scales inversely
with the measure.
Catalogue: nt-con-the-normalised-matrix-coefficient-v-attached-to-the-formal-d. -/
theorem normalisedMatrixCoeff_one (g : L) :
    normalisedMatrixCoeff μ (1 : Representation ℂ L ℂ) 1 g = ((μ.real Set.univ)⁻¹ : ℂ) := by
  simp [normalisedMatrixCoeff, integral_const]

/-- The one-dimensional representation `g ↦ χ(g)` of `L` on `ℂ`. -/
def charRep (χ : L →* Circle) : Representation ℂ L ℂ where
  toFun g := (χ g : ℂ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_comm]

/-- For a unitary character `χ` on `ℂ`, `ξ'(g) = μ(Z\G)⁻¹ χ(g)⁻¹`.
Catalogue: nt-con-the-normalised-matrix-coefficient-v-attached-to-the-formal-d. -/
theorem normalisedMatrixCoeff_charRep (χ : L →* Circle) (g : L) :
    normalisedMatrixCoeff μ (charRep χ) 1 g =
      ((μ.real Set.univ)⁻¹ : ℂ) * ((χ g)⁻¹ : Circle) := by
  simp only [normalisedMatrixCoeff, charRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply,
    LinearMap.id_apply, inner_smul_left, inner_smul_right, Circle.coe_inv_eq_conj]
  simp [integral_const, Circle.norm_coe]

/-- If `z` acts through `σ` by a number `c` of absolute value `1`, then `ξ'(zg) = c⁻¹ ξ'(g)`.
Catalogue: nt-con-the-normalised-matrix-coefficient-v-attached-to-the-formal-d. -/
theorem normalisedMatrixCoeff_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (σ : Representation ℂ L E) (u : E) {z : L} {c : Circle} (hz : ∀ x, σ z x = (c : ℂ) • x)
    (g : L) : normalisedMatrixCoeff μ σ u (z * g) =
      (c⁻¹ : Circle) * normalisedMatrixCoeff μ σ u g := by
  rw [normalisedMatrixCoeff, normalisedMatrixCoeff, map_mul, Module.End.mul_apply, hz,
    inner_smul_left, Circle.coe_inv_eq_conj, mul_left_comm]

/-- The operator `∫_{Z\G} ξ'(g) σ(g) dg` of a unitary character `σ = χ` is the identity.
Catalogue: nt-con-the-normalised-matrix-coefficient-v-attached-to-the-formal-d. -/
theorem integral_normalisedMatrixCoeff_charRep [IsFiniteMeasure μ] [NeZero μ] (χ : L →* Circle) :
    ∫ q, normalisedMatrixCoeff μ (charRep χ) 1 (Quotient.out q) *
      charRep χ (Quotient.out q) (1 : ℂ) ∂μ = 1 := by
  have h : ∀ q : Quotient (QuotientGroup.rightRel Z), normalisedMatrixCoeff μ (charRep χ) 1
      (Quotient.out q) * charRep χ (Quotient.out q) (1 : ℂ) = ((μ.real Set.univ)⁻¹ : ℂ) := by
    intro q
    rw [normalisedMatrixCoeff_charRep, mul_assoc]
    change _ * (((χ (Quotient.out q))⁻¹ : Circle) * ((χ (Quotient.out q) : ℂ) * 1)) = _
    rw [mul_one, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, mul_one]
  simp only [h, integral_const, Complex.real_smul]
  exact mul_inv_cancel₀ (by exact_mod_cast (measureReal_univ_ne_zero (μ := μ)))

/-- For `GL₂(𝔽₇)` and a representation with the unitary central character `η`, the function `ξ'` is
a local test function for `η`: it transforms by `η⁻¹` under the centre.
Catalogue: nt-con-the-normalised-matrix-coefficient-v-attached-to-the-formal-d. -/
theorem isLocalTestFunction_normalisedMatrixCoeff [MeasurableSpace (GL (Fin 2) (K7 ()))]
    {Z : Subgroup (GL (Fin 2) (K7 ()))} (μ : Measure (Quotient (QuotientGroup.rightRel Z)))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (σ : Representation ℂ (GL (Fin 2) (K7 ())) E) (u : E) (η : (K7 ())ˣ →* Circle)
    (hη : ∀ a x, σ (scalar (Fin 2) a) x = (η a : ℂ) • x) :
    IsLocalTestFunction (Circle.toUnits.comp η) ⊤ Set.univ (normalisedMatrixCoeff μ σ u) := by
  refine ⟨fun a g => ?_, inferInstance, ⟨Set.univ, isCompact_univ, fun g _ =>
    Set.mem_mul.2 ⟨scalar (Fin 2) 1, ⟨1, rfl⟩, g, trivial, by simp⟩⟩, fun _ => trivial,
    fun _ => IsLocallyConstant.of_discrete _⟩
  rw [normalisedMatrixCoeff_mul μ σ u (hη a)]
  exact congrArg (· * _) (congrArg Units.val (map_inv Circle.toUnits (η a)))

end MatrixCoeff

section Local

variable {k : Type*} [Field k] [Valued k (WithZero (Multiplicative ℤ))]

/-- The Weyl-type element `(0 1; ϖ 0)` lies in `H_v`.
Catalogue: nt-con-the-compact-mod-centre-group-hv-and-the-character-v. -/
theorem weyl_mem_iwahoriNormalizer (ϖ : kˣ) :
    mkOfDetNeZero !![0, 1; (ϖ : k), 0] (by simp [Matrix.det_fin_two]) ∈ iwahoriNormalizer ϖ :=
  Subgroup.subset_closure (Or.inr rfl)

/-- The upper unipotent `(1 1; 0 1)` (lower-left entry `0 ∈ p_v`) lies in `H_v`.
Catalogue: nt-con-the-compact-mod-centre-group-hv-and-the-character-v. -/
theorem upperRightHom_one_mem_iwahoriNormalizer (ϖ : kˣ) :
    upperRightHom (1 : k) ∈ iwahoriNormalizer ϖ := by
  refine Subgroup.subset_closure (Or.inl (Or.inr ⟨⟨upperRightHom 1, ?_⟩, ?_⟩))
  · refine Matrix.GeneralLinearGroup.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map_apply, upperRightHom_apply]
  · simp [upperRightHom_apply]

/-- `ω_v(a) = (-1)^n χ_v(a)` when `v(a) = exp n`.
Catalogue: nt-con-the-compact-mod-centre-group-hv-and-the-character-v. -/
theorem unramifiedSignTwist_apply (χ : kˣ →* ℂˣ) (a : kˣ) (n : ℤ)
    (ha : Valued.v (a : k) = WithZero.exp n) : unramifiedSignTwist χ a = (-1) ^ n * χ a := by
  have h : WithZero.unitsWithZeroEquiv (Units.map (Valued.v : Valuation k
      (WithZero (Multiplicative ℤ))).toMonoidWithZeroHom.toMonoidHom a) =
        Multiplicative.ofAdd n := by
    rw [← WithZero.coe_inj, WithZero.coe_unitsWithZeroEquiv_eq_units_val]
    exact ha
  simp only [unramifiedSignTwist, MonoidHom.mul_apply, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, h, zpowersHom_apply, toAdd_ofAdd]

/-- At a uniformiser, `ω_v(ϖ) = -χ_v(ϖ)`.
Catalogue: nt-con-the-compact-mod-centre-group-hv-and-the-character-v. -/
theorem unramifiedSignTwist_uniformizer (χ : kˣ →* ℂˣ) (ϖ : kˣ)
    (hϖ : Valued.v (ϖ : k) = WithZero.exp (-1)) : unramifiedSignTwist χ ϖ = -χ ϖ := by
  rw [unramifiedSignTwist_apply χ ϖ (-1) hϖ, zpow_neg_one, inv_neg_one, neg_one_mul]

variable [MeasurableSpace (GL (Fin 2) k)]
  (μv : Measure (Quotient (QuotientGroup.rightRel (Subgroup.center (GL (Fin 2) k)))))

/-- `ζ'_v(a·1) = μ(Z\ZK)⁻¹ χ_v(a)⁻²`; at `a = 1` this is the normalisation `μ(Z\ZK)⁻¹`.
Catalogue: nt-con-the-function-v-supported-on-zvkv. -/
theorem sphericalIndicator_scalar (χ : kˣ →* ℂˣ) (a : kˣ) :
    sphericalIndicator μv χ (scalar (Fin 2) a) =
      ((μv.real (Quotient.mk _ '' (map (n := Fin 2) (Valued.integer k).subtype).range))⁻¹ : ℂ) *
        (((χ a ^ 2)⁻¹ : ℂˣ) : ℂ) := by
  have hmem : scalar (Fin 2) a ∈ Set.range (scalar (Fin 2) : kˣ →* GL (Fin 2) k) *
      ((map (n := Fin 2) (Valued.integer k).subtype).range : Set (GL (Fin 2) k)) :=
    Set.mem_mul.2 ⟨scalar (Fin 2) a, ⟨a, rfl⟩, 1, SetLike.mem_coe.2 (one_mem _), mul_one _⟩
  rw [sphericalIndicator, Set.indicator_of_mem hmem]
  simp [det_scalar]

/-- `ζ''_v(a·1) = μ(Z\H)⁻¹ χ_v(a)⁻²` (the sign `(-1)^{2n}` of `ω_v(a²)` is `1`).
Catalogue: nt-con-the-function-v-supported-on-hv-and-v-v-v. -/
theorem iwahoriNormalizerIndicator_one (ϖ : kˣ) (χ : kˣ →* ℂˣ) :
    iwahoriNormalizerIndicator μv ϖ χ 1 =
      ((μv.real (Quotient.mk _ '' (iwahoriNormalizer ϖ : Set (GL (Fin 2) k))))⁻¹ : ℂ) := by
  rw [iwahoriNormalizerIndicator, Set.indicator_of_mem (one_mem _)]
  simp

/-- `ζ''_v((0 1; ϖ 0)) = μ(Z\H)⁻¹ ω_v(-ϖ)⁻¹ = μ(Z\H)⁻¹ (-χ_v(-ϖ))⁻¹`: the sign of `ω_v` is seen.
Catalogue: nt-con-the-function-v-supported-on-hv-and-v-v-v. -/
theorem iwahoriNormalizerIndicator_weyl (ϖ : kˣ) (hϖ : Valued.v (ϖ : k) = WithZero.exp (-1))
    (χ : kˣ →* ℂˣ) :
    iwahoriNormalizerIndicator μv ϖ χ (mkOfDetNeZero !![0, 1; (ϖ : k), 0]
      (by simp [Matrix.det_fin_two])) =
      ((μv.real (Quotient.mk _ '' (iwahoriNormalizer ϖ : Set (GL (Fin 2) k))))⁻¹ : ℂ) *
        (((-χ (-ϖ))⁻¹ : ℂˣ) : ℂ) := by
  have hdet : det (mkOfDetNeZero !![0, 1; (ϖ : k), 0] (by simp [Matrix.det_fin_two])) = -ϖ :=
    Units.ext (by simp [Matrix.det_fin_two])
  have hv : Valued.v ((-ϖ : kˣ) : k) = WithZero.exp (-1) := by
    rw [Units.val_neg, Valuation.map_neg, hϖ]
  rw [iwahoriNormalizerIndicator, Set.indicator_of_mem (weyl_mem_iwahoriNormalizer ϖ), hdet,
    unramifiedSignTwist_uniformizer χ (-ϖ) hv]

/-- The Iwahori condition on one matrix (entries in `O`, lower-left entry in `p`). -/
def IsIwahoriEntry (g : GL (Fin 2) k) : Prop :=
  (∀ i j, Valued.v ((g : Matrix (Fin 2) (Fin 2) k) i j) ≤ 1) ∧
    Valued.v ((g : Matrix (Fin 2) (Fin 2) k) 1 0) < 1

/-- The Iwahori subgroup, the `g` with `g` and `g⁻¹` satisfying `IsIwahoriEntry`. -/
def iwahoriSubgroup : Subgroup (GL (Fin 2) k) where
  carrier := {g | IsIwahoriEntry g ∧ IsIwahoriEntry g⁻¹}
  mul_mem' := by
    have key : ∀ a b : GL (Fin 2) k, IsIwahoriEntry a → IsIwahoriEntry b →
        IsIwahoriEntry (a * b) := by
      rintro a b ⟨ha, ha10⟩ ⟨hb, hb10⟩
      refine ⟨fun i j => ?_, ?_⟩
      · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
        exact Valuation.map_add_le _ (by rw [map_mul]; exact mul_le_one' (ha _ _) (hb _ _))
          (by rw [map_mul]; exact mul_le_one' (ha _ _) (hb _ _))
      · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
        exact Valuation.map_add_lt _
          (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hb _ _)) ha10)
          (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (ha _ _)) hb10)
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨key a b ha hb, by rw [mul_inv_rev]; exact key _ _ hb' ha'⟩
  one_mem' := by
    have h : IsIwahoriEntry (1 : GL (Fin 2) k) :=
      ⟨fun i j => by by_cases h : i = j <;> simp [h], by simp⟩
    exact ⟨h, by rw [inv_one]; exact h⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨ha', by rw [inv_inv]; exact ha⟩

/-- `x < 1` in `ℤᵐ⁰` gives `x · exp 1 ≤ 1`. -/
theorem mul_exp_one_le_one {x : WithZero (Multiplicative ℤ)} (h : x < 1) :
    x * WithZero.exp 1 ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [← WithZero.exp_log hx] at h ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

variable (ϖ : kˣ)

/-- `w = (0 1; ϖ 0)`. -/
abbrev weylElt : GL (Fin 2) k :=
  mkOfDetNeZero !![0, 1; (ϖ : k), 0] (by
    simp only [Matrix.det_fin_two_of, zero_mul, one_mul, zero_sub, ne_eq, neg_eq_zero,
      Units.ne_zero, not_false_eq_true])

omit [Valued k (WithZero (Multiplicative ℤ))] [MeasurableSpace (GL (Fin 2) k)] in
/-- `w⁻¹ = (0 ϖ⁻¹; 1 0)`. -/
theorem weylElt_inv : (weylElt ϖ)⁻¹ = mkOfDetNeZero !![0, ((ϖ⁻¹ : kˣ) : k); 1, 0] (by
    simp only [Matrix.det_fin_two_of, zero_mul, mul_one, zero_sub, ne_eq, neg_eq_zero,
      Units.ne_zero, not_false_eq_true]) := by
  refine inv_eq_of_mul_eq_one_right (Matrix.GeneralLinearGroup.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

omit [MeasurableSpace (GL (Fin 2) k)] in
/-- Conjugation by `w` preserves `IsIwahoriEntry` when `v(ϖ) = exp(-1)`. -/
theorem isIwahoriEntry_weyl_conj (hϖ : Valued.v (ϖ : k) = WithZero.exp (-1))
    {x : GL (Fin 2) k} (hx : IsIwahoriEntry x) :
    IsIwahoriEntry (weylElt ϖ * x * (weylElt ϖ)⁻¹) := by
  obtain ⟨hle, hlt⟩ := hx
  have hinv : Valued.v ((ϖ⁻¹ : kˣ) : k) = WithZero.exp 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hϖ, ← WithZero.exp_neg, neg_neg]
  have hlt' : WithZero.exp (-1) < (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hc : ((weylElt ϖ * x * (weylElt ϖ)⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) =
      !![(x : Matrix (Fin 2) (Fin 2) k) 1 1, (x : Matrix (Fin 2) (Fin 2) k) 1 0 * ((ϖ⁻¹ : kˣ) : k);
        (ϖ : k) * (x : Matrix (Fin 2) (Fin 2) k) 0 1, (x : Matrix (Fin 2) (Fin 2) k) 0 0] := by
    rw [weylElt_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, mul_comm]
  simp only [IsIwahoriEntry, hc, Fin.forall_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.empty_val', map_mul, hinv, hϖ]
  exact ⟨⟨⟨hle 1 1, mul_exp_one_le_one hlt⟩,
    ⟨(mul_le_of_le_one_right' (hle 0 1)).trans hlt'.le, hle 0 0⟩⟩,
    lt_of_le_of_lt (mul_le_of_le_one_right' (hle 0 1)) hlt'⟩

omit [MeasurableSpace (GL (Fin 2) k)] in
/-- `H_v` normalises the Iwahori subgroup (`v(ϖ) = exp(-1)`). -/
theorem iwahoriNormalizer_le_normalizer (hϖ : Valued.v (ϖ : k) = WithZero.exp (-1)) :
    iwahoriNormalizer ϖ ≤ Subgroup.normalizer (iwahoriSubgroup (k := k) : Set (GL (Fin 2) k)) := by
  refine Subgroup.closure_le _ |>.2 ?_
  rintro g ((⟨a, rfl⟩ | ⟨⟨m, rfl⟩, hg10⟩) | hg)
  · refine Subgroup.mem_normalizer_iff.2 fun h => ?_
    rw [scalar_commute, mul_inv_cancel_right]
  · refine Subgroup.le_normalizer ⟨⟨fun i j => ?_, hg10⟩, ⟨fun i j => ?_, ?_⟩⟩
    · exact (m i j).2
    · rw [← map_inv]; exact (m⁻¹ i j).2
    · rw [← map_inv]
      have hdet : Valued.v (((det m : (Valued.integer k)ˣ) : Valued.integer k) : k) = 1 :=
        (Valuation.integer.integers _).one_of_isUnit (Units.isUnit (det m))
      have hinv : ((m⁻¹ : GL (Fin 2) (Valued.integer k)) : Matrix _ _ _) =
          Ring.inverse (m : Matrix (Fin 2) (Fin 2) (Valued.integer k)).det •
            (m : Matrix (Fin 2) (Fin 2) (Valued.integer k)).adjugate := by
        rw [Matrix.coe_units_inv, Matrix.inv_def]
      simp only [Matrix.GeneralLinearGroup.map_apply] at hg10 ⊢
      rw [hinv, Matrix.adjugate_fin_two, Matrix.smul_apply]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, smul_eq_mul, Subring.coe_subtype,
        Subring.coe_neg, map_mul, Valuation.map_neg] at hg10 ⊢
      exact lt_of_le_of_lt (mul_le_of_le_one_left'
        (Ring.inverse (m : Matrix (Fin 2) (Fin 2) (Valued.integer k)).det).2) hg10
  · obtain rfl := Set.mem_singleton_iff.1 hg
    have conjJ : ∀ x, x ∈ iwahoriSubgroup →
        weylElt ϖ * x * (weylElt ϖ)⁻¹ ∈ iwahoriSubgroup := fun x hx =>
      ⟨isIwahoriEntry_weyl_conj ϖ hϖ hx.1, by
        rw [show (weylElt ϖ * x * (weylElt ϖ)⁻¹)⁻¹ = weylElt ϖ * x⁻¹ * (weylElt ϖ)⁻¹ by group]
        exact isIwahoriEntry_weyl_conj ϖ hϖ hx.2⟩
    have hww : weylElt ϖ * weylElt ϖ = scalar (Fin 2) ϖ :=
      Matrix.GeneralLinearGroup.ext fun i j => by
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
    refine Subgroup.mem_normalizer_iff.2 fun h => ?_
    change h ∈ _ ↔ weylElt ϖ * h * (weylElt ϖ)⁻¹ ∈ _
    refine ⟨conjJ h, fun hh => ?_⟩
    have he : weylElt ϖ * (weylElt ϖ * h * (weylElt ϖ)⁻¹) * (weylElt ϖ)⁻¹ = h := by
      rw [show weylElt ϖ * (weylElt ϖ * h * (weylElt ϖ)⁻¹) * (weylElt ϖ)⁻¹ =
        (weylElt ϖ * weylElt ϖ) * h * (weylElt ϖ * weylElt ϖ)⁻¹ by group, hww, scalar_commute,
        mul_inv_cancel_right]
    have := conjJ _ hh
    rwa [he] at this

/-- The lower unipotent `(1 0; 1 1)`. -/
abbrev lowerUnipotent : GL (Fin 2) k :=
  mkOfDetNeZero !![1, 0; 1, 1] (by simp [Matrix.det_fin_two_of])

omit [MeasurableSpace (GL (Fin 2) k)] in
/-- Non-membership: `(1 0; 1 1) ∉ H_v` (`v(ϖ) = exp(-1)`): it does not normalise the Iwahori
subgroup, since it conjugates `(1 1; 0 1)` to `(0 1; -1 2)`, whose lower-left entry is a unit.
Catalogue: nt-con-the-compact-mod-centre-group-hv-and-the-character-v. -/
theorem lowerUnipotent_notMem_iwahoriNormalizer
    (hϖ : Valued.v (ϖ : k) = WithZero.exp (-1)) :
    (lowerUnipotent : GL (Fin 2) k) ∉ iwahoriNormalizer ϖ := by
  intro hu
  have hN := Subgroup.mem_normalizer_iff.1 (iwahoriNormalizer_le_normalizer ϖ hϖ hu)
  set n : GL (Fin 2) k := mkOfDetNeZero !![1, 1; 0, 1] (by simp [Matrix.det_fin_two_of])
  have hninv : n⁻¹ = mkOfDetNeZero !![1, -1; 0, 1] (by simp [Matrix.det_fin_two_of]) :=
    inv_eq_of_mul_eq_one_right (Matrix.GeneralLinearGroup.ext fun i j => by
      fin_cases i <;> fin_cases j <;> simp [n, Matrix.mul_apply, Fin.sum_univ_two])
  have huinv : (lowerUnipotent : GL (Fin 2) k)⁻¹ =
      mkOfDetNeZero !![1, 0; -1, 1] (by simp [Matrix.det_fin_two_of]) :=
    inv_eq_of_mul_eq_one_right (Matrix.GeneralLinearGroup.ext fun i j => by
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  have hn : n ∈ iwahoriSubgroup := by
    refine ⟨⟨fun i j => ?_, by simp [n]⟩, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [n]
    rw [hninv]
    refine ⟨fun i j => ?_, by simp⟩
    fin_cases i <;> fin_cases j <;> simp
  have h := ((hN n).1 hn).1.2
  rw [huinv] at h
  simp [n, Matrix.mul_apply, Fin.sum_univ_two] at h

/-- `ζ''_v` vanishes off `H_v`: `ζ''_v((1 0; 1 1)) = 0` (`v(ϖ) = exp(-1)`).
Catalogue: nt-con-the-function-v-supported-on-hv-and-v-v-v. -/
theorem iwahoriNormalizerIndicator_lowerUnipotent
    (hϖ : Valued.v (ϖ : k) = WithZero.exp (-1)) (χ : kˣ →* ℂˣ) :
    iwahoriNormalizerIndicator μv ϖ χ lowerUnipotent = 0 :=
  Set.indicator_of_notMem (lowerUnipotent_notMem_iwahoriNormalizer ϖ hϖ) _

omit [MeasurableSpace (GL (Fin 2) k)] in
/-- Degenerate case: for the zero measure, `ζ''_v = 0`.
Catalogue: nt-con-the-function-v-supported-on-hv-and-v-v-v. -/
theorem iwahoriNormalizerIndicator_zero_measure [MeasurableSpace (GL (Fin 2) k)]
    (χ : kˣ →* ℂˣ) : iwahoriNormalizerIndicator 0 ϖ χ = 0 := by
  funext g
  simp [iwahoriNormalizerIndicator]

omit [MeasurableSpace (GL (Fin 2) k)] in
/-- An element whose determinant has valuation `exp(-1)` is not in `Z_v K_v`. -/
theorem notMem_scalar_mul_integer (g : GL (Fin 2) k)
    (hg : Valued.v ((det g : kˣ) : k) = WithZero.exp (-1)) :
    g ∉ Set.range (scalar (Fin 2) : kˣ →* GL (Fin 2) k) *
      ((map (n := Fin 2) (Valued.integer k).subtype).range : Set (GL (Fin 2) k)) := by
  rintro ⟨_, ⟨a, rfl⟩, _, ⟨m, rfl⟩, hgm⟩
  have hd := congrArg (fun x => ((det x : kˣ) : k)) hgm
  have hm : Valued.v (((det m : (Valued.integer k)ˣ) : Valued.integer k) : k) = 1 :=
    (Valuation.integer.integers _).one_of_isUnit (Units.isUnit (det m))
  simp only [map_mul, Units.val_mul, det_scalar, Fintype.card_fin,
    Matrix.GeneralLinearGroup.map_det, Units.coe_map, MonoidHom.coe_coe, Subring.coe_subtype] at hd
  have hv := congrArg Valued.v hd
  obtain ⟨n, hn⟩ : ∃ n : ℤ, Valued.v (a : k) = WithZero.exp n :=
    ⟨_, (WithZero.exp_log (by simp)).symm⟩
  rw [map_mul, hm, mul_one, hg, Units.val_pow_eq_pow_val, map_pow, hn, ← WithZero.exp_nsmul,
    WithZero.exp_inj] at hv
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hv
  omega

/-- `ζ'_v(diag(ϖ, 1)) = 0` for `v(ϖ) = exp(-1)`: an odd determinant valuation is not in `Z_v K_v`.
Catalogue: nt-con-the-function-v-supported-on-zvkv. -/
theorem sphericalIndicator_diag (hϖ : Valued.v (ϖ : k) = WithZero.exp (-1)) (χ : kˣ →* ℂˣ) :
    sphericalIndicator μv χ (mkOfDetNeZero !![(ϖ : k), 0; 0, 1]
      (by simp [Matrix.det_fin_two_of])) = 0 := by
  refine Set.indicator_of_notMem (notMem_scalar_mul_integer _ ?_) _
  have hdet : det (mkOfDetNeZero !![(ϖ : k), 0; 0, 1] (by simp [Matrix.det_fin_two_of])) = ϖ :=
    Units.ext (by simp [Matrix.det_fin_two])
  rw [hdet, hϖ]

omit [MeasurableSpace (GL (Fin 2) k)] in
/-- Degenerate case: for the zero measure, `ζ'_v = 0`.
Catalogue: nt-con-the-function-v-supported-on-zvkv. -/
theorem sphericalIndicator_zero_measure [MeasurableSpace (GL (Fin 2) k)] (χ : kˣ →* ℂˣ) :
    sphericalIndicator 0 χ = 0 := by
  funext g
  simp [sphericalIndicator]

/-- `ζ_v((0 1; ϖ 0)) = μ(Z\H)⁻¹ (-χ_v(-ϖ))⁻¹`: `ζ'_v` vanishes there (odd determinant valuation)
and the sign of `ω_v` is seen.
Catalogue: nt-con-the-function-v-a-pseudo-coefficient-for-the-one-dimensional. -/
theorem specialPseudoCoefficient_weyl (hϖ : Valued.v (ϖ : k) = WithZero.exp (-1))
    (χ : kˣ →* ℂˣ) :
    specialPseudoCoefficient μv ϖ χ (weylElt ϖ) =
      ((μv.real (Quotient.mk _ '' (iwahoriNormalizer ϖ : Set (GL (Fin 2) k))))⁻¹ : ℂ) *
        (((-χ (-ϖ))⁻¹ : ℂˣ) : ℂ) := by
  have hdet : det (weylElt ϖ) = -ϖ := Units.ext (by simp [Matrix.det_fin_two])
  have hs : sphericalIndicator μv χ (weylElt ϖ) = 0 := by
    refine Set.indicator_of_notMem (notMem_scalar_mul_integer _ ?_) _
    rw [hdet, Units.val_neg, Valuation.map_neg, hϖ]
  rw [specialPseudoCoefficient, Pi.sub_apply, hs, sub_zero]
  exact iwahoriNormalizerIndicator_weyl μv ϖ hϖ χ

omit [MeasurableSpace (GL (Fin 2) k)] in
/-- Degenerate case: for the zero measure, `ζ_v = 0`.
Catalogue: nt-con-the-function-v-a-pseudo-coefficient-for-the-one-dimensional. -/
theorem specialPseudoCoefficient_zero_measure [MeasurableSpace (GL (Fin 2) k)] (χ : kˣ →* ℂˣ) :
    specialPseudoCoefficient 0 ϖ χ = 0 := by
  rw [specialPseudoCoefficient, iwahoriNormalizerIndicator_zero_measure,
    sphericalIndicator_zero_measure, sub_zero]

/-- `ζ_v(1) = μ(Z\H)⁻¹ - μ(Z\ZK)⁻¹`: `ζ_v = ζ''_v - ζ'_v`, in that order.
Catalogue: nt-con-the-function-v-a-pseudo-coefficient-for-the-one-dimensional. -/
theorem specialPseudoCoefficient_one (ϖ : kˣ) (χ : kˣ →* ℂˣ) :
    specialPseudoCoefficient μv ϖ χ 1 =
      ((μv.real (Quotient.mk _ '' (iwahoriNormalizer ϖ : Set (GL (Fin 2) k))))⁻¹ : ℂ) -
      ((μv.real (Quotient.mk _ '' (map (n := Fin 2) (Valued.integer k).subtype).range))⁻¹ : ℂ) := by
  have h := sphericalIndicator_scalar μv χ 1
  simp only [map_one] at h
  rw [specialPseudoCoefficient, Pi.sub_apply, iwahoriNormalizerIndicator_one, h]
  simp

/-- `ζ_v(a·1) = χ_v(a)⁻² ζ_v(1)`: property (i), `ζ_v(ag) = η_v⁻¹(a) ζ_v(g)` with `η_v = χ_v²`,
at `g = 1`.
Catalogue: nt-con-the-function-v-a-pseudo-coefficient-for-the-one-dimensional. -/
theorem specialPseudoCoefficient_scalar (ϖ : kˣ) (χ : kˣ →* ℂˣ) (a : kˣ) :
    specialPseudoCoefficient μv ϖ χ (scalar (Fin 2) a) =
      (((χ a ^ 2)⁻¹ : ℂˣ) : ℂ) * specialPseudoCoefficient μv ϖ χ 1 := by
  have hH : scalar (Fin 2) a ∈ iwahoriNormalizer ϖ :=
    Subgroup.subset_closure (Or.inl (Or.inl ⟨a, rfl⟩))
  have hs : ∀ m : ℤ, ((-1 : ℂˣ) ^ m) ^ 2 = 1 := fun m => by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    simp
  have hω : unramifiedSignTwist χ (a ^ 2) = χ a ^ 2 := by
    rw [map_pow, unramifiedSignTwist, MonoidHom.mul_apply, mul_pow]
    simp only [MonoidHom.comp_apply, zpowersHom_apply, hs, one_mul]
  rw [specialPseudoCoefficient_one, specialPseudoCoefficient, Pi.sub_apply,
    sphericalIndicator_scalar, iwahoriNormalizerIndicator, Set.indicator_of_mem hH, det_scalar,
    Fintype.card_fin, hω]
  ring

end Local

end AutomorphicForm
