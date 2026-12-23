/-
Sequences of irreducible tuples of matrices of `SU(2)` that tend to a diagonal one, rescaled.
-/
import Canon.Lemmas.Walker.Stability.Pairs
import Canon.Lemmas.Walker.WallCrossing.Normalise

/-!
# Rescaling near a diagonal tuple

Let irreducible tuples `x n` of matrices of `SU(2)` tend to a diagonal tuple `x₀`, with a member
`x₀ i₀` that is not central.  After conjugation the members `x n i₀` are diagonal, and the upper
right entries of the others, divided by their size, converge along a subsequence.  Under a smooth
map that commutes with conjugation the off-diagonal parts of the values converge to those of the
derivative.

## Main results

* `ComparisonTheorems.Walker.exists_offDiagonal_limit`: the limit exists.
* `ComparisonTheorems.Walker.tendsto_sub_conjAll_diagI`: the rescaled difference of the values of a smooth
  function at a tuple and at its conjugate by `diag (i, -i)` tends to the derivative.
* `ComparisonTheorems.Walker.exists_velocity_limit`: the same for representations of a free group.
-/

open Matrix Topology Filter Set SU2Rep
open scoped ContDiff ComplexConjugate

noncomputable section

namespace ComparisonTheorems.Walker

variable {ι : Type*}

/-- Conjugation of tuples is continuous. -/
theorem continuous_conjAll : Continuous
    fun p : specialUnitaryGroup (Fin 2) ℂ × (ι → specialUnitaryGroup (Fin 2) ℂ) =>
      conjAll p.1 p.2 := by
  refine continuous_pi fun i => ?_
  have h1 : Continuous fun p : specialUnitaryGroup (Fin 2) ℂ ×
      (ι → specialUnitaryGroup (Fin 2) ℂ) => p.2 i := (continuous_apply i).comp continuous_snd
  have h2 : Continuous fun p : specialUnitaryGroup (Fin 2) ℂ ×
      (ι → specialUnitaryGroup (Fin 2) ℂ) => p.1⁻¹ := continuous_inv_su2.comp continuous_fst
  exact (continuous_fst.mul h1).mul h2

variable [Fintype ι] {x₀ : ι → specialUnitaryGroup (Fin 2) ℂ} {i₀ : ι}
  {x : ℕ → ι → specialUnitaryGroup (Fin 2) ℂ}

omit [Fintype ι] in
/-- Conjugation keeps a tuple irreducible. -/
theorem isIrreducible_lift_conjAll {y : ι → specialUnitaryGroup (Fin 2) ℂ}
    (hy : SU2Rep.IsIrreducible (FreeGroup.lift y)) (k : specialUnitaryGroup (Fin 2) ℂ) :
    SU2Rep.IsIrreducible (FreeGroup.lift (conjAll k y)) := by
  rw [isIrreducible_lift_iff] at hy ⊢
  intro h hh
  have h1 : conjAll (k⁻¹ * h * k) y = y := by
    rw [conjAll_mul, conjAll_mul, hh, ← conjAll_mul, inv_mul_cancel, conjAll_one]
  have h2 : h.1 = k.1 * (k⁻¹ * h * k).1 * k⁻¹.1 := by
    rw [← Submonoid.coe_mul, ← Submonoid.coe_mul]
    congr 1
    group
  have h3 : k.1 * k⁻¹.1 = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
  rcases hy _ h1 with h4 | h4
  · exact Or.inl (by rw [h2, h4, mul_one, h3])
  · exact Or.inr (by rw [h2, h4, mul_neg, mul_one, neg_mul, h3])

omit [Fintype ι] in
/-- The entries of a tuple conjugated by `diag (i, -i)`. -/
theorem conjAll_diagI_apply (y : ι → specialUnitaryGroup (Fin 2) ℂ) (i : ι) :
    (conjAll diagI y i).1 = !![(y i).1 0 0, -(y i).1 0 1; -(y i).1 1 0, (y i).1 1 1] := by
  rw [conjAll_apply, Submonoid.coe_mul, Submonoid.coe_mul, coe_diagI, coe_inv_diagI]
  ext p q
  have h : Complex.I * Complex.I = -1 := Complex.I_mul_I
  fin_cases p <;> fin_cases q <;> simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> simp
  · linear_combination -(y i).1 0 0 * h
  · linear_combination (y i).1 0 1 * h
  · linear_combination (y i).1 1 0 * h
  · linear_combination -(y i).1 1 1 * h

omit [Fintype ι] in
/-- A tuple of diagonal matrices is not irreducible. -/
theorem exists_apply_ne_zero_of_isIrreducible {y : ι → specialUnitaryGroup (Fin 2) ℂ}
    (hy : SU2Rep.IsIrreducible (FreeGroup.lift y)) : (fun i => (y i).1 0 1) ≠ 0 := by
  intro h
  rw [isIrreducible_lift_iff] at hy
  have h1 : conjAll diagI y = y := funext fun i => by
    have h2 : (y i).1 0 1 = 0 := congrFun h i
    refine su2_ext ?_ ?_
    · simp [conjAll_diagI_apply]
    · simp [conjAll_diagI_apply, h2]
  rcases hy diagI h1 with h2 | h2
  all_goals
    have h3 := congrArg Complex.im (congrFun (congrFun h2 0) 0)
    simp [coe_diagI] at h3

/-- **The normal form near a diagonal tuple.**  Let irreducible tuples `x n` tend to a diagonal
tuple `x₀`, with a member `x₀ i₀` that is not central.  Along a subsequence they are conjugate, by
elements that tend to `1`, to tuples whose members at `i₀` are diagonal and whose upper right
entries, divided by positive numbers that tend to `0`, converge to a vector that is not zero. -/
theorem exists_offDiagonal_limit (hx₀ : ∀ i, (x₀ i).1 0 1 = 0) (hi₀ : ((x₀ i₀).1 0 0).im ≠ 0)
    (hx : Tendsto x atTop (𝓝 x₀)) (hirr : ∀ n, SU2Rep.IsIrreducible (FreeGroup.lift (x n))) :
    ∃ (φ : ℕ → ℕ) (k : ℕ → specialUnitaryGroup (Fin 2) ℂ) (s : ℕ → ℝ) (v : ι → ℂ),
      StrictMono φ ∧ Tendsto k atTop (𝓝 1) ∧ (∀ n, 0 < s n) ∧ Tendsto s atTop (𝓝 0) ∧ v ≠ 0 ∧
        (∀ n, (conjAll (k n) (x (φ n)) i₀).1 0 1 = 0) ∧
        ∀ i, Tendsto (fun n => (conjAll (k n) (x (φ n)) i).1 0 1 / s n) atTop (𝓝 (v i)) := by
  have := compactSpace_su2
  have := secondCountableTopology_su2
  -- conjugate the members at `i₀` to diagonal matrices
  choose g hg using fun n => exists_conj_eq_su2Diag (x n i₀)
  have hg0 : ∀ n, (g n * x n i₀ * (g n)⁻¹).1 0 1 = 0 := fun n => by
    rw [hg]
    simp [su2Diag, su2Mk]
  obtain ⟨k, -, φ, hφ, hk⟩ := (isCompact_univ :
    IsCompact (univ : Set (specialUnitaryGroup (Fin 2) ℂ))).tendsto_subseq (x := g)
      fun n => mem_univ _
  have hent : ∀ p q : Fin 2, Continuous fun A : specialUnitaryGroup (Fin 2) ℂ => A.1 p q :=
    fun p q => continuous_subtype_val.matrix_elem p q
  have hk0 : (k * x₀ i₀ * k⁻¹).1 0 1 = 0 := by
    have h1 : Tendsto (fun n => (conjAll (g (φ n)) (x (φ n)) i₀).1 0 1) atTop
        (𝓝 ((conjAll k x₀ i₀).1 0 1)) :=
      ((hent 0 1).tendsto _).comp (((continuous_apply i₀).tendsto _).comp
        ((continuous_conjAll.tendsto (k, x₀)).comp (hk.prodMk_nhds (hx.comp hφ.tendsto_atTop))))
    have h2 : (fun n => (conjAll (g (φ n)) (x (φ n)) i₀).1 0 1) = fun _ => 0 :=
      funext fun n => hg0 (φ n)
    rw [h2] at h1
    exact (tendsto_nhds_unique h1 tendsto_const_nhds)
  -- correct the conjugation, so that it tends to `1`
  have hl : Tendsto (fun n => k⁻¹ * g (φ n)) atTop (𝓝 1) := by
    have h := hk.const_mul k⁻¹
    rwa [inv_mul_cancel] at h
  set y : ℕ → ι → specialUnitaryGroup (Fin 2) ℂ := fun n => conjAll (k⁻¹ * g (φ n)) (x (φ n))
  have hy : Tendsto y atTop (𝓝 x₀) := by
    have h := (continuous_conjAll.tendsto (1, x₀)).comp (hl.prodMk_nhds (hx.comp hφ.tendsto_atTop))
    rwa [conjAll_one] at h
  have hy0 : ∀ n, (y n i₀).1 0 1 = 0 := fun n => by
    have h := inv_mul_mul_apply_eq_zero (hx₀ i₀) hi₀ hk0 (hg0 (φ n))
    have h1 : k⁻¹ * (g (φ n) * x (φ n) i₀ * (g (φ n))⁻¹) * k = y n i₀ := by
      simp only [y, conjAll]
      group
    rwa [h1] at h
  -- the upper right entries
  let u : ℕ → ι → ℂ := fun n i => (y n i).1 0 1
  have hu : Tendsto u atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    have h := ((hent 0 1).tendsto _).comp (((continuous_apply i).tendsto x₀).comp hy)
    rwa [hx₀] at h
  have hu0 : ∀ n, u n ≠ 0 := fun n => exists_apply_ne_zero_of_isIrreducible
    (isIrreducible_lift_conjAll (hirr _) _)
  obtain ⟨v, hv, ψ, hψ, hvψ⟩ := (isCompact_sphere (0 : ι → ℂ) 1).tendsto_subseq
    (x := fun n => ((‖u n‖⁻¹ : ℝ) : ℂ) • u n) fun n => by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hu0 n))]
  refine ⟨φ ∘ ψ, fun n => k⁻¹ * g (φ (ψ n)), fun n => ‖u (ψ n)‖, v, hφ.comp hψ,
    hl.comp hψ.tendsto_atTop, fun n => norm_pos_iff.2 (hu0 _), ?_, fun h => ?_, fun n => hy0 (ψ n),
    fun i => ?_⟩
  · have h := hu.norm.comp hψ.tendsto_atTop
    rwa [norm_zero] at h
  · rw [h] at hv
    simp at hv
  · have h := ((continuous_apply i).tendsto v).comp hvψ
    refine h.congr fun n => ?_
    simp [u, y, div_eq_inv_mul]

/-! ### Rescaled differences -/

/-- Rescaled differences of the values of a strictly differentiable function tend to the
derivative. -/
theorem tendsto_smul_sub_of_hasStrictFDerivAt {E F α : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {e : E}
    (hf : HasStrictFDerivAt f f' e) {l : Filter α} {p q : α → E} {c : α → ℝ} {w : E}
    (hp : Tendsto p l (𝓝 e)) (hq : Tendsto q l (𝓝 e))
    (hw : Tendsto (fun n => c n • (p n - q n)) l (𝓝 w)) :
    Tendsto (fun n => c n • (f (p n) - f (q n))) l (𝓝 (f' w)) := by
  have h1 := (Asymptotics.isBigO_refl c l).smul_isLittleO
    (hf.isLittleO.comp_tendsto (hp.prodMk_nhds hq))
  have h2 := h1.trans_isBigO (hw.isBigO_one ℝ)
  have h3 := (Asymptotics.isLittleO_one_iff ℝ).1 h2
  have h4 := h3.add ((f'.continuous.tendsto w).comp hw)
  rw [zero_add] at h4
  refine h4.congr fun n => ?_
  simp only [Function.comp_apply, map_smul, ← smul_add]
  congr 1
  abel

/-- The off-diagonal matrices of `su(2)` with given upper right entries. -/
def offDiagonal (v : ι → ℂ) : ι → Fin 2 → Fin 2 → ℂ :=
  fun i p q => !![0, v i; -conj (v i), 0] p q

omit [Fintype ι] in
/-- Tuples that differ by conjugation with `diag (i, -i)` differ in the off-diagonal entries. -/
theorem entries_sub_entries_conjAll_diagI (y : ι → specialUnitaryGroup (Fin 2) ℂ) :
    entries y - entries (conjAll diagI y) = (2 : ℝ) • offDiagonal fun i => (y i).1 0 1 := by
  funext i p q
  obtain ⟨-, h, -⟩ := (mem_specialUnitaryGroup_fin_two_iff (y i).1).1 (y i).2
  simp only [entries, conjAll_diagI_apply, offDiagonal, Pi.sub_apply, Pi.smul_apply]
  fin_cases p <;> fin_cases q <;> simp [h, two_mul, sub_eq_add_neg]

/-- The values of a smooth function at tuples that tend to a diagonal one, minus those at their
conjugates by `diag (i, -i)`, divided by twice the size of the off-diagonal entries, tend to the
derivative. -/
theorem tendsto_sub_conjAll_diagI {T V : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {F : T × (ι → Fin 2 → Fin 2 → ℂ) → V}
    (hF : ContDiff ℝ 1 F) {t : ℕ → T} {t₀ : T} (ht : Tendsto t atTop (𝓝 t₀))
    (hx₀ : ∀ i, (x₀ i).1 0 1 = 0) (hx : Tendsto x atTop (𝓝 x₀)) {s : ℕ → ℝ} {v : ι → ℂ}
    (hv : ∀ i, Tendsto (fun n => (x n i).1 0 1 / s n) atTop (𝓝 (v i))) :
    Tendsto (fun n => (2 * s n)⁻¹ • (F (t n, entries (x n)) -
      F (t n, entries (conjAll diagI (x n))))) atTop
      (𝓝 (fderiv ℝ F (t₀, entries x₀) (0, offDiagonal v))) := by
  have hfix : conjAll diagI x₀ = x₀ := funext fun i =>
    su2_ext (by simp [conjAll_diagI_apply]) (by simp [conjAll_diagI_apply, hx₀])
  have h1 : Tendsto (fun n => (t n, entries (x n))) atTop (𝓝 (t₀, entries x₀)) :=
    ht.prodMk_nhds ((continuous_entries.tendsto _).comp hx)
  have h2 : Tendsto (fun n => (t n, entries (conjAll diagI (x n)))) atTop (𝓝 (t₀, entries x₀)) := by
    have h := (continuous_conjAll.tendsto (diagI, x₀)).comp (tendsto_const_nhds.prodMk_nhds hx)
    rw [hfix] at h
    exact ht.prodMk_nhds ((continuous_entries.tendsto _).comp h)
  refine tendsto_smul_sub_of_hasStrictFDerivAt
    (hF.contDiffAt.hasStrictFDerivAt one_ne_zero) h1 h2 ?_
  simp only [Prod.mk_sub_mk, sub_self, entries_sub_entries_conjAll_diagI, Prod.smul_mk, smul_zero]
  refine tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun p =>
    tendsto_pi_nhds.2 fun q => ?_)
  have h3 : ∀ n, (2 * s n)⁻¹ * 2 = (s n)⁻¹ := fun n => by
    rw [mul_inv, mul_comm (2 : ℝ)⁻¹, inv_mul_cancel_right₀ two_ne_zero]
  simp only [smul_smul, h3, Pi.smul_apply, offDiagonal]
  have h4 : ∀ n (z : ℂ), (s n)⁻¹ • z = z / s n := fun n z => by
    rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  fin_cases p <;> fin_cases q
  · simp
  · simpa [h4] using hv i
  · have h5 := ((Complex.continuous_conj.tendsto _).comp (hv i)).neg
    refine h5.congr fun n => ?_
    simp [h4, neg_div]
  · simp

/-! ### Representations of a free group -/

omit [Fintype ι] in
/-- The coordinates of the direction in which the entries of a diagonal tuple move with the velocity
`offDiagonal v`. -/
theorem exists_entryVelocity_eq_offDiagonal (hx₀ : ∀ i, (x₀ i).1 0 1 = 0) (v : ι → ℂ) :
    ∃ z : ι × Fin 3 → ℝ, entryVelocity x₀ z = offDiagonal v ∧
      ∀ i, su2Family ι z i 0 1 = v i * (x₀ i).1 0 0 := by
  let z : ι × Fin 3 → ℝ := fun r =>
    ![0, (v r.1 * (x₀ r.1).1 0 0).re, (v r.1 * (x₀ r.1).1 0 0).im] r.2
  have hz : ∀ i, su2Family ι z i = !![0, v i * (x₀ i).1 0 0; -conj (v i * (x₀ i).1 0 0), 0] :=
    fun i => by
      ext p q
      fin_cases p <;> fin_cases q <;>
        simp [su2Family_apply, su2Mat, z, Complex.ext_iff]
      ring
  refine ⟨z, funext fun i => funext fun p => funext fun q => ?_, fun i => by simp [hz]⟩
  obtain ⟨h1, h2, h3⟩ := (mem_specialUnitaryGroup_fin_two_iff (x₀ i).1).1 (x₀ i).2
  have h4 : (x₀ i).1 0 0 * conj ((x₀ i).1 0 0) = 1 := by
    rw [Complex.mul_conj, ← h3, hx₀]
    simp
  rw [entryVelocity, hz, offDiagonal, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases p <;> fin_cases q
  · simp [h2, hx₀]
  · simp [h1]
    linear_combination v i * h4
  · simp
    linear_combination conj (v i) * h4
  · simp [hx₀]

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {Γ G : Type*} [Group Γ] [Group G]

attribute [local instance] homTopology

/-- **Limits of off-diagonal parts are velocities.**  Let `f` be a smooth family of maps of
representations of a free group `G` that commute with conjugation, and let irreducible
representations `σ n` of `G` tend to a diagonal one, which is not central at the generator `b i₀`.
Along a subsequence they are conjugate to representations for which the upper right entries of the
values of `f t`, divided by positive numbers that tend to `0`, converge to those of the derivative
of `f t` along a curve `τ`.  The velocity of this curve is not one of conjugation. -/
theorem exists_velocity_limit (b : FreeGroupBasis ι G)
    {f : T → (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G)
      (F : T × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ t σ, F (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (f t σ γ).1 p q)
    (hfc : ∀ t g σ, f t (SU2Rep.conj g σ) = SU2Rep.conj g (f t σ)) (t : T)
    {σ : ℕ → G →* specialUnitaryGroup (Fin 2) ℂ} {σ₀ : G →* specialUnitaryGroup (Fin 2) ℂ}
    (hσ : Tendsto σ atTop (𝓝 σ₀)) (hσ₀ : ∀ a, (σ₀ a).1 0 1 = 0)
    (hi₀ : ((σ₀ (b i₀)).1 0 0).im ≠ 0) (hirr : ∀ n, SU2Rep.IsIrreducible (σ n)) :
    ∃ (φ : ℕ → ℕ) (k : ℕ → specialUnitaryGroup (Fin 2) ℂ) (s : ℕ → ℝ)
      (τ : ℝ → G →* specialUnitaryGroup (Fin 2) ℂ) (Y : G → Matrix (Fin 2) (Fin 2) ℂ)
      (X : Γ → Matrix (Fin 2) (Fin 2) ℂ), StrictMono φ ∧ Tendsto k atTop (𝓝 1) ∧ (∀ n, 0 < s n) ∧
        Tendsto s atTop (𝓝 0) ∧ τ 0 = σ₀ ∧ HasVelocity τ Y ∧ HasVelocity (fun r => f t (τ r)) X ∧
        Y (b i₀) 0 1 = 0 ∧ (∃ i, Y (b i) 0 1 ≠ 0) ∧
        ∀ γ, Tendsto (fun n => (f t (SU2Rep.conj (k n) (σ (φ n))) γ).1 0 1 / s n) atTop
          (𝓝 ((X γ * (f t σ₀ γ).1) 0 1)) := by
  set x₀ : ι → specialUnitaryGroup (Fin 2) ℂ := fun i => σ₀ (b i) with hx₀
  have hx : Tendsto (fun n i => σ n (b i)) atTop (𝓝 x₀) :=
    tendsto_pi_nhds.2 fun i => ((continuous_hom_apply (b i)).tendsto σ₀).comp hσ
  obtain ⟨φ, k, s, v, hφ, hk, hs, hs0, hv, hki, hvi⟩ := exists_offDiagonal_limit (i₀ := i₀)
    (fun i => hσ₀ (b i)) hi₀ hx fun n => isIrreducible_lift_iff.2 fun g hg =>
      (isIrreducible_iff_forall_conj (σ n)).1 (hirr n) g fun γ =>
        DFunLike.congr_fun (b.ext_hom (SU2Rep.conj g (σ n)) (σ n) fun i => congrFun hg i) γ
  obtain ⟨z, hz, hzi⟩ := exists_entryVelocity_eq_offDiagonal (fun i => hσ₀ (b i)) v
  -- the curve with this velocity
  let τ : ℝ → G →* specialUnitaryGroup (Fin 2) ℂ := fun r => b.lift (genFamily x₀ (r • z))
  have hτb : ∀ r i, τ r (b i) = genFamily x₀ (r • z) i := fun r i => by simp [τ]
  have hτ0 : τ 0 = σ₀ := b.ext_hom _ _ fun i => by simp [hτb, genFamily_zero, x₀]
  have hd : HasDerivAt (fun r => entries fun i => τ r (b i)) (offDiagonal v) 0 := by
    simp only [hτb, ← hz]
    exact hasDerivAt_entryFamily x₀ z
  choose D₁ hD₁ using fun γ => exists_hasDerivAt_of_generators (surjective_lift_basis b)
    (e := entries fun i => τ 0 (b i)) (d := offDiagonal v) γ
  choose F hF hFf using fun γ : Γ => exists_contDiff_entries (surjective_lift_basis b)
    (fun _ : Unit => γ) hf
  let D₂ : Γ → Matrix (Fin 2) (Fin 2) ℂ := fun γ =>
    of (fderiv ℝ (F γ) (t, entries x₀) (0, offDiagonal v) ())
  have hD₂ : ∀ γ p q, HasDerivAt (fun r => (f t (τ r) γ).1 p q) (D₂ γ p q) 0 := fun γ p q => by
    have h1 := ((hF γ).differentiable (by simp) (t, entries fun i => τ 0 (b i))).hasFDerivAt
    have h2 := h1.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) t).prodMk hd)
    rw [hτ0] at h2
    refine (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_pi.1 h2 ()) p) q).congr_of_eventuallyEq
      (Eventually.of_forall fun r => ?_)
    exact (congrFun (congrFun (congrFun (hFf γ t (τ r)) ()) p) q).symm
  have hY : ∀ i, D₁ (b i) * (τ 0 (b i))⁻¹.1 = su2Family ι z i := fun i => by
    have h1 : D₁ (b i) = su2Family ι z i * (x₀ i).1 := Matrix.ext fun p q =>
      (hD₁ (b i) τ rfl hd p q).unique (by
        have h := hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_pi.1 hd i) p) q
        rw [← hz] at h
        exact h)
    have h2 : (x₀ i).1 * (x₀ i)⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel (x₀ i))
    rw [h1, hτ0, mul_assoc]
    exact (congrArg (su2Family ι z i * ·) h2).trans (mul_one _)
  refine ⟨φ, k, s, τ, fun γ => D₁ γ * (τ 0 γ)⁻¹.1, fun γ => D₂ γ * (f t (τ 0) γ)⁻¹.1, hφ, hk, hs,
    hs0, hτ0, hasVelocity_of_hasDerivAt fun γ => hD₁ γ τ rfl hd, hasVelocity_of_hasDerivAt hD₂,
    ?_, ?_, fun γ => ?_⟩
  · have h1 := hvi i₀
    simp only [hki, zero_div] at h1
    change (D₁ (b i₀) * (τ 0 (b i₀))⁻¹.1) 0 1 = 0
    rw [hY, hzi, tendsto_nhds_unique h1 tendsto_const_nhds, zero_mul]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    refine ⟨i, ?_⟩
    change (D₁ (b i) * (τ 0 (b i))⁻¹.1) 0 1 ≠ 0
    rw [hY, hzi]
    refine mul_ne_zero hi fun h1 => ?_
    obtain ⟨-, -, h2⟩ := (mem_specialUnitaryGroup_fin_two_iff (x₀ i).1).1 (x₀ i).2
    rw [h1, hσ₀] at h2
    simp at h2
  · have h1 : Tendsto (fun n => conjAll (k n) fun i => σ (φ n) (b i)) atTop (𝓝 x₀) := by
      have h := (continuous_conjAll.tendsto (1, x₀)).comp
        (hk.prodMk_nhds (hx.comp hφ.tendsto_atTop))
      rwa [conjAll_one] at h
    have h2 := tendsto_sub_conjAll_diagI ((hF γ).of_le (by simp)) (tendsto_const_nhds (x := t))
      (fun i => hσ₀ (b i)) h1 hvi
    have h3 := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h2 ()) 0) 1
    have h4 : (f t (τ 0) γ)⁻¹.1 * (f t σ₀ γ).1 = 1 := by rw [hτ0, coe_inv_mul_self]
    change Tendsto _ _ (𝓝 ((D₂ γ * (f t (τ 0) γ)⁻¹.1 * (f t σ₀ γ).1) 0 1))
    rw [mul_assoc, h4, mul_one]
    refine h3.congr fun n => ?_
    set ρ := SU2Rep.conj (k n) (σ (φ n))
    have h5 : F γ (t, entries (conjAll (k n) fun i => σ (φ n) (b i))) =
        entries fun _ => f t ρ γ := hFf γ t ρ
    have h6 : F γ (t, entries (conjAll diagI (conjAll (k n) fun i => σ (φ n) (b i)))) =
        entries fun _ => f t (SU2Rep.conj diagI ρ) γ := hFf γ t (SU2Rep.conj diagI ρ)
    have h7 : (f t (SU2Rep.conj diagI ρ) γ).1 0 1 = -(f t ρ γ).1 0 1 := by
      rw [hfc]
      have h := congrFun (congrFun (conjAll_diagI_apply (fun _ : Unit => f t ρ γ) ()) 0) 1
      exact h.trans (by simp)
    simp only [h5, h6, Pi.smul_apply, Pi.sub_apply, entries, h7]
    rw [sub_neg_eq_add, ← two_mul, Complex.real_smul]
    push_cast
    field_simp

end ComparisonTheorems.Walker
