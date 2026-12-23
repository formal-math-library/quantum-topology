/-
Irreducible representations of a moved handlebody stay away from the corner of the sweep.
-/
import Canon.Lemmas.Walker.Passage.Compact
import Canon.Lemmas.Walker.Stability.BlowUp
import Canon.Lemmas.Walker.Sweep.CentralCorner
import Canon.Lemmas.Walker.Sweep.Moebius

/-!
# The corner of the sweep

Let `Γ` be the group of a Heegaard surface, `j : Γ → G` the surjection to the group of a handlebody
and `Φ` a stratified isotopy.  The sweep of the other handlebody goes through pairs of commuting
matrices on one handle, the elements `slide (-t) A` and `(slide t' A)⁻¹` with `0 ≤ t, t' ≤ 1`, while
the other handles keep `b k = 1`.  The corner of these pairs is `(-1, 1)`.

The moved representations of the handlebody that satisfy these conditions and are irreducible stay
away from the corner: otherwise some of them converge to a representation `σ₀` in the corner.  It is
not irreducible by general position, and not central by the implicit function theorem.  Near another
abelian representation the upper right entries of the matrices, divided by their size, converge to a
normal vector in a closed quadrant, which general position excludes as well.

## Main results

* `ComparisonTheorems.Walker.Sweep.not_tendsto_corner`: the abelian representations that are not central.
* `ComparisonTheorems.Walker.Sweep.exists_corner_bound`: the distance from the corner.
-/

open Filter Function Matrix Set SU2Rep Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

/-- A stratified isotopy of the representations of `Γ`, applied to those that come from a group `G`,
is smooth. -/
theorem IsStratifiedIsotopy.smooth_comp {Γ G : Type*} [Group Γ] [Group G]
    {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)} (hΦ : IsStratifiedIsotopy Φ)
    (j : Γ →* G) (γ : Γ) : ∃ (k : ℕ) (δ : Fin k → G)
      (F : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ F ∧
        ∀ (t : ℝ) (σ : G →* specialUnitaryGroup (Fin 2) ℂ),
          F (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (Φ t (σ.comp j) γ).1 p q := by
  obtain ⟨k, δ, F, hF, h⟩ := hΦ.smooth γ
  exact ⟨k, j ∘ δ, F, hF, fun t σ => h t (σ.comp j)⟩

namespace Sweep

variable {ι Γ G : Type*} [Fintype ι] [Group Γ] [Group G]

/-- The upper right entry of `slide t A` is a non-negative multiple of that of `A`. -/
theorem exists_slide_apply {t : ℝ} (ht : |t| ≤ 1) (A : specialUnitaryGroup (Fin 2) ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧ (slide t A).1 0 1 = r * A.1 0 1 := by
  by_cases h : slideDet t A = 0
  · refine ⟨0, le_rfl, ?_⟩
    rcases eq_one_or_of_slideDet_eq_zero h with rfl | rfl
    · simp
    · simp [coe_negOne]
  · have h1 : 0 ≤ slideDet t A := by
      have h2 : halfTrace A ^ 2 ≤ 1 := re_sq_le_one A
      unfold slideDet
      nlinarith [sq_nonneg (t + halfTrace A)]
    have h2 : 0 ≤ 1 - t ^ 2 := by
      have := (sq_le_one_iff_abs_le_one t).2 ht
      linarith
    refine ⟨(1 - t ^ 2) / slideDet t A, div_nonneg h2 h1, ?_⟩
    rw [slide_apply_zero_one h]
    push_cast
    ring

/-- Only `1` has half trace `1`. -/
theorem eq_one_of_one_le_halfTrace {A : specialUnitaryGroup (Fin 2) ℂ} (h : 1 ≤ halfTrace A) :
    A = 1 := by
  refine eq_one_of_re_trace_eq_two ?_
  rw [re_trace_su2]
  change 2 * halfTrace A = 2
  linarith [halfTrace_le_one A]

/-- Only `-1` has half trace `-1`. -/
theorem eq_negOne_of_halfTrace_le {A : specialUnitaryGroup (Fin 2) ℂ} (h : halfTrace A ≤ -1) :
    A = negOne := by
  have h1 : negOne * A = 1 := by
    refine eq_one_of_one_le_halfTrace ?_
    have h2 : (negOne * A).1 = -A.1 := by
      rw [Submonoid.coe_mul, coe_negOne, neg_one_mul]
    rw [halfTrace, h2, Matrix.neg_apply, Complex.neg_re]
    exact le_neg.1 h
  have h2 : negOne * negOne = 1 := Subtype.ext (by rw [Submonoid.coe_mul, coe_negOne]; simp)
  rw [← mul_right_inj negOne, h1, h2]

/-- The upper right entries of the elements `slide t A` and `(slide t' A)⁻¹` are opposed. -/
theorem re_slide_mul_conj_nonpos {t t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (A : specialUnitaryGroup (Fin 2) ℂ) :
    ((slide t A).1 0 1 * conj ((slide t' A)⁻¹.1 0 1)).re ≤ 0 := by
  obtain ⟨r, hr, h1⟩ := exists_slide_apply ht A
  obtain ⟨r', hr', h2⟩ := exists_slide_apply ht' A
  have h3 : (slide t' A)⁻¹.1 0 1 = -(r' * A.1 0 1) := by
    rw [coe_inv, star_apply, (su2_normal_form (slide t' A)).2.1, h2, star_neg, star_star]
  rw [h1, h3]
  have h4 : (r * A.1 0 1 * conj (-(r' * A.1 0 1)) : ℂ) =
      ((-(r * r' * Complex.normSq (A.1 0 1)) : ℝ) : ℂ) := by
    rw [map_neg, map_mul, Complex.conj_ofReal]
    push_cast
    rw [← Complex.mul_conj]
    ring
  rw [h4, Complex.ofReal_re]
  have := Complex.normSq_nonneg (A.1 0 1)
  nlinarith [mul_nonneg (mul_nonneg hr hr') this]

attribute [local instance] homTopology

variable {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)} {κ : Type*}

/-- **The non-central corner.**  Irreducible moved representations with `b k = 1` for `k ≠ i`, whose
values at `u` and `v` are opposed, do not come close to an abelian representation with `u = -1` and
`v = 1`, if no normal vector there lies in the closed quadrant but the velocities of conjugation. -/
theorem not_tendsto_corner (hΦ : IsStratifiedIsotopy Φ) (t₀ : ℝ) {j : Γ →* G} (hj : Surjective j)
    (x : FreeGroupBasis ι G) {b : κ → Γ} {i : κ} {u v : Γ} {η : G →* Circle} (hη : η ^ 2 ≠ 1)
    (hu : (η (j u) : ℂ) = -1) (hv : (η (j v) : ℂ) = 1)
    (h : ∀ z ∈ normalVectors
        (Φ t₀ '' range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) (η.comp j),
        (∀ k, k ≠ i → z (b k) = 0) → 0 ≤ (z u * conj (z v)).re →
          ∃ c, ∀ γ, z γ = c * ((η (j γ) : ℂ) ^ 2 - 1))
    {σ : ℕ → G →* specialUnitaryGroup (Fin 2) ℂ} (hirr : ∀ n, SU2Rep.IsIrreducible (σ n))
    (hσb : ∀ n k, k ≠ i → Φ t₀ ((σ n).comp j) (b k) = 1)
    (hσ : ∀ n, ∃ (A : specialUnitaryGroup (Fin 2) ℂ), ∃ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1,
      Φ t₀ ((σ n).comp j) u = slide (-t) A ∧ Φ t₀ ((σ n).comp j) v = (slide t' A)⁻¹) :
    ¬Tendsto σ atTop (𝓝 (abelianRep η)) := by
  intro hlim
  have hη' : ∀ g, (abelianRep η g).1 0 1 = 0 ∧ (abelianRep η g).1 0 0 = η g := fun g => by
    simp [abelianRep, Gauge.coe_torusSU2]
  have hfix : Φ t₀ ((abelianRep η).comp j) = abelianRep (η.comp j) :=
    hΦ.map_reducible t₀ (not_isIrreducible_abelianRep (η.comp j))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, (η (x i₀) : ℂ) ^ 2 ≠ 1 := by
    by_contra! h1
    refine hη (x.ext_hom _ _ fun i => Subtype.ext ?_)
    simpa using h1 i
  have him : ((abelianRep η (x i₀)).1 0 0).im ≠ 0 := fun h1 => hi₀ <| by
    have h2 := Circle.normSq_coe (η (x i₀))
    rw [(hη' _).2] at h1
    rw [Complex.normSq_apply, h1, mul_zero, add_zero] at h2
    apply Complex.ext
    · simp [sq, h1, h2]
    · simp [sq, h1]
  -- the limit of the rescaled upper right entries
  obtain ⟨φ, k, s, τ, Y, X, -, -, hs, -, hτ0, hY, hX, hY0, ⟨i₁, hi₁⟩, hXlim⟩ :=
    exists_velocity_limit x (i₀ := i₀) (f := fun t (σ : G →* specialUnitaryGroup (Fin 2) ℂ) =>
      Φ t (σ.comp j)) (hΦ.smooth_comp j) (fun t g σ => hΦ.map_conj t g (σ.comp j)) t₀ hlim
      (fun g => (hη' g).1) him hirr
  have h0 : Φ t₀ ((τ 0).comp j) = abelianRep (η.comp j) := by rw [hτ0, hfix]
  have hXγ : ∀ γ, (X γ * (Φ t₀ ((abelianRep η).comp j) γ).1) 0 1 =
      X γ 0 1 * conj (η (j γ) : ℂ) := fun γ => by
    obtain ⟨h1, -, -⟩ := su2_normal_form (abelianRep η (j γ))
    rw [hfix, Matrix.mul_apply, Fin.sum_univ_two]
    change X γ 0 0 * (abelianRep η (j γ)).1 0 1 + X γ 0 1 * (abelianRep η (j γ)).1 1 1 = _
    rw [h1, (hη' _).1, (hη' _).2, mul_zero, zero_add]
    rfl
  simp only [hXγ] at hXlim
  have hconj : ∀ n γ, Φ t₀ ((SU2Rep.conj (k n) (σ (φ n))).comp j) γ =
      k n * Φ t₀ ((σ (φ n)).comp j) γ * (k n)⁻¹ := fun n γ =>
    DFunLike.congr_fun (hΦ.map_conj t₀ (k n) ((σ (φ n)).comp j)) γ
  have h1 : ∀ l, l ≠ i → X (b l) 0 1 = 0 := fun l hl => by
    have h2 := hXlim (b l)
    simp only [hconj, hσb _ l hl, mul_one, mul_inv_cancel, OneMemClass.coe_one, ne_eq, zero_ne_one,
      not_false_eq_true, one_apply_ne, zero_div] at h2
    have h3 := tendsto_nhds_unique h2 tendsto_const_nhds
    exact (mul_eq_zero.1 h3).resolve_right ((map_ne_zero _).2 (Circle.coe_ne_zero _))
  have h2 : 0 ≤ (X u 0 1 * conj (X v 0 1)).re := by
    have h3 := (hXlim u).mul ((Complex.continuous_conj.tendsto _).comp (hXlim v))
    have h4 := (Complex.continuous_re.tendsto _).comp h3
    have h5 : X u 0 1 * conj (η (j u) : ℂ) * conj (X v 0 1 * conj (η (j v) : ℂ)) =
        -(X u 0 1 * conj (X v 0 1)) := by
      rw [hu, hv, map_neg, map_one, mul_one, mul_neg_one, neg_mul]
    rw [h5] at h4
    have h6 : (-(X u 0 1 * conj (X v 0 1))).re ≤ 0 := le_of_tendsto' h4 fun n => by
      obtain ⟨A, t, ht, t', ht', e1, e2⟩ := hσ (φ n)
      have e3 : k n * (slide t' A)⁻¹ * (k n)⁻¹ = (slide t' (k n * A * (k n)⁻¹))⁻¹ := by
        rw [slide_conj]
        group
      have h7 := re_slide_mul_conj_nonpos (t := -t) (abs_le.2 ⟨neg_le_neg ht.2, by linarith [ht.1]⟩)
        (abs_le.2 ⟨by linarith [ht'.1], ht'.2⟩) (k n * A * (k n)⁻¹)
      simp only [Function.comp_apply, hconj, e1, e2, e3, ← slide_conj, map_div₀,
        Complex.conj_ofReal]
      rw [div_mul_div_comm, ← Complex.ofReal_mul, Complex.div_ofReal_re]
      exact div_nonpos_of_nonpos_of_nonneg h7 (mul_self_nonneg _)
    rwa [Complex.neg_re, neg_nonpos] at h6
  -- the limit is a velocity of conjugation, also before the isotopy
  obtain ⟨c, hc⟩ := h (fun γ => X γ 0 1) ⟨fun t => Φ t₀ ((τ t).comp j), X,
    fun t => ⟨_, ⟨τ t, rfl⟩, rfl⟩, h0, hX, fun γ => rfl⟩ h1 h2
  have h3 : HasVelocity (fun t => (τ t).comp j) X := by
    have h := hasVelocity_of_reducible hΦ.smooth_symm (s := t₀) (fun ρ hρ => ?_) hX (c := c) ?_ ?_
    · simpa only [Equiv.symm_apply_apply] using h
    · exact (Φ t₀).symm_apply_eq.2 (hΦ.map_reducible t₀ hρ).symm
    · intro γ
      rw [h0]
      exact (hη' _).1
    · intro γ
      rw [h0]
      exact (hc γ).trans (by rw [← (hη' _).2]; rfl)
  have h4 : ∀ l, Y (x l) 0 1 = c * ((η (x l) : ℂ) ^ 2 - 1) := fun l => by
    obtain ⟨γ, hγ⟩ := hj (x l)
    rw [← hγ, ← hc γ, h3.unique (hY.comp j)]
  have hc0 : c = 0 := by
    have h5 := h4 i₀
    rw [hY0, eq_comm, mul_eq_zero] at h5
    exact h5.resolve_right (sub_ne_zero.2 hi₀)
  exact hi₁ (by rw [h4, hc0, zero_mul])

/-- **Distance from the corner.**  Let the moved handlebody have no irreducible representation with
`u = -1`, `v = 1` and `b k = 1` for `k ≠ i`, and at the abelian ones that are not central no normal
vector in the closed quadrant but the velocities of conjugation.  Then its irreducible
representations with `b k = 1` for `k ≠ i` and with opposed values at `u` and `v` stay away from the
corner `u = -1`, `v = 1`.  For the sweep `u` and `v` are the two generators of the handle `i`. -/
theorem exists_corner_bound (hΦ : IsStratifiedIsotopy Φ) (t₀ : ℝ) {j : Γ →* G}
    (hj : Function.Surjective j) (x : FreeGroupBasis ι G) {b : κ → Γ}
    (hb : ∀ w : G →* Multiplicative ℝ, (∀ k, w (j (b k)) = 1) → w = 1) (i : κ) {u v : Γ}
    (h₁ : ∀ σ : G →* specialUnitaryGroup (Fin 2) ℂ, SU2Rep.IsIrreducible σ →
      Φ t₀ (σ.comp j) u = negOne → Φ t₀ (σ.comp j) v = 1 → ∃ k ≠ i, Φ t₀ (σ.comp j) (b k) ≠ 1)
    (h₂ : ∀ χ : Γ →* Circle,
      abelianRep χ ∈ range (fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) →
      (∃ γ, (χ γ : ℂ) ^ 2 ≠ 1) → (χ u : ℂ) = -1 → (χ v : ℂ) = 1 → (∀ k, k ≠ i → (χ (b k) : ℂ) = 1) →
      ∀ z ∈ normalVectors
        (Φ t₀ '' range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) χ,
        (∀ k, k ≠ i → z (b k) = 0) → 0 ≤ (z u * conj (z v)).re →
          ∃ c, ∀ γ, z γ = c * ((χ γ : ℂ) ^ 2 - 1)) :
    ∃ ε > 0, ∀ σ : G →* specialUnitaryGroup (Fin 2) ℂ, SU2Rep.IsIrreducible (Φ t₀ (σ.comp j)) →
      (∀ k, k ≠ i → Φ t₀ (σ.comp j) (b k) = 1) →
      ∀ (A : specialUnitaryGroup (Fin 2) ℂ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
        Φ t₀ (σ.comp j) u = slide (-t) A → Φ t₀ (σ.comp j) v = (slide t' A)⁻¹ →
          ε ≤ 1 + halfTrace (Φ t₀ (σ.comp j) u) ∨ ε ≤ 1 - halfTrace (Φ t₀ (σ.comp j) v) := by
  by_contra! hne
  choose σ hσ hσb A t ht t' ht' hu hv hεu hεv using fun n : ℕ =>
    hne (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have : Countable G := (surjective_lift_basis x).countable
  have := secondCountableTopology_hom (Γ := G)
  have := compactSpace_hom (Γ := G) isInducing_homTopology
  obtain ⟨σ₀, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq fun n => mem_univ (σ n)
  -- the moved restrictions depend continuously on the representation
  have hc : ∀ γ, Tendsto (fun n => Φ t₀ ((σ (φ n)).comp j) γ) atTop (𝓝 (Φ t₀ (σ₀.comp j) γ)) := by
    intro γ
    have h3 := (continuous_hom_apply γ).comp (continuous_of_smoothFamily (f := fun t
      (σ : G →* specialUnitaryGroup (Fin 2) ℂ) => Φ t (σ.comp j)) (hΦ.smooth_comp j))
    exact ((h3.comp (Continuous.prodMk_right t₀)).tendsto σ₀).comp hlim
  have hb₀ : ∀ k, k ≠ i → Φ t₀ (σ₀.comp j) (b k) = 1 := fun k hk => by
    have h3 := hc (b k)
    simp only [hσb _ k hk] at h3
    exact (tendsto_nhds_unique h3 tendsto_const_nhds)
  have hcont : Continuous halfTrace :=
    Complex.continuous_re.comp ((continuous_apply_apply 0 0).comp continuous_subtype_val)
  have hε : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hu₀ : Φ t₀ (σ₀.comp j) u = negOne := by
    refine eq_negOne_of_halfTrace_le ?_
    have h3 := le_of_tendsto_of_tendsto' (((hcont.tendsto _).comp (hc u)).const_add 1) hε
      fun n => (hεu (φ n)).le
    linarith
  have hv₀ : Φ t₀ (σ₀.comp j) v = 1 := by
    refine eq_one_of_one_le_halfTrace ?_
    have h3 := le_of_tendsto_of_tendsto' (((hcont.tendsto _).comp (hc v)).const_sub 1) hε
      fun n => (hεv (φ n)).le
    linarith
  by_cases hirr : SU2Rep.IsIrreducible (Φ t₀ (σ₀.comp j))
  · obtain ⟨k, hk, hne⟩ := h₁ σ₀ (isIrreducible_of_comp ((hΦ.isIrreducible_iff t₀).1 hirr)) hu₀ hv₀
    exact hne (hb₀ k hk)
  -- a reducible limit is conjugate to an abelian representation
  have hred : ¬SU2Rep.IsIrreducible (σ₀.comp j) := fun h => hirr ((hΦ.isIrreducible_iff t₀).2 h)
  rw [hΦ.map_reducible t₀ hred] at hu₀ hv₀ hb₀
  obtain ⟨g, hg⟩ := exists_conj_diagonal_of_commute σ₀
    (commute_of_not_isIrreducible fun h => hred (isIrreducible_comp_of_surjective h hj))
  obtain ⟨η, hη⟩ := exists_eq_abelianRep (ρ := SU2Rep.conj g σ₀) hg
  have hη' : ∀ γ, (η (j γ) : ℂ) = (g * σ₀.comp j γ * g⁻¹).1 0 0 := fun γ => by
    have h3 : (abelianRep η (j γ)).1 0 0 = η (j γ) := by simp [abelianRep, Gauge.coe_torusSU2]
    rw [← h3, ← hη]
    rfl
  have hlim' : Tendsto (fun n => SU2Rep.conj g (σ (φ n))) atTop (𝓝 (abelianRep η)) := by
    rw [← hη]
    exact (((continuous_conj (Γ := G) isInducing_homTopology).comp
      (Continuous.prodMk_right g)).tendsto σ₀).comp hlim
  have hirr' : ∀ n, SU2Rep.IsIrreducible (SU2Rep.conj g (σ (φ n))) := fun n => by
    obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute _).1
      (isIrreducible_of_comp ((hΦ.isIrreducible_iff t₀).1 (hσ (φ n))))
    refine (forall_invariant_iff_exists_not_commute _).2 ⟨γ, δ, fun h => hne ?_⟩
    exact (MulAut.conj g).injective (by rw [map_mul, map_mul]; exact h)
  have hval : ∀ n γ, Φ t₀ ((SU2Rep.conj g (σ (φ n))).comp j) γ =
      g * Φ t₀ ((σ (φ n)).comp j) γ * g⁻¹ := fun n γ =>
    DFunLike.congr_fun (hΦ.map_conj t₀ g ((σ (φ n)).comp j)) γ
  have hσb' : ∀ n k, k ≠ i → Φ t₀ ((SU2Rep.conj g (σ (φ n))).comp j) (b k) = 1 := fun n k hk => by
    rw [hval, hσb _ k hk, mul_one, mul_inv_cancel]
  by_cases hsq : η ^ 2 = 1
  · have h3 := eventually_not_isIrreducible_of_sq x (f := fun t
      (σ : G →* specialUnitaryGroup (Fin 2) ℂ) => Φ t (σ.comp j)) (j := j) (hΦ.smooth_comp j)
      (fun t σ hσ => hΦ.map_reducible t fun h => hσ (isIrreducible_of_comp h)) hsq
      (fun t g σ => hΦ.map_conj t g (σ.comp j)) hb i t₀
    have h4 := ((Continuous.prodMk_right t₀).tendsto (abelianRep η)).comp hlim'
    obtain ⟨n, hn⟩ := (h4.eventually h3).exists
    exact hn (hσb' n) (hirr' n)
  · have hηu : (η (j u) : ℂ) = -1 := by
      rw [hη', hu₀, ← (commute_negOne g).eq, mul_inv_cancel_right, coe_negOne]
      simp
    have hηv : (η (j v) : ℂ) = 1 := by
      rw [hη', hv₀, mul_one, mul_inv_cancel]
      simp
    refine not_tendsto_corner hΦ t₀ hj x hsq hηu hηv (h₂ (η.comp j) ⟨abelianRep η, rfl⟩ ?_ hηu hηv
      fun k hk => ?_) hirr' hσb' (fun n =>
        ⟨g * A (φ n) * g⁻¹, t (φ n), ht _, t' (φ n), ht' _, ?_, ?_⟩) hlim'
    · by_contra! h3
      refine hsq (MonoidHom.ext fun γ => ?_)
      obtain ⟨γ, rfl⟩ := hj γ
      exact Subtype.ext (by simpa using h3 γ)
    · have h3 := hη' (b k)
      rw [hb₀ k hk, mul_one, mul_inv_cancel] at h3
      simpa using h3
    · rw [hval, hu, slide_conj]
    · rw [hval, hv, slide_conj]
      group

end Sweep

end ComparisonTheorems.Walker
