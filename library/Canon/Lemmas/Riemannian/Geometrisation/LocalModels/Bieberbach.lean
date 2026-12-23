/-
Discrete cocompact groups of Euclidean isometries are virtually abelian.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.GroupTheory.Schreier

/-!
# Bieberbach's first theorem

A group `Γ` acts on a finite-dimensional inner product space by `v ↦ L g v + a g`; only finitely
many elements have short translation part and every vector is near a translation part.  Then the
elements with trivial rotation part have finite index and `Γ` is finitely generated and has an
abelian subgroup of finite index (`LocalModels.exists_abelian_finiteIndex_of_euclidean`).

The proof of the first statement is Buser's: rotation parts nearer to the identity than `1/2`
are trivial.  The kernel of the action may be finite rather than trivial; the centre of the
translation subgroup then still has finite index, since all commutators in it lie in that kernel.
-/

open Filter Metric Set
open scoped Topology InnerProductSpace

namespace LocalModels

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Γ : Type*} [Group Γ]

/-- The distance of a linear isometry from the identity. -/
noncomputable def rotDev (A : E ≃ₗᵢ[ℝ] E) : ℝ :=
  ‖(A.toLinearIsometry.toContinuousLinearMap - ContinuousLinearMap.id ℝ E : E →L[ℝ] E)‖

omit [FiniteDimensional ℝ E] in
/-- A point moves at most by the deviation times its norm. -/
theorem norm_sub_le_rotDev (A : E ≃ₗᵢ[ℝ] E) (x : E) : ‖A x - x‖ ≤ rotDev A * ‖x‖ :=
  (A.toLinearIsometry.toContinuousLinearMap - ContinuousLinearMap.id ℝ E).le_opNorm x

omit [FiniteDimensional ℝ E] in
/-- Bounds on the deviation are checked on vectors. -/
theorem rotDev_le {A : E ≃ₗᵢ[ℝ] E} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, ‖A x - x‖ ≤ c * ‖x‖) :
    rotDev A ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc h

omit [FiniteDimensional ℝ E] in
/-- The deviation is non-negative. -/
theorem rotDev_nonneg (A : E ≃ₗᵢ[ℝ] E) : 0 ≤ rotDev A :=
  norm_nonneg (A.toLinearIsometry.toContinuousLinearMap - ContinuousLinearMap.id ℝ E)

omit [FiniteDimensional ℝ E] in
/-- The deviation of a conjugate is not larger. -/
theorem rotDev_conj_le (A B : E ≃ₗᵢ[ℝ] E) : rotDev (A * B * A⁻¹) ≤ rotDev B :=
  rotDev_le (rotDev_nonneg B) fun x => by
    obtain ⟨y, rfl⟩ := A.surjective x
    simp only [LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_inv, Function.comp_apply,
      LinearIsometryEquiv.symm_apply_apply]
    rw [← map_sub, A.norm_map, A.norm_map]
    exact norm_sub_le_rotDev B y

omit [FiniteDimensional ℝ E] in
/-- The deviation of a commutator is at most twice the product of the deviations. -/
theorem rotDev_commutator_le (A B : E ≃ₗᵢ[ℝ] E) :
    rotDev (A * B * A⁻¹ * B⁻¹) ≤ 2 * (rotDev A * rotDev B) :=
  rotDev_le (by have := rotDev_nonneg A; have := rotDev_nonneg B; positivity) fun x => by
    obtain ⟨z, rfl⟩ := B.surjective x
    obtain ⟨y, rfl⟩ := A.surjective z
    simp only [LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_inv, Function.comp_apply,
      LinearIsometryEquiv.symm_apply_apply, B.norm_map, A.norm_map]
    have e : A (B y) - B (A y) = (A (B y - y) - (B y - y)) - (B (A y - y) - (A y - y)) := by
      simp only [map_sub]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h1 := (norm_sub_le_rotDev A (B y - y)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_rotDev B y) (rotDev_nonneg A))
    have h2 := (norm_sub_le_rotDev B (A y - y)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_rotDev A y) (rotDev_nonneg B))
    linarith

/-- A non-trivial rotation has an invariant subspace of largest deviation, with a gap. -/
theorem exists_maxRotation (A : E ≃ₗᵢ[ℝ] E) (hA : A ≠ 1) :
    ∃ (W : Submodule ℝ E) (m' : ℝ), W ≠ ⊥ ∧ m' < rotDev A ∧
      (∀ x ∈ W, A x ∈ W ∧ ‖A x - x‖ = rotDev A * ‖x‖) ∧
      ∀ x ∈ Wᗮ, A x ∈ Wᗮ ∧ ‖A x - x‖ ≤ m' * ‖x‖ := by
  have hex : ∃ x, A x ≠ x := by
    by_contra h
    push Not at h
    exact hA (LinearIsometryEquiv.ext h)
  obtain ⟨x₀, hx₀⟩ := hex
  have hx₀' : x₀ ≠ 0 := fun h => hx₀ (by simp [h])
  set m := rotDev A
  have hm : 0 < m := lt_of_lt_of_le (norm_pos_iff.2 (sub_ne_zero.2 hx₀)) (norm_sub_le_rotDev A x₀)
    |> fun h => pos_of_mul_pos_left h (norm_nonneg _)
  let T : E →ₗ[ℝ] E := A.toLinearEquiv.toLinearMap - LinearMap.id
  have hT : ∀ x, T x = A x - x := fun _ => rfl
  let W : Submodule ℝ E :=
    { carrier := {x | ∀ y, ⟪T x, T y⟫_ℝ = m ^ 2 * ⟪x, y⟫_ℝ}
      add_mem' := fun {a b} ha hb y => by
        rw [map_add, inner_add_left, inner_add_left, ha y, hb y, mul_add]
      zero_mem' := fun y => by simp
      smul_mem' := fun c x hx y => by
        rw [map_smul, real_inner_smul_left, real_inner_smul_left, hx y]; ring }
  have hWiff : ∀ x, ‖T x‖ = m * ‖x‖ → x ∈ W := fun x hx y => by
    have key : ∀ t : ℝ, 0 ≤ (m ^ 2 * ‖y‖ ^ 2 - ‖T y‖ ^ 2) * (t * t) +
        2 * (m ^ 2 * ⟪x, y⟫_ℝ - ⟪T x, T y⟫_ℝ) * t + 0 := fun t => by
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_rotDev A (x + t • y)) 2
      rw [← hT, map_add, map_smul, mul_pow, norm_add_sq_real, norm_add_sq_real,
        real_inner_smul_right, real_inner_smul_right, norm_smul, norm_smul, hx] at h
      simp only [Real.norm_eq_abs, mul_pow, sq_abs] at h
      linarith
    have := discrim_le_zero key
    rw [discrim] at this
    nlinarith [sq_nonneg (m ^ 2 * ⟪x, y⟫_ℝ - ⟪T x, T y⟫_ℝ)]
  have hWnorm : ∀ x ∈ W, ‖T x‖ = m * ‖x‖ := fun x hx => by
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [← real_inner_self_eq_norm_sq, hx x, real_inner_self_eq_norm_sq, mul_pow]
  have hWA : ∀ B : E ≃ₗᵢ[ℝ] E, (∀ x, T (B x) = B (T x)) → ∀ x ∈ W, B x ∈ W := fun B hB x hx y => by
    obtain ⟨z, rfl⟩ := B.surjective y
    rw [hB, hB, B.inner_map_map, B.inner_map_map]
    exact hx z
  have hA1 : ∀ x, T (A x) = A (T x) := fun x => by rw [hT, hT, map_sub]
  have hA2 : ∀ x, T (A.symm x) = A.symm (T x) := fun x => by
    rw [hT, hT, map_sub, A.apply_symm_apply, A.symm_apply_apply]
  have : Nontrivial E := ⟨⟨x₀, 0, hx₀'⟩⟩
  obtain ⟨u, hu, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 zero_le_one)
    (show Continuous fun x => ‖T x‖ from T.continuous_of_finiteDimensional.norm).continuousOn
  rw [mem_sphere_zero_iff_norm] at hu
  have hum : ‖T u‖ = m := by
    refine le_antisymm ?_ (rotDev_le (norm_nonneg _) fun x => ?_)
    · simpa [hu, hT] using norm_sub_le_rotDev A u
    · rcases eq_or_ne x 0 with rfl | hx
      · simp
      · have h := hmax (a := ‖x‖⁻¹ • x) (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hx))
        simp only [mem_ofPred_eq, map_smul, norm_smul, norm_inv, norm_norm] at h
        rw [inv_mul_le_iff₀ (norm_pos_iff.2 hx)] at h
        rw [← hT]
        linarith
  have huW : u ∈ W := hWiff u (by rw [hum, hu, mul_one])
  have hWbot : W ≠ ⊥ := fun h => by
    rw [h, Submodule.mem_bot] at huW
    simp [huW] at hu
  have hperp : ∀ x ∈ Wᗮ, A x ∈ Wᗮ := fun x hx => (Submodule.mem_orthogonal W _).2 fun w hw => by
    rw [← A.apply_symm_apply w, A.inner_map_map]
    exact (Submodule.mem_orthogonal W x).1 hx _ (hWA A.symm hA2 w hw)
  suffices h : ∃ m' < m, ∀ x ∈ Wᗮ, ‖T x‖ ≤ m' * ‖x‖ by
    obtain ⟨m', hm', hb⟩ := h
    exact ⟨W, m', hWbot, hm', fun x hx => ⟨hWA A hA1 x hx, hWnorm x hx⟩,
      fun x hx => ⟨hperp x hx, hb x hx⟩⟩
  rcases eq_or_ne Wᗮ ⊥ with hbot | hbot
  · exact ⟨0, hm, fun x hx => by rw [hbot, Submodule.mem_bot] at hx; simp [hx]⟩
  have : Nontrivial Wᗮ := Submodule.nontrivial_iff_ne_bot.2 hbot
  obtain ⟨v, hv, hvmax⟩ := (isCompact_sphere (0 : Wᗮ) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 zero_le_one)
    (show Continuous fun x : Wᗮ => ‖T x‖ from
      (T.continuous_of_finiteDimensional.comp continuous_subtype_val).norm).continuousOn
  rw [mem_sphere_zero_iff_norm] at hv
  refine ⟨‖T v‖, ?_, fun x hx => ?_⟩
  · have hvn : ‖(v : E)‖ = 1 := hv
    refine lt_of_le_of_ne (by simpa [hvn, hT] using norm_sub_le_rotDev A (v : E)) fun heq => ?_
    have hvW := hWiff v (by rw [hvn, mul_one]; exact heq)
    have h0 := (Submodule.mem_orthogonal W (v : E)).1 v.2 _ hvW
    rw [real_inner_self_eq_norm_sq, hvn] at h0
    norm_num at h0
  · rcases eq_or_ne x 0 with rfl | hx0
    · simp
    have hmem : ‖x‖⁻¹ • x ∈ Wᗮ := Wᗮ.smul_mem _ hx
    have h := hvmax (a := (⟨_, hmem⟩ : Wᗮ))
      (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hx0))
    simp only [mem_ofPred_eq, map_smul, norm_smul, norm_inv, norm_norm] at h
    rw [inv_mul_le_iff₀ (norm_pos_iff.2 hx0)] at h
    linarith

variable {L : Γ →* (E ≃ₗᵢ[ℝ] E)} {a : Γ → E}
  (ha : ∀ g h, a (g * h) = a g + L g (a h))
  (hfin : ∀ R : ℝ, {g : Γ | ‖a g‖ ≤ R}.Finite) {R : ℝ} (hR : ∀ v, ∃ g, ‖a g - v‖ ≤ R)

include ha in
omit [FiniteDimensional ℝ E] in
/-- The translation part of the inverse. -/
theorem translation_inv (g : Γ) : a g⁻¹ = -(L g⁻¹ (a g)) := by
  have h1 : a 1 = 0 := by simpa using ha 1 1
  have := ha g⁻¹ g
  rw [inv_mul_cancel, h1] at this
  exact eq_neg_of_add_eq_zero_left this.symm

include ha hR in
/-- There are elements with almost trivial rotation and translation in nearly any direction. -/
theorem exists_almost_translation (u : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, rotDev (L g) ≤ ε ∧ ∃ r : ℝ, 0 < r ∧ ‖a g - r • u‖ ≤ ε * r := by
  choose g hg using fun n : ℕ => hR ((n : ℝ) • u)
  let Φ : ℕ → (E →L[ℝ] E) := fun n => (L (g n)).toLinearIsometry.toContinuousLinearMap
  have : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper ℝ _
  obtain ⟨Ψ, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : E →L[ℝ] E) 1).tendsto_subseq
    (x := Φ) fun n => mem_closedBall_zero_iff.2 (LinearIsometry.norm_toContinuousLinearMap_le _)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq ε hε
  set i := φ N
  obtain ⟨K, hK⟩ := exists_nat_ge ((R + ‖a (g i)‖) / ε + 1)
  have hKj : (K : ℝ) ≤ φ (max N K) := Nat.cast_le.2 ((le_max_right N K).trans hφ.le_apply)
  set j := φ (max N K)
  have hd : ‖Φ j - Φ i‖ < ε := by
    rw [← dist_eq_norm]; exact hN _ (le_max_left N K) _ le_rfl
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hg 0)
  refine ⟨g j * (g i)⁻¹, ?_, (j : ℝ), ?_, ?_⟩
  · refine rotDev_le hε.le fun x => ?_
    obtain ⟨y, rfl⟩ := (L (g i)).surjective x
    simp only [map_mul, map_inv, LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_inv,
      Function.comp_apply, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.norm_map]
    exact ((Φ j - Φ i).le_opNorm y).trans (mul_le_mul_of_nonneg_right hd.le (norm_nonneg _))
  · have : 0 ≤ (R + ‖a (g i)‖) / ε := by positivity
    linarith
  · rw [ha, translation_inv ha, map_inv, map_neg, add_sub_right_comm, ← sub_eq_add_neg]
    refine (norm_sub_le _ _).trans ?_
    simp only [LinearIsometryEquiv.norm_map]
    have h : R + ‖a (g i)‖ ≤ ε * j := by
      rw [mul_comm, ← div_le_iff₀ hε]
      linarith
    linarith [hg j]

include ha hfin hR in
/-- Rotation parts within `1/2` of the identity are trivial. -/
theorem eq_one_of_rotDev_le {g : Γ} (hg : rotDev (L g) ≤ 1 / 2) : L g = 1 := by
  by_contra hne
  have hmin : ∀ (p : Γ → Prop), (∃ g, p g) → ∃ g, p g ∧ ∀ h, p h → ‖a g‖ ≤ ‖a h‖ := by
    rintro p ⟨g₀, hg₀⟩
    obtain ⟨g₁, ⟨hg₁, hle⟩, h1⟩ := exists_min_image {g | p g ∧ ‖a g‖ ≤ ‖a g₀‖} (fun g => ‖a g‖)
      ((hfin ‖a g₀‖).subset fun g h => h.2) ⟨g₀, hg₀, le_rfl⟩
    refine ⟨g₁, hg₁, fun h hh => ?_⟩
    rcases le_total ‖a h‖ ‖a g₀‖ with h' | h'
    exacts [h1 h ⟨hh, h'⟩, hle.trans h']
  obtain ⟨p, ⟨hp1, hpne⟩, hpmin⟩ := hmin (fun g => rotDev (L g) ≤ 1 / 2 ∧ L g ≠ 1) ⟨g, hg, hne⟩
  obtain ⟨W, m', hW, hm', hWA, hWperp⟩ := exists_maxRotation (L p) hpne
  set m := rotDev (L p)
  have hdec : ∀ x : E, x = W.starProjection x + (x - W.starProjection x) ∧
      W.starProjection x ∈ W ∧ x - W.starProjection x ∈ Wᗮ := fun x =>
    ⟨(add_sub_cancel _ _).symm, W.starProjection_apply_mem x,
      W.sub_starProjection_mem_orthogonal x⟩
  have hproj : ∀ x : E, ‖W.starProjection x‖ ≤ ‖x‖ ∧ ‖x - W.starProjection x‖ ≤ ‖x‖ := fun x => by
    obtain ⟨-, h1, h2⟩ := hdec x
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      ((Submodule.mem_orthogonal W _).1 h2 _ h1)
    rw [add_sub_cancel] at h
    constructor <;> nlinarith [norm_nonneg x, norm_nonneg (W.starProjection x),
      norm_nonneg (x - W.starProjection x)]
  obtain ⟨w, hw, hw0⟩ := W.ne_bot_iff.1 hW
  have hm0 : 0 < m := by
    refine lt_of_le_of_ne (rotDev_nonneg _) fun h => hpne (LinearIsometryEquiv.ext fun x => ?_)
    have hx := norm_sub_le_rotDev (L p) x
    rw [show rotDev (L p) = 0 from h.symm, zero_mul, norm_le_zero_iff] at hx
    exact sub_eq_zero.1 hx
  have hdev := fun (ε : ℝ) (hε : 0 < ε) =>
    exists_almost_translation ha hR (‖w‖⁻¹ • w) hε
  set ε := min (m / 16) ((m - max m' 0) / 16)
  have hmax : max m' 0 < m := max_lt hm' hm0
  have hε : 0 < ε := lt_min (by positivity) (div_pos (sub_pos.2 hmax) (by norm_num))
  have hε1 : ε ≤ m / 16 := min_le_left _ _
  have hε2 : ε ≤ (m - max m' 0) / 16 := min_le_right _ _
  let Q : Γ → Prop := fun g => rotDev (L g) ≤ ε ∧ W.starProjection (a g) ≠ 0 ∧
    ‖a g - W.starProjection (a g)‖ ≤ ‖W.starProjection (a g)‖
  have hQ : ∃ g, Q g := by
    obtain ⟨g, hg1, r, hr, hg2⟩ := hdev ε hε
    have h1 : ‖a g - W.starProjection (a g)‖ ≤ ε * r := by
      have h : a g - W.starProjection (a g) =
          (a g - r • ‖w‖⁻¹ • w) - W.starProjection (a g - r • ‖w‖⁻¹ • w) := by
        rw [map_sub, W.starProjection_eq_self_iff.2 (W.smul_mem _ (W.smul_mem _ hw))]
        abel
      rw [h]
      exact (hproj _).2.trans hg2
    have h2 : (1 - 2 * ε) * r ≤ ‖W.starProjection (a g)‖ := by
      have h := norm_le_norm_sub_add (r • ‖w‖⁻¹ • w) (W.starProjection (a g))
      have h' := norm_sub_le_norm_sub_add_norm_sub (r • ‖w‖⁻¹ • w) (a g) (W.starProjection (a g))
      have hn : ‖r • ‖w‖⁻¹ • w‖ = r := by
        rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0),
          Real.norm_eq_abs, abs_of_pos hr, mul_one]
      rw [norm_sub_rev _ (a g)] at h'
      linarith
    refine ⟨g, hg1, fun h => ?_, h1.trans (le_trans ?_ h2)⟩
    · rw [h, norm_zero] at h2
      nlinarith
    · nlinarith
  obtain ⟨b, ⟨hb1, hb2, hb3⟩, hbmin⟩ := hmin Q hQ
  have hbpos : 0 < ‖W.starProjection (a b)‖ := norm_pos_iff.2 hb2
  have hab2 : ‖a b‖ ≤ 2 * ‖W.starProjection (a b)‖ := by
    linarith [norm_le_norm_sub_add (a b) (W.starProjection (a b))]
  set c := p * b * p⁻¹ * b⁻¹
  set Rem : E := a c - (L p (a b) - a b)
  have hRem : ‖Rem‖ ≤ 2 * ε * ‖a b‖ := by
    have hc : Rem = (a p - (L p * L b * (L p)⁻¹) (a p)) +
        (a b - (L p * L b * (L p)⁻¹ * (L b)⁻¹) (a b)) := by
      simp only [Rem, c, ha, translation_inv ha, map_mul, map_inv, LinearIsometryEquiv.coe_mul,
        Function.comp_apply, map_neg]
      abel
    rw [hc]
    refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev, norm_sub_rev (a b)]
    rcases eq_or_ne (L b) 1 with hb | hb
    · simp only [hb, mul_one, mul_inv_cancel, inv_one, LinearIsometryEquiv.coe_one, id, sub_self,
        norm_zero, add_zero]
      positivity
    have hmb : ‖a p‖ ≤ ‖a b‖ := hpmin b ⟨by linarith, hb⟩
    have h1 := (norm_sub_le_rotDev _ (a p)).trans (mul_le_mul ((rotDev_conj_le (L p) (L b)).trans hb1)
      hmb (norm_nonneg _) hε.le)
    have h2 := (norm_sub_le_rotDev _ (a b)).trans (mul_le_mul_of_nonneg_right
      ((rotDev_commutator_le (L p) (L b)).trans (by nlinarith [rotDev_nonneg (L b)] : _ ≤ ε))
      (norm_nonneg _))
    linarith
  obtain ⟨he, hbW, hbP⟩ := hdec (a b)
  have hcW := hWA _ hbW
  have hcP := hWperp _ hbP
  have hstar : W.starProjection (L p (a b) - a b) =
      L p (W.starProjection (a b)) - W.starProjection (a b) := by
    refine W.eq_starProjection_of_mem_orthogonal (W.sub_mem hcW.1 hbW) ?_
    have h : L p (a b) - a b - (L p (W.starProjection (a b)) - W.starProjection (a b)) =
        L p (a b - W.starProjection (a b)) - (a b - W.starProjection (a b)) := by
      rw [map_sub]; abel
    rw [h]
    exact Wᗮ.sub_mem hcP.1 hbP
  have h1 : m * ‖W.starProjection (a b)‖ - 2 * ε * ‖a b‖ ≤ ‖W.starProjection (a c)‖ := by
    have h : W.starProjection (a c) =
        (L p (W.starProjection (a b)) - W.starProjection (a b)) + W.starProjection Rem := by
      rw [← hstar, ← map_add, add_sub_cancel]
    rw [h, ← hcW.2]
    exact le_trans (by linarith [(hproj Rem).1]) (norm_sub_le_norm_add _ _)
  have h2 : ‖a c - W.starProjection (a c)‖ ≤
      max m' 0 * ‖W.starProjection (a b)‖ + 2 * ε * ‖a b‖ := by
    have h : a c - W.starProjection (a c) =
        (L p (a b - W.starProjection (a b)) - (a b - W.starProjection (a b))) +
          (Rem - W.starProjection Rem) := by
      simp only [Rem, map_sub, map_sub W.starProjection]
      rw [← map_sub W.starProjection (L p (a b)), hstar]
      abel
    rw [h]
    refine (norm_add_le _ _).trans (add_le_add (hcP.2.trans ?_) ((hproj Rem).2.trans hRem))
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hb3 (le_max_right _ _))
  have hQc : Q c := by
    refine ⟨?_, fun h => ?_, h2.trans (le_trans ?_ h1)⟩
    · simp only [c, map_mul, map_inv]
      exact (rotDev_commutator_le _ _).trans (by nlinarith [rotDev_nonneg (L b)])
    · rw [h, norm_zero] at h1
      nlinarith
    · nlinarith
  have h3 : ‖a c‖ ≤ (1 / 2 + 2 * ε) * ‖a b‖ := by
    have h := norm_le_norm_sub_add (a c) (L p (a b) - a b)
    have := (norm_sub_le_rotDev (L p) (a b)).trans
      (mul_le_mul_of_nonneg_right hp1 (norm_nonneg _))
    linarith
  have h4 := hbmin c hQc
  nlinarith [(hproj (a b)).1]

include ha hfin hR in
/-- There are only finitely many rotation parts. -/
theorem finite_range_rotation : (Set.range L).Finite := by
  have : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper ℝ _
  let ι : (E ≃ₗᵢ[ℝ] E) → (E →L[ℝ] E) := fun A => A.toLinearIsometry.toContinuousLinearMap
  obtain ⟨t, -, htf, ht⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : E →L[ℝ] E) 1)
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hc : ∀ g, ∃ c ∈ t, dist (ι (L g)) c < 1 / 4 := fun g => by
    simpa using mem_iUnion₂.1 (ht (mem_closedBall_zero_iff.2
      (LinearIsometry.norm_toContinuousLinearMap_le (L g).toLinearIsometry)))
  choose c hct hcd using hc
  classical
  refine (htf.image fun k => if h : ∃ g, c g = k then L h.choose else 1).subset ?_
  rintro _ ⟨g, rfl⟩
  refine ⟨c g, hct g, ?_⟩
  have hex : ∃ g', c g' = c g := ⟨g, rfl⟩
  simp only [dif_pos hex]
  have hd : dist (ι (L hex.choose)) (ι (L g)) ≤ 1 / 2 := by
    have h1 := hcd g
    have h2 := hcd hex.choose
    rw [hex.choose_spec] at h2
    linarith [dist_triangle (ι (L hex.choose)) (c g) (ι (L g)), dist_comm (ι (L g)) (c g)]
  have h1 : rotDev (L (hex.choose * g⁻¹)) ≤ 1 / 2 := by
    refine rotDev_le (by norm_num) fun x => ?_
    obtain ⟨y, rfl⟩ := (L g).surjective x
    simp only [map_mul, map_inv, LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_inv,
      Function.comp_apply, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.norm_map]
    rw [dist_eq_norm] at hd
    exact ((ι (L hex.choose) - ι (L g)).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have h2 := eq_one_of_rotDev_le ha hfin hR h1
  rwa [map_mul, map_inv, mul_inv_eq_one] at h2

include ha hfin hR in
/-- **Bieberbach.**  A discrete cocompact group of Euclidean isometries, possibly with finite
kernel, is finitely generated and virtually abelian. -/
theorem exists_abelian_finiteIndex_of_euclidean :
    Group.FG Γ ∧ ∃ H : Subgroup Γ, H.FiniteIndex ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x := by
  classical
  have hfg : Group.FG Γ := by
    refine Group.fg_iff.2 ⟨{g | ‖a g‖ ≤ 2 * R + 1}, eq_top_iff.2 fun g _ => ?_, hfin _⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ‖a g‖
    have hn0 : (0 : ℝ) < n := (norm_nonneg _).trans_lt hn
    choose s hs using fun i : ℕ => hR (((i : ℝ) / n) • a g)
    have hR0 : 0 ≤ R := (norm_nonneg _).trans (hs 0)
    have hdiff : ∀ x y, a (x⁻¹ * y) = L x⁻¹ (a y - a x) := fun x y => by
      rw [ha, translation_inv ha, map_sub]; abel
    have hstep : ∀ i, s i ∈ Subgroup.closure {g | ‖a g‖ ≤ 2 * R + 1} := fun i => by
      induction i with
      | zero =>
        refine Subgroup.subset_closure ?_
        have := hs 0
        rw [Nat.cast_zero, zero_div, zero_smul, sub_zero] at this
        simp only [Set.mem_ofPred_eq]
        linarith
      | succ i ih =>
        rw [← mul_inv_cancel_left (s i) (s (i + 1))]
        refine Subgroup.mul_mem _ ih (Subgroup.subset_closure ?_)
        simp only [Set.mem_ofPred_eq]
        rw [hdiff, LinearIsometryEquiv.norm_map]
        have h := norm_sub_le_norm_sub_add_norm_sub (a (s (i + 1)))
          ((((i + 1 : ℕ) : ℝ) / n) • a g) (a (s i))
        have h' := norm_sub_le_norm_sub_add_norm_sub ((((i + 1 : ℕ) : ℝ) / n) • a g)
          (((i : ℝ) / n) • a g) (a (s i))
        have h'' : ‖(((i + 1 : ℕ) : ℝ) / n) • a g - ((i : ℝ) / n) • a g‖ ≤ 1 := by
          rw [← sub_smul, ← sub_div, Nat.cast_succ, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hn0), one_div_mul_eq_div]
          exact (div_le_one hn0).2 hn.le
        rw [norm_sub_rev (((i : ℝ) / (n : ℝ)) • a g) (a (s i))] at h'
        linarith [hs (i + 1), hs i]
    rw [← mul_inv_cancel_left (s n) g]
    refine Subgroup.mul_mem _ (hstep n) (Subgroup.subset_closure ?_)
    simp only [Set.mem_ofPred_eq]
    rw [hdiff, LinearIsometryEquiv.norm_map, norm_sub_rev]
    have := hs n
    rw [div_self hn0.ne', one_smul] at this
    linarith
  refine ⟨hfg, ?_⟩
  have : Finite L.range := (finite_range_rotation ha hfin hR).to_subtype
  have : L.ker.FiniteIndex := Subgroup.finiteIndex_ker L
  obtain ⟨S, hS⟩ := Group.fg_def.1 (inferInstance : Group.FG L.ker)
  have htr : ∀ x y : L.ker, a ((x : Γ) * y) = a x + a y := fun x y => by
    rw [ha, show L (x : Γ) = 1 from x.2]; rfl
  have hK : ∀ x y : L.ker, ‖a ((x * y * x⁻¹ * y⁻¹ : L.ker) : Γ)‖ ≤ 0 := fun x y => by
    refine le_of_eq (norm_eq_zero.2 ?_)
    have e : ∀ z : L.ker, a ((z⁻¹ : L.ker) : Γ) = -a z := fun z => by
      rw [Subgroup.coe_inv, translation_inv ha,
        show L (z : Γ)⁻¹ = 1 by rw [map_inv, show L (z : Γ) = 1 from z.2, inv_one]]
      rfl
    simp only [Subgroup.coe_mul]
    rw [show (x : Γ) * y * ((x⁻¹ : L.ker) : Γ) * ((y⁻¹ : L.ker) : Γ) =
      ((x * y * x⁻¹ : L.ker) : Γ) * (y⁻¹ : L.ker) from rfl, htr,
      show ((x * y * x⁻¹ : L.ker) : Γ) = ((x * y : L.ker) : Γ) * (x⁻¹ : L.ker) from rfl, htr,
      Subgroup.coe_mul, htr, e, e]
    abel
  have hK' : Finite {g : L.ker // ‖a (g : Γ)‖ ≤ 0} :=
    ((hfin 0).preimage Subtype.val_injective.injOn).to_subtype
  have hcent : ∀ z : L.ker, (Subgroup.centralizer {z}).FiniteIndex := fun z => by
    let f : L.ker → {g : L.ker // ‖a (g : Γ)‖ ≤ 0} := fun x => ⟨x * z * x⁻¹ * z⁻¹, hK x z⟩
    have : Finite (L.ker ⧸ Subgroup.centralizer {z}) := by
      refine Finite.of_injective (fun q => f q.out) fun q q' hq => ?_
      have h : q.out * z * q.out⁻¹ = q'.out * z * q'.out⁻¹ :=
        mul_right_cancel (congrArg Subtype.val hq)
      rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq,
        Subgroup.mem_centralizer_singleton_iff]
      rw [show q.out⁻¹ * q'.out * z = q.out⁻¹ * (q'.out * z * q'.out⁻¹) * q'.out by group, ← h]
      group
    exact Subgroup.finiteIndex_of_finite_quotient
  refine ⟨(⨅ z : S, Subgroup.centralizer {(z : L.ker)}).map L.ker.subtype, ?_, ?_⟩
  · have : (⨅ z : S, Subgroup.centralizer {(z : L.ker)}).FiniteIndex :=
      Subgroup.finiteIndex_iInf fun z => hcent z
    refine ⟨fun h => ?_⟩
    rw [Subgroup.index_map_subtype] at h
    rcases mul_eq_zero.1 h with h | h
    · exact Subgroup.FiniteIndex.index_ne_zero h
    · exact Subgroup.FiniteIndex.index_ne_zero h
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, -, rfl⟩
    have hc : Subgroup.closure (S : Set L.ker) ≤ Subgroup.centralizer {x} := by
      refine (Subgroup.closure_le _).2 fun z hz => ?_
      have := Subgroup.mem_iInf.1 hx ⟨z, hz⟩
      rw [Subgroup.mem_centralizer_singleton_iff] at this
      exact Subgroup.mem_centralizer_singleton_iff.2 this.symm
    have := hc (hS ▸ Subgroup.mem_top y)
    rw [Subgroup.mem_centralizer_singleton_iff] at this
    simpa using congrArg Subtype.val this.symm

end LocalModels
