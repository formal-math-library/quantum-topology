/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.StepsLemmas
import Canon.Lemmas.Skein.Wall.IsChain

/-!
# Pieces of a wall step and the chain of its straightened pieces

A wall step (`Skein.KRel.IsWallStep`) is a family of germs of tangles whose cores are in good
position with respect to the wall at all times but at most one.  Its restriction to an interval
of times whose two ends are not the exceptional time is again a wall step.  Hence, if near every
time the family has a framing with the same cores which is vertical at the wall, the wall step
is a chain of wall steps each of which has such a framing at all of its times.

## Main results

* `Skein.KRel.IsWallStep.piece`: the piece of a wall step between two times at which the cores
  are in good position is a wall step.
* `Skein.KRel.exists_nat_forall_Icc_subset`: a subdivision of `[0, 1]` into equal parts which is
  subordinate to an open cover and avoids a given time.
* `Skein.KRel.IsWallStep.isChain_piece_isVerticalAtWall_of_near`,
  `Skein.KRel.IsWallStep.isChain_isVerticalAtWall_of_near`: a wall step which can be straightened
  at the wall near every time is a chain of wall steps, its pieces between the times of a
  subdivision, which can be straightened at the wall.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-! ### Affine changes of the time -/

/-- The affine map of `[0, 1]` onto `[a, b]` has its values in `[a, b]`. -/
theorem add_mul_sub_mem_Icc {a b u : ℝ} (hab : a ≤ b) (hu : u ∈ Icc (0 : ℝ) 1) :
    a + u * (b - a) ∈ Icc a b :=
  ⟨by nlinarith [hu.1, sub_nonneg.2 hab], by nlinarith [hu.2, sub_nonneg.2 hab]⟩

/-- A function with nonzero derivative at a point has nonzero derivative, at the corresponding
time, after an affine change of the time which is not constant. -/
theorem deriv_comp_add_mul_sub_ne_zero {g : ℝ → ℝ} {a b u₁ : ℝ} (hab : a < b)
    (hg : deriv g (a + u₁ * (b - a)) ≠ 0) : deriv (fun u => g (a + u * (b - a))) u₁ ≠ 0 := by
  have hτ : HasDerivAt (fun u : ℝ => a + u * (b - a)) (b - a) u₁ := by
    simpa using ((hasDerivAt_id u₁).mul_const (b - a)).const_add a
  have hcomp : HasDerivAt (fun u => g (a + u * (b - a)))
      (deriv g (a + u₁ * (b - a)) * (b - a)) u₁ :=
    (differentiableAt_of_deriv_ne_zero hg).hasDerivAt.comp u₁ hτ
  rw [hcomp.deriv]
  exact mul_ne_zero hg (sub_pos.2 hab).ne'

/-- **A subdivision subordinate to a cover which avoids a time.**  For every open cover of
`[0, 1]` and every time `u₀` strictly between `0` and `1` there is a subdivision of `[0, 1]`
into equal parts each of which lies in a set of the cover, none of whose points is `u₀`. -/
theorem exists_nat_forall_Icc_subset {ι : Sort*} {U : ι → Set ℝ} (hU : ∀ i, IsOpen (U i))
    (hcov : Icc (0 : ℝ) 1 ⊆ ⋃ i, U i) {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ M : ℕ, 0 < M ∧ (∀ k : ℕ, (k : ℝ) / M ≠ u₀) ∧
      ∀ k < M, ∃ i, Icc ((k : ℝ) / M) ((k + 1 : ℝ) / M) ⊆ U i := by
  obtain ⟨ε, hε, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hU hcov
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  -- every subdivision into at least `N + 1` equal parts is subordinate to the cover
  have hsub : ∀ M : ℕ, N + 1 ≤ M → ∀ k < M, ∃ i,
      Icc ((k : ℝ) / M) ((k + 1 : ℝ) / M) ⊆ U i := by
    intro M hM k hk
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (lt_of_lt_of_le (Nat.succ_pos N) hM)
    have hkM : (k : ℝ) / M ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hMpos).2 (Nat.cast_le.2 hk.le)⟩
    obtain ⟨i, hi⟩ := hleb _ hkM
    refine ⟨i, fun u hu => hi ?_⟩
    have h1M : 1 / (M : ℝ) < ε :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hM)) hN
    have hsplit : (k + 1 : ℝ) / M = k / M + 1 / M := by ring
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2]
  by_cases hN1 : ∀ k : ℕ, (k : ℝ) / ((N + 1 : ℕ) : ℝ) ≠ u₀
  · exact ⟨N + 1, Nat.succ_pos N, hN1, hsub (N + 1) le_rfl⟩
  · -- `u₀` is a point of the subdivision into `N + 1` parts: it is none of that into `N + 2`
    obtain ⟨k, hk⟩ := not_forall.1 hN1
    have hk := not_not.1 hk
    refine ⟨N + 2, Nat.succ_pos _, fun k' hk' => ?_, hsub (N + 2) (Nat.le_succ _)⟩
    have e1 : (k : ℝ) = u₀ * (N + 1) := by
      rw [← hk]
      push_cast
      field_simp
    have e2 : (k' : ℝ) = u₀ * (N + 2) := by
      rw [← hk']
      push_cast
      field_simp
    have h3 : (k : ℝ) < k' := by
      rw [e1, e2]
      nlinarith [hu₀.1]
    have h4 : (k' : ℝ) < (k + 1 : ℕ) := by
      push_cast
      rw [e1, e2]
      nlinarith [hu₀.2]
    have h3' : k < k' := Nat.cast_lt.1 h3
    have h4' : k' < k + 1 := Nat.cast_lt.1 h4
    omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-! ### Pieces of a family -/

/-- The piece of a family of germs of tangles between two times is a family of germs of
tangles. -/
theorem IsTangleGermFamily.piece (h : IsTangleGermFamily I X C A) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) :
    IsTangleGermFamily I X (fun u => C (a + u * (b - a))) fun u => A (a + u * (b - a)) :=
  h.comp (contDiff_const.add (contDiff_id.mul contDiff_const)) fun _ hu =>
    Icc_subset_Icc ha hb (add_mul_sub_mem_Icc hab hu)

omit [TopologicalSpace S] in
/-- The piece between two times of a family which moves only over a set moves only over that
set. -/
theorem IsLocalTangleFamilyOn.piece {D : Set S} (h : IsLocalTangleFamilyOn D C A) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IsLocalTangleFamilyOn D (fun u => C (a + u * (b - a))) fun u => A (a + u * (b - a)) := by
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, a + u * (b - a) ∈ Icc (0 : ℝ) 1 := fun u hu =>
    Icc_subset_Icc ha hb (add_mul_sub_mem_Icc hab hu)
  intro k s hs
  rcases h k s hs with h1 | h2
  · exact Or.inl fun u hu t =>
      (h1 _ (hmem u hu) t).trans (h1 _ (hmem 0 (left_mem_Icc.2 zero_le_one)) t).symm
  · exact Or.inr fun u hu => h2 _ (hmem u hu)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W : Set S}

/-- At the time of a tangency with the wall the cores are not transverse to the wall. -/
theorem IsWallTangency.not_isCoreTransverse
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ) {u₀ : ℝ}
    {k : Fin n ⊕ Fin m} {s₀ : ℝ} (h : IsWallTangency o W e C A u₀ k s₀) :
    ¬IsCoreTransverse o W (C u₀) (A u₀) :=
  fun ht => ht e ψ hψ k s₀ (interior_subset h.mem_dom) h.mem_source h.wall h.tangent

/-- At the time of an exchange of heights the wall points do not have distinct heights. -/
theorem IsWallHeightExchange.not_hasDistinctWallHeights {u₀ : ℝ} {k₁ k₂ : Fin n ⊕ Fin m}
    {σ₁ σ₂ : ℝ → ℝ} (h : IsWallHeightExchange o W C A u₀ k₁ k₂ σ₁ σ₂) :
    ¬HasDistinctWallHeights W (C u₀) (A u₀) := by
  obtain ⟨h1, h2, h3, h4⟩ := h.wall u₀ (Ioo_subset_Icc_self h.mem)
  exact fun hd => h.ne (hd k₁ k₂ _ h1 _ h2 h3 h4 h.component h.height_eq)

/-- A tangency with the wall of a family, at a time strictly between `a` and `b`, is a tangency
with the wall of the piece of the family between the times `a` and `b`. -/
theorem IsWallTangency.piece {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {u₀ : ℝ}
    {k : Fin n ⊕ Fin m} {s₀ : ℝ} (h : IsWallTangency o W e C A u₀ k s₀) {a b u₁ : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1)
    (h₁ : a + u₁ * (b - a) = u₀) :
    IsWallTangency o W e (fun u => C (a + u * (b - a))) (fun u => A (a + u * (b - a)))
      u₁ k s₀ := by
  subst h₁
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, a + u * (b - a) ∈ Icc (0 : ℝ) 1 := fun u hu =>
    Icc_subset_Icc ha hb (add_mul_sub_mem_Icc hab.le hu)
  have hne : ∀ u, u ≠ u₁ → a + u * (b - a) ≠ a + u₁ * (b - a) := fun u hu heq =>
    hu (mul_right_cancel₀ (sub_pos.2 hab).ne' (add_left_cancel heq))
  exact
    { mem := hu₁
      mem_dom := h.mem_dom
      good := fun u hu hu' => h.good _ (hmem u hu) (hne u hu')
      heights := h.heights
      mem_source := h.mem_source
      wall := h.wall
      tangent := h.tangent
      deriv2 := h.deriv2
      slope := h.slope
      shadow := h.shadow
      speed := deriv_comp_add_mul_sub_ne_zero
        (g := fun u => e (core (C u) (A u) k s₀).1 0) hab h.speed
      unique := h.unique }

/-- An exchange of heights on the wall of a family, at a time strictly between `a` and `b`, is
an exchange of heights on the wall of the piece of the family between the times `a` and `b`. -/
theorem IsWallHeightExchange.piece {u₀ : ℝ} {k₁ k₂ : Fin n ⊕ Fin m} {σ₁ σ₂ : ℝ → ℝ}
    (h : IsWallHeightExchange o W C A u₀ k₁ k₂ σ₁ σ₂) {a b u₁ : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) (h₁ : a + u₁ * (b - a) = u₀) :
    IsWallHeightExchange o W (fun u => C (a + u * (b - a))) (fun u => A (a + u * (b - a)))
      u₁ k₁ k₂ (fun u => σ₁ (a + u * (b - a))) fun u => σ₂ (a + u * (b - a)) := by
  subst h₁
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, a + u * (b - a) ∈ Icc (0 : ℝ) 1 := fun u hu =>
    Icc_subset_Icc ha hb (add_mul_sub_mem_Icc hab.le hu)
  have hne : ∀ u, u ≠ u₁ → a + u * (b - a) ≠ a + u₁ * (b - a) := fun u hu heq =>
    hu (mul_right_cancel₀ (sub_pos.2 hab).ne' (add_left_cancel heq))
  have hτ : ContDiff ℝ ∞ fun u : ℝ => a + u * (b - a) :=
    contDiff_const.add (contDiff_id.mul contDiff_const)
  exact
    { mem := hu₁
      good := fun u hu hu' => h.good _ (hmem u hu) (hne u hu')
      transverse := h.transverse
      contDiff := ⟨h.contDiff.1.comp hτ, h.contDiff.2.comp hτ⟩
      wall := fun u hu => h.wall _ (hmem u hu)
      ne := h.ne
      component := h.component
      height_eq := h.height_eq
      speed := deriv_comp_add_mul_sub_ne_zero
        (g := fun u => (core (C u) (A u) k₁ (σ₁ u)).2 - (core (C u) (A u) k₂ (σ₂ u)).2) hab
        h.speed
      unique := h.unique }

/-- The cores of a wall step are in good position at all times but at most one, which is
strictly inside the family. -/
theorem IsWallStep.exists_forall_ne_isCoreGood (h : IsWallStep o W X C A) :
    ∃ u₀ ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, u ≠ u₀ → IsCoreGood o W (C u) (A u) := by
  rcases h.2 with hgood | ⟨e, ψ, u₀, k, s₀, -, -, hev⟩ | ⟨u₀, k₁, k₂, σ₁, σ₂, hev⟩
  · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun u hu _ => hgood u hu⟩
  · exact ⟨u₀, hev.mem, hev.good⟩
  · exact ⟨u₀, hev.mem, hev.good⟩

/-- **Pieces of a wall step.**  The piece of a wall step between two times at which the cores
are in good position is a wall step. -/
theorem IsWallStep.piece (h : IsWallStep o W X C A) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (hga : IsCoreGood o W (C a) (A a)) (hgb : IsCoreGood o W (C b) (A b)) :
    IsWallStep o W X (fun u => C (a + u * (b - a))) fun u => A (a + u * (b - a)) := by
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, a + u * (b - a) ∈ Icc (0 : ℝ) 1 := fun u hu =>
    Icc_subset_Icc ha hb (add_mul_sub_mem_Icc hab.le hu)
  have hfam := h.1.piece ha hab.le hb
  have hba : 0 < b - a := sub_pos.2 hab
  -- an exceptional time which is not strictly inside the piece is not a time of the piece
  have key : ∀ u₀ : ℝ, (∀ u ∈ Icc (0 : ℝ) 1, u ≠ u₀ → IsCoreGood o W (C u) (A u)) →
      ¬IsCoreGood o W (C u₀) (A u₀) →
      (∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (C (a + u * (b - a))) (A (a + u * (b - a)))) ∨
        ((u₀ - a) / (b - a) ∈ Ioo (0 : ℝ) 1 ∧ a + (u₀ - a) / (b - a) * (b - a) = u₀) := by
    intro u₀ hgood hbad
    by_cases hin : a < u₀ ∧ u₀ < b
    · exact Or.inr ⟨⟨div_pos (sub_pos.2 hin.1) hba, (div_lt_one hba).2 (by linarith [hin.2])⟩,
        by rw [div_mul_cancel₀ _ hba.ne']; ring⟩
    · refine Or.inl fun u hu => hgood _ (hmem u hu) fun heq => hin ?_
      have h1 := add_mul_sub_mem_Icc hab.le hu
      rw [heq] at h1
      exact ⟨lt_of_le_of_ne h1.1 fun h' => hbad (h' ▸ hga),
        lt_of_le_of_ne h1.2 fun h' => hbad (h' ▸ hgb)⟩
  rcases h.2 with hgood | ⟨e, ψ, u₀, k, s₀, hψ, hl, hev⟩ | ⟨u₀, k₁, k₂, σ₁, σ₂, hev⟩
  · exact ⟨hfam, Or.inl fun u hu => hgood _ (hmem u hu)⟩
  · rcases key u₀ hev.good fun hg => hev.not_isCoreTransverse hψ hg.1 with hgood | ⟨h1, h2⟩
    · exact ⟨hfam, Or.inl hgood⟩
    · exact ⟨hfam, Or.inr (Or.inl ⟨e, ψ, _, k, s₀, hψ,
        IsLocalTangleFamilyOn.piece hl ha hab.le hb, hev.piece ha hab hb h1 h2⟩)⟩
  · rcases key u₀ hev.good fun hg => hev.not_hasDistinctWallHeights hg.2 with hgood | ⟨h1, h2⟩
    · exact ⟨hfam, Or.inl hgood⟩
    · exact ⟨hfam, Or.inr (Or.inr ⟨_, k₁, k₂, _, _, hev.piece ha hab hb h1 h2⟩)⟩

/-! ### The chain of the straightened pieces -/

/-- **A wall step which can be straightened near every time is the chain of its pieces, which
can be straightened.**  Let `(C, A)` be a wall step such that near every time `u₀` there is a
jointly smooth family `(C', A')` with the same cores which, at the times of `[0, 1]` at distance
at most `δ` from `u₀`, consists of germs of tangles, vertical at the wall, framings in the class
of the given ones, and whose transversals are stationary where those of `(C, A)` are.  Then
`(C, A)` is a chain of wall steps, its pieces between the times of a subdivision, each of which
has a wall step with the same cores which is vertical at the wall at all times, moves where the
piece does, and whose two ends are framings in the class of the two ends of the piece. -/
theorem IsWallStep.isChain_piece_isVerticalAtWall_of_near (hG : IsWallStep o W X C A)
    (hnear : ∀ u₀ ∈ Icc (0 : ℝ) 1, ∃ δ > 0,
      ∃ (C' : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A' : ℝ → Fin m → ℝ × ℝ → S × ℝ),
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ × ℝ => C' q.1 i q.2) ∧
      (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × ℝ × ℝ => A' q.1 j q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ))) ∧
      (∀ u, core (C' u) (A' u) = core (C u) (A u)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, |u - u₀| ≤ δ → IsTangleGerm I X (C' u) (A' u) ∧
        IsVerticalAtWall o W (C' u) (A' u) ∧ FramingHomotopic I X (C u) (C' u) (A u) (A' u)) ∧
      ∀ u u' k, ∀ s ∈ coreDom (n := n) (m := m) k,
        (∀ t, Sum.elim (C u) (A u) k (s, t) = Sum.elim (C u') (A u') k (s, t)) →
        ∀ t, Sum.elim (C' u) (A' u) k (s, t) = Sum.elim (C' u') (A' u') k (s, t)) :
    IsChain (fun K L =>
      (∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ K = (fun u => C (a + u * (b - a))) ∧
        L = fun u => A (a + u * (b - a))) ∧
      IsWallStep o W X K L ∧
      ∃ (K' : ℝ → Fin n → ℝ × ℝ → S × ℝ) (L' : ℝ → Fin m → ℝ × ℝ → S × ℝ),
        IsWallStep o W X K' L' ∧ (∀ u ∈ Icc (0 : ℝ) 1, SameCores (K' u) (K u) (L' u) (L u)) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (K' u) (L' u)) ∧
        (∀ e, IsLocalTangleFamily e K L → IsLocalTangleFamily e K' L') ∧
        FramingHomotopic I X (K 0) (K' 0) (L 0) (L' 0) ∧
        FramingHomotopic I X (K 1) (K' 1) (L 1) (L' 1))
      (C 0) (C 1) (A 0) (A 1) := by
  obtain ⟨u₀, hu₀, hgood⟩ := hG.exists_forall_ne_isCoreGood
  choose δ hδ C' A' hC' hA' hcore hger hstat using hnear
  -- a subdivision into equal parts, subordinate to the balls of the local straightenings,
  -- which avoids the exceptional time
  obtain ⟨M, hM, hne, hsub⟩ := exists_nat_forall_Icc_subset
    (U := fun x : Icc (0 : ℝ) 1 => Metric.ball (x : ℝ) (δ x x.2)) (fun _ => Metric.isOpen_ball)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ x hx)⟩) hu₀
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hgoodk : ∀ k ≤ M, IsCoreGood o W (C ((k : ℝ) / M)) (A ((k : ℝ) / M)) := fun k hk =>
    hgood _ ⟨by positivity, (div_le_one hMpos).2 (Nat.cast_le.2 hk)⟩ (hne k)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨M, fun k u => C ((k : ℝ) / M + u * ((k + 1 : ℝ) / M - (k : ℝ) / M)),
    fun k u => A ((k : ℝ) / M + u * ((k + 1 : ℝ) / M - (k : ℝ) / M)), ?_, ?_, ?_, ?_,
    fun k hk => ⟨?_, ?_, ?_⟩⟩
  · exact congrArg C (by simp)
  · exact congrArg A (by simp)
  · exact congrArg C (by simp [div_self hMpos.ne'])
  · exact congrArg A (by simp [div_self hMpos.ne'])
  · exact congrArg C (by push_cast; ring)
  · exact congrArg A (by push_cast; ring)
  · -- the piece between two consecutive times of the subdivision
    have ha : (0 : ℝ) ≤ (k : ℝ) / M := by positivity
    have hab : (k : ℝ) / M < (k + 1 : ℝ) / M := div_lt_div_of_pos_right (lt_add_one _) hMpos
    have hb : (k + 1 : ℝ) / M ≤ 1 := (div_le_one hMpos).2 (by exact_mod_cast hk)
    have hgb : IsCoreGood o W (C ((k + 1 : ℝ) / M)) (A ((k + 1 : ℝ) / M)) := by
      have := hgoodk (k + 1) hk
      rwa [Nat.cast_succ] at this
    have hpiece := hG.piece ha hab hb (hgoodk k hk.le) hgb
    refine ⟨⟨_, _, ha, hab.le, hb, rfl, rfl⟩, hpiece, ?_⟩
    -- the local straightening whose ball contains the piece
    obtain ⟨x, hx⟩ := hsub k hk
    have hmem : ∀ u ∈ Icc (0 : ℝ) 1,
        (k : ℝ) / M + u * ((k + 1 : ℝ) / M - (k : ℝ) / M) ∈ Icc (0 : ℝ) 1 := fun u hu =>
      Icc_subset_Icc ha hb (add_mul_sub_mem_Icc hab.le hu)
    have hdist : ∀ u ∈ Icc (0 : ℝ) 1,
        |(k : ℝ) / M + u * ((k + 1 : ℝ) / M - (k : ℝ) / M) - x| ≤ δ x x.2 := fun u hu => by
      have := hx (add_mul_sub_mem_Icc hab.le hu)
      rw [Metric.mem_ball, Real.dist_eq] at this
      exact this.le
    have hτ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun q : ℝ × ℝ × ℝ =>
        ((k : ℝ) / M + q.1 * ((k + 1 : ℝ) / M - (k : ℝ) / M), q.2) :=
      contMDiff_iff_contDiff.2
        ((contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd)
    have hfam : IsTangleGermFamily I X
        (fun u => C' x x.2 ((k : ℝ) / M + u * ((k + 1 : ℝ) / M - (k : ℝ) / M)))
        fun u => A' x x.2 ((k : ℝ) / M + u * ((k + 1 : ℝ) / M - (k : ℝ) / M)) :=
      ⟨fun i => (hC' x x.2 i).comp hτ,
        fun j => (hA' x x.2 j).comp hτ.contMDiffOn fun q hq => ⟨mem_univ _, hq.2⟩,
        fun u hu => (hger x x.2 _ (hmem u hu) (hdist u hu)).1⟩
    have hsame : ∀ u ∈ Icc (0 : ℝ) 1, SameCores
        (C' x x.2 ((k : ℝ) / M + u * ((k + 1 : ℝ) / M - (k : ℝ) / M)))
        (C ((k : ℝ) / M + u * ((k + 1 : ℝ) / M - (k : ℝ) / M)))
        (A' x x.2 ((k : ℝ) / M + u * ((k + 1 : ℝ) / M - (k : ℝ) / M)))
        (A ((k : ℝ) / M + u * ((k + 1 : ℝ) / M - (k : ℝ) / M))) := fun u _ k' s _ =>
      congrFun (congrFun (hcore x x.2 _) k') s
    have hloc : ∀ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)),
        IsLocalTangleFamily e
          (fun u => C ((k : ℝ) / M + u * ((k + 1 : ℝ) / M - (k : ℝ) / M)))
          (fun u => A ((k : ℝ) / M + u * ((k + 1 : ℝ) / M - (k : ℝ) / M))) →
        IsLocalTangleFamily e
          (fun u => C' x x.2 ((k : ℝ) / M + u * ((k + 1 : ℝ) / M - (k : ℝ) / M)))
          fun u => A' x x.2 ((k : ℝ) / M + u * ((k + 1 : ℝ) / M - (k : ℝ) / M)) := by
      intro e he k' s hs
      rcases he k' s hs with hst | hD
      · exact Or.inl fun u hu => hstat x x.2 _ _ k' s hs (hst u hu)
      · refine Or.inr fun u hu => ?_
        have := hD u hu
        rwa [← hsame u hu k' s hs] at this
    exact ⟨_, _, hpiece.of_sameCores_on hfam hsame hloc, hsame,
      fun u hu => (hger x x.2 _ (hmem u hu) (hdist u hu)).2.1, hloc,
      (hger x x.2 _ (hmem 0 h0) (hdist 0 h0)).2.2, (hger x x.2 _ (hmem 1 h1) (hdist 1 h1)).2.2⟩

/-- **A wall step which can be straightened near every time is a chain of wall steps which can
be straightened.**  Let `(C, A)` be a wall step such that near every time `u₀` there is a
jointly smooth family `(C', A')` with the same cores which, at the times of `[0, 1]` at distance
at most `δ` from `u₀`, consists of germs of tangles, vertical at the wall, framings in the class
of the given ones, and whose transversals are stationary where those of `(C, A)` are.  Then
`(C, A)` is a chain of wall steps each of which has a wall step with the same cores which is
vertical at the wall at all times, moves where it does, and whose two ends are framings in the
class of its two ends. -/
theorem IsWallStep.isChain_isVerticalAtWall_of_near (hG : IsWallStep o W X C A)
    (hnear : ∀ u₀ ∈ Icc (0 : ℝ) 1, ∃ δ > 0,
      ∃ (C' : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A' : ℝ → Fin m → ℝ × ℝ → S × ℝ),
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ × ℝ => C' q.1 i q.2) ∧
      (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × ℝ × ℝ => A' q.1 j q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ))) ∧
      (∀ u, core (C' u) (A' u) = core (C u) (A u)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, |u - u₀| ≤ δ → IsTangleGerm I X (C' u) (A' u) ∧
        IsVerticalAtWall o W (C' u) (A' u) ∧ FramingHomotopic I X (C u) (C' u) (A u) (A' u)) ∧
      ∀ u u' k, ∀ s ∈ coreDom (n := n) (m := m) k,
        (∀ t, Sum.elim (C u) (A u) k (s, t) = Sum.elim (C u') (A u') k (s, t)) →
        ∀ t, Sum.elim (C' u) (A' u) k (s, t) = Sum.elim (C' u') (A' u') k (s, t)) :
    IsChain (fun K L => IsWallStep o W X K L ∧
      ∃ (K' : ℝ → Fin n → ℝ × ℝ → S × ℝ) (L' : ℝ → Fin m → ℝ × ℝ → S × ℝ),
        IsWallStep o W X K' L' ∧ (∀ u ∈ Icc (0 : ℝ) 1, SameCores (K' u) (K u) (L' u) (L u)) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (K' u) (L' u)) ∧
        (∀ e, IsLocalTangleFamily e K L → IsLocalTangleFamily e K' L') ∧
        FramingHomotopic I X (K 0) (K' 0) (L 0) (L' 0) ∧
        FramingHomotopic I X (K 1) (K' 1) (L 1) (L' 1))
      (C 0) (C 1) (A 0) (A 1) :=
  (hG.isChain_piece_isVerticalAtWall_of_near hnear).mono fun _ _ h => h.2

end Skein.KRel
