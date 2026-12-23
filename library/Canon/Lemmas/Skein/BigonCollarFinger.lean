/-
The collar of a germ of a tangle of the bigon with one arc kept.
-/
import Canon.Lemmas.Skein.BigonCollarFamily
import Canon.Lemmas.Skein.BigonGermValue
import Canon.Lemmas.Skein.BigonWallArc.Snoc

/-!
# The collar of a germ with one arc kept

A germ of a tangle of the thickened strip may carry an arc which is to stay where it is while
the rest of the germ is collared: a small arc `φ` near one of the two walls `x = e`, both of
whose ends lie on this wall.  If the core of `φ` stays within the distance `r < 1/2` of its
wall and no other core point with the second coordinate and the height of a core point of `φ`
is that near to the wall, then for small widths the collars of the other components together
with `φ` form a family of germs: `Skein.Bigon.exists_collarWidth_snoc`.

The tool is a general statement on germs: the other components of a germ with a last arc may
be replaced by a germ with the same ends whose cores do not meet the core of the last arc
(`Skein.KRel.IsTangleGerm.snoc_of_ends_eq`).
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace KRel

section Snoc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ}
  {φ : ℝ × ℝ → S × ℝ}

/-- **A germ with the last arc of another germ.**  Let `(c, a, φ)` be a germ and `(c', a')` a
germ whose arcs have the ends of the arcs `a`.  If the core of `φ` meets no core of `(c', a')`,
then `(c', a', φ)` is a germ. -/
theorem IsTangleGerm.snoc_of_ends_eq
    (h : IsTangleGerm I X c (Fin.snoc (α := fun _ => ℝ × ℝ → S × ℝ) a φ))
    (h' : IsTangleGerm I X c' a')
    (hend : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), a' j (t, 0) = a j (t, 0))
    (hc : ∀ i s, ∀ t ∈ Icc (0 : ℝ) 1, c' i (s, 0) ≠ φ (t, 0))
    (ha : ∀ j, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, a' j (τ, 0) ≠ φ (t, 0)) :
    IsTangleGerm I X c' (Fin.snoc (α := fun _ => ℝ × ℝ → S × ℝ) a' φ) where
  closed := h'.closed
  contMDiffOn j := by
    induction j using Fin.lastCases with
    | last => simpa using h.contMDiffOn (Fin.last m)
    | cast j => simpa using h'.contMDiffOn j
  injective_mfderivWithin j t ht := by
    induction j using Fin.lastCases with
    | last =>
      have h1 := h.injective_mfderivWithin (Fin.last m) t ht
      rw [Fin.snoc_last] at h1 ⊢
      exact h1
    | cast j =>
      rw [Fin.snoc_castSucc]
      exact h'.injective_mfderivWithin j t ht
  arc_injective j j' t ht t' ht' heq := by
    induction j using Fin.lastCases with
    | last =>
      induction j' using Fin.lastCases with
      | last =>
        exact h.arc_injective (Fin.last m) (Fin.last m) t ht t' ht' (by simpa using heq)
      | cast j' => exact absurd (by simpa using heq.symm) (ha j' t' ht' t ht)
    | cast j =>
      induction j' using Fin.lastCases with
      | last => exact absurd (by simpa using heq) (ha j t ht t' ht')
      | cast j' =>
        have h1 := h'.arc_injective j j' t ht t' ht' (by simpa using heq)
        exact ⟨congrArg Fin.castSucc h1.1, h1.2⟩
  closed_ne_arc i s j t ht := by
    induction j using Fin.lastCases with
    | last => simpa using hc i s t ht
    | cast j => simpa using h'.closed_ne_arc i s j t ht
  mem_boundary_iff j t ht s := by
    induction j using Fin.lastCases with
    | last => simpa using h.mem_boundary_iff (Fin.last m) t ht s
    | cast j => simpa using h'.mem_boundary_iff j t ht s
  end_vertical j t ht s := by
    induction j using Fin.lastCases with
    | last => simpa using h.end_vertical (Fin.last m) t ht s
    | cast j => simpa using h'.end_vertical j t ht s
  end_upward j t ht := by
    induction j using Fin.lastCases with
    | last => simpa using h.end_upward (Fin.last m) t ht
    | cast j => simpa using h'.end_upward j t ht
  end_height j j' t ht t' ht' hcc hh := by
    induction j using Fin.lastCases with
    | last =>
      induction j' using Fin.lastCases with
      | last =>
        exact h.end_height (Fin.last m) (Fin.last m) t ht t' ht' (by simpa using hcc)
          (by simpa using hh)
      | cast j' =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc, hend j' t' ht'] at hcc hh
        exact h.end_height (Fin.last m) j'.castSucc t ht t' ht' (by simpa using hcc)
          (by simpa using hh)
    | cast j =>
      induction j' using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc, hend j t ht] at hcc hh
        exact h.end_height j.castSucc (Fin.last m) t ht t' ht' (by simpa using hcc)
          (by simpa using hh)
      | cast j' =>
        have h1 := h'.end_height j j' t ht t' ht' (by simpa using hcc) (by simpa using hh)
        exact ⟨congrArg Fin.castSucc h1.1, h1.2⟩

end Snoc

end KRel

namespace Bigon

open KRel

/-! ### The squeeze and the distance to a wall -/

/-- The squeeze does not bring a point of the strip, slid away from the wall `x = e` or not at
all, to a distance `≤ r` of this wall, if the distance was larger than `r` and `r < 1/2`. -/
private theorem lt_abs_squeeze_sub {ϑ r e x σ : ℝ} (hϑ : 0 ≤ ϑ) (hr : r < 1 / 2)
    (he : e = 0 ∨ e = 1) (hx : x ∈ Icc (0 : ℝ) 1) (hσ : (1 - 2 * e) * σ ≤ 0)
    (h : r < |x - e|) : r < |squeeze ϑ (x - ϑ * σ) - e| := by
  have hpos : 0 < 1 + 2 * ϑ := by linarith
  have h2 : 0 ≤ ϑ * (1 - 2 * r) := mul_nonneg hϑ (by linarith)
  rcases he with rfl | rfl
  · rw [sub_zero, abs_of_nonneg hx.1] at h
    have hσ' : σ ≤ 0 := by linarith
    have h3 : ϑ * σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hϑ hσ'
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    rw [sub_zero, squeeze, lt_div_iff₀ hpos]
    nlinarith
  · rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.2])] at h
    have hσ' : 0 ≤ σ := by linarith
    have h3 : 0 ≤ ϑ * σ := mul_nonneg hϑ hσ'
    refine lt_of_lt_of_le ?_ (neg_le_abs _)
    have e1 : -(squeeze ϑ (x - ϑ * σ) - 1) = (1 - x + ϑ * σ + ϑ) / (1 + 2 * ϑ) := by
      rw [squeeze]
      field_simp
      ring
    rw [e1, lt_div_iff₀ hpos]
    nlinarith

/-- The shift of an end of an arc is away from the wall `x = e` if the end lies on the other
wall. -/
private theorem wall_mul_shift_nonpos {e x s : ℝ} (he : e = 0 ∨ e = 1) (hx : x = 0 ∨ x = 1)
    (hs : 0 ≤ s) (h : s ≠ 0 → x ≠ e) : (1 - 2 * e) * (s * (1 - 2 * x)) ≤ 0 := by
  rcases he with rfl | rfl <;> rcases hx with rfl | rfl
  · have hs0 : s = 0 := by
      by_contra h'
      exact h h' rfl
    simp [hs0]
  · linarith
  · linarith
  · have hs0 : s = 0 := by
      by_contra h'
      exact h h' rfl
    simp [hs0]

/-- If the point `g b` of a path is not a point of the compact path `f`, then neither are the
points of `g` near `b`. -/
private theorem exists_pos_forall_ne_of_ne {g f : ℝ → ℝ × ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hf : ContinuousOn f (Icc 0 1)) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, g b ≠ f t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ τ ∈ Icc (0 : ℝ) 1, |τ - b| ≤ ε → ∀ t ∈ Icc (0 : ℝ) 1, g τ ≠ f t := by
  have hK : IsClosed (f '' Icc (0 : ℝ) 1) := (isCompact_Icc.image_of_continuousOn hf).isClosed
  have hmem : g b ∈ (f '' Icc (0 : ℝ) 1)ᶜ := fun ⟨t, ht, heq⟩ => hne t ht heq.symm
  have hev : ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] b, g τ ∈ (f '' Icc (0 : ℝ) 1)ᶜ :=
    (hg b hb).eventually (hK.isOpen_compl.mem_nhds hmem)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨ε / 2, half_pos hε, fun τ hτ hd t ht heq => ?_⟩
  have hτ' : τ ∈ Metric.ball b ε ∩ Icc (0 : ℝ) 1 :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq]; linarith, hτ⟩
  exact hball hτ' ⟨t, ht, heq.symm⟩

/-! ### The collar with one arc kept -/

/-- **The collar of a germ with one arc kept.**  Let `(c, a, φ)` be a germ of a tangle of the
thickened strip such that the core of the last arc `φ` stays within the distance `r < 1/2` of
the wall `x = e`, while every point of another core which has the second coordinate and the
height of a point of the core of `φ` has a distance larger than `r` from this wall.  Then for
small widths the collars of `(c, a)` together with `φ` form a family of germs, along every
smooth path of widths and collar times. -/
theorem exists_collarWidth_snoc {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {φ : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (h : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c
      (Fin.snoc (α := fun _ => ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) a φ))
    {e r : ℝ} (he : e = 0 ∨ e = 1) (hr : r < 1 / 2)
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, |((φ (t, 0)).1.1 : ℝ) - e| ≤ r)
    (hc : ∀ i s, ∀ t ∈ Icc (0 : ℝ) 1, (c i (s, 0)).1.2 = (φ (t, 0)).1.2 →
      (c i (s, 0)).2 = (φ (t, 0)).2 → r < |((c i (s, 0)).1.1 : ℝ) - e|)
    (ha : ∀ j, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (a j (τ, 0)).1.2 = (φ (t, 0)).1.2 →
      (a j (τ, 0)).2 = (φ (t, 0)).2 → r < |((a j (τ, 0)).1.1 : ℝ) - e|) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ ϑ : ℝ → ℝ, ContDiff ℝ ∞ δ → ContDiff ℝ ∞ ϑ →
      (∀ v, δ v ∈ Ioc 0 δ₀) → (∀ v, ϑ v ∈ Icc (0 : ℝ) 1) →
      IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
        (fun v i => collarClosed (ϑ v) (c i))
        (fun v => Fin.snoc (α := fun _ => ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
          (fun j => collarArc (δ v) (ϑ v) (a j)) φ) := by
  have h0 : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a := IsTangleGerm.init_of_snoc h
  have hφs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ φ
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
    simpa using h.contMDiffOn (Fin.last m)
  have hr0 : 0 ≤ r := (abs_nonneg _).trans (hφ 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨δ₁, hδ₁, hδ₁1, hfam⟩ := exists_collarWidth h0.isTangleGermFamily_const
  -- the second coordinate and the height along the cores
  have hcore : ∀ {f : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ},
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ f
        (Icc (0 : ℝ) 1 ×ˢ univ) →
      ContinuousOn (fun τ : ℝ => ((f (τ, 0)).1.2, (f (τ, 0)).2)) (Icc 0 1) := by
    intro f hf
    have h1 : ContinuousOn (fun τ : ℝ => f (τ, 0)) (Icc 0 1) :=
      hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => ⟨ht, mem_univ _⟩
    exact ((continuous_snd.comp continuous_fst).prodMk continuous_snd).comp_continuousOn h1
  -- near the ends on the wall of `φ` the arcs avoid the shadow of `φ`
  have hnear : ∀ j, ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ ({0, 1} : Set ℝ), ((a j (b, 0)).1.1 : ℝ) = e →
      ∀ τ ∈ Icc (0 : ℝ) 1, |τ - b| ≤ ε → ∀ t ∈ Icc (0 : ℝ) 1,
        ((a j (τ, 0)).1.2, (a j (τ, 0)).2) ≠ ((φ (t, 0)).1.2, (φ (t, 0)).2) := by
    intro j
    have key : ∀ b ∈ ({0, 1} : Set ℝ), ∃ ε : ℝ, 0 < ε ∧ (((a j (b, 0)).1.1 : ℝ) = e →
        ∀ τ ∈ Icc (0 : ℝ) 1, |τ - b| ≤ ε → ∀ t ∈ Icc (0 : ℝ) 1,
          ((a j (τ, 0)).1.2, (a j (τ, 0)).2) ≠ ((φ (t, 0)).1.2, (φ (t, 0)).2)) := by
      intro b hb
      by_cases hbe : ((a j (b, 0)).1.1 : ℝ) = e
      · have hb01 : b ∈ Icc (0 : ℝ) 1 := by
          rcases hb with rfl | rfl
          · exact ⟨le_rfl, zero_le_one⟩
          · exact ⟨zero_le_one, le_rfl⟩
        obtain ⟨ε, hε, hε'⟩ := exists_pos_forall_ne_of_ne (hcore (h0.contMDiffOn j))
          (hcore hφs) hb01 (fun t ht heq => by
            have hlt := ha j b hb01 t ht (Prod.mk.inj heq).1 (Prod.mk.inj heq).2
            rw [hbe, sub_self, abs_zero] at hlt
            exact absurd hlt (not_lt.2 hr0))
        exact ⟨ε, hε, fun _ => hε'⟩
      · exact ⟨1, one_pos, fun h' => absurd h' hbe⟩
    obtain ⟨ε₀, hε₀, h0'⟩ := key 0 (Or.inl rfl)
    obtain ⟨ε₁, hε₁, h1'⟩ := key 1 (Or.inr rfl)
    refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, ?_⟩
    rintro b (rfl | rfl) hbe τ hτ hd
    · exact h0' hbe τ hτ (hd.trans (min_le_left _ _))
    · exact h1' hbe τ hτ (hd.trans (min_le_right _ _))
  choose ε hε hnear' using hnear
  obtain ⟨δ₂, hδ₂, hδ₂le⟩ : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ j, δ₂ ≤ ε j := by
    rcases isEmpty_or_nonempty (Fin m) with hm | hm
    · exact ⟨1, one_pos, fun j => isEmptyElim j⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min ε
      exact ⟨ε j₀, hε j₀, hj₀⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (min_le_left _ _).trans hδ₁1,
    fun δ ϑ hδ hϑ hδmem hϑmem => ⟨fun i => ?_, fun j => ?_, fun v _ => ?_⟩⟩
  · exact contMDiff_collarClosed_family (C := fun _ => c i)
      ((h.closed.1 i).comp contDiff_snd.contMDiff) hϑ (υ := fun _ => 0) contDiff_const
  · induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact hφs.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2
    | cast j =>
      simp only [Fin.snoc_castSucc]
      exact contMDiffOn_collarArc_family (A := fun _ => a j)
        ((h0.contMDiffOn j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2) hδ hϑ
        (υ := fun _ => 0) contDiff_const
        fun v => ⟨(hδmem v).1.le, (hδmem v).2.trans ((min_le_left _ _).trans hδ₁1)⟩
  · have hd1 : δ v ∈ Ioc 0 δ₁ := ⟨(hδmem v).1, (hδmem v).2.trans (min_le_left _ _)⟩
    have hd2 : δ v ≤ δ₂ := (hδmem v).2.trans (min_le_right _ _)
    have hd01 : δ v ∈ Icc (0 : ℝ) 1 := ⟨hd1.1.le, hd1.2.trans hδ₁1⟩
    have hϑ0 : 0 ≤ Real.smoothTransition (2 * ϑ v - 1) := Real.smoothTransition.nonneg _
    have hG : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
        (fun i => collarClosed (ϑ v) (c i)) (fun j => collarArc (δ v) (ϑ v) (a j)) :=
      (hfam (fun _ => δ v) (fun _ => ϑ v) (fun _ => 0) contDiff_const contDiff_const
        contDiff_const (fun _ => hd1) (fun _ => hϑmem v)
        fun _ => ⟨le_rfl, zero_le_one⟩).isTangleGerm (u := 0) ⟨le_rfl, zero_le_one⟩
    refine h.snoc_of_ends_eq hG (fun j t ht => collarArc_apply_end (δ v) (ϑ v) (a j) ht rfl)
      (fun i s t ht heq => ?_) (fun j τ hτ t ht heq => ?_)
    · -- a closed core
      have hco := congrArg coords heq
      rw [coords_collarClosed] at hco
      have e1 : (c i (s, 0)).1.2 = (φ (t, 0)).1.2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hco
      have e2 : (c i (s, 0)).2 = (φ (t, 0)).2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hco
      have e0 : squeeze (Real.smoothTransition (2 * ϑ v - 1)) ((c i (s, 0)).1.1 : ℝ) =
          ((φ (t, 0)).1.1 : ℝ) := congrArg Prod.fst hco
      have hlt := lt_abs_squeeze_sub (σ := 0) hϑ0 hr he (c i (s, 0)).1.1.2 (by simp)
        (hc i s t ht e1 e2)
      rw [mul_zero, sub_zero, e0] at hlt
      exact absurd hlt (not_lt.2 (hφ t ht))
    · -- the core of an arc
      have hco := congrArg coords heq
      rw [coords_collarArc (δ v) (ϑ v) (a j) hτ 0] at hco
      have hκ : collarParam (δ v) (ϑ v) τ ∈ Icc (0 : ℝ) 1 := collarParam_mem hd01 (ϑ v) hτ
      have e1 : (a j (collarParam (δ v) (ϑ v) τ, 0)).1.2 = (φ (t, 0)).1.2 := by
        simpa [squeezeMap, collarPre, coords] using congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hco
      have e2 : (a j (collarParam (δ v) (ϑ v) τ, 0)).2 = (φ (t, 0)).2 := by
        simpa [squeezeMap, collarPre, coords] using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hco
      have e0 : squeeze (Real.smoothTransition (2 * ϑ v - 1))
          (((a j (collarParam (δ v) (ϑ v) τ, 0)).1.1 : ℝ) -
            Real.smoothTransition (2 * ϑ v - 1) * collarSlide (a j) τ) =
          ((φ (t, 0)).1.1 : ℝ) := by
        simpa [squeezeMap, collarPre, coords] using congrArg Prod.fst hco
      have hfar := ha j _ hκ t ht e1 e2
      suffices hσ : ∃ σ : ℝ, Real.smoothTransition (2 * ϑ v - 1) * collarSlide (a j) τ =
          Real.smoothTransition (2 * ϑ v - 1) * σ ∧ (1 - 2 * e) * σ ≤ 0 by
        obtain ⟨σ, hσ1, hσ2⟩ := hσ
        have hlt := lt_abs_squeeze_sub hϑ0 hr he
          (a j (collarParam (δ v) (ϑ v) τ, 0)).1.1.2 hσ2 hfar
        rw [← hσ1, e0] at hlt
        exact absurd hlt (not_lt.2 (hφ t ht))
      rcases le_or_gt (ϑ v) (1 / 2) with hθ | hθ
      · refine ⟨0, ?_, by simp⟩
        rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
      · refine ⟨collarSlide (a j) τ, rfl, ?_⟩
        have hx0 : ((a j (0, 0)).1.1 : ℝ) = 0 ∨ ((a j (0, 0)).1.1 : ℝ) = 1 :=
          (mem_boundary_iff_coords_fst _).1
            ((h0.mem_boundary_iff j 0 ⟨le_rfl, zero_le_one⟩ 0).2 (Or.inl rfl))
        have hx1 : ((a j (1, 0)).1.1 : ℝ) = 0 ∨ ((a j (1, 0)).1.1 : ℝ) = 1 :=
          (mem_boundary_iff_coords_fst _).1
            ((h0.mem_boundary_iff j 1 ⟨zero_le_one, le_rfl⟩ 0).2 (Or.inr rfl))
        have hA : collarShift τ ≠ 0 → ((a j (0, 0)).1.1 : ℝ) ≠ e := by
          intro hs hxe
          have hτ4 : τ ≤ 1 / 4 := by
            by_contra hcon
            exact hs (collarShift_of_ge (not_le.1 hcon).le)
          refine hnear' j 0 (Or.inl rfl) hxe _ hκ ?_ t ht (Prod.ext e1 e2)
          rw [sub_zero, abs_of_nonneg hκ.1]
          exact (collarParam_le_of_le hd01 hθ.le hτ.1 hτ4).trans (hd2.trans (hδ₂le j))
        have hB : collarShift (1 - τ) ≠ 0 → ((a j (1, 0)).1.1 : ℝ) ≠ e := by
          intro hs hxe
          have hτ4 : 3 / 4 ≤ τ := by
            by_contra hcon
            exact hs (collarShift_of_ge (by linarith [not_le.1 hcon]))
          refine hnear' j 1 (Or.inr rfl) hxe _ hκ ?_ t ht (Prod.ext e1 e2)
          rw [abs_sub_comm, abs_of_nonneg (by linarith [hκ.2])]
          linarith [le_collarParam_of_ge hd01 hθ.le hτ4 hτ.2, hd2.trans (hδ₂le j)]
        have h0' := wall_mul_shift_nonpos he hx0 (collarShift_mem hτ.1).1 hA
        have h1' := wall_mul_shift_nonpos he hx1
          (collarShift_mem (t := 1 - τ) (by linarith [hτ.2])).1 hB
        rw [collarSlide, mul_add]
        linarith

end Bigon

end Skein
