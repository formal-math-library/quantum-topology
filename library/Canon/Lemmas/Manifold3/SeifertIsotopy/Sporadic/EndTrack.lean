/-
The tracks of the ends of a homotopy in discs round its fixed ends.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.ThreePart

/-!
# Tracks near a fixed end

A homotopy with fixed ends is in a disc round an end at nearby times. A point near the final path
is carried along the homotopy to that path, along it to the foot of the point and on to the point.
Near an end this track stays in the disc, so it has a logarithm there, which counts the turns of
the homotopy round the end.

## Main definitions

* `Manifold3.SeifertIsotopy.pullTrack`

## Main results

* `Manifold3.SeifertIsotopy.IsLevelDisc.exists_end_cut`
* `Manifold3.SeifertIsotopy.pullTrack_mem_image`
* `Manifold3.SeifertIsotopy.continuousOn_pullTrack`
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type}

/-- The point at time `s` of `[0, 3]` on the track from `G (0, e)` by the homotopy `G`, the path
`G (1, ·)` and the tracks `F` to the point `y` with foot `τ y`. -/
def pullTrack (G : ℝ × ℝ → M) (τ : M → ℝ) (F : ℝ × M → M) (s e : ℝ) (y : M) : M :=
  if s ≤ 1 then G (s, e) else if s ≤ 2 then G (1, (2 - s) * e + (s - 1) * τ y) else F (3 - s, y)

theorem pullTrack_zero (G : ℝ × ℝ → M) (τ : M → ℝ) (F : ℝ × M → M) (e : ℝ) (y : M) :
    pullTrack G τ F 0 e y = G (0, e) :=
  if_pos zero_le_one

theorem pullTrack_three (G : ℝ × ℝ → M) (τ : M → ℝ) (F : ℝ × M → M) (e : ℝ) (y : M) :
    pullTrack G τ F 3 e y = F (0, y) := by
  rw [pullTrack, if_neg (by norm_num), if_neg (by norm_num), sub_self]

/-- The track is the same seen from the other end. -/
theorem pullTrack_reflect (G : ℝ × ℝ → M) (τ : M → ℝ) (F : ℝ × M → M) (s e : ℝ) (y : M) :
    pullTrack (fun z => G (z.1, 2 - z.2)) (fun y => 2 - τ y) F s (2 - e) y =
      pullTrack G τ F s e y := by
  have he : 2 - ((2 - s) * (2 - e) + (s - 1) * (2 - τ y)) = (2 - s) * e + (s - 1) * τ y := by ring
  simp only [pullTrack, sub_sub_cancel, he]

/-- The times on the middle of a track. -/
theorem middle_mem_Icc {e₀ e₂ s e e' : ℝ} (hs : s ∈ Icc (1 : ℝ) 2) (he : e ∈ Icc e₀ e₂)
    (he' : e' ∈ Icc e₀ e₂) : (2 - s) * e + (s - 1) * e' ∈ Icc e₀ e₂ :=
  convex_Icc e₀ e₂ he he' (sub_nonneg.2 hs.2) (sub_nonneg.2 hs.1) (by ring)

variable [TopologicalSpace M]

theorem continuousOn_pullTrack {G : ℝ × ℝ → M} {τ : M → ℝ} {F : ℝ × M → M} {N : Set M}
    {e₀ e₂ : ℝ} (hG : ContinuousOn G (Icc 0 1 ×ˢ Icc (-1) 3)) (hτ : Continuous τ)
    (hI : Icc e₀ e₂ ⊆ Icc (-1) 3) (hτI : ∀ y, τ y ∈ Icc e₀ e₂)
    (hF : ContinuousOn F (Icc 0 1 ×ˢ N)) (hF1 : ∀ y ∈ N, F (1, y) = G (1, τ y))
    {S : Set (ℝ × ℝ)} (hS : IsClosed S) {σ e : ℝ × ℝ → ℝ} {y : ℝ × ℝ → M} (hσ : Continuous σ)
    (he : Continuous e) (hy : ContinuousOn y S)
    (hmem : ∀ p ∈ S, σ p ∈ Icc (0 : ℝ) 3 ∧ e p ∈ Icc e₀ e₂ ∧ y p ∈ N) :
    ContinuousOn (fun p => pullTrack G τ F (σ p) (e p) (y p)) S := by
  set P₁ := S ∩ {p | σ p ≤ 1}
  set P₂ := S ∩ {p | 1 ≤ σ p ∧ σ p ≤ 2}
  set P₃ := S ∩ {p | 2 ≤ σ p}
  have hcov : S ⊆ P₁ ∪ P₂ ∪ P₃ := fun p hp => by
    rcases le_total (σ p) 1 with h1 | h1
    · exact Or.inl (Or.inl ⟨hp, h1⟩)
    rcases le_total (σ p) 2 with h2 | h2
    · exact Or.inl (Or.inr ⟨hp, h1, h2⟩)
    · exact Or.inr ⟨hp, h2⟩
  have hc₁ : IsClosed P₁ := hS.inter (isClosed_le hσ continuous_const)
  have hc₂ : IsClosed P₂ :=
    hS.inter ((isClosed_le continuous_const hσ).inter (isClosed_le hσ continuous_const))
  have hc₃ : IsClosed P₃ := hS.inter (isClosed_le continuous_const hσ)
  refine ContinuousOn.mono ((ContinuousOn.union_of_isClosed ?_ ?_ hc₁ hc₂).union_of_isClosed
    ?_ (hc₁.union hc₂) hc₃) hcov
  · exact (hG.comp (f := fun p => (σ p, e p)) (hσ.prodMk he).continuousOn fun p hp =>
      ⟨⟨(hmem p hp.1).1.1, hp.2⟩, hI (hmem p hp.1).2.1⟩).congr fun p hp => if_pos hp.2
  · refine (hG.comp (f := fun p => ((1 : ℝ), (2 - σ p) * e p + (σ p - 1) * τ (y p)))
      (continuousOn_const.prodMk ((((continuous_const.sub hσ).mul he).continuousOn).add
        (((hσ.sub continuous_const).continuousOn).mul
          (hτ.comp_continuousOn (hy.mono inter_subset_left)))))
      fun p hp => ⟨right_mem_Icc.2 zero_le_one,
        hI (middle_mem_Icc hp.2 (hmem p hp.1).2.1 (hτI _))⟩).congr fun p hp => ?_
    obtain ⟨-, h1, h2⟩ := hp
    rcases h1.eq_or_lt with he' | he'
    · norm_num [pullTrack, ← he']
    · simp only [pullTrack, not_le.2 he', if_false, h2, if_true, comp_apply]
  · refine (hF.comp (f := fun p => (3 - σ p, y p))
      ((continuous_const.sub hσ).continuousOn.prodMk (hy.mono inter_subset_left))
      fun p hp => ⟨⟨by linarith [(hmem p hp.1).1.2], by linarith [show 2 ≤ σ p from hp.2]⟩,
        (hmem p hp.1).2.2⟩).congr fun p hp => ?_
    obtain ⟨hp0, h2⟩ := hp
    replace h2 : 2 ≤ σ p := h2
    rcases h2.eq_or_lt with he' | he'
    · norm_num [pullTrack, ← he', hF1 _ (hmem p hp0).2.2]
    · simp only [pullTrack, not_le.2 he', (not_le.2 (one_lt_two.trans he')), if_false, comp_apply]

omit [TopologicalSpace M] in
/-- The track keeps every property of the homotopy and of the short tracks. -/
theorem pullTrack_spec {G : ℝ × ℝ → M} {τ : M → ℝ} {F : ℝ × M → M} {e₀ e₂ : ℝ} {P : M → Prop}
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc e₀ e₂, P (G (s, u))) (hτI : ∀ y, τ y ∈ Icc e₀ e₂)
    {y : M} (hF : ∀ s ∈ Icc (0 : ℝ) 1, P (F (s, y))) {s e : ℝ} (hs : s ∈ Icc (0 : ℝ) 3)
    (he : e ∈ Icc e₀ e₂) : P (pullTrack G τ F s e y) := by
  rw [pullTrack]
  split_ifs with h1 h2
  · exact hG _ ⟨hs.1, h1⟩ _ he
  · exact hG _ (right_mem_Icc.2 zero_le_one) _
      (middle_mem_Icc ⟨(not_le.1 h1).le, h2⟩ he (hτI y))
  · exact hF _ ⟨by linarith [hs.2], by linarith⟩

/-- An open set round the fixed point of a homotopy contains all its points at nearby times. -/
theorem exists_tube_of_const {G : ℝ × ℝ → M} {a b r₀ : ℝ}
    (hG : ContinuousOn G (Icc 0 1 ×ˢ Icc a b)) (hr₀ : r₀ ∈ Icc a b) {U : Set M} (hU : IsOpen U)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, G (s, r₀) ∈ U) :
    ∃ ε > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc a b, |r - r₀| ≤ ε → G (s, r) ∈ U := by
  obtain ⟨V, hV, hVU⟩ := continuousOn_iff'.1 hG U hU
  obtain ⟨u, v, -, hv, hsu, hrv, huv⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ)))
    (isCompact_singleton (x := r₀)) hV (by
      rintro ⟨s, r⟩ ⟨hs, rfl : r = r₀⟩
      exact ((Set.ext_iff.1 hVU (s, r)).1 ⟨h0 s hs, hs, hr₀⟩).1)
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv r₀ (hrv rfl)
  refine ⟨ε / 2, half_pos hε, fun s hs r hr hd => ((Set.ext_iff.1 hVU (s, r)).2
    ⟨huv ⟨hsu hs, hεv ?_⟩, hs, hr⟩).1⟩
  rw [mem_ball, Real.dist_eq]
  linarith

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h : M → ℝ} {T R : ℝ} {q : ℂ → M}
  {Q : M → ℂ} {O : Set M}

namespace IsLevelDisc

variable (hq : IsLevelDisc h T q Q O R)
include hq

/-- A track in a punctured disc has a logarithm with a given start. -/
theorem exists_log_track {P : ℝ → M} {b : ℝ} (hb : 0 < b) (hP : ContinuousOn P (Icc 0 b))
    (hmem : ∀ s ∈ Icc 0 b, P s ∈ q '' ball 0 R ∧ P s ≠ q 0) {L₀ : ℂ} (hL₀ : L₀.re < Real.log R)
    (h0 : P 0 = q (Complex.exp L₀)) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 b) ∧ L 0 = L₀ ∧
      ∀ s ∈ Icc 0 b, (L s).re < Real.log R ∧ P s = q (Complex.exp (L s)) := by
  have hz : ∀ s ∈ Icc 0 b, P s ∈ O ∧ Q (P s) ∈ ball (0 : ℂ) R ∧ q (Q (P s)) = P s ∧ Q (P s) ≠ 0 :=
    fun s hs => by
    obtain ⟨h1, h2, -⟩ := (hq.mem_image_iff le_rfl).1 (hmem s hs).1
    obtain ⟨h3, h4⟩ := hq.right_inv _ h2 h1
    exact ⟨h2, h3, h4, fun h5 => (hmem s hs).2 (by rw [← h4, h5])⟩
  obtain ⟨L, hL, hL0, hLz⟩ := exists_log_path hb (z := fun s => Q (P s))
    (hq.smooth_inv.continuousOn.comp hP fun s hs => (hz s hs).1) (fun s hs => (hz s hs).2.2.2)
    (L₀ := L₀) (by rw [h0, hq.left_inv _ (hq.exp_mem hL₀)])
  refine ⟨L, hL, hL0, fun s hs => ⟨?_, ?_⟩⟩
  · rw [Real.lt_log_iff_exp_lt hq.pos, ← Complex.norm_exp, hLz s hs]
    exact mem_ball_zero_iff.1 (hz s hs).2.1
  · rw [hLz s hs]
    exact (hz s hs).2.2.1.symm

/-- A disc can be shrunk into an open set round its centre. -/
theorem exists_image_ball_subset {U : Set M} (hU : IsOpen U) (h0 : q 0 ∈ U) :
    ∃ r, 0 < r ∧ r ≤ R ∧ q '' ball 0 r ⊆ U := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1
    (hq.continuousOn.isOpen_inter_preimage isOpen_ball hU) 0 ⟨mem_ball_self hq.pos, h0⟩
  refine ⟨min r R, lt_min hr hq.pos, min_le_right _ _, ?_⟩
  rintro - ⟨z, hz, rfl⟩
  exact (hsub (ball_subset_ball (min_le_left _ _) hz)).2

/-- The open set of the manifold that cuts the smaller disc out of the level. -/
theorem preimage_ball_spec {r : ℝ} (hr : 0 < r) :
    IsOpen (O ∩ Q ⁻¹' ball 0 r) ∧ q 0 ∈ O ∩ Q ⁻¹' ball 0 r ∧
      (∀ y, h y = T → y ∈ O ∩ Q ⁻¹' ball 0 r → y ∈ q '' ball 0 r) ∧
      ∀ z ∈ ball (0 : ℂ) R, z ∈ ball (0 : ℂ) r → q z ∈ O ∩ Q ⁻¹' ball 0 r := by
  refine ⟨hq.smooth_inv.continuousOn.isOpen_inter_preimage hq.isOpen isOpen_ball, ⟨?_, ?_⟩,
    fun y hy hm => ⟨_, hm.2, (hq.right_inv y hm.1 hy).2⟩, fun z hz hzr => ⟨(hq.mem z hz).2, ?_⟩⟩
  · exact (hq.mem 0 (mem_ball_self hq.pos)).2
  · rw [mem_preimage, hq.left_inv 0 (mem_ball_self hq.pos)]
    exact mem_ball_self hr
  · rw [mem_preimage, hq.left_inv z hz]
    exact hzr

/-- **A cut near a fixed end.** Near the centre of a disc, the fixed start of a homotopy, the
homotopy stays in the disc, and the rest of the simple final path stays off a smaller disc, nearer
to whose centre it is cut. -/
theorem exists_end_cut [T2Space M] {G : ℝ × ℝ → M} (hG : ContinuousOn G (Icc 0 1 ×ˢ Icc (-1) 3))
    (hGt : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 3, h (G p) = T)
    (hend : ∀ s ∈ Icc (0 : ℝ) 1, G (s, -1) = q 0)
    (hinj : InjOn (fun r => G (1, r)) (Icc (-1) 3)) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ r ε e, 0 < r ∧ r < R ∧ ε ≤ ε₀ ∧ ε ≤ 1 / 2 ∧ e ∈ Ioc (-1 : ℝ) (-1 + ε) ∧
      G (1, e) ∈ q '' closedBall 0 (r / 4) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (-1 : ℝ) (-1 + ε), G (s, u) ∈ q '' ball 0 R) ∧
      ∀ u ∈ Icc (-1 + ε) 3, G (1, u) ∉ q '' closedBall 0 r := by
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hx : ContinuousOn (fun r => G (1, r)) (Icc (-1) 3) :=
    hG.comp (by fun_prop) fun r hr => ⟨h1I, hr⟩
  obtain ⟨ε₁, hε₁, hG₁⟩ := exists_tube_of_const hG (left_mem_Icc.2 (by norm_num)) hq.isOpen
    fun s hs => by rw [hend s hs]; exact (hq.mem 0 (mem_ball_self hq.pos)).2
  set ε := min (min ε₀ ε₁) (1 / 2)
  have hε : 0 < ε := lt_min (lt_min hε₀ hε₁) (by norm_num)
  have hε' : ε ≤ 1 / 2 := min_le_right _ _
  have hεε₁ : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hsub : Icc (-1 + ε) 3 ⊆ Icc (-1 : ℝ) 3 := Icc_subset_Icc (by linarith) le_rfl
  set C := (fun r => G (1, r)) '' Icc (-1 + ε) 3
  have hC : IsClosed C := (isCompact_Icc.image_of_continuousOn (hx.mono hsub)).isClosed
  have h0C : q 0 ∉ C := by
    rintro ⟨u, hu, he⟩
    have := hinj (hsub hu) (left_mem_Icc.2 (by norm_num)) (he.trans (hend 1 h1I).symm)
    linarith [hu.1]
  obtain ⟨r', hr', hr'R, hsubC⟩ := hq.exists_image_ball_subset hC.isOpen_compl h0C
  have hr : 0 < r' / 2 := half_pos hr'
  obtain ⟨hUo, hU0, hU, -⟩ := hq.preimage_ball_spec (show 0 < r' / 2 / 4 by linarith)
  obtain ⟨ε₂, hε₂, hG₂⟩ := exists_tube_of_const hG (left_mem_Icc.2 (by norm_num)) hUo
    fun s hs => by rw [hend s hs]; exact hU0
  have hm : 0 < min ε ε₂ := lt_min hε hε₂
  have hmI : -1 + min ε ε₂ ∈ Icc (-1 : ℝ) 3 :=
    ⟨by linarith, by linarith [min_le_left ε ε₂]⟩
  refine ⟨r' / 2, ε, -1 + min ε ε₂, hr, by linarith, (min_le_left _ _).trans (min_le_left _ _),
    hε', ⟨by linarith, by linarith [min_le_left ε ε₂]⟩,
    image_mono ball_subset_closedBall (hU _ (hGt _ ⟨h1I, hmI⟩) (hG₂ 1 h1I _ hmI ?_)),
    fun s hs u hu => ?_, fun u hu ⟨z, hz, he⟩ => ?_⟩
  · rw [add_sub_cancel_left, abs_of_pos hm]
    exact min_le_right _ _
  · have hI : u ∈ Icc (-1 : ℝ) 3 := ⟨hu.1, by linarith [hu.2]⟩
    obtain ⟨hz, hz'⟩ := hq.right_inv _ (hG₁ s hs u hI (by
      rw [sub_neg_eq_add, abs_of_nonneg (by linarith [hu.1])]
      linarith [hu.2])) (hGt _ ⟨hs, hI⟩)
    exact ⟨_, hz, hz'⟩
  · exact hsubC (mem_image_of_mem q (closedBall_subset_ball (half_lt_self hr') hz))
      ⟨u, hu, he.symm⟩

end IsLevelDisc

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- **The track of a point near the centre stays in the disc.** -/
theorem pullTrack_mem_image {G : ℝ × ℝ → M} {τ : M → ℝ} {F : ℝ × M → M} {r ε e : ℝ} {y : M}
    (hr : r ≤ R) (he : e ∈ Icc (-1 : ℝ) (-1 + ε))
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (-1 : ℝ) (-1 + ε), G (s, u) ∈ q '' ball 0 R)
    (hgap : ∀ u ∈ Icc (-1 + ε) 3, G (1, u) ∉ q '' closedBall 0 r) (hτ : τ y ∈ Icc (-1 : ℝ) 3)
    (hF1 : F (1, y) = G (1, τ y)) (hF : ∀ s ∈ Icc (0 : ℝ) 1, F (s, y) ∈ q '' ball 0 r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 3) : pullTrack G τ F s e y ∈ q '' ball 0 R := by
  have hτ' : τ y ≤ -1 + ε := by
    by_contra hlt
    exact hgap _ ⟨(not_le.1 hlt).le, hτ.2⟩
      (hF1 ▸ image_mono ball_subset_closedBall (hF 1 (right_mem_Icc.2 zero_le_one)))
  refine pullTrack_spec (P := fun x => x ∈ q '' ball 0 R) (τ := fun _ => τ y) (fun s hs u hu =>
    hG s hs u hu) (fun _ => ⟨hτ.1, hτ'⟩) (fun s hs => image_mono (ball_subset_ball hr) (hF s hs))
    hs he

end Manifold3.SeifertIsotopy
