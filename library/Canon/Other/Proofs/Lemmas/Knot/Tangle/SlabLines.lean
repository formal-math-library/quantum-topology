import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabLevelGraph
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabLevelMove
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabSightBlend

/-!
# Levels at which a slab band runs along the standard lines

Near such a level the framed points of the band are those of the vertical lines at the standard
places, framed by the line of sight: so it is near the faces for a straight band, and a move along
the levels produces it from graphs over the level framed by the line of sight.

## Main definitions

* `Canon.linePoint`, `Canon.IsLineLevel`

## Main results

* `Canon.IsStraightBand.eventually_isLineLevel`
* `Canon.IsLevelGraphs.exists_isLineLevel`
* `Canon.IsSlabBand.derivWithin_two_ne_zero_of_graphs`
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function Asymptotics

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l k : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}

/-- A point of a standard vertical line, framed by the line of sight. -/
def linePoint (j : ℕ) (z : ℝ) : E × E := (!₂[(j : ℝ) + 1, 0, z], sightVector)

@[simp] lemma linePoint_fst_two (j : ℕ) (z : ℝ) : (linePoint j z).1 2 = z := by simp [linePoint]

/-- Within `η` of the level `c` the framed points are those of the first `k` standard lines. -/
structure IsLineLevel (k : ℕ) (S : Set (E × E)) (c η : ℝ) : Prop where
  eq_line : ∀ x ∈ S, |x.1 2 - c| ≤ η → ∃ j : Fin k, x = linePoint j (x.1 2)
  line_mem : ∀ j : Fin k, ∀ z ∈ Icc (0 : ℝ) 1, |z - c| ≤ η → linePoint j z ∈ S

lemma IsLineLevel.anti {S : Set (E × E)} {c η η' : ℝ} (h : IsLineLevel k S c η) (hη : η' ≤ η) :
    IsLineLevel k S c η' :=
  ⟨fun x hx hz => h.eq_line x hx (hz.trans hη), fun j z hz hz' => h.line_mem j z hz (hz'.trans hη)⟩

/-- A map of space that is the identity near a level keeps its lines. -/
lemma IsLineLevel.push {S : Set (E × E)} {c η η' : ℝ} (h : IsLineLevel k S c η) (hη : η < η')
    {ψ : E → E} (hψ : ∀ x : E, |x 2 - c| < η' → ψ x = x) (hlev : ∀ x, ψ x 2 = x 2) :
    IsLineLevel k (pushFramedPoint ψ '' S) c η := by
  have key : ∀ x : E × E, |x.1 2 - c| ≤ η → pushFramedPoint ψ x = x := fun x hx =>
    pushFramedPoint_eq_self (eventually_of_mem ((isOpen_lt
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.sub continuous_const).abs
      continuous_const).mem_nhds (show |x.1 2 - c| < η' from hx.trans_lt hη)) hψ)
  refine ⟨?_, fun j z hz hz' => ⟨_, h.line_mem j z hz hz', key _ (by simpa using hz')⟩⟩
  rintro _ ⟨x, hx, rfl⟩ hz
  have hz' : |x.1 2 - c| ≤ η := by simpa [pushFramedPoint, hlev] using hz
  rw [key x hz']
  exact h.eq_line x hx hz'

/-- Near its faces a straight band runs along the standard lines. -/
theorem IsStraightBand.eventually_isLineLevel (h : IsStraightBand e γ W) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), IsLineLevel n (slabFramedPoints γ W) 0 η ∧
      IsLineLevel m (slabFramedPoints γ W) 1 η := by
  obtain ⟨η₀, hη₀, hη₀', hwin⟩ : ∃ η₀ > (0 : ℝ), η₀ < 1 / 2 ∧ ∀ i (b : Fin 2) t,
      |t - ((b : ℕ) : ℝ)| < η₀ →
        γ (.inl i) t = endLine (e (i, b)) (slabEndParam b t) ∧ W (.inl i) t = sightVector := by
    obtain ⟨η₀, hη₀, hwin⟩ := h.straight
    exact ⟨min η₀ (1 / 4), lt_min hη₀ (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num),
      fun i b t ht => hwin i b t (ht.trans_le (min_le_left _ _))⟩
  obtain ⟨F, G, hF, hFG⟩ := SlabHomotopic.refl (p := (γ, W)) h.toIsSlabBand
  obtain ⟨c₀, hc₀, hfar⟩ := hF.exists_faceDistance hη₀
  filter_upwards [Ioo_mem_nhdsGT (lt_min hη₀ (lt_min hc₀ (half_pos one_pos)))] with η hη
  obtain ⟨hη1, hη2, hη3⟩ : η < η₀ ∧ η < c₀ ∧ η < 1 / 2 :=
    ⟨hη.2.trans_le (min_le_left _ _), hη.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      hη.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have habs : ∀ (b : Fin 2) {t : ℝ}, |t - ((b : ℕ) : ℝ)| = |slabEndParam b t| := fun b t => by
    rw [slabEndParam, abs_mul, show |endDir b| = 1 by fin_cases b <;> norm_num [endDir], one_mul]
  have hline : ∀ i (b : Fin 2) s, |s| < η₀ →
      (γ (.inl i) (endTimeAt b s), W (.inl i) (endTimeAt b s)) =
        Sum.elim (fun j : Fin n => linePoint j s) (fun j : Fin m => linePoint j (1 - s))
          (e (i, b)) := fun i b s hs => by
    obtain ⟨h1, h2⟩ := hwin i b (endTimeAt b s) (by rw [habs, slabEndParam_endTimeAt]; exact hs)
    rw [h1, h2, slabEndParam_endTimeAt]
    rcases e (i, b) with j | j <;> refine Prod.ext ?_ rfl <;> ext q <;> fin_cases q <;>
      simp [endLine, linePoint, tangleBoundaryPoint, faceSign]
    ring
  have hcase : ∀ x ∈ slabFramedPoints γ W, (x.1 2 ≤ η ∨ 1 - η ≤ x.1 2) → ∃ i b s, s ∈ Icc 0 η ∧
      x = Sum.elim (fun j : Fin n => linePoint j s) (fun j : Fin m => linePoint j (1 - s))
        (e (i, b)) := by
    rintro x hx hz
    obtain ⟨d, hd⟩ := mem_iUnion.1 hx
    obtain ⟨t, ht, rfl⟩ := hd
    have hF0 : F d (0, t) = γ d t := (hFG d t ht).1.1
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    rcases d with i | i
    swap
    · have := (hfar 0 h01).2 i t
      rw [hF0] at this
      rcases hz with hz | hz <;> simp at hz <;> linarith [this.1, this.2]
    by_cases hb : ∀ b, η₀ ≤ slabEndParam b t
    · have := (hfar 0 h01).1 i t ht hb
      rw [hF0] at this
      rcases hz with hz | hz <;> simp at hz <;> linarith [this.1, this.2]
    push Not at hb
    obtain ⟨b, hb⟩ := hb
    have h0 := (slabEndParam_mem_Icc (b := b) ht).1
    have := hline i b (slabEndParam b t) (by rwa [abs_of_nonneg h0])
    rw [endTimeAt_slabEndParam] at this
    refine ⟨i, b, slabEndParam b t, ⟨h0, ?_⟩, this⟩
    simp only at hz
    rw [show γ (.inl i) t = _ from congrArg Prod.fst this] at hz
    revert hz
    rcases e (i, b) with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr, linePoint_fst_two] <;>
      rintro (hz | hz) <;> linarith
  refine ⟨⟨fun x hx hz => ?_, fun j z hz hz' => ?_⟩, fun x hx hz => ?_, fun j z hz hz' => ?_⟩
  · obtain ⟨i, b, s, hs, rfl⟩ := hcase x hx (.inl (by simpa using (le_abs_self _).trans hz))
    revert hz
    rcases e (i, b) with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr, linePoint_fst_two] <;>
      intro hz
    · exact ⟨j, rfl⟩
    · linarith [le_abs_self (1 - s - 0), hs.2]
  · obtain ⟨⟨i, b⟩, hib⟩ := e.surjective (.inl j)
    have hzz : z ≤ η := by simpa [abs_of_nonneg hz.1] using hz'
    refine mem_iUnion.2 ⟨.inl i, endTimeAt b z, endTimeAt_mem_Icc hz, ?_⟩
    exact (hline i b z (by rw [abs_of_nonneg hz.1]; linarith)).trans (by rw [hib]; rfl)
  · obtain ⟨i, b, s, hs, rfl⟩ := hcase x hx (.inr (by linarith [neg_abs_le (x.1 2 - 1)]))
    revert hz
    rcases e (i, b) with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr, linePoint_fst_two] <;>
      intro hz
    · linarith [neg_abs_le (s - 1), hs.2]
    · exact ⟨j, rfl⟩
  · obtain ⟨⟨i, b⟩, hib⟩ := e.surjective (.inr j)
    have hzz : 1 - z ≤ η := by
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hz.2)] at hz'
    refine mem_iUnion.2 ⟨.inl i, endTimeAt b (1 - z), endTimeAt_mem_Icc
      ⟨by linarith [hz.2], by linarith [hz.1]⟩, ?_⟩
    exact (hline i b (1 - z) (by rw [abs_of_nonneg (by linarith [hz.2])]; linarith)).trans
      (by rw [hib]; simp)

/-- **Graphs framed by the line of sight become lines.** A move along the levels, supported as
near the level as wished, brings them onto the standard lines. -/
theorem IsLevelGraphs.exists_isLineLevel {c η : ℝ} {q : Fin k → ℝ → E}
    (h : IsLevelGraphs γ c η q) (hη : 0 < η)
    (hsight : ∀ x ∈ slabFramedPoints γ W, |x.1 2 - c| ≤ η → x.2 = sightVector) {w : ℝ}
    (hw : 0 < w) :
    ∃ M, IsLevelMove M ∧ (∀ s x, w ≤ |x 2 - c| → M s x = x) ∧
      ∃ η' > 0, IsLineLevel k (pushFramedPoint (M 1) '' slabFramedPoints γ W) c η' := by
  obtain ⟨M, hM, hout, hev⟩ := exists_levelMove h.contDiff h.strictMono hw
  obtain ⟨η₁, hη₁, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
  have hline : ∀ j : Fin k, ∀ z, |z - c| ≤ η₁ → M 1 (q j z) = (linePoint j z).1 := fun j z hz => by
    have h1 := hball (show z ∈ Metric.closedBall c η₁ by
      rwa [Metric.mem_closedBall, Real.dist_eq]) j
    rw [show q j z = !₂[q j z 0, q j z 1, z] by
      ext i; fin_cases i <;> simp [h.apply_two]]
    exact h1
  refine ⟨M, hM, hout, min η₁ η, lt_min hη₁ hη, ?_, fun j z hz hz' => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ hz
    have hz' : |x.1 2 - c| ≤ min η₁ η := by simpa [pushFramedPoint, hM.apply_two] using hz
    obtain ⟨d, hd⟩ := mem_iUnion.1 hx
    obtain ⟨t, ht, rfl⟩ := hd
    obtain ⟨j, hj⟩ := h.eq_graph d t ht (hz'.trans (min_le_right _ _))
    refine ⟨j, Prod.ext ?_ ?_⟩
    · simp only [pushFramedPoint, hM.apply_two]
      conv_lhs => rw [hj]
      exact hline j _ (hz'.trans (min_le_left _ _))
    · simp only [pushFramedPoint]
      rw [show W d t = sightVector from hsight _ hx (hz'.trans (min_le_right _ _)),
        hM.fderiv_sight]
      rfl
  · obtain ⟨d, t, ht, he⟩ := h.exists_time j z hz (hz'.trans (min_le_right _ _))
    have hzt : γ d t 2 = z := by rw [he, h.apply_two]
    have hmem : (γ d t, W d t) ∈ slabFramedPoints γ W := mem_iUnion.2 ⟨d, t, ht, rfl⟩
    refine ⟨_, hmem, Prod.ext ?_ ?_⟩
    · simp only [pushFramedPoint, he]
      exact hline j z (hz'.trans (min_le_left _ _))
    · simp only [pushFramedPoint]
      rw [show W d t = sightVector from hsight _ hmem (by
        show |γ d t 2 - c| ≤ η
        rw [hzt]; exact hz'.trans (min_le_right _ _)), hM.fderiv_sight]
      rfl

/-- A band that near a time lies on finitely many graphs over the level crosses the level
transversally there. -/
theorem IsSlabBand.derivWithin_two_ne_zero_of_graphs (h : IsSlabBand e γ W) {ι : Type*} [Finite ι]
    {Q : ι → ℝ → E} {d : Fin a ⊕ Fin l} {t₀ : ℝ} (ht₀ : t₀ ∈ slabTimes d)
    (hQ : ∀ i, DifferentiableAt ℝ (Q i) (γ d t₀ 2))
    (hmem : ∀ᶠ t in 𝓝[slabTimes d] t₀, ∃ i, γ d t = Q i (γ d t 2)) :
    derivWithin (γ d) (slabTimes d) t₀ 2 ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  intro h0
  refine h.deriv_ne_zero d ht₀ ?_
  set c := γ d t₀ 2
  set P := γ d t₀
  have hd := ((h.smooth d).differentiableOn (by simp) t₀ ht₀).hasDerivWithinAt
  have hz : HasDerivWithinAt (fun t => γ d t 2) 0 (slabTimes d) t₀ := h0 ▸
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t₀ hd
  have hlim : Tendsto (fun t => γ d t 2) (𝓝[slabTimes d] t₀) (𝓝 c) := hz.continuousWithinAt
  have hsum : (fun t => ∑ i, ‖Q i (γ d t 2) - Q i c‖) =O[𝓝[slabTimes d] t₀]
      fun t => γ d t 2 - c :=
    IsBigO.fun_sum fun i _ => (((hQ i).hasDerivAt.isBigO_sub).comp_tendsto hlim).norm_left
  have hle : ∀ᶠ t in 𝓝[slabTimes d] t₀, ‖γ d t - P‖ ≤ ∑ i, ‖Q i (γ d t 2) - Q i c‖ := by
    have hne : ∀ i, Q i c ≠ P → ∀ᶠ t in 𝓝[slabTimes d] t₀, γ d t ≠ Q i (γ d t 2) := fun i hi => by
      have h1 : Tendsto (fun t => γ d t - Q i (γ d t 2)) (𝓝[slabTimes d] t₀) (𝓝 (P - Q i c)) :=
        Tendsto.sub hd.continuousWithinAt ((hQ i).continuousAt.tendsto.comp hlim)
      exact (h1.eventually_ne (sub_ne_zero.2 (Ne.symm hi))).mono fun t ht => sub_ne_zero.1 ht
    filter_upwards [hmem, eventually_all.2 fun i => show ∀ᶠ t in 𝓝[slabTimes d] t₀,
      Q i c ≠ P → γ d t ≠ Q i (γ d t 2) from eventually_imp_distrib_left.2 (hne i)]
      with t ⟨i, hi⟩ hall
    have hiP : Q i c = P := by_contra fun hne' => hall i hne' hi
    calc ‖γ d t - P‖ = ‖Q i (γ d t 2) - Q i c‖ := by rw [← hi, hiP]
      _ ≤ _ := Finset.single_le_sum (f := fun i => ‖Q i (γ d t 2) - Q i c‖)
          (fun i _ => norm_nonneg _) (Finset.mem_univ i)
  have hbig : (fun t => γ d t - P) =O[𝓝[slabTimes d] t₀] fun t => γ d t 2 - c := by
    refine IsBigO.trans ?_ hsum
    exact IsBigO.of_bound 1 (hle.mono fun t ht => by
      rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]; exact ht)
  have hz' : (fun t => γ d t 2 - c) =o[𝓝[slabTimes d] t₀] fun t => t - t₀ := by
    simpa [hasDerivWithinAt_iff_isLittleO] using hz
  have h1 : HasDerivWithinAt (γ d) 0 (slabTimes d) t₀ := by
    rw [hasDerivWithinAt_iff_isLittleO]
    simpa [P] using hbig.trans_isLittleO hz'
  exact h1.derivWithin (uniqueDiffOn_slabTimes d t₀ ht₀)

end Canon
