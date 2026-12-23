import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabGeneric
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabLineEnds
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabPiece
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabStackTurns

/-!
# A slab band cut at a level

When the framed points of a band below and above a level are, stretched, those of two slab bands,
the three are homotopic to straight bands with generic parts, the first made of the second in the
lower half of the slab and the third in the upper half.

## Main results

* `Canon.isSightLevel_cut`: the level of a cut is crossed transversally.
* `Canon.exists_straight_halves`: the cut moved to the middle level.
* `Canon.exists_generic_halves`: with generic parts.
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n₀ n₁ n₂ a l a₀ l₀ a₁ l₁ : ℕ} {c : ℝ} {eA : Fin a × Fin 2 ≃ Fin n₀ ⊕ Fin n₂}
  {eT : Fin a₀ × Fin 2 ≃ Fin n₀ ⊕ Fin n₁} {eX : Fin a₁ × Fin 2 ≃ Fin n₁ ⊕ Fin n₂}
  {γA WA : Fin a ⊕ Fin l → ℝ → E} {γT WT : Fin a₀ ⊕ Fin l₀ → ℝ → E}
  {γX WX : Fin a₁ ⊕ Fin l₁ → ℝ → E}

/-- Lines near a face, in the form that straightens a band. -/
lemma IsLineLevel.lines_of_abs {k : ℕ} {γ W : Fin a ⊕ Fin l → ℝ → E} {c η : ℝ}
    (h : IsLineLevel k (slabFramedPoints γ W) c η) {d : Fin a ⊕ Fin l} {t : ℝ}
    (ht : t ∈ slabTimes d) (hz : |γ d t 2 - c| ≤ η) :
    W d t = sightVector ∧ ∃ j : Fin k, γ d t 0 = ((j : ℕ) : ℝ) + 1 ∧ γ d t 1 = 0 := by
  obtain ⟨j, hj⟩ := h.eq_line _ (mem_slabFramedPoints.2 ⟨d, t, ht, rfl⟩) hz
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hj
  exact ⟨h2, j, by rw [show γ d t = _ from h1]; simp [linePoint],
    by rw [show γ d t = _ from h1]; simp [linePoint]⟩

/-- A band that runs along the standard lines near both faces is straightened with the same
points. -/
lemma IsSlabBand.exists_straight_of_lineLevels {n m : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m}
    {γ W : Fin a ⊕ Fin l → ℝ → E} (h : IsSlabBand e γ W) {η : ℝ} (hη : 0 < η)
    (h₀ : IsLineLevel n (slabFramedPoints γ W) 0 η)
    (h₁ : IsLineLevel m (slabFramedPoints γ W) 1 η) :
    ∃ γ' W', IsStraightBand e γ' W' ∧ SlabHomotopic e (γ, W) (γ', W') ∧
      slabFramedPoints γ' W' = slabFramedPoints γ W := by
  refine h.exists_straight_of_lines hη (fun d t ht hz => h₀.lines_of_abs ht ?_)
    fun d t ht hz => h₁.lines_of_abs ht ?_
  · rw [sub_zero, abs_of_nonneg (h.apply_two_mem_Icc d ht).1]; exact hz
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (h.apply_two_mem_Icc d ht).2)]; linarith

/-- The level of a cut is crossed transversally with horizontal fields in the half plane of the
ends. -/
theorem isSightLevel_cut (hc : c ∈ Ioo (0 : ℝ) 1) (hA : IsSlabBand eA γA WA)
    (hT : IsSlabPiece 0 c (slabFramedPoints γA WA) eT γT WT)
    (hX : IsSlabPiece c 1 (slabFramedPoints γA WA) eX γX WX) :
    IsSightLevel γA WA c := by
  obtain ⟨hc0, hc1⟩ := hc
  obtain ⟨ηT, hηT, qT, hqT, -⟩ := hT.band.exists_levelGraph_top
  obtain ⟨ηX, hηX, qX, hqX, -⟩ := hX.band.exists_levelGraph_bottom
  intro d t₀ ht₀ hz₀
  have hmem : ∀ {t}, t ∈ slabTimes d → (γA d t, WA d t) ∈ slabFramedPoints γA WA := fun ht =>
    mem_slabFramedPoints.2 ⟨d, _, ht, rfl⟩
  -- the field, from the top of the lower part
  have hfield : WA d t₀ 2 = 0 ∧ WA d t₀ 1 < WA d t₀ 0 := by
    obtain ⟨d', t', ht', he⟩ := mem_slabFramedPoints.1 (hT.framedPoints_eq.symm ▸
      mem_slabPiece (hmem ht₀) (show γA d t₀ 2 ∈ Icc 0 c by rw [hz₀]; exact ⟨hc0.le, le_rfl⟩))
    obtain ⟨he1, he2⟩ := Prod.ext_iff.1 he
    have hlev : γT d' t' 2 = 1 := by
      rw [show γT d' t' = _ from he1]
      simp [levelPoint, levelStretch_eq, hz₀, hc0.ne']
    obtain ⟨-, h2, h1⟩ := hT.band.isSightLevel (.inr rfl) d' t' ht' hlev
    rw [show WT d' t' = _ from he2] at h2 h1
    simp [levelPoint, deriv_levelStretch, hc0.ne'] at h2 h1
    exact ⟨h2, h1⟩
  refine ⟨?_, hfield⟩
  let Q : Fin n₁ ⊕ Fin n₁ → ℝ → E := Sum.elim
    (fun j z => !₂[qT j (levelStretch 0 c z) 0, qT j (levelStretch 0 c z) 1, z])
    (fun j z => !₂[qX j (levelStretch c 1 z) 0, qX j (levelStretch c 1 z) 1, z])
  have hls : ∀ p q, ContDiff ℝ ∞ (levelStretch p q) := fun p q =>
    (contDiff_const.mul contDiff_id).add contDiff_const
  have hQ : ∀ i, Differentiable ℝ (Q i) := by
    have key : ∀ (g : ℝ → E), ContDiff ℝ ∞ g →
        Differentiable ℝ fun z => (!₂[g z 0, g z 1, z] : E) := fun g hg =>
      ((contDiff_piLp 2).2 fun r => by
        fin_cases r
        exacts [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hg,
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hg, contDiff_id] :
        ContDiff ℝ ∞ fun z => (!₂[g z 0, g z 1, z] : E)).differentiable (by simp)
    rintro (j | j)
    exacts [key _ ((hqT.contDiff j).comp (hls 0 c)), key _ ((hqX.contDiff j).comp (hls c 1))]
  refine hA.derivWithin_two_ne_zero_of_graphs (Q := Q) ht₀ (fun i => hQ i _) ?_
  have hlim : ContinuousWithinAt (fun t => γA d t 2) (slabTimes d) t₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.comp_continuousWithinAt
      ((hA.smooth d).continuousOn t₀ ht₀)
  have hnear : ∀ᶠ z in 𝓝 c, |levelStretch 0 c z - 1| ≤ ηT ∧ |levelStretch c 1 z - 0| ≤ ηX ∧
      z ∈ Ioo (0 : ℝ) 1 := by
    refine ((((hls 0 c).continuous.sub continuous_const).abs.tendsto' c 0 ?_).eventually
      (eventually_le_nhds hηT)).and (((((hls c 1).continuous.sub continuous_const).abs.tendsto'
        c 0 ?_).eventually (eventually_le_nhds hηX)).and (isOpen_Ioo.mem_nhds ⟨hc0, hc1⟩))
    · simp [levelStretch_eq, hc0.ne']
    · simp [levelStretch_eq]
  have hlim' : Tendsto (fun t => γA d t 2) (𝓝[slabTimes d] t₀) (𝓝 c) := hz₀ ▸ hlim.tendsto
  filter_upwards [hlim'.eventually hnear, self_mem_nhdsWithin] with t ⟨h1, h2, hI⟩ ht
  rcases le_total (γA d t 2) c with hle | hle
  · obtain ⟨d', t', ht', he⟩ := mem_slabFramedPoints.1
      (hT.framedPoints_eq.symm ▸ mem_slabPiece (hmem ht) ⟨hI.1.le, hle⟩)
    have he1 : γT d' t' = _ := congrArg Prod.fst he
    have hlev : γT d' t' 2 = levelStretch 0 c (γA d t 2) := by rw [he1]; simp [levelPoint]
    obtain ⟨j, hj⟩ := hqT.eq_graph d' t' ht' (by rw [hlev]; assumption)
    rw [hlev, he1] at hj
    refine ⟨.inl j, ?_⟩
    ext r
    fin_cases r <;> simp [Q, ← hj, levelPoint]
  · obtain ⟨d', t', ht', he⟩ := mem_slabFramedPoints.1
      (hX.framedPoints_eq.symm ▸ mem_slabPiece (hmem ht) ⟨hle, hI.2.le⟩)
    have he1 : γX d' t' = _ := congrArg Prod.fst he
    have hlev : γX d' t' 2 = levelStretch c 1 (γA d t 2) := by rw [he1]; simp [levelPoint]
    obtain ⟨j, hj⟩ := hqX.eq_graph d' t' ht' (by rw [hlev]; assumption)
    rw [hlev, he1] at hj
    refine ⟨.inr j, ?_⟩
    ext r
    fin_cases r <;> simp [Q, ← hj, levelPoint]

/-- The level of a cut as a level of graphs. -/
lemma exists_levelGraph_cut (hc : c ∈ Ioo (0 : ℝ) 1) (hA : IsSlabBand eA γA WA)
    (hT : IsSlabPiece 0 c (slabFramedPoints γA WA) eT γT WT)
    (hX : IsSlabPiece c 1 (slabFramedPoints γA WA) eX γX WX) :
    ∃ η > (0 : ℝ), ∃ q : Fin n₁ → ℝ → E, IsLevelGraphs γA c η q := by
  obtain ⟨ηX, hηX, qX, hqX, hend⟩ := hX.band.exists_levelGraph_bottom
  let P : Fin n₁ → E := fun j => !₂[qX j 0 0, qX j 0 1, c]
  have hP : StrictMono fun j => P j 0 := by simpa [P] using hqX.strictMono
  have hlev : ∀ d, ∀ t ∈ slabTimes d, γA d t 2 = c → ∃ j, γA d t = P j := by
    intro d t ht hz
    obtain ⟨d', t', ht', he⟩ := mem_slabFramedPoints.1 (hX.framedPoints_eq.symm ▸
      mem_slabPiece (p := c) (q := 1) (mem_slabFramedPoints.2 ⟨d, t, ht, rfl⟩)
        (show γA d t 2 ∈ Icc c 1 by rw [hz]; exact ⟨le_rfl, hc.2.le⟩))
    have he1 : γX d' t' = _ := congrArg Prod.fst he
    have hlev : γX d' t' 2 = 0 := by rw [he1]; simp [levelPoint, levelStretch_eq, hz]
    obtain ⟨j, hj⟩ := hqX.eq_graph d' t' ht' (by rw [hlev]; simp [hηX.le])
    rw [hlev, he1] at hj
    refine ⟨j, ?_⟩
    ext r
    fin_cases r <;> simp [P, ← hj, levelPoint, hz]
  have hex : ∀ j, ∃ d, ∃ t ∈ slabTimes d, γA d t = P j ∧ γA d t 2 = c := by
    intro j
    have hb : (((eX.symm (.inl j)).2 : ℕ) : ℝ) ∈ slabTimes (.inl (eX.symm (.inl j)).1 :
        Fin a₁ ⊕ Fin l₁) := by
      generalize (eX.symm (.inl j)).2 = b
      fin_cases b <;> simp [slabTimes]
    obtain ⟨x, ⟨hx, -⟩, he⟩ := hX.framedPoints_eq ▸
      mem_slabFramedPoints.2 ⟨_, _, hb, rfl⟩
    obtain ⟨d, t, ht, rfl⟩ := mem_slabFramedPoints.1 hx
    have he1 := congrArg Prod.fst he
    simp only [← hend] at he1
    have hz : γA d t 2 = c := by
      have h2 := congrArg (fun y : E => y 2) he1
      simp [levelPoint, levelStretch_eq, hqX.apply_two, sub_ne_zero.2 hc.2.ne'] at h2
      linarith
    refine ⟨d, t, ht, ?_, hz⟩
    ext r
    fin_cases r <;> simp [P, ← he1, levelPoint, hz]
  obtain ⟨η, hη, q, hq, -⟩ := hA.exists_levelGraph hc hP hlev hex
    fun d t ht hz => (isSightLevel_cut hc hA hT hX d t ht hz).1
  exact ⟨η, hη, q, hq⟩

/-- The line of sight near the two faces and the level of the cut. -/
lemma exists_sight_cut (hc : c ∈ Ioo (0 : ℝ) 1) (hA : IsSlabBand eA γA WA)
    (hT : IsSlabPiece 0 c (slabFramedPoints γA WA) eT γT WT)
    (hX : IsSlabPiece c 1 (slabFramedPoints γA WA) eX γX WX) :
    ∃ WA' WT' WX', IsSlabBand eA γA WA' ∧ SlabHomotopic eA (γA, WA) (γA, WA') ∧
      IsSlabPiece 0 c (slabFramedPoints γA WA') eT γT WT' ∧
        SlabHomotopic eT (γT, WT) (γT, WT') ∧
      IsSlabPiece c 1 (slabFramedPoints γA WA') eX γX WX' ∧
        SlabHomotopic eX (γX, WX) (γX, WX') ∧
      ∃ η > 0, ∀ x ∈ slabFramedPoints γA WA', ∀ r ∈ ({0, c, 1} : Set ℝ), |x.1 2 - r| ≤ η →
        x.2 = sightVector := by
  obtain ⟨hc0, hc1⟩ := hc
  have hevA := hA.eventually_sightBlend (S := {0, c, 1}) fun r hr => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    exacts [hA.isSightLevel (.inl rfl), isSightLevel_cut ⟨hc0, hc1⟩ hA hT hX,
      hA.isSightLevel (.inr rfl)]
  obtain ⟨w, ⟨⟨hwA, hwT⟩, hwX⟩, hw0, hwc⟩ := (((hevA.and (hT.eventually_sightBlend hc0)).and
    (hX.eventually_sightBlend hc1)).and (Ioo_mem_nhdsGT (show (0 : ℝ) < min c (1 - c) from
      lt_min hc0 (sub_pos.2 hc1)))).exists
  obtain ⟨hwc0, hwc1⟩ := lt_min_iff.1 hwc
  let b : ∀ r : ℝ, ContDiffBump r := fun r => ⟨w / 2, w, by linarith, by linarith⟩
  set χ : ℝ → ℝ := fun z => 1 - (1 - b 0 z) * (1 - b c z) * (1 - b 1 z)
  have hχ : ContDiff ℝ ∞ χ := contDiff_const.sub (((contDiff_const.sub (b 0).contDiff).mul
    (contDiff_const.sub (b c).contDiff)).mul (contDiff_const.sub (b 1).contDiff))
  have hb : ∀ r z, 1 - b r z ∈ Icc (0 : ℝ) 1 := fun r z =>
    ⟨sub_nonneg.2 (b r).le_one, sub_le_self _ (b r).nonneg⟩
  have hχI : ∀ z, χ z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨sub_nonneg.2 (mul_le_one₀ (mul_le_one₀ (hb 0 z).2 (hb c z).1 (hb c z).2) (hb 1 z).1
        (hb 1 z).2),
      sub_le_self _ (mul_nonneg (mul_nonneg (hb 0 z).1 (hb c z).1) (hb 1 z).1)⟩
  have hχ0 : ∀ z, w ≤ |z - 0| → w ≤ |z - c| → w ≤ |z - 1| → χ z = 0 := fun z h1 h2 h3 => by
    have : ∀ r, w ≤ |z - r| → b r z = 0 := fun r hr => (b r).zero_of_le_dist (by
      rw [Real.dist_eq]; exact hr)
    simp [χ, this 0 h1, this c h2, this 1 h3]
  have hχ1 : ∀ r ∈ ({0, c, 1} : Set ℝ), ∀ z, |z - r| ≤ w / 2 → χ z = 1 := fun r hr z hz => by
    have h1 : b r z = 1 := (b r).one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq]; exact hz)
    rcases hr with rfl | rfl | rfl <;> simp [χ, h1]
  obtain ⟨WA', hA', homA, hptsA⟩ := hwA χ hχ hχI fun z _ hz =>
    hχ0 z (hz 0 (by simp)) (hz c (by simp)) (hz 1 (by simp))
  obtain ⟨WT', hT', homT⟩ := hwT χ hχ hχI fun z hz h1 h2 => hχ0 z h1 h2 (by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hz.2])]; linarith [hz.2])
  obtain ⟨WX', hX', homX⟩ := hwX χ hχ hχI fun z hz h1 h2 => hχ0 z (by
    rw [sub_zero, abs_of_nonneg (by linarith [hz.1])]; linarith [hz.1]) h1 h2
  rw [← hptsA] at hT' hX'
  refine ⟨WA', WT', WX', hA', homA, hT', homT, hX', homX, w / 2, half_pos hw0,
    fun x hx r hr hz => ?_⟩
  rw [hptsA] at hx
  obtain ⟨y, -, rfl⟩ := hx
  simp only [sightBlend] at hz ⊢
  rw [hχ1 r hr _ hz]
  simp

/-- **Lines near the faces and the level of the cut.** -/
lemma exists_lines_cut (hc : c ∈ Ioo (0 : ℝ) 1) (hA : IsSlabBand eA γA WA)
    (hT : IsSlabPiece 0 c (slabFramedPoints γA WA) eT γT WT)
    (hX : IsSlabPiece c 1 (slabFramedPoints γA WA) eX γX WX) :
    ∃ γA' WA' γT' WT' γX' WX', IsSlabBand eA γA' WA' ∧ SlabHomotopic eA (γA, WA) (γA', WA') ∧
      IsSlabPiece 0 c (slabFramedPoints γA' WA') eT γT' WT' ∧
        SlabHomotopic eT (γT, WT) (γT', WT') ∧
      IsSlabPiece c 1 (slabFramedPoints γA' WA') eX γX' WX' ∧
        SlabHomotopic eX (γX, WX) (γX', WX') ∧
      ∃ η > 0, IsLineLevel n₀ (slabFramedPoints γA' WA') 0 η ∧
        IsLineLevel n₁ (slabFramedPoints γA' WA') c η ∧
        IsLineLevel n₂ (slabFramedPoints γA' WA') 1 η := by
  obtain ⟨hc0, hc1⟩ := hc
  obtain ⟨w, hw, hwc0, hwc1⟩ : ∃ w > 0, 2 * w ≤ c ∧ 2 * w ≤ 1 - c :=
    ⟨min c (1 - c) / 2, half_pos (lt_min hc0 (sub_pos.2 hc1)),
      by linarith [min_le_left c (1 - c)], by linarith [min_le_right c (1 - c)]⟩
  -- one move
  have step : ∀ {γA WA : Fin a ⊕ Fin l → ℝ → E} {γT WT : Fin a₀ ⊕ Fin l₀ → ℝ → E}
      {γX WX : Fin a₁ ⊕ Fin l₁ → ℝ → E} {η : ℝ} {r : ℝ} {k : ℕ} {q : Fin k → ℝ → E},
      IsSlabBand eA γA WA → IsSlabPiece 0 c (slabFramedPoints γA WA) eT γT WT →
      IsSlabPiece c 1 (slabFramedPoints γA WA) eX γX WX → 0 < η → η < w →
      (∀ x ∈ slabFramedPoints γA WA, ∀ r ∈ ({0, c, 1} : Set ℝ), |x.1 2 - r| ≤ η →
        x.2 = sightVector) →
      r ∈ ({0, c, 1} : Set ℝ) → IsLevelGraphs γA r η q →
      ∃ γA' WA' γT' WT' γX' WX', IsSlabBand eA γA' WA' ∧ SlabHomotopic eA (γA, WA) (γA', WA') ∧
        IsSlabPiece 0 c (slabFramedPoints γA' WA') eT γT' WT' ∧
          SlabHomotopic eT (γT, WT) (γT', WT') ∧
        IsSlabPiece c 1 (slabFramedPoints γA' WA') eX γX' WX' ∧
          SlabHomotopic eX (γX, WX) (γX', WX') ∧
        ∃ η' > 0, η' ≤ η ∧ (∀ x ∈ slabFramedPoints γA' WA', ∀ r ∈ ({0, c, 1} : Set ℝ),
            |x.1 2 - r| ≤ η' → x.2 = sightVector) ∧
          IsLineLevel k (slabFramedPoints γA' WA') r η' ∧
          ∀ r' ∈ ({0, c, 1} : Set ℝ), r' ≠ r → ∀ {k'},
            IsLineLevel k' (slabFramedPoints γA WA) r' η →
            IsLineLevel k' (slabFramedPoints γA' WA') r' η' := by
    intro γA WA γT WT γX WX η r k q hA hT hX hη hηw hs hr hq
    obtain ⟨M, hM, hout, η₁, hη₁, hline⟩ :=
      hq.exists_isLineLevel (W := WA) hη (fun x hx => hs x hx r hr) hw
    have hsr : ∀ x ∈ slabFramedPoints γA WA, x.1 2 ∈ ({0, c, 1} : Set ℝ) →
        x.2 = sightVector := fun x hx hz => hs x hx _ hz (by simp [hη.le])
    have hends : ∀ i (b : Fin 2), WA (.inl i) ((b : ℕ) : ℝ) = sightVector := fun i b => by
      refine hsr _ (mem_slabFramedPoints.2
        ⟨.inl i, _, by fin_cases b <;> simp [slabTimes], rfl⟩) ?_
      show γA (.inl i) ((b : ℕ) : ℝ) 2 ∈ _
      rw [hA.end_height i b, tangleBoundaryPoint_two]
      split_ifs <;> simp
    obtain ⟨γA', WA', hA', homA, -, hpts⟩ := hA.exists_moved hends hM
    obtain ⟨γT', WT', hT', homT⟩ := hT.exists_moved hc0 (fun x hx hz => hsr x hx (by
      rcases hz with hz | hz <;> simp [hz])) hM
    obtain ⟨γX', WX', hX', homX⟩ := hX.exists_moved hc1 (fun x hx hz => hsr x hx (by
      rcases hz with hz | hz <;> simp [hz])) hM
    rw [← hpts] at hline hT' hX'
    refine ⟨γA', WA', γT', WT', γX', WX', hA', homA, hT', homT, hX', homX, min η η₁,
      lt_min hη hη₁, min_le_left _ _, fun x hx r' hr' hz => ?_, hline.anti (min_le_right _ _),
      fun r' hr' hne k' hl => ?_⟩
    · rw [hpts] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hz' : |y.1 2 - r'| ≤ η := by
        simpa [pushFramedPoint, hM.apply_two] using hz.trans (min_le_left _ _)
      show fderiv ℝ (M 1) y.1 y.2 = sightVector
      rw [hs y hy r' hr' hz', hM.fderiv_sight]
    · rw [hpts]
      refine (hl.push (η' := w) hηw (fun x hx => hout 1 x ?_) (hM.apply_two 1)).anti
        (min_le_left _ _)
      have h2 : 2 * w ≤ |r' - r| := by
        rcases hr with rfl | rfl | rfl <;> rcases hr' with rfl | rfl | rfl <;>
          first
          | exact absurd rfl hne
          | (rw [abs_of_nonneg (by linarith)]; linarith)
          | (rw [abs_of_nonpos (by linarith)]; linarith)
      have := abs_sub_le r' (x 2) r
      rw [abs_sub_comm r' (x 2)] at this
      linarith
  obtain ⟨WA₀, WT₀, WX₀, hA₀, homA₀, hT₀, homT₀, hX₀, homX₀, η₀, hη₀, hs₀⟩ :=
    exists_sight_cut ⟨hc0, hc1⟩ hA hT hX
  obtain ⟨ηb, hηb, qb, hqb, -⟩ := hA₀.exists_levelGraph_bottom
  obtain ⟨η, hη, hη₀', hηb', hηw⟩ : ∃ η > 0, η ≤ η₀ ∧ η ≤ ηb ∧ η < w :=
    ⟨min (min η₀ ηb) (w / 2), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans_lt (half_lt_self hw)⟩
  obtain ⟨γA₁, WA₁, γT₁, WT₁, γX₁, WX₁, hA₁, homA₁, hT₁, homT₁, hX₁, homX₁, η₁, hη₁, hη₁', hs₁,
    hl₁, -⟩ := step hA₀ hT₀ hX₀ hη hηw (fun x hx r hr hz => hs₀ x hx r hr (hz.trans hη₀'))
      (r := 0) (by simp) (hqb.anti hηb')
  obtain ⟨ηc, hηc, qc, hqc⟩ := exists_levelGraph_cut ⟨hc0, hc1⟩ hA₁ hT₁ hX₁
  obtain ⟨γA₂, WA₂, γT₂, WT₂, γX₂, WX₂, hA₂, homA₂, hT₂, homT₂, hX₂, homX₂, η₂, hη₂, hη₂', hs₂,
    hl₂, hkeep₂⟩ := step hA₁ hT₁ hX₁ (lt_min hη₁ hηc)
      ((min_le_left _ _).trans_lt (hη₁'.trans_lt hηw))
      (fun x hx r hr hz => hs₁ x hx r hr (hz.trans (min_le_left _ _)))
      (r := c) (by simp) (hqc.anti (min_le_right _ _))
  obtain ⟨ηt, hηt, qt, hqt, -⟩ := hA₂.exists_levelGraph_top
  obtain ⟨γA₃, WA₃, γT₃, WT₃, γX₃, WX₃, hA₃, homA₃, hT₃, homT₃, hX₃, homX₃, η₃, hη₃, -, -,
    hl₃, hkeep₃⟩ := step hA₂ hT₂ hX₂ (lt_min hη₂ hηt)
      ((min_le_left _ _).trans_lt ((hη₂'.trans (min_le_left _ _)).trans_lt (hη₁'.trans_lt hηw)))
      (fun x hx r hr hz => hs₂ x hx r hr (hz.trans (min_le_left _ _)))
      (r := 1) (by simp) (hqt.anti (min_le_right _ _))
  refine ⟨γA₃, WA₃, γT₃, WT₃, γX₃, WX₃, hA₃, ((homA₀.trans homA₁).trans homA₂).trans homA₃, hT₃,
    ((homT₀.trans homT₁).trans homT₂).trans homT₃, hX₃,
    ((homX₀.trans homX₁).trans homX₂).trans homX₃, η₃, hη₃, ?_, ?_, hl₃⟩
  · exact hkeep₃ 0 (by simp) zero_ne_one ((hkeep₂ 0 (by simp) hc0.ne
      (hl₁.anti (min_le_left _ _))).anti (min_le_left _ _))
  · exact hkeep₃ c (by simp) hc1.ne (hl₂.anti (min_le_left _ _))

/-- Two straight bands in the halves of the slab run along the standard lines near the faces. -/
lemma isLineLevel_halves {γT₂ WT₂ : Fin a₀ ⊕ Fin l₀ → ℝ → E} {γX₂ WX₂ : Fin a₁ ⊕ Fin l₁ → ℝ → E}
    (hT₂ : IsStraightBand eT γT₂ WT₂) (hX₂ : IsStraightBand eX γX₂ WX₂) {S : Set (E × E)}
    (hpts : S = slabHalfPoint 0 '' slabFramedPoints γT₂ WT₂ ∪
      slabHalfPoint 1 '' slabFramedPoints γX₂ WX₂) :
    ∃ η' > 0, IsLineLevel n₀ S 0 η' ∧ IsLineLevel n₂ S 1 η' := by
  have hhalf : ∀ (i : Fin 2) j z,
      slabHalfPoint i (linePoint j z) = linePoint j ((z + (i : ℕ)) / 2) := fun i j z => by
    refine Prod.ext ?_ ?_ <;> ext r <;> fin_cases r <;>
      simp [slabHalfPoint, slabHalf, linePoint, sightVector]
  obtain ⟨η₂, ⟨⟨hT', -⟩, -, hX'⟩, hη₂, hη₂'⟩ := ((hT₂.eventually_isLineLevel.and
    hX₂.eventually_isLineLevel).and (Ioo_mem_nhdsGT (one_half_pos (α := ℝ)))).exists
  refine ⟨η₂ / 2, half_pos hη₂, ⟨fun x hx hz => ?_, fun j z hz hz' => ?_⟩,
    fun x hx hz => ?_, fun j z hz hz' => ?_⟩
  · rw [hpts] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ <;>
      obtain ⟨d, t, ht, rfl⟩ := mem_slabFramedPoints.1 hy
    · simp [slabHalfPoint, slabHalf] at hz
      obtain ⟨j, hj⟩ := hT'.eq_line _ hy (by
        simp only [sub_zero]
        rw [abs_div, abs_two, div_le_div_iff_of_pos_right two_pos] at hz
        exact hz)
      exact ⟨j, by rw [hj, hhalf]; simp [linePoint]⟩
    · have := (hX₂.apply_two_mem_Icc d ht).1
      simp [slabHalfPoint, slabHalf] at hz
      linarith [(abs_le.1 hz).2]
  · have hz2 : z ≤ η₂ / 2 := by simpa [abs_of_nonneg hz.1] using hz'
    rw [hpts]
    refine .inl ⟨linePoint j (2 * z), hT'.line_mem j _ ⟨by linarith [hz.1], by linarith⟩ ?_, ?_⟩
    · rw [sub_zero, abs_of_nonneg (by linarith [hz.1])]; linarith
    · rw [hhalf]; simp
  · rw [hpts] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ <;>
      obtain ⟨d, t, ht, rfl⟩ := mem_slabFramedPoints.1 hy
    · have := (hT₂.apply_two_mem_Icc d ht).2
      simp [slabHalfPoint, slabHalf] at hz
      linarith [(abs_le.1 hz).1]
    · simp [slabHalfPoint, slabHalf] at hz
      obtain ⟨j, hj⟩ := hX'.eq_line _ hy (by
        rw [show (γX₂ d t 2 + 1) / 2 - 1 = (γX₂ d t 2 - 1) / 2 by ring, abs_div, abs_two,
          div_le_div_iff_of_pos_right two_pos] at hz
        exact hz)
      exact ⟨j, by rw [hj, hhalf]; simp [linePoint]⟩
  · have hz2 : 1 - z ≤ η₂ / 2 := by
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hz.2)] at hz'
    rw [hpts]
    refine .inr ⟨linePoint j (2 * z - 1), hX'.line_mem j _ ⟨by linarith, by linarith [hz.2]⟩ ?_,
      ?_⟩
    · rw [abs_sub_comm, abs_of_nonneg (by linarith [hz.2])]; linarith
    · rw [hhalf]; simp

/-- **The cut at the middle level.** A cut band and its two parts are homotopic to straight bands,
the whole made of the lower part in the lower half and the upper part in the upper half. -/
theorem exists_straight_halves (hc : c ∈ Ioo (0 : ℝ) 1) (hA : IsSlabBand eA γA WA)
    (hT : IsSlabPiece 0 c (slabFramedPoints γA WA) eT γT WT)
    (hX : IsSlabPiece c 1 (slabFramedPoints γA WA) eX γX WX) :
    ∃ γA' WA' γT' WT' γX' WX', IsStraightBand eA γA' WA' ∧
      SlabHomotopic eA (γA, WA) (γA', WA') ∧
      IsStraightBand eT γT' WT' ∧ SlabHomotopic eT (γT, WT) (γT', WT') ∧
      IsStraightBand eX γX' WX' ∧ SlabHomotopic eX (γX, WX) (γX', WX') ∧
      slabFramedPoints γA' WA' = slabHalfPoint 0 '' slabFramedPoints γT' WT' ∪
        slabHalfPoint 1 '' slabFramedPoints γX' WX' := by
  obtain ⟨hc0, hc1⟩ := hc
  obtain ⟨γA₁, WA₁, γT₁, WT₁, γX₁, WX₁, hA₁, homA, hT₁, homT, hX₁, homX, η, hη, h₀, hcl, h₁⟩ :=
    exists_lines_cut ⟨hc0, hc1⟩ hA hT hX
  set S := slabFramedPoints γA₁ WA₁ with hSdef
  have hd1 : (0 : ℝ) < 1 - c := sub_pos.2 hc1
  have hd0 : (0 : ℝ) < c - 0 := by linarith
  -- the two parts
  have hT0 := h₀.slabPiece (p := 0) (q := c) hc0 le_rfl hc1.le
  have hTc := hcl.slabPiece (p := 0) (q := c) hc0 le_rfl hc1.le
  have hXc := hcl.slabPiece (p := c) (q := 1) hc1 hc0.le le_rfl
  have hX1 := h₁.slabPiece (p := c) (q := 1) hc1 hc0.le le_rfl
  rw [← hT₁.framedPoints_eq, show levelStretch 0 c 0 = 0 by simp [levelStretch_eq]] at hT0
  rw [← hT₁.framedPoints_eq, show levelStretch 0 c c = 1 by simp [levelStretch_eq, hc0.ne']] at hTc
  rw [← hX₁.framedPoints_eq, show levelStretch c 1 c = 0 by simp [levelStretch_eq]] at hXc
  rw [← hX₁.framedPoints_eq,
    show levelStretch c 1 1 = 1 by simp [levelStretch_eq, hd1.ne']] at hX1
  obtain ⟨γT₂, WT₂, hT₂, homT₂, hptsT⟩ :=
    hT₁.band.exists_straight_of_lineLevels (div_pos hη hd0) hT0 hTc
  obtain ⟨γX₂, WX₂, hX₂, homX₂, hptsX⟩ :=
    hX₁.band.exists_straight_of_lineLevels (div_pos hη hd1) hXc hX1
  -- the change of levels
  obtain ⟨τ, hτ, hτη, hτ0, hτ1⟩ : ∃ τ > 0, τ ≤ η ∧ τ < c ∧ τ < 1 - c :=
    ⟨min η (min (c / 2) ((1 - c) / 2)), by positivity, min_le_left _ _,
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith),
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)⟩
  have hr1 : 1 / (2 * (1 - c)) * (1 - c) = 1 / 2 := by field_simp
  have hp1 : 1 / (2 * c) * c = 1 / 2 := by field_simp
  obtain ⟨φ, hφ, hφ0, hφ1⟩ := exists_isLevelReparam_ends (p := 1 / (2 * c))
    (r := 1 / (2 * (1 - c))) (a := c - τ) (b := c + τ) (by linarith) (by linarith) (by linarith)
    (by positivity) (by positivity) (by
      have h1 : 0 < 1 / (2 * c) * τ := by positivity
      have h2 : 0 < 1 / (2 * (1 - c)) * τ := by positivity
      nlinarith)
  obtain ⟨γA₂, WA₂, hA₂, homA₂, hptsA⟩ := hA₁.exists_levelPoint hφ
  have hlineφ : ∀ (f : ℝ → ℝ) j z, levelPoint f (linePoint j z) = linePoint j (f z) :=
    fun f j z => by
      refine Prod.ext ?_ ?_ <;> ext r <;> fin_cases r <;> simp [levelPoint, linePoint, sightVector]
  have hS : ∀ x ∈ S, x.1 2 ∈ Icc (0 : ℝ) 1 := fun x hx => by
    obtain ⟨d, t, ht, rfl⟩ := mem_slabFramedPoints.1 hx
    exact hA₁.apply_two_mem_Icc d ht
  have hlow : ∀ x : E × E, x.1 2 ∈ Icc (0 : ℝ) (c - τ) →
      slabHalfPoint 0 (levelPoint (levelStretch 0 c) x) = levelPoint φ x := fun x hx => by
    obtain ⟨e1, e2⟩ := hφ0 _ hx
    refine Prod.ext ?_ ?_ <;> ext r <;> fin_cases r <;>
      simp [slabHalfPoint, slabHalf, levelPoint, e1, e2, levelStretch_eq, deriv_levelStretch] <;>
      field_simp
  have hhigh : ∀ x : E × E, x.1 2 ∈ Icc (c + τ) 1 →
      slabHalfPoint 1 (levelPoint (levelStretch c 1) x) = levelPoint φ x := fun x hx => by
    obtain ⟨e1, e2⟩ := hφ1 _ hx
    refine Prod.ext ?_ ?_ <;> ext r <;> fin_cases r <;>
      simp [slabHalfPoint, slabHalf, levelPoint, e1, e2, levelStretch_eq, deriv_levelStretch] <;>
      (field_simp; try ring)
  have hhalf : ∀ (i : Fin 2) j z,
      slabHalfPoint i (linePoint j z) = linePoint j ((z + (i : ℕ)) / 2) := fun i j z => by
    refine Prod.ext ?_ ?_ <;> ext r <;> fin_cases r <;>
      simp [slabHalfPoint, slabHalf, linePoint, sightVector]
  have hφc : ∀ z ∈ Icc (c - τ) (c + τ), φ z ∈ Icc (φ (c - τ)) (φ (c + τ)) := fun z hz =>
    ⟨hφ.strictMonoOn.monotoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith [hz.1], by linarith [hz.2]⟩ hz.1,
      hφ.strictMonoOn.monotoneOn ⟨by linarith [hz.1], by linarith [hz.2]⟩
        ⟨by linarith, by linarith⟩ hz.2⟩
  have hφa : φ (c - τ) = (c - τ) / (2 * c) := by
    rw [(hφ0 _ ⟨by linarith, le_rfl⟩).1]; ring
  have hφb : φ (c + τ) = 1 - (1 - (c + τ)) / (2 * (1 - c)) := by
    rw [(hφ1 _ ⟨le_rfl, by linarith⟩).1]; ring
  -- the middle lines on both sides
  have hmid : ∀ (j : Fin n₁), ∀ y ∈ Icc (φ (c - τ)) (φ (c + τ)), linePoint j y ∈
      levelPoint φ '' S ∧ linePoint j y ∈
        slabHalfPoint 0 '' slabPiece 0 c S ∪ slabHalfPoint 1 '' slabPiece c 1 S := by
    intro j y hy
    refine ⟨?_, ?_⟩
    · obtain ⟨z, hz, rfl⟩ :=
        intermediate_value_Icc (by linarith) hφ.contDiff.continuous.continuousOn hy
      exact ⟨_, hcl.line_mem j z ⟨by linarith [hz.1], by linarith [hz.2]⟩
        (by rw [abs_le]; constructor <;> linarith [hz.1, hz.2]), hlineφ φ j z⟩
    · rw [hφa, hφb] at hy
      rcases le_total y (1 / 2) with hy2 | hy2
      · have h1 : c - τ ≤ 2 * c * y := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * c)).1 hy.1
          linarith
        have h2 : 2 * c * y ≤ c := by nlinarith
        refine .inl ⟨_, mem_slabPiece (hcl.line_mem j (2 * c * y) ⟨by linarith, by linarith⟩
          (by rw [abs_le]; constructor <;> linarith)) ⟨by simpa using (by linarith : 0 ≤ 2 * c * y),
            by simpa using h2⟩, ?_⟩
        rw [hlineφ, hhalf, levelStretch_eq]
        congr 1
        simp
        field_simp
      · have h1 : 1 - (1 - y) * (2 * (1 - c)) ≤ c + τ := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (1 - c))).1
            (show (1 - (c + τ)) / (2 * (1 - c)) ≤ 1 - y by linarith [hy.2])
          linarith
        have h2 : c ≤ 1 - (1 - y) * (2 * (1 - c)) := by nlinarith
        refine .inr ⟨_, mem_slabPiece (hcl.line_mem j (1 - (1 - y) * (2 * (1 - c)))
          ⟨by linarith, by linarith⟩ (by rw [abs_le]; constructor <;> linarith))
          ⟨by simpa using h2,
            by simpa using (by linarith : 1 - (1 - y) * (2 * (1 - c)) ≤ 1)⟩, ?_⟩
        rw [hlineφ, hhalf, levelStretch_eq]
        congr 1
        simp
        field_simp
        ring
  have hpts : slabFramedPoints γA₂ WA₂ = slabHalfPoint 0 '' slabFramedPoints γT₂ WT₂ ∪
      slabHalfPoint 1 '' slabFramedPoints γX₂ WX₂ := by
    rw [hptsA, hptsT, hptsX, hT₁.framedPoints_eq, hX₁.framedPoints_eq]
    refine subset_antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨x, hx, rfl⟩
      by_cases hm : |x.1 2 - c| ≤ τ
      · obtain ⟨j, hj⟩ := hcl.eq_line x hx (hm.trans hτη)
        have hz := abs_le.1 hm
        rw [hj, hlineφ]
        exact (hmid j _ (hφc _ ⟨by linarith [hz.1], by linarith [hz.2]⟩)).2
      · rcases lt_abs.1 (not_le.1 hm) with hz | hz
        · exact .inr ⟨_, mem_slabPiece hx ⟨by linarith, (hS x hx).2⟩,
            hhigh x ⟨by linarith, (hS x hx).2⟩⟩
        · exact .inl ⟨_, mem_slabPiece hx ⟨(hS x hx).1, by linarith⟩,
            hlow x ⟨(hS x hx).1, by linarith⟩⟩
    · rintro _ ⟨_, ⟨x, ⟨hx, hz⟩, rfl⟩, rfl⟩
      rcases le_or_gt (x.1 2) (c - τ) with hzl | hzl
      · exact ⟨x, hx, (hlow x ⟨hz.1, hzl⟩).symm⟩
      obtain ⟨j, hj⟩ := hcl.eq_line x hx (by
        rw [abs_le]; constructor <;> linarith [hz.2])
      rw [hj, hlineφ, hhalf]
      refine (hmid j _ ?_).1
      rw [hφa, hφb, levelStretch_eq]
      simp only [sub_zero, Fin.val_zero, Nat.cast_zero, add_zero]
      constructor
      · rw [div_div, mul_comm c 2]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      · have e1 : x.1 2 / c / 2 ≤ 1 / 2 := by
          rw [div_le_div_iff_of_pos_right two_pos, div_le_one hc0]; exact hz.2
        have e2 : (1 - (c + τ)) / (2 * (1 - c)) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        linarith
    · rintro _ ⟨_, ⟨x, ⟨hx, hz⟩, rfl⟩, rfl⟩
      rcases le_or_gt (c + τ) (x.1 2) with hzl | hzl
      · exact ⟨x, hx, (hhigh x ⟨hzl, hz.2⟩).symm⟩
      obtain ⟨j, hj⟩ := hcl.eq_line x hx (by
        rw [abs_le]; constructor <;> linarith [hz.1])
      rw [hj, hlineφ, hhalf]
      refine (hmid j _ ?_).1
      rw [hφa, hφb, levelStretch_eq]
      simp only [Fin.val_one, Nat.cast_one]
      constructor
      · have e1 : (c - τ) / (2 * c) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
        have e2 : 0 ≤ (x.1 2 - c) / (1 - c) := div_nonneg (by linarith [hz.1]) hd1.le
        linarith
      · rw [show 1 - (1 - (c + τ)) / (2 * (1 - c)) = ((c + τ - c) / (1 - c) + 1) / 2 by
          field_simp; ring]
        have := (div_le_div_iff_of_pos_right hd1).2 (show x.1 2 - c ≤ c + τ - c by linarith)
        linarith
  -- straighten the whole
  obtain ⟨η', hη', hlines⟩ := isLineLevel_halves hT₂ hX₂ hpts
  obtain ⟨γA₃, WA₃, hA₃, homA₃, hptsA₃⟩ := hA₂.exists_straight_of_lineLevels hη' hlines.1 hlines.2
  exact ⟨γA₃, WA₃, γT₂, WT₂, γX₂, WX₂, hA₃, (homA.trans homA₂).trans homA₃, hT₂,
    homT.trans homT₂, hX₂, homX.trans homX₂, hptsA₃.trans hpts⟩

/-- In a band made of a straight band in one half of the slab and of other points, the straight
band can be replaced by a homotopic one. -/
lemma IsSlabBand.exists_replace_half {n m a' l' n' m' : ℕ}
    {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W γ' W' : Fin a ⊕ Fin l → ℝ → E}
    {e' : Fin a' × Fin 2 ≃ Fin n' ⊕ Fin m'} {κ V : Fin a' ⊕ Fin l' → ℝ → E}
    (hκ : IsSlabBand e' κ V) (hT : IsStraightBand e γ W) (hT' : IsStraightBand e γ' W')
    (h : SlabHomotopic e (γ, W) (γ', W')) (i : Fin 2) {O : Set (E × E)}
    (hO : ∀ x ∈ O, x.1 2 ∉ Ioo (((i : ℕ) : ℝ) / 2) ((((i : ℕ) : ℝ) + 1) / 2))
    (hpts : slabFramedPoints κ V = slabHalfPoint i '' slabFramedPoints γ W ∪ O) :
    ∃ κ' V', IsSlabBand e' κ' V' ∧ SlabHomotopic e' (κ, V) (κ', V') ∧
      slabFramedPoints κ' V' = slabHalfPoint i '' slabFramedPoints γ' W' ∪ O := by
  obtain ⟨η, ⟨hη, ⟨hb, ht⟩, hb', ht'⟩, hη0, hη1⟩ :=
    (((h.eventually_companion_window hT hT').and (hT.eventually_isLineLevel.and
      hT'.eventually_isLineLevel)).and (Ioo_mem_nhdsGT (one_half_pos (α := ℝ)))).exists
  set q : ℝ := ((i : ℕ) : ℝ) / 2 with hq
  have hi : 0 ≤ q ∧ q ≤ 1 / 2 := by fin_cases i <;> norm_num [hq]
  have hf : ∀ x, Canon.levelPoint (fun z => 1 / 2 * z + q) x = slabHalfPoint i x := fun x => by
    refine Prod.ext ?_ ?_ <;> ext r <;> fin_cases r <;>
      simp [Canon.levelPoint, slabHalfPoint, slabHalf, hq] <;> ring
  set N : Set (E × E) := {x | x.1 2 ∈ Ioo (1 / 2 * η + q) (1 / 2 * (1 - η) + q)}
  have hN : ∀ x, slabHalfPoint i x ∈ N ↔ x ∈ slabCore η := fun x => by
    simp only [N, mem_ofPred_eq, slabHalfPoint, slabHalf, slabCore, hq, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hON : ∀ x ∈ O, x ∉ N := fun x hx hxN => hO x hx
    ⟨by linarith [hxN.1, hη0], by linarith [hxN.2, hη0, hq]⟩
  obtain ⟨κ', V', hκ', hom, hpts'⟩ := hη (p := 1 / 2) (q := q) one_half_pos hi.1
    (by linarith [hi.2]) hκ (by
      rw [hpts]
      simp only [funext hf]
      ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩ | hx, hxN⟩
        exacts [⟨y, ⟨hy, (hN y).1 hxN⟩, rfl⟩, absurd hxN (hON x hx)]
      · rintro ⟨y, ⟨hy, hyc⟩, rfl⟩
        exact ⟨.inl ⟨y, hy, rfl⟩, (hN y).2 hyc⟩)
  -- outside the core the two straight bands are lines
  have hside : ∀ {g U g' U' : Fin a ⊕ Fin l → ℝ → E}, IsSlabBand e g U →
      IsLineLevel n (slabFramedPoints g U) 0 η → IsLineLevel m (slabFramedPoints g U) 1 η →
      IsLineLevel n (slabFramedPoints g' U') 0 η → IsLineLevel m (slabFramedPoints g' U') 1 η →
      ∀ x ∈ slabFramedPoints g U, x ∉ slabCore η → x ∈ slabFramedPoints g' U' := by
    intro g U g' U' hg h0 h1 h0' h1' x hx hc
    obtain ⟨d, t, ht, rfl⟩ := mem_slabFramedPoints.1 hx
    have hz := hg.apply_two_mem_Icc d ht
    simp only [slabCore, mem_ofPred_eq, mem_Ioo, not_and_or, not_lt] at hc
    rcases hc with hc | hc
    · have hc' : |g d t 2 - 0| ≤ η := by rw [sub_zero, abs_of_nonneg hz.1]; exact hc
      obtain ⟨j, hj⟩ := h0.eq_line _ hx hc'
      rw [hj]
      exact h0'.line_mem j _ hz hc'
    · have hc' : |g d t 2 - 1| ≤ η := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hz.2)]; linarith
      obtain ⟨j, hj⟩ := h1.eq_line _ hx hc'
      rw [hj]
      exact h1'.line_mem j _ hz hc'
  refine ⟨κ', V', hκ', hom, ?_⟩
  rw [hpts', hpts]
  simp only [funext hf]
  ext x
  constructor
  · rintro (⟨⟨y, hy, rfl⟩ | hx, hxN⟩ | ⟨y, ⟨hy, -⟩, rfl⟩)
    · exact .inl ⟨y, hside hT.toIsSlabBand hb ht hb' ht' y hy fun hc => hxN ((hN y).2 hc), rfl⟩
    · exact .inr hx
    · exact .inl ⟨y, hy, rfl⟩
  · rintro (⟨y, hy, rfl⟩ | hx)
    · by_cases hc : y ∈ slabCore η
      · exact .inr ⟨y, ⟨hy, hc⟩, rfl⟩
      · exact .inl ⟨.inl ⟨y, hside hT'.toIsSlabBand hb' ht' hb ht y hy hc, rfl⟩,
          fun hxN => hc ((hN y).1 hxN)⟩
    · exact .inl ⟨.inr hx, hON x hx⟩

/-- **A cut band with generic parts.** A cut band and its two parts are homotopic to straight
bands, the parts with generic projections, the whole made of the lower part in the lower half and
the upper part in the upper half. -/
theorem exists_generic_halves (hc : c ∈ Ioo (0 : ℝ) 1) (hA : IsSlabBand eA γA WA)
    (hT : IsSlabPiece 0 c (slabFramedPoints γA WA) eT γT WT)
    (hX : IsSlabPiece c 1 (slabFramedPoints γA WA) eX γX WX) :
    ∃ γA' WA' γT' WT' γX' WX', ∃ (_ : IsStraightBand eA γA' WA')
      (hT' : IsStraightBand eT γT' WT') (hX' : IsStraightBand eX γX' WX'),
      SlabHomotopic eA (γA, WA) (γA', WA') ∧ SlabHomotopic eT (γT, WT) (γT', WT') ∧
      SlabHomotopic eX (γX, WX) (γX', WX') ∧ hT'.tangle.IsGeneric ∧ hX'.tangle.IsGeneric ∧
      slabFramedPoints γA' WA' = slabHalfPoint 0 '' slabFramedPoints γT' WT' ∪
        slabHalfPoint 1 '' slabFramedPoints γX' WX' := by
  obtain ⟨γA₁, WA₁, γT₁, WT₁, γX₁, WX₁, hA₁, homA, hT₁, homT, hX₁, homX, hpts⟩ :=
    exists_straight_halves hc hA hT hX
  obtain ⟨γT', WT', hT', homT', hgT⟩ := hT₁.exists_generic
  obtain ⟨γX', WX', hX', homX', hgX⟩ := hX₁.exists_generic
  have hlev : ∀ {a l n m : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m}
      {γ W : Fin a ⊕ Fin l → ℝ → E}, IsSlabBand e γ W → ∀ (i : Fin 2),
      ∀ x ∈ slabHalfPoint i '' slabFramedPoints γ W,
        x.1 2 ∈ Icc (((i : ℕ) : ℝ) / 2) ((((i : ℕ) : ℝ) + 1) / 2) := by
    rintro a l n m e γ W h i _ ⟨y, hy, rfl⟩
    obtain ⟨d, t, ht, rfl⟩ := mem_slabFramedPoints.1 hy
    have hz := h.apply_two_mem_Icc d ht
    constructor <;> simp [slabHalfPoint, slabHalf] <;> linarith [hz.1, hz.2]
  obtain ⟨γA₂, WA₂, hA₂, homA₂, hpts₂⟩ := hA₁.toIsSlabBand.exists_replace_half hT₁ hT' homT' 0
    (fun x hx hI => by
      have := (hlev hX₁.toIsSlabBand 1 x hx).1
      norm_num at this hI
      linarith [hI.2]) hpts
  obtain ⟨γA₃, WA₃, hA₃, homA₃, hpts₃⟩ := hA₂.exists_replace_half hX₁ hX' homX' 1
    (O := slabHalfPoint 0 '' slabFramedPoints γT' WT') (fun x hx hI => by
      have := (hlev hT'.toIsSlabBand 0 x hx).2
      norm_num at this hI
      linarith [hI.1]) (by rw [hpts₂, union_comm])
  rw [union_comm] at hpts₃
  obtain ⟨η, hη, h0, h1⟩ := isLineLevel_halves hT' hX' hpts₃
  obtain ⟨γA', WA', hA', homA', hptsA⟩ := hA₃.exists_straight_of_lineLevels hη h0 h1
  exact ⟨γA', WA', γT', WT', γX', WX', hA', hT', hX', ((homA.trans homA₂).trans homA₃).trans homA',
    homT.trans homT', homX.trans homX', hgT, hgX, hptsA.trans hpts₃⟩

end Canon
