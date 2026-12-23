import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabBox
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabLevelGraph
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabLevelMove
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabLineEnds
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabSightBlend

/-!
# Bands with models in one box straightened together

Bands that are models in one clear straight box, with the same framed points outside, are made
straight by moves that depend only on the framed points, so they stay models in the box with the
same framed points outside.

## Main results

* `Canon.IsSlabModel.exists_straight_ends`
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l a₁ l₁ a₂ l₂ : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m}
  {γ W : Fin a ⊕ Fin l → ℝ → E}
  {e₁ : Fin a₁ × Fin 2 ≃ Fin n ⊕ Fin m} {γ₁ W₁ : Fin a₁ ⊕ Fin l₁ → ℝ → E}
  {e₂ : Fin a₂ × Fin 2 ≃ Fin n ⊕ Fin m} {γ₂ W₂ : Fin a₂ ⊕ Fin l₂ → ℝ → E}
  {p : E} {ε : ℝ} {K : Set (E × E)} {S S₁ S₂ : Set E}

/-- The levels of the points of a straight box. -/
lemma slabBoxPoint_two_mem {q : E} (hε : 0 < ε) (hq : q ∈ Skein.modelBox) :
    slabBoxPoint p ε q 2 ∈ Ioo (p 2 - ε) (p 2 + ε) := by
  have := abs_lt.1 (hq 1)
  rw [slabBoxPoint_two]
  constructor <;> nlinarith

/-- A band with a model is straightened by a turn of the field and moves along the levels that fix
the box and bring the framed points outside onto the standard lines near the faces. -/
private lemma exists_straight_of_moves
    (hm : IsSlabModel (slabBoxPoint p ε) S K γ W) (hε : 0 < ε) {η : ℝ} (hη : 0 < η)
    (hlo : η ≤ p 2 - ε) (hhi : p 2 + ε ≤ 1 - η) {χ : ℝ → ℝ} (hχ0 : χ 0 = 1) (hχ1 : χ 1 = 1)
    (hblend : ∃ W', IsSlabBand e γ W' ∧ SlabHomotopic e (γ, W) (γ, W') ∧
      slabFramedPoints γ W' = sightBlend χ '' slabFramedPoints γ W)
    {M M' : ℝ → E → E} (hM : IsLevelMove M) (hM' : IsLevelMove M') {F : E × E → E × E}
    (hF : ∀ x, F x = pushFramedPoint (M' 1) (pushFramedPoint (M 1) (sightBlend χ x)))
    (hbox : ∀ x : E × E, x.1 2 ∈ Ioo (p 2 - ε) (p 2 + ε) → F x = x)
    (hbot : ∀ x ∈ K, x.1 2 ≤ η → x.1 2 ∈ Icc (0 : ℝ) 1 → (F x).2 = sightVector ∧
      ∃ j : Fin n, (F x).1 0 = ((j : ℕ) : ℝ) + 1 ∧ (F x).1 1 = 0)
    (htop : ∀ x ∈ K, 1 - η ≤ x.1 2 → x.1 2 ∈ Icc (0 : ℝ) 1 → (F x).2 = sightVector ∧
      ∃ j : Fin m, (F x).1 0 = ((j : ℕ) : ℝ) + 1 ∧ (F x).1 1 = 0)
    (hclear : IsClearBox p ε (F '' K)) :
    ∃ γ' W', IsStraightBand e γ' W' ∧ SlabHomotopic e (γ, W) (γ', W') ∧
      IsSlabModel (slabBoxPoint p ε) S (F '' K) γ' W' := by
  obtain ⟨W', hW', hh, hpts⟩ := hblend
  have hsight : ∀ i (b : Fin 2), W' (.inl i) ((b : ℕ) : ℝ) = sightVector := fun i b => by
    have hbI : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    obtain ⟨x, -, he⟩ := hpts.subset (mem_iUnion.2 ⟨.inl i, _, hbI, rfl⟩)
    rw [sightBlend, Prod.ext_iff] at he
    dsimp only at he
    have hz : x.1 2 = 0 ∨ x.1 2 = 1 := by
      rw [he.1, hW'.end_height, tangleBoundaryPoint_two]
      split_ifs <;> simp
    rw [← he.2]
    rcases hz with hz | hz <;> simp [hz, hχ0, hχ1]
  obtain ⟨γ₃, W₃, h₃, hh₃, hsight₃, hpts₃⟩ := hW'.exists_moved hsight hM
  obtain ⟨γ₄, W₄, h₄, hh₄, -, hpts₄⟩ := h₃.exists_moved hsight₃ hM'
  have hall : slabFramedPoints γ₄ W₄ = F '' K ∪
      (fun q => (slabBoxPoint p ε q, fderiv ℝ (slabBoxPoint p ε) q Skein.vertical)) ''
        (S ∩ Skein.modelBox) := by
    rw [hpts₄, hpts₃, hpts, image_image, image_image, ← funext hF, hm.framedPoints_eq, image_union,
      image_image]
    exact congrArg (_ ∪ ·) (image_congr fun q (hq : q ∈ S ∩ Skein.modelBox) =>
      hbox _ (slabBoxPoint_two_mem hε hq.2))
  have hface : ∀ d, ∀ t ∈ slabTimes d, γ₄ d t 2 ≤ η ∨ 1 - η ≤ γ₄ d t 2 →
      ∃ x ∈ K, F x = (γ₄ d t, W₄ d t) ∧ x.1 2 = γ₄ d t 2 := by
    intro d t ht hz
    rcases hall.subset (mem_iUnion.2 ⟨d, t, ht, rfl⟩) with ⟨x, hx, he⟩ | ⟨q, hq, he⟩
    · refine ⟨x, hx, he, ?_⟩
      have := congrArg (fun y => y.1 2) he
      simpa [hF, pushFramedPoint, sightBlend, hM.apply_two, hM'.apply_two] using this
    · have := slabBoxPoint_two_mem (p := p) hε hq.2
      rw [show slabBoxPoint p ε q = γ₄ d t from congrArg Prod.fst he] at this
      rcases hz with hz | hz <;> linarith [this.1, this.2]
  obtain ⟨γ', W'', h', hh', hpts'⟩ := h₄.exists_straight_of_lines hη
    (fun d t ht hz => by
      obtain ⟨x, hx, he, h2⟩ := hface d t ht (.inl hz)
      simpa [he] using hbot x hx (h2 ▸ hz) (h2 ▸ h₄.apply_two_mem_Icc d ht))
    (fun d t ht hz => by
      obtain ⟨x, hx, he, h2⟩ := hface d t ht (.inr hz)
      simpa [he] using htop x hx (h2 ▸ hz) (h2 ▸ h₄.apply_two_mem_Icc d ht))
  exact ⟨γ', W'', h', hh.trans (hh₃.trans (hh₄.trans hh')), hpts'.trans hall, hclear.disjoint hε⟩

/-- **Straightened together.** Three bands with models in one clear box become straight bands with
models in it, again with the same framed points outside, which stay in the plane of the box over a
larger square. -/
theorem IsSlabModel.exists_straight_ends (hb : IsSlabBand e γ W) (hb₁ : IsSlabBand e₁ γ₁ W₁)
    (hb₂ : IsSlabBand e₂ γ₂ W₂) (hm : IsSlabModel (slabBoxPoint p ε) S K γ W)
    (hm₁ : IsSlabModel (slabBoxPoint p ε) S₁ K γ₁ W₁)
    (hm₂ : IsSlabModel (slabBoxPoint p ε) S₂ K γ₂ W₂) (hε : 0 < ε) {R : ℝ}
    (hεR : ε ≤ R) (hlo : R < p 2) (hhi : p 2 + R < 1) (hK : IsClearBox p ε K)
    (hflat : ∀ x ∈ K, |x.1 0 - p 0| < R → |x.1 2 - p 2| < R → x.1 1 = p 1) :
    ∃ K', IsClearBox p ε K' ∧
      (∀ x ∈ K', |x.1 0 - p 0| < R → |x.1 2 - p 2| < R → x.1 1 = p 1) ∧
      (∃ γ' W', IsStraightBand e γ' W' ∧ SlabHomotopic e (γ, W) (γ', W') ∧
        IsSlabModel (slabBoxPoint p ε) S K' γ' W') ∧
      (∃ γ' W', IsStraightBand e₁ γ' W' ∧ SlabHomotopic e₁ (γ₁, W₁) (γ', W') ∧
        IsSlabModel (slabBoxPoint p ε) S₁ K' γ' W') ∧
      ∃ γ' W', IsStraightBand e₂ γ' W' ∧ SlabHomotopic e₂ (γ₂, W₂) (γ', W') ∧
        IsSlabModel (slabBoxPoint p ε) S₂ K' γ' W' := by
  classical
  obtain ⟨η₀, hη₀, q, hq, -⟩ := hb.exists_levelGraph_bottom
  obtain ⟨η₁, hη₁, r, hr, -⟩ := hb.exists_levelGraph_top
  have hfaces : ∀ {a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E},
      IsSlabBand e γ W → ∀ c ∈ ({0, 1} : Finset ℝ), IsSightLevel γ W c :=
    fun h c hc => h.isSightLevel (by simpa using hc)
  obtain ⟨w, ⟨⟨⟨hB, hB₁⟩, hB₂⟩, hwI⟩⟩ := ((((hb.eventually_sightBlend (hfaces hb)).and
    (hb₁.eventually_sightBlend (hfaces hb₁))).and
    (hb₂.eventually_sightBlend (hfaces hb₂))).and (Ioo_mem_nhdsGT
      (show (0 : ℝ) < min (min (p 2 - R) (1 - (p 2 + R))) (1 / 2) from
        lt_min (lt_min (by linarith) (by linarith)) (by norm_num)))).exists
  obtain ⟨hw, hwlt⟩ := hwI
  obtain ⟨⟨hwlo, hwhi⟩, hw2⟩ := lt_min_iff.1 hwlt |>.imp_left lt_min_iff.1
  -- the weight, one near the faces
  let b₀ : ContDiffBump (0 : ℝ) := ⟨w / 2, w, half_pos hw, half_lt_self hw⟩
  let b₁ : ContDiffBump (1 : ℝ) := ⟨w / 2, w, half_pos hw, half_lt_self hw⟩
  set χ : ℝ → ℝ := fun z => 1 - (1 - b₀ z) * (1 - b₁ z)
  have hχ : ContDiff ℝ ∞ χ :=
    contDiff_const.sub ((contDiff_const.sub b₀.contDiff).mul (contDiff_const.sub b₁.contDiff))
  have hχI : ∀ z, χ z ∈ Icc (0 : ℝ) 1 := fun z => by
    constructor <;> simp only [χ] <;>
      nlinarith [b₀.nonneg (x := z), b₀.le_one (x := z), b₁.nonneg (x := z), b₁.le_one (x := z)]
  have hχout : ∀ z, (∀ c ∈ ({0, 1} : Finset ℝ), w ≤ |z - c|) → χ z = 0 := fun z hz => by
    have h0 := hz 0 (by simp)
    have h1 := hz 1 (by simp)
    simp [χ, b₀.zero_of_le_dist (by rw [Real.dist_eq]; exact h0),
      b₁.zero_of_le_dist (by rw [Real.dist_eq]; exact h1)]
  have hχone : ∀ z, |z| ≤ w / 2 ∨ |z - 1| ≤ w / 2 → χ z = 1 := fun z hz => by
    rcases hz with hz | hz
    · simp [χ, b₀.one_of_mem_closedBall (x := z) (by simpa using hz)]
    · simp [χ, b₁.one_of_mem_closedBall (x := z) (by simpa [Real.dist_eq] using hz)]
  -- the moves onto the standard lines
  obtain ⟨M, hM, hMout, hMq⟩ := exists_levelMove hq.contDiff hq.strictMono hw
  obtain ⟨M', hM', hMout', hMr⟩ := exists_levelMove hr.contDiff hr.strictMono hw
  obtain ⟨δ, hδ, hδq⟩ := Metric.eventually_nhds_iff.1 hMq
  obtain ⟨δ', hδ', hδr⟩ := Metric.eventually_nhds_iff.1 hMr
  set η := min (min (w / 2) (min η₀ η₁)) (min (δ / 2) (δ' / 2))
  have hη : 0 < η := lt_min (lt_min (half_pos hw) (lt_min hη₀ hη₁))
    (lt_min (half_pos hδ) (half_pos hδ'))
  have hηw : η ≤ w / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hηq : η ≤ η₀ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηr : η ≤ η₁ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hηδ : η ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηδ' : η ≤ δ' / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set F : E × E → E × E := fun x =>
    pushFramedPoint (M' 1) (pushFramedPoint (M 1) (sightBlend χ x))
  have hnear : ∀ {N : ℝ → E → E} {c : ℝ}, (∀ s x, w ≤ |x 2 - c| → N s x = x) → ∀ y : E,
      w < |y 2 - c| → N 1 =ᶠ[𝓝 y] id := fun hN y hy => by
    filter_upwards [(isOpen_lt continuous_const (by fun_prop :
      Continuous fun v : E => |v 2 - _|)).mem_nhds hy] with v hv
    exact hN 1 v (le_of_lt hv)
  have hFfix : ∀ x : E × E, w < |x.1 2| → w < |x.1 2 - 1| → F x = x := fun x h0 h1 => by
    have hs : sightBlend χ x = x := by
      simp [sightBlend, hχout (x.1 2) fun c hc => by
        rcases (Finset.mem_insert.1 hc).imp_right Finset.mem_singleton.1 with rfl | rfl
        exacts [by simpa using h0.le, h1.le]]
    simp only [F, hs]
    rw [pushFramedPoint_eq_self (hnear hMout x.1 (by simpa using h0)),
      pushFramedPoint_eq_self (hnear hMout' x.1 h1)]
  have hband : ∀ x : E × E, x.1 2 ∈ Ioo (p 2 - R) (p 2 + R) → F x = x := fun x hx =>
    hFfix x (by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1])
      (by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2])
  have hbox : ∀ x : E × E, x.1 2 ∈ Ioo (p 2 - ε) (p 2 + ε) → F x = x := fun x hx =>
    hband x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hplane : ∀ x ∈ F '' K, |x.1 0 - p 0| < R → |x.1 2 - p 2| < R → x.1 1 = p 1 := by
    rintro _ ⟨x, hx, rfl⟩ h0 h2
    have e2 : (F x).1 2 = x.1 2 := by
      simp [F, pushFramedPoint, sightBlend, hM.apply_two, hM'.apply_two]
    have hfix := hband x (by
      rw [e2, abs_lt] at h2
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩)
    rw [hfix] at h0 h2 ⊢
    exact hflat x hx h0 h2
  have hclear : IsClearBox p ε (F '' K) := by
    rintro _ ⟨x, hx, rfl⟩
    have h2 : (F x).1 2 = x.1 2 := by
      simp [F, pushFramedPoint, sightBlend, hM.apply_two, hM'.apply_two]
    by_cases hz : x.1 2 ∈ Ioo (p 2 - ε) (p 2 + ε)
    · rw [hbox x hz]
      exact hK x hx
    · refine .inr ?_
      rw [h2]
      rcases not_and_or.1 hz with h | h
      · exact le_abs.2 (.inr (by linarith [not_lt.1 h]))
      · exact le_abs.2 (.inl (by linarith [not_lt.1 h]))
  -- the framed points outside near the faces are on the graphs
  have hsub : ∀ x ∈ K, ∃ d, ∃ t ∈ slabTimes d, γ d t = x.1 := fun x hx => by
    obtain ⟨d, t, ht, he⟩ := mem_iUnion.1 (hm.framedPoints_eq.superset (.inl hx))
    exact ⟨d, t, ht, congrArg Prod.fst he⟩
  have hsightM : ∀ {N : ℝ → E → E}, IsLevelMove N → ∀ v : E,
      pushFramedPoint (N 1) (v, sightVector) = (N 1 v, sightVector) := fun hN v => by
    rw [pushFramedPoint, hN.fderiv_sight]
  have hbot : ∀ x ∈ K, x.1 2 ≤ η → x.1 2 ∈ Icc (0 : ℝ) 1 → (F x).2 = sightVector ∧
      ∃ j : Fin n, (F x).1 0 = ((j : ℕ) : ℝ) + 1 ∧ (F x).1 1 = 0 := by
    intro x hx hz hI
    obtain ⟨d, t, ht, he⟩ := hsub x hx
    have habs : |x.1 2| ≤ η := by rwa [abs_of_nonneg hI.1]
    obtain ⟨j, hj⟩ := hq.eq_graph d t ht (by rw [he, sub_zero]; exact habs.trans hηq)
    rw [he] at hj
    have hv : x.1 = !₂[q j (x.1 2) 0, q j (x.1 2) 1, x.1 2] := by
      ext i
      fin_cases i
      exacts [congrArg (· 0) hj, congrArg (· 1) hj, rfl]
    have hM1 : M 1 x.1 = !₂[((j : ℕ) : ℝ) + 1, 0, x.1 2] := by
      conv_lhs => rw [hv]
      exact hδq (by rw [Real.dist_eq, sub_zero]; linarith) j
    have hs : sightBlend χ x = (x.1, sightVector) := by
      simp [sightBlend, hχone _ (.inl (habs.trans hηw))]
    have hFx : F x = (M 1 x.1, sightVector) := by
      simp only [F, hs, hsightM hM]
      refine pushFramedPoint_eq_self (hnear hMout' _ ?_)
      rw [hM.apply_two, abs_of_neg (by linarith)]
      linarith
    simp [hFx, hM1]
  have htop : ∀ x ∈ K, 1 - η ≤ x.1 2 → x.1 2 ∈ Icc (0 : ℝ) 1 → (F x).2 = sightVector ∧
      ∃ j : Fin m, (F x).1 0 = ((j : ℕ) : ℝ) + 1 ∧ (F x).1 1 = 0 := by
    intro x hx hz hI
    obtain ⟨d, t, ht, he⟩ := hsub x hx
    have habs : |x.1 2 - 1| ≤ η := by rw [abs_of_nonpos (by linarith [hI.2])]; linarith
    obtain ⟨j, hj⟩ := hr.eq_graph d t ht (by rw [he]; exact habs.trans hηr)
    rw [he] at hj
    have hv : x.1 = !₂[r j (x.1 2) 0, r j (x.1 2) 1, x.1 2] := by
      ext i
      fin_cases i
      exacts [congrArg (· 0) hj, congrArg (· 1) hj, rfl]
    have hM1 : M' 1 x.1 = !₂[((j : ℕ) : ℝ) + 1, 0, x.1 2] := by
      conv_lhs => rw [hv]
      exact hδr (by rw [Real.dist_eq]; linarith) j
    have hs : sightBlend χ x = (x.1, sightVector) := by
      simp [sightBlend, hχone _ (.inr (habs.trans hηw))]
    have hM0 : M 1 x.1 = x.1 := hMout 1 x.1 (by rw [sub_zero, abs_of_pos (by linarith)]; linarith)
    have hFx : F x = (M' 1 x.1, sightVector) := by simp only [F, hs, hsightM hM, hM0, hsightM hM']
    simp [hFx, hM1]
  have hone : χ 0 = 1 ∧ χ 1 = 1 :=
    ⟨hχone 0 (.inl (by simp; linarith)), hχone 1 (.inr (by simp; linarith))⟩
  exact ⟨F '' K, hclear, hplane,
    exists_straight_of_moves hm hε hη (by linarith) (by linarith) hone.1 hone.2
      (hB χ hχ hχI fun z _ => hχout z) hM hM' (fun _ => rfl) hbox hbot htop hclear,
    exists_straight_of_moves hm₁ hε hη (by linarith) (by linarith) hone.1 hone.2
      (hB₁ χ hχ hχI fun z _ => hχout z) hM hM' (fun _ => rfl) hbox hbot htop hclear,
    exists_straight_of_moves hm₂ hε hη (by linarith) (by linarith) hone.1 hone.2
      (hB₂ χ hχ hχI fun z _ => hχout z) hM hM' (fun _ => rfl) hbox hbot htop hclear⟩

end Canon
