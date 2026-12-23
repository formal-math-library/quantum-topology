/-
The stretched map on the short sides of the rectangles of gluing data.
-/
import Canon.Lemmas.Surface.FatGraph.Composition
import Canon.Lemmas.Surface.FatGraph.Efficient.Folding.Regions
import Canon.Lemmas.Surface.FatGraph.Efficient.Turn

/-!
# The stretched map on short sides

The shrunk strands lie side by side in the rectangles.  At an inner point of an image the two
strands are glued by their chord, the short sides at the tails go to glued points when they are
glued, and at a marked vertex the heights shrink by the factor.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.FatGraph.FatMap.GluingData.tailPoint`: the image on the short sides.
* `Surface.FatGraph.FatMap.GluingData.cross_junction`,
  `Surface.FatGraph.FatMap.GluingData.cross_rel_tailPoint`,
  `Surface.FatGraph.FatMap.GluingData.cross_height_tailPoint`: what it keeps.
-/

noncomputable section

open Classical Finset
open Surface.Contour (IsAt)

namespace Surface

namespace FatGraph

namespace FatMap.GluingData

variable {G : FatGraph} {g : FatMap G G} {D : g.GluingData} {a : G.Dart} {r : ℕ} {t u : ℝ}

/-- The stretch factor is positive. -/
theorem growth_pos (D : g.GluingData) : 0 < g.growth :=
  one_pos.trans D.one_lt_growth

/-- Strands start on their side. -/
theorem strandPos_nonneg (D : g.GluingData) (s : g.Strands) : 0 ≤ g.strandPos D.v g.growth s :=
  div_nonneg (sum_nonneg fun _ _ => (D.isLength_v.1 _).le) D.growth_pos.le

/-- The reversed strand has the mirrored place. -/
theorem strandPos_of_isRev (D : g.GluingData) {s u : g.Strands} (h : s.IsRev u) :
    g.strandPos D.v g.growth u =
      D.v s.over - g.strandPos D.v g.growth s - D.v s.1 / g.growth := by
  have hsum := D.sum_over s.over
  have hgr := D.growth_pos.ne'
  have hrev : ∀ t : g.Strands, Strand.IsRev t (g.strandRev t) := fun t =>
    (g.isRev_iff t _).2 rfl
  have hafter : ∑ t ∈ univ.filter (fun t => g.lt t u), D.v t.1 =
      ∑ t ∈ univ.filter (fun t => g.lt s t), D.v t.1 := by
    refine sum_bij' (fun t _ => g.strandRev t) (fun t _ => g.strandRev t) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht ⊢
      exact g.lt_rev t u _ s (hrev t) (g.toWalkMap.isRev_symm h) ht
    · intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht ⊢
      exact g.lt_rev s t u _ h (hrev t) ht
    · exact fun t _ => g.subdivision.τ_τ t
    · exact fun t _ => g.subdivision.τ_τ t
    · exact fun t _ => (D.isLength_v.2 t.1).symm
  have hsplit : ∑ t ∈ univ.filter (fun t => g.lt t s), D.v t.1 +
      (∑ t ∈ univ.filter (fun t => g.lt s t), D.v t.1 + D.v s.1) = g.growth * D.v s.over := by
    rw [← hsum, add_comm (∑ t ∈ univ.filter (fun t => g.lt s t), D.v t.1),
      ← sum_insert (a := s) (f := fun t : g.Strands => D.v t.1)
        (fun h => g.lt_irrefl s (mem_filter.1 h).2), ← sum_union]
    · refine sum_congr ?_ fun _ _ => rfl
      ext t
      simp only [mem_union, mem_insert, mem_filter, mem_univ, true_and]
      refine ⟨?_, fun ho => ?_⟩
      · rintro (h | rfl | h)
        exacts [g.lt_over _ _ h, rfl, (g.lt_over _ _ h).symm]
      · rcases eq_or_ne t s with rfl | hne
        · exact Or.inr (Or.inl rfl)
        · exact (g.lt_total _ _ ho hne).imp id Or.inr
    · rw [disjoint_left]
      intro t ht hts
      simp only [mem_insert, mem_filter, mem_univ, true_and] at ht hts
      rcases hts with rfl | hts
      exacts [g.lt_irrefl t ht, g.lt_asymm ht hts]
  simp only [strandPos, hafter]
  field_simp
  linarith

/-- Strands end on their side. -/
theorem strandPos_add_le (D : g.GluingData) (s : g.Strands) :
    g.strandPos D.v g.growth s + D.v s.1 / g.growth ≤ D.v s.over := by
  have h := D.strandPos_nonneg (g.strandRev s)
  rw [D.strandPos_of_isRev ((g.isRev_iff s _).2 rfl)] at h
  linarith

variable (D) in
/-- The image of a point of the short side at the tail of a dart. -/
def tailPoint (p : G.Dart × ℝ) : G.Dart × ℝ :=
  ((g.first p.1).over, g.strandPos D.v g.growth (g.first p.1) + p.2 / g.growth)

/-- The image lies on its side. -/
theorem tailPoint_mem {p : G.Dart × ℝ} (hp : p.2 ∈ Set.Icc 0 (D.v p.1)) :
    (D.tailPoint p).2 ∈ Set.Icc 0 (D.v (D.tailPoint p).1) := by
  refine ⟨add_nonneg (D.strandPos_nonneg _) (div_nonneg hp.1 D.growth_pos.le), ?_⟩
  have := D.strandPos_add_le (g.first p.1)
  have := div_le_div_of_nonneg_right hp.2 D.growth_pos.le
  show g.strandPos D.v g.growth (g.first p.1) + p.2 / g.growth ≤ D.v (g.first p.1).over
  change g.strandPos D.v g.growth (g.first p.1) + D.v p.1 / g.growth ≤ _ at *
  linarith

/-- The images of the two ends of a chord are identified. -/
theorem cross_rel_tailPoint_chord (hr : 0 < D.x a r) (hu₀ : 0 ≤ u) (hu₁ : u ≤ D.x a r) :
    D.cross.Rel (D.tailPoint (a, G.sideStart D.x (a, r) + u))
      (D.tailPoint ((G.mate (a, r)).1, G.sideStart D.x (G.mate (a, r)) + D.x a r - u)) := by
  obtain ⟨he, hem⟩ := D.endImage_mate a r hr
  obtain ⟨h₁, h₂⟩ := D.endPos_mem a r hr
  have h₃ := D.endPos_mate a r hr
  have hu₁' := div_le_div_of_nonneg_right hu₁ D.growth_pos.le
  have hu₀' := div_nonneg hu₀ D.growth_pos.le
  have hrel := cross_rel_chord (D := D) (a := (g.endImage (a, r)).1) (r := (g.endImage (a, r)).2)
    he (u := g.strandPos D.v g.growth (g.first a) + G.sideStart D.x (a, r) / g.growth +
      u / g.growth - G.sideStart D.x (g.endImage (a, r))) (by linarith) (by linarith)
  have e₁ : D.tailPoint (a, G.sideStart D.x (a, r) + u) = ((g.endImage (a, r)).1,
      G.sideStart D.x (g.endImage (a, r)) + (g.strandPos D.v g.growth (g.first a) +
        G.sideStart D.x (a, r) / g.growth + u / g.growth -
        G.sideStart D.x (g.endImage (a, r)))) :=
    Prod.ext rfl (by simp only [tailPoint, add_div]; ring)
  have e₂ : D.tailPoint ((G.mate (a, r)).1, G.sideStart D.x (G.mate (a, r)) + D.x a r - u) =
      ((G.mate (g.endImage (a, r))).1, G.sideStart D.x (G.mate (g.endImage (a, r))) +
        D.x (g.endImage (a, r)).1 (g.endImage (a, r)).2 -
        (g.strandPos D.v g.growth (g.first a) + G.sideStart D.x (a, r) / g.growth + u / g.growth -
          G.sideStart D.x (g.endImage (a, r)))) := by
    refine Prod.ext ?_ ?_
    · rw [← hem]
      rfl
    · simp only [tailPoint, sub_div, add_div]
      linarith
  rw [e₁, e₂]
  exact hrel

/-- The images of the two places of a corner are identified. -/
theorem cross_rel_tailPoint_corner (a : G.Dart) :
    D.cross.Rel (D.tailPoint (a, D.v a)) (D.tailPoint (G.σ a, 0)) := by
  obtain ⟨e₁, e₂, -, e₄⟩ := chain_first (D := D) a
  have hpos : 0 < (D.chain a).length := List.length_pos_of_ne_nil (D.chain_ne_nil a)
  have htop : (a, D.v a) = ((D.chain a)[0].1,
      G.sideStart D.x (D.chain a)[0] + D.x (D.chain a)[0].1 (D.chain a)[0].2) :=
    Prod.ext e₁.symm e₄.symm
  have hmem : ∀ {d : G.Dart} {s : ℕ} {w : ℝ}, 0 ≤ w → w ≤ D.x d s →
      (D.tailPoint (d, G.sideStart D.x (d, s) + w)).2 ∈
        Set.Icc 0 (D.v (D.tailPoint (d, G.sideStart D.x (d, s) + w)).1) :=
    fun hw₀ hw₁ => tailPoint_mem (interval_mem hw₀ hw₁)
  have hμmem : ∀ k (hk : k < (D.chain a).length),
      (D.tailPoint ((G.mate (D.chain a)[k]).1, G.sideStart D.x (G.mate (D.chain a)[k]))).2 ∈
        Set.Icc 0 (D.v (D.tailPoint
          ((G.mate (D.chain a)[k]).1, G.sideStart D.x (G.mate (D.chain a)[k]))).1) := by
    intro k hk
    have h := hmem (d := (G.mate (D.chain a)[k]).1) (s := (G.mate (D.chain a)[k]).2) (w := 0)
      le_rfl (D.x_nonneg _ _)
    rwa [add_zero] at h
  have step : ∀ k (hk : k < (D.chain a).length),
      D.cross.Rel (D.tailPoint (a, D.v a))
        (D.tailPoint ((G.mate (D.chain a)[k]).1, G.sideStart D.x (G.mate (D.chain a)[k]))) := by
    intro k hk
    have hchord := cross_rel_tailPoint_chord (D := D) (a := (D.chain a)[k].1)
      (r := (D.chain a)[k].2) (chain_pos a hk) (chain_pos a hk).le le_rfl
    rw [Prod.mk.eta, add_sub_cancel_right] at hchord
    induction k with
    | zero => rwa [htop]
    | succ k ih =>
      obtain ⟨h₁, -, h₃, h₄⟩ := chain_next (D := D) a hk
      have hprev := ih (by omega) (by
        have h := cross_rel_tailPoint_chord (D := D) (a := (D.chain a)[k].1)
          (r := (D.chain a)[k].2) (chain_pos a (by omega)) (chain_pos a (by omega)).le le_rfl
        rwa [Prod.mk.eta, add_sub_cancel_right] at h)
      rw [show ((G.mate (D.chain a)[k]).1, G.sideStart D.x (G.mate (D.chain a)[k])) =
        ((D.chain a)[k + 1].1, G.sideStart D.x (D.chain a)[k + 1] +
          D.x (D.chain a)[k + 1].1 (D.chain a)[k + 1].2) from Prod.ext h₁.symm h₄.symm] at hprev
      exact cross_rel_trans (tailPoint_mem ⟨(D.isLength_v.1 a).le, le_rfl⟩)
        (hmem h₃.le le_rfl) (hμmem _ hk) hprev hchord
  obtain ⟨h₁, -, h₃⟩ := chain_final (D := D) a (k := (D.chain a).length - 1) (by omega)
  have h := step ((D.chain a).length - 1) (by omega)
  rwa [h₁, h₃] at h

/-- Glued points of the short sides have glued images. -/
theorem cross_rel_tailPoint {p q : G.Dart × ℝ} (hp : p.2 ∈ Set.Icc 0 (D.v p.1))
    (hq : q.2 ∈ Set.Icc 0 (D.v q.1)) (h : D.cross.Rel p q) :
    D.cross.Rel (D.tailPoint p) (D.tailPoint q) := by
  refine (cross_induction (S := fun p q => p.2 ∈ Set.Icc 0 (D.v p.1) → q.2 ∈ Set.Icc 0 (D.v q.1) →
      D.cross.Rel (D.tailPoint p) (D.tailPoint q))
    (fun d t ht _ _ => ?_) (fun p q h hq hp => (h hp hq).symm) (fun p q s hq h h' hp hs => ?_)
    (fun d _ _ => cross_rel_tailPoint_corner d)
    (fun a r u hr hu₀ hu₁ _ _ => cross_rel_tailPoint_chord hr hu₀ hu₁) hp hq h) hp hq
  · exact cross_rel_refl (tailPoint_mem (p := (d, t)) ht)
  · exact cross_rel_trans (tailPoint_mem hp) (tailPoint_mem hq) (tailPoint_mem hs) (h hp hq)
      (h' hq hs)

/-- Successive strands of an image are glued by the chord between them. -/
theorem cross_junction (D : g.GluingData) {s t : g.Strands} (h₁ : t.1 = s.1)
    (h₂ : (t.2 : ℕ) = s.2 + 1) {y : ℝ} (hy : y ∈ Set.Icc 0 (D.v s.1)) :
    D.cross.Rel (G.τ s.over, D.v s.over - (g.strandPos D.v g.growth s + y / g.growth))
      (t.over, g.strandPos D.v g.growth t + y / g.growth) := by
  have ht0 : (t.2 : ℕ) ≠ 0 := by omega
  have hn : g.nextStrand t = g.strandRev s := by
    rw [show g.nextStrand t = g.strandCross t ht0 from dif_neg ht0]
    refine FatMap.strand_ext (by simp only [strandCross, strandRev, h₁]) ?_
    simp only [strandCross, strandRev, h₁, h₂]
    omega
  obtain ⟨hx, hμ⟩ := D.turn_mate t ht0
  obtain ⟨hlo, hhi⟩ := D.strandPos_mem t ht0
  have hturn := D.strandPos_turn t ht0
  rw [hn, D.strandPos_of_isRev ((g.isRev_iff s _).2 rfl)] at hturn
  rw [h₁] at hhi hturn
  have hy₁ := div_le_div_of_nonneg_right hy.2 D.growth_pos.le
  have hy₀ := div_nonneg hy.1 D.growth_pos.le
  have h := cross_rel_chord (D := D) (a := t.over) (r := g.turnKey t (g.nextStrand t)) hx
    (u := g.strandPos D.v g.growth t + y / g.growth -
      G.sideStart D.x (t.over, g.turnKey t (g.nextStrand t))) (by linarith) (by linarith)
  rw [add_sub_cancel] at h
  have e₁ : (G.mate (t.over, g.turnKey t (g.nextStrand t))).1 = G.τ s.over := by
    rw [hμ, hn]
    exact g.over_strandRev s
  rw [e₁] at h
  refine Or.symm ?_
  rwa [show D.v s.over - (g.strandPos D.v g.growth s + y / g.growth) =
      G.sideStart D.x (G.mate (t.over, g.turnKey t (g.nextStrand t))) +
          D.x t.over (g.turnKey t (g.nextStrand t)) -
        (g.strandPos D.v g.growth t + y / g.growth -
          G.sideStart D.x (t.over, g.turnKey t (g.nextStrand t))) by rw [hn]; linarith]

/-- Along the interval of a chord end the image rises or falls with it. -/
private theorem tailPoint_height_interval (ha : a ∈ G.marked) (hr : 0 < D.x a r) (hu₀ : 0 ≤ u)
    (hu₁ : u ≤ D.x a r) :
    g.growth * D.cross.height (D.tailPoint (a, G.sideStart D.x (a, r) + u)).1
          (D.tailPoint (a, G.sideStart D.x (a, r) + u)).2 -
        D.cross.height a (G.sideStart D.x (a, r) + u) =
      g.growth * D.cross.height (D.tailPoint (a, G.sideStart D.x (a, r))).1
          (D.tailPoint (a, G.sideStart D.x (a, r))).2 -
        D.cross.height a (G.sideStart D.x (a, r)) := by
  obtain ⟨he, -⟩ := D.endImage_mate a r hr
  obtain ⟨h₁, h₂⟩ := D.endPos_mem a r hr
  have hu₁' := div_le_div_of_nonneg_right hu₁ D.growth_pos.le
  have hu₀' := div_nonneg hu₀ D.growth_pos.le
  have hm : (g.endImage (a, r)).1 ∈ G.marked := g.over_mem_marked (g.isMarked_first ha)
  have hiff := g.imageKey_le_valence_iff (e := (a, r)) ha (D.isChordEnd he).1.ne'
  set w := g.strandPos D.v g.growth (g.first a) + G.sideStart D.x (a, r) / g.growth -
    G.sideStart D.x (g.endImage (a, r)) with hw
  have hwu := cross_height_interval (D := D) hm he (u := w + u / g.growth) (by linarith)
    (by linarith)
  have hw0 := cross_height_interval (D := D) hm he (u := w) (by linarith) (by linarith)
  rw [cross_height_interval ha hr hu₀ hu₁]
  rw [show D.tailPoint (a, G.sideStart D.x (a, r) + u) = ((g.endImage (a, r)).1,
      G.sideStart D.x (g.endImage (a, r)) + (w + u / g.growth)) from
      Prod.ext rfl (by simp only [tailPoint, add_div, hw]; ring),
    show D.tailPoint (a, G.sideStart D.x (a, r)) = ((g.endImage (a, r)).1,
      G.sideStart D.x (g.endImage (a, r)) + w) from
      Prod.ext rfl (by simp only [tailPoint, hw]; ring)]
  simp only at hwu hw0 ⊢
  change _ = _ + (if g.imageKey (a, r) ≤ G.valence (g.first a).over then _ else _) at hwu hw0
  rw [hwu, hw0]
  have hgr := D.growth_pos.ne'
  by_cases hle : r ≤ G.valence a
  · rw [if_pos hle, if_pos (hiff.2 hle), if_pos (hiff.2 hle)]
    field_simp
    ring
  · rw [if_neg hle, if_neg (fun h => hle (hiff.1 h)), if_neg (fun h => hle (hiff.1 h))]
    field_simp
    ring

/-- The gap at an uncovered dart goes to the gap at the image of the dart. -/
private theorem tailPoint_gap (ha : a ∈ G.marked) (hcov : ¬ G.IsCovered D.x a) :
    (D.tailPoint (a, G.sideStart D.x (a, G.valence a))).2 =
      G.sideStart D.x ((g.first a).over, G.valence (g.first a).over) := by
  have hK := keyBound_of_mem ha
  -- a forward end at the dart, and a backward end from the chord over the corner before it
  obtain ⟨q, i, k, rfl, hik, hk, hx⟩ := D.exists_over_corner a ha
  obtain rfl : i = 0 := by
    by_contra hi
    exact hcov ⟨q, i, k, rfl, Nat.pos_of_ne_zero hi, hik, hk, hx⟩
  simp only [pow_zero, Equiv.Perm.one_apply] at ha hcov hK ⊢
  obtain ⟨p, i, k', hp, hik', hk', hx'⟩ :=
    D.exists_over_corner (G.σ.symm q) ((G.σ_mem_marked _).1 (by simpa using ha))
  obtain rfl : k' = i + 1 := by
    by_contra hne
    refine hcov ⟨p, i + 1, k', ?_, by omega, by omega, hk', hx'⟩
    rw [pow_succ', Equiv.Perm.mul_apply, hp, Equiv.apply_symm_apply]
  have hμ : (G.mate (p, i + 1)).1 = q := by
    rw [mate_of_le hk', pow_succ', Equiv.Perm.mul_apply, hp, Equiv.apply_symm_apply]
  have hsv : G.SameVertex p q := hμ ▸ sameVertex_mateDart (p, i + 1)
  have hs : G.valence q < (G.mate (p, i + 1)).2 := by
    show _ < G.keyBound p - (i + 1)
    rw [← keyBound_eq_of_sameVertex hsv, hK]
    rw [← valence_eq_of_sameVertex hsv] at hk'
    omega
  have hxs := D.x_mate_pos hx'
  rw [hμ] at hxs
  -- the largest forward and the smallest backward key
  obtain ⟨k₁, hk₁, hk₁max⟩ := Set.exists_max_image {j | j ≤ G.valence q ∧ 0 < D.x q j} id
    ((Set.finite_le_nat _).subset fun _ h => h.1) ⟨k, hk, hx⟩
  obtain ⟨s₁, hs₁, hs₁min⟩ := Set.exists_min_image
    {j | G.valence q < j ∧ j < G.keyBound q ∧ 0 < D.x q j} id
    ((Set.finite_lt_nat _).subset fun _ h => h.2.1) ⟨_, hs, (D.isChordEnd hxs).2, hxs⟩
  simp only [Set.mem_ofPred_eq, id] at hk₁max hs₁min hk₁ hs₁
  have hg₁ : G.sideStart D.x (q, k₁) = G.sideStart D.x (q, G.valence q) := by
    rcases hk₁.1.eq_or_lt with e | e
    · rw [e]
    · rw [D.sideStart_eq_of_gap e (by omega) fun j h₁ h₂ => le_antisymm (not_lt.1 fun h =>
        absurd (hk₁max j ⟨h₂.le, h⟩) (not_le.2 h₁)) (D.x_nonneg _ _),
        show D.x q (G.valence q) = 0 from le_antisymm (not_lt.1 fun h =>
          absurd (hk₁max _ ⟨le_rfl, h⟩) (not_le.2 e)) (D.x_nonneg _ _), add_zero]
  have hg₂ : G.sideStart D.x (q, s₁) + D.x q s₁ = G.sideStart D.x (q, G.valence q) :=
    (D.sideStart_eq_of_gap hs₁.1 hs₁.2.1 fun j h₁ h₂ => le_antisymm (not_lt.1 fun h =>
      absurd (hs₁min j ⟨h₁, by omega, h⟩) (not_le.2 h₂)) (D.x_nonneg _ _)).symm
  -- their images stay on their sides of the gap
  obtain ⟨he₁, -⟩ := D.endImage_mate q k₁ hk₁.2
  obtain ⟨he₂, -⟩ := D.endImage_mate q s₁ hs₁.2.2
  obtain ⟨hl₁, -⟩ := D.endPos_mem q k₁ hk₁.2
  obtain ⟨-, hu₂⟩ := D.endPos_mem q s₁ hs₁.2.2
  have hf₁ := (g.imageKey_le_valence_iff (e := (q, k₁)) ha (D.isChordEnd he₁).1.ne').2 hk₁.1
  have hb₂ : G.valence (g.first q).over < g.imageKey (q, s₁) := not_le.1 fun h =>
    absurd ((g.imageKey_le_valence_iff (e := (q, s₁)) ha (D.isChordEnd he₂).1.ne').1 h)
      (not_le.2 hs₁.1)
  have hlow : G.sideStart D.x ((g.first q).over, G.valence (g.first q).over) ≤
      G.sideStart D.x (g.endImage (q, k₁)) := by
    rcases hf₁.eq_or_lt with e | e
    · exact le_of_eq (congrArg (fun j => G.sideStart D.x ((g.first q).over, j)) e.symm)
    · exact le_trans (le_add_of_nonneg_right (D.x_nonneg _ _)) (D.sideStart_add_le_of_lt e)
  have hhigh := D.sideStart_add_le_of_lt (a := (g.first q).over) hb₂
  change G.sideStart D.x (g.endImage (q, s₁)) +
    D.x (g.endImage (q, s₁)).1 (g.endImage (q, s₁)).2 ≤ _ at hhigh
  show g.strandPos D.v g.growth (g.first q) + G.sideStart D.x (q, G.valence q) / g.growth = _
  have hadd := add_div (G.sideStart D.x (q, s₁)) (D.x q s₁) g.growth
  rw [hg₂] at hadd
  rw [hg₁] at hl₁
  linarith

/-- At a marked vertex the heights shrink by the factor. -/
theorem cross_height_tailPoint (ha : a ∈ G.marked) (ht : t ∈ Set.Icc 0 (D.v a)) :
    D.cross.height (D.tailPoint (a, t)).1 (D.tailPoint (a, t)).2 =
      D.cross.height a t / g.growth := by
  set F : G.Dart → ℝ → ℝ := fun d t => g.growth * D.cross.height (D.tailPoint (d, t)).1
    (D.tailPoint (d, t)).2 - D.cross.height d t with hF
  suffices h : F a t = 0 by
    rw [eq_div_iff D.growth_pos.ne']
    simp only [hF] at h
    linarith
  -- the difference is constant on every side
  have hstarts : ∀ d ∈ G.marked, ∀ k, F d (G.sideStart D.x (d, k)) = F d 0 := by
    intro d hd k
    suffices h : ∀ n k, G.keyBound d ≤ k + n → F d (G.sideStart D.x (d, k)) = F d 0 from
      h (G.keyBound d) k (Nat.le_add_left _ _)
    intro n
    induction n with
    | zero =>
      intro k hk
      rw [D.sideStart_eq_zero fun j hj => D.x_eq_zero d j (Or.inr (by omega))]
    | succ n ih =>
      intro k hk
      rcases lt_or_ge (k + 1) (G.keyBound d) with hlt | hge
      · rw [D.sideStart_eq_of_gap (Nat.lt_succ_self k) hlt fun j h₁ h₂ => absurd h₁ (by omega)]
        rcases (D.x_nonneg d (k + 1)).eq_or_lt with h0 | hpos
        · rw [← h0, add_zero]
          exact ih (k + 1) (by omega)
        · rw [← ih (k + 1) (by omega)]
          exact tailPoint_height_interval hd hpos hpos.le le_rfl
      · rw [D.sideStart_eq_zero fun j hj => D.x_eq_zero d j (Or.inr (by omega))]
  have hside : ∀ d ∈ G.marked, ∀ t ∈ Set.Icc 0 (D.v d), F d t = F d 0 := by
    intro d hd t ht
    rcases ht.2.eq_or_lt with rfl | hlt
    · rw [← D.sideStart_zero d, hstarts d hd 0]
    · obtain ⟨r, hr, h₁, h₂⟩ := D.exists_interval ht.1 hlt
      rw [← hstarts d hd r]
      have := tailPoint_height_interval hd hr (u := t - G.sideStart D.x (d, r)) (by linarith)
        (by linarith)
      rwa [add_sub_cancel] at this
  -- it does not change at corners
  have hrelh : ∀ {p q : G.Dart × ℝ}, D.cross.Rel p q →
      D.cross.height p.1 p.2 = D.cross.height q.1 q.2 := by
    rintro p q (⟨-, -, -, h, -⟩ | ⟨-, -, -, h, -⟩)
    exacts [h.symm, h]
  have hnext : ∀ d ∈ G.marked, F (G.σ d) 0 = F d 0 := fun d hd => by
    rw [← hside d hd (D.v d) ⟨(D.isLength_v.1 d).le, le_rfl⟩]
    simp only [hF]
    rw [hrelh (cross_rel_tailPoint_corner d), hrelh (cross_rel_corner d)]
  -- it is zero at the puncture
  obtain ⟨c, hac, hc, hcov⟩ := exists_uncovered (D := D) ha
  have hgapimg := tailPoint_gap (D := D) hc hcov
  have hzero : F c (G.sideStart D.x (c, G.valence c)) = 0 := by
    simp only [hF, hgapimg]
    rw [cross_gap_eq_zero hc hcov]
    rw [show (D.tailPoint (c, G.sideStart D.x (c, G.valence c))).1 = (g.first c).over from rfl,
      cross_gap_eq_zero (g.over_mem_marked (g.isMarked_first hc))
        (D.not_isCovered_base c hc hcov), mul_zero, sub_zero]
  rw [hstarts c hc] at hzero
  obtain ⟨m, -, rfl⟩ := exists_pow_lt_valence hac.symm
  rw [hside _ ha t ht]
  clear ht ha hac
  induction m with
  | zero => simpa using hzero
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hnext _ ((sameVertex_σ_pow c m).mem_marked.1 hc)]
    exact ih

end FatMap.GluingData

end FatGraph

end Surface

end
