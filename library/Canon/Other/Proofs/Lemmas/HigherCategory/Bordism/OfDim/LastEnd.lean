import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.NormalDeformation
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OfDim.Extension
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Restrict
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.PrismSimplex

/-!
# Moving the last end of families of bordisms in one direction

The intervals of a family are trimmed to outer thirds, away from the last one for the others and to
its last third for the last; then the last is taken to `[0, 1]` and all are shrunk. This is a path
natural in the parameter which commutes with restricting to the last interval. After it the other
intervals lie below time `0`, so a path of the last end lifts from a given start with the other ends
kept.

## Main definitions

* `Canon.Bordism.BordismFamilyOfDim.lastPath`: the path.

## Main results

* `Canon.Bordism.BordismFamilyOfDim.exists_lift_lastEnd`: the lifting.
-/

open CategoryTheory Simplicial Set

namespace Canon.Bordism

variable {a b : SimplexCategory} {l : ℕ}

namespace IntervalFamily

variable {k k' : ℕ} (I : IntervalFamily k l) (u : C(TopologicalSimplex l, unitInterval))

/-- The intervals at the stage `u` of trimming the last one to its last third and each other one
to its first third. -/
noncomputable def trimLast : IntervalFamily k l where
  lo j s := if j = Fin.last k then I.lo j s + (u s : ℝ) * (2 / 3) * (I.hi j s - I.lo j s)
    else I.lo j s
  hi j s := if j = Fin.last k then I.hi j s
    else I.hi j s - (u s : ℝ) * (2 / 3) * (I.hi j s - I.lo j s)
  continuous_lo j := by
    have h₁ := I.continuous_lo j
    have h₂ := I.continuous_hi j
    have h₃ : Continuous fun s ↦ (u s : ℝ) := continuous_subtype_val.comp u.continuous
    split_ifs <;> fun_prop
  continuous_hi j := by
    have h₁ := I.continuous_lo j
    have h₂ := I.continuous_hi j
    have h₃ : Continuous fun s ↦ (u s : ℝ) := continuous_subtype_val.comp u.continuous
    split_ifs <;> fun_prop
  lo_lt_hi j s := by
    have h := I.lo_lt_hi j s
    have h₁ := mul_le_of_le_one_left (sub_pos.2 h).le
      (show (u s : ℝ) * (2 / 3) ≤ 2 / 3 * 1 by linarith [(u s).2.2] |>.trans (by norm_num))
    have h₂ := mul_le_mul_of_nonneg_right
      (show (u s : ℝ) * (2 / 3) ≤ 2 / 3 by linarith [(u s).2.2]) (sub_pos.2 h).le
    split_ifs <;> linarith
  monotone_lo s i j hij := by
    have h := I.monotone_lo s hij
    have h' := mul_nonneg (mul_nonneg (u s).2.1 (by norm_num : (0 : ℝ) ≤ 2 / 3))
      (sub_pos.2 (I.lo_lt_hi j s)).le
    dsimp only at h ⊢
    rcases eq_or_ne i (Fin.last k) with hi | hi
    · obtain rfl : j = i := le_antisymm (hi ▸ Fin.le_last j) hij
      exact le_rfl
    · rw [if_neg hi]
      split_ifs <;> linarith
  monotone_hi s i j hij := by
    have h := I.monotone_hi s hij
    have h' := mul_nonneg (mul_nonneg (u s).2.1 (by norm_num : (0 : ℝ) ≤ 2 / 3))
      (sub_pos.2 (I.lo_lt_hi i s)).le
    dsimp only at h ⊢
    rcases eq_or_ne i (Fin.last k) with hi | hi
    · obtain rfl : j = i := le_antisymm (hi ▸ Fin.le_last j) hij
      exact le_rfl
    · rw [if_neg hi]
      split_ifs
      · linarith
      · have h₁ := I.monotone_lo s hij
        dsimp only at h₁
        have hu₁ := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 1 - (u s : ℝ) * (2 / 3) by
          linarith [(u s).2.2])
        have hu₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (u s).2.1
          (by norm_num : (0 : ℝ) ≤ 2 / 3))
        linarith

/-- The trimmed intervals lie inside the given ones. -/
theorem lo_le_trimLast (j : Fin (k + 1)) (s : TopologicalSimplex l) :
    I.lo j s ≤ (I.trimLast u).lo j s ∧ (I.trimLast u).hi j s ≤ I.hi j s := by
  have h := mul_nonneg (mul_nonneg (u s).2.1 (by norm_num : (0 : ℝ) ≤ 2 / 3))
    (sub_pos.2 (I.lo_lt_hi j s)).le
  simp only [trimLast]
  constructor <;> split_ifs <;> linarith

/-- Before trimming starts nothing changes. -/
theorem trimLast_eq_self (hu : ∀ s, u s = 0) : I.trimLast u = I := by
  ext j s <;> simp [trimLast, hu]

/-- At the end of trimming the other intervals end before the last one starts. -/
theorem trimLast_hi_lt_lo {j : Fin (k + 1)} (hj : j ≠ Fin.last k) {s : TopologicalSimplex l}
    (hu : u s = 1) : (I.trimLast u).hi j s < (I.trimLast u).lo (Fin.last k) s := by
  have h₁ := I.monotone_lo s (Fin.le_last j)
  have h₂ := I.monotone_hi s (Fin.le_last j)
  have h₃ := I.lo_lt_hi (Fin.last k) s
  simp only [trimLast, if_neg hj, if_true, hu, Set.Icc.coe_one] at h₁ h₂ ⊢
  linarith

/-- Trimming commutes with changes of the parameter and maps of indices reflecting the last. -/
theorem trimLast_reindex (I : IntervalFamily k b.len)
    (u : C(TopologicalSimplex b.len, unitInterval)) (g : Fin (k' + 1) →o Fin (k + 1)) (f : a ⟶ b)
    (hg : ∀ j, g j = Fin.last k ↔ j = Fin.last k') :
    (I.reindex g f).trimLast (u.comp (TopologicalSimplex.map f)) = (I.trimLast u).reindex g f := by
  ext j s <;> simp [trimLast, reindex, hg]

end IntervalFamily

namespace BordismFamilyOfDim

variable {D n m : ℕ} {k k' : Fin n → ℕ}

/-- Whether a point is in a reindexed family. -/
theorem mem_reindex_part (σ : BordismFamilyOfDim D n m k b.len)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) {β : Fin m} {p : Point n a.len} :
    p ∈ (σ.reindex some g f).part β ↔ timeParam p ∈ (σ.intervals.reindex g f).box ∧
      (p.1, TopologicalSimplex.map f p.2) ∈ σ.part β :=
  ⟨fun ⟨hb, _, hγ, hp⟩ ↦ ⟨hb, Option.some_injective _ hγ ▸ hp⟩,
    fun h ↦ ⟨h.1, β, rfl, h.2⟩⟩

/-- Families over the same grid with the same points over its box are equal. -/
theorem eq_of_mem_box {σ σ' : BordismFamilyOfDim D n m k l} (hI : σ.intervals = σ'.intervals)
    (h : ∀ β p, timeParam p ∈ σ.intervals.box → (p ∈ σ.part β ↔ p ∈ σ'.part β)) : σ = σ' :=
  BordismFamilyOfDim.ext hI (funext fun β ↦ Set.ext fun p ↦
    ⟨fun hp ↦ (h β p ((σ.isBordismFamily β).mem_box p hp)).1 hp,
      fun hp ↦ (h β p (hI ▸ (σ'.isBordismFamily β).mem_box p hp)).2 hp⟩)

end BordismFamilyOfDim

variable {D m : ℕ} {k k' : Fin 1 → ℕ}

/-- A grid in one direction trimmed to outer thirds. -/
noncomputable def IntervalGrid.trimLast (I : IntervalGrid k l)
    (u : C(TopologicalSimplex l, unitInterval)) : IntervalGrid k l :=
  fun i ↦ (I i).trimLast u

/-- Trimming the last interval refines a grid. -/
theorem IntervalGrid.refines_trimLast (I : IntervalGrid k l)
    (u : C(TopologicalSimplex l, unitInterval)) :
    (I.trimLast u).Refines I (ContinuousMap.id _) :=
  fun i j s ↦ ⟨j, (I i).lo_le_trimLast u j s⟩

namespace BordismFamilyOfDim

variable (x : BordismFamilyOfDim D 1 m k l) (u : C(TopologicalSimplex l, unitInterval))

/-- The move taking the last trimmed interval to `[0, 1]`. -/
noncomputable abbrev lastMove : AmbientMove 1 l :=
  .normalize (x.intervals.trimLast u) 0 (Fin.last _) u

/-- The family trimmed, its last interval taken to `[0, 1]`. -/
noncomputable def normalizeLast : BordismFamilyOfDim D 1 m k l :=
  (x.restrict (ContinuousMap.id _) (x.intervals.trimLast u) (x.intervals.refines_trimLast u)).move
    (x.lastMove u) ((x.intervals.trimLast u).normalize 0 (Fin.last _) u)
    (AmbientMove.mapsGrid_normalize _ _ _ u)

/-- The path of trimming, normalising and shrinking. -/
noncomputable def lastPath : BordismFamilyOfDim D 1 m k l :=
  (x.normalizeLast u).restrict (ContinuousMap.id _) ((x.normalizeLast u).intervals.shrink u)
    (IntervalGrid.refines_shrink _ u)

/-- The path consists of the normalised family over the shrunk grid. -/
theorem mem_lastPath {β : Fin m} {p : Point 1 l} :
    p ∈ (x.lastPath u).part β ↔
      timeParam p ∈ ((x.normalizeLast u).intervals.shrink u).box ∧
        p ∈ (x.normalizeLast u).part β :=
  Iff.rfl

/-- The move of the last end keeps the coordinates. -/
theorem lastMove_apply_coord (q : Point 1 l) : ((x.lastMove u).apply q).1.1 = q.1.1 := by
  show shiftMix ((0 : unitInterval) : ℝ) 0 q.1.1 = q.1.1
  rw [Set.Icc.coe_zero, shiftMix_zero]

/-- Every point is the moved image of one with the same coordinates and parameter. -/
theorem exists_lastMove_apply (p : Point 1 l) :
    ∃ q, (x.lastMove u).apply q = p ∧ q.1.1 = p.1.1 := by
  set I := x.intervals.trimLast u 0
  have hne := (I.normalSlope_pos (Fin.last _) u p.2).ne'
  let t := (p.1.2 0 + (u p.2 : ℝ) * I.lo (Fin.last _) p.2 /
    (I.hi (Fin.last _) p.2 - I.lo (Fin.last _) p.2)) / I.normalSlope (Fin.last _) u p.2
  refine ⟨((p.1.1, fun _ ↦ t), p.2), ?_, rfl⟩
  refine Prod.ext (Prod.ext (lastMove_apply_coord x u _) (funext fun i ↦ ?_)) rfl
  obtain rfl := Subsingleton.elim i 0
  show (x.lastMove u).time 0 (t, p.2) = _
  simp only [lastMove, AmbientMove.normalize, Function.update_self, IntervalFamily.normalTime, t]
  rw [mul_div_cancel₀ _ hne]
  ring

/-- Before the path starts the family is unchanged. -/
theorem lastPath_eq_self (hu : ∀ s, (u s : ℝ) = 0) : x.lastPath u = x := by
  have hu' : ∀ s, u s = 0 := fun s ↦ Subtype.ext (hu s)
  have hT : x.intervals.trimLast u = x.intervals := funext fun i ↦
    (x.intervals i).trimLast_eq_self u hu'
  have hN : (x.normalizeLast u).intervals = x.intervals := by
    show (x.intervals.trimLast u).normalize 0 _ u = _
    rw [IntervalGrid.normalize_eq_self _ _ _ u hu', hT]
  have hI : (x.lastPath u).intervals = x.intervals := by
    show (x.normalizeLast u).intervals.shrink u = _
    rw [hN, IntervalGrid.shrink_eq_self _ hu]
  have hF : ∀ q, (x.lastMove u).apply q = q := fun q ↦ AmbientMove.apply_eq_self rfl rfl
    fun i y ↦ AmbientMove.time_normalize_of_eq_zero _ _ _ u (hu' _) i y
  refine eq_of_mem_box hI fun β p hp ↦ ⟨fun hpe ↦ ?_, fun hpe ↦ ?_⟩
  · obtain ⟨q, hq, rfl⟩ := ((mem_lastPath x u).1 hpe).2
    rw [hF]
    exact hq.2
  · refine (mem_lastPath x u).2 ⟨hp, p, ⟨?_, hpe⟩, hF p⟩
    show timeParam p ∈ (x.intervals.trimLast u).box
    rw [hT]
    exact (x.isBordismFamily β).mem_box p hpe

/-- At the end of normalising the last interval is `[0, 1]`. -/
theorem normalizeLast_last (hu : ∀ s, u s = 1) (s : TopologicalSimplex l) :
    ((x.normalizeLast u).intervals 0).lo (Fin.last _) s = 0 ∧
      ((x.normalizeLast u).intervals 0).hi (Fin.last _) s = 1 :=
  ((x.intervals.trimLast u).isNormal_normalize 0 (Fin.last _) u hu).2 s

/-- At the end of normalising the other intervals lie below time `0`. -/
theorem normalizeLast_hi_neg (hu : ∀ s, u s = 1) {j : Fin (k 0 + 1)} (hj : j ≠ Fin.last _)
    (s : TopologicalSimplex l) : ((x.normalizeLast u).intervals 0).hi j s < 0 := by
  have h : ∀ j, ((x.normalizeLast u).intervals 0).hi j s =
      ((x.intervals.trimLast u 0).normalize (Fin.last _) u).hi j s := fun j ↦ by
    show ((x.intervals.trimLast u).normalize 0 _ u 0).hi j s = _
    rw [IntervalGrid.normalize, Function.update_self]
  rw [h, ← ((x.intervals.trimLast u 0).normalize_of_eq_one (Fin.last _) u (hu s)).1]
  exact (x.intervals.trimLast u 0).strictMono_normalTime _ u s
    ((x.intervals 0).trimLast_hi_lt_lo u hj (hu s))

section Reindex

variable (x : BordismFamilyOfDim D 1 m k b.len) (u : C(TopologicalSimplex b.len, unitInterval))
  (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b)
  (hg : ∀ i j, g i j = Fin.last _ ↔ j = Fin.last _)
include hg

/-- Normalising commutes with reindexing along maps reflecting the last index. -/
theorem normalizeLast_reindex :
    (x.reindex some g f).normalizeLast (u.comp (TopologicalSimplex.map f)) =
      (x.normalizeLast u).reindex some g f := by
  have hT : (x.reindex some g f).intervals.trimLast (u.comp (TopologicalSimplex.map f)) =
      (x.intervals.trimLast u).reindex g f := funext fun i ↦
    (x.intervals i).trimLast_reindex u (g i) f (hg i)
  have hj : ∀ j : Fin 1, j ≠ 0 → k' j = k j ∧ ∀ y, (g j y : ℕ) = y :=
    fun j hj ↦ absurd (Subsingleton.elim j 0) hj
  have hI : ((x.reindex some g f).normalizeLast (u.comp (TopologicalSimplex.map f))).intervals =
      ((x.normalizeLast u).reindex some g f).intervals := by
    show IntervalGrid.normalize _ 0 _ _ = _
    rw [hT]
    exact IntervalGrid.normalize_reindex 0 (Fin.last _) _ u g f (Fin.last _) ((hg 0 _).2 rfl) hj
  have hF : ∀ e s, ((x.reindex some g f).lastMove (u.comp (TopologicalSimplex.map f))).apply
      (e, s) = (((x.lastMove u).apply (e, TopologicalSimplex.map f s)).1, s) :=
    AmbientMove.apply_eq_of_time (fun _ ↦ rfl) (fun _ ↦ rfl) fun i y s ↦ by
      show (AmbientMove.normalize _ 0 _ _).time i (y, s) = _
      rw [hT]
      exact AmbientMove.time_normalize_reindex 0 (Fin.last _) _ u g f (Fin.last _)
        ((hg 0 _).2 rfl) hj i y s
  refine eq_of_mem_box hI fun β p hp ↦ ⟨?_, fun hpe ↦ ?_⟩
  · have hp' : timeParam p ∈ ((x.normalizeLast u).intervals.reindex g f).box := by
      rw [hI] at hp
      exact hp
    rintro ⟨⟨e, s⟩, ⟨hb, hq⟩, rfl⟩
    refine (mem_reindex_part _ g f).2 ⟨hp', ?_⟩
    rw [hF]
    exact ⟨(e, TopologicalSimplex.map f s), ⟨(x.intervals.trimLast u).mapsTo_box_reindex g f
      (x := timeParam ((e, s) : Point 1 a.len)) (hT ▸ hb),
        ((mem_reindex_part x g f).1 hq).2⟩, rfl⟩
  · obtain ⟨⟨e, s'⟩, ⟨-, hq⟩, heq⟩ := ((mem_reindex_part _ g f).1 hpe).2
    obtain rfl : s' = TopologicalSimplex.map f p.2 := congrArg Prod.snd heq
    have hp' : ((x.reindex some g f).lastMove (u.comp (TopologicalSimplex.map f))).apply
        (e, p.2) = p := by
      rw [hF, heq]
    have hb : timeParam ((e, p.2) : Point 1 a.len) ∈
        ((x.reindex some g f).intervals.trimLast (u.comp (TopologicalSimplex.map f))).box := by
      refine ((AmbientMove.mapsGrid_normalize _ 0 (Fin.last _)
        (u.comp (TopologicalSimplex.map f))).mem_box_iff _).1 ?_
      rw [← AmbientMove.timeParam_apply, hp']
      exact hp
    refine ⟨(e, p.2), ⟨hb, (mem_reindex_part x g f).2 ⟨?_, hq⟩⟩, hp'⟩
    have hb' := ((x.reindex some g f).intervals.refines_trimLast
      (u.comp (TopologicalSimplex.map f))).mapsTo_box (q := timeParam ((e, p.2) : Point 1 a.len)) hb
    exact hb'

/-- The path commutes with reindexing along maps reflecting the last index. -/
theorem lastPath_reindex :
    (x.reindex some g f).lastPath (u.comp (TopologicalSimplex.map f)) =
      (x.lastPath u).reindex some g f := by
  have h := normalizeLast_reindex x u g f hg
  have hI : ((x.reindex some g f).lastPath (u.comp (TopologicalSimplex.map f))).intervals =
      ((x.lastPath u).reindex some g f).intervals := by
    show ((x.reindex some g f).normalizeLast (u.comp (TopologicalSimplex.map f))).intervals.shrink
      (u.comp (TopologicalSimplex.map f)) = ((x.normalizeLast u).intervals.shrink u).reindex g f
    rw [h]
    exact (IntervalGrid.shrink_reindex (x.normalizeLast u).intervals u g f).symm
  refine eq_of_mem_box hI fun β p hp ↦ ?_
  have hb : timeParam p ∈ ((x.lastPath u).intervals.reindex g f).box := by
    rw [hI] at hp
    exact hp
  refine ((mem_lastPath _ _).trans (and_iff_right hp)).trans ?_
  refine Iff.trans ?_ ((mem_reindex_part (x.lastPath u) g f).trans (and_iff_right hb)).symm
  rw [h, mem_reindex_part, mem_lastPath]
  refine and_congr_left fun _ ↦ iff_of_true ?_
    ((x.lastPath u).intervals.mapsTo_box_reindex g f (x := timeParam p) hb)
  refine IntervalGrid.Refines.mapsTo_box (q := timeParam p)
    (J := ((x.normalizeLast u).intervals.reindex g f).shrink
      (u.comp (TopologicalSimplex.map f))) (IntervalGrid.refines_shrink _ _) ?_
  rw [← IntervalGrid.shrink_reindex]
  exact hb

end Reindex

/-- If over some intervals a family is a product, then so is it at every stage of the path. -/
theorem part_lastPath_reindex_eq_product (x : BordismFamilyOfDim D 1 m k a.len)
    (u : C(TopologicalSimplex a.len, unitInterval)) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    {S : Set (ℕ → ℝ)} {β : Fin m}
    (h : (x.reindex some g (𝟙 a)).part β =
      {q | timeParam q ∈ (x.reindex some g (𝟙 a)).intervals.box ∧ q.1.1 ∈ S}) :
    ((x.lastPath u).reindex some g (𝟙 a)).part β =
      {p | timeParam p ∈ ((x.lastPath u).reindex some g (𝟙 a)).intervals.box ∧ p.1.1 ∈ S} := by
  ext p
  have hid : ((p.1, TopologicalSimplex.map (𝟙 a) p.2) : Point 1 a.len) = p := by
    rw [TopologicalSimplex.map_id]; rfl
  rw [mem_reindex_part, hid, mem_lastPath]
  refine and_congr_right fun hp ↦ ?_
  have hp₀ : timeParam p ∈ ((x.normalizeLast u).intervals.shrink u).box := by
    have := ((x.lastPath u).intervals).mapsTo_box_reindex g (𝟙 a) (x := timeParam p) hp
    rw [TopologicalSimplex.map_id] at this
    exact this
  obtain ⟨q, rfl, hqp⟩ := exists_lastMove_apply x u p
  rw [and_iff_right hp₀]
  show (x.lastMove u).apply q ∈ (x.lastMove u).apply '' _ ↔ _
  rw [(x.lastMove u).apply_injective.mem_set_image, lastMove_apply_coord]
  have hT : timeParam q ∈ (x.intervals.trimLast u).box := by
    refine ((AmbientMove.mapsGrid_normalize _ 0 (Fin.last _) u).mem_box_iff _).1 ?_
    exact (IntervalGrid.refines_shrink _ u).mapsTo_box hp₀
  have hg : timeParam q ∈ (x.reindex some g (𝟙 a)).intervals.box := fun i ↦ by
    obtain rfl := Subsingleton.elim i 0
    have hb := hp 0
    simp only [timeParam, IntervalGrid.reindex, IntervalFamily.reindex, Function.comp_apply,
      TopologicalSimplex.map_id, ContinuousMap.id_apply, reindex] at hb ⊢
    have h₁ := ((x.normalizeLast u).intervals 0).lo_le_shrink u (g 0 0) q.2
    have h₂ := ((x.normalizeLast u).intervals 0).lo_le_shrink u (g 0 (Fin.last _)) q.2
    have hb₁ := h₁.1.trans_lt hb.1
    have hb₂ := hb.2.trans_le h₂.2
    simp only [normalizeLast, move, restrict, IntervalGrid.normalize, Function.update_self,
      IntervalFamily.normalize, lastMove, AmbientMove.apply, AmbientMove.timeMap,
      AmbientMove.normalize, timeParam] at hb₁ hb₂
    have hm := (x.intervals.trimLast u 0).strictMono_normalTime (Fin.last _) u q.2
    exact ⟨((x.intervals 0).lo_le_trimLast u _ _).1.trans_lt (hm.lt_iff_lt.1 hb₁),
      (hm.lt_iff_lt.1 hb₂).trans_le ((x.intervals 0).lo_le_trimLast u _ _).2⟩
  have hx := congrArg (q ∈ ·) h
  simp only [eq_iff_iff] at hx
  rw [mem_reindex_part, TopologicalSimplex.map_id] at hx
  refine ⟨fun hq ↦ (hx.1 ⟨hg, hq.2⟩).2, fun hq ↦ ⟨hT, (hx.2 ⟨hg, hq⟩).2⟩⟩

/-- After the path, a path of the last end lifts from a prescribed start to a family over the
simplex containing the prism in which the other ends are kept. -/
theorem exists_lift_lastEnd {d : ℕ} {k₀ : Fin 1 → ℕ} (hk₀ : k₀ 0 = 0)
    (g : ∀ i, Fin (k₀ i + 1) →o Fin (k i + 1)) (hg : ∀ i j, g i j = Fin.last _) {l : ℕ}
    (x : BordismFamilyOfDim (d + 1) 1 m k (⦋l⦌ : SimplexCategory).len)
    (w : BordismFamilyOfDim (d + 1) 1 m k₀ (⦋2 * l + 1⦌ : SimplexCategory).len)
    (hxw : x.reindex some g (𝟙 _) = w.reindex some (fun _ ↦ OrderHom.id)
      (prismJoin (𝟙 ⦋l⦌) (SimplexCategory.const ⦋l⦌ ⦋1⦌ 0))) :
    ∃ M' : BordismFamilyOfDim (d + 1) 1 m k (⦋2 * l + 1⦌ : SimplexCategory).len,
      M'.reindex some (fun _ ↦ OrderHom.id)
          (prismJoin (𝟙 ⦋l⦌) (SimplexCategory.const ⦋l⦌ ⦋1⦌ 0)) = x.lastPath (.const _ 1) ∧
      ∀ {c : SimplexCategory} (θ : c ⟶ ⦋l⦌) (e : c ⟶ ⦋1⦌),
        (M'.reindex some (fun _ ↦ OrderHom.id) (prismJoin θ e)).reindex some g (𝟙 _) =
          (w.reindex some (fun _ ↦ OrderHom.id) (prismJoin θ e)).lastPath (.const _ 1) ∧
        ∀ g' : ∀ i, Fin (k' i + 1) →o Fin (k i + 1), (∀ i j, g' i j ≠ Fin.last _) →
          (M'.reindex some (fun _ ↦ OrderHom.id) (prismJoin θ e)).reindex some g' (𝟙 _) =
            ((x.reindex some (fun _ ↦ OrderHom.id) θ).lastPath (.const _ 1)).reindex some g'
              (𝟙 _) := by
  let p₀ : ⦋l⦌ ⟶ ⦋2 * l + 1⦌ := prismJoin (𝟙 ⦋l⦌) (SimplexCategory.const ⦋l⦌ ⦋1⦌ 0)
  let X := x.normalizeLast (.const _ 1)
  let Q := w.normalizeLast (.const _ 1)
  have hjl : ∀ i (j : Fin (k₀ i + 1)), j = Fin.last _ := fun i j ↦ by
    obtain rfl := Subsingleton.elim i 0
    exact Fin.ext (by omega)
  have hgl : ∀ i j, g i j = Fin.last _ ↔ j = Fin.last _ := fun i j ↦ iff_of_true (hg i j) (hjl i j)
  have hXQ : X.reindex some g (𝟙 _) = Q.reindex some (fun _ ↦ OrderHom.id) p₀ := by
    have h₁ := normalizeLast_reindex x (.const _ 1) g (𝟙 _) hgl
    have h₂ := normalizeLast_reindex w (.const _ 1) (fun _ ↦ OrderHom.id) p₀ fun _ _ ↦ Iff.rfl
    exact h₁.symm.trans ((congrArg (normalizeLast · (.const _ 1)) hxw).trans h₂)
  let π := TopologicalSimplex.prismFst l
  let M : BordismFamilyOfDim (d + 1) 1 m k (⦋2 * l + 1⦌ : SimplexCategory).len :=
    X.restrict π (X.intervals.comap π) (X.intervals.refines_comap π)
  let α : C(TopologicalSimplex (2 * l + 1), TopologicalSimplex (2 * l + 1)) :=
    (TopologicalSimplex.map p₀).comp π
  let β : C(TopologicalSimplex (2 * l + 1), TopologicalSimplex (2 * l + 1)) :=
    (TopologicalSimplex.prismMap l).comp (π.prodMk (TopologicalSimplex.prismSnd l))
  have hagree : ∀ e (p : Point 1 (2 * l + 1)), timeParam p ∈ M.intervals.box → 0 < p.1.2 0 →
      (p ∈ M.part e ↔ (p.1, α p.2) ∈ Q.part e) := by
    intro e p hp hpos
    have hb : timeParam ((p.1, π p.2) : Point 1 l) ∈ (X.intervals.reindex g (𝟙 ⦋l⦌)).box :=
      fun i ↦ by
        obtain rfl := Subsingleton.elim i 0
        have h := (hp 0).2
        simp only [M, restrict, IntervalGrid.comap, Function.comp_apply, timeParam] at h
        simp only [IntervalGrid.reindex, IntervalFamily.reindex, Function.comp_apply, hg,
          TopologicalSimplex.map_id, ContinuousMap.id_apply, timeParam]
        exact ⟨((x.normalizeLast_last (.const _ 1) (fun _ ↦ rfl) _).1).trans_lt hpos, h⟩
    refine (and_iff_right hp).trans ?_
    have h : ((p.1, π p.2) : Point 1 l) ∈ (X.reindex some g (𝟙 _)).part e ↔
        ((p.1, π p.2) : Point 1 l) ∈ (Q.reindex some (fun _ ↦ OrderHom.id) p₀).part e := by
      rw [hXQ]
    rw [mem_reindex_part, mem_reindex_part_iff, and_iff_right hb, TopologicalSimplex.map_id] at h
    exact h
  obtain ⟨M', hI, hM'⟩ := exists_extension (a := ⦋2 * l + 1⦌) (b := ⦋2 * l + 1⦌) hk₀ Q M
    (fun s ↦ hjl 0 0 ▸ w.normalizeLast_last (.const _ 1) (fun _ ↦ rfl) s)
    (fun s ↦ x.normalizeLast_last (.const _ 1) (fun _ ↦ rfl) (π s)) α β hagree
  have hπ : ∀ {c : SimplexCategory} (θ : c ⟶ ⦋l⦌) (e : c ⟶ ⦋1⦌) (s : TopologicalSimplex c.len),
      π (TopologicalSimplex.map (prismJoin θ e) s) = TopologicalSimplex.map θ s ∧
        β (TopologicalSimplex.map (prismJoin θ e) s) =
          TopologicalSimplex.map (prismJoin θ e) s := fun θ e s ↦ by
    rw [← TopologicalSimplex.prismMap_map]
    show _ ∧ TopologicalSimplex.prismMap l (π _, _) = _
    rw [TopologicalSimplex.prismFst_prismMap, TopologicalSimplex.prismSnd_prismMap]
    exact ⟨rfl, rfl⟩
  refine ⟨M', ?_, fun {c} θ e ↦ ⟨?_, fun g' hg' ↦ ?_⟩⟩
  · have hs : ∀ s, π (TopologicalSimplex.map p₀ s) = s := fun s ↦
      (hπ _ _ s).1.trans (by rw [TopologicalSimplex.map_id]; rfl)
    have hI' : (M'.reindex some (fun _ ↦ OrderHom.id) p₀).intervals =
        (x.lastPath (.const _ 1)).intervals := by
      show M'.intervals.reindex _ p₀ = X.intervals.shrink _
      rw [hI]
      funext i
      ext j s <;> simp [M, restrict, IntervalGrid.reindex, IntervalFamily.reindex,
        IntervalGrid.shrink, IntervalFamily.shrink, IntervalGrid.comap, hs]
    refine eq_of_mem_box hI' fun e p hp ↦ ?_
    refine (mem_reindex_part_iff _ _).trans (Iff.trans ?_ ((mem_lastPath _ _).trans
      (and_iff_right (by rw [hI'] at hp; exact hp))).symm)
    have hb : timeParam ((p.1, TopologicalSimplex.map p₀ p.2) : Point 1 (2 * l + 1)) ∈
        M'.intervals.box := M'.intervals.mapsTo_box_reindex _ p₀ (x := timeParam p) hp
    refine ((hM' e _ hb).2 (Or.inl ?_)).trans ?_
    · show TopologicalSimplex.map p₀ (π _) = _
      rw [hs]
      exact (hπ _ _ p.2).2.symm
    · show _ ∧ _ ↔ _
      rw [and_iff_right]
      · rw [hs]
      · rw [hI] at hb
        exact (M.intervals.refines_shrink _).mapsTo_box hb
  · let q := prismJoin θ e
    have h₂ : (w.reindex some (fun _ ↦ OrderHom.id) q).lastPath (.const _ 1) =
        (w.lastPath (.const _ 1)).reindex some (fun _ ↦ OrderHom.id) q :=
      lastPath_reindex w (.const _ 1) (fun _ ↦ OrderHom.id) q fun _ _ ↦ Iff.rfl
    have h₁ := M'.reindex_reindex some (fun _ ↦ OrderHom.id) q some g (𝟙 c)
    rw [h₂, h₁, Category.id_comp]
    show M'.reindex some g q = _
    have hI' : (M'.intervals.reindex g q) = (w.lastPath (.const _ 1)).intervals.reindex
        (fun _ ↦ OrderHom.id) q := by
      rw [hI]
      funext i
      obtain rfl := Subsingleton.elim i 0
      ext j s
      all_goals
        simp only [M, restrict, IntervalGrid.reindex, IntervalFamily.reindex, IntervalGrid.shrink,
          IntervalFamily.shrink, IntervalGrid.comap, Function.comp_apply, hg, lastPath]
        rw [(x.normalizeLast_last (.const _ 1) (fun _ ↦ rfl) _).1,
          (x.normalizeLast_last (.const _ 1) (fun _ ↦ rfl) _).2]
        show _ = _
        rw [hjl 0 j]
        simp only [OrderHom.id_coe, id, (w.normalizeLast_last (.const _ 1) (fun _ ↦ rfl) _).1,
          (w.normalizeLast_last (.const _ 1) (fun _ ↦ rfl) _).2, ContinuousMap.const_apply]
    refine eq_of_mem_box hI' fun e' p hp ↦ ?_
    rw [mem_reindex_part_iff, mem_lastPath]
    refine ((mem_reindex_part M' g q).trans (and_iff_right hp)).trans ?_
    have hb : timeParam ((p.1, TopologicalSimplex.map q p.2) : Point 1 (2 * l + 1)) ∈
        M'.intervals.box := M'.intervals.mapsTo_box_reindex g q (x := timeParam p) hp
    have hlo : 1 / 4 < p.1.2 0 := by
      have h := (hp 0).1
      simp only [reindex, hI, M, X, restrict, IntervalGrid.reindex, IntervalFamily.reindex,
        IntervalGrid.shrink, IntervalFamily.shrink, IntervalGrid.comap, Function.comp_apply, hg,
        timeParam, (x.normalizeLast_last (.const _ 1) (fun _ ↦ rfl) _).1,
        (x.normalizeLast_last (.const _ 1) (fun _ ↦ rfl) _).2, ContinuousMap.const_apply,
        Set.Icc.coe_one] at h
      linarith
    rw [(hM' e' _ hb).1 hlo, (hπ θ e p.2).2]
    refine (and_iff_right ?_).symm
    have hp' : timeParam p ∈ ((w.lastPath (.const _ 1)).intervals.reindex
        (fun _ ↦ OrderHom.id) q).box := hI' ▸ hp
    exact (w.lastPath (.const _ 1)).intervals.mapsTo_box_reindex (fun _ ↦ OrderHom.id) q
      (x := timeParam p) hp'
  · let q := prismJoin θ e
    have h₂ : (x.reindex some (fun _ ↦ OrderHom.id) θ).lastPath (.const _ 1) =
        (x.lastPath (.const _ 1)).reindex some (fun _ ↦ OrderHom.id) θ :=
      lastPath_reindex x (.const _ 1) (fun _ ↦ OrderHom.id) θ fun _ _ ↦ Iff.rfl
    rw [h₂, reindex_reindex, reindex_reindex, Category.id_comp, Category.id_comp]
    show M'.reindex some g' q = (x.lastPath (.const _ 1)).reindex some g' θ
    have hI' : M'.intervals.reindex g' q = (x.lastPath (.const _ 1)).intervals.reindex g' θ := by
      rw [hI]
      funext i
      ext j s <;> simp [M, lastPath, restrict, IntervalGrid.reindex, IntervalFamily.reindex,
        IntervalGrid.shrink, IntervalFamily.shrink, IntervalGrid.comap, q, (hπ θ e s).1, X]
    refine eq_of_mem_box hI' fun e' p hp ↦ ?_
    have hb : timeParam ((p.1, TopologicalSimplex.map q p.2) : Point 1 (2 * l + 1)) ∈
        M'.intervals.box := M'.intervals.mapsTo_box_reindex g' q (x := timeParam p) hp
    have hp' : timeParam p ∈ ((x.lastPath (.const _ 1)).intervals.reindex g' θ).box := hI' ▸ hp
    have hlow : p.1.2 0 < 0 :=
      (hp' 0).2.trans ((((x.normalizeLast (.const _ 1)).intervals 0).lo_le_shrink _ _ _).2.trans_lt
        (x.normalizeLast_hi_neg (.const _ 1) (fun _ ↦ rfl) (hg' 0 _) _))
    refine ((mem_reindex_part M' g' q).trans (and_iff_right hp)).trans ?_
    refine Iff.trans ?_ ((mem_reindex_part _ g' θ).trans (and_iff_right hp')).symm
    refine ((hM' e' _ hb).2 (Or.inr (hlow.le.trans (by norm_num)))).trans ?_
    show _ ∧ _ ↔ _ ∧ _
    rw [(hπ θ e p.2).1]
    refine and_congr_left fun _ ↦ iff_of_true ?_ ?_
    · rw [hI] at hb
      exact (M.intervals.refines_shrink _).mapsTo_box hb
    · exact (x.lastPath (.const _ 1)).intervals.mapsTo_box_reindex g' θ (x := timeParam p) hp'

end BordismFamilyOfDim

end Canon.Bordism
