import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.CutOffShift
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.EventlessMotion
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MovieColumns
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.RampMotion
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.SlabAgreement
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.StableColumn
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Independence
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.StableValue
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.NearbyColumnCut

/-!
# A stable value of a whole surface is the value of every fine surface near it

Where no event takes place during an interval, two small shifts of a surface that agree at the
two times have a common value over it, by one pair of cuts. A stable value asks of the shifts
that they fix the space at finitely many times of general position. A shift can be cut off at one
such time without a change of the value, so where values of fine surfaces are unique, a stable
value of the whole surface is the value of all fine surfaces near.

## Main results

* `LinkCobordism.IsShifted.isPositiveFrame_iff_of_eq_away`;
* `LinkCobordism.ColumnTheory.exists_common_value`;
* `LinkCobordism.ColumnTheory.IsStableValue.exists_forall_hasValue`.
-/

noncomputable section

open Set Metric Filter
open scoped Topology

namespace Canon.LinkCobordism

open CategoryTheory LinkHomology

/-- Shifts that agree away from a time give surfaces that agree away from it. -/
theorem IsShifted.isPositiveFrame_iff_of_eq_away {L₀ L₁ : Link}
    {T G G' : LinkCobordism L₀ L₁} {w w' : SpaceTime → SpaceTime} {δ η t : ℝ}
    (hG : T.IsShifted w G) (hG' : T.IsShifted w' G')
    (hw : IsSmallShift δ w) (hw' : IsSmallShift δ w') (hδ : δ ≤ 1 / 2)
    (h : ∀ p, η ≤ |p.2 - t| → w' p = w p) {p u v : SpaceTime} (hp : η + δ < |p.2 - t|) :
    G.IsPositiveFrame p u v ↔ G'.IsPositiveFrame p u v := by
  have hA : IsClosed {q : SpaceTime | |q.2 - t| ≤ η} :=
    isClosed_le (by fun_prop) continuous_const
  refine hG.isPositiveFrame_iff_of_notMem hG' hw hw' hδ hA
    (fun q hq => (h q (not_le.1 (show ¬|q.2 - t| ≤ η from hq)).le).symm) fun hmem => ?_
  rw [hA.cthickening_eq_biUnion_closedBall hw.nonneg] at hmem
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 hmem
  have h₁ : |p.2 - q.2| ≤ δ := by
    rw [mem_closedBall, dist_eq_norm] at hpq
    exact (le_of_eq (Real.norm_eq_abs _).symm).trans ((norm_snd_le (p - q)).trans hpq)
  linarith [abs_sub_le p.2 q.2 t, show |q.2 - t| ≤ η from hq]

namespace ColumnTheory

variable {C : Type*} [Category C] {Θ : ColumnTheory C} {L₀ L₁ : Link}

/-- Where no event takes place, two small shifts that agree at the two times give surfaces with a
common value over the interval. -/
theorem exists_common_value (hΘ : Θ.IsLawful) {T : LinkCobordism L₀ L₁} {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ Icc 0 1) (hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ) :
    ∃ ε > 0, ∀ w w', IsSmallShift ε w → IsSmallShift ε w' →
      ∀ S S' : LinkCobordism L₀ L₁, S.carrier = (fun q => q + w q) '' T.carrier →
        S'.carrier = (fun q => q + w' q) '' T.carrier →
        (∀ q ∈ T.carrier, (q + w q).2 = a ∨ (q + w q).2 = b → w' q = w q) →
        (∀ q ∈ T.carrier, (q + w q).2 ∈ Icc a b → (q + w' q).2 ∈ Icc a b) →
        ∀ X Y : DrawnDiagram, S.IsSliceAt a X.link → S'.IsSliceAt a X.link →
          S.IsSliceAt b Y.link → S'.IsSliceAt b Y.link →
          ∃ φ, Θ.HasValue S a X b Y φ ∧ Θ.HasValue S' a X b Y φ := by
  obtain ⟨D, L, hL, ⟨V⟩⟩ := T.exists_drawing_of_isGenericOver (hsub (left_mem_Icc.2 hab.le))
    (hgen a (left_mem_Icc.2 hab.le))
  obtain ⟨D', L', hL', ⟨V'⟩⟩ := T.exists_drawing_of_isGenericOver (hsub (right_mem_Icc.2 hab.le))
    (hgen b (right_mem_Icc.2 hab.le))
  obtain ⟨c, r, hcol, hout⟩ := exists_missed_column hab hsub hgen
  obtain ⟨K₀⟩ := hcol.exists_columnCut hL hL' V V'
  obtain ⟨ε₁, hε₁, hcol'⟩ := hcol.exists_stable
  obtain ⟨ε₂, hε₂, hgen'⟩ := exists_stable_generic_Icc hgen
  obtain ⟨ε₃, hε₃, hplane⟩ := K₀.motion.exists_planeMap_eq_pair hab.le hL hgen V
  obtain ⟨ε₄, hε₄, hmiss⟩ :=
    exists_stable_missed (T := T) (a := a) (b := b) fun p hp _ => hout p hp
  refine ⟨min (min (min ε₁ ε₂) (min ε₃ ε₄)) (1 / 2),
    lt_min (lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄)) one_half_pos, fun w w' hw hw' S S' hS hS'
      hends hslab X Y hSa hSa' hSb hSb' => ?_⟩
  set ε := min (min (min ε₁ ε₂) (min ε₃ ε₄)) (1 / 2)
  have h₁ : ε ≤ ε₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have h₂ : ε ≤ ε₂ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have h₃ : ε ≤ ε₃ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₄ : ε ≤ ε₄ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hSgen := hgen' w (hw.mono h₂) S hS
  have hSgen' := hgen' w' (hw'.mono h₂) S' hS'
  have hScol := hcol' w (hw.mono h₁) S hS
  have hScol' := hcol' w' (hw'.mono h₁) S' hS'
  have hSout := hmiss w (hw.mono h₄) S hS
  have hSout' := hmiss w' (hw'.mono h₄) S' hS'
  -- a pair of cuts in a disc that holds both surfaces
  obtain ⟨B, hB⟩ := ((S'.isCompact.image (f := shadowPoint)
    (by unfold shadowPoint; fun_prop)).isBounded).subset_closedBall (0 : ℝ × ℝ)
  obtain ⟨K, hK⟩ := hScol.exists_columnCut_of_le hSa hSb X.drawing Y.drawing (2 * |B| + 1)
  obtain ⟨hproper, hlist, -, -, -, -, -, -, hrange⟩ := K.isPiece
  have hdiscHole : (PictureRegion.ofDisc (0, 0) K.largeRadius c r K.outside).hole
      (Fin.castAdd K.numOutside 0) = .disc c r := by simp [PictureRegion.ofDisc]
  have hcrossHole : ∀ x, (PictureRegion.ofDisc (0, 0) K.largeRadius c r K.outside).hole
      (Fin.natAdd 1 x) = .crossing (K.outside x) := fun x => by simp [PictureRegion.ofDisc]
  obtain ⟨N⟩ := hScol'.exists_motion (c₀ := (0, 0)) (ρ := K.largeRadius) (fun p hp _ => by
    have h := mem_closedBall_zero_iff.1 (hB ⟨p, hp, rfl⟩)
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h
    show ((shadowPoint p).1 - 0) ^ 2 + ((shadowPoint p).2 - 0) ^ 2 < K.largeRadius ^ 2
    nlinarith [sq_abs (shadowPoint p).1, sq_abs (shadowPoint p).2, abs_nonneg (shadowPoint p).1,
      abs_nonneg (shadowPoint p).2, le_abs_self B]) (by
    have h := hproper.subset (Fin.castAdd K.numOutside 0)
    rwa [hdiscHole] at h)
  -- the motions agree on the cuts
  have hmem : ∀ i s, ((X.link.curve i s, a) : SpaceTime) ∈ S.carrier := fun i s =>
    hSa.1.symm.subset (mem_iUnion.2 ⟨i, s, rfl⟩)
  have hcross : ∀ k, N.planeMap (X.drawing.crossingPoint k) =
      K.motion.planeMap (X.drawing.crossingPoint k) :=
    hplane w (hw.mono h₃) S hS hSgen w' (hw'.mono h₃) S' hS' hSgen' hSa hSa' hSb hSb' K.motion N
      X.drawing
  have hpair : ∀ x, ∃ u v : EuclideanSpace ℝ (Fin 3), u ∈ X.link.image ∧ v ∈ X.link.image ∧
      v 2 < u 2 ∧ ((u 0, u 1) : ℝ × ℝ) = K.outside x ∧ ((v 0, v 1) : ℝ × ℝ) = K.outside x ∧
      ∀ j, (K.hole (Fin.natAdd 1 x) j).1 = u ∨ (K.hole (Fin.natAdd 1 x) j).1 = v := fun x => by
    have h := hlist (Fin.natAdd 1 x)
    rw [hcrossHole] at h
    obtain ⟨hk, u, v, pos, hu, hv, hlt, -, -, -, heq⟩ := h
    refine ⟨X.link.curve u.1 u.2, X.link.curve v.1 v.2, mem_iUnion.2 ⟨_, _, rfl⟩,
      mem_iUnion.2 ⟨_, _, rfl⟩, hlt, hu, hv, fun j => ?_⟩
    rw [heq j]
    generalize Fin.cast hk j = n
    fin_cases n <;> simp
  have hout' : ∀ x, N.planeMap (K.outside x) = K.motion.planeMap (K.outside x) := fun x => by
    obtain ⟨u, v, hu, hv, hlt, hux, hvx, -⟩ := hpair x
    obtain ⟨k, hk⟩ := X.drawing.exists_crossingPoint_eq hu hv
      (fun e => hlt.ne' (congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) e))
      (hux.trans hvx.symm)
    rw [← hux, ← hk]
    exact hcross k
  have hspace : ∀ i j, N.spaceMap (K.hole i j).1 = K.motion.spaceMap (K.hole i j).1 := fun i j => by
    induction i using Fin.addCases with
    | left z =>
      obtain rfl : z = 0 := Subsingleton.elim _ _
      have h := hlist (Fin.castAdd K.numOutside 0)
      rw [hdiscHole] at h
      obtain ⟨i, s, hs, -⟩ := h.1 j
      refine absurd ?_ (hSout _ (hmem i s) (left_mem_Icc.2 hab.le))
      show shadowPoint ((X.link.curve i s, a) : SpaceTime) ∈ roundDisc c r
      rw [hs]
      exact (h.sq_add_sq j).le
    | right x =>
      obtain ⟨u, v, hu, hv, hlt, hux, hvx, hj⟩ := hpair x
      obtain ⟨hv', hu'⟩ := K.motion.spaceMap_eq_of_planeMap_eq N hab hSgen hSgen' hSa hSa' hSb
        hSb' hv hu (hvx.trans hux.symm) hlt (by rw [hvx]; exact hout' x)
      rcases hj j with e | e <;> rw [e]
      exacts [hu', hv']
  have hcircle : ∀ j, N.spaceMap '' K.circle j = K.motion.spaceMap '' K.circle j := fun j => by
    obtain ⟨i, hi, -⟩ := (hrange ▸ mem_range_self j : K.circle j ∈ _)
    rw [hi]
    exact K.motion.image_range_eq_of_shift N hab hw hw' (min_le_right _ _) hS hS' hSgen hSgen'
      hSa hSa' hSb hSb' hends hslab i
  obtain ⟨g, hg⟩ := hΘ.exists_missed hScol hSa hSb hSout hSgen K
  refine ⟨𝟙 _ ≫ g, (HasValueWithin.refl hSa).step
    (isElementaryColumn_of_missed hScol hSout) trivial hSb K hg, ?_⟩
  exact (HasValueWithin.refl (P := fun _ _ _ _ => True) hSa').step
    (isElementaryColumn_of_missed hScol' hSout') trivial hSb'
    (K.withMotion N hout' hspace hcircle) (hΘ.withMotion N hout' hspace hcircle hg)

variable {X Y : DrawnDiagram} {T : LinkCobordism X.link Y.link} (hΘ : Θ.IsLawful)
include hΘ

/-- If values of fine surfaces are unique, a time of general position can be left out of those
that the shifts are to fix. -/
theorem exists_forall_hasValue_of_insert {φ : Θ.obj X ⟶ Θ.obj Y} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hgen : T.IsGenericOver t univ)
    (hval : ∀ G : LinkCobordism X.link Y.link, G.IsFine → Θ.HasSmallValues G ∧ Θ.ColumnsAbsorb G)
    {A : Set ℝ}
    (h : ∃ ε > 0, ∀ w G, IsSmallShift ε w → T.IsShifted w G → (∀ z, w (z, t) = 0) →
      (∀ s ∈ A, ∀ z, w (z, s) = 0) → G.IsFine → Θ.HasValue G 0 X 1 Y φ) :
    ∃ ε > 0, ∀ w G, IsSmallShift ε w → T.IsShifted w G → (∀ s ∈ A, ∀ z, w (z, s) = 0) →
      G.IsFine → Θ.HasValue G 0 X 1 Y φ := by
  obtain ⟨ε₀, hε₀, h⟩ := h
  rcases eq_or_lt_of_le ht.1 with rfl | ht₀
  · exact ⟨ε₀, hε₀, fun w G hw hG => h w G hw hG hw.apply_zero⟩
  rcases eq_or_lt_of_le ht.2 with rfl | ht₁
  · exact ⟨ε₀, hε₀, fun w G hw hG => h w G hw hG hw.apply_one⟩
  obtain ⟨e, he, hnear⟩ := hgen.exists_stable isClosed_univ
  obtain ⟨η, hη, hηe, hηt, hηt'⟩ : ∃ η > 0, 2 * η ≤ e ∧ 2 * η < t ∧ 2 * η < 1 - t := by
    refine ⟨min e (min t (1 - t)) / 4, by
      have := lt_min he (lt_min ht₀ (sub_pos.2 ht₁)); positivity, ?_, ?_, ?_⟩ <;>
    linarith [min_le_left e (min t (1 - t)), min_le_right e (min t (1 - t)),
      min_le_left t (1 - t), min_le_right t (1 - t), lt_min he (lt_min ht₀ (sub_pos.2 ht₁))]
  have habs : ∀ τ ∈ Icc (t - 2 * η) (t + 2 * η), |τ - t| ≤ 2 * η := fun τ hτ =>
    abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hgenI : ∀ τ ∈ Icc (t - 2 * η) (t + 2 * η), T.IsGenericOver τ univ := fun τ hτ =>
    hnear _ (isSmallShift_zero he.le) T (by simp) τ ((habs τ hτ).trans hηe)
  obtain ⟨ε₁, hε₁, hramp⟩ := exists_common_value hΘ (T := T) (a := t - 2 * η) (b := t + 2 * η)
    (by linarith) (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩) hgenI
  obtain ⟨C, hC, hcut⟩ := IsSmallShift.exists_cutOff t hη
  set m := min (min ε₀ ε₁) (min e (min (η / 2) (1 / 2)))
  have hm : 0 < m := by positivity
  refine ⟨m / C, by positivity, fun w G hw hG hA hfine => ?_⟩
  obtain ⟨w', hw', hwt, heq, hzero⟩ := hcut (m / C) w hw
  rw [mul_div_cancel₀ _ (by linarith)] at hw'
  replace hw : IsSmallShift m w := hw.mono (div_le_self hm.le hC)
  have h₀ : m ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have h₁ : m ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
  have h₂ : m ≤ e := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : m ≤ η / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₄ : m ≤ 1 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨G', -, hG'⟩ := T.exists_isShifted hw' h₄
  have haway : ∀ p u v, (p.2 < t - 3 / 2 * η ∨ t + 3 / 2 * η < p.2) →
      (G.IsPositiveFrame p u v ↔ G'.IsPositiveFrame p u v) := fun p u v hp =>
    hG.isPositiveFrame_iff_of_eq_away hG' hw hw' h₄ heq (by
      rcases hp with hp | hp
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith)
  have hlow : ∀ p u v, p.2 ∈ Ioo (-1) (t - 3 / 2 * η) →
      (G.IsPositiveFrame p u v ↔ G'.IsPositiveFrame p u v) := fun p u v hp =>
    haway p u v (.inl hp.2)
  have hhigh : ∀ p u v, p.2 ∈ Ioo (t + 3 / 2 * η) 2 →
      (G.IsPositiveFrame p u v ↔ G'.IsPositiveFrame p u v) := fun p u v hp =>
    haway p u v (.inr hp.1)
  -- the cut-off surface is fine
  have hG'mid : ∀ τ ∈ Icc (t - 2 * η) (t + 2 * η), G'.IsGenericOver τ univ := fun τ hτ =>
    hnear w' (hw'.mono h₂) G' hG'.carrier_eq τ ((habs τ hτ).trans hηe)
  have hfine' : G'.IsFine := by
    have hside : ∀ τ ∈ Icc (0 : ℝ) 1, ¬ G'.IsGenericOver τ univ →
        ¬ G.IsGenericOver τ univ ∧ (G.IsEventTime τ → G'.IsEventTime τ) := fun τ hτ hng => by
      rcases lt_or_ge τ (t - 2 * η) with hlt | hge
      · have hτ' : τ ∈ Ioo (-1) (t - 3 / 2 * η) := ⟨by linarith [hτ.1], by linarith⟩
        exact ⟨fun hg => hng (isGenericOver_of_slab hlow hτ' hg),
          fun hev => hev.congr hlow hτ'⟩
      rcases lt_or_ge (t + 2 * η) τ with hgt | hle
      · have hτ' : τ ∈ Ioo (t + 3 / 2 * η) 2 := ⟨by linarith, by linarith [hτ.2]⟩
        exact ⟨fun hg => hng (isGenericOver_of_slab hhigh hτ' hg),
          fun hev => hev.congr hhigh hτ'⟩
      exact absurd (hG'mid τ ⟨hge, hle⟩) hng
    exact ⟨isGenericOver_of_slab hlow ⟨by norm_num, by linarith⟩ hfine.generic_zero,
      isGenericOver_of_slab hhigh ⟨by linarith, by norm_num⟩ hfine.generic_one,
      hfine.finite.subset fun τ hτ => ⟨hτ.1, (hside τ hτ.1 hτ.2).1⟩,
      fun τ hτ hng => (hside τ hτ hng).2 (hfine.event τ hτ (hside τ hτ hng).1)⟩
  -- drawn slices at the two times between which the surfaces may differ
  have hGgen : ∀ τ ∈ Icc (t - 2 * η) (t + 2 * η), G.IsGenericOver τ univ := fun τ hτ =>
    hnear w (hw.mono h₂) G hG.carrier_eq τ ((habs τ hτ).trans hηe)
  obtain ⟨D, L, hs, ⟨V⟩⟩ := G.exists_drawing_of_isGenericOver (t := t - 2 * η)
    ⟨by linarith, by linarith⟩ (hGgen _ ⟨le_rfl, by linarith⟩)
  obtain ⟨D', L', hu, ⟨V'⟩⟩ := G.exists_drawing_of_isGenericOver (t := t + 2 * η)
    ⟨by linarith, by linarith⟩ (hGgen _ ⟨by linarith, le_rfl⟩)
  have hs' : G'.IsSliceAt (t - 2 * η) L :=
    (isSliceAt_congr (a := t - 2 * η) (b := t - 2 * η)
      (fun p u v hp => haway p u v (.inl (by linarith [hp.2]))) ⟨le_rfl, le_rfl⟩).1 hs
  have hu' : G'.IsSliceAt (t + 2 * η) L' :=
    (isSliceAt_congr (a := t + 2 * η) (b := t + 2 * η)
      (fun p u v hp => haway p u v (.inr (by linarith [hp.1]))) ⟨le_rfl, le_rfl⟩).1 hu
  -- near the time the two have a common value
  have hsmall : ∀ {v : SpaceTime → SpaceTime}, IsSmallShift m v → ∀ q, |(v q).2| ≤ m :=
    fun hv q => (le_of_eq (Real.norm_eq_abs _).symm).trans ((norm_snd_le _).trans (hv.norm_le q))
  obtain ⟨ψ, hψ, hψ'⟩ := hramp w w' (hw.mono h₁) (hw'.mono h₁) G G' hG.carrier_eq
    hG'.carrier_eq (fun q _ hq => heq q (by
      have hb := abs_le.1 (hsmall hw q)
      simp only [Prod.snd_add] at hq
      rcases hq with hq | hq
      · exact le_abs.2 (.inr (by linarith))
      · exact le_abs.2 (.inl (by linarith))))
    (fun q _ hq => by
      by_cases hqt : η ≤ |q.2 - t|
      · rwa [heq q hqt]
      · have hb := abs_le.1 (hsmall hw' q)
        have hc := abs_lt.1 (not_le.1 hqt)
        exact ⟨by simp only [Prod.snd_add]; linarith, by simp only [Prod.snd_add]; linarith⟩)
    ⟨L, D, V⟩ ⟨L', D', V'⟩ hs hs' hu hu'
  obtain ⟨hE, hL⟩ := hval G hfine
  obtain ⟨hE', hL'⟩ := hval G' hfine'
  obtain ⟨φ₀, hφ₀⟩ := hE 1 0 one_pos 0 1 X Y zero_le_one (fun _ => subset_rfl)
    G.slice_zero G.slice_one
  obtain ⟨φ₁, φ₁', k₁, k₁', e₁⟩ := hφ₀.exists_split hΘ hE hL (W := ⟨L, D, V⟩)
    (t := t - 2 * η) ⟨by linarith, by linarith⟩ hs
  obtain ⟨φ₂, φ₃, k₂, k₃, e₂⟩ := k₁'.exists_split hΘ hE hL (W := ⟨L', D', V'⟩)
    (t := t + 2 * η) ⟨by linarith, by linarith⟩ hu
  have e₃ : ψ = φ₂ := hψ.unique hΘ hE hL k₂
  have hG'val : Θ.HasValue G' 0 X 1 Y φ₀ := by
    rw [← e₁, ← e₂, ← e₃]
    exact (k₁.congr hΘ hlow fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).trans
      (hψ'.trans (k₃.congr hΘ hhigh fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))
  have hG'φ := h w' G' (hw'.mono h₀) hG' hwt (fun s hs z => hzero _ (hA s hs z)) hfine'
  rw [hG'φ.unique hΘ hE' hL' hG'val]
  exact hφ₀.mono fun _ _ _ _ _ => trivial

/-- If values of fine surfaces are unique, a stable value of a whole surface is the value of every
fine surface got by a small enough shift. -/
theorem IsStableValue.exists_forall_hasValue {φ : Θ.obj X ⟶ Θ.obj Y}
    (h : Θ.IsStableValue T 0 X 1 Y φ)
    (hval : ∀ G : LinkCobordism X.link Y.link, G.IsFine → Θ.HasSmallValues G ∧ Θ.ColumnsAbsorb G) :
    ∃ ε > 0, ∀ w G, IsSmallShift ε w → T.IsShifted w G → G.IsFine → Θ.HasValue G 0 X 1 Y φ := by
  obtain ⟨F, ε, hε, hF, hφ⟩ := h
  suffices key : ∀ S : Finset ℝ, S ⊆ F → ∃ ε > 0, ∀ w G, IsSmallShift ε w → T.IsShifted w G →
      (∀ t ∈ (↑(F \ S) : Set ℝ), ∀ z, w (z, t) = 0) → G.IsFine → Θ.HasValue G 0 X 1 Y φ by
    obtain ⟨e, he, hv⟩ := key F subset_rfl
    exact ⟨e, he, fun w G hw hG => hv w G hw hG (by simp)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨ε, hε, fun w G hw hG hfix =>
      hφ w G hw hG fun t ht => hfix t (by simpa using ht)⟩
  | @insert t S htS ih =>
    intro hsub
    rw [Finset.insert_subset_iff] at hsub
    obtain ⟨e, he, hv⟩ := ih hsub.2
    refine exists_forall_hasValue_of_insert hΘ (hF t hsub.1).1 (hF t hsub.1).2 hval
      ⟨e, he, fun w G hw hG ht hA => hv w G hw hG fun s hs => ?_⟩
    rcases eq_or_ne s t with rfl | hne
    · exact ht
    · exact hA s (by
        simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_insert] at hs ⊢
        tauto)

end ColumnTheory

end Canon.LinkCobordism
