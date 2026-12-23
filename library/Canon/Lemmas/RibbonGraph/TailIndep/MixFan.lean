/-
Mixed systems of ruled tails.
-/
import Canon.Lemmas.RibbonGraph.TailExists.Width
import Canon.Lemmas.RibbonGraph.TailIndep.Ruled

/-!
# Mixed systems of ruled tails

Let every tail of a system of tails of a ribbon diagram be ruled below a height of its chart, and
let the cores and the rows of all the tails be replaced between two heights of the cube. A mixed
system takes the replaced tail at some of the coupons and the old tail at the others. If the old
system and the replaced system are clear for all narrower bands, and at every height of the
replaced part the old core of a coupon is not the new core of another coupon, then all the mixed
systems are clear for all narrower bands as soon as their bands are narrow enough: the narrowed
bands and fans are thin strips around the cores in the replaced part, and outside it the two
systems have the same charts.

* `RibbonGraphB.ruledChart_ne`: two ruled charts have different values at points near their
  middle columns if their cores are apart.
* `RibbonGraphB.Diagram.TailSystem.fan_eq_of_column_eq`: the fan of a coupon depends only on the
  column, the width and the depth of its band.
* `RibbonGraphB.Diagram.TailSystem.IsFanClear.exists_forall_isFanClear_ite`: the mixed systems of
  two systems of tails that differ between two heights, where both are ruled.
* `RibbonGraphB.Diagram.TailSystem.IsFanClear.exists_forall_isFanClear_ite_rule`: the mixed
  systems of a system of ruled tails and the system with the cores and rows replaced.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-- Two ruled charts have different values at two points within `u` of their middle columns, if
at the height of the first point the rows are at most `B` long and the cores are more than
`2 * u * B` apart. -/
theorem ruledChart_ne {x₀ d x₀' d' : ℝ} {K w K' w' : ℝ → ℝ × ℝ} {q q' : ℝ × ℝ} {u B : ℝ}
    (hu : |q.1 - x₀| ≤ u) (hu' : |q'.1 - x₀'| ≤ u) (hB : ‖w (q.2 + d)‖ ≤ B)
    (hB' : ‖w' (q.2 + d)‖ ≤ B) (hd : 2 * u * B < ‖K (q.2 + d) - K' (q.2 + d)‖) :
    ruledChart x₀ d K w q ≠ ruledChart x₀' d' K' w' q' := by
  intro he
  obtain ⟨e1, e2⟩ := atHeight_injective he
  rw [← e2] at e1
  have e3 : K (q.2 + d) - K' (q.2 + d) =
      (q'.1 - x₀') • w' (q.2 + d) - (q.1 - x₀) • w (q.2 + d) := by
    rw [sub_eq_sub_iff_add_eq_add, e1]
    abel
  have hu0 : 0 ≤ u := (abs_nonneg _).trans hu
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have h1 : ‖(q'.1 - x₀') • w' (q.2 + d)‖ ≤ u * B := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hu' hB' (norm_nonneg _) hu0
  have h2 : ‖(q.1 - x₀) • w (q.2 + d)‖ ≤ u * B := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hu hB (norm_nonneg _) hu0
  have h3 := norm_sub_le ((q'.1 - x₀') • w' (q.2 + d)) ((q.1 - x₀) • w (q.2 + d))
  rw [e3] at hd
  linarith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

/-- The fan of a coupon depends only on the column, the width and the depth of the band of the
coupon. -/
theorem fan_eq_of_column_eq {τ τ' : D.TailSystem} (c : Fin D.graph.coupons)
    (hcol : (τ c).column = (τ' c).column) (hw : (τ c).halfWidth = (τ' c).halfWidth)
    (hd : (τ c).depth = (τ' c).depth) : τ.fan c = τ'.fan c := by
  unfold fan
  refine iUnion_congr fun ℓ => iUnion_congr fun hℓ => ?_
  subst hℓ
  have hc : τ.legColumn ℓ = τ'.legColumn ℓ := by
    unfold legColumn Tail.cableColumn
    rw [hcol, hw]
    rfl
  have e : τ.fanColumn ℓ = τ'.fanColumn ℓ := by
    funext θ
    unfold fanColumn
    rw [hc, hcol]
  rw [e, legTime_eq_of_depth_eq ℓ hd]

/-- **Mixed systems of two systems of tails that differ between two heights, where both are
ruled.** Let `σ` and `T` be systems of tails that are clear for all narrower bands, with the same
columns, widths and depths, whose charts agree except, at every coupon `c`, at the heights from
`m c` up to `z₁ c` of the band, where the tail of `σ` is ruled by the rows `w c` along the core
`K c` and the tail of `T` by the rows `w' c` along the core `K' c`. If at the common heights of
two distinct coupons, one of which has a leg, the core `K c` is never the core `K' c'`, then there
is a positive half width `u` such that every system that takes the tail of `T` at some coupons
and the tail of `σ` at the others is clear for all narrower bands once its bands are narrowed to
half widths at most `u`. -/
theorem IsFanClear.exists_forall_isFanClear_ite {σ T : D.TailSystem} (hσ : σ.IsFanClear)
    (hT : T.IsFanClear) {z₁ m : Fin D.graph.coupons → ℝ}
    {K w K' w' : Fin D.graph.coupons → ℝ → ℝ × ℝ}
    (hcol : ∀ c, (T c).column = (σ c).column) (hwd : ∀ c, (T c).halfWidth = (σ c).halfWidth)
    (hdp : ∀ c, (T c).depth = (σ c).depth) (hz₁ : ∀ c, z₁ c ≤ (σ c).depth)
    (hout : ∀ c q, ¬(m c ≤ q.2 + (σ c).depth ∧ q.2 + (σ c).depth < z₁ c) →
      (T c).chart q = (σ c).chart q)
    (hσr : ∀ c q, m c ≤ q.2 + (σ c).depth → q.2 + (σ c).depth < z₁ c →
      (σ c).chart q = ruledChart (σ c).column (σ c).depth (K c) (w c) q)
    (hTr : ∀ c q, m c ≤ q.2 + (σ c).depth → q.2 + (σ c).depth < z₁ c →
      (T c).chart q = ruledChart (σ c).column (σ c).depth (K' c) (w' c) q)
    (hK : ∀ c, ContinuousOn (K c) (Icc (m c) (z₁ c)))
    (hw : ∀ c, ContinuousOn (w c) (Icc (m c) (z₁ c)))
    (hK' : ∀ c, ContinuousOn (K' c) (Icc (m c) (z₁ c)))
    (hw' : ∀ c, ContinuousOn (w' c) (Icc (m c) (z₁ c)))
    (hne : ∀ c c', c ≠ c' → ((∃ ℓ : D.graph.Leg, ℓ.coupon = c) ∨ ∃ ℓ : D.graph.Leg, ℓ.coupon = c') →
      ∀ z ∈ Icc (max (m c) (m c')) (min (z₁ c) (z₁ c')), K c z ≠ K' c' z) :
    ∃ u > 0, ∀ (P : Fin D.graph.coupons → Prop) [DecidablePred P]
      (v : Fin D.graph.coupons → ℝ), (∀ c, 0 < v c ∧ v c ≤ u) →
      (TailSystem.narrow (fun c => if P c then T c else σ c) v).IsFanClear := by
  -- a bound for the rows and a distance between the cores of distinct coupons
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ c, ∀ z ∈ Icc (m c) (z₁ c), ‖w c z‖ ≤ B ∧ ‖w' c z‖ ≤ B := by
    have h1 : ∀ c, ∃ B : ℝ, ∀ z ∈ Icc (m c) (z₁ c), ‖w c z‖ ≤ B ∧ ‖w' c z‖ ≤ B := fun c => by
      obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw c)
      obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw' c)
      exact ⟨max B₁ B₂, fun z hz =>
        ⟨(hB₁ z hz).trans (le_max_left _ _), (hB₂ z hz).trans (le_max_right _ _)⟩⟩
    choose b hb using h1
    obtain ⟨B, hB⟩ := (Set.finite_range b).bddAbove
    exact ⟨B, fun c z hz => ⟨(hb c z hz).1.trans (hB ⟨c, rfl⟩), (hb c z hz).2.trans (hB ⟨c, rfl⟩)⟩⟩
  have hsub : ∀ c c' : Fin D.graph.coupons, ∀ z ∈ Icc (max (m c) (m c')) (min (z₁ c) (z₁ c')),
      z ∈ Icc (m c) (z₁ c) ∧ z ∈ Icc (m c') (z₁ c') := fun c c' z hz =>
    ⟨⟨(le_max_left _ _).trans hz.1, hz.2.trans (min_le_left _ _)⟩,
      ⟨(le_max_right _ _).trans hz.1, hz.2.trans (min_le_right _ _)⟩⟩
  obtain ⟨d, hd0, hd⟩ : ∃ d > 0, ∀ c c', c ≠ c' →
      ((∃ ℓ : D.graph.Leg, ℓ.coupon = c) ∨ ∃ ℓ : D.graph.Leg, ℓ.coupon = c') →
      ∀ z ∈ Icc (max (m c) (m c')) (min (z₁ c) (z₁ c')), d ≤ ‖K c z - K' c' z‖ := by
    have h1 : ∀ p : Fin D.graph.coupons × Fin D.graph.coupons, ∃ d > 0, p.1 ≠ p.2 →
        ((∃ ℓ : D.graph.Leg, ℓ.coupon = p.1) ∨ ∃ ℓ : D.graph.Leg, ℓ.coupon = p.2) →
        ∀ z ∈ Icc (max (m p.1) (m p.2)) (min (z₁ p.1) (z₁ p.2)), d ≤ ‖K p.1 z - K' p.2 z‖ :=
      fun p => by
      by_cases hp : p.1 ≠ p.2 ∧
          ((∃ ℓ : D.graph.Leg, ℓ.coupon = p.1) ∨ ∃ ℓ : D.graph.Leg, ℓ.coupon = p.2)
      · obtain ⟨d, hd, hd'⟩ := isCompact_Icc.exists_forall_le'
          (s := Icc (max (m p.1) (m p.2)) (min (z₁ p.1) (z₁ p.2)))
          (f := fun z => ‖K p.1 z - K' p.2 z‖)
          (((hK p.1).mono fun z hz => (hsub _ _ z hz).1).sub
            ((hK' p.2).mono fun z hz => (hsub _ _ z hz).2)).norm (a := 0)
          fun z hz => norm_pos_iff.2 (sub_ne_zero.2 (hne _ _ hp.1 hp.2 z hz))
        exact ⟨d, hd, fun _ _ => hd'⟩
      · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
    choose δ hδ0 hδ using h1
    rcases isEmpty_or_nonempty (Fin D.graph.coupons × Fin D.graph.coupons) with hE | hN
    · exact ⟨1, one_pos, fun c c' => isEmptyElim (c, c')⟩
    · obtain ⟨p₀, hp₀⟩ := Finite.exists_min δ
      exact ⟨δ p₀, hδ0 p₀, fun c c' hcc hleg z hz =>
        (hp₀ (c, c')).trans (hδ (c, c') hcc hleg z hz)⟩
  have hB1 : 0 < |B| + 1 := by positivity
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = d / (2 * (|B| + 1)) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hud : 2 * u * |B| < d := by
    have h1 : 2 * u * (|B| + 1) = d := by rw [hu]; field_simp
    nlinarith
  have hTfan : ∀ c, T.fan c = σ.fan c := fun c => fan_eq_of_column_eq c (hcol c) (hwd c) (hdp c)
  have hTband : ∀ c, (T c).band = (σ c).band := fun c => by
    unfold Tail.band
    rw [hcol, hwd, hdp]
  have hleg : ∀ c, ∀ q ∈ σ.fan c, ∃ ℓ : D.graph.Leg, ℓ.coupon = c := fun c q hq => by
    obtain ⟨ℓ, hℓ⟩ := mem_iUnion.1 hq
    obtain ⟨hc, -⟩ := mem_iUnion.1 hℓ
    exact ⟨ℓ, hc⟩
  -- two points at heights at which both charts are ruled
  have hheight : ∀ (x₀ d₀ x₀' d₀' : ℝ) (K₁ w₁ K₂ w₂ : ℝ → ℝ × ℝ) (q q' : ℝ × ℝ),
      ruledChart x₀ d₀ K₁ w₁ q = ruledChart x₀' d₀' K₂ w₂ q' → q.2 + d₀ = q'.2 + d₀' :=
    fun _ _ _ _ _ _ _ _ _ _ he => (atHeight_injective he).2
  -- a thin band of one system and a thin fan of the other system are disjoint
  have mixed₁ : ∀ c c', c ≠ c' → ∀ q ∈ (σ c).band, ∀ q' ∈ σ.fan c',
      |q.1 - (σ c).column| ≤ u → (q'.2 < 0 → |q'.1 - (σ c').column| ≤ u) →
      (T c).chart q ≠ (σ c').chart q' := by
    intro c c' hcc q hq q' hq' hu1 hu2 he
    by_cases hz : m c ≤ q.2 + (σ c).depth ∧ q.2 + (σ c).depth < z₁ c
    · by_cases hz' : m c' ≤ q'.2 + (σ c').depth ∧ q'.2 + (σ c').depth < z₁ c'
      · rw [hTr c q hz.1 hz.2, hσr c' q' hz'.1 hz'.2] at he
        have e := hheight _ _ _ _ _ _ _ _ _ _ he
        have hmem : q.2 + (σ c).depth ∈ Icc (max (m c') (m c)) (min (z₁ c') (z₁ c)) :=
          ⟨max_le (e ▸ hz'.1) hz.1, le_min (e ▸ hz'.2.le) hz.2.le⟩
        refine ruledChart_ne hu1 (hu2 (by linarith [hz'.2, hz₁ c']))
          ((hB c _ (hsub _ _ _ hmem).2).2.trans (le_abs_self B))
          ((hB c' _ (hsub _ _ _ hmem).1).1.trans (le_abs_self B)) ?_ he
        rw [norm_sub_rev]
        exact hud.trans_le (hd c' c (Ne.symm hcc) (Or.inl (hleg c' q' hq')) _ hmem)
      · rw [← hout c' q' hz'] at he
        exact Set.disjoint_left.1 (hT.disjoint c c' hcc) ⟨q, (hTband c).symm ▸ hq, rfl⟩
          ⟨q', (hTfan c').symm ▸ hq', he.symm⟩
    · rw [hout c q hz] at he
      exact Set.disjoint_left.1 (hσ.disjoint c c' hcc) ⟨q, hq, rfl⟩ ⟨q', hq', he.symm⟩
  have mixed₂ : ∀ c c', c ≠ c' → ∀ q ∈ (σ c).band, ∀ q' ∈ σ.fan c',
      |q.1 - (σ c).column| ≤ u → (q'.2 < 0 → |q'.1 - (σ c').column| ≤ u) →
      (σ c).chart q ≠ (T c').chart q' := by
    intro c c' hcc q hq q' hq' hu1 hu2 he
    by_cases hz' : m c' ≤ q'.2 + (σ c').depth ∧ q'.2 + (σ c').depth < z₁ c'
    · by_cases hz : m c ≤ q.2 + (σ c).depth ∧ q.2 + (σ c).depth < z₁ c
      · rw [hσr c q hz.1 hz.2, hTr c' q' hz'.1 hz'.2] at he
        have e := hheight _ _ _ _ _ _ _ _ _ _ he
        have hmem : q.2 + (σ c).depth ∈ Icc (max (m c) (m c')) (min (z₁ c) (z₁ c')) :=
          ⟨max_le hz.1 (e ▸ hz'.1), le_min hz.2.le (e ▸ hz'.2.le)⟩
        exact ruledChart_ne hu1 (hu2 (by linarith [hz'.2, hz₁ c']))
          ((hB c _ (hsub _ _ _ hmem).1).1.trans (le_abs_self B))
          ((hB c' _ (hsub _ _ _ hmem).2).2.trans (le_abs_self B))
          (hud.trans_le (hd c c' hcc (Or.inr (hleg c' q' hq')) _ hmem)) he
      · rw [← hout c q hz] at he
        exact Set.disjoint_left.1 (hT.disjoint c c' hcc) ⟨q, (hTband c).symm ▸ hq, rfl⟩
          ⟨q', (hTfan c').symm ▸ hq', he.symm⟩
    · rw [hout c' q' hz'] at he
      exact Set.disjoint_left.1 (hσ.disjoint c c' hcc) ⟨q, hq, rfl⟩ ⟨q', hq', he.symm⟩
  refine ⟨u, hu0, fun P _ v hv => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S : D.TailSystem, S = fun c => if P c then T c else σ c := ⟨_, rfl⟩
  rw [← hS]
  have hSc : ∀ c, S c = if P c then T c else σ c := fun c => by rw [hS]
  have hScol : ∀ c, (S c).column = (σ c).column := fun c => by
    rw [hSc]; split_ifs; exacts [hcol c, rfl]
  have hSwd : ∀ c, (S c).halfWidth = (σ c).halfWidth := fun c => by
    rw [hSc]; split_ifs; exacts [hwd c, rfl]
  have hSdp : ∀ c, (S c).depth = (σ c).depth := fun c => by
    rw [hSc]; split_ifs; exacts [hdp c, rfl]
  have hSfan : ∀ c, S.fan c = σ.fan c := fun c =>
    fan_eq_of_column_eq c (hScol c) (hSwd c) (hSdp c)
  have hSband : ∀ c, (S c).band = (σ c).band := fun c => by
    unfold Tail.band
    rw [hScol, hSwd, hSdp]
  -- the narrowed bands and fans lie in the bands and fans of `σ`, within `u` of the columns
  have hband : ∀ c, ∀ q ∈ (S.narrow v c).band,
      q ∈ (σ c).band ∧ |q.1 - (σ c).column| ≤ u := by
    intro c q hq
    refine ⟨hSband c ▸ (S c).band_narrow_subset (v c) hq, ?_⟩
    have h1 : (S c).column - (S c).narrowWidth (v c) ≤ q.1 ∧
        q.1 ≤ (S c).column + (S c).narrowWidth (v c) := hq.1
    have h2 : (S c).narrowWidth (v c) ≤ v c := by
      unfold Tail.narrowWidth
      rw [if_pos (hv c).1]
      exact min_le_left _ _
    rw [hScol] at h1
    exact abs_le.2 ⟨by linarith [h1.1, (hv c).2], by linarith [h1.2, (hv c).2]⟩
  have hfan : ∀ c, ∀ q ∈ (S.narrow v).fan c,
      q ∈ σ.fan c ∧ (q.2 < 0 → |q.1 - (σ c).column| ≤ u) := by
    intro c q hq
    refine ⟨hSfan c ▸ S.fan_narrow_subset v c hq, fun hneg => ?_⟩
    rcases (S.narrow v).fan_subset c hq with ⟨hsq, -⟩ | hb
    · exact absurd hsq.2.1 (not_le.2 hneg)
    · exact (hband c q hb).2
  -- each tail of the mixed system is a tail of one of the two systems
  have key : ∀ c, ∃ X : D.TailSystem, X.IsFanClear ∧ S c = X c ∧ X.fan c = σ.fan c ∧
      (X c).band = (σ c).band := fun c => by
    by_cases hP : P c
    · exact ⟨T, hT, by rw [hSc, if_pos hP], hTfan c, hTband c⟩
    · exact ⟨σ, hσ, by rw [hSc, if_neg hP], rfl, rfl⟩
  refine ⟨fun c r s hs => ?_, fun c c' hcc => ?_, fun c => ?_⟩
  · rintro ⟨q, hq, e⟩
    obtain ⟨X, hX, eX, -, hXband⟩ := key c
    refine hX.strand_notMem c r s hs ⟨q, hXband.symm ▸ (hband c q hq).1, ?_⟩
    rw [← eX]
    exact e
  · rw [Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', he⟩
    obtain ⟨hqσ, hqu⟩ := hband c q hq
    obtain ⟨hq'σ, hq'u⟩ := hfan c' q' hq'
    change (S c').chart q' = (S c).chart q at he
    by_cases hP : P c <;> by_cases hP' : P c'
    · rw [hSc c, hSc c', if_pos hP, if_pos hP'] at he
      exact Set.disjoint_left.1 (hT.disjoint c c' hcc) ⟨q, (hTband c).symm ▸ hqσ, rfl⟩
        ⟨q', (hTfan c').symm ▸ hq'σ, he⟩
    · rw [hSc c, hSc c', if_pos hP, if_neg hP'] at he
      exact mixed₁ c c' hcc q hqσ q' hq'σ hqu hq'u he.symm
    · rw [hSc c, hSc c', if_neg hP, if_pos hP'] at he
      exact mixed₂ c c' hcc q hqσ q' hq'σ hqu hq'u he.symm
    · rw [hSc c, hSc c', if_neg hP, if_neg hP'] at he
      exact Set.disjoint_left.1 (hσ.disjoint c c' hcc) ⟨q, hqσ, rfl⟩ ⟨q', hq'σ, he⟩
  · obtain ⟨X, hX, eX, hXfan, hXband⟩ := key c
    have hsub' : (S.narrow v).fan c ∪ (S.narrow v c).band ⊆ X.fan c ∪ (X c).band :=
      union_subset_union (fun q hq => hXfan.symm ▸ (hfan c q hq).1)
        (fun q hq => hXband.symm ▸ (hband c q hq).1)
    have hinj := (hX.injOn c).mono hsub'
    rw [← eX] at hinj
    exact hinj

/-- **Mixed systems of ruled tails.** Let `σ` be a system of tails that is clear for all narrower
bands, with the tail of every coupon `c` ruled below the height `t₁ c` of its chart, and let the
cores `K c` and the rows `w c` be replaced by `K' c` and `w' c` between the heights `m c` and
`z₁ c`, such that the system of the replaced tails is clear for all narrower bands too. If at the
common heights of two distinct coupons, one of which has a leg, the core `K c` is never the core
`K' c'`, then there is a positive half width `u` such that every system that takes the replaced
tail at some coupons and the tail of `σ` at the others is clear for all narrower bands once its
bands are narrowed to half widths at most `u`. -/
theorem IsFanClear.exists_forall_isFanClear_ite_rule {σ : D.TailSystem} (hσ : σ.IsFanClear)
    {t₁ z₁ m : Fin D.graph.coupons → ℝ} {K w K' w' : Fin D.graph.coupons → ℝ → ℝ × ℝ}
    (h : ∀ c, (σ c).IsRuled (t₁ c) (K c) (w c)) (hK' : ∀ c, ContDiff ℝ ∞ (K' c))
    (hw' : ∀ c, ContDiff ℝ ∞ (w' c)) (hz₁ : ∀ c, z₁ c < t₁ c + (σ c).depth)
    (htop : ∀ c z, z₁ c ≤ z → K' c z = K c z ∧ w' c z = w c z) (hm : ∀ c, 0 < m c)
    (hfoot : ∀ c z, z < m c → K' c z = K c z ∧ w' c z = w c z)
    (hrow : ∀ c, ∀ z ∈ Icc 0 (z₁ c), w' c z ≠ 0)
    (hsq : ∀ c, ∀ z ∈ Ioc 0 (z₁ c), ∀ ξ ∈ Icc (-(σ c).halfWidth) (σ c).halfWidth,
      K' c z + ξ • w' c z ∈ openSquare)
    (hT : TailSystem.IsFanClear fun c => (σ c).rule (h c) (K' c) (w' c) (hK' c) (hw' c) (hz₁ c)
      (htop c) (hm c) (hfoot c) (hrow c) (hsq c))
    (hne : ∀ c c', c ≠ c' → ((∃ ℓ : D.graph.Leg, ℓ.coupon = c) ∨ ∃ ℓ : D.graph.Leg, ℓ.coupon = c') →
      ∀ z ∈ Icc (max (m c) (m c')) (min (z₁ c) (z₁ c')), K c z ≠ K' c' z) :
    ∃ u > 0, ∀ (P : Fin D.graph.coupons → Prop) [DecidablePred P]
      (v : Fin D.graph.coupons → ℝ), (∀ c, 0 < v c ∧ v c ≤ u) →
      (TailSystem.narrow (fun c => if P c then (σ c).rule (h c) (K' c) (w' c) (hK' c) (hw' c)
        (hz₁ c) (htop c) (hm c) (hfoot c) (hrow c) (hsq c) else σ c) v).IsFanClear :=
  hσ.exists_forall_isFanClear_ite hT (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun c => by linarith [hz₁ c, (h c).lt_zero])
    (fun c q hq => by
      rcases not_and_or.1 hq with h1 | h1
      · exact Tail.rule_chart_of_lt (h c) (hK' c) (hw' c) (hz₁ c) (htop c) (hm c) (hfoot c)
          (hrow c) (hsq c) (not_le.1 h1)
      · exact Tail.rule_chart_of_ge (h c) (hK' c) (hw' c) (hz₁ c) (htop c) (hm c) (hfoot c)
          (hrow c) (hsq c) (not_lt.1 h1))
    (fun c q _ h2 => (h c).chart_eq q (by linarith [hz₁ c]))
    (fun c q _ h2 => Tail.ruleChart_of_le (h c) (by linarith [hz₁ c]))
    (fun c => (h c).contDiff_core.continuous.continuousOn)
    (fun c => (h c).contDiff_row.continuous.continuousOn)
    (fun c => (hK' c).continuous.continuousOn) (fun c => (hw' c).continuous.continuousOn) hne

end TailSystem

end Diagram

end RibbonGraphB

end
