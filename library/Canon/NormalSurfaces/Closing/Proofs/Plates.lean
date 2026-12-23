/-
Plates are balls, and what is glued along them are discs.
-/
import Canon.Lemmas.NormalSurfaces.Closing.Plates
import Canon.NormalSurfaces.BallJoins.Proofs.Fold
import Canon.NormalSurfaces.BallJoins.Proofs.Joins
import Canon.NormalSurfaces.Closing.Proofs.Columns

/-!
# Plates and the discs on them

A plate is two balls glued along a hexagon.  Two sides of a triangle of a face are joined by five
sides of each hexagon over it, so what the plate of the face meets of a body with those two sides
is a rectangle, read by the parameter along the five sides and the signed height.  The column
along the third side meets the body and the plate in its two ends and the rectangle between them.

## Main results

* `NormalSurfaces.exists_isBallPair_facePlate`: a plate is a ball.
* `NormalSurfaces.isBallPair_plateChain`: the five sides on both halves form a disc.
* `NormalSurfaces.exists_isBallPair_endsUnion`: the ends and the rectangle between form a disc.
-/

open Set Metric Topology TetrahedralGluing

namespace NormalSurfaces

/-- A rectangle is a disc with its frontier as rim. -/
theorem isBallPair_rectangle {u v u' v' : ℝ} (h : u < v) (h' : u' < v') :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 2)) (Icc u v ×ˢ Icc u' v')
      (frontier (Icc u v ×ˢ Icc u' v')) := by
  obtain ⟨e, he⟩ := Convex.exists_homeomorph_of_finrank_eq (E := ℝ × ℝ)
    (F := EuclideanSpace ℝ (Fin 2)) (by simp)
    ((convex_Icc u v).prod (convex_Icc u' v')) (isCompact_Icc.prod isCompact_Icc)
    (by
      rw [interior_prod_eq, interior_Icc, interior_Icc]
      exact (nonempty_Ioo.2 h).prod (nonempty_Ioo.2 h'))
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (isCompact_closedBall _ _)
    (Nonempty.mono ball_subset_interior_closedBall ⟨0, mem_ball_self one_pos⟩)
  exact ⟨e, fun x => by
    rw [he, frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm]⟩

variable {τ : Type} [Finite τ] {g : TetrahedralGluing τ}

/-- The signed height of a point of either half. -/
private def signedHeight (a : Fin 4) (b : Bool) (y : stdSimplex ℝ (Fin 4)) : ℝ :=
  bif b then -(y : Fin 4 → ℝ) a else (y : Fin 4 → ℝ) a

/-- Equal signed heights: equal coordinates, and the same half or a point on both. -/
private theorem signedHeight_eq {a : Fin 4} {b b' : Bool} {y y' : stdSimplex ℝ (Fin 4)}
    (h : signedHeight a b y = signedHeight a b' y') :
    (y : Fin 4 → ℝ) a = (y' : Fin 4 → ℝ) a ∧ (b = b' ∨ (y : Fin 4 → ℝ) a = 0) := by
  have h1 : (0 : ℝ) ≤ (y : Fin 4 → ℝ) a := y.2.1 a
  have h2 : (0 : ℝ) ≤ (y' : Fin 4 → ℝ) a := y'.2.1 a
  cases b <;> cases b' <;> simp only [signedHeight, cond_true, cond_false] at h
  · exact ⟨h, .inl rfl⟩
  · exact ⟨by linarith, .inr (by linarith)⟩
  · exact ⟨by linarith, .inr (by linarith)⟩
  · exact ⟨by linarith, .inl rfl⟩

omit [Finite τ] in
/-- The two halves map onto the plate over the set. -/
private theorem range_plateSide (f : τ × Fin 4) (Y : Set (stdSimplex ℝ (Fin 4))) :
    range (fun p : Bool × Y => plateSide g f p.1 p.2) = plateImage g f Y := by
  ext z
  simp only [mem_range, Prod.exists, Subtype.exists, mem_plateImage_iff, exists_prop]

omit [Finite τ] in
/-- The map of the two halves to the plate is continuous. -/
private theorem continuous_plateSide_uncurried (f : τ × Fin 4)
    (Y : Set (stdSimplex ℝ (Fin 4))) : Continuous fun p : Bool × Y => plateSide g f p.1 p.2 :=
  continuous_prod_of_discrete_left.2 fun b =>
    (continuous_plateSide g f b).comp continuous_subtype_val

/-- Both copies of a set in bijection with a rectangle form a disc. -/
theorem isBallPair_plateImage (f : τ × Fin 4) {Y : Set (stdSimplex ℝ (Fin 4))} (hY : IsClosed Y)
    (hYh : Y ⊆ plateHalf f.2) {φ : stdSimplex ℝ (Fin 4) → ℝ} (hφ : ContinuousOn φ Y) {u v : ℝ}
    (huv : u < v) (hmem : ∀ y ∈ Y, φ y ∈ Icc u v)
    (hinj : ∀ y ∈ Y, ∀ y' ∈ Y, (y : Fin 4 → ℝ) f.2 = (y' : Fin 4 → ℝ) f.2 → φ y = φ y' → y = y')
    (hsur : ∀ x ∈ Icc u v, ∀ s ∈ Icc (0 : ℝ) (1 / 64),
      ∃ y ∈ Y, (y : Fin 4 → ℝ) f.2 = s ∧ φ y = x) :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 2)) (plateImage g f Y)
      (plateImage g f {y ∈ Y | φ y = u ∨ φ y = v ∨ (y : Fin 4 → ℝ) f.2 = 1 / 64}) := by
  have := g.t2Space_space
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY.isCompact
  let S : Bool × Y → ℝ × ℝ := fun p => (φ p.2, signedHeight f.2 p.1 p.2)
  have hc : Continuous fun y : Y => ((y.1 : Fin 4 → ℝ) f.2) :=
    (continuous_apply f.2).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hS : Continuous S := continuous_prod_of_discrete_left.2 fun b =>
    (continuousOn_iff_continuous_domRestrict.1 hφ).prodMk (by
      cases b
      exacts [hc, hc.neg])
  rw [← range_plateSide f Y]
  refine isBallPair_of_fibres (continuous_plateSide_uncurried f Y) hS
    (fun p q => (plateSide_eq_iff (hYh p.2.2) (hYh q.2.2)).trans ⟨?_, ?_⟩) ?_
    (isBallPair_rectangle huv (show (-1 / 64 : ℝ) < 1 / 64 by norm_num)) ?_
  · rintro ⟨e, h⟩
    refine Prod.ext (congrArg φ e) ?_
    simp only [S, ← e]
    rcases h with h | h
    · rw [h]
    · cases p.1 <;> cases q.1 <;> simp [signedHeight, h]
  · intro h
    obtain ⟨ha, hb⟩ := signedHeight_eq (congrArg Prod.snd h)
    exact ⟨hinj _ p.2.2 _ q.2.2 ha (congrArg Prod.fst h), hb⟩
  · refine Subset.antisymm (range_subset_iff.2 fun p => ⟨hmem _ p.2.2, ?_⟩) fun ⟨x, s⟩ hxs => ?_
    · have h1 : (0 : ℝ) ≤ (p.2.1 : Fin 4 → ℝ) f.2 := p.2.1.2.1 _
      have h2 : (p.2.1 : Fin 4 → ℝ) f.2 ≤ 1 / 64 := (hYh p.2.2).2
      show signedHeight f.2 p.1 p.2 ∈ _
      cases p.1 <;> simp only [signedHeight, cond_true, cond_false, mem_Icc] <;>
        constructor <;> linarith
    · obtain ⟨hx, hs1, hs2⟩ := hxs
      rcases le_or_gt 0 s with h | h
      · obtain ⟨y, hy, ha, hφy⟩ := hsur x hx s ⟨h, hs2⟩
        exact ⟨(false, ⟨y, hy⟩), Prod.ext hφy ha⟩
      · obtain ⟨y, hy, ha, hφy⟩ := hsur x hx (-s) ⟨by linarith, by linarith⟩
        exact ⟨(true, ⟨y, hy⟩), Prod.ext hφy (by simp [S, signedHeight, ha])⟩
  · rintro ⟨b, y, hy⟩
    rw [plateSide_mem_plateImage_iff (fun z hz => hYh hz.1) (hYh hy), frontier_prod_eq,
      closure_Icc, closure_Icc, frontier_Icc huv.le, frontier_Icc (by norm_num)]
    have h1 : (0 : ℝ) ≤ (y : Fin 4 → ℝ) f.2 := y.2.1 _
    have h2 : (y : Fin 4 → ℝ) f.2 ≤ 1 / 64 := (hYh hy).2
    simp only [mem_ofPred_eq, hy, true_and, S, mem_union, mem_prod, hmem y hy, mem_insert_iff,
      mem_singleton_iff]
    cases b <;> simp only [signedHeight, cond_true, cond_false, mem_Icc]
    · constructor
      · rintro (h | h | h)
        exacts [.inr ⟨.inl h, by linarith, h2⟩, .inr ⟨.inr h, by linarith, h2⟩, .inl (.inr h)]
      · rintro ((h | h) | ⟨h | h, -⟩)
        exacts [by linarith, .inr (.inr h), .inl h, .inr (.inl h)]
    · constructor
      · rintro (h | h | h)
        exacts [.inr ⟨.inl h, by linarith, by linarith⟩, .inr ⟨.inr h, by linarith, by linarith⟩,
          .inl (.inl (by linarith))]
      · rintro ((h | h) | ⟨h | h, -⟩)
        exacts [.inr (.inr (by linarith)), by linarith, .inl h, .inr (.inl h)]

/-- Both copies of a set with one point at each height form an arc. -/
theorem isBallPair_plateSegment (f : τ × Fin 4) {Y : Set (stdSimplex ℝ (Fin 4))} (hY : IsClosed Y)
    (hYh : Y ⊆ plateHalf f.2)
    (hinj : ∀ y ∈ Y, ∀ y' ∈ Y, (y : Fin 4 → ℝ) f.2 = (y' : Fin 4 → ℝ) f.2 → y = y')
    (hsur : ∀ s ∈ Icc (0 : ℝ) (1 / 64), ∃ y ∈ Y, (y : Fin 4 → ℝ) f.2 = s) :
    BallCut.IsBallPair ℝ (plateImage g f Y)
      (plateImage g f {y ∈ Y | (y : Fin 4 → ℝ) f.2 = 1 / 64}) := by
  have := g.t2Space_space
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY.isCompact
  let S : Bool × Y → ℝ := fun p => 64 * signedHeight f.2 p.1 p.2
  have hc : Continuous fun y : Y => ((y.1 : Fin 4 → ℝ) f.2) :=
    (continuous_apply f.2).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hS : Continuous S := continuous_prod_of_discrete_left.2 fun b =>
    continuous_const.mul (by
      cases b
      exacts [hc, hc.neg])
  rw [← range_plateSide f Y]
  refine isBallPair_of_fibres (continuous_plateSide_uncurried f Y) hS
    (fun p q => (plateSide_eq_iff (hYh p.2.2) (hYh q.2.2)).trans ⟨?_, ?_⟩) ?_
    isBallPair_closedBall ?_
  · rintro ⟨e, h⟩
    simp only [S, ← e]
    rcases h with h | h
    · rw [h]
    · cases p.1 <;> cases q.1 <;> simp [signedHeight, h]
  · intro h
    obtain ⟨ha, hb⟩ := signedHeight_eq (mul_left_cancel₀ (by norm_num) h)
    exact ⟨hinj _ p.2.2 _ q.2.2 ha, hb⟩
  · refine Subset.antisymm (range_subset_iff.2 fun p => ?_) fun x hx => ?_
    · have h1 : (0 : ℝ) ≤ (p.2.1 : Fin 4 → ℝ) f.2 := p.2.1.2.1 _
      have h2 : (p.2.1 : Fin 4 → ℝ) f.2 ≤ 1 / 64 := (hYh p.2.2).2
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
      cases h : p.1 <;> simp only [S, signedHeight, h, cond_true, cond_false] <;>
        constructor <;> linarith
    · rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at hx
      rcases le_or_gt 0 x with h | h
      · obtain ⟨y, hy, ha⟩ := hsur (x / 64) ⟨by linarith, by linarith⟩
        exact ⟨(false, ⟨y, hy⟩), by simp [S, signedHeight, ha]; ring⟩
      · obtain ⟨y, hy, ha⟩ := hsur (-x / 64) ⟨by linarith, by linarith⟩
        exact ⟨(true, ⟨y, hy⟩), by simp [S, signedHeight, ha]; ring⟩
  · rintro ⟨b, y, hy⟩
    rw [plateSide_mem_plateImage_iff (fun z hz => hYh hz.1) (hYh hy), mem_sphere_zero_iff_norm,
      Real.norm_eq_abs, abs_eq one_pos.le]
    have h1 : (0 : ℝ) ≤ (y : Fin 4 → ℝ) f.2 := y.2.1 _
    cases b <;> simp only [S, signedHeight, cond_true, cond_false, mem_ofPred_eq, hy, true_and]
    · exact ⟨fun h => .inl (by linarith), fun h => h.elim (fun h => by linarith)
        fun h => by linarith⟩
    · exact ⟨fun h => .inr (by linarith), fun h => h.elim (fun h => by linarith)
        fun h => by linarith⟩

/-- A half is closed. -/
theorem isClosed_plateHalf (a : Fin 4) : IsClosed (plateHalf a) :=
  (plateHalf_eq_boxBody a) ▸ (isBallPair_plateBox a).isClosed

/-- **A plate is a ball**, and its sphere holds all points of the halves on the sides. -/
theorem exists_isBallPair_facePlate [DecidableEq τ] (f : τ × Fin 4) :
    ∃ T, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (facePlate g f) T ∧
      plateImage g f {y ∈ plateHalf f.2 | (∃ c, (y : Fin 4 → ℝ) c = 3 / 4) ∨
        ∃ c e, c ≠ e ∧ (y : Fin 4 → ℝ) c + (y : Fin 4 → ℝ) e = 1 / 16} ⊆ T := by
  have := g.t2Space_space
  set a := f.2
  have hbox := plateHalf_eq_boxBody a ▸ isBallPair_plateBox a
  have hinj : ∀ b, InjOn (plateSide g f b) (plateHalf a) := fun b y hy y' hy' h =>
    ((plateSide_eq_iff hy hy').1 h).1
  have hball := fun b => isBallPair_image_of_injOn hbox (continuous_plateSide g f b).continuousOn
    (hinj b)
  have hhex : hexagon a 0 ⊆ plateHalf a := fun y hy => ⟨hy.1, by rw [hy.2]; norm_num⟩
  have hdisc := isBallPair_image_of_injOn (isBallPair_hexagon a le_rfl (by norm_num))
    (continuous_plateSide g f false).continuousOn ((hinj false).mono hhex)
  have hint : plateSide g f false '' plateHalf a ∩ plateSide g f true '' plateHalf a =
      plateSide g f false '' hexagon a 0 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨y, hy, rfl⟩, y', hy', e⟩
      obtain ⟨rfl, h⟩ := (plateSide_eq_iff hy hy').1 e.symm
      exact ⟨y, ⟨hy.1, h.resolve_left (by decide)⟩, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨⟨y, hhex hy, rfl⟩, y, hhex hy,
        ((plateSide_eq_iff (hhex hy) (hhex hy)).2 ⟨rfl, .inr hy.2⟩)⟩
  have hwall : ∀ y ∈ hexagon a 0, y ∈ formWalls (boxCoeff 0 (plateRoof a)) := fun y hy =>
    mem_boxWalls_iff.2 (.inl ⟨a, hy.2⟩)
  have hU := isBallPair_union (hball false) (hball true) hdisc hint
    (by rintro _ ⟨y, hy, rfl⟩; exact ⟨y, ⟨hhex hy, hwall y hy⟩, rfl⟩)
    (by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, ⟨hhex hy, hwall y hy⟩,
        ((plateSide_eq_iff (hhex hy) (hhex hy)).2 ⟨rfl, .inr hy.2⟩)⟩)
  rw [facePlate_eq]
  refine ⟨_, hU, ?_⟩
  intro z hz
  obtain ⟨b, y, ⟨hy, hc⟩, rfl⟩ := mem_plateImage_iff.1 hz
  have hw : y ∈ formWalls (boxCoeff 0 (plateRoof a)) := by
    rw [mem_boxWalls_iff]
    rcases hc with ⟨c, hc⟩ | hc
    · refine .inr (.inl ⟨c, ?_⟩)
      have hca : c ≠ a := (eq_of_le_of_mem_plateHalf hy hc.ge).1
      simp [plateRoof, hca, hc]
    · exact .inr (.inr hc)
  refine ⟨?_, ?_⟩
  · cases b
    · exact .inl ⟨⟨y, hy, rfl⟩, y, ⟨hy, hw⟩, rfl⟩
    · exact .inr ⟨⟨y, hy, rfl⟩, y, ⟨hy, hw⟩, rfl⟩
  · rintro ⟨⟨y', hy', e⟩, hn⟩
    obtain ⟨rfl, -⟩ := (plateSide_eq_iff (hhex hy') hy).1 e
    exact hn ⟨y', ⟨hy', hc⟩, e⟩

/-- **The five sides on both halves form a disc.** -/
theorem isBallPair_plateChain (f : τ × Fin 4) {i j k : Fin 4} (hi : i ≠ f.2) (hj : j ≠ f.2)
    (hk : k ≠ f.2) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 2)) (plateImage g f (plateChain f.2 i j k))
      (plateImage g f {y ∈ plateChain f.2 i j k | chainRatio f.2 i j k y = -18 ∨
        chainRatio f.2 i j k y = 18 ∨ (y : Fin 4 → ℝ) f.2 = 1 / 64}) := by
  refine isBallPair_plateImage f (isClosed_plateChain _ _ _ _) (fun y hy => hy.1) ?_ (by norm_num)
    (fun y hy => (chainRatio_mem_Icc hi hj hk hij hjk hik hy.1).2)
    (fun y hy y' hy' => eq_of_chainRatio_eq hi hj hk hij hjk hik hy hy')
    (fun x hx s hs => exists_chainRatio_eq hi hj hk hij hjk hik hx hs)
  have hc : ∀ c, Continuous fun y : stdSimplex ℝ (Fin 4) => (y : Fin 4 → ℝ) c := fun c =>
    (continuous_apply c).comp continuous_subtype_val
  exact ((hc k).sub (hc i)).continuousOn.div
    (((hc j).add (hc f.2)).sub continuous_const).continuousOn
    fun y hy => by linarith [(chainRatio_mem_Icc hi hj hk hij hjk hik hy.1).1]

omit [Finite τ] in
/-- A point of one end is in no other end of the same column. -/
theorem disjoint_columnEnd_reverse (hrev : g.HasNoReversedEdge) (t : τ) {i j : Fin 4}
    (hij : i ≠ j) :
    Disjoint (columnEnd g (g.endPair (t, i, j)))
      (columnEnd g (g.reverse (g.endPair (t, i, j)))) := by
  refine disjoint_left.2 fun z hz hz' => ?_
  obtain ⟨q, rfl⟩ := Quot.exists_rep z
  rw [columnEnd, mk_mem_glueImage_iff g (glued_mem_columnEndPart g)] at hz hz'
  obtain ⟨u, v, huv, hC, hu, hs⟩ := hz
  obtain ⟨u', v', huv', hC', hu', hs'⟩ := hz'
  obtain rfl : u = u' := eq_of_three_quarters_le hu.ge hu'.ge
  obtain rfl : v = v' := by
    by_contra hv
    have := Finset.sum_le_univ_sum_of_nonneg (f := (q.2 : Fin 4 → ℝ)) (s := {u, v, v'}) q.2.2.1
    have h1 : ∑ c, (q.2 : Fin 4 → ℝ) c = 1 := q.2.2.2
    rw [Finset.sum_insert (by simp [huv, huv']), Finset.sum_pair hv, h1] at this
    linarith
  exact hrev t i j hij (hC.symm.trans hC')

/-- A point of the rectangle between the two ends with given height and position. -/
private theorem exists_endsPoint {a i j k : Fin 4} (hi : i ≠ a) (hj : j ≠ a) (hk : k ≠ a)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {x s : ℝ} (hx0 : 3 / 16 ≤ x) (hx1 : x ≤ 3 / 4)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 64) :
    ∃ y ∈ {y ∈ plateHalf a | (y : Fin 4 → ℝ) i + (y : Fin 4 → ℝ) k = 15 / 16},
      (y : Fin 4 → ℝ) a = s ∧ (y : Fin 4 → ℝ) i = x := by
  have hcases : ∀ a i j k c : Fin 4, i ≠ a → j ≠ a → k ≠ a → i ≠ j → j ≠ k → i ≠ k →
      c = a ∨ c = i ∨ c = j ∨ c = k := by decide
  let w : Fin 4 → ℝ := fun c =>
    if c = a then s else if c = i then x else if c = j then 1 / 16 - s else 15 / 16 - x
  have hwa : w a = s := if_pos rfl
  have hwi : w i = x := by simp [w, hi]
  have hwj : w j = 1 / 16 - s := by simp [w, hj, hij.symm]
  have hwk : w k = 15 / 16 - x := by simp [w, hk, hik.symm, hjk.symm]
  have huniv : (Finset.univ : Finset (Fin 4)) = {a, i, j, k} :=
    (Finset.eq_univ_of_forall fun c => by
      simpa using hcases a i j k c hi hj hk hij hjk hik).symm
  let y : stdSimplex ℝ (Fin 4) := ⟨w, fun c => by
    rcases hcases a i j k c hi hj hk hij hjk hik with rfl | rfl | rfl | rfl <;> linarith, by
    rw [huniv, Finset.sum_insert (by simp [hi.symm, hj.symm, hk.symm]),
      Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk]
    linarith⟩
  refine ⟨y, ⟨⟨mem_crushedCore_iff.2 ⟨fun c => ?_, fun c e hce => ?_⟩,
    show w a ≤ _ by linarith⟩, show w i + w k = _ by linarith⟩, hwa, hwi⟩
  · show w c ≤ _
    rcases hcases a i j k c hi hj hk hij hjk hik with rfl | rfl | rfl | rfl <;> linarith
  · show _ ≤ w c + w e
    rcases hcases a i j k c hi hj hk hij hjk hik with rfl | rfl | rfl | rfl <;>
      rcases hcases _ _ _ _ e hi hj hk hij hjk hik with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hce | linarith

omit [Finite τ] in
/-- When the other two sides of a triangle are other edges, an end pair of the triangle that is
the edge along `i k` has the ends `i`, `k`. -/
private theorem endPair_eq_side (t : τ) {a i j k u v : Fin 4} (hi : i ≠ a) (hj : j ≠ a)
    (hk : k ≠ a) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hrevC : g.endPair (t, i, k) ≠ g.reverse (g.endPair (t, i, k)))
    (h1 : g.endPair (t, i, j) ≠ g.endPair (t, i, k) ∧
      g.endPair (t, j, i) ≠ g.endPair (t, i, k))
    (h2 : g.endPair (t, j, k) ≠ g.endPair (t, i, k) ∧
      g.endPair (t, k, j) ≠ g.endPair (t, i, k)) (hu : u ≠ a) (hv : v ≠ a) (huv : u ≠ v) :
    (g.endPair (t, u, v) = g.endPair (t, i, k) → u = i ∧ v = k) ∧
      (g.endPair (t, u, v) = g.reverse (g.endPair (t, i, k)) → u = k ∧ v = i) := by
  have hcases : ∀ a i j k c : Fin 4, i ≠ a → j ≠ a → k ≠ a → i ≠ j → j ≠ k → i ≠ k →
      c = a ∨ c = i ∨ c = j ∨ c = k := by decide
  rcases hcases a i j k u hi hj hk hij hjk hik with rfl | rfl | rfl | rfl <;>
    rcases hcases _ _ _ _ v hi hj hk hij hjk hik with rfl | rfl | rfl | rfl <;>
    first
      | exact absurd rfl hu
      | exact absurd rfl hv
      | exact absurd rfl huv
      | exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h hrevC⟩
      | exact ⟨fun h => absurd h.symm hrevC, fun _ => ⟨rfl, rfl⟩⟩
      | exact ⟨fun h => absurd h h1.1, fun h => absurd (congrArg g.reverse h) h1.2⟩
      | exact ⟨fun h => absurd h h1.2, fun h => absurd (congrArg g.reverse h) h1.1⟩
      | exact ⟨fun h => absurd h h2.1, fun h => absurd (congrArg g.reverse h) h2.2⟩
      | exact ⟨fun h => absurd h h2.2, fun h => absurd (congrArg g.reverse h) h2.1⟩

/-- A point of the rectangle between the two ends is given by its height and position. -/
private theorem eq_of_endsPoint {a i j k : Fin 4} (hi : i ≠ a) (hj : j ≠ a) (hk : k ≠ a)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {y y' : stdSimplex ℝ (Fin 4)}
    (hy : (y : Fin 4 → ℝ) i + (y : Fin 4 → ℝ) k = 15 / 16)
    (hy' : (y' : Fin 4 → ℝ) i + (y' : Fin 4 → ℝ) k = 15 / 16)
    (ha : (y : Fin 4 → ℝ) a = (y' : Fin 4 → ℝ) a) (hyi : (y : Fin 4 → ℝ) i = (y' : Fin 4 → ℝ) i) :
    y = y' := by
  have hcases : ∀ a i j k c : Fin 4, i ≠ a → j ≠ a → k ≠ a → i ≠ j → j ≠ k → i ≠ k →
      c = a ∨ c = i ∨ c = j ∨ c = k := by decide
  have h := add_four_eq_one y hi.symm hj.symm hk.symm hij hik hjk
  have h' := add_four_eq_one y' hi.symm hj.symm hk.symm hij hik hjk
  ext c
  rcases hcases a i j k c hi hj hk hij hjk hik with rfl | rfl | rfl | rfl <;> linarith

/-- **The ends of the column along `i k` and the rectangle between them form a disc**, when the
other two sides of the triangle are other edges. -/
theorem exists_isBallPair_endsUnion (hrev : g.HasNoReversedEdge) (f : τ × Fin 4) {i j k : Fin 4}
    (hi : i ≠ f.2) (hj : j ≠ f.2) (hk : k ≠ f.2) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h1 : g.endPair (f.1, i, j) ≠ g.endPair (f.1, i, k) ∧
      g.endPair (f.1, j, i) ≠ g.endPair (f.1, i, k))
    (h2 : g.endPair (f.1, j, k) ≠ g.endPair (f.1, i, k) ∧
      g.endPair (f.1, k, j) ≠ g.endPair (f.1, i, k)) :
    ∃ R, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 2))
      (columnEnd g (g.endPair (f.1, i, k)) ∪ (plateImage g f
        {y ∈ plateHalf f.2 | (y : Fin 4 → ℝ) i + (y : Fin 4 → ℝ) k = 15 / 16} ∪
        columnEnd g (g.reverse (g.endPair (f.1, i, k))))) R := by
  have := g.t2Space_space
  set a := f.2 with haf
  set C := g.endPair (f.1, i, k) with hC
  set Y := {y ∈ plateHalf a | (y : Fin 4 → ℝ) i + (y : Fin 4 → ℝ) k = 15 / 16}
  have hc : ∀ c, Continuous fun y : stdSimplex ℝ (Fin 4) => (y : Fin 4 → ℝ) c := fun c =>
    (continuous_apply c).comp continuous_subtype_val
  have hYc : IsClosed Y :=
    (isClosed_plateHalf a).inter (isClosed_eq ((hc i).add (hc k)) continuous_const)
  have hext : ∀ y ∈ Y, ∀ y' ∈ Y, (y : Fin 4 → ℝ) a = (y' : Fin 4 → ℝ) a →
      (y : Fin 4 → ℝ) i = (y' : Fin 4 → ℝ) i → y = y' :=
    fun _ hy _ hy' => eq_of_endsPoint hi hj hk hij hjk hik hy.2 hy'.2
  have hmk : ∀ x ∈ Icc (3 / 16 : ℝ) (3 / 4), ∀ s ∈ Icc (0 : ℝ) (1 / 64),
      ∃ y ∈ Y, (y : Fin 4 → ℝ) a = s ∧ (y : Fin 4 → ℝ) i = x :=
    fun _ hx _ hs => exists_endsPoint hi hj hk hij hjk hik hx.1 hx.2 hs.1 hs.2
  have hrect := isBallPair_plateImage (g := g) f hYc (fun y hy => hy.1) (hc i).continuousOn
    (show (3 / 16 : ℝ) < 3 / 4 by norm_num) (fun y hy => ⟨by
      linarith [hy.2, (mem_crushedCore_iff.1 hy.1.1).1 k], (mem_crushedCore_iff.1 hy.1.1).1 i⟩)
    hext hmk
  -- the segments at the two ends
  have hseg : ∀ x ∈ Icc (3 / 16 : ℝ) (3 / 4), BallCut.IsBallPair ℝ
      (plateImage g f {y ∈ Y | (y : Fin 4 → ℝ) i = x})
      (plateImage g f {y ∈ {y ∈ Y | (y : Fin 4 → ℝ) i = x} | (y : Fin 4 → ℝ) a = 1 / 64}) :=
    fun x hx => isBallPair_plateSegment f (hYc.inter (isClosed_eq (hc i) continuous_const))
      (fun y hy => hy.1.1) (fun y hy y' hy' e => hext y hy.1 y' hy'.1 e (hy.2.trans hy'.2.symm))
      fun s hs => by
        obtain ⟨y, hy, ha, hyi⟩ := hmk x hx s hs
        exact ⟨y, ⟨hy, hyi⟩, ha⟩
  have hpair := fun (u v : Fin 4) (hu : u ≠ a) (hv : v ≠ a) (huv : u ≠ v) =>
    endPair_eq_side f.1 hi hj hk hij hjk hik (hrev f.1 i k hik) h1 h2 hu hv huv
  have hmemC : ∀ b, ∀ y ∈ Y, plateSide g f b y ∈ columnEnd g C ↔ (y : Fin 4 → ℝ) i = 3 / 4 := by
    intro b y hy
    rw [plateSide_mem_columnEnd_iff hy.1]
    refine ⟨?_, fun h => ⟨i, k, hi, hk, hik, rfl, h, hy.2⟩⟩
    rintro ⟨u, v, hu, hv, huv, he, hu3, -⟩
    exact ((hpair u v hu hv huv).1 he).1 ▸ hu3
  have hmemC' : ∀ b, ∀ y ∈ Y,
      plateSide g f b y ∈ columnEnd g (g.reverse C) ↔ (y : Fin 4 → ℝ) i = 3 / 16 := by
    intro b y hy
    rw [plateSide_mem_columnEnd_iff hy.1]
    refine ⟨?_, fun h => ⟨k, i, hk, hi, hik.symm, rfl, by linarith [hy.2],
      by linarith [hy.2]⟩⟩
    rintro ⟨u, v, hu, hv, huv, he, hu3, -⟩
    obtain ⟨rfl, rfl⟩ := (hpair u v hu hv huv).2 he
    linarith [hy.2]
  have hside : ∀ b, ∀ y ∈ Y, plateSide g f b y ∈ columnSide g := by
    intro b y hy
    cases b
    · exact ⟨_, ⟨i, k, hik, hy.2⟩, rfl⟩
    · refine ⟨_, ⟨g.vertexMap f i, g.vertexMap f k, (g.vertexMap f).injective.ne hik, ?_⟩, rfl⟩
      rw [relabelPoint_vertexMap_apply, relabelPoint_vertexMap_apply]
      exact hy.2
  have hinter : ∀ {E : Set g.space} {x : ℝ},
      (∀ b, ∀ y ∈ Y, plateSide g f b y ∈ E ↔ (y : Fin 4 → ℝ) i = x) →
      E ∩ plateImage g f Y = plateImage g f {y ∈ Y | (y : Fin 4 → ℝ) i = x} := by
    intro E x hE
    ext z
    simp only [mem_inter_iff, mem_plateImage_iff]
    constructor
    · rintro ⟨hz, b, y, hy, rfl⟩
      exact ⟨b, y, ⟨hy, (hE b y hy).1 hz⟩, rfl⟩
    · rintro ⟨b, y, hy, rfl⟩
      exact ⟨(hE b y hy.1).2 hy.2, b, y, hy.1, rfl⟩
  have hend := isBallPair_columnEnd hrev f.1 hik
  have hend' : BallCut.IsBallPair (EuclideanSpace ℝ (Fin 2)) (columnEnd g (g.reverse C))
      (columnSide g) :=
    isBallPair_columnEnd hrev f.1 hik.symm
  have hA := hseg (3 / 4) ⟨by norm_num, le_rfl⟩
  have hA' := hseg (3 / 16) ⟨le_rfl, by norm_num⟩
  have hjoin := isBallPair_disc_union hend hrect hA (hinter hmemC)
    (fun z hz => by
      obtain ⟨b, y, hy, rfl⟩ := mem_plateImage_iff.1 hz
      exact hside b y hy.1)
    (fun z hz => by
      obtain ⟨b, y, hy, rfl⟩ := mem_plateImage_iff.1 hz
      exact mem_plateImage_iff.2 ⟨b, y, ⟨hy.1, .inr (.inl hy.2)⟩, rfl⟩)
  rw [← union_assoc]
  refine ⟨_, isBallPair_disc_union hjoin hend' hA' ?_ (fun z hz => ?_) fun z hz => ?_⟩
  · rw [union_inter_distrib_right,
      (disjoint_columnEnd_reverse hrev f.1 hik).inter_eq, empty_union, inter_comm]
    exact hinter hmemC'
  · obtain ⟨b, y, hy, rfl⟩ := mem_plateImage_iff.1 hz
    refine ⟨.inr ⟨mem_plateImage_iff.2 ⟨b, y, hy.1, rfl⟩,
      mem_plateImage_iff.2 ⟨b, y, ⟨hy.1, .inl hy.2⟩, rfl⟩⟩, ?_⟩
    rintro ⟨h, -⟩
    rw [plateSide_mem_plateImage_iff (fun y hy => hy.1.1) hy.1.1] at h
    linarith [h.2, hy.2]
  · obtain ⟨b, y, hy, rfl⟩ := mem_plateImage_iff.1 hz
    exact hside b y hy.1

end NormalSurfaces
