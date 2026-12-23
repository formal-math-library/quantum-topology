import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Lemmas.Links3.Proofs.VirtualTangle.Oriented
import Canon.Other.Proofs.Knot.Diagram.PicturePiece
import Canon.Published3.VirtualTangle.PartOfDiagram

/-!
# The part of a link diagram in a disc

`Canon.Link.IsTangleIn` reads the code of a tangle off a link in space: it is the part of the
vertical projection of the link over a round disc.  Officially a tangle diagram is a part of a plane
diagram, and a link has a plane diagram exactly when it is in general position
(`Diagram.exists_isProjectionOf_iff_isGeneric`).  The record of a code is that of
`Published3.Links.VirtualTangleCode.ofOrientedCode`.

## Main results

* `Published3.Links.TangleInDiagram.isTangleIn_iff`: the tangles of a link over a disc are the parts
  of its plane diagram in the disc.
-/

open scoped Manifold
open Set Diagram Real

namespace Published3.Links.TangleInDiagram

open BarNatan VirtualTangleCode

variable {n m : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {D : PlaneDiagram n} {T : Canon.VirtualTangleDiagram m} {c : ℝ × ℝ} {r : ℝ}

/-- The square of a distance in the plane. -/
theorem sq_dist (v : EuclideanSpace ℝ (Fin 2)) (c : ℝ × ℝ) :
    dist v !₂[c.1, c.2] ^ 2 = (v 0 - c.1) ^ 2 + (v 1 - c.2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Fin.sum_univ_two, Real.dist_eq]

/-- Round discs in the two forms. -/
theorem mem_openRoundDisc_iff (hr : 0 < r) (v : EuclideanSpace ℝ (Fin 2)) :
    coordPairL v ∈ Canon.openRoundDisc c r ↔ v ∈ Metric.ball !₂[c.1, c.2] r := by
  rw [Metric.mem_ball, ← sq_lt_sq₀ dist_nonneg hr.le, sq_dist]
  rfl

/-- Round circles in the two forms. -/
theorem sq_eq_iff (hr : 0 < r) (v : EuclideanSpace ℝ (Fin 2)) :
    (v 0 - c.1) ^ 2 + (v 1 - c.2) ^ 2 = r ^ 2 ↔ dist v !₂[c.1, c.2] = r := by
  rw [← sq_dist, sq_eq_sq₀ dist_nonneg hr.le]

/-- Angles within one turn lie in an open interval of length `2π`. -/
theorem exists_forall_mem_Ioo {θ : Fin m → ℝ} (hθ : ∀ a b, θ b < θ a + 2 * π) :
    ∃ b, ∀ q, θ q ∈ Ioo b (b + 2 * π) := by
  rcases isEmpty_or_nonempty (Fin m) with h | h
  · exact ⟨0, fun q => h.elim q⟩
  · obtain ⟨a, ha⟩ := Finite.exists_min θ
    obtain ⟨z, hz⟩ := Finite.exists_max θ
    have h := hθ a z
    exact ⟨(θ a + θ z - 2 * π) / 2, fun q => ⟨by linarith [ha q], by linarith [hz q]⟩⟩

/-- The arcs of a tangle code and of its record, which lists the ends first. -/
theorem pair_eq (T : Canon.VirtualTangleDiagram m)
    (y : ArcEnd (Fin T.numCrossings) (fun _ => 4) m) :
    (ofOrientedCode T).arcs.pair y = ((Canon.ArcCode.crossingPointEquiv _ m).symm
      (T.edge (Canon.ArcCode.crossingPointEquiv _ m y.swap))).swap := by
  have h1 : y = slotEquiv _ m (Canon.ArcCode.crossingPointEquiv _ m y.swap) := by
    rcases y with y | y <;> rfl
  conv_lhs => rw [h1]
  refine (pair_slotEquiv _ _).trans ?_
  rcases T.edge (Canon.ArcCode.crossingPointEquiv _ m y.swap) with y | y <;> rfl

/-- The same points of the circles have the same place on a link. -/
theorem apply_eq_of_sameParam {i j : Fin n} {s t : ℝ} (h : SameParam i j s t) : L i s = L j t := by
  obtain ⟨rfl, k, hk⟩ := h
  rw [show s = t + k * (2 * π) by linarith]
  exact (L.periodic i).int_mul k t

variable (L) in
/-- Distinct components of a link are distinct curves. -/
theorem injective_range_curve :
    Function.Injective fun k : Fin n => range (L.toPeriodOne.curve k) := fun k l h => by
  obtain ⟨t, ht⟩ := (Set.ext_iff.1 h (L.toPeriodOne.curve k 0)).1 ⟨0, rfl⟩
  exact (L.injective ht).1.symm

/-- The speed with which the shadow moves away from a point. -/
theorem radialSpeed_eq (hD : D.IsProjectionOf L) (c : ℝ × ℝ) (i : Fin n) (t : ℝ) :
    L.toPeriodOne.radialSpeed c i t =
      2 * π * inner ℝ (deriv (D i) (2 * π * t)) (D i (2 * π * t) - !₂[c.1, c.2]) := by
  have h1 := shadow_toPeriodOne hD i t
  have h2 := deriv_shadow_toPeriodOne hD i t
  change ((L.toPeriodOne.shadow i t).1 - c.1) * (deriv (L.toPeriodOne.shadow i) t).1 +
    ((L.toPeriodOne.shadow i t).2 - c.2) * (deriv (L.toPeriodOne.shadow i) t).2 = _
  rw [h1, h2]
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- **The part of the picture gives the part of the diagram.** -/
theorem exists_isPartOf (hD : D.IsProjectionOf L) {point : Fin T.numCrossings → ℝ × ℝ}
    {ends : Fin T.numCrossings → Fin 4 → Canon.PictureEnd} {rim : Fin m → Canon.PictureEnd}
    {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (h : L.toPeriodOne.IsTangleIn c r T point ends rim circle) :
    ∃ b, (ofOrientedCode T).IsPartOf D !₂[c.1, c.2] r b := by
  have hr : 0 < r := h.isPiece.proper.radius_pos
  obtain ⟨hrim, hcirc, θ, hθ, hθ', hpos⟩ := h.isPiece.isRimList
  choose i s hs hspeed hflag using hrim
  have hslot : ∀ x : Fin T.numCrossings, L.toPeriodOne.IsSlotList (point x) (ends x) :=
    h.isPiece.isHoleList
  choose h4 u w positive hu hw hheight hcross hsign hthird hends using hslot
  obtain ⟨b, hb⟩ := exists_forall_mem_Ioo hθ'
  let mark : ArcEnd (Fin T.numCrossings) (fun _ => 4) m → Fin n × ℝ :=
    Sum.elim (fun q => (i q, s q)) fun y => ![w y.1, u y.1, w y.1, u y.1] y.2
  have hsame : ∀ {k l : Fin n} {t v : ℝ}, L.toPeriodOne.curve k t = L.toPeriodOne.curve l v →
      SameParam k l (2 * π * t) (2 * π * v) := fun h => L.injective h
  have hshadow : ∀ (k : Fin n) (t : ℝ), L.toPeriodOne.shadow k t = coordPairL (D k (2 * π * t)) :=
    shadow_toPeriodOne hD
  have hshadow' : ∀ (k : Fin n) (t : ℝ),
      L.toPeriodOne.shadow k (t / (2 * π)) = coordPairL (D k t) := fun k t => by
    rw [hshadow, mul_div_cancel₀ t two_pi_pos.ne']
  have hD' : ∀ {k l : Fin n} {t v : ℝ}, L.toPeriodOne.shadow k t = L.toPeriodOne.shadow l v →
      D k (2 * π * t) = D l (2 * π * v) := fun h => (shadow_eq_shadow_iff hD).1 h
  have hne : ∀ x, ¬ SameParam (w x).1 (u x).1 (2 * π * (w x).2) (2 * π * (u x).2) := fun x h' =>
    (hheight x).ne (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2)
      (apply_eq_of_sameParam (L := L) h'))
  have hcur : ∀ (k : Fin n) (t : ℝ), L.toPeriodOne.curve k (t / (2 * π)) = L k t := fun k t =>
    congrArg (L k) (mul_div_cancel₀ t two_pi_pos.ne')
  have hpoint : ∀ (k : Fin n) (t : ℝ), D k t ∈ Metric.ball !₂[c.1, c.2] r →
      D k t ∈ D.crossings → ∃ x, D k t = D (w x).1 (2 * π * (w x).2) := by
    rintro k t hkt ⟨k₁, k₂, t₁, t₂, h₁, h₂, hne'⟩
    by_contra hcon
    rw [not_exists] at hcon
    refine hne' (L.injective ((hcur k₁ t₁).symm.trans ((h.isPiece.simple k₁ k₂ (t₁ / (2 * π))
      (t₂ / (2 * π)) ?_ ?_).trans (hcur k₂ t₂))))
    · rw [hshadow', h₁]
      refine ⟨(mem_openRoundDisc_iff hr _).2 hkt, fun h' => ?_⟩
      obtain ⟨x, hx⟩ := mem_iUnion.1 h'
      exact hcon x (coordPairL_injective (hx.trans ((hw x).symm.trans (hshadow _ _))))
    · rw [hshadow', hshadow', h₁, h₂]
  have hplace : ∀ y, (Canon.setsOff (fun x => ends x) rim y.swap).1 =
      L (mark y).1 (2 * π * (mark y).2) ∧
        (Canon.setsOff (fun x => ends x) rim y.swap).2 = (ofOrientedCode T).start y := by
    rintro (q | ⟨x, p⟩)
    · exact ⟨(hs q).symm, (h.isInward_eq q).symm⟩
    · have h1 : T.isPositive x = positive x :=
        (h.isPositive_eq x).trans (congrArg Prod.snd (hends x 1))
      change (ends x p).1 = L (![w x, u x, w x, u x] p).1 (2 * π * (![w x, u x, w x, u x] p).2) ∧
        (ends x p).2 = ![false, T.isPositive x, true, !T.isPositive x] p
      rw [hends x p, h1]
      fin_cases p <;> exact ⟨rfl, rfl⟩
  have hU : ∀ (k : Fin n) (t : ℝ), L.toPeriodOne.shadow k t ∈
      Canon.PictureRegion.interior ⟨c, r, fun x => .crossing (point x)⟩ ↔
        D k (2 * π * t) ∈ Metric.ball !₂[c.1, c.2] r \ D.crossings := by
    intro k t
    rw [hshadow]
    refine ⟨fun h' => ⟨(mem_openRoundDisc_iff hr _).1 h'.1, fun hc => ?_⟩,
      fun h' => ⟨(mem_openRoundDisc_iff hr _).2 h'.1, fun hp => ?_⟩⟩
    · obtain ⟨x, hx⟩ := hpoint k _ ((mem_openRoundDisc_iff hr _).1 h'.1) hc
      refine h'.2 (mem_iUnion.2 ⟨x, ?_⟩)
      rw [hx]
      exact (hshadow _ _).symm.trans (hw x)
    · obtain ⟨x, hx⟩ := mem_iUnion.1 hp
      refine h'.2 ?_
      rw [coordPairL_injective (hx.trans ((hw x).symm.trans (hshadow _ _)))]
      exact D.mem_crossings (hD' ((hw x).trans (hu x).symm)) (hne x)
  refine ⟨b, hr, fun y => (mark y).1, fun y => 2 * π * (mark y).2, ?_⟩
  constructor
  · refine ⟨θ, hθ, fun q => ⟨hb q, ?_⟩⟩
    have h1 := congrArg vertProj (hs q)
    refine ((hD.1 _ _).trans h1).trans ?_
    have h2 := Prod.ext_iff.1 (hpos q)
    ext k
    fin_cases k
    · simpa [vertProj] using h2.1
    · simpa [vertProj] using h2.2
  · intro k t ht
    obtain ⟨q, hq⟩ := hcirc k (t / (2 * π)) (by
      rw [hshadow, mul_div_cancel₀ t two_pi_pos.ne']
      exact (sq_eq_iff hr _).2 ht)
    exact ⟨q, L.injective ((hs q).trans (hq.trans (hcur k t)))⟩
  · intro q hq
    have h1 : ¬ 0 < L.toPeriodOne.radialSpeed c (i q) (s q) := fun h' => by
      have h2 : T.isInward q = true := hq
      rw [h.isInward_eq, (hflag q).2 h'] at h2
      exact absurd h2 (by decide)
    have h2 := (radialSpeed_eq hD c (i q) (s q)).symm.trans_lt
      (lt_of_le_of_ne (not_lt.1 h1) (hspeed q))
    exact (pos_iff_neg_of_mul_neg h2).1 two_pi_pos
  · intro q hq
    have h1 : 0 < L.toPeriodOne.radialSpeed c (i q) (s q) := (hflag q).1 (by
      have h2 : T.isInward q = false := hq
      rw [h.isInward_eq] at h2
      simpa using h2)
    exact (pos_iff_pos_of_mul_pos (h1.trans_eq (radialSpeed_eq hD c (i q) (s q)))).1 two_pi_pos
  · intro x p
    have h1 : ∀ p : Fin 4, ![w x, u x, w x, u x] (p + 2) = ![w x, u x, w x, u x] p := by
      intro p
      fin_cases p <;> rfl
    exact ⟨congrArg Prod.fst (h1 p), congrArg (fun v : Fin n × ℝ => 2 * π * v.2) (h1 p)⟩
  · intro x
    exact ⟨hD' ((hw x).trans (hu x).symm), hne x⟩
  · intro x
    exact iff_of_true rfl ((hD.2 _ _ _ _ (hD' ((hu x).trans (hw x).symm))
      fun h' => hne x h'.symm).2 (hheight x))
  · intro x
    have h1 : T.isPositive x = positive x :=
      (h.isPositive_eq x).trans (congrArg Prod.snd (hends x 1))
    change (false = T.isPositive x) ↔ 0 < planeDet (deriv (D (w x).1) (2 * π * (w x).2))
      (deriv (D (u x).1) (2 * π * (u x).2))
    have h2 := D.planeDet_deriv_ne_zero (hD' ((hw x).trans (hu x).symm)) (hne x)
    have h3 := (hsign x).trans (iff_of_eq (congrArg (0 < ·)
      (planeCross_deriv_shadow hD (u x).1 (w x).1 (u x).2 (w x).2)))
    rw [mul_pos_iff_of_pos_left (by positivity), planeDet_swap, neg_pos] at h3
    rw [h1, eq_comm, ← Bool.not_eq_true, h3, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h h2.symm, le_of_lt⟩
  · refine ⟨fun x _ => ⟨D.mem_crossings (hD' ((hw x).trans (hu x).symm)) (hne x), ?_⟩,
      fun x _ x' _ hxx => ?_, fun p hp => ?_⟩
    · refine (mem_openRoundDisc_iff hr _).1 ?_
      exact ((hshadow _ _).symm.trans (hw x)) ▸ h.isPiece.proper.subset x rfl
    · by_contra hx
      have h1 := disjoint_left.1 (h.isPiece.proper.disjoint hx)
      exact h1 (a := point x) rfl
        ((hw x).symm.trans (((shadow_eq_shadow_iff hD).2 hxx).trans (hw x')))
    · obtain ⟨k, -, t, -, rfl, -⟩ := hp.1
      obtain ⟨x, hx⟩ := hpoint k t hp.2 hp.1
      exact ⟨x, mem_univ x, hx.symm⟩
  · intro y hy
    obtain ⟨k, t, δ, hδ, h1, h2, -, -, h3⟩ := h.isPiece.runsThrough y.swap
      ((hplace y).2.trans hy)
    have e1 : SameParam (mark y).1 k (2 * π * (mark y).2) (2 * π * t) :=
      L.injective ((hplace y).1.symm.trans h1.symm)
    have e2 := pair_eq T y
    have e3 := (hplace ((ofOrientedCode T).arcs.pair y)).1
    rw [e2, Sum.swap_swap] at e3
    have e4 : SameParam (mark ((ofOrientedCode T).arcs.pair y)).1 k
        (2 * π * (mark ((ofOrientedCode T).arcs.pair y)).2) (2 * π * (t + δ)) := by
      rw [e2]
      exact L.injective (e3.symm.trans h2.symm)
    refine ⟨2 * π * δ, by positivity, e4.trans ?_, fun v hv => ?_⟩
    · obtain ⟨e5, l, hl⟩ := e1
      exact ⟨e5.symm, -l, by push_cast; linarith⟩
    · have e5 : D (mark y).1 (2 * π * (mark y).2 + v) = D k (2 * π * (t + v / (2 * π))) := by
        refine D.apply_eq_of_sameParam ⟨e1.1, e1.2.imp fun l hl => ?_⟩
        rw [mul_add, mul_div_cancel₀ v two_pi_pos.ne']
        linarith
      have e6 : v / (2 * π) < δ := (div_lt_iff₀' two_pi_pos).2 hv.2
      change D (mark y).1 (2 * π * (mark y).2 + v) ∈ _
      rw [e5]
      exact (hU k _).1 (h3 _ ⟨by linarith [div_pos hv.1 two_pi_pos], by linarith⟩)
  · have h1 : ((fun k : Fin n => range (L.toPeriodOne.curve k)) ''
        {k | ∀ t, D k t ∈ Metric.ball !₂[c.1, c.2] r \ D.crossings}) = range circle := by
      rw [h.isPiece.range_circle]
      ext X
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k, rfl, fun t => (hU k t).2 (hk _)⟩
      · rintro ⟨k, rfl, hk⟩
        refine ⟨k, fun t => ?_, rfl⟩
        have h2 := (hU k (t / (2 * π))).1 (hk _)
        rwa [mul_div_cancel₀ t two_pi_pos.ne'] at h2
    refine Eq.trans ?_ (Nat.card_image_of_injective (injective_range_curve L)
      {k | ∀ t, D k t ∈ Metric.ball !₂[c.1, c.2] r \ D.crossings})
    rw [h1, Nat.card_range_of_injective h.isPiece.circle_injective, Nat.card_fin]
    rfl

/-- **The part of the diagram gives the part of the picture.** -/
theorem exists_isTangleIn (hD : D.IsProjectionOf L) {b : ℝ}
    (h : (ofOrientedCode T).IsPartOf D !₂[c.1, c.2] r b) :
    ∃ (point : Fin T.numCrossings → ℝ × ℝ) (ends : Fin T.numCrossings → Fin 4 → Canon.PictureEnd)
      (rim : Fin m → Canon.PictureEnd)
      (circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))),
      L.toPeriodOne.IsTangleIn c r T point ends rim circle := by
  obtain ⟨hr, comp, par, h⟩ := h
  let point : Fin T.numCrossings → ℝ × ℝ := fun x =>
    coordPairL (D (comp (Sum.inr ⟨x, 0⟩)) (par (Sum.inr ⟨x, 0⟩)))
  let ends : Fin T.numCrossings → Fin 4 → Canon.PictureEnd := fun x p =>
    (L (comp (Sum.inr ⟨x, p⟩)) (par (Sum.inr ⟨x, p⟩)), (ofOrientedCode T).start (Sum.inr ⟨x, p⟩))
  let rim : Fin m → Canon.PictureEnd := fun q =>
    (L (comp (Sum.inl q)) (par (Sum.inl q)), !T.isInward q)
  let e : {k : Fin n // ∀ t, D k t ∈ Metric.ball !₂[c.1, c.2] r \ D.crossings} ≃
    Fin T.numFreeCircles := Finite.equivFinOfCardEq h.loops.symm
  have hcur : ∀ (k : Fin n) (t : ℝ), L.toPeriodOne.curve k (t / (2 * π)) = L k t := fun k t =>
    congrArg (L k) (mul_div_cancel₀ t two_pi_pos.ne')
  have hshadow : ∀ (k : Fin n) (t : ℝ), L.toPeriodOne.shadow k t = coordPairL (D k (2 * π * t)) :=
    shadow_toPeriodOne hD
  have hshadow' : ∀ (k : Fin n) (t : ℝ),
      L.toPeriodOne.shadow k (t / (2 * π)) = coordPairL (D k t) := fun k t => by
    rw [hshadow, mul_div_cancel₀ t two_pi_pos.ne']
  have hU : ∀ (k : Fin n) (t : ℝ), L.toPeriodOne.shadow k t ∈
      Canon.PictureRegion.interior ⟨c, r, fun x => .crossing (point x)⟩ ↔
        D k (2 * π * t) ∈ Metric.ball !₂[c.1, c.2] r \ D.crossings := by
    intro k t
    rw [hshadow]
    refine ⟨fun h' => ⟨(mem_openRoundDisc_iff hr _).1 h'.1, fun hc => ?_⟩,
      fun h' => ⟨(mem_openRoundDisc_iff hr _).2 h'.1, fun hp => ?_⟩⟩
    · obtain ⟨x, -, hx⟩ := h.crossings.surjOn ⟨hc, (mem_openRoundDisc_iff hr _).1 h'.1⟩
      exact h'.2 (mem_iUnion.2 ⟨x, congrArg coordPairL hx.symm⟩)
    · obtain ⟨x, hx⟩ := mem_iUnion.1 hp
      exact h'.2 (coordPairL_injective hx ▸ (h.crossings.mapsTo (mem_univ x)).1)
  have hcross : ∀ x, Canon.Link.planeCross
      (deriv (L.toPeriodOne.shadow (comp (Sum.inr ⟨x, 1⟩))) (par (Sum.inr ⟨x, 1⟩) / (2 * π)))
      (deriv (L.toPeriodOne.shadow (comp (Sum.inr ⟨x, 0⟩))) (par (Sum.inr ⟨x, 0⟩) / (2 * π))) =
      2 * π * (2 * π) * planeDet (deriv (D (comp (Sum.inr ⟨x, 1⟩))) (par (Sum.inr ⟨x, 1⟩)))
        (deriv (D (comp (Sum.inr ⟨x, 0⟩))) (par (Sum.inr ⟨x, 0⟩))) := fun x => by
    rw [planeCross_deriv_shadow hD, mul_div_cancel₀ _ two_pi_pos.ne',
      mul_div_cancel₀ _ two_pi_pos.ne']
  have hplace : ∀ x, (Canon.setsOff (fun x => ends x) rim x).1 = L (comp x.swap) (par x.swap) ∧
      (Canon.setsOff (fun x => ends x) rim x).2 = (ofOrientedCode T).start x.swap := by
    rintro (x | q)
    exacts [⟨rfl, rfl⟩, ⟨rfl, Bool.not_not _⟩]
  have hout : ∀ y, D (comp y) (par y) ∉ Metric.ball !₂[c.1, c.2] r \ D.crossings := by
    rintro (q | ⟨x, p⟩) hy
    · obtain ⟨θ, -, h1⟩ := h.ends
      refine (Metric.mem_ball.1 hy.1).ne ((sq_eq_iff hr _).1 ?_)
      rw [(h1 q).2]
      have h2 := cos_sq_add_sin_sq (θ q)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, add_sub_cancel_left]
      linear_combination r ^ 2 * h2
    · refine hy.2 ?_
      have h1 : D (comp (Sum.inr ⟨x, 0⟩)) (par (Sum.inr ⟨x, 0⟩)) ∈ D.crossings :=
        (h.crossings.mapsTo (mem_univ x)).1
      have h2 := h.opposite x 0
      have h3 := h.opposite x 1
      fin_cases p
      · exact h1
      · exact (h.double x).1 ▸ h1
      · exact (congrArg₂ D h2.1 h2.2) ▸ h1
      · exact (congrArg₂ D h3.1 h3.2).trans (h.double x).1.symm ▸ h1
  refine ⟨point, ends, rim, fun l => range (L.toPeriodOne.curve (e.symm l).1), ?_, fun x => rfl,
    fun q => (Bool.not_not _).symm⟩
  constructor
  · refine ⟨hr, fun x c' r' h' => Canon.PictureHole.noConfusion h', fun x => ?_, fun x x' hx => ?_⟩
    · exact singleton_subset_iff.2
        ((mem_openRoundDisc_iff hr _).2 (h.crossings.mapsTo (mem_univ x)).2)
    · exact disjoint_singleton.2 fun h' => hx (h.crossings.injOn (mem_univ x) (mem_univ x')
        (coordPairL_injective h'))
  · intro x
    refine ⟨rfl, (comp (Sum.inr ⟨x, 1⟩), par (Sum.inr ⟨x, 1⟩) / (2 * π)),
      (comp (Sum.inr ⟨x, 0⟩), par (Sum.inr ⟨x, 0⟩) / (2 * π)), T.isPositive x, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · exact (hshadow' _ _).trans (congrArg coordPairL (h.double x).1.symm)
    · exact hshadow' _ _
    · have h1 := (hD.2 _ _ _ _ (h.double x).1.symm fun h' => (h.double x).2 h'.symm).1
        ((h.over x).1 rfl)
      rwa [← hcur, ← hcur] at h1
    · refine (hcross x).trans_ne (mul_ne_zero (by positivity) ?_)
      exact D.planeDet_deriv_ne_zero (h.double x).1.symm fun h' => (h.double x).2 h'.symm
    · have h1 : false = T.isPositive x ↔ _ := h.turn x
      have h2 := D.planeDet_deriv_ne_zero (h.double x).1 (h.double x).2
      refine Iff.trans ?_ (iff_of_eq (congrArg (0 < ·) (hcross x).symm))
      rw [mul_pos_iff_of_pos_left (by positivity), planeDet_swap, neg_pos, ← Bool.not_eq_false,
        eq_comm, h1, not_lt]
      exact ⟨fun h => lt_of_le_of_ne h h2, le_of_lt⟩
    · intro k t hk
      have h1 := coordPairL_injective ((hshadow k t).symm.trans hk)
      rcases D.sameParam_or_sameParam (h.double x).1 h1 (h.double x).2 with h2 | h2
      · exact Or.inr ((apply_eq_of_sameParam h2).trans (hcur _ _).symm)
      · exact Or.inl ((apply_eq_of_sameParam h2).trans (hcur _ _).symm)
    · intro p
      have h2 : comp (Sum.inr ⟨x, 2⟩) = comp (Sum.inr ⟨x, 0⟩) ∧
        par (Sum.inr ⟨x, 2⟩) = par (Sum.inr ⟨x, 0⟩) := h.opposite x 0
      have h3 : comp (Sum.inr ⟨x, 3⟩) = comp (Sum.inr ⟨x, 1⟩) ∧
        par (Sum.inr ⟨x, 3⟩) = par (Sum.inr ⟨x, 1⟩) := h.opposite x 1
      fin_cases p
      · exact Prod.ext (hcur _ _).symm rfl
      · exact Prod.ext (hcur _ _).symm rfl
      · exact Prod.ext ((congrArg₂ L h2.1 h2.2).trans (hcur _ _).symm) rfl
      · exact Prod.ext ((congrArg₂ L h3.1 h3.2).trans (hcur _ _).symm) rfl
  · refine ⟨fun q => ⟨comp (Sum.inl q), par (Sum.inl q) / (2 * π), hcur _ _, ?_⟩,
      fun k t ht => ?_, ?_⟩
    · have h1 := radialSpeed_eq hD c (comp (Sum.inl q)) (par (Sum.inl q) / (2 * π))
      rw [mul_div_cancel₀ _ two_pi_pos.ne'] at h1
      change L.toPeriodOne.radialSpeed c _ _ ≠ 0 ∧ ((!T.isInward q) = true ↔
        0 < L.toPeriodOne.radialSpeed c _ _)
      cases hq : T.isInward q
      · have h2 := h1 ▸ mul_pos two_pi_pos (h.leave q hq)
        exact ⟨h2.ne', iff_of_true rfl h2⟩
      · have h2 := h1 ▸ mul_neg_of_pos_of_neg two_pi_pos (h.enter q hq)
        exact ⟨h2.ne, iff_of_false (by decide) h2.not_gt⟩
    · have h1 := hshadow k t
      rw [h1] at ht
      obtain ⟨q, hq⟩ := h.boundary k (2 * π * t) ((sq_eq_iff hr _).1 ht)
      exact ⟨q, apply_eq_of_sameParam hq⟩
    · obtain ⟨θ, hθ, h1⟩ := h.ends
      refine ⟨θ, hθ, fun q q' => by linarith [(h1 q).1.1, (h1 q').1.2], fun q => ?_⟩
      have h2 := (hD.1 _ _).symm.trans (h1 q).2
      have h3 := congrArg coordPairL h2
      simpa [vertProj] using h3
  · intro k l t v hk hkl
    by_contra hne
    have h1 := (shadow_eq_shadow_iff hD).1 hkl
    exact ((hU k t).1 hk).2 (D.mem_crossings h1 fun h' => hne (apply_eq_of_sameParam h'))
  · intro x
    simp [T.edge_edge]
  · intro x
    rw [(hplace _).2, (hplace _).2]
    have h1 := pair_eq T x.swap
    rw [Sum.swap_swap] at h1
    exact (congrArg (ofOrientedCode T).start h1.symm).trans ((ofOrientedCode T).start_pair _)
  · intro x hx
    obtain ⟨δ, hδ, h1, h2⟩ := h.arc x.swap ((hplace x).2.symm.trans hx)
    have h3 := pair_eq T x.swap
    rw [Sum.swap_swap] at h3
    have h4 : par x.swap / (2 * π) + δ / (2 * π) = (par x.swap + δ) / (2 * π) := by ring
    refine ⟨comp x.swap, par x.swap / (2 * π), δ / (2 * π), by positivity, ?_, ?_, fun h' => ?_,
      fun h' => ?_, fun v hv => (hU _ _).2 ?_⟩
    · rw [(hplace x).1, hcur]
    · rw [(hplace _).1, h4, hcur, ← h3]
      exact (apply_eq_of_sameParam h1).symm
    · have h5 := (hU _ _).1 h'
      rw [mul_div_cancel₀ _ two_pi_pos.ne'] at h5
      exact hout _ h5
    · have h5 := (hU _ _).1 h'
      rw [h4, mul_div_cancel₀ _ two_pi_pos.ne', ← D.apply_eq_of_sameParam h1] at h5
      exact hout _ h5
    · have h5 := h2 (2 * π * v - par x.swap) ?_
      · rwa [add_sub_cancel] at h5
      · rw [h4] at hv
        have h6 := (div_lt_iff₀' two_pi_pos).1 hv.1
        have h7 := (lt_div_iff₀' two_pi_pos).1 hv.2
        exact ⟨by linarith, by linarith⟩
  · exact fun l l' h' => e.symm.injective (Subtype.ext (injective_range_curve L h'))
  · ext X
    constructor
    · rintro ⟨l, rfl⟩
      exact ⟨(e.symm l).1, rfl, fun t => (hU _ t).2 ((e.symm l).2 _)⟩
    · rintro ⟨k, rfl, hk⟩
      refine ⟨e ⟨k, fun t => ?_⟩, ?_⟩
      · have h1 := (hU k (t / (2 * π))).1 (hk _)
        rwa [mul_div_cancel₀ t two_pi_pos.ne'] at h1
      · simp

/-- **The tangles agree.**  A code is the tangle over a disc of a link with a plane diagram exactly
when its record is, from some angle on, the part of the plane diagram in this disc. -/
theorem isTangleIn_iff (hD : D.IsProjectionOf L) :
    (∃ point ends rim circle, L.toPeriodOne.IsTangleIn c r T point ends rim circle) ↔
      ∃ b, (ofOrientedCode T).IsPartOf D !₂[c.1, c.2] r b :=
  ⟨fun ⟨_, _, _, _, h⟩ => exists_isPartOf hD h, fun ⟨_, h⟩ => exists_isTangleIn hD h⟩

end Published3.Links.TangleInDiagram
