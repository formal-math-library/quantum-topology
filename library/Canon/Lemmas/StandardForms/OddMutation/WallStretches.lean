/-
The stretches of a diagram between crossings and the wall of a turned pair.
-/
import Canon.Lemmas.Diagram.MarkedReach
import Canon.Lemmas.Khovanov.Mutation.TurnedPairReach

/-!
# Stretches between events

An event on a component of the first link of a turned pair is a crossing of the projection or a
meeting with the wall.  The points of a marked code are its darts and, for each of the four points
on the wall, one point for each side.  A stretch runs between two events with none between, and
every point begins exactly one stretch.  Nothing is asked about crossings between meetings with
the wall.

* `StandardForms.OddMutation.Starts`, `StandardForms.OddMutation.Stretch`: the points at the ends of a stretch.
* `StandardForms.OddMutation.existsUnique_stretch`: each point begins one stretch.
* `StandardForms.OddMutation.stretch_ne`, `StandardForms.OddMutation.Stretch.side_eq`: it ends at another point on
  the same side.
-/

open Set Filter Diagram
open scoped Manifold Topology

noncomputable section

namespace StandardForms.OddMutation

variable {n : ℕ}

/-- The points of a code cut at the wall: its darts and two points at each of the four points. -/
abbrev Node (P : PD) : Type := P.Dart ⊕ (ZMod 4 × Bool)

/-- The side of a parameter of a link: whether it is inside the cylinder. -/
def sideAt (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (t : ℝ) : Bool :=
  decide (‖vertProj (L i t)‖ < 1)

/-- The parameter is that of a crossing or of a meeting with the wall. -/
def IsEvent (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (D : PlaneDiagram n) (i : Fin n) (t : ℝ) : Prop :=
  D i t ∈ D.crossings ∨ ‖vertProj (L i t)‖ = 1

/-- The node begins the stretch from `a` to `b`: a dart sits at `a` and points to `b`, a point of
the wall is at `a` with the stretch on its side. -/
def Starts (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {P : PD} (o : P.Orientation) (comp : P.Dart → Fin n) (par : P.Dart → ℝ) (x : Node P)
    (i : Fin n) (a b : ℝ) : Prop :=
  Sum.elim (fun d => SameParam (comp d) i (par d) a ∧ (o.out d = true ↔ a < b))
    (fun w => L i a = Knot.wallPoint w.1 ∧ ∀ t ∈ uIoo a b, sideAt L i t = w.2) x

/-- The two nodes are the ends of one stretch without events inside. -/
def Stretch (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {P : PD} (o : P.Orientation) (D : PlaneDiagram n) (comp : P.Dart → Fin n)
    (par : P.Dart → ℝ) (x y : Node P) : Prop :=
  ∃ i a b, a ≠ b ∧ Starts L o comp par x i a b ∧ Starts L o comp par y i b a ∧
    ∀ t ∈ uIoo a b, ¬ IsEvent L D i t

/-- The side of a node. -/
def nodeSide (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {P : PD} (comp : P.Dart → Fin n) (par : P.Dart → ℝ) (x : Node P) : Bool :=
  Sum.elim (fun d => sideAt L (comp d) (par d)) Prod.snd x

section

variable {n' : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
  (hM : Knot.TurnedPair L L') {D : PlaneDiagram n}
  {P : PD} {o : P.Orientation} {comp : P.Dart → Fin n} {par : P.Dart → ℝ}
  (hD : D.IsProjectionOf L) (h : P.IsMarking o D comp par)

/-- Either end of a stretch is the beginning of the stretch backwards. -/
theorem Stretch.symm {x y : Node P} (hs : Stretch L o D comp par x y) :
    Stretch L o D comp par y x := by
  obtain ⟨i, a, b, hne, hx, hy, hf⟩ := hs
  exact ⟨i, b, a, hne.symm, hy, hx, uIoo_comm a b ▸ hf⟩

/-- Shifting both parameters by one amount moves an unordered open interval. -/
theorem sub_mem_uIoo {a b u t : ℝ} (ht : t ∈ uIoo (a + u) (b + u)) : t - u ∈ uIoo a b := by
  simp only [uIoo, mem_Ioo, min_lt_iff, lt_max_iff] at ht ⊢
  constructor
  · rcases ht.1 with h | h
    exacts [Or.inl (by linarith), Or.inr (by linarith)]
  · rcases ht.2 with h | h
    exacts [Or.inl (by linarith), Or.inr (by linarith)]

/-- The beginning of a stretch may be moved to any parameters of the same point. -/
theorem Starts.of_sameParam {x : Node P} {i j : Fin n} {a b u : ℝ}
    (hx : Starts L o comp par x i a b) (hu : SameParam i j a (a + u)) :
    Starts L o comp par x j (a + u) (b + u) := by
  obtain ⟨rfl, m, hm⟩ := hu
  have hshift : ∀ t, SameParam i i t (t + u) := fun t => ⟨rfl, m, by linarith⟩
  rcases x with d | ⟨k, σ⟩
  · exact ⟨hx.1.trans (hshift a), hx.2.trans (by simp)⟩
  · refine ⟨(PlaneDiagram.link_apply_eq_of_sameParam L (hshift a)).symm.trans hx.1,
      fun t ht => ?_⟩
    have := hx.2 _ (sub_mem_uIoo ht)
    have e := PlaneDiagram.link_apply_eq_of_sameParam L (hshift (t - u))
    rw [sub_add_cancel] at e
    simp only [sideAt, e] at this
    exact this

include h in
/-- The beginning of a stretch is an event. -/
theorem Starts.isEvent {x : Node P} {i : Fin n} {a b : ℝ} (hx : Starts L o comp par x i a b) :
    IsEvent L D i a := by
  rcases x with d | ⟨k, σ⟩
  · exact Or.inl (D.apply_eq_of_sameParam hx.1 ▸ h.mem_crossings d)
  · exact Or.inr (by rw [hx.1, Knot.norm_vertProj_wallPoint])

include hM hD h in
/-- Near every parameter, apart from itself, there is no event. -/
theorem eventually_not_isEvent (i : Fin n) (a : ℝ) :
    ∀ᶠ t in 𝓝[≠] a, ¬ IsEvent L D i t := by
  have hcont : Continuous fun t => vertProj (L i t) :=
    vertProjL.continuous.comp (L.contDiff i).continuous
  have hDd : Differentiable ℝ (D i) := by
    have : D i = fun t => vertProj (L i t) := funext fun t => hD.1 i t
    rw [this]
    exact vertProjL.differentiable.comp ((L.contDiff i).differentiable (by simp))
  have hfin : D.crossings.Finite := h.bijOn.image_eq ▸ finite_univ.image _
  have hc : ∀ᶠ t in 𝓝[≠] a, ∀ y ∈ D.crossings, D i t ≠ y := by
    refine hfin.eventually_all.2 fun y _ => ?_
    rcases eq_or_ne (D i a) y with rfl | hne
    · exact (hDd a).hasDerivAt.eventually_ne (D.deriv_ne_zero i a)
    · exact (hDd a).continuousAt.continuousWithinAt.eventually_ne hne
  have hn : ∀ᶠ t in 𝓝[≠] a, ‖vertProj (L i t)‖ ≠ 1 := by
    rcases eq_or_ne ‖vertProj (L i a)‖ 1 with h1 | h1
    · obtain ⟨k, hk⟩ := Knot.exists_eq_wallPoint_of_norm_eq_one hM.width_pos.le hM.mem_wall h1
      obtain ⟨c, -, -, hev⟩ := Knot.exists_radial_crossing hM.width_pos hM.mem_wall hk
      filter_upwards [hev] with t ht h0
      simp [h0] at ht
    · exact hcont.norm.continuousAt.continuousWithinAt.eventually_ne h1
  filter_upwards [hc, hn] with t ht ht'
  exact fun hE => hE.elim (fun hh => ht _ hh rfl) ht'

include hM hD h in
/-- A bounded interval has finitely many events. -/
theorem finite_isEvent (i : Fin n) (a b : ℝ) : {t ∈ Icc a b | IsEvent L D i t}.Finite := by
  refine Set.not_infinite.1 fun hinf => ?_
  obtain ⟨c, -, hc⟩ := hinf.exists_accPt_of_subset_isCompact isCompact_Icc fun t ht => ht.1
  rw [accPt_iff_frequently_nhdsNE] at hc
  exact hc ((eventually_not_isEvent hM hD h i c).mono fun t ht hh => ht hh.2)

include hM hD in
/-- An event is not both a crossing and a meeting with the wall. -/
theorem notMem_crossings {i : Fin n} {t : ℝ} (h1 : ‖vertProj (L i t)‖ = 1) :
    D i t ∉ D.crossings := fun hc =>
  hM.norm_ne_one_of_mem_crossings hD hc (by rw [hD.1, h1])

/-- The side does not change on a stretch that misses the wall. -/
theorem sideAt_eq {i : Fin n} {a b t u : ℝ}
    (hf : ∀ x ∈ uIoo a b, ‖vertProj (L i x)‖ ≠ 1) (ht : t ∈ uIcc a b) (hu : u ∈ uIoo a b)
    (hne : ‖vertProj (L i t)‖ ≠ 1) : sideAt L i t = sideAt L i u :=
  Knot.decide_norm_eq_of_mem_Icc (L := L) hf ht hu hne

/-- A point strictly between two different numbers. -/
theorem exists_mem_uIoo {a b : ℝ} (hne : a ≠ b) : ∃ t, t ∈ uIoo a b :=
  exists_between (min_lt_max.2 hne)

include hM hD h in
/-- A stretch is on the side of the node that begins it. -/
theorem Starts.sideAt_eq_nodeSide {x : Node P} {i : Fin n} {a b : ℝ}
    (hx : Starts L o comp par x i a b) (hf : ∀ t ∈ uIoo a b, ¬ IsEvent L D i t) {t : ℝ}
    (ht : t ∈ uIoo a b) : sideAt L i t = nodeSide L comp par x := by
  rcases x with d | ⟨k, σ⟩
  · have e := PlaneDiagram.link_apply_eq_of_sameParam L hx.1
    show _ = sideAt L (comp d) (par d)
    rw [sideAt_eq (fun x hx h1 => hf x hx (Or.inr h1)) left_mem_uIcc ht ?_ |>.symm]
    · simp only [sideAt, e]
    · rw [← hD.1]
      exact hM.norm_ne_one_of_mem_crossings hD (D.apply_eq_of_sameParam hx.1 ▸ h.mem_crossings d)
  · exact hx.2 t ht

include hM hD h in
/-- The two ends of a stretch are on one side. -/
theorem Stretch.side_eq {x y : Node P} (hs : Stretch L o D comp par x y) :
    nodeSide L comp par x = nodeSide L comp par y := by
  obtain ⟨i, a, b, hne, hx, hy, hf⟩ := hs
  obtain ⟨t, ht⟩ := exists_mem_uIoo hne
  rw [← Starts.sideAt_eq_nodeSide hM hD h hx hf ht,
    ← Starts.sideAt_eq_nodeSide hM hD h hy (uIoo_comm a b ▸ hf) (uIoo_comm a b ▸ ht)]

include hM hD h in
/-- A stretch between events has a node at either end, and only one. -/
theorem existsUnique_starts {i : Fin n} {a b : ℝ} (hne : a ≠ b) (ha : IsEvent L D i a)
    (hf : ∀ t ∈ uIoo a b, ‖vertProj (L i t)‖ ≠ 1) : ∃! x, Starts L o comp par x i a b := by
  obtain ⟨t₀, ht₀⟩ := exists_mem_uIoo hne
  rcases ha with hc | hw
  · obtain ⟨d, ⟨hd, hdo⟩, huniq⟩ := h.existsUnique_dart hc (decide (a < b))
    refine ⟨Sum.inl d, ⟨hd, by simp [hdo]⟩, ?_⟩
    rintro (e | ⟨k, σ⟩) he
    · exact congrArg Sum.inl (huniq e ⟨he.1, Bool.eq_iff_iff.2 (he.2.trans decide_eq_true_iff.symm)⟩)
    · exact absurd hc (notMem_crossings hM hD (by rw [he.1, Knot.norm_vertProj_wallPoint]))
  · obtain ⟨k, hk⟩ := Knot.exists_eq_wallPoint_of_norm_eq_one hM.width_pos.le hM.mem_wall hw
    refine ⟨Sum.inr (k, sideAt L i t₀), ⟨hk, fun t ht =>
      sideAt_eq hf (Ioo_subset_Icc_self ht) ht₀ (hf t ht)⟩, ?_⟩
    rintro (e | ⟨l, σ⟩) he
    · exact absurd (D.apply_eq_of_sameParam he.1 ▸ h.mem_crossings e)
        (notMem_crossings hM hD hw)
    · exact congrArg Sum.inr (Prod.ext (Knot.injective_vertProj_wallPoint
        (congrArg vertProj (he.1.symm.trans hk))) (he.2 t₀ ht₀).symm)

include hM in
/-- At a point of the wall the side to the right is given by the passage through the wall, and
the side to the left is the other. -/
theorem exists_wall_direction {i : Fin n} {a : ℝ} {k : ZMod 4}
    (hk : L i a = Knot.wallPoint k) :
    ∃ s : Bool, ∀ b, b ≠ a → (∀ t ∈ uIoo a b, ‖vertProj (L i t)‖ ≠ 1) →
      ∀ t ∈ uIoo a b, sideAt L i t = if a < b then s else !s := by
  obtain ⟨c, hc, -, hev⟩ := Knot.exists_radial_crossing hM.width_pos hM.mem_wall hk
  refine ⟨decide (c < 0), fun b hb hf t ht => ?_⟩
  rcases hb.lt_or_gt with hba | hab
  · obtain ⟨w, hw, hwI⟩ := ((hev.filter_mono (nhdsLT_le_nhdsNE a)).and
      (Ioo_mem_nhdsLT hba)).exists
    have hw' : w ∈ uIoo a b := uIoo_of_gt hba ▸ hwI
    rw [sideAt_eq hf (Ioo_subset_Icc_self ht) hw' (hf t ht), if_neg hba.asymm, sideAt,
      ← decide_not, decide_eq_decide, not_lt]
    have hneg : c * (‖vertProj (L i w)‖ - 1) < 0 :=
      neg_of_mul_pos_left (by rwa [mul_right_comm] at hw) (sub_neg.2 hwI.2).le
    rcases mul_neg_iff.1 hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> intro <;> linarith
  · obtain ⟨w, hw, hwI⟩ := ((hev.filter_mono (nhdsGT_le_nhdsNE a)).and
      (Ioo_mem_nhdsGT hab)).exists
    have hw' : w ∈ uIoo a b := uIoo_of_lt hab ▸ hwI
    rw [sideAt_eq hf (Ioo_subset_Icc_self ht) hw' (hf t ht), if_pos hab, sideAt,
      decide_eq_decide]
    have hpos : 0 < c * (‖vertProj (L i w)‖ - 1) :=
      pos_of_mul_pos_left (by rwa [mul_right_comm] at hw) (sub_pos.2 hwI.1).le
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      constructor <;> intro <;> linarith

include hM in
/-- Two stretches begun by one node at one parameter run the same way. -/
theorem starts_direction {x : Node P} {i : Fin n} {a b b' : ℝ} (hb : b ≠ a) (hb' : b' ≠ a)
    (hx : Starts L o comp par x i a b) (hx' : Starts L o comp par x i a b')
    (hf : ∀ t ∈ uIoo a b, ‖vertProj (L i t)‖ ≠ 1)
    (hf' : ∀ t ∈ uIoo a b', ‖vertProj (L i t)‖ ≠ 1) : a < b ↔ a < b' := by
  rcases x with d | ⟨k, σ⟩
  · exact hx.2.symm.trans hx'.2
  · obtain ⟨s, hs⟩ := exists_wall_direction hM hx.1
    obtain ⟨t, ht⟩ := exists_mem_uIoo hb.symm
    obtain ⟨t', ht'⟩ := exists_mem_uIoo hb'.symm
    have e := hs b hb hf t ht
    have e' := hs b' hb' hf' t' ht'
    rw [hx.2 t ht] at e
    rw [hx'.2 t' ht', e] at e'
    by_cases h1 : a < b <;> by_cases h2 : a < b' <;> simp [h1, h2] at e' ⊢

include hM in
/-- Every node has a parameter and a direction in which it begins stretches. -/
theorem exists_position (x : Node P) : ∃ i a, ∃ r : Bool, ∀ b, b ≠ a → (a < b ↔ r = true) →
    (∀ t ∈ uIoo a b, ‖vertProj (L i t)‖ ≠ 1) → Starts L o comp par x i a b := by
  rcases x with d | ⟨k, σ⟩
  · exact ⟨comp d, par d, o.out d, fun b _ hr _ => ⟨SameParam.refl _ _, hr.symm⟩⟩
  · obtain ⟨i, a, hk⟩ := Knot.exists_apply_eq_wallPoint hM.width_pos.le hM.mem_wall k
    obtain ⟨s, hs⟩ := exists_wall_direction hM hk
    refine ⟨i, a, s == σ, fun b hb hr hf => ⟨hk, fun t ht => ?_⟩⟩
    rw [hs b hb hf t ht]
    revert hr
    cases s <;> cases σ <;> by_cases hab : a < b <;> simp [hab]

include hM hD h in
/-- **The stretches.**  Every node begins exactly one stretch. -/
theorem existsUnique_stretch (x : Node P) : ∃! y, Stretch L o D comp par x y := by
  obtain ⟨i, a, r, hpos⟩ := exists_position hM x
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  -- a first event in the direction `r`
  obtain ⟨b₀, hb₀, hb₀r⟩ : ∃ b₀, |b₀ - a| = 2 * Real.pi ∧ (a < b₀ ↔ r = true) := by
    cases r
    · exact ⟨a - 2 * Real.pi, by simp [abs_of_pos hpi],
        by simp [Real.pi_pos.le]⟩
    · exact ⟨a + 2 * Real.pi, by simp [abs_of_pos hpi],
        by simp [Real.pi_pos]⟩
  have hb₀a : b₀ ≠ a := fun he => by simp [he] at hb₀
  -- the node sits at an event
  obtain ⟨δ, hδ, hδf⟩ : ∃ δ > 0, ∀ t, t ≠ a → |t - a| < δ → ¬ IsEvent L D i t := by
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (eventually_not_isEvent hM hD h i a)
    exact ⟨δ, hδ, fun t ht htd => hsub ⟨by rwa [Metric.mem_ball, Real.dist_eq], ht⟩⟩
  have ha : IsEvent L D i a := by
    set b := if r then a + δ / 2 else a - δ / 2 with hb
    have hba : b ≠ a ∧ (a < b ↔ r = true) := by
      cases r <;> simp [hb, hδ.ne', hδ, (half_pos hδ).le]
    refine Starts.isEvent h (hpos b hba.1 hba.2 fun t ht h1 => hδf t ?_ ?_ (Or.inr h1))
    · rintro rfl
      rcases le_total t b with h' | h' <;> simp [uIoo, h'] at ht
    · rw [abs_lt]
      cases r <;> simp [hb, uIoo] at ht <;> constructor <;> rcases ht with ⟨h2, h3⟩ <;>
        first | linarith | (rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> linarith)
  have hb₀e : IsEvent L D i b₀ := by
    have hsp : SameParam i i a b₀ := by
      rcases abs_choice (b₀ - a) with hh | hh
      · exact ⟨rfl, -1, by push_cast; linarith [hb₀]⟩
      · exact ⟨rfl, 1, by push_cast; linarith [hb₀]⟩
    rcases ha with hc | hw
    · exact Or.inl (D.apply_eq_of_sameParam hsp ▸ hc)
    · exact Or.inr (by rw [← PlaneDiagram.link_apply_eq_of_sameParam L hsp, hw])
  set S := {t ∈ Icc (a - 2 * Real.pi) (a + 2 * Real.pi) | IsEvent L D i t ∧ t ≠ a ∧
    (a < t ↔ r = true)} with hS
  have hSfin : S.Finite :=
    (finite_isEvent hM hD h i (a - 2 * Real.pi) (a + 2 * Real.pi)).subset fun t ht =>
      ⟨ht.1, ht.2.1⟩
  have hSb₀ : b₀ ∈ S := by
    refine ⟨?_, hb₀e, hb₀a, hb₀r⟩
    have := abs_le.1 hb₀.le
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  obtain ⟨b, ⟨hbI, hbe, hba, hbr⟩, hmin⟩ :=
    hSfin.exists_minimalFor (fun t => |t - a|) S ⟨b₀, hSb₀⟩
  have hclean : ∀ t ∈ uIoo a b, ¬ IsEvent L D i t := by
    intro t ht hte
    have hside : t ≠ a ∧ (a < t ↔ a < b) ∧ |t - a| < |b - a| := by
      rcases hba.lt_or_gt with hh | hh
      · rw [uIoo_of_gt hh] at ht
        refine ⟨ht.2.ne, iff_of_false ht.2.asymm hh.asymm, ?_⟩
        rw [abs_of_neg (sub_neg.2 ht.2), abs_of_neg (sub_neg.2 hh)]
        linarith [ht.1]
      · rw [uIoo_of_lt hh] at ht
        refine ⟨ht.1.ne', iff_of_true ht.1 hh, ?_⟩
        rw [abs_of_pos (sub_pos.2 ht.1), abs_of_pos (sub_pos.2 hh)]
        linarith [ht.2]
    have htS : t ∈ S := by
      refine ⟨?_, hte, hside.1, hside.2.1.trans hbr⟩
      rcases hba.lt_or_gt with hh | hh
      · rw [uIoo_of_gt hh] at ht
        exact ⟨hbI.1.trans ht.1.le, by linarith [ht.2]⟩
      · rw [uIoo_of_lt hh] at ht
        exact ⟨by linarith [ht.1], ht.2.le.trans hbI.2⟩
    exact (hmin htS hside.2.2.le).not_gt hside.2.2
  have hwall : ∀ t ∈ uIoo a b, ‖vertProj (L i t)‖ ≠ 1 := fun t ht h1 =>
    hclean t ht (Or.inr h1)
  have hxb := hpos b hba hbr hwall
  obtain ⟨y, hy, hyu⟩ := existsUnique_starts hM hD h (o := o) (comp := comp) (par := par) hba hbe
    (uIoo_comm a b ▸ hwall)
  refine ⟨y, ⟨i, a, b, hba.symm, hxb, hy, hclean⟩, ?_⟩
  rintro y' ⟨i', a', b', hne', hx', hy', hf'⟩
  -- move the second stretch to the parameter `a`
  have hsp : SameParam i' i a' a := by
    rcases x with d | ⟨k, σ⟩
    · exact hx'.1.symm.trans hxb.1
    · exact L.injective (hx'.1.trans hxb.1.symm)
  obtain ⟨rfl, m, hm⟩ := hsp
  have hshift : ∀ t, SameParam i' i' t (t + (a - a')) := fun t => ⟨rfl, m, by linarith⟩
  have hx'' := hx'.of_sameParam (u := a - a') (hshift a')
  have hy'' := hy'.of_sameParam (u := a - a') (hshift b')
  rw [add_sub_cancel] at hx'' hy''
  have hf'' : ∀ t ∈ uIoo a (b' + (a - a')), ¬ IsEvent L D i' t := fun t ht hte => by
    refine hf' (t - (a - a')) (sub_mem_uIoo (by rwa [add_sub_cancel])) ?_
    have e1 := PlaneDiagram.link_apply_eq_of_sameParam L (hshift (t - (a - a')))
    have e2 := D.apply_eq_of_sameParam (hshift (t - (a - a')))
    rw [sub_add_cancel] at e1 e2
    exact hte.imp (fun hh => e2 ▸ hh) (fun hh => by rw [e1, hh])
  set b'' := b' + (a - a') with hb''
  have hb''a : b'' ≠ a := fun he => hne' (by linarith)
  have hdir := starts_direction hM hba hb''a hxb hx'' hwall
    fun t ht h1 => hf'' t ht (Or.inr h1)
  have hb''e : IsEvent L D i' b'' := Starts.isEvent h hy''
  have heq : b'' = b := by
    by_contra hne2
    rcases hba.lt_or_gt with hh | hh
    · have hh' : b'' < a :=
        lt_of_le_of_ne (not_lt.1 fun h2 => hh.asymm (hdir.2 h2)) hb''a
      rcases lt_or_gt_of_ne hne2 with h3 | h3
      · exact hf'' b (uIoo_of_gt hh' ▸ ⟨h3, hh⟩) hbe
      · exact hclean b'' (uIoo_of_gt hh ▸ ⟨h3, hh'⟩) hb''e
    · have hh' : a < b'' := hdir.1 hh
      rcases lt_or_gt_of_ne hne2 with h3 | h3
      · exact hclean b'' (uIoo_of_lt hh ▸ ⟨hh', h3⟩) hb''e
      · exact hf'' b (uIoo_of_lt hh' ▸ ⟨hh, h3⟩) hbe
  rw [heq] at hy''
  exact hyu _ hy''

include hM in
/-- A stretch ends at another node. -/
theorem stretch_ne {x y : Node P} (hs : Stretch L o D comp par x y) : x ≠ y := by
  rintro rfl
  obtain ⟨i, a, b, hne, hx, hy, hf⟩ := hs
  obtain ⟨-, m, hm⟩ : SameParam i i b a := by
    rcases x with d | ⟨k, σ⟩
    · exact hy.1.symm.trans hx.1
    · exact L.injective (hy.1.trans hx.1.symm)
  have hshift : ∀ t, SameParam i i t (t + (a - b)) := fun t => ⟨rfl, m, by linarith⟩
  have hy' := hy.of_sameParam (u := a - b) (hshift b)
  rw [add_sub_cancel] at hy'
  have hf' : ∀ t ∈ uIoo a (a + (a - b)), ‖vertProj (L i t)‖ ≠ 1 := fun t ht h1 => by
    refine hf (t - (a - b)) (uIoo_comm b a ▸ sub_mem_uIoo (by rwa [add_sub_cancel])) (Or.inr ?_)
    have e := PlaneDiagram.link_apply_eq_of_sameParam L (hshift (t - (a - b)))
    rw [sub_add_cancel] at e
    rw [e, h1]
  have := starts_direction hM hne.symm (fun he => hne (by linarith)) hx hy'
    (fun t ht h1 => hf t ht (Or.inr h1)) hf'
  rcases hne.lt_or_gt with hab | hab
  · linarith [this.1 hab]
  · exact hab.asymm (this.2 (by linarith))

end

end StandardForms.OddMutation
