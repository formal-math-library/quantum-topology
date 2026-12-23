/-
The circles of a state from the stretches between crossings and the wall.
-/
import Canon.Diagram.Circle
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.Dart
import Canon.Lemmas.StandardForms.OddMutation.TurnedClasses
import Canon.Lemmas.StandardForms.OddMutation.WallStretches

/-!
# Circles of a state cut at the wall

The stretches and the smoothings of a state are cut curves with eight markers at the wall.  Glued
again at the same points they are the circles of the state, when every component has a crossing.

* `StandardForms.OddMutation.markers`: the cut curves.
* `StandardForms.OddMutation.card_circle_eq`: their glued classes are the circles of the state.
-/

open Set Filter Diagram
open scoped Manifold Topology

noncomputable section

namespace StandardForms.OddMutation

variable {n n' : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
  (hM : Knot.TurnedPair L L') {D : PlaneDiagram n}
  {P : PD} {o : P.Orientation} {comp : P.Dart → Fin n} {par : P.Dart → ℝ}
  (hD : D.IsProjectionOf L) (h : P.IsMarking o D comp par)

include hM hD h in
/-- The other end of the stretch of a node. -/
def arc (x : Node P) : Node P :=
  (existsUnique_stretch hM hD h x).choose

include hM hD h in
/-- It is the other end. -/
theorem stretch_arc (x : Node P) : Stretch L o D comp par x (arc hM hD h x) :=
  (existsUnique_stretch hM hD h x).choose_spec.1

include hM hD h in
/-- A stretch from a node ends at its other end. -/
theorem Stretch.eq_arc {x y : Node P} (hs : Stretch L o D comp par x y) : y = arc hM hD h x :=
  (existsUnique_stretch hM hD h x).choose_spec.2 y hs

/-- The smoothing of a state, extended to the points of the wall. -/
def bend (s : P.State) : Node P → Node P := Sum.map (P.smooth s) id

include hM hD h in
/-- The cut curves of a state. -/
def markers (s : P.State) : Markers (Node P) where
  arc := arc hM hD h
  bend := bend s
  side := nodeSide L comp par
  mark k t := Sum.inr (k, t)
  arc_arc x := ((stretch_arc hM hD h x).symm.eq_arc hM hD h).symm
  arc_ne x := (stretch_ne hM (stretch_arc hM hD h x)).symm
  bend_bend x := by
    rcases x with d | w
    exacts [congrArg Sum.inl (P.smooth_involutive s d), rfl]
  bend_mark _ _ := rfl
  exists_of_bend_eq x hx := by
    rcases x with d | ⟨k, t⟩
    exacts [absurd (Sum.inl_injective hx) (P.smooth_ne s d), ⟨k, t, rfl⟩]
  side_arc x := ((stretch_arc hM hD h x).side_eq hM hD h).symm
  side_bend x := by
    rcases x with d | w
    · show sideAt L (comp _) (par _) = sideAt L (comp d) (par d)
      simp only [sideAt, Knot.TurnedPair.norm_eq_of_fst_eq hD h (P.smooth_fst s d)]
    · rfl
  side_mark _ _ := rfl
  mark_injective t k l hkl := congrArg Prod.fst (Sum.inr_injective hkl)

/-- The node lies on the circle: a dart on its own, a point of the wall on that of a dart that
reaches it. -/
def OnCircle (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (o : P.Orientation) (D : PlaneDiagram n) (comp : P.Dart → Fin n) (par : P.Dart → ℝ)
    (s : P.State) (x : Node P) (C : P.Circle s) : Prop :=
  Sum.elim (fun d => P.dartCircle s d = C) (fun w => ∃ e i a' a, L i a = Knot.wallPoint w.1 ∧
    P.Reaches o D comp par e i a' a ∧ P.dartCircle s e = C) x

include hM hD h in
/-- A node lies on one circle. -/
theorem existsUnique_onCircle (hcomp : ∀ i, ∃ t, D i t ∈ D.crossings) (s : P.State) (x : Node P) :
    ∃! C, OnCircle L o D comp par s x C := by
  rcases x with d | ⟨k, σ⟩
  · exact ⟨_, rfl, fun C hC => hC.symm⟩
  obtain ⟨i, a, hk⟩ := Knot.exists_apply_eq_wallPoint hM.width_pos.le hM.mem_wall k
  have hn : D i a ∉ D.crossings :=
    notMem_crossings hM hD (by rw [hk, Knot.norm_vertProj_wallPoint])
  obtain ⟨d, a₀, b₀, ha₀, hb₀, hdo, hd, hd', hfree⟩ := h.exists_free_Ioo hn (hcomp i)
  have r₀ : P.Reaches o D comp par d i a₀ a := ⟨hd, ha₀.ne, iff_of_true hdo ha₀,
    uIoo_of_lt ha₀ ▸ fun t ht => hfree t ⟨ht.1, ht.2.trans hb₀⟩⟩
  refine ⟨_, ⟨d, i, a₀, a, hk, r₀, rfl⟩, ?_⟩
  rintro C ⟨e, j, c', c, hc, hr, rfl⟩
  have h2 := hr.of_sameParam (show SameParam j i c a from L.injective (hc.trans hk.symm))
  rcases h2.2.1.lt_or_gt with hh | hh
  · rw [h.eq_of_reaches_alike h2 r₀ (iff_of_true hh ha₀)]
  · rw [← h.edge_eq_of_reaches_opposite r₀ h2 (iff_of_true ha₀ hh) hn, P.dartCircle_edge]

include hM hD h in
/-- The circle of a node. -/
def circleAt (hcomp : ∀ i, ∃ t, D i t ∈ D.crossings) (s : P.State) (x : Node P) : P.Circle s :=
  (existsUnique_onCircle hM hD h hcomp s x).choose

include hM hD h in
/-- It is the circle of any dart that reaches the node. -/
theorem circleAt_eq (hcomp : ∀ i, ∃ t, D i t ∈ D.crossings) (s : P.State) {x : Node P}
    {C : P.Circle s} (hC : OnCircle L o D comp par s x C) : circleAt hM hD h hcomp s x = C :=
  ((existsUnique_onCircle hM hD h hcomp s x).choose_spec.2 C hC).symm

include hM hD h in
/-- The two ends of a stretch lie on one circle. -/
theorem circleAt_stretch (hcomp : ∀ i, ∃ t, D i t ∈ D.crossings) (s : P.State) {x y : Node P}
    (hs : Stretch L o D comp par x y) :
    circleAt hM hD h hcomp s x = circleAt hM hD h hcomp s y := by
  obtain ⟨i, a, b, hne, hx, hy, hf⟩ := hs
  have hfree : ∀ t ∈ uIoo a b, D i t ∉ D.crossings := fun t ht hc => hf t ht (Or.inl hc)
  rcases x with d | ⟨k, σ⟩ <;> rcases y with e | ⟨l, τ⟩
  · have he := h.edge_eq_of_reaches (e := d) (e' := e) ⟨hx.1, hne, hx.2, hfree⟩
      ⟨hy.1, hne.symm, hy.2, uIoo_comm a b ▸ hfree⟩
    rw [circleAt_eq hM hD h hcomp s (x := Sum.inl d) rfl,
      circleAt_eq hM hD h hcomp s (x := Sum.inl e) rfl, ← he, P.dartCircle_edge]
  · rw [circleAt_eq hM hD h hcomp s (x := Sum.inl d) rfl,
      circleAt_eq hM hD h hcomp s (x := Sum.inr (l, τ))
        ⟨d, i, a, b, hy.1, ⟨hx.1, hne, hx.2, hfree⟩, rfl⟩]
  · rw [circleAt_eq hM hD h hcomp s (x := Sum.inl e) rfl,
      circleAt_eq hM hD h hcomp s (x := Sum.inr (k, σ))
        ⟨e, i, b, a, hx.1, ⟨hy.1, hne.symm, hy.2, uIoo_comm a b ▸ hfree⟩, rfl⟩]
  · have hna : D i a ∉ D.crossings :=
      notMem_crossings hM hD (by rw [hx.1, Knot.norm_vertProj_wallPoint])
    have hnb : D i b ∉ D.crossings :=
      notMem_crossings hM hD (by rw [hy.1, Knot.norm_vertProj_wallPoint])
    obtain ⟨d, a₀, b₀, ha₀, hb₀, hdo, hd, hd', hf₀⟩ := h.exists_free_Ioo hna (hcomp i)
    have ha₀c : D i a₀ ∈ D.crossings := D.apply_eq_of_sameParam hd ▸ h.mem_crossings d
    have hb₀c : D i b₀ ∈ D.crossings := D.apply_eq_of_sameParam hd' ▸ h.mem_crossings _
    have hb : a₀ < b ∧ b < b₀ := by
      constructor
      · rcases lt_trichotomy a₀ b with hh | hh | hh
        · exact hh
        · exact absurd (hh ▸ ha₀c) hnb
        · exact absurd ha₀c (hfree a₀ (uIoo_of_gt (hh.trans ha₀) ▸ ⟨hh, ha₀⟩))
      · rcases lt_trichotomy b b₀ with hh | hh | hh
        · exact hh
        · exact absurd (hh ▸ hb₀c) hnb
        · exact absurd hb₀c (hfree b₀ (uIoo_of_lt (hb₀.trans hh) ▸ ⟨hb₀, hh⟩))
    have reach : ∀ c, a₀ < c → c < b₀ → P.Reaches o D comp par d i a₀ c := fun c h1 h2 =>
      ⟨hd, h1.ne, iff_of_true hdo h1,
        uIoo_of_lt h1 ▸ fun t ht => hf₀ t ⟨ht.1, ht.2.trans h2⟩⟩
    rw [circleAt_eq hM hD h hcomp s (x := Sum.inr (k, σ))
        ⟨d, i, a₀, a, hx.1, reach a ha₀ hb₀, rfl⟩,
      circleAt_eq hM hD h hcomp s (x := Sum.inr (l, τ))
        ⟨d, i, a₀, b, hy.1, reach b hb.1 hb.2, rfl⟩]

/-- The node sits at the parameter `a`; a dart also points to `b`. -/
def SitsAt (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (o : P.Orientation) (comp : P.Dart → Fin n) (par : P.Dart → ℝ) (x : Node P) (i : Fin n)
    (a b : ℝ) : Prop :=
  Sum.elim (fun d => SameParam (comp d) i (par d) a ∧ (o.out d = true ↔ a < b))
    (fun w => L i a = Knot.wallPoint w.1) x

include hM hD h in
/-- Nodes that sit at the two ends of an interval without crossings are glued. -/
theorem glued_of_free (s : P.State) {x y : Node P} {i : Fin n} {a b : ℝ} (hne : a ≠ b)
    (hx : SitsAt L o comp par x i a b) (hy : SitsAt L o comp par y i b a)
    (hfree : ∀ t ∈ uIoo a b, D i t ∉ D.crossings) : (markers hM hD h s).glued id x y := by
  obtain ⟨m, hm⟩ : ∃ m, {t ∈ uIoo a b | ‖vertProj (L i t)‖ = 1}.ncard = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing x y a b with
  | _ m ih =>
  set W := {t ∈ uIoo a b | ‖vertProj (L i t)‖ = 1} with hW
  have hWfin : W.Finite := (finite_isEvent hM hD h i (min a b) (max a b)).subset fun t ht =>
    ⟨Ioo_subset_Icc_self ht.1, Or.inr ht.2⟩
  have glueRel : ∀ k σ τ, (markers hM hD h s).glued id (Sum.inr (k, σ)) (Sum.inr (k, τ)) := by
    intro k σ τ
    have e : (markers hM hD h s).glued id (Sum.inr (k, true)) (Sum.inr (k, false)) :=
      Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨k, rfl, rfl⟩))
    cases σ <;> cases τ
    exacts [Setoid.refl' _ _, Setoid.symm' _ e, e, Setoid.refl' _ _]
  rcases W.eq_empty_or_nonempty with h0 | ⟨c, hc, hc1⟩
  · have hclean : ∀ t ∈ uIoo a b, ¬ IsEvent L D i t := fun t ht he =>
      he.elim (hfree t ht) fun h1 => eq_empty_iff_forall_notMem.1 h0 t ⟨ht, h1⟩
    have end_glued : ∀ {x : Node P} {a b : ℝ}, a ≠ b → SitsAt L o comp par x i a b →
        (∀ t ∈ uIoo a b, ¬ IsEvent L D i t) →
        ∃ x₀, Starts L o comp par x₀ i a b ∧ (markers hM hD h s).glued id x x₀ := by
      intro x a b hne hx hclean
      have ha : IsEvent L D i a := by
        rcases x with d | ⟨k, σ⟩
        · exact Or.inl (D.apply_eq_of_sameParam hx.1 ▸ h.mem_crossings d)
        · exact Or.inr (by
            rw [show L i a = Knot.wallPoint k from hx, Knot.norm_vertProj_wallPoint])
      obtain ⟨x₀, hx₀, huniq⟩ := existsUnique_starts hM hD h (o := o) (comp := comp) (par := par)
        hne ha fun t ht h1 => hclean t ht (Or.inr h1)
      refine ⟨x₀, hx₀, ?_⟩
      rcases x with d | ⟨k, σ⟩
      · rw [huniq (Sum.inl d) hx]
      · rcases x₀ with e | ⟨l, τ⟩
        · exact absurd (D.apply_eq_of_sameParam hx₀.1 ▸ h.mem_crossings e) (notMem_crossings hM hD
            (by rw [show L i a = Knot.wallPoint k from hx, Knot.norm_vertProj_wallPoint]))
        · obtain rfl : k = l := Knot.injective_vertProj_wallPoint
            (congrArg vertProj ((show L i a = Knot.wallPoint k from hx).symm.trans hx₀.1))
          exact glueRel k σ τ
    obtain ⟨x₀, hx₀, gx⟩ := end_glued hne hx hclean
    obtain ⟨y₀, hy₀, gy⟩ := end_glued hne.symm hy (uIoo_comm a b ▸ hclean)
    refine Setoid.trans' _ gx (Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inl ?_))
      (Setoid.symm' _ gy))
    exact Stretch.eq_arc hM hD h ⟨i, a, b, hne, hx₀, hy₀, hclean⟩
  · obtain ⟨k, hk⟩ := Knot.exists_eq_wallPoint_of_norm_eq_one hM.width_pos.le hM.mem_wall hc1
    have hca : c ≠ a := by
      rintro rfl
      rcases le_total c b with h' | h' <;> simp [uIoo, h'] at hc
    have hcb : c ≠ b := by
      rintro rfl
      rcases le_total c a with h' | h' <;> simp [uIoo, h'] at hc
    have hsub₁ : ∀ t ∈ uIoo a c, t ∈ uIoo a b ∧ t ≠ c := fun t ht => by
      simp only [uIoo, mem_Ioo, min_lt_iff, lt_max_iff] at ht hc ⊢
      grind
    have hsub₂ : ∀ t ∈ uIoo c b, t ∈ uIoo a b ∧ t ≠ c := fun t ht => by
      simp only [uIoo, mem_Ioo, min_lt_iff, lt_max_iff] at ht hc ⊢
      grind
    have hlt : ∀ u v : ℝ, (∀ t ∈ uIoo u v, t ∈ uIoo a b ∧ t ≠ c) →
        {t ∈ uIoo u v | ‖vertProj (L i t)‖ = 1}.ncard < m := fun u v hsub => by
      rw [← hm]
      refine ncard_lt_ncard ⟨fun t ht => ⟨(hsub t ht.1).1, ht.2⟩, fun hh => ?_⟩ hWfin
      exact (hsub c (hh ⟨hc, hc1⟩).1).2 rfl
    have hxc : SitsAt L o comp par x i a c := by
      rcases x with d | w
      · refine ⟨hx.1, hx.2.trans ?_⟩
        simp only [uIoo, mem_Ioo, min_lt_iff, lt_max_iff] at hc
        grind
      · exact hx
    have hyc : SitsAt L o comp par y i b c := by
      rcases y with d | w
      · refine ⟨hy.1, hy.2.trans ?_⟩
        simp only [uIoo, mem_Ioo, min_lt_iff, lt_max_iff] at hc
        grind
      · exact hy
    exact Setoid.trans' _
      (ih _ (hlt a c hsub₁) hca.symm hxc (show SitsAt L o comp par (Sum.inr (k, false)) i c a
        from hk) (fun t ht => hfree t (hsub₁ t ht).1) rfl)
      (ih _ (hlt c b hsub₂) hcb (show SitsAt L o comp par (Sum.inr (k, false)) i c b from hk)
        hyc (fun t ht => hfree t (hsub₂ t ht).1) rfl)

include hM hD h in
/-- **The circles of a state.**  The cut curves glued again at the same points are the circles of
the state, when every component has a crossing. -/
theorem card_circle_eq (hcomp : ∀ i, ∃ t, D i t ∈ D.crossings) (s : P.State) :
    Nat.card (P.Circle s) = Nat.card (Quotient ((markers hM hD h s).glued id)) := by
  set C := markers hM hD h s with hC
  have hloops : P.loops = 0 := by
    have : IsEmpty {i : Fin n // ∀ t, D i t ∉ D.crossings} :=
      ⟨fun i => (hcomp i.1).elim fun t ht => i.2 t ht⟩
    rw [h.2.2.2.2.2.2, Nat.card_of_isEmpty]
  have hresp : C.glued id ≤ Setoid.ker (circleAt hM hD h hcomp s) := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl | ⟨k, rfl, rfl⟩)
    · exact circleAt_stretch hM hD h hcomp s (stretch_arc hM hD h x)
    · rcases x with d | w
      · show circleAt hM hD h hcomp s (Sum.inl d) = circleAt hM hD h hcomp s (Sum.inl _)
        rw [circleAt_eq hM hD h hcomp s (x := Sum.inl d) rfl,
          circleAt_eq hM hD h hcomp s (x := Sum.inl (P.smooth s d)) rfl, P.dartCircle_smooth]
      · rfl
    · refine circleAt_eq hM hD h hcomp s ?_
      exact ((existsUnique_onCircle hM hD h hcomp s (Sum.inr (k, false))).choose_spec.1 :)
  refine (Nat.card_eq_of_bijective
    (Quotient.lift (circleAt hM hD h hcomp s) fun x y hxy => hresp hxy) ⟨?_, ?_⟩).symm
  · have hdart : ∀ d e : P.Dart, P.dartCircle s d = P.dartCircle s e →
        C.glued id (Sum.inl d) (Sum.inl e) := by
      intro d e hde
      have hedge : ∀ d : P.Dart, C.glued id (Sum.inl d) (Sum.inl (P.edge d)) := by
        have out : ∀ d : P.Dart, o.out d = true →
            C.glued id (Sum.inl d) (Sum.inl (P.edge d)) := fun d hd => by
          obtain ⟨b, hr, hr'⟩ := h.exists_reaches_edge hd
          exact glued_of_free hM hD h s hr.2.1 ⟨hr.1, hr.2.2.1⟩ ⟨hr'.1, hr'.2.2.1⟩ hr.2.2.2
        intro d
        cases hd : o.out d
        · have := out (P.edge d) (by simp [o.out_edge, hd])
          rw [P.edge_edge] at this
          exact Setoid.symm' _ this
        · exact out d hd
      have hle : StateCircles.circleSetoid P.edge (P.smooth s) ≤ (C.glued id).comap Sum.inl := by
        refine Setoid.eqvGen_le ?_
        rintro u v (rfl | rfl)
        exacts [hedge u, Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))]
      exact hle ((P.dartCircle_eq_iff_circleSetoid s d e).1 hde)
    have todart : ∀ x : Node P, ∃ d, C.glued id x (Sum.inl d) := by
      rintro (d | ⟨k, σ⟩)
      · exact ⟨d, Setoid.refl' _ _⟩
      · obtain ⟨i, a, hk⟩ := Knot.exists_apply_eq_wallPoint hM.width_pos.le hM.mem_wall k
        obtain ⟨d, a₀, b₀, ha₀, hb₀, hdo, hd, hd', hfree⟩ := h.exists_free_Ioo
          (notMem_crossings hM hD (by rw [hk, Knot.norm_vertProj_wallPoint])) (hcomp i)
        exact ⟨d, glued_of_free hM hD h s ha₀.ne' (x := Sum.inr (k, σ)) hk
          ⟨hd, iff_of_true hdo ha₀⟩ (uIoo_of_gt ha₀ ▸ fun t ht => hfree t ⟨ht.1, ht.2.trans hb₀⟩)⟩
    intro p q hpq
    induction p using Quotient.ind with
    | _ x =>
    induction q using Quotient.ind with
    | _ y =>
    obtain ⟨d, hd⟩ := todart x
    obtain ⟨e, he⟩ := todart y
    refine Quotient.sound (Setoid.trans' _ hd (Setoid.trans' _ (hdart d e ?_) (Setoid.symm' _ he)))
    have e1 : circleAt hM hD h hcomp s x = _ := hresp hd
    have e2 : circleAt hM hD h hcomp s y = _ := hresp he
    simp only [Quotient.lift_mk] at hpq
    rw [e1, e2, circleAt_eq hM hD h hcomp s (x := Sum.inl d) rfl,
      circleAt_eq hM hD h hcomp s (x := Sum.inl e) rfl] at hpq
    exact hpq
  · intro Z
    rcases P.exists_eq_dartCircle_or_eq_loopCircle s Z with ⟨d, rfl⟩ | ⟨l, rfl⟩
    · exact ⟨Quotient.mk _ (Sum.inl d), circleAt_eq hM hD h hcomp s rfl⟩
    · exact absurd l.pos (by omega)

end StandardForms.OddMutation
