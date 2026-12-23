/-
Codes whose all-A and all-B states have the largest possible number of circles together: the
separation of the Tait graph, and alternation of prime codes of this kind.
-/
import Canon.Diagram.Alternating
import Canon.Diagram.Prime
import Canon.Lemmas.Diagram.CheckerState
import Canon.Lemmas.Graph.TaitPlanar

/-!
# Codes with `s_A + s_B = n + 2`

Let `D` be a connected code with `n` crossings whose all-`A` and all-`B` states have together
`n + 2` circles, and `Γ` its Tait graph: the vertices are the circles of the state of a
checkerboard colouring, the edges are the crossings, and each edge has the sign of its crossing.
The circle count of a state on `Γ` turns the hypothesis into `k(P) + k(N) = v + 1`, where `P` and
`N` are the two classes of edges and `k` counts spanning components.  The graph whose nodes are
the components of `P` and of `N`, with one link for each vertex of `Γ`, is then connected with one
node more than links, so every link of it separates.

* `Setoid.exists_separation_of_card_add`: in such an incidence graph every link separates.
* `Diagram.PD.exists_separation`: every circle `q` of the checkerboard state cuts the crossings in
  two classes: crossings at `q` are divided by their sign, and elsewhere two crossings on one
  circle lie in one class.
* `Diagram.PD.exists_twin_arc`: an arc at whose two ends the signs differ, that is, an arc that
  is not alternating, has a second arc between the same two regions.
* `Diagram.PD.IsPrime.isAlternating_of_numCircles_add`: a prime connected code with
  `s_A + s_B = n + 2` is alternating.
-/

namespace Setoid

/-- Let the points of `Q` be links between the nodes `KA ⊕ KB`, the link `q` joining `fA q` to
`fB q`, and let there be exactly one node more than links and only one component.  Then every
link `q₀` separates: some two-colouring of the nodes differs at the ends of `q₀` and agrees at
the ends of every other link. -/
theorem exists_separation_of_card_add {Q KA KB : Type*} [Finite Q] [Finite KA] [Finite KB]
    (fA : Q → KA) (fB : Q → KB) (hA : Function.Surjective fA) (hB : Function.Surjective fB)
    (hconn : ∀ q q', Relation.EqvGen (fun x y => fA x = fA y ∨ fB x = fB y) q q')
    (hcard : Nat.card KA + Nat.card KB = Nat.card Q + 1) (q₀ : Q) :
    ∃ g : KA ⊕ KB → Bool, g (.inl (fA q₀)) = true ∧ g (.inr (fB q₀)) = false ∧
      ∀ q, q ≠ q₀ → g (.inl (fA q)) = g (.inr (fB q)) := by
  classical
  let S : Setoid (KA ⊕ KB) := Relation.EqvGen.setoid fun p p' =>
    ∃ q : {q : Q // q ≠ q₀}, p = .inl (fA q) ∧ p' = .inr (fB q)
  have hne : ¬ S (.inl (fA q₀)) (.inr (fB q₀)) := by
    intro h0
    have hlink : ∀ q, S (.inl (fA q)) (.inr (fB q)) := by
      intro q
      by_cases hq : q = q₀
      · rw [hq]; exact h0
      · exact Relation.EqvGen.rel _ _ ⟨⟨q, hq⟩, rfl, rfl⟩
    have hAA : ∀ q q', S (.inl (fA q)) (.inl (fA q')) := by
      intro q q'
      induction hconn q q' with
      | rel x y hxy =>
        rcases hxy with hxy | hxy
        · rw [hxy]
        · refine Setoid.trans' _ (hlink x) ?_
          rw [hxy]
          exact Setoid.symm' _ (hlink y)
      | refl x => exact Setoid.refl' _ _
      | symm x y _ ih => exact Setoid.symm' _ ih
      | trans x y z _ _ ih ih' => exact Setoid.trans' _ ih ih'
    have hall : ∀ p : KA ⊕ KB, S p (.inl (fA q₀)) := by
      rintro (k | k)
      · obtain ⟨q, rfl⟩ := hA k
        exact hAA q q₀
      · obtain ⟨q, rfl⟩ := hB k
        exact Setoid.trans' _ (Setoid.symm' _ (hlink q)) (hAA q q₀)
    have : Subsingleton (Quotient S) := ⟨fun a b => by
      induction a using Quotient.inductionOn' with
      | h a =>
        induction b using Quotient.inductionOn' with
        | h b => exact Quotient.sound' (Setoid.trans' _ (hall a) (Setoid.symm' _ (hall b)))⟩
    have h1 : Nat.card (KA ⊕ KB) ≤ Nat.card (Quotient S) + Nat.card {q : Q // q ≠ q₀} :=
      card_le_card_quotient_add_card_edges (fun q : {q : Q // q ≠ q₀} => Sum.inl (fA q))
        fun q => Sum.inr (fB q)
    have h2 : Nat.card (Quotient S) ≤ 1 := Finite.card_le_one_iff_subsingleton.2 inferInstance
    have h3 : Nat.card {q : Q // q ≠ q₀} + 1 = Nat.card Q := by
      rw [← Finite.card_option, Nat.card_congr (Equiv.optionSubtypeNe q₀)]
    rw [Nat.card_sum] at h1
    omega
  refine ⟨fun p => decide (S p (.inl (fA q₀))), ?_, ?_, fun q hq => ?_⟩
  · exact decide_eq_true (Setoid.refl' _ _)
  · exact decide_eq_false fun h => hne (Setoid.symm' _ h)
  · have h : S (.inl (fA q)) (.inr (fB q)) := Relation.EqvGen.rel _ _ ⟨⟨q, hq⟩, rfl, rfl⟩
    exact decide_eq_decide.2
      ⟨fun h' => Setoid.trans' _ (Setoid.symm' _ h) h', fun h' => Setoid.trans' _ h h'⟩

end Setoid

namespace Diagram

namespace PD

open StateCircles

variable {D : PD} {χ : D.Dart → Bool}

/-- A state is the state of the colouring switched at the crossings where the two differ; the
constant state `b` is switched exactly where the state of the colouring is not `b`. -/
theorem checkerFlip_filter_ne (χ : D.Dart → Bool) (b : Bool) :
    D.checkerFlip χ (Finset.univ.filter fun c => D.checkerState χ c = !b) = fun _ => b := by
  funext c
  cases h : D.checkerState χ c <;> cases b <;> simp [checkerFlip, h]

/-- All darts at a crossing of `T` give circles in one component of the graph with edge set
`T`. -/
theorem graphSetoid_of_fst_eq (t : D.State) {T : Finset D.Crossing} {d d' : D.Dart}
    (hT : d.1 ∈ T) (h : d'.1 = d.1) :
    graphSetoid D.edge (D.smooth (D.compState t)) (D.smooth t) (Prod.fst : D.Dart → D.Crossing) T
      (Quotient.mk'' d) (Quotient.mk'' d') := by
  have hP := D.isSmoothingPair_not t
  have hb : ∀ x, (Quotient.mk'' (D.smooth t x) : Quotient (StateCircles.circleSetoid D.edge (D.smooth t))) =
      Quotient.mk'' x :=
    fun x => (Quotient.sound' (circleSetoid_apply_right D.edge (D.smooth t) x)).symm
  rcases hP.fibre d d' h with rfl | rfl | rfl | rfl
  · exact Setoid.refl' _ _
  · exact Relation.EqvGen.rel _ _ ⟨d, hT, rfl, rfl⟩
  · rw [hb]
  · rw [hP.a_b d, hb]
    exact Relation.EqvGen.rel _ _ ⟨d, hT, rfl, rfl⟩

/-- **Separation in a code with `s_A + s_B = n + 2`.**  Let `χ` be a checkerboard colouring of a
connected code with `n` crossings whose all-`A` and all-`B` states have together `n + 2` circles,
and let `d₀` be a dart.  The crossings can be coloured so that a crossing on the circle of `d₀` in
the state of `χ` has as colour its value in this state, and two crossings on any other circle
have the same colour. -/
theorem exists_separation (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (hC : D.IsConnected)
    (heq : D.numCircles (fun _ => false) + D.numCircles (fun _ => true) = D.numCrossings + 2)
    (d₀ : D.Dart) :
    ∃ f : D.Crossing → Bool,
      (∀ d, StateCircles.circleSetoid D.edge (D.smooth (D.checkerState χ)) d d₀ →
        f d.1 = D.checkerState χ d.1) ∧
      ∀ d d', ¬ StateCircles.circleSetoid D.edge (D.smooth (D.checkerState χ)) d d₀ →
        StateCircles.circleSetoid D.edge (D.smooth (D.checkerState χ)) d d' → f d.1 = f d'.1 := by
  classical
  have hpieces := D.isConnected_iff_numPieces_add_loops.1 hC
  have hpos : 0 < D.numPieces :=
    D.numPieces_pos_iff.2 (lt_of_le_of_lt (Nat.zero_le _) d₀.1.isLt)
  set t := D.checkerState χ with ht
  let Q := Quotient (StateCircles.circleSetoid D.edge (D.smooth t))
  let TA : Finset D.Crossing := Finset.univ.filter fun c => t c = true
  let TB : Finset D.Crossing := Finset.univ.filter fun c => t c = false
  let G := fun T : Finset D.Crossing =>
    graphSetoid D.edge (D.smooth (D.compState t)) (D.smooth t) (Prod.fst : D.Dart → D.Crossing) T
  let fA : Q → Quotient (G TA) := Quotient.mk''
  let fB : Q → Quotient (G TB) := Quotient.mk''
  have hcard : Nat.card (Quotient (G TA)) + Nat.card (Quotient (G TB)) = Nat.card Q + 1 := by
    have eA := numCircles_checkerFlip h1 h2 TA
    have eB := numCircles_checkerFlip h1 h2 TB
    have fa : D.checkerFlip χ TA = fun _ => false := checkerFlip_filter_ne χ false
    have fb : D.checkerFlip χ TB = fun _ => true := checkerFlip_filter_ne χ true
    rw [fa] at eA
    rw [fb] at eB
    have hsum : TA.card + TB.card = D.numCrossings := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D.Crossing))
        (fun c => t c = true)
      rw [Finset.card_univ, Fintype.card_fin] at h
      simpa [TA, TB] using h
    have ev : D.numCircles t = Nat.card Q + D.loops := D.numCircles_eq t
    rw [← ht, ev] at eA eB
    change _ = TA.card + 2 * (Nat.card (Quotient (G TA)) + D.loops) at eA
    change _ = TB.card + 2 * (Nat.card (Quotient (G TB)) + D.loops) at eB
    omega
  have hfst : ∀ T (d : D.Dart), d.1 ∈ T →
      G T (Quotient.mk'' d) (Quotient.mk'' (D.smooth (D.compState t) d)) :=
    fun T d hd => Relation.EqvGen.rel _ _ ⟨d, hd, rfl, rfl⟩
  have hconn : ∀ q q' : Q,
      Relation.EqvGen (fun x y => fA x = fA y ∨ fB x = fB y) q q' := by
    intro q q'
    induction q using Quotient.inductionOn' with
    | h x =>
      induction q' using Quotient.inductionOn' with
      | h y =>
        have : Subsingleton (Quotient (connSetoid D.edge (D.smooth (D.compState t))
            (D.smooth t))) := by
          apply Finite.card_le_one_iff_subsingleton.1
          rw [D.connSetoid_smooth_not, D.card_connSetoid]
          omega
        have h : connSetoid D.edge (D.smooth (D.compState t)) (D.smooth t) x y :=
          Quotient.exact' (Subsingleton.elim (Quotient.mk'' x) (Quotient.mk'' y))
        induction h with
        | rel x y hxy =>
          rcases hxy with rfl | rfl | rfl
          · rw [Quotient.sound' (StateCircles.circleSetoid_apply_left D.edge (D.smooth t) x)]
            exact Relation.EqvGen.refl _
          · refine Relation.EqvGen.rel _ _ ?_
            cases hx : t x.1
            · exact Or.inr (Quotient.sound' (hfst TB x (by simp [TB, hx])))
            · exact Or.inl (Quotient.sound' (hfst TA x (by simp [TA, hx])))
          · rw [Quotient.sound' (circleSetoid_apply_right D.edge (D.smooth t) x)]
            exact Relation.EqvGen.refl _
        | refl x => exact Relation.EqvGen.refl _
        | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans x y z _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
  obtain ⟨g, gA, gB, gq⟩ := Setoid.exists_separation_of_card_add fA fB Quotient.mk''_surjective
    Quotient.mk''_surjective hconn hcard (Quotient.mk'' d₀)
  let f : D.Crossing → Bool := fun c =>
    if t c = true then g (.inl (fA (Quotient.mk'' (c, 0)))) else g (.inr (fB (Quotient.mk'' (c, 0))))
  have hf : ∀ d : D.Dart, f d.1 =
      if t d.1 = true then g (.inl (fA (Quotient.mk'' d)))
      else g (.inr (fB (Quotient.mk'' d))) := by
    intro d
    by_cases hd : t d.1 = true
    · simp only [f, if_pos hd]
      exact congrArg (fun k => g (.inl k))
        (Quotient.sound' (graphSetoid_of_fst_eq t (T := TA) (d := d) (d' := (d.1, 0)) (by simp [TA, hd]) rfl)).symm
    · simp only [f, if_neg hd]
      exact congrArg (fun k => g (.inr k))
        (Quotient.sound' (graphSetoid_of_fst_eq t (T := TB) (d := d) (d' := (d.1, 0))
          (by simp [TB, Bool.eq_false_iff.2 hd]) rfl)).symm
  refine ⟨f, fun d hd => ?_, fun d d' hd hdd' => ?_⟩
  · rw [hf d, show (Quotient.mk'' d : Q) = Quotient.mk'' d₀ from Quotient.sound' hd, gA, gB]
    cases t d.1 <;> rfl
  · have hq : (Quotient.mk'' d : Q) ≠ Quotient.mk'' d₀ := fun h => hd (Quotient.exact' h)
    rw [hf d, hf d', show (Quotient.mk'' d' : Q) = Quotient.mk'' d from
      (Quotient.sound' hdd').symm, gq _ hq, ite_self, ite_self]

/-- **A second arc between the same two regions.**  In a connected code with `s_A + s_B = n + 2`,
let `d` be a dart of colour `false` of a checkerboard colouring whose arc joins two crossings at
which the state of the colouring differs.  Then another arc has the same regions on its right and
on its left as the arc from `d`. -/
theorem exists_twin_arc (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (hC : D.IsConnected)
    (heq : D.numCircles (fun _ => false) + D.numCircles (fun _ => true) = D.numCrossings + 2)
    {d : D.Dart} (hχ : χ d = false)
    (hd : D.checkerState χ d.1 ≠ D.checkerState χ (D.edge d).1) :
    ∃ x, x ≠ d ∧ D.nextCorner.SameCycle d x ∧ D.nextCorner.SameCycle (D.edge d) (D.edge x) := by
  obtain ⟨f, f0, f1⟩ := exists_separation h1 h2 hC heq d
  have hb : ∀ y, χ y = true →
      D.nextCorner y = (D.smoothPerm (D.checkerState χ) * D.edgePerm) y := by
    intro y hy
    show D.rot (D.edge y) = D.smooth (D.checkerState χ) (D.edge y)
    rw [smooth_checkerState h1 h2, if_neg (by rw [h2, hy]; decide)]
    rfl
  have hfd : f d.1 ≠ f (D.nextCorner d).1 := by
    show f d.1 ≠ f (D.edge d).1
    rw [f0 d (Setoid.refl' _ _), f0 _ (Setoid.symm' _ (StateCircles.circleSetoid_apply_left _ _ d))]
    exact hd
  obtain ⟨x, hxc, hxd, hfx⟩ : ∃ x, D.nextCorner.SameCycle d x ∧ x ≠ d ∧
      f x.1 ≠ f (D.nextCorner x).1 := by
    by_contra! hall
    have hk : ∀ k : ℕ,
        f ((D.nextCorner ^ k) (D.nextCorner d)).1 = f (D.nextCorner d).1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have hne : (D.nextCorner ^ k) (D.nextCorner d) ≠ d := by
          intro e
          rw [e] at ih
          exact hfd ih
        rw [pow_succ', Equiv.Perm.mul_apply, ← hall _ ?_ hne, ih]
        exact (Equiv.Perm.SameCycle.refl _ d).apply_right.pow_right
    have hs : D.nextCorner.SameCycle (D.nextCorner d) d :=
      (Equiv.Perm.SameCycle.refl _ d).apply_left
    obtain ⟨k, hk'⟩ := hs.exists_nat_pow_eq
    exact hfd (by rw [← hk k, hk'])
  refine ⟨x, hxd, hxc, ?_⟩
  have hxcirc : StateCircles.circleSetoid D.edge (D.smooth (D.checkerState χ)) x d := by
    by_contra h
    exact hfx (f1 x (D.edge x) h (StateCircles.circleSetoid_apply_left _ _ x))
  have hχx : χ x = false := by
    have : χ d = χ x := hxc.rel_of_forall_rel_apply (r := fun a b => χ a = χ b)
      ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩ fun y => (h1 y).symm
    rw [← this, hχ]
  have hcirc : StateCircles.circleSetoid D.edge (D.smooth (D.checkerState χ)) (D.edge d) (D.edge x) :=
    Setoid.trans' _ (Setoid.symm' _ (StateCircles.circleSetoid_apply_left _ _ d))
      (Setoid.trans' _ (Setoid.symm' _ hxcirc) (StateCircles.circleSetoid_apply_left _ _ x))
  have hs : (D.smoothPerm (D.checkerState χ) * D.edgePerm).SameCycle (D.edge d) (D.edge x) :=
    (dartCircle_eq_iff_sameCycle h1 h2 _ (by rw [h2, h2, hχ, hχx])).1
      ((D.circleSetoid_iff_dartCircle _ _ _).1 hcirc)
  refine (InvolutionPair.sameCycle_congr_of_agree (P := fun y => χ y = true)
    (fun y hy => (checkerboard_smoothPerm_mul_edgePerm h1 h2 _ y).2 hy)
    (fun y hy => (hb y hy).symm) (by rw [h2, hχ]; rfl) _).1 hs

/-- **A prime code with `s_A + s_B = n + 2` is alternating.**  If a connected prime code with `n`
crossings has all-`A` and all-`B` states with together `n + 2` circles, every one of its arcs
joins an over-passage to an under-passage. -/
theorem IsPrime.isAlternating_of_numCircles_add (hprime : D.IsPrime) (hC : D.IsConnected)
    (heq : D.numCircles (fun _ => false) + D.numCircles (fun _ => true) = D.numCrossings + 2) :
    D.IsAlternating := by
  obtain ⟨χ, h1, h2⟩ := D.isPlanar.exists_checkerboard
  intro d
  by_contra hne
  have hd : D.checkerState χ d.1 ≠ D.checkerState χ (D.edge d).1 := by
    intro h
    apply hne
    rw [isOver_eq_xor_checkerboard h1 h2 d, isOver_eq_xor_checkerboard h1 h2 (D.edge d), h2]
    unfold checkerState at h
    rw [← h]
    cases χ d <;> cases (D.isOver (d.1, 0) != χ (d.1, 0)) <;> rfl
  cases hχ : χ d
  · obtain ⟨x, hx, hr, hl⟩ := exists_twin_arc h1 h2 hC heq hχ hd
    exact hx (hprime.2 d x hr hl)
  · obtain ⟨x, hx, hr, hl⟩ := exists_twin_arc h1 h2 hC heq (d := D.edge d)
      (by rw [h2, hχ]; rfl) (by rw [D.edge_edge]; exact hd.symm)
    exact hx (hprime.2 _ x hr hl)

end PD

end Diagram
