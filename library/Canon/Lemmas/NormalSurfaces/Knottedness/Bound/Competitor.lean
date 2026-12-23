/-
Best surfaces and their competitors.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Copies
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Types
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LeastFacts
import Canon.Lemmas.NormalSurfaces.Knottedness.Components

/-!
# Competitors of a best surface

The crossings less four times the Euler characteristic add up over unions of components and are
linear in the weights of copies, and for a connected surface with boundary they are the cost less
four. So when all parts of a two-sided surface of non-zero class have this measure at least zero, a
component of non-zero class competes with the least surfaces. Among the normal least surfaces a
best one has the greatest sum of squares of its numbers of arcs between pairs of darts. So two
sets of copies that make up two copies of each point of a best surface, both of non-zero class,
make it again.

## Main definitions

* `PatternedComplex.Pattern.linearCost`, `PatternedComplex.Pattern.pairSquares`.
* `PatternedComplex.Pattern.IsBestSurface`: best surfaces.

## Main results

* `PatternedComplex.Pattern.exists_component_not_isNull`,
  `PatternedComplex.Pattern.linearCost_part_nonneg`: components suffice.
* `PatternedComplex.Pattern.IsLeastSurface.linearCost_le`, `IsLeastSurface.weights_le`,
  `IsLeastSurface.of_weights_eq`.
* `PatternedComplex.Pattern.exists_isBestSurface`,
  `PatternedComplex.Pattern.IsBestSurface.blow_eq`: the exchange keeps the surface.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

namespace Pattern

variable (P : C.Pattern)

/-- The crossings less four times the Euler characteristic. -/
noncomputable def linearCost : ℤ :=
  P.crossings - 4 * P.eulerChar

/-- The squares of the numbers of arcs from dart to dart, added up. -/
def pairSquares : ℕ :=
  ∑ d, ∑ e, arcNumber P.arc d e ^ 2

/-- A best surface: least, two-sided of non-zero class, normal, and with the greatest sum of
squares among the normal least surfaces. -/
structure IsBestSurface (s : Point P.count → Bool) : Prop where
  /-- The surface is least. -/
  isLeast : P.IsLeastSurface
  /-- The surface is two-sided. -/
  coorientation : P.IsCoorientation s
  /-- Its class is not zero. -/
  not_isNull : ¬ C.IsNull (P.signedCount s)
  /-- The surface is normal. -/
  isNormal : P.IsNormal
  /-- No normal least surface has a greater sum of squares. -/
  pairSquares_le : ∀ Q : C.Pattern, Q.IsLeastSurface → Q.IsNormal →
    Q.pairSquares ≤ P.pairSquares

variable {P} {keep : Point P.count → Prop}

/-- The linear cost adds up over unions of components. -/
theorem linearCost_eq_add (h : P.IsPartition keep) :
    P.linearCost = (part h).linearCost + (part h.compl).linearCost := by
  have hK : ∀ {r : Perm (Point P.count)}, (∀ p, keep (r p) ↔ keep p) →
      ∀ p, r p ∈ {p | keep p} ↔ p ∈ {p | keep p} := fun hr => hr
  have key : ∀ (k : Point P.count → Prop) (hk : P.IsPartition k),
      (part hk).eulerChar = FlagSurface.eulerChar (P.arc.subtypePerm hk.arc)
        (P.flipPoint.subtypePerm hk.flip) (P.gluePoint.subtypePerm hk.glue) := fun k hk => by
    have ha : ∀ q, partEquiv k ((part hk).arc q) =
        P.arc.subtypePerm hk.arc (partEquiv k q) := fun q => Subtype.ext (oldPoint_partArc hk q)
    have hf : ∀ q, partEquiv k ((part hk).flipPoint q) =
        P.flipPoint.subtypePerm hk.flip (partEquiv k q) := fun q =>
      Subtype.ext (oldPoint_flipPoint hk q)
    have hg : ∀ q, partEquiv k ((part hk).gluePoint q) =
        P.gluePoint.subtypePerm hk.glue (partEquiv k q) := fun q =>
      Subtype.ext (oldPoint_gluePoint hk q)
    simp only [eulerChar, FlagSurface.eulerChar]
    rw [show numCircles (part hk).flipPoint (part hk).gluePoint =
        numCircles (P.flipPoint.subtypePerm hk.flip) (P.gluePoint.subtypePerm hk.glue) from
        NormalSurfaces.numCircles_congr _ hf hg,
      show numCircles (part hk).arc (part hk).gluePoint =
        numCircles (P.arc.subtypePerm hk.arc) (P.gluePoint.subtypePerm hk.glue) from
        NormalSurfaces.numCircles_congr _ ha hg,
      show numCircles (part hk).arc (part hk).flipPoint =
        numCircles (P.arc.subtypePerm hk.arc) (P.flipPoint.subtypePerm hk.flip) from
        NormalSurfaces.numCircles_congr _ ha hf]
  have e : P.eulerChar = (part h).eulerChar + (part h.compl).eulerChar := by
    rw [key _ h, key _ h.compl]
    exact FlagMove.eulerChar_eq_add (hK h.arc) (hK h.flip) (hK h.glue)
  rw [linearCost, linearCost, linearCost, crossings_eq_add h, e]
  push_cast
  ring

/-- **A surface of non-zero class has a component of non-zero class.** -/
theorem exists_component_not_isNull {s : Point P.count → Bool}
    (hn : ¬ C.IsNull (P.signedCount s)) :
    ∃ (k : Point P.count → Prop) (h : P.IsPartition k), (part h).IsConnected ∧
      ¬ C.IsNull ((part h).signedCount (s ∘ oldPoint k)) := by
  classical
  let f : (Point P.count → Prop) → Fin C.size → ℤ := fun k d =>
    ∑ i : Fin (P.count d) with k ⟨d, i⟩, sideSign (s ⟨d, i⟩)
  have hf : ∀ k (h : P.IsPartition k), (part h).signedCount (s ∘ oldPoint k) = f k := fun k h =>
    funext fun d => signedCount_part h s d
  suffices ∀ n, ∀ k : Point P.count → Prop, P.IsPartition k →
      (Finset.univ.filter k).card ≤ n → ¬ C.IsNull (f k) →
      ∃ (k : Point P.count → Prop) (h : P.IsPartition k), (part h).IsConnected ∧
        ¬ C.IsNull ((part h).signedCount (s ∘ oldPoint k)) from
    this _ (fun _ => True) ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩ le_rfl (by
      rwa [show f (fun _ => True) = P.signedCount s from funext fun d => by simp [f, signedCount]])
  intro n
  induction n with
  | zero =>
    intro k _ hk hne
    refine absurd ?_ hne
    rw [show f k = 0 from funext fun d => Finset.sum_eq_zero fun i hi => absurd
      ((Finset.card_pos (s := Finset.univ.filter k)).2 ⟨(⟨d, i⟩ : Point P.count), by
        simpa using hi⟩) (by omega)]
    exact isNull_zero
  | succ n ih =>
    intro k hk hcard hne
    obtain ⟨p, hp⟩ : ∃ p, k p := by
      by_contra hno
      refine hne ?_
      rw [show f k = 0 from funext fun d => Finset.sum_eq_zero fun i hi =>
        absurd ⟨_, (Finset.mem_filter.1 hi).2⟩ hno]
      exact isNull_zero
    set c := Relation.EqvGen fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x
    have hc := P.isPartition_component p
    by_cases hnull : C.IsNull (f (c p))
    · have hle : ∀ q, c p q → k q := by
        suffices ∀ x y, c x y → (k x ↔ k y) from fun q hq => (this p q hq).1 hp
        intro x y hxy
        induction hxy with
        | rel x y hxy =>
          rcases hxy with rfl | rfl | rfl
          exacts [(hk.arc x).symm, (hk.flip x).symm, (hk.glue x).symm]
        | refl => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
      refine ih (fun q => k q ∧ ¬ c p q) ⟨fun q => and_congr (hk.arc q) (not_congr (hc.arc q)),
        fun q => and_congr (hk.flip q) (not_congr (hc.flip q)),
        fun q => and_congr (hk.glue q) (not_congr (hc.glue q))⟩ ?_ fun hrest => hne ?_
      · have : (Finset.univ.filter fun q => k q ∧ ¬ c p q).card < (Finset.univ.filter k).card :=
          Finset.card_lt_card ⟨fun q hq => by simp_all, fun hsub => by
            have := hsub (show p ∈ Finset.univ.filter k by simp [hp])
            simp only [Finset.mem_filter] at this
            exact this.2.2 (Relation.EqvGen.refl p)⟩
        refine le_trans (le_of_eq ?_) (Nat.le_of_lt_succ (this.trans_le hcard))
        congr
      · rw [show f k = f (c p) + f fun q => k q ∧ ¬ c p q from funext fun d => by
          simp only [f, Pi.add_apply]
          rw [← Finset.sum_union]
          · refine Finset.sum_congr ?_ fun _ _ => rfl
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            refine ⟨fun hi => ?_, ?_⟩
            · by_cases hci : c p ⟨d, i⟩
              exacts [Or.inl hci, Or.inr ⟨hi, hci⟩]
            · rintro (hi | hi)
              exacts [hle _ hi, hi.1]
          · exact Finset.disjoint_filter.2 fun i _ h₁ h₂ => h₂.2 h₁]
        exact hnull.add hrest
    · exact ⟨c p, hc, isConnected_component p, by rwa [hf]⟩

/-- Patterns that differ in the names of their points have one linear cost. -/
theorem linearCost_congr {Q : C.Pattern} (e : Point P.count ≃ Point Q.count)
    (he : ∀ q, (e q).1 = q.1) (ha : ∀ q, e (P.arc q) = Q.arc (e q))
    (hf : ∀ q, e (P.flipPoint q) = Q.flipPoint (e q))
    (hg : ∀ q, e (P.gluePoint q) = Q.gluePoint (e q)) : P.linearCost = Q.linearCost := by
  have hcount : ∀ d, P.count d = Q.count d := fun d => by
    let f : {q : Point P.count // q.1 = d} ≃ {q : Point Q.count // q.1 = d} :=
      e.subtypeEquiv fun q => by rw [he]
    simpa using Nat.card_congr ((Equiv.sigmaSubtype d).symm.trans (f.trans (Equiv.sigmaSubtype d)))
  have hc : P.crossings = Q.crossings := by
    unfold crossings
    simp only [hcount]
  have he' : P.eulerChar = Q.eulerChar := by
    rw [eulerChar, eulerChar, NormalSurfaces.numCircles_congr e hf hg,
      NormalSurfaces.numCircles_congr e ha hg, NormalSurfaces.numCircles_congr e ha hf]
  rw [linearCost, linearCost, hc, he']

/-- The linear cost adds up over two unions of components within one. -/
theorem linearCost_part_add {k : Point P.count → Prop} {j : Point P.count → Prop}
    (hk : P.IsPartition k) (hj : P.IsPartition j) (hle : ∀ q, j q → k q)
    (hr : P.IsPartition fun q => k q ∧ ¬ j q) :
    (part hk).linearCost = (part hj).linearCost + (part hr).linearCost := by
  have hin : (part hk).IsPartition fun u => j (oldPoint k u) :=
    ⟨fun u => by rw [show oldPoint k ((part hk).arc u) = _ from oldPoint_partArc hk u, hj.arc],
      fun u => by rw [oldPoint_flipPoint hk u, hj.flip],
      fun u => by rw [oldPoint_gluePoint hk u, hj.glue]⟩
  rw [linearCost_eq_add hin]
  -- the parts of the part are parts
  have key : ∀ (i : Point P.count → Prop) (hi : P.IsPartition i)
      (i' : Point (partCount k) → Prop) (hi' : (part hk).IsPartition i'),
      (∀ u, i' u ↔ i (oldPoint k u)) → (∀ q, i q → k q) →
      (part hi').linearCost = (part hi).linearCost := by
    intro i hi i' hi' hiff hsub
    let f : Point (partCount i') → {q // i q} := fun u =>
      ⟨oldPoint k (oldPoint i' u), (hiff _).1 (keep_oldPoint i' u)⟩
    have hfb : Function.Bijective f := by
      refine ⟨fun u v e => oldPoint_injective i' (oldPoint_injective k (congrArg Subtype.val e)),
        fun ⟨q, hq⟩ => ?_⟩
      obtain ⟨v, rfl⟩ := exists_oldPoint k (hsub q hq)
      obtain ⟨u, rfl⟩ := exists_oldPoint i' ((hiff v).2 hq)
      exact ⟨u, rfl⟩
    let e := (Equiv.ofBijective f hfb).trans (partEquiv i).symm
    have he : ∀ u, oldPoint i (e u) = oldPoint k (oldPoint i' u) := fun u =>
      congrArg Subtype.val ((partEquiv i).apply_symm_apply (f u))
    refine linearCost_congr e (fun u => congrArg Sigma.fst (he u)) (fun u => ?_) (fun u => ?_)
      fun u => ?_
    · exact oldPoint_injective i ((he _).trans ((congrArg (oldPoint k)
        (oldPoint_partArc hi' u)).trans ((oldPoint_partArc hk _).trans
          (((oldPoint_partArc hi (e u)).trans (congrArg P.arc (he u))).symm))))
    · exact oldPoint_injective i ((he _).trans ((congrArg (oldPoint k)
        (oldPoint_flipPoint hi' u)).trans ((oldPoint_flipPoint hk _).trans
          (((oldPoint_flipPoint hi (e u)).trans (congrArg P.flipPoint (he u))).symm))))
    · exact oldPoint_injective i ((he _).trans ((congrArg (oldPoint k)
        (oldPoint_gluePoint hi' u)).trans ((oldPoint_gluePoint hk _).trans
          (((oldPoint_gluePoint hi (e u)).trans (congrArg P.gluePoint (he u))).symm))))
  rw [key j hj _ hin (fun _ => Iff.rfl) hle,
    key _ hr _ hin.compl (fun u => ⟨fun e => ⟨keep_oldPoint k u, e⟩, fun e => e.2⟩) fun q e => e.1]

/-- **No negative component, no negative union of components.** -/
theorem linearCost_part_nonneg
    (hC : ∀ p, 0 ≤ (part (P.isPartition_component p)).linearCost) {k : Point P.count → Prop}
    (hk : P.IsPartition k) : 0 ≤ (part hk).linearCost := by
  classical
  suffices ∀ n, ∀ k : Point P.count → Prop, (hk : P.IsPartition k) →
      (Finset.univ.filter k).card ≤ n → 0 ≤ (part hk).linearCost from this _ k hk le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk hcard
    by_cases hp : ∃ p, k p
    · obtain ⟨p, hp⟩ := hp
      set c := Relation.EqvGen fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x
      have hc := P.isPartition_component p
      have hle : ∀ q, c p q → k q := by
        suffices ∀ x y, c x y → (k x ↔ k y) from fun q hq => (this p q hq).1 hp
        intro x y hxy
        induction hxy with
        | rel x y hxy =>
          rcases hxy with rfl | rfl | rfl
          exacts [(hk.arc x).symm, (hk.flip x).symm, (hk.glue x).symm]
        | refl => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
      have hr : P.IsPartition fun q => k q ∧ ¬ c p q :=
        ⟨fun q => and_congr (hk.arc q) (not_congr (hc.arc q)),
          fun q => and_congr (hk.flip q) (not_congr (hc.flip q)),
          fun q => and_congr (hk.glue q) (not_congr (hc.glue q))⟩
      rw [linearCost_part_add hk hc hle hr]
      have h₁ := hC p
      have h₂ := ih _ (lt_of_lt_of_le (Finset.card_lt_card
        ⟨fun q hq => by simp_all, fun hsub => by
          have := hsub (show p ∈ Finset.univ.filter k by simp [hp])
          simp only [Finset.mem_filter] at this
          exact this.2.2 (Relation.EqvGen.refl p)⟩) hcard) _ hr le_rfl
      omega
    · have h0 : ∀ d, (part hk).count d = 0 := fun d => by
        show (keptNumbers k d).card = 0
        refine Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun i hi => ?_)
        exact hp ⟨⟨d, i⟩, by simpa [keptNumbers] using hi⟩
      have hempty : IsEmpty (Point (part hk).count) :=
        ⟨fun q => absurd (lt_of_lt_of_eq q.2.2 (h0 q.1)) (Nat.not_lt_zero _)⟩
      have hcr : (part hk).crossings = 0 := by simp [crossings, h0]
      have hz : ∀ a b : Equiv.Perm (Point (part hk).count), numCircles a b = 0 := fun a b =>
        Nat.card_of_isEmpty
      simp [linearCost, eulerChar, hcr, hz]

/-- A connected two-sided surface of non-zero class in a good stage meets the lakes. -/
theorem exists_lake_point_of_not_isNull (hG : C.IsGoodStage) (hconn : P.IsConnected)
    {s : Point P.count → Bool} (hs : P.IsCoorientation s)
    (hn : ¬ C.IsNull (P.signedCount s)) : ∃ p : Point P.count, C.kind p.1 = .lake := by
  by_contra hno
  refine hn (hs.isNull_signedCount hG.spherical hconn (IsExact.isNull_of_lakePotential (c := 0)
    hG.exact hG.spherical hG.regular hG.separateCaps P.isCocycle_count
    (fun d hd => by rw [P.count_eq_zero_of_cap d hd, Nat.cast_zero]) (fun _ _ => rfl)
    fun d hd => ?_))
  have : P.count d = 0 := Nat.eq_zero_of_not_pos fun hpos => hno ⟨⟨d, ⟨0, hpos⟩⟩, hd⟩
  simp [this]

/-- The cost of a connected surface of non-zero class. -/
theorem cost_eq_linearCost_add (hG : C.IsGoodStage) (hconn : P.IsConnected)
    {s : Point P.count → Bool} (hs : P.IsCoorientation s)
    (hn : ¬ C.IsNull (P.signedCount s)) : P.cost = P.linearCost + 4 := by
  obtain ⟨p, hp⟩ := exists_lake_point_of_not_isNull hG hconn hs hn
  rw [cost_eq_of_isConnected hconn (p := p) (by rw [hp]; decide), linearCost]
  ring

/-- Fewer points on every dart are no greater weights. -/
theorem weights_le_of_count_le {Q : C.Pattern} (h : ∀ d, Q.count d ≤ P.count d) :
    Q.weights ≤ P.weights := by
  classical
  have hsum : ∀ (q : Fin C.size → Prop) [DecidablePred q],
      ∑ e with q e, Q.count e ≤ ∑ e with q e, P.count e := fun q _ =>
    Finset.sum_le_sum fun e _ => h e
  have h₁ := hsum C.IsBridge
  have h₂ := hsum fun e => C.kind e = .glued
  have h₃ : ∑ e, Q.count e ≤ ∑ e, P.count e := Finset.sum_le_sum fun e _ => h e
  simp only [weights, Prod.Lex.toLex_le_toLex]
  omega

namespace IsLeastSurface

variable (h : P.IsLeastSurface) (hG : C.IsGoodStage) {T : C.Pattern} {t : Point T.count → Bool}
  (ht : T.IsCoorientation t) (hn : ¬ C.IsNull (T.signedCount t))
  (hC : ∀ (k : Point T.count → Prop) (hk : T.IsPartition k), 0 ≤ (part hk).linearCost)
include h hG ht hn hC

/-- A component of non-zero class that is no larger. -/
theorem exists_component : ∃ Q : C.Pattern, P.rank ≤ Q.rank ∧ Q.cost = Q.linearCost + 4 ∧
    Q.linearCost ≤ T.linearCost ∧ (∀ d, Q.count d ≤ T.count d) ∧
    ((∀ d, Q.count d = T.count d) → T.IsConnected) := by
  obtain ⟨k, hk, hconn, hne⟩ := exists_component_not_isNull hn
  refine ⟨part hk, h.2 _ _ (ht.part hk) hne, cost_eq_linearCost_add hG hconn (ht.part hk) hne, ?_,
    fun d => ?_, fun hall => ?_⟩
  · have := linearCost_eq_add hk
    have := hC _ hk.compl
    omega
  · have := count_eq_add (keep := k) d
    show partCount k d ≤ _
    omega
  · classical
    have hfull : ∀ p, k p := fun p => by
      have h₁ : partCount (fun q => ¬ k q) p.1 = 0 := by
        have := count_eq_add (keep := k) p.1
        have : partCount k p.1 = T.count p.1 := hall p.1
        omega
      by_contra hp
      refine absurd h₁ (Nat.pos_iff_ne_zero.1 ?_)
      exact Finset.card_pos.2 ⟨p.2, by simp [keptNumbers, hp]⟩
    intro a b
    obtain ⟨a', rfl⟩ := exists_oldPoint k (hfull a)
    obtain ⟨b', rfl⟩ := exists_oldPoint k (hfull b)
    induction hconn a' b' with
    | rel x y hxy =>
      refine .rel _ _ ?_
      rcases hxy with rfl | rfl | rfl
      exacts [Or.inl (oldPoint_partArc hk x), Or.inr (Or.inl (oldPoint_flipPoint hk x)),
        Or.inr (Or.inr (oldPoint_gluePoint hk x))]
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- **A least surface has least linear cost.** -/
theorem linearCost_le : P.linearCost ≤ T.linearCost := by
  obtain ⟨Q, hr, hQ, hle, -, -⟩ := h.exists_component hG ht hn hC
  obtain ⟨s, hs, hsn⟩ := h.1
  have hP := cost_eq_linearCost_add hG h.isConnected hs hsn
  by_contra hlt
  exact absurd hr (not_le.2 (rank_lt_of_cost_lt (by omega)))

/-- With the same linear cost the weights are no smaller. -/
theorem weights_le (he : T.linearCost ≤ P.linearCost) : P.weights ≤ T.weights := by
  obtain ⟨Q, hr, hQ, hle, hcnt, -⟩ := h.exists_component hG ht hn hC
  obtain ⟨s, hs, hsn⟩ := h.1
  have hP := cost_eq_linearCost_add hG h.isConnected hs hsn
  refine le_trans ?_ (weights_le_of_count_le hcnt)
  by_contra hlt
  exact absurd hr (not_le.2 (rank_lt_of_weights_lt (by omega) (not_le.1 hlt)))

/-- **A surface with the cost and weights of a least one is least.** -/
theorem of_weights_eq (he : T.linearCost ≤ P.linearCost) (hw : T.weights = P.weights) :
    T.IsLeastSurface := by
  obtain ⟨Q, hr, hQ, hle, hcnt, hfull⟩ := h.exists_component hG ht hn hC
  obtain ⟨s, hs, hsn⟩ := h.1
  have hP := cost_eq_linearCost_add hG h.isConnected hs hsn
  have hlow := h.linearCost_le hG ht hn hC
  have hconn : T.IsConnected := hfull fun d => by
    classical
    have hQw : T.weights ≤ Q.weights := by
      rw [hw]
      by_contra hlt
      exact absurd hr (not_le.2 (rank_lt_of_weights_lt (by omega) (not_le.1 hlt)))
    have h₁ : ∑ e with C.IsBridge e, Q.count e ≤ ∑ e with C.IsBridge e, T.count e :=
      Finset.sum_le_sum fun e _ => hcnt e
    have h₂ : ∑ e with C.kind e = .glued, Q.count e ≤ ∑ e with C.kind e = .glued, T.count e :=
      Finset.sum_le_sum fun e _ => hcnt e
    have h₃ : ∑ e, Q.count e = ∑ e, T.count e := by
      have : ∑ e, Q.count e ≤ ∑ e, T.count e := Finset.sum_le_sum fun e _ => hcnt e
      simp only [weights, Prod.Lex.toLex_le_toLex] at hQw
      omega
    exact (Finset.sum_eq_sum_iff_of_le fun e _ => hcnt e).1 h₃ d (Finset.mem_univ d)
  have hT := cost_eq_linearCost_add hG hconn ht hn
  refine ⟨⟨t, ht, hn⟩, fun U u hu hun => ?_⟩
  rw [show T.rank = P.rank by rw [rank, rank, hw, show T.cost = P.cost by omega]]
  exact h.2 U u hu hun

omit ht hn hC in
/-- **A least surface has no negative linear cost**: it is no disc crossing less than four times. -/
theorem linearCost_nonneg : 0 ≤ P.linearCost := by
  obtain ⟨p, hp⟩ := h.exists_lake_point hG
  have hle : P.eulerChar ≤ 1 :=
    P.isBorderedSurface.eulerChar_le_one h.isConnected.flags (φ₀ := p)
      (P.gluePoint_eq_self (by rw [hp]; decide))
  unfold linearCost
  rcases hle.lt_or_eq with hlt | heq
  · omega
  · have := h.four_le_crossings_of_isDisc hG ⟨h.isConnected, heq, p, hp⟩
    omega

end IsLeastSurface

/-- A connected two-sided surface of non-zero class has no part of negative linear cost. -/
theorem IsLeastSurface.linearCost_part_nonneg_of_isConnected (h : P.IsLeastSurface)
    (hG : C.IsGoodStage) {T : C.Pattern} {t : Point T.count → Bool} (ht : T.IsCoorientation t)
    (hn : ¬ C.IsNull (T.signedCount t)) (hconn : T.IsConnected) {k : Point T.count → Prop}
    (hk : T.IsPartition k) : 0 ≤ (part hk).linearCost := by
  classical
  refine Pattern.linearCost_part_nonneg (fun p => ?_) hk
  have hc := T.isPartition_component p
  have hn' : ¬ C.IsNull ((part hc).signedCount (t ∘ oldPoint _)) := by
    rwa [show (part hc).signedCount (t ∘ oldPoint _) = T.signedCount t from funext fun d => by
      rw [signedCount_part hc t d, Finset.filter_true_of_mem fun i _ => hconn p ⟨d, i⟩]
      rfl]
  obtain ⟨r, hr, hrn⟩ := h.1
  have e₁ := cost_eq_linearCost_add hG (T.isConnected_component p) (ht.part hc) hn'
  have e₂ := cost_eq_linearCost_add hG h.isConnected hr hrn
  have := h.linearCost_nonneg hG
  by_contra hlt
  exact absurd (h.2 _ _ (ht.part hc) hn') (not_le.2 (rank_lt_of_cost_lt (by omega)))

/-- **Best surfaces exist**, when some least surface is normal. -/
theorem exists_isBestSurface (h : P.IsLeastSurface) (hN : P.IsNormal) :
    ∃ (Q : C.Pattern) (s : Point Q.count → Bool), Q.IsBestSurface s := by
  classical
  let B : ℕ := ∑ _d : Fin C.size, ∑ _e : Fin C.size, (∑ d, P.count d) ^ 2
  have hB : ∀ Q : C.Pattern, Q.IsLeastSurface → Q.pairSquares ≤ B := fun Q hQ => by
    obtain ⟨⟨t, ht, htn⟩, hmin⟩ := hQ
    obtain ⟨⟨s, hs, hsn⟩, hminP⟩ := h
    have hrank : Q.rank = P.rank := le_antisymm (hmin P s hs hsn) (hminP Q t ht htn)
    have htot : ∑ d, Q.count d = ∑ d, P.count d :=
      congrArg (fun x : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ => (ofLex (ofLex (ofLex x).2).2).2) hrank
    refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun e _ => Nat.pow_le_pow_left ?_ 2
    rw [← htot]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ d))
    exact (Finset.card_filter_le _ _).trans (Finset.card_fin _).le
  let p : ℕ → Prop := fun n => ∃ Q : C.Pattern, Q.IsLeastSurface ∧ Q.IsNormal ∧ Q.pairSquares = n
  obtain ⟨Q, hQ, hQN, hval⟩ : p (Nat.findGreatest p B) :=
    Nat.findGreatest_spec (hB P h) ⟨P, h, hN, rfl⟩
  obtain ⟨t, ht, htn⟩ := hQ.1
  exact ⟨Q, t, hQ, ht, htn, hQN, fun R hR hRN => hval ▸
    Nat.le_findGreatest (hB R hR) ⟨R, hR, hRN, rfl⟩⟩

/-- A weight on a carrier added to itself solves the matching. -/
theorem _root_.NormalSurfaces.Knottedness.PatternedComplex.Carrier.SolvesMatching.add_self
    {R : C.Carrier} {w : Point R.count → ℕ} (h : R.SolvesMatching w) :
    R.SolvesMatching (w + w) where
  arc p := by simp only [Pi.add_apply, h.arc]
  flip p := by simp only [Pi.add_apply, h.flip]
  matching d hd e := by
    have := h.matching d hd e
    simp only [Carrier.pairWeight, Pi.add_apply, Finset.sum_add_distrib] at this ⊢
    omega

/-- **Two weights adding up to twice that of a best surface make it**, when their copies are normal,
of non-zero class, and no part of them has negative linear cost. -/
theorem IsBestSurface.blow_eq_of_add {s : Point P.count → Bool} (h : P.IsBestSurface s)
    (hG : C.IsGoodStage) {R : C.Carrier} {x μ ν : Point R.count → ℕ} {hx : R.SolvesMatching x}
    (hP : Carrier.blow hx = P) (hμ : R.SolvesMatching μ) (hν : R.SolvesMatching ν)
    (hsum : x + x = μ + ν) (hμN : (Carrier.blow hμ).IsNormal) (hνN : (Carrier.blow hν).IsNormal)
    {σ : Point (Carrier.blow hμ).count → Bool} (hσ : (Carrier.blow hμ).IsCoorientation σ)
    (hσn : ¬ C.IsNull ((Carrier.blow hμ).signedCount σ))
    (hCσ : ∀ k (hk : (Carrier.blow hμ).IsPartition k), 0 ≤ (part hk).linearCost)
    {τ : Point (Carrier.blow hν).count → Bool} (hτ : (Carrier.blow hν).IsCoorientation τ)
    (hτn : ¬ C.IsNull ((Carrier.blow hν).signedCount τ))
    (hCτ : ∀ k (hk : (Carrier.blow hν).IsPartition k), 0 ≤ (part hk).linearCost) :
    Carrier.blow hμ = P := by
  classical
  have hμν : R.SolvesMatching (μ + ν) := hsum ▸ hx.add_self
  -- linear cost and counts of the two lists double those of the surface
  have hcost : (Carrier.blow hμ).linearCost + (Carrier.blow hν).linearCost =
      2 * P.linearCost := by
    have hcongr : ∀ {w} (hw : R.SolvesMatching w), w = x + x →
        (Carrier.blow hw).linearCost = (Carrier.blow hx.add_self).linearCost := by
      rintro w hw rfl
      rfl
    have e := hcongr hμν hsum.symm
    subst hP
    simp only [linearCost, Carrier.eulerChar_blow_add hμ hν hμν,
      Carrier.crossings_blow_add hμ hν hμν, Carrier.eulerChar_blow_add hx hx hx.add_self,
      Carrier.crossings_blow_add hx hx hx.add_self] at e ⊢
    push_cast at e
    linarith
  have hcnt : ∀ d, R.blownCount μ d + R.blownCount ν d = 2 * P.count d := fun d => by
    rw [← R.blownCount_add, ← hsum, R.blownCount_add,
      show R.blownCount x d = P.count d from congrArg (fun Q : C.Pattern => Q.count d) hP]
    omega
  have l₁ := h.isLeast.linearCost_le hG hσ hσn hCσ
  have l₂ := h.isLeast.linearCost_le hG hτ hτn hCτ
  have w₁ := h.isLeast.weights_le hG hσ hσn hCσ (by omega)
  have w₂ := h.isLeast.weights_le hG hτ hτn hCτ (by omega)
  have hw : (Carrier.blow hμ).weights = P.weights ∧ (Carrier.blow hν).weights = P.weights := by
    have hsum' : ∀ (q : Fin C.size → Prop) [DecidablePred q],
        ∑ d with q d, R.blownCount μ d + ∑ d with q d, R.blownCount ν d =
          2 * ∑ d with q d, P.count d := fun q _ => by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => hcnt d
    have a := hsum' C.IsBridge
    have b := hsum' fun d => C.kind d = .glued
    have c : ∑ d, R.blownCount μ d + ∑ d, R.blownCount ν d = 2 * ∑ d, P.count d := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => hcnt d
    simp only [weights, Carrier.blow_count, Prod.Lex.toLex_le_toLex] at w₁ w₂ ⊢
    simp only [toLex_inj, Prod.mk.injEq]
    omega
  have hleμ := h.pairSquares_le _ (h.isLeast.of_weights_eq hG hσ hσn hCσ (by omega) hw.1)
    hμN
  have hleν := h.pairSquares_le _ (h.isLeast.of_weights_eq hG hτ hτn hCτ (by omega) hw.2)
    hνN
  have hpair : ∀ d e, arcNumber (Carrier.blow hμ).arc d e + arcNumber (Carrier.blow hν).arc d e =
      2 * arcNumber P.arc d e := fun d e => by
    have e₁ : R.pairWeight x d e = arcNumber P.arc d e :=
      (Carrier.arcNumber_blownArc hx.toIsWeight d e).symm.trans
        (congrArg (fun Q : C.Pattern => arcNumber Q.arc d e) hP)
    refine (congrArg₂ (· + ·) (Carrier.arcNumber_blownArc hμ.toIsWeight d e)
      (Carrier.arcNumber_blownArc hν.toIsWeight d e)).trans ?_
    rw [← e₁]
    simp only [Carrier.pairWeight, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congrFun hsum ⟨d, i⟩
    simp only [Pi.add_apply] at this
    omega
  have hsq : ∀ d e, arcNumber (Carrier.blow hμ).arc d e = arcNumber P.arc d e := by
    let a := fun z : Fin C.size × Fin C.size => (arcNumber (Carrier.blow hμ).arc z.1 z.2 : ℤ)
    let c := fun z : Fin C.size × Fin C.size => (arcNumber P.arc z.1 z.2 : ℤ)
    have hzero : ∑ z, 2 * (a z - c z) ^ 2 ≤ 0 := by
      have e₁ : ∀ z : Fin C.size × Fin C.size, 2 * (a z - c z) ^ 2 = a z ^ 2 +
          (arcNumber (Carrier.blow hν).arc z.1 z.2 : ℤ) ^ 2 - 2 * c z ^ 2 := fun z => by
        have := hpair z.1 z.2
        simp only [a, c]
        rw [show (arcNumber (Carrier.blow hν).arc z.1 z.2 : ℤ) =
          2 * c z - a z by simp only [a, c]; omega]
        ring
      rw [Finset.sum_congr rfl fun z _ => e₁ z, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      simp only [pairSquares] at hleμ hleν
      simp only [a, c, Fintype.sum_prod_type]
      zify at hleμ hleν
      linarith
    intro d e
    have := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => by positivity).1
      (le_antisymm hzero (Finset.sum_nonneg fun z _ => by positivity)) (d, e) (Finset.mem_univ _)
    simp only [a, c, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, ne_eq, not_false_eq_true,
      pow_eq_zero_iff, sub_eq_zero, Nat.cast_inj] at this
    exact this
  refine eq_of_arcNumber (Carrier.isArcSystem_blownArc _) h.isNormal.isArcSystem
    (funext fun d => ?_) hsq
  calc (Carrier.blow hμ).count d
      = ∑ e, arcNumber (Carrier.blow hμ).arc d e := by
        rw [← Finset.card_fin ((Carrier.blow hμ).count d)]
        exact Finset.card_eq_sum_card_fiberwise fun i _ => Finset.mem_univ _
    _ = ∑ e, arcNumber P.arc d e := Finset.sum_congr rfl fun e _ => hsq d e
    _ = P.count d := by
        rw [← Finset.card_fin (P.count d)]
        exact (Finset.card_eq_sum_card_fiberwise fun i _ => Finset.mem_univ _).symm

/-- **An exchange in a best surface keeps it**: two sets of copies of non-zero class that make up
two copies of every point, no part of either of negative linear cost, are both the surface. -/
theorem IsBestSurface.blow_eq {s : Point P.count → Bool} (h : P.IsBestSurface s)
    (hG : C.IsGoodStage) {hA : IsArcSystem P.arc} {μ ν : Point P.count → ℕ}
    (hμ : (P.selfCarrier hA).SolvesMatching μ) (hν : (P.selfCarrier hA).SolvesMatching ν)
    (hsum : ∀ p, μ p + ν p = 2)
    {σ : Point (Carrier.blow hμ).count → Bool} (hσ : (Carrier.blow hμ).IsCoorientation σ)
    (hσn : ¬ C.IsNull ((Carrier.blow hμ).signedCount σ))
    (hCσ : ∀ k (hk : (Carrier.blow hμ).IsPartition k), 0 ≤ (part hk).linearCost)
    {τ : Point (Carrier.blow hν).count → Bool} (hτ : (Carrier.blow hν).IsCoorientation τ)
    (hτn : ¬ C.IsNull ((Carrier.blow hν).signedCount τ))
    (hCτ : ∀ k (hk : (Carrier.blow hν).IsPartition k), 0 ≤ (part hk).linearCost) :
    Carrier.blow hμ = P :=
  h.blow_eq_of_add hG (P.blow_one hA) hμ hν (funext fun p => (hsum p).symm)
    (h.isNormal.blow_self hμ) (h.isNormal.blow_self hν) hσ hσn hCσ hτ hτn hCτ

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
