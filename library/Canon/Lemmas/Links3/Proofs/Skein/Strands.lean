import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Curves
import Canon.Skein.Category.Basic.Core

/-!
# Circles and arcs between stops, and coloured ribbon graphs

`Canon.Skein.RibbonLevel.Strands` records how circles and arcs run between the places of coupons
and the ends on two faces, with the colours of all of them; `RibbonGraph` records how ribbons and
coupons are glued to each other. A system of circles and arcs is the same as a ribbon graph with
colours and with an order of its free bases on the two faces.

## Main definitions and result

* `Published3.Links.StrandGraph.ColouredRibbonGraph`: ribbon graphs with colours between two faces.
* `Published3.Links.StrandGraph.ribbonGraph`: the ribbon graph of a system of circles and arcs.
* `Published3.Links.StrandGraph.colouredGraph`: the same with its colours.
* `Published3.Links.StrandGraph.bijOn_colouredGraph`
-/

noncomputable section

open Set Canon Canon.Skein Canon.Skein.RibbonLevel

namespace Published3.Links.StrandGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The ends on the bottom (`false`) or top (`true`) side of a coupon, from left to right. -/
def side (l : CouponLabel κ Coupon) : Bool → List (TangleEnd κ)
  | false => l.bottom
  | true => l.top

/-- The places on the two sides of a coupon. -/
def sidePort (l : CouponLabel κ Coupon) : (Σ b, Fin (side l b).length) ≃ l.Port where
  toFun
    | ⟨false, k⟩ => .inl k
    | ⟨true, k⟩ => .inr k
  invFun
    | .inl k => ⟨false, k⟩
    | .inr k => ⟨true, k⟩
  left_inv := by rintro ⟨_ | _, k⟩ <;> rfl
  right_inv := by rintro (k | k) <;> rfl

variable (κ Coupon) in
/-- A coloured ribbon graph between a lower and an upper face. Its ribbons are coloured, and its
free bases are distributed over the two faces, on each of which they are listed in order. The label
of a coupon lists, for each of its sides, the colours of the strands at that side and whether they
run upwards there. -/
structure ColouredRibbonGraph where
  /-- The ribbon graph. -/
  graph : RibbonGraph
  /-- The colours of the ribbons. -/
  colour : Fin graph.ribbons → κ
  /-- What the coupons carry. -/
  label : Fin graph.coupons → CouponLabel κ Coupon
  /-- The number of free bases on the lower face. -/
  numBottom : ℕ
  /-- The number of free bases on the upper face. -/
  numTop : ℕ
  /-- The free bases on the lower face and those on the upper face. -/
  free : Fin numBottom ⊕ Fin numTop ≃ {b // graph.IsFree b}
  arity_eq : ∀ c b, graph.arity c b = (side (label c) b).length
  get_side : ∀ c b (k : Fin (graph.arity c b)),
    (side (label c) b).get (k.cast (arity_eq c b)) = (colour (graph.slot ⟨c, b, k⟩).1,
      (graph.up (graph.slot ⟨c, b, k⟩).1 == (graph.slot ⟨c, b, k⟩).2) ^^ b)

variable (K : Strands κ Coupon)

/-- The base of an arc that lies at a stop. The circles and the arcs are numbered together, the
circles first. -/
def stopBase (a : Stop K.label K.numBottom K.numTop) : Fin (K.numLoops + K.numEdges) × Bool :=
  if h : stopArrives K.bottom K.top a = true then (Fin.natAdd _ (K.head.symm ⟨a, h⟩), true)
  else (Fin.natAdd _ (K.tail.symm ⟨a, by simpa using h⟩), false)

variable {K}

/-- The base at the head of an arc is the one towards which its ribbon is directed. -/
theorem stopBase_head (i : Fin K.numEdges) : stopBase K (K.head i).1 = (Fin.natAdd _ i, true) := by
  rw [stopBase, dif_pos (K.head i).2]
  simp

/-- The base at the tail of an arc is the one from which its ribbon is directed. -/
theorem stopBase_tail (i : Fin K.numEdges) : stopBase K (K.tail i).1 = (Fin.natAdd _ i, false) := by
  rw [stopBase, dif_neg (by simp [(K.tail i).2])]
  simp

/-- The stops are the heads and the tails of the arcs. -/
theorem stop_cases (a : Stop K.label K.numBottom K.numTop) :
    (∃ i, a = (K.head i).1) ∨ ∃ i, a = (K.tail i).1 := by
  cases h : stopArrives K.bottom K.top a
  · exact .inr ⟨K.tail.symm ⟨a, h⟩, by simp⟩
  · exact .inl ⟨K.head.symm ⟨a, h⟩, by simp⟩

/-- Different stops have different bases. -/
theorem stopBase_injective : Function.Injective (stopBase K) := by
  intro a b h
  rcases stop_cases a with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases stop_cases b with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [stopBase_head, stopBase_tail, Prod.mk.injEq, Fin.natAdd_inj] at h
  · rw [h.1]
  · exact absurd h.2 (by simp)
  · exact absurd h.2 (by simp)
  · rw [h.1]

/-- The colours of the circles and the arcs, numbered together. -/
def strandColour (K : Strands κ Coupon) : Fin (K.numLoops + K.numEdges) → κ :=
  Fin.addCases K.loopColour K.edgeColour

/-- The colour at a stop is that of the arc there. -/
theorem stopEnd_fst (a : Stop K.label K.numBottom K.numTop) :
    (stopEnd K.bottom K.top a).1 = strandColour K (stopBase K a).1 := by
  rcases stop_cases a with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [stopBase_head, ← K.colour_head]
    simp [strandColour]
  · rw [stopBase_tail, ← K.colour_tail]
    simp [strandColour]

/-- An arc runs into a stop exactly when its ribbon is directed towards the base there. -/
theorem stopArrives_eq (a : Stop K.label K.numBottom K.numTop) :
    stopArrives K.bottom K.top a = (stopBase K a).2 := by
  rcases stop_cases a with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [stopBase_head, (K.head i).2]
  · rw [stopBase_tail, (K.tail i).2]

/-- The ribbon at a stop is an arc. -/
theorem numLoops_le_stopBase (a : Stop K.label K.numBottom K.numTop) :
    K.numLoops ≤ (stopBase K a).1.1 := by
  rcases stop_cases a with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [stopBase_head]
    exact Nat.le_add_right _ _
  · rw [stopBase_tail]
    exact Nat.le_add_right _ _

/-- Both bases of an arc lie at stops. -/
theorem exists_stopBase_eq (i : Fin K.numEdges) (e : Bool) :
    ∃ a, stopBase K a = (Fin.natAdd _ i, e) := by
  cases e
  exacts [⟨_, stopBase_tail i⟩, ⟨_, stopBase_head i⟩]

variable (K)

/-- The bases of arcs at the places of the coupons. -/
def placeBase :
    (Σ c b, Fin (side (K.label c) b).length) ↪ Fin (K.numLoops + K.numEdges) × Bool where
  toFun x := stopBase K (.inl ⟨x.1, sidePort _ x.2⟩)
  inj' := by
    rintro ⟨c, x⟩ ⟨d, y⟩ h
    have h := Sum.inl_injective (stopBase_injective h)
    obtain rfl : c = d := congrArg Sigma.fst h
    exact congrArg _ ((sidePort _).injective (eq_of_heq (Sigma.mk.inj h).2))

/-- The ribbon graph of a system of circles and arcs: its annuli are the circles, its other ribbons
are the arcs, all of them directed from their tails to their heads. -/
def ribbonGraph : RibbonGraph where
  ribbons := K.numLoops + K.numEdges
  coupons := K.numCoupons
  up _ := true
  closed r := decide (r.1 < K.numLoops)
  arity c b := (side (K.label c) b).length
  slot := placeBase K
  not_closed _ := decide_eq_false (not_lt.2 (numLoops_le_stopBase _))

/-- The bases at the ends on the two faces are free. -/
theorem isFree_ribbonGraph (x : Fin K.numBottom ⊕ Fin K.numTop) :
    (ribbonGraph K).IsFree (stopBase K (.inr x)) := by
  refine ⟨decide_eq_false (not_lt.2 (numLoops_le_stopBase _)), ?_⟩
  rintro ⟨y, hy⟩
  exact Sum.inl_ne_inr (stopBase_injective hy)

/-- The free bases are those at the ends on the two faces. -/
theorem bijective_freeBase : Function.Bijective fun x : Fin K.numBottom ⊕ Fin K.numTop =>
    (⟨stopBase K (.inr x), isFree_ribbonGraph K x⟩ : {b // (ribbonGraph K).IsFree b}) := by
  refine ⟨fun x y h => Sum.inr_injective (stopBase_injective (congrArg Subtype.val h)), ?_⟩
  rintro ⟨⟨r, e⟩, hr, hb⟩
  have hr' : K.numLoops ≤ r.1 := not_lt.1 (of_decide_eq_false hr)
  obtain ⟨a, ha⟩ := exists_stopBase_eq (K := K) ⟨r.1 - K.numLoops, by
    have : r.1 < K.numLoops + K.numEdges := r.2
    omega⟩ e
  have ha : stopBase K a = (r, e) := ha.trans (Prod.ext (Fin.ext (by simp; omega)) rfl)
  rcases a with ⟨c, p⟩ | x
  · exact absurd ⟨⟨c, (sidePort _).symm p⟩, (congrArg (fun p => stopBase K (.inl ⟨c, p⟩))
      ((sidePort _).apply_symm_apply p)).trans ha⟩ hb
  · exact ⟨x, Subtype.ext ha⟩

/-- The coloured ribbon graph of a system of circles and arcs. -/
def colouredGraph : ColouredRibbonGraph κ Coupon where
  graph := ribbonGraph K
  colour := strandColour K
  label := K.label
  numBottom := K.numBottom
  numTop := K.numTop
  free := Equiv.ofBijective _ (bijective_freeBase K)
  arity_eq _ _ := rfl
  get_side c b k := by
    have h : (side (K.label c) b).get k =
        stopEnd K.bottom K.top (.inl ⟨c, sidePort _ ⟨b, k⟩⟩) := by
      cases b <;> rfl
    refine h.trans (Prod.ext (stopEnd_fst _) ?_)
    have h2 := stopArrives_eq (K := K) (.inl ⟨c, sidePort _ ⟨b, k⟩⟩)
    show (stopEnd K.bottom K.top (.inl ⟨c, sidePort _ ⟨b, k⟩⟩)).2 =
      ((true == (stopBase K (.inl ⟨c, sidePort _ ⟨b, k⟩⟩)).2) ^^ b)
    rw [← h2]
    cases b
    · exact (by simp : ∀ x : Bool, x = ((true == x) ^^ false)) _
    · exact (by simp : ∀ x : Bool, x = ((true == !x) ^^ true)) _

private theorem val_eq_of_heq {X : Type*} {G G' : RibbonGraph} (h : G = G')
    {e : X ≃ {b // G.IsFree b}} {e' : X ≃ {b // G'.IsFree b}} (he : HEq e e') (x : X) :
    HEq (e x).1 (e' x).1 := by
  subst h
  cases he
  rfl

private theorem card_closed : Fintype.card {r // (ribbonGraph K).closed r = true} = K.numLoops := by
  refine (Fintype.card_congr (Equiv.ofBijective (fun i : Fin K.numLoops =>
    (⟨Fin.castAdd K.numEdges i, decide_eq_true i.2⟩ : {r // (ribbonGraph K).closed r = true}))
    ⟨fun i j h => Fin.castAdd_injective _ _ (congrArg Subtype.val h), ?_⟩)).symm.trans
    (Fintype.card_fin _)
  rintro ⟨r, hr⟩
  exact ⟨⟨r.1, of_decide_eq_true hr⟩, rfl⟩

/-- A system of circles and arcs is determined by its coloured ribbon graph. -/
private theorem colouredGraph_injective :
    Function.Injective (colouredGraph : Strands κ Coupon → ColouredRibbonGraph κ Coupon) := by
  intro K K' h
  have h1 : K.numLoops = K'.numLoops := by
    rw [← card_closed K, ← card_closed K']
    exact congrArg (fun D => Fintype.card {r // D.graph.closed r = true}) h
  have h2 : K.numLoops + K.numEdges = K'.numLoops + K'.numEdges :=
    congrArg (fun D => D.graph.ribbons) h
  have h3 : K.numCoupons = K'.numCoupons := congrArg (fun D => D.graph.coupons) h
  have h4 : K.numBottom = K'.numBottom := congrArg (fun D => D.numBottom) h
  have h5 : K.numTop = K'.numTop := congrArg (fun D => D.numTop) h
  obtain ⟨n, m, k, p, q, label, bottom, top, lc, ec, tail, head, ct, ch⟩ := K
  obtain ⟨n', m', k', p', q', label', bottom', top', lc', ec', tail', head', ct', ch'⟩ := K'
  obtain rfl : n = n' := h1
  obtain rfl : m = m' := Nat.add_left_cancel h2
  obtain rfl : k = k' := h3
  obtain rfl : p = p' := h4
  obtain rfl : q = q' := h5
  clear h2
  obtain ⟨hg, hc, hl, -, -, hf⟩ := ColouredRibbonGraph.mk.inj h
  obtain ⟨-, -, -, -, -, hp⟩ := RibbonGraph.mk.inj hg
  obtain rfl : label = label' := eq_of_heq hl
  let K : Strands κ Coupon := ⟨n, m, k, p, q, label, bottom, top, lc, ec, tail, head, ct, ch⟩
  let K' : Strands κ Coupon :=
    ⟨n, m, k, p, q, label, bottom', top', lc', ec', tail', head', ct', ch'⟩
  have hc : strandColour K = strandColour K' := eq_of_heq hc
  have hB : ∀ a : Stop label p q, stopBase K a = stopBase K' a := by
    rintro (⟨c, x⟩ | x)
    · have h := DFunLike.congr_fun (eq_of_heq hp) ⟨c, (sidePort _).symm x⟩
      rw [← (sidePort (label c)).apply_symm_apply x]
      exact h
    · exact eq_of_heq (val_eq_of_heq hg hf x)
  have hend : ∀ x : Fin p ⊕ Fin q, stopEnd bottom top (.inr x : Stop label p q) =
      stopEnd bottom' top' (.inr x : Stop label p q) := fun x => by
    refine Prod.ext ?_ ?_
    · exact (stopEnd_fst (K := K) (.inr x)).trans (by
        rw [hB, hc]
        exact (stopEnd_fst (K := K') (.inr x)).symm)
    · have h : stopArrives bottom top (.inr x : Stop label p q) =
          stopArrives bottom' top' (.inr x : Stop label p q) :=
        (stopArrives_eq (K := K) (.inr x)).trans ((congrArg Prod.snd (hB _)).trans
          (stopArrives_eq (K := K') (.inr x)).symm)
      rcases x with i | j
      · exact Bool.not_inj h
      · exact h
  obtain rfl : bottom = bottom' := funext fun i => hend (.inl i)
  obtain rfl : top = top' := funext fun i => hend (.inr i)
  obtain rfl : lc = lc' := funext fun i => by
    simpa [strandColour, K, K'] using congrFun hc (Fin.castAdd m i)
  obtain rfl : ec = ec' := funext fun i => by
    simpa [strandColour, K, K'] using congrFun hc (Fin.natAdd n i)
  obtain rfl : tail = tail' := Equiv.ext fun i => Subtype.ext <| stopBase_injective (K := K) <| by
    rw [hB (tail' i).1]
    exact (stopBase_tail (K := K) i).trans (stopBase_tail (K := K') i).symm
  obtain rfl : head = head' := Equiv.ext fun i => Subtype.ext <| stopBase_injective (K := K) <| by
    rw [hB (head' i).1]
    exact (stopBase_head (K := K) i).trans (stopBase_head (K := K') i).symm
  rfl

/-- An antitone family of Boolean values consists of values `true` followed by values `false`. -/
private theorem exists_eq_decide_lt {N : ℕ} {f : Fin N → Bool} (hf : Antitone f) :
    ∃ n m, N = n + m ∧ ∀ r, f r = decide (r.1 < n) := by
  classical
  have hex : ∃ n, ∀ h : n < N, f ⟨n, h⟩ = false := ⟨N, fun h => absurd h (lt_irrefl N)⟩
  have hle : Nat.find hex ≤ N := Nat.find_min' hex fun h => absurd h (lt_irrefl N)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨Nat.find hex, m, hm, fun r => ?_⟩
  by_cases h : r.1 < Nat.find hex
  · obtain ⟨_, h'⟩ := not_forall.1 (Nat.find_min hex h)
    rw [decide_eq_true h]
    simpa using h'
  · rw [decide_eq_false h]
    have hr := not_lt.1 h
    have hlt : Nat.find hex < N := hr.trans_lt r.2
    exact le_bot_iff.1 ((hf (show (⟨Nat.find hex, hlt⟩ : Fin N) ≤ r from hr)).trans
      (Nat.find_spec hex hlt).le)

/-- Coloured ribbon graphs with equal parts are equal. -/
private theorem mk_congr {N k p q : ℕ} {up closed : Fin N → Bool} {arity : Fin k → Bool → ℕ}
    {label : Fin k → CouponLabel κ Coupon} {colour colour' : Fin N → κ}
    {slot slot' : (Σ c b, Fin (arity c b)) ↪ Fin N × Bool} {nc nc'}
    {free : Fin p ⊕ Fin q ≃ {b // (⟨N, k, up, closed, arity, slot, nc⟩ : RibbonGraph).IsFree b}}
    {free' : Fin p ⊕ Fin q ≃ {b // (⟨N, k, up, closed, arity, slot', nc'⟩ : RibbonGraph).IsFree b}}
    {ha ha' hs hs'} (h : ∀ x, slot x = slot' x) (hf : ∀ x, (free x).1 = (free' x).1)
    (hc : ∀ r, colour r = colour' r) :
    (⟨⟨N, k, up, closed, arity, slot, nc⟩, colour, label, p, q, free, ha, hs⟩ :
      ColouredRibbonGraph κ Coupon) =
      ⟨⟨N, k, up, closed, arity, slot', nc'⟩, colour', label, p, q, free', ha', hs'⟩ := by
  obtain rfl : slot = slot' := DFunLike.ext _ _ h
  obtain rfl : colour = colour' := funext hc
  obtain rfl : free = free' := Equiv.ext fun x => Subtype.ext (hf x)
  rfl

private theorem exists_colouredGraph_eq {n m k p q : ℕ} {label : Fin k → CouponLabel κ Coupon}
    {colour : Fin (n + m) → κ} {arity : Fin k → Bool → ℕ}
    {slot : (Σ c b, Fin (arity c b)) ↪ Fin (n + m) × Bool} {nc}
    {free : Fin p ⊕ Fin q ≃ {b // (⟨n + m, k, fun _ => true, fun r => decide (r.1 < n),
      arity, slot, nc⟩ : RibbonGraph).IsFree b}} (ha : ∀ c b, arity c b = (side (label c) b).length)
    (hs) : ∃ K : Strands κ Coupon, colouredGraph K = ⟨⟨n + m, k, fun _ => true,
      fun r => decide (r.1 < n), arity, slot, nc⟩, colour, label, p, q, free, ha, hs⟩ := by
  obtain rfl : arity = fun c b => (side (label c) b).length := funext₂ ha
  let B : Stop label p q → Fin (n + m) × Bool :=
    Sum.elim (fun x => slot ⟨x.1, (sidePort _).symm x.2⟩) fun x => (free x).1
  let bottom : Fin p → TangleEnd κ := fun i =>
    (colour (free (.inl i)).1.1, !(free (.inl i)).1.2)
  let top : Fin q → TangleEnd κ := fun i => (colour (free (.inr i)).1.1, (free (.inr i)).1.2)
  have hinj : Function.Injective B := by
    rintro (⟨c, x⟩ | x) (⟨d, y⟩ | y) h
    · have h := slot.injective h
      obtain rfl : c = d := congrArg Sigma.fst h
      exact congrArg (fun z : (label c).Port => (Sum.inl ⟨c, z⟩ : Stop label p q))
        ((sidePort _).symm.injective (eq_of_heq (Sigma.mk.inj h).2))
    · exact absurd ⟨_, h⟩ (free y).2.2
    · exact absurd ⟨_, h.symm⟩ (free x).2.2
    · rw [free.injective (Subtype.ext h)]
  have hloop : ∀ a, n ≤ (B a).1.1 := by
    rintro (a | x)
    · exact not_lt.1 (of_decide_eq_false (nc _))
    · exact not_lt.1 (of_decide_eq_false (free x).2.1)
  have hsurj : ∀ b : Fin (n + m) × Bool, n ≤ b.1.1 → ∃ a, B a = b := fun b hb => by
    by_cases h : b ∈ range slot
    · obtain ⟨⟨c, x⟩, rfl⟩ := h
      exact ⟨.inl ⟨c, sidePort _ x⟩, congrArg (fun y => slot ⟨c, y⟩)
        ((sidePort (label c)).symm_apply_apply x)⟩
    · obtain ⟨x, hx⟩ := free.surjective ⟨b, decide_eq_false (not_lt.2 hb), h⟩
      exact ⟨.inr x, congrArg Subtype.val hx⟩
  have hside : ∀ c x, (label c).portEnd x = (colour (B (.inl ⟨c, x⟩)).1,
      (true == (B (.inl ⟨c, x⟩)).2) ^^ ((sidePort _).symm x).1) := fun c x => by
    rcases x with x | x
    · exact hs c false x
    · exact hs c true x
  have harr : ∀ a, stopArrives bottom top a = (B a).2 := by
    rintro (⟨c, x⟩ | x | x)
    · have h := congrArg Prod.snd (hside c x)
      rcases x with x | x
      · exact h.trans ((by simp : ∀ z : Bool, ((true == z) ^^ false) = z) _)
      · exact (congrArg (!·) h).trans ((by simp : ∀ z : Bool, (!((true == z) ^^ true)) = z) _)
    · exact Bool.not_not _
    · rfl
  have hend : ∀ a, (stopEnd bottom top a).1 = colour (B a).1 := by
    rintro (⟨c, x⟩ | x | x)
    · exact congrArg Prod.fst (hside c x)
    · rfl
    · rfl
  have hf : ∀ e : Bool, ∃ f : Fin m ≃ {a // stopArrives bottom top a = e},
      ∀ i, B (f i).1 = (Fin.natAdd n i, e) := fun e => by
    choose a ha using fun i : Fin m => hsurj (Fin.natAdd n i, e) (Nat.le_add_right _ _)
    refine ⟨Equiv.ofBijective (fun i => ⟨a i, by rw [harr, ha]⟩) ⟨fun i j h => ?_, ?_⟩, ha⟩
    · have h := congrArg B (congrArg Subtype.val h)
      simp only [ha, Prod.mk.injEq, Fin.natAdd_inj] at h
      exact h.1
    · rintro ⟨b, hb⟩
      have h1 := hloop b
      refine ⟨⟨(B b).1.1 - n, by have := (B b).1.2; omega⟩, Subtype.ext (hinj ?_)⟩
      rw [ha]
      exact Prod.ext (Fin.ext (by simp; omega)) (hb.symm.trans (harr b))
  obtain ⟨tail, htail⟩ := hf false
  obtain ⟨head, hhead⟩ := hf true
  let K : Strands κ Coupon := ⟨n, m, k, p, q, label, bottom, top, fun i => colour (Fin.castAdd m i),
    fun i => colour (Fin.natAdd n i), tail, head, fun i => by rw [hend, htail],
    fun i => by rw [hend, hhead]⟩
  have hK : ∀ a : Stop label p q, stopBase K a = B a := fun a => by
    rcases stop_cases (K := K) a with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (stopBase_head i).trans (hhead i).symm
    · exact (stopBase_tail i).trans (htail i).symm
  refine ⟨K, mk_congr (fun x => (hK _).trans ?_) (fun x => hK _) fun r => ?_⟩
  · exact congrArg (fun y => slot ⟨x.1, y⟩) ((sidePort (label x.1)).symm_apply_apply x.2)
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) r <;> simp [strandColour, K]

/-- **Coloured ribbon graphs.** Systems of circles and arcs between the places of coupons and the
ends on two faces correspond, each to its coloured ribbon graph, to the coloured ribbon graphs whose
ribbons are all directed towards their second bases and whose annuli are listed before their other
ribbons. Every ribbon graph gets this form when its ribbons are renumbered and some of them are
parametrised in the opposite direction. -/
theorem bijOn_colouredGraph :
    BijOn (colouredGraph : Strands κ Coupon → ColouredRibbonGraph κ Coupon) univ
      {D | (∀ r, D.graph.up r = true) ∧ Antitone D.graph.closed} := by
  refine ⟨fun K _ => ⟨fun _ => rfl, fun (r s : Fin (K.numLoops + K.numEdges)) h => ?_⟩,
    colouredGraph_injective.injOn, ?_⟩
  · show decide (s.1 < K.numLoops) ≤ decide (r.1 < K.numLoops)
    by_cases hs : s.1 < K.numLoops
    · rw [decide_eq_true (lt_of_le_of_lt (Fin.le_def.1 h) hs)]
      exact le_top
    · rw [decide_eq_false hs]
      exact bot_le
  rintro ⟨⟨N, k, up, closed, arity, slot, nc⟩, colour, label, p, q, free, ha, hs⟩ ⟨hup, hcl⟩
  obtain rfl : up = fun _ => true := funext hup
  obtain ⟨n, m, rfl, hc⟩ := exists_eq_decide_lt hcl
  obtain rfl : closed = fun r => decide (r.1 < n) := funext hc
  obtain ⟨K, hK⟩ := exists_colouredGraph_eq ha hs
  exact ⟨K, mem_univ K, hK⟩

end Published3.Links.StrandGraph

end
