/-
Labels on the lines of a planar word that are constant along its strands.
-/
import Canon.Lemmas.BarNatan.ThroughClass
import Canon.Lemmas.RefinedNotions.Satellite.WordArcs

/-!
# Labels on a planar word

The points of the lines between the pieces of a planar word get labels that are constant along the
strands.  They are the same as labels of the arcs and of the closed curves of its diagram.

## Main definitions

* `RefinedNotions.IsConstant`: labels at the ends of arcs.
* `RefinedNotions.IsWordLabelling`: labels on the lines of a word.

## Main results

* `RefinedNotions.IsWordLabelling.isConstant`: the labels of the arcs.
* `RefinedNotions.exists_isWordLabelling`: labels of arcs and closed curves come from the lines.
-/

open BarNatan FoamCat

namespace RefinedNotions

variable {S : Type*}

/-- The labels at the edge of a square whose `a` points below have the labels `x` and whose `b`
points above have the labels `y`. -/
def edgeLabel (a b : ℕ) (x y : ℕ → S) (q : ℕ) : S :=
  if q < a then x q else y (a + b - 1 - q)

/-- Labels at the edge of a square and at the crossings in it. -/
def arcLabel {N : ℕ} (a b : ℕ) (x y : ℕ → S) (φ : Fin N → Fin 4 → S) :
    ArcEnd (Fin N) (fun _ => 4) (a + b) → S :=
  Sum.elim (fun q => edgeLabel a b x y q) fun z => φ z.1 z.2

/-- Labels that are the same at the two ends of every arc. -/
def IsConstant {N a b : ℕ} (A : ArcDiagram (Fin N) (fun _ => 4) (a + b)) (x y : ℕ → S)
    (φ : Fin N → Fin 4 → S) : Prop :=
  ∀ z, arcLabel a b x y φ (A.pair z) = arcLabel a b x y φ z

/-- The number of points on the line `j` of a word with `n` strands below, counted from the top. -/
def lineWidth : ℕ → List PlanarPiece → ℕ → ℕ
  | n, [], _ => n
  | n, p :: w, j => if j = w.length + 1 then n else lineWidth (p.after n) w j

/-- Labels `F` on the lines of a word, counted from the top, and `φ` at its crossings, that are
constant along its pieces. -/
def IsWordLabelling (F : ℕ → ℕ → S) : (n : ℕ) → (w : List PlanarPiece) → Fits n w →
    (Fin (wordCrossings w) → Fin 4 → S) → Prop
  | _, [], _, _ => True
  | n, p :: w, h, φ =>
    IsConstant (pieceArcs p h.1) (F (w.length + 1)) (F w.length)
        (fun c => φ (Fin.castAdd (wordCrossings w) c)) ∧
      IsWordLabelling F (p.after n) w h.2 fun c => φ (Fin.natAdd p.crossings c)

/-! ### Stacks -/

theorem edgeLabel_of_lt {a b : ℕ} {x y : ℕ → S} {q : ℕ} (h : q < a) : edgeLabel a b x y q = x q :=
  if_pos h

theorem edgeLabel_of_le {a b : ℕ} {x y : ℕ → S} {q j : ℕ} (h : a ≤ q) (hj : a + b - 1 - q = j) :
    edgeLabel a b x y q = y j :=
  (if_neg (not_lt.2 h)).trans (by rw [hj])

/-- The labels at the marked points of a stack, where `x`, `y` and `z` are the labels below, between
and above its two parts. -/
def stackLabel (a b c : ℕ) (x y z : ℕ → S) (k : ℕ × ℕ) : S :=
  if k.1 = 0 then edgeLabel a c x z k.2 else if k.1 = 1 then edgeLabel b c y z k.2
  else edgeLabel a b x y k.2

/-- The marked points of a stack together with those of its two parts. -/
abbrev StackEnd (a b c m l : ℕ) : Type :=
  ArcDiagram.SubstEnd (Fin 2) (stackSizes a b c) (a + c) (fun i => Fin (![m, l] i)) fun _ _ => 4

section Stack

variable {a b c m l : ℕ} {W : ArcDiagram (Fin m) (fun _ => 4) (b + c)}
  {P : ArcDiagram (Fin l) (fun _ => 4) (a + b)} (x y z : ℕ → S) (φ : Fin m → Fin 4 → S)
  (ψ : Fin l → Fin 4 → S)

theorem stackLabel_stackPair (u : ArcEnd (Fin 2) (stackSizes a b c) (a + c)) :
    stackLabel a b c x y z (stackKey a b c (stackPair a b c u)) =
      stackLabel a b c x y z (stackKey a b c u) := by
  rw [stackKey_stackPair]
  generalize stackKey a b c u = k, stackKey_bounds a b c u = hk
  obtain ⟨i, q⟩ := k
  rcases hk with ⟨hi, hq⟩ | ⟨hi, hq⟩ | ⟨hi, hq⟩ <;> simp only at hi hq <;> subst hi
  · rcases lt_or_ge q a with h | h
    · have e : edgeLabel a b x y q = edgeLabel a c x z q := by
        rw [edgeLabel_of_lt h, edgeLabel_of_lt h]
      simpa [h, stackLabel] using e
    · have e : edgeLabel b c y z (b + (q - a)) = edgeLabel a c x z q := by
        rw [edgeLabel_of_le h rfl]
        exact edgeLabel_of_le (by omega) (by omega)
      simpa [not_lt.2 h, stackLabel] using e
  · rcases lt_or_ge q b with h | h
    · have e : edgeLabel a b x y (a + (b - 1 - q)) = edgeLabel b c y z q := by
        rw [edgeLabel_of_lt h]
        exact edgeLabel_of_le (by omega) (by omega)
      simpa [h, stackLabel] using e
    · have e : edgeLabel a c x z (a + (q - b)) = edgeLabel b c y z q := by
        rw [edgeLabel_of_le h rfl]
        exact edgeLabel_of_le (by omega) (by omega)
      simpa [not_lt.2 h, stackLabel] using e
  · rcases lt_or_ge q a with h | h
    · have e : edgeLabel a c x z q = edgeLabel a b x y q := by
        rw [edgeLabel_of_lt h, edgeLabel_of_lt h]
      simpa [h, stackLabel] using e
    · have e : edgeLabel b c y z (a + b - 1 - q) = edgeLabel a b x y q := by
        rw [edgeLabel_of_le h rfl]
        exact edgeLabel_of_lt (by omega)
      simpa [not_lt.2 h, stackLabel] using e

/-- The labels at the marked points of the two parts of a stack. -/
def partLabel : ∀ i : Fin 2, ArcEnd (Fin (![m, l] i)) (fun _ => 4) (stackSizes a b c i) → S
  | ⟨0, _⟩ => arcLabel b c y z φ
  | ⟨1, _⟩ => arcLabel a b x y ψ

/-- The labels at all marked points of a stack and of its two parts. -/
def substLabel : StackEnd a b c m l → S :=
  Sum.elim (fun u => stackLabel a b c x y z (stackKey a b c u)) fun u =>
    partLabel x y z φ ψ u.1 u.2

variable {x y z φ ψ}

theorem substLabel_arc (hW : IsConstant W y z φ) (hP : IsConstant P x y ψ)
    (u : StackEnd a b c m l) :
    substLabel x y z φ ψ (ArcDiagram.substArc (stackArcs a b c) (stackParts W P) u) =
      substLabel x y z φ ψ u := by
  rcases u with u | ⟨⟨i, hi⟩, u⟩
  · exact stackLabel_stackPair x y z u
  · match i, hi, u with
    | 0, _, u => exact hW u
    | 1, _, u => exact hP u

theorem substLabel_seam (u : StackEnd a b c m l) :
    substLabel x y z φ ψ (ArcDiagram.substSeam u) = substLabel x y z φ ψ u := by
  have h : ∀ i p, partLabel x y z φ ψ i (Sum.inl p) =
      stackLabel a b c x y z (stackKey a b c (Sum.inr ⟨i, p⟩))
    | ⟨0, _⟩, _ => rfl
    | ⟨1, _⟩, _ => rfl
  rcases u with (q | ⟨i, p⟩) | ⟨i, (p | u)⟩
  · rfl
  · exact h i p
  · exact (h i p).symm
  · rfl

/-- The labels at the ends of a stack. -/
theorem arcLabel_eq_substLabel {χ : Fin (l + m) → Fin 4 → S}
    (h0 : ∀ q, χ (Fin.natAdd l q) = φ q) (h1 : ∀ q, χ (Fin.castAdd m q) = ψ q)
    (v : ArcEnd (Fin (l + m)) (fun _ => 4) (a + c)) :
    arcLabel a c x z χ v = substLabel x y z φ ψ (ArcDiagram.substIncl
      (ArcDiagram.reindexEndSymm (ks := fun _ => 4) (pieceSlots m l) v) : StackEnd a b c m l) := by
  rcases v with q | ⟨k, d⟩
  · rfl
  · obtain ⟨⟨⟨i, hi⟩, q⟩, rfl⟩ := (pieceSlots m l).surjective k
    refine Eq.trans ?_ (congrArg (fun w : Σ i : Fin 2, Fin (![m, l] i) =>
      partLabel x y z φ ψ w.1 (Sum.inr ⟨w.2, d⟩)) ((pieceSlots m l).symm_apply_apply _).symm)
    match i, hi, q with
    | 0, _, q => exact congrFun (h0 q) d
    | 1, _, q => exact congrFun (h1 q) d

/-- The labels of a stack are constant when those of its parts are, and each label in it is one at
its ends or belongs to a closed curve. -/
theorem isConstant_stack (hW : IsConstant W y z φ) (hP : IsConstant P x y ψ)
    {χ : Fin (l + m) → Fin 4 → S} (h0 : ∀ q, χ (Fin.natAdd l q) = φ q)
    (h1 : ∀ q, χ (Fin.castAdd m q) = ψ q) :
    IsConstant (N := l + m)
        (((stackArcs a b c).subst (stackParts W P)).reindex (pieceSlots m l)) x z χ ∧
      ∃ T : Finset S,
        T.card ≤ Fintype.card (ArcDiagram.SubstLoop (stackArcs a b c) (stackParts W P)) ∧
        ∀ u : StackEnd a b c m l, substLabel x y z φ ψ u ∈ T ∨
          ∃ v, arcLabel a c x z χ v = substLabel x y z φ ψ u := by
  classical
  let D := stackArcs a b c
  let E := stackParts W P
  let e := pieceSlots m l
  let L : StackEnd a b c m l → S := substLabel x y z φ ψ
  have hr : ∀ {u v}, (curveSetoid (ArcDiagram.substArc_involutive D E)
      ArcDiagram.substSeam_involutive).r u v → L u = L v := fun h =>
    apply_eq_of_curveSetoid _ _ L (substLabel_arc hW hP) substLabel_seam h
  have hE := arcLabel_eq_substLabel (a := a) (b := b) (c := c) (x := x) (y := y) (z := z) h0 h1
  refine ⟨fun v => ?_, ?_⟩
  · rw [hE, hE]
    refine (congrArg (fun w => L (ArcDiagram.substIncl w))
      (ArcDiagram.reindexEndSymm_reindexEnd e _)).trans ?_
    refine (congrArg L (ArcDiagram.substIncl_subst_pair D E _)).trans (hr ?_)
    exact (curveSetoid _ _).trans (curveSetoid_iterate_throughStep _ _ _ _)
      (curveSetoid_arc _ _ _)
  · refine ⟨Finset.univ.image fun k : ArcDiagram.SubstLoop D E =>
      Quotient.lift L (fun _ _ h => hr h) k.1, Finset.card_image_le, fun u => ?_⟩
    by_cases hu : ∀ v, Quotient.mk (curveSetoid (ArcDiagram.substArc_involutive D E)
        ArcDiagram.substSeam_involutive) v = ⟦u⟧ → ArcDiagram.substSeam v ≠ v
    · exact Or.inl (Finset.mem_image.2 ⟨⟨⟦u⟧, hu⟩, Finset.mem_univ _, rfl⟩)
    · push Not at hu
      obtain ⟨v, hv, hv'⟩ := hu
      obtain ⟨w, rfl⟩ : ∃ w, v = ArcDiagram.substIncl w := by
        rcases v with (q | ⟨i, p⟩) | ⟨i, (p | ⟨k, d⟩)⟩
        · exact ⟨Sum.inl q, rfl⟩
        · exact absurd hv' Sum.inr_ne_inl
        · exact absurd hv' Sum.inl_ne_inr
        · exact ⟨Sum.inr ⟨⟨i, k⟩, d⟩, rfl⟩
      exact Or.inr ⟨ArcDiagram.reindexEnd e w, ((hE _).trans (congrArg
        (fun w => L (ArcDiagram.substIncl w)) (ArcDiagram.reindexEndSymm_reindexEnd e w))).trans
          (hr (Quotient.exact hv))⟩

/-- Labels at all marked points of a stack come from labels between its two parts. -/
theorem exists_eq_substLabel [Nonempty S] {Φ : StackEnd a b c m l → S}
    (hΦ : ∀ u, Φ (ArcDiagram.substArc (stackArcs a b c) (stackParts W P) u) = Φ u)
    (hΦ' : ∀ u, Φ (ArcDiagram.substSeam u) = Φ u)
    (hF : ∀ u, Φ (ArcDiagram.substIncl u) =
      substLabel x x z φ ψ (ArcDiagram.substIncl u : StackEnd a b c m l)) :
    ∃ y, (∀ u, Φ u = substLabel x y z φ ψ u) ∧
      ∀ q (hq : q < b), y q = Φ (Sum.inl (Sum.inr ⟨0, ⟨q, Nat.lt_add_right c hq⟩⟩)) := by
  classical
  let y : ℕ → S := fun q => if hq : q < b then
    Φ (Sum.inl (Sum.inr ⟨0, ⟨q, Nat.lt_add_right c hq⟩⟩)) else Classical.arbitrary S
  have hy : ∀ q (hq : q < b), y q = Φ (Sum.inl (Sum.inr ⟨0, ⟨q, Nat.lt_add_right c hq⟩⟩)) :=
    fun q hq => dif_pos hq
  let L : StackEnd a b c m l → S := substLabel x y z φ ψ
  have hP : ∀ v, Φ (Sum.inl (stackPair a b c v)) = L (Sum.inl (stackPair a b c v)) →
      Φ (Sum.inl v) = L (Sum.inl v) :=
    fun v h => (hΦ (Sum.inl v)).symm.trans (h.trans (stackLabel_stackPair x y z v))
  have hq : ∀ q, Φ (Sum.inl (Sum.inl q)) = L (Sum.inl (Sum.inl q)) := fun q => hF (Sum.inl q)
  have h0 : ∀ q (hq : q < b), Φ (Sum.inl (Sum.inr ⟨0, ⟨q, Nat.lt_add_right c hq⟩⟩)) =
      L (Sum.inl (Sum.inr ⟨0, ⟨q, Nat.lt_add_right c hq⟩⟩)) := fun q hq =>
    (hy q hq).symm.trans (edgeLabel_of_lt hq).symm
  have hD : ∀ v, Φ (Sum.inl v) = L (Sum.inl v) := by
    rintro (q | ⟨⟨i, hi⟩, p⟩)
    · exact hq q
    · match i, hi, p with
      | 0, _, p =>
        by_cases h : (p : ℕ) < b
        · exact h0 p h
        · refine hP _ ?_
          simp only [stackPair, dif_neg h]
          exact hq _
      | 1, _, p =>
        refine hP _ ?_
        by_cases h : (p : ℕ) < a
        · simp only [stackPair, dif_pos h]
          exact hq _
        · simp only [stackPair, dif_neg h]
          have hp : (p : ℕ) < a + b := p.isLt
          exact h0 _ (by omega)
  refine ⟨y, ?_, hy⟩
  rintro (v | ⟨i, (p | ⟨k, d⟩)⟩)
  · exact hD v
  · exact (hΦ' (Sum.inl (Sum.inr ⟨i, p⟩))).trans
      ((hD (Sum.inr ⟨i, p⟩)).trans (substLabel_seam (Sum.inl (Sum.inr ⟨i, p⟩))).symm)
  · refine (hF (Sum.inr ⟨⟨i, k⟩, d⟩)).trans ?_
    obtain ⟨i, hi⟩ := i
    match i, hi, k with
    | 0, _, _ => rfl
    | 1, _, _ => rfl

/-- Labels that are constant along a stack come from labels between its two parts, which may be
given on the closed curves. -/
theorem exists_isConstant_stack [Nonempty S] {χ : Fin (l + m) → Fin 4 → S}
    (h : IsConstant (N := l + m)
      (((stackArcs a b c).subst (stackParts W P)).reindex (pieceSlots m l)) x z χ) {U : Finset S}
    (hU : U.card ≤ Fintype.card (ArcDiagram.SubstLoop (stackArcs a b c) (stackParts W P))) :
    ∃ y : ℕ → S, IsConstant W y z (fun q => χ (Fin.natAdd l q)) ∧
      IsConstant P x y (fun q => χ (Fin.castAdd m q)) ∧ ∀ s ∈ U, ∃ q < b, y q = s := by
  classical
  let D := stackArcs a b c
  let E := stackParts W P
  let e := pieceSlots m l
  let ζ : StackEnd a b c m l → S :=
    substLabel x x z (fun q => χ (Fin.natAdd l q)) fun q => χ (Fin.castAdd m q)
  have hE : ∀ v, arcLabel a c x z χ (ArcDiagram.reindexEnd e v) = ζ (ArcDiagram.substIncl v) :=
    fun v => (arcLabel_eq_substLabel (fun _ => rfl) (fun _ => rfl) _).trans
      (congrArg (fun w => ζ (ArcDiagram.substIncl w)) (ArcDiagram.reindexEndSymm_reindexEnd e v))
  have hζ : ∀ u, ArcDiagram.substSeam u = u →
      ζ (through (ArcDiagram.substArc D E) ArcDiagram.substSeam u) = ζ u := by
    intro u hu
    obtain ⟨v, rfl⟩ : ∃ v, u = ArcDiagram.substIncl v := by
      rcases u with (q | ⟨i, p⟩) | ⟨i, (p | ⟨k, d⟩)⟩
      · exact ⟨Sum.inl q, rfl⟩
      · exact absurd hu Sum.inr_ne_inl
      · exact absurd hu Sum.inl_ne_inr
      · exact ⟨Sum.inr ⟨⟨i, k⟩, d⟩, rfl⟩
    rw [← ArcDiagram.substIncl_subst_pair, ← hE, ← hE]
    exact (congrArg (fun w => arcLabel a c x z χ (ArcDiagram.reindexEnd e ((D.subst E).pair w)))
      (ArcDiagram.reindexEndSymm_reindexEnd e v).symm).trans (h (ArcDiagram.reindexEnd e v))
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le
    ((Fintype.card_coe U).trans_le hU)
  let M : Quotient (curveSetoid (ArcDiagram.substArc_involutive D E)
      ArcDiagram.substSeam_involutive) → S := fun k =>
    if hk : ∃ s : U, (ι s).1 = k then (hk.choose : S) else Classical.arbitrary S
  have hM : ∀ s : U, M (ι s).1 = s := by
    intro s
    have hk : ∃ t : U, (ι t).1 = (ι s).1 := ⟨s, rfl⟩
    show (if hk : ∃ t : U, (ι t).1 = (ι s).1 then (hk.choose : S) else Classical.arbitrary S) = s
    rw [dif_pos hk]
    exact congrArg Subtype.val (ι.injective (Subtype.ext hk.choose_spec))
  obtain ⟨Φ, h1, h2, h3, h4⟩ := exists_curve_extension (ArcDiagram.substArc_involutive D E)
    ArcDiagram.substSeam_involutive ζ hζ M
  have h5 : ∀ u, Φ (ArcDiagram.substIncl u) = ζ (ArcDiagram.substIncl u) := fun u =>
    h3 _ (ArcDiagram.substSeam_substIncl (ls := fun _ _ => 4) u)
  obtain ⟨y, hy, hy'⟩ := exists_eq_substLabel h1 h2 h5
  refine ⟨y, fun u => ?_, fun u => ?_, fun s hs => ?_⟩
  · exact (hy (Sum.inr ⟨0, W.pair u⟩)).symm.trans
      ((h1 (Sum.inr ⟨0, u⟩)).trans (hy (Sum.inr ⟨0, u⟩)))
  · exact (hy (Sum.inr ⟨1, P.pair u⟩)).symm.trans
      ((h1 (Sum.inr ⟨1, u⟩)).trans (hy (Sum.inr ⟨1, u⟩)))
  · let R := curveSetoid (ArcDiagram.substArc_involutive D E) ArcDiagram.substSeam_involutive
    obtain ⟨u, hu⟩ := Quotient.exists_rep (ι ⟨s, hs⟩).1
    have hu' : ∀ v, R.r v u → ArcDiagram.substSeam v ≠ v := fun v hv =>
      (ι ⟨s, hs⟩).2 v ((Quotient.sound hv).trans hu)
    have hs' : ∀ v, R.r v u → Φ v = s := fun v hv => (apply_eq_of_curveSetoid _ _ Φ h1 h2 hv).trans
      ((h4 u hu').trans ((congrArg M hu).trans (hM ⟨s, hs⟩)))
    have hlow : ∀ q (hq : q < b), R.r (Sum.inl (Sum.inr ⟨0, ⟨q, Nat.lt_add_right c hq⟩⟩)) u →
        ∃ q < b, y q = s := fun q hq hv => ⟨q, hq, (hy' q hq).trans (hs' _ hv)⟩
    have hout : ∀ q, ¬ R.r (Sum.inl (Sum.inl q)) u := fun q hv => hu' _ hv rfl
    have harc : ∀ v, R.r (Sum.inl v) u → R.r (Sum.inl (stackPair a b c v)) u := fun v hv =>
      R.trans (curveSetoid_arc _ _ (Sum.inl v)) hv
    have key : ∀ v, R.r (Sum.inl v) u → ∃ q < b, y q = s := by
      rintro (q | ⟨⟨i, hi⟩, p⟩) hv
      · exact absurd hv (hout q)
      · have hv' := harc _ hv
        match i, hi, p with
        | 0, _, p =>
          by_cases h : (p : ℕ) < b
          · exact hlow p h hv
          · simp only [stackPair, dif_neg h] at hv'
            exact absurd hv' (hout _)
        | 1, _, p =>
          by_cases h : (p : ℕ) < a
          · simp only [stackPair, dif_pos h] at hv'
            exact absurd hv' (hout _)
          · simp only [stackPair, dif_neg h] at hv'
            have hp : (p : ℕ) < a + b := p.isLt
            exact hlow _ (by omega) hv'
    rcases u with v | ⟨i, (p | k)⟩
    · exact key v (R.refl _)
    · exact key (Sum.inr ⟨i, p⟩) (curveSetoid_seam (ArcDiagram.substArc_involutive D E)
        ArcDiagram.substSeam_involutive (Sum.inr ⟨i, Sum.inl p⟩))
    · exact absurd rfl (hu' _ (R.refl _))

end Stack

/-- The labels of a flat diagram. -/
theorem isConstant_flatArcs {a b : ℕ} (D : TemperleyLiebB.Diagram a b) {x y : ℕ → S}
    {φ : Fin 0 → Fin 4 → S} : IsConstant (flatArcs D) x y φ ↔
      ∀ u, Sum.elim (fun i : Fin a => x i) (fun j : Fin b => y j) (D.1 u) =
        Sum.elim (fun i : Fin a => x i) (fun j : Fin b => y j) u := by
  have key : ∀ u, edgeLabel a b x y (boundaryEquiv a b u) =
      Sum.elim (fun i : Fin a => x i) (fun j : Fin b => y j) u := by
    rintro (i | j)
    · exact if_pos i.isLt
    · have h : ((boundaryEquiv a b (Sum.inr j) : Fin (a + b)) : ℕ) = a + (b - 1 - j) := by
        simp [boundaryEquiv, Fin.val_rev]
        omega
      have := j.isLt
      rw [h]
      exact edgeLabel_of_le (by omega) (by omega)
  have hp : ∀ u, (flatArcs D).pair (Sum.inl (boundaryEquiv a b u)) =
      Sum.inl (boundaryEquiv a b (D.1 u)) := by
    intro u
    show Sum.inl (boundaryEquiv a b (D.1 ((boundaryEquiv a b).symm (boundaryEquiv a b u)))) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨fun h u => ?_, fun hD => ?_⟩
  · have h' := h (Sum.inl (boundaryEquiv a b u))
    rw [hp] at h'
    exact (key _).symm.trans (Eq.trans h' (key u))
  · rintro (q | ⟨i, p⟩)
    · obtain ⟨u, rfl⟩ := (boundaryEquiv a b).surjective q
      rw [hp]
      exact (key _).trans ((hD u).trans (key u).symm)
    · exact i.elim0

/-- The loops of the diagram of a word: those of the rest of the word and the closed curves that its
first piece creates. -/
theorem loops_planarArcs_cons {n : ℕ} {p : PlanarPiece} {w : List PlanarPiece}
    (h : Fits n (p :: w)) : (planarArcs n (p :: w) h).loops = (planarArcs (p.after n) w h.2).loops +
      Fintype.card (ArcDiagram.SubstLoop (stackArcs n (p.after n) (wordAfter (p.after n) w))
        (stackParts (planarArcs (p.after n) w h.2) (pieceArcs p h.1))) := by
  have hP : (pieceArcs p h.1).loops = 0 := by
    rcases p with _ | _ | _ <;> rfl
  show 0 + ∑ i, (stackParts (planarArcs (p.after n) w h.2) (pieceArcs p h.1) i).loops + _ = _
  rw [Fin.sum_univ_two, zero_add]
  exact congrArg (· + _) ((congrArg (_ + ·) hP).trans (add_zero _))

/-- **Labels on the lines are labels of the arcs and of the closed curves.** -/
theorem IsWordLabelling.isConstant {F : ℕ → ℕ → S} : ∀ {n : ℕ} {w : List PlanarPiece}
    {h : Fits n w} {φ : Fin (wordCrossings w) → Fin 4 → S}, IsWordLabelling F n w h φ →
      IsConstant (planarArcs n w h) (F w.length) (F 0) φ ∧
        ∃ T : Finset S, T.card ≤ (planarArcs n w h).loops ∧
          ∀ j ≤ w.length, ∀ a < lineWidth n w j, F j a ∈ T ∨
            ∃ z, arcLabel n (wordAfter n w) (F w.length) (F 0) φ z = F j a
  | n, [], _, _, _ => by
    refine ⟨(isConstant_flatArcs _).2 (by rintro (i | i) <;> rfl), ∅, le_rfl, fun j hj a ha => ?_⟩
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    exact Or.inr ⟨Sum.inl ⟨a, Nat.lt_add_right _ ha⟩, edgeLabel_of_lt ha⟩
  | n, p :: w, h, φ, ⟨h1, h2⟩ => by
    classical
    obtain ⟨hW, T, hT, hT'⟩ := IsWordLabelling.isConstant h2
    obtain ⟨hc, U, hU, hU'⟩ := isConstant_stack hW h1 (χ := φ) (fun _ => rfl) fun _ => rfl
    refine ⟨hc, T ∪ U, (Finset.card_union_le _ _).trans ?_, fun j hj a ha => ?_⟩
    · have := loops_planarArcs_cons h
      omega
    · by_cases hjw : j = w.length + 1
      · rw [lineWidth, if_pos hjw] at ha
        exact Or.inr ⟨Sum.inl ⟨a, Nat.lt_add_right _ ha⟩, by
          rw [hjw]
          exact edgeLabel_of_lt ha⟩
      · rw [lineWidth, if_neg hjw] at ha
        have hj' : j ≤ w.length := by
          rw [List.length_cons] at hj
          omega
        rcases hT' j hj' a ha with h' | ⟨z, hz⟩
        · exact Or.inl (Finset.mem_union_left _ h')
        · rw [← hz]
          exact (hU' (Sum.inr ⟨0, z⟩)).imp_left (Finset.mem_union_right _)

/-- Only the labels at the points of the square matter. -/
theorem IsConstant.congr {N a b : ℕ} {A : ArcDiagram (Fin N) (fun _ => 4) (a + b)}
    {x x' y y' : ℕ → S} {φ : Fin N → Fin 4 → S} (h : IsConstant A x y φ)
    (hx : ∀ q < a, x q = x' q) (hy : ∀ q < b, y q = y' q) : IsConstant A x' y' φ := by
  have key : ∀ z, arcLabel a b x y φ z = arcLabel a b x' y' φ z := by
    rintro (q | z)
    · show edgeLabel a b x y q = edgeLabel a b x' y' q
      rcases lt_or_ge (q : ℕ) a with hq | hq
      · rw [edgeLabel_of_lt hq, edgeLabel_of_lt hq, hx _ hq]
      · have := q.isLt
        rw [edgeLabel_of_le hq rfl, edgeLabel_of_le hq rfl, hy _ (by omega)]
    · rfl
  exact fun z => (key _).symm.trans ((h z).trans (key z))

/-- Only the labels on the lines of the word matter. -/
theorem IsWordLabelling.congr {F F' : ℕ → ℕ → S} : ∀ {n : ℕ} {w : List PlanarPiece} {h : Fits n w}
    {φ : Fin (wordCrossings w) → Fin 4 → S}, IsWordLabelling F n w h φ →
      (∀ j ≤ w.length, F j = F' j) → IsWordLabelling F' n w h φ
  | _, [], _, _, _, _ => trivial
  | _, _ :: w, _, _, ⟨h1, h2⟩, hF =>
    ⟨hF (w.length + 1) le_rfl ▸ hF w.length (Nat.le_succ _) ▸ h1,
      h2.congr fun j hj => hF j (hj.trans (Nat.le_succ _))⟩

theorem lineWidth_length : ∀ (n : ℕ) (w : List PlanarPiece), lineWidth n w w.length = n
  | _, [] => rfl
  | _, _ :: _ => if_pos rfl

/-- **Labels of the arcs and of the closed curves are labels on the lines.** -/
theorem exists_isWordLabelling [Nonempty S] : ∀ (n : ℕ) (w : List PlanarPiece) (h : Fits n w)
    (x y : ℕ → S) (φ : Fin (wordCrossings w) → Fin 4 → S), IsConstant (planarArcs n w h) x y φ →
    ∀ T : Finset S, T.card ≤ (planarArcs n w h).loops → ∃ F : ℕ → ℕ → S,
      (∀ a < n, F w.length a = x a) ∧ (∀ a < wordAfter n w, F 0 a = y a) ∧
      IsWordLabelling F n w h φ ∧ ∀ s ∈ T, ∃ j ≤ w.length, ∃ a < lineWidth n w j, F j a = s
  | n, [], _, x, y, φ, hA, T, hT => by
    refine ⟨fun _ => x, fun _ _ => rfl, fun a ha => ?_, trivial, fun s hs => ?_⟩
    · exact ((isConstant_flatArcs _).1 hA (Sum.inl ⟨a, ha⟩)).symm
    · rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hT)] at hs
      exact absurd hs (Finset.notMem_empty s)
  | n, p :: w, h, x, y, φ, hA, T, hT => by
    classical
    rw [loops_planarArcs_cons h] at hT
    obtain ⟨T', hT', hc⟩ := Finset.exists_subset_card_eq
      (min_le_left T.card (planarArcs (p.after n) w h.2).loops)
    have hU : (T \ T').card ≤ Fintype.card (ArcDiagram.SubstLoop
        (stackArcs n (p.after n) (wordAfter (p.after n) w))
        (stackParts (planarArcs (p.after n) w h.2) (pieceArcs p h.1))) := by
      rw [Finset.card_sdiff_of_subset hT']
      omega
    obtain ⟨v, hW, hP, hv⟩ := exists_isConstant_stack (χ := φ) hA hU
    obtain ⟨F, h1, h2, h3, h4⟩ := exists_isWordLabelling (p.after n) w h.2 v y _ hW T'
      (by omega)
    let G : ℕ → ℕ → S := fun j => if j = w.length + 1 then x else F j
    have hG : ∀ j ≤ w.length, F j = G j := fun j hj => (if_neg (by omega)).symm
    have hG' : G (w.length + 1) = x := if_pos rfl
    have hl : ∀ j ≤ w.length, lineWidth n (p :: w) j = lineWidth (p.after n) w j := fun j hj =>
      if_neg (by omega)
    refine ⟨G, fun a _ => congrFun hG' a, fun a ha => ?_, ⟨?_, h3.congr hG⟩, fun s hs => ?_⟩
    · rw [← hG 0 (Nat.zero_le _)]
      exact h2 a ha
    · rw [hG', ← hG _ le_rfl]
      exact hP.congr (fun _ _ => rfl) fun q hq => (h1 q hq).symm
    · by_cases hs' : s ∈ T'
      · obtain ⟨j, hj, a, ha, rfl⟩ := h4 s hs'
        exact ⟨j, hj.trans (Nat.le_succ _), a, (hl j hj).symm ▸ ha, congrFun (hG j hj).symm a⟩
      · obtain ⟨a, ha, rfl⟩ := hv s (Finset.mem_sdiff.2 ⟨hs, hs'⟩)
        refine ⟨w.length, Nat.le_succ _, a, ?_, ?_⟩
        · rw [hl _ le_rfl, lineWidth_length]
          exact ha
        · rw [← hG _ le_rfl]
          exact h1 a ha

end RefinedNotions
