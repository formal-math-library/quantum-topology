import Canon.Other.Proofs.Lemmas.Knot.DiagramExamples
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Bracket

/-!
# The saddle of the curl between its two disoriented smoothings
-/

namespace Canon.ClarkMorrisonWalker.CurlSaddle

open Relation Sum DisorientedSurface LinkDiagram LinkHomology

variable {S T : DisorientedSmoothing} {mate : S.Mark ⊕ T.Mark → S.Mark ⊕ T.Mark}

/-- When each curve is one atom and the regions are the fibres of `f`, the Euler characteristic
is twice the regions less the curves and half the marks. -/
theorem eulerChar_of_fibres (h : IsSeamPairing mate)
    (link : SurfaceAtom S T (PairingSeam S T) → SurfaceAtom S T (PairingSeam S T) → Prop)
    {P : Type} [Fintype P] (f : SurfaceAtom S T (PairingSeam S T) → P)
    (hstep : ∀ a b, IntervalStep h.seamOf a b → a = b)
    (hlink : ∀ a b, link a b → f a = f b) (hsurj : Function.Surjective f)
    (hconn : ∀ a b, f a = f b → EqvGen (fun u v => IntervalStep h.seamOf u v ∨ link u v) a b) :
    2 * (ofLinks h link).eulerChar =
      4 * Fintype.card P - 2 * Fintype.card (SurfaceAtom S T (PairingSeam S T)) -
        Fintype.card (S.Mark ⊕ T.Mark) := by
  classical
  have hpiece : ∀ a b, linkPiece h.seamOf link a = linkPiece h.seamOf link b ↔ f a = f b := by
    intro a b
    constructor
    · intro hab
      have : b ∈ linkPiece h.seamOf link a := by
        rw [hab]; simp [linkPiece, EqvGen.refl]
      simp only [linkPiece, Finset.mem_filter, Finset.mem_univ, true_and] at this
      induction this with
      | rel u v huv => exact huv.elim (fun hi => congrArg f (hstep _ _ hi)) (hlink _ _)
      | refl u => rfl
      | symm u v _ ih => exact (ih ((hab).symm)).symm
      | trans u v w huv hvw ih₁ ih₂ =>
        have e : linkPiece h.seamOf link u = linkPiece h.seamOf link v := by
          ext c
          simp only [linkPiece, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hc => .trans _ _ _ (.symm _ _ huv) hc, fun hc => .trans _ _ _ huv hc⟩
        exact (ih₁ e).trans (ih₂ (e.symm.trans hab))
    · intro hab
      ext c
      simp only [linkPiece, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hc => .trans _ _ _ (.symm _ _ (hconn a b hab)) hc,
        fun hc => .trans _ _ _ (hconn a b hab) hc⟩
  have hcurve : ∀ a, boundaryCurve h.seamOf a = {a} := fun a => by
    ext b
    simp only [boundaryCurve, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hab => ?_, fun hba => hba ▸ .refl _⟩
    induction hab with
    | rel u v huv => exact (hstep _ _ huv).symm
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih ih' => exact ih'.trans ih
  have hcard : (Finset.univ.image (linkPiece h.seamOf link)).card = Fintype.card P := by
    refine (Finset.card_bij (fun p _ => linkPiece h.seamOf link (Function.surjInv hsurj p))
      (fun p _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)) (fun p _ q _ hpq => ?_)
      fun q hq => ?_).symm
    · simpa [Function.surjInv_eq hsurj] using (hpiece _ _).1 hpq
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨f a, Finset.mem_univ _, (hpiece _ _).2 (Function.surjInv_eq hsurj _)⟩
  have key := four_mul_eulerChar (ofLinks h link)
  simp only [ofLinks, ofPieces, Multiset.map_map, Function.comp_def] at key
  rw [← Finset.sum_eq_multiset_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, hcard] at key
  have ha : ∑ q ∈ Finset.univ.image (linkPiece h.seamOf link),
      (((Finset.univ.filter fun a => linkPiece h.seamOf link a = q).image
        (boundaryCurve h.seamOf)).card : ℤ) =
      Fintype.card (SurfaceAtom S T (PairingSeam S T)) := by
    rw [← Nat.cast_sum, Nat.cast_inj, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := linkPiece h.seamOf link)
        (t := Finset.univ.image (linkPiece h.seamOf link))
        fun a _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun q _ => Finset.card_image_of_injective _ fun a b hab => ?_
    simpa [hcurve] using hab
  have hb : ∑ q ∈ Finset.univ.image (linkPiece h.seamOf link),
      ((Finset.univ.filter fun x => linkPiece h.seamOf link (sideAtom h.seamOf x) = q).card : ℤ) =
      2 * Fintype.card (S.Mark ⊕ T.Mark) := by
    rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
      (f := fun x => linkPiece h.seamOf link (sideAtom h.seamOf x))
      fun a _ => Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_bool]
    push_cast
    ring
  have key' : 4 * (ofLinks h link).eulerChar =
      4 * (Fintype.card P • (2 : ℤ) - Fintype.card (SurfaceAtom S T (PairingSeam S T))) -
        2 * Fintype.card (S.Mark ⊕ T.Mark) := by
    rw [← ha, ← hb]
    convert key; rfl
  simp only [nsmul_eq_mul] at key'
  linarith

theorem isDisorientedAt_curl :
    IsDisorientedAt curl ({(0 : Fin 1)} : Finset (Fin 1)) (0 : Fin 1) := by
  unfold IsDisorientedAt; decide

/-- The saddle of the curl: from two circles to the circle with a sink and a source. -/
noncomputable def curlSaddle : DisorientedSurface (disorientedSmoothing curl ∅)
    (disorientedSmoothing curl ({(0 : Fin 1)} : Finset (Fin 1))) :=
  stateSurface (isSeamPairing_crossingMate (Equiv.refl _) ∅ _) (samePoint curl)

theorem not_isDisorientedAt_curl : ∀ c, ¬IsDisorientedAt curl ∅ c := by
  unfold IsDisorientedAt; intro c; obtain rfl : c = (0 : Fin 1) := Fin.eq_zero (c : Fin 1); decide

/-- The side of the saddle of the curl on which each slot lies. -/
def slotSide (s : Fin 4) : Bool := ![true, true, false, false] s

/-- The first slot of the curl. -/
def curlSlot : Fin curl.numCrossings × Fin 4 := ((0 : Fin 1), (0 : Fin 4))

theorem mem_curl_circle : ∀ S ∈ unmarkedCircles curl ∅, ∀ x ∈ S,
    decide (curlSlot ∈ S) = slotSide x.2 := by
  unfold unmarkedCircles IsDisorientedAt curlSlot
  decide

theorem mem_curl_strand : ∀ (t b : Bool), ∀ y ∈ closureUnder curl.edge
    (markStop curl ({(0 : Fin 1)} : Finset (Fin 1)))
    (markSlot curl _ (⟨(0 : Fin 1), isDisorientedAt_curl⟩, t) b), slotSide y.2 = b := by
  decide

theorem mem_curl_strand_sink : ∀ y : Fin curl.numCrossings × Fin 4, y ∈ closureUnder curl.edge
    (markStop curl ({(0 : Fin 1)} : Finset (Fin 1)))
    (markSlot curl _ (⟨(0 : Fin 1), isDisorientedAt_curl⟩, true) (slotSide y.2)) := by
  decide

/-- The saddle of the curl, a pair of trousers, has Euler characteristic `-1`. -/
theorem eulerChar_curlSaddle : curlSaddle.eulerChar = -1 := by
  classical
  let B : Finset (Fin curl.numCrossings) := ({(0 : Fin 1)} : Finset (Fin 1))
  have H := isSeamPairing_crossingMate (D := curl) (D' := curl) (Equiv.refl _) ∅ B
  have hS : ∀ y : StateMark curl ∅, False := fun y => not_isDisorientedAt_curl _ y.1.2
  have hT : ∀ y : StateMark curl B, y.1 = ⟨(0 : Fin 1), isDisorientedAt_curl⟩ := fun y =>
    Subtype.ext (Fin.eq_zero (y.1.1 : Fin 1))
  have hTc : ∀ c : (disorientedSmoothing curl B).Circle, False := by
    rintro (⟨S, hS⟩ | i)
    · revert S
      show ∀ S ∈ unmarkedCircles curl ({(0 : Fin 1)} : Finset (Fin 1)), False
      unfold unmarkedCircles IsDisorientedAt
      decide
    · exact (i : Fin 0).elim0
  have hz : Subsingleton
      (PairingSeam (disorientedSmoothing curl ∅) (disorientedSmoothing curl B)) := by
    refine ⟨fun a b => Subtype.ext ?_⟩
    obtain ⟨(a | ⟨a, t⟩), ha⟩ := a
    · exact (hS a).elim
    obtain ⟨(b | ⟨b, t'⟩), hb⟩ := b
    · exact (hS b).elim
    show inr (a, t) = inr (b, t')
    rw [show a = b from (hT (a, t)).trans (hT (b, t')).symm]
    exact congrArg (fun t => inr (b, t))
        ((Bool.not_inj ((show (!t) = true from ha).trans (show (!t') = true from hb).symm)))
  let f : SurfaceAtom (disorientedSmoothing curl ∅) (disorientedSmoothing curl B)
      (PairingSeam (disorientedSmoothing curl ∅) (disorientedSmoothing curl B)) → Bool :=
    Sum.elim (Sum.elim (fun S => decide (curlSlot ∈ S.1)) fun _ => false)
      (Sum.elim (fun _ => false) fun y => y.2)
  let link := fun u v : SurfaceAtom (disorientedSmoothing curl ∅) (disorientedSmoothing curl B)
      (PairingSeam (disorientedSmoothing curl ∅) (disorientedSmoothing curl B)) =>
    ∃ p q a b, samePoint curl p q ∧ EndLiesOn ∅ B p a ∧ EndLiesOn ∅ B q b ∧
      endAtom ∅ B H.seamOf a = u ∧ endAtom ∅ B H.seamOf b = v
  have hint : ∀ x, (boundaryInterval (disorientedSmoothing curl ∅)
      (disorientedSmoothing curl B) x).2
      = x.2 := by
    rintro ⟨y | ⟨a, t⟩, b⟩
    · exact (hS y).elim
    obtain rfl := hT (a, t)
    have e : stateInterval (D := curl) (B := B) ((⟨(0 : Fin 1), isDisorientedAt_curl⟩, t), b) =
        (((⟨(0 : Fin 1), isDisorientedAt_curl⟩, !t) : StateMark curl B), b) :=
      (existsUnique_stateInterval _).unique (stateInterval_spec _)
        ⟨by cases t <;> cases b <;> decide,
          .rel _ _ (.inl (by cases t <;> cases b <;> decide))⟩
    show (stateInterval (D := curl) (B := B) ((⟨(0 : Fin 1), isDisorientedAt_curl⟩, t), b)).2 = b
    rw [e]
  have key := eulerChar_of_fibres H link f ?_ ?_ ?_ ?_
  · have hA : Fintype.card (SurfaceAtom (disorientedSmoothing curl ∅) (disorientedSmoothing curl B)
        (PairingSeam (disorientedSmoothing curl ∅) (disorientedSmoothing curl B))) = 4 := by
      have h1 : Fintype.card (disorientedSmoothing curl ∅).Circle = 2 := by
        show Fintype.card ({S // S ∈ unmarkedCircles curl ∅} ⊕ Fin curl.numFreeCircles) = 2
        rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
        unfold unmarkedCircles IsDisorientedAt
        decide
      have h3 : Fintype.card (PairingSeam (disorientedSmoothing curl ∅)
          (disorientedSmoothing curl B)) = 1 :=
        Fintype.card_eq_one_iff.2
          ⟨⟨inr (⟨(0 : Fin 1), isDisorientedAt_curl⟩, false), rfl⟩, fun z => Subsingleton.elim _ _⟩
      have h2 : Fintype.card (disorientedSmoothing curl B).Circle = 0 :=
        Fintype.card_eq_zero_iff.2 ⟨hTc⟩
      simp [SurfaceAtom, Fintype.card_sum, Fintype.card_prod, h1, h2, h3]
    have hM : Fintype.card ((disorientedSmoothing curl ∅).Mark ⊕
        (disorientedSmoothing curl B).Mark) = 2 := by
      have e : (disorientedSmoothing curl B).Mark ≃ Bool :=
        ⟨fun y => y.2, fun t => (⟨(0 : Fin 1), isDisorientedAt_curl⟩, t),
          fun y => Prod.ext (hT y).symm rfl, fun _ => rfl⟩
      have : IsEmpty (disorientedSmoothing curl ∅).Mark := ⟨hS⟩
      rw [Fintype.card_sum, Fintype.card_eq_zero, Fintype.card_congr e]
      rfl
    rw [hA, hM, Fintype.card_bool] at key
    exact mul_left_cancel₀ two_ne_zero (key.trans (by norm_num))
  · rintro a b ⟨x, rfl, rfl⟩
    exact congrArg (fun y => inr (inr y)) (Prod.ext (Subsingleton.elim _ _) (hint x).symm)
  · rintro u v ⟨_, _, a, b, ⟨x, rfl, rfl⟩, ha, hb, rfl, rfl⟩
    rcases a with ((⟨S, hS'⟩ | i) | y₀) | a
    · rcases b with b | (b | ⟨⟨b, t⟩, s⟩)
      · exact hb.elim
      · exact (hTc b).elim
      · obtain ⟨z, hz1, rfl⟩ := ha
        obtain ⟨y, hy, hy'⟩ := hb
        obtain rfl := Sum.inl.inj hy'
        obtain rfl := hT (b, t)
        exact (mem_curl_circle S hS' z hz1).trans (mem_curl_strand t s z hy)
    · exact (i : Fin 0).elim0
    · exact (hS y₀.1).elim
    · exact ha.elim
  · intro b
    exact ⟨inr (inr (⟨inr (⟨(0 : Fin 1), isDisorientedAt_curl⟩, false), rfl⟩, b)), rfl⟩
  · have canon : ∀ a, EqvGen (fun u v => IntervalStep H.seamOf u v ∨ link u v) a
        (inr (inr (⟨inr (⟨(0 : Fin 1), isDisorientedAt_curl⟩, false), rfl⟩, f a))) := by
      rintro ((⟨S, hS'⟩ | i) | c | ⟨z, s⟩)
      · obtain ⟨x, hx⟩ : ∃ x, x ∈ S := by
          revert S
          show ∀ S ∈ unmarkedCircles curl ∅, ∃ x, x ∈ S
          unfold unmarkedCircles IsDisorientedAt
          decide
        have ht := mem_curl_strand_sink x
        refine .rel _ _ (.inr ⟨inl (inl x), inr (inl x), inl (inl (inl ⟨S, hS'⟩)),
          inr (inr ((⟨(0 : Fin 1), isDisorientedAt_curl⟩, true), slotSide x.2)), ⟨_, rfl, rfl⟩,
          ⟨x, hx, rfl⟩, ⟨x, ht, rfl⟩, rfl, ?_⟩)
        exact congrArg (fun y => inr (inr y))
          (Prod.ext (Subsingleton.elim _ _) (mem_curl_circle S hS' x hx).symm)
      · exact (i : Fin 0).elim0
      · exact (hTc c).elim
      · obtain rfl : z = ⟨inr (⟨(0 : Fin 1), isDisorientedAt_curl⟩, false), rfl⟩ :=
          Subsingleton.elim _ _
        exact .refl _
    intro a b hab
    exact .trans _ _ _ (canon a) (.symm _ _ (hab ▸ canon b))

/-- The Euler characteristic of a surface between states whose curves are single atoms and whose
regions are the fibres of `f`. -/
theorem eulerChar_stateSurface_of_fibres {D D' : LinkDiagram}
    {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    {mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}
    (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)
    (join : EndPoint D D' → EndPoint D D' → Prop) {P : Type} [Fintype P]
    (f : SurfaceAtom (disorientedSmoothing D B) (disorientedSmoothing D' B')
      (PairingSeam (disorientedSmoothing D B) (disorientedSmoothing D' B')) → P)
    (hstep : ∀ a b, IntervalStep h.seamOf a b → a = b)
    (hlink : ∀ p q a b, join p q → EndLiesOn B B' p a → EndLiesOn B B' q b →
      f (endAtom B B' h.seamOf a) = f (endAtom B B' h.seamOf b))
    (hsurj : Function.Surjective f)
    (hconn : ∀ a b, f a = f b → EqvGen (fun u v => IntervalStep h.seamOf u v ∨ ∃ p q a b,
      join p q ∧ EndLiesOn B B' p a ∧ EndLiesOn B B' q b ∧
        endAtom B B' h.seamOf a = u ∧ endAtom B B' h.seamOf b = v) a b) :
    2 * (stateSurface h join).eulerChar =
      4 * Fintype.card P - 2 * Fintype.card (SurfaceAtom (disorientedSmoothing D B)
        (disorientedSmoothing D' B')
        (PairingSeam (disorientedSmoothing D B) (disorientedSmoothing D' B'))) -
        Fintype.card ((disorientedSmoothing D B).Mark ⊕ (disorientedSmoothing D' B').Mark) :=
  eulerChar_of_fibres h _ f hstep
    (fun _ _ ⟨p, q, a, b, hj, ha, hb, hu, hv⟩ => hu ▸ hv ▸ hlink p q a b hj ha hb) hsurj hconn

end Canon.ClarkMorrisonWalker.CurlSaddle
