/-
Colours and sign of a homomorphism of listed mirror groups.
-/
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.Components
import Canon.Lemmas.LowDimensionalTopology.Presentation.IsoTest

/-!
# Colours and sign of a homomorphism of mirror groups

A homomorphism of listed mirror groups keeps colours when it takes a mirror only to conjugates of
mirrors of the same colour.  It has sign `e` when, wherever it takes a mirror to a conjugate of a
mirror, cocycles of the target component pulled back along the conjugated images of the loops
have `e` times the pairing.  Failures of both have certificates.

## Main definitions and results

* `LowDimensionalTopology.ListedGroup.SignedList`, `MirrorKeepsColours`, `MirrorHasSign`.
* `LowDimensionalTopology.ListedGroup.colourTest`, `exists_colourTest_iff`: colours.
* `LowDimensionalTopology.ListedGroup.signTest`, `exists_signTest_iff`: sign.
-/

open NormalSurfaces.Conjugacy (GenWord)

namespace LowDimensionalTopology.ListedGroup

/-- A listed complex with walks to its labels, and its sides under signed tetrahedra. -/
abbrev SignedList : Type :=
  ((ℕ × List (List ℕ)) × List (List ℕ)) × List (List ℕ) × List (List ℕ) × List Bool

namespace SignedList

variable (D : SignedList)

/-- The listed complex. -/
abbrev complex : ℕ × List (List ℕ) := D.1.1

/-- The walks to its labels. -/
abbrev tree : List (List ℕ) := D.1.2

/-- The sides. -/
abbrev sides : List (List ℕ) := D.2.1

/-- The tetrahedra. -/
abbrev tetra : List (List ℕ) := D.2.2.1

/-- The signs. -/
abbrev signs : List Bool := D.2.2.2

/-- The sides as a complex. -/
abbrev sideComplex : ℕ × List (List ℕ) := (D.complex.1, D.sides)

/-- The presentation of the mirror group. -/
abbrev presentation : Presentation := mirrorPresentation D.complex D.tree D.sides

/-- The mirror group. -/
abbrev group : Type := listedGroup D.presentation

/-- The mirror at a label. -/
abbrev mirror (v : ℕ) : D.group := mirrorVal D.complex D.tree D.sides v

/-- The element of a walk. -/
abbrev walk (l : List ℕ) : D.group := listedVal D.presentation (walkWord l)

/-- The pairing on the sides. -/
abbrev chainPairing (c e : ℕ → ℕ → ℤ) : ℤ := pairing D.tetra D.signs D.sides c e

end SignedList

/-- A homomorphism takes mirrors only to conjugates of mirrors of the same colour. -/
def MirrorKeepsColours (D D' : SignedList) (col col' : List ℕ) (Φ : D.group →* D'.group) : Prop :=
  ∀ v w, SameMember D.sideComplex v v → SameMember D'.sideComplex w w →
    IsConj (Φ (D.mirror v)) (D'.mirror w) → col.getD v 0 = col'.getD w 0

/-- Values of pairs pulled back along given images of the loops of a component. -/
def pullback (d : ℕ × List (List ℕ)) (Q : List (List ℕ)) (c : ℕ → ℕ → ℤ)
    (W : ℕ → ℕ → List ℕ) (x y : ℕ) : ℤ :=
  if InComponent d Q x y then walkSum c (W x y) else 0

/-- The walks `W` are conjugated images by `g` of the loops of a component at `v`, up to a
factor of the mirror at `w`, which commutes with them. -/
def IsLoopImage (D D' : SignedList) (Φ : D.group →* D'.group) (Q : List (List ℕ)) (w : ℕ)
    (g : D'.group) (W : ℕ → ℕ → List ℕ) : Prop :=
  ∀ x y, InComponent D.sideComplex Q x y → isWalk D'.sideComplex w w (W x y) ∧
    (Φ (D.walk (edgeLoop Q x y)) = g * D'.walk (W x y) * g⁻¹ ∨
      Φ (D.walk (edgeLoop Q x y)) = g * (D'.walk (W x y) * D'.mirror w) * g⁻¹)

/-- **A homomorphism has sign `e` on the sides.** -/
def MirrorHasSign (D D' : SignedList) (Φ : D.group →* D'.group) (e : ℤ) : Prop :=
  ∀ v Q w Q' g W c₁ c₂, componentTest D.sideComplex v Q = true →
    componentTest D'.sideComplex w Q' = true →
    Φ (D.mirror v) = g * D'.mirror w * g⁻¹ → IsLoopImage D D' Φ Q w g W →
    IsComponentCocycle D'.sideComplex Q' c₁ → IsComponentCocycle D'.sideComplex Q' c₂ →
    D.chainPairing (pullback D.sideComplex Q c₁ W) (pullback D.sideComplex Q c₂ W) =
      e * D'.chainPairing c₁ c₂

/-- Two labels and a conjugator with a derivation. -/
abbrev ColourCert : Type := (ℕ × ℕ) × GenWord × Derivation

/-- A mirror is shown to go to a mirror of another colour. -/
def colourTest (D D' : SignedList) (col col' : List ℕ) (h : List GenWord) (q : ColourCert) :
    Bool :=
  decide (SameMember D.sideComplex q.1.1 q.1.1) &&
    decide (SameMember D'.sideComplex q.1.2 q.1.2) &&
    !decide (col.getD q.1.1 0 = col'.getD q.1.2 0) &&
    conjTest D'.presentation [(mirrorGen D'.complex q.1.2, true)]
      (substitute h [(mirrorGen D.complex q.1.1, true)]) q.2

/-- Roots with walks, a conjugator, images of the loops and two listed values of pairs. -/
abbrev SignCert : Type :=
  ((ℕ × List (List ℕ)) × (ℕ × List (List ℕ)) × GenWord × Derivation) ×
    List (List ℕ × Derivation) × List ℤ × List ℤ

/-- The listed walks, or their products with the mirror, are conjugated images of the loops. -/
def loopImageTest (D D' : SignedList) (h : List GenWord)
    (r : (List (List ℕ) × ℕ × GenWord) × List (List ℕ × Derivation)) : Bool :=
  (List.range (pairBound D.sideComplex)).all fun k =>
    !decide (InComponent D.sideComplex r.1.1 k.unpair.1 k.unpair.2) ||
      (isWalk D'.sideComplex r.1.2.1 r.1.2.1 (r.2.getD k ([], [])).1 &&
        (conjTest D'.presentation (walkWord (r.2.getD k ([], [])).1)
            (substitute h (walkWord (edgeLoop r.1.1 k.unpair.1 k.unpair.2)))
            (r.1.2.2, (r.2.getD k ([], [])).2) ||
          conjTest D'.presentation
            (walkWord (r.2.getD k ([], [])).1 ++ [(mirrorGen D'.complex r.1.2.1, true)])
            (substitute h (walkWord (edgeLoop r.1.1 k.unpair.1 k.unpair.2)))
            (r.1.2.2, (r.2.getD k ([], [])).2)))

/-- The listed values of pairs pulled back along listed walks. -/
def pullList (d : ℕ × List (List ℕ)) (Q : List (List ℕ)) (cl : List ℤ)
    (Wl : List (List ℕ × Derivation)) : List ℤ :=
  (List.range (pairBound d)).map fun k => bif decide (InComponent d Q k.unpair.1 k.unpair.2) then
    walkSum (pairValue cl) (Wl.getD k ([], [])).1 else 0

/-- Two cocycles are shown to pull back to a pairing other than `e` times theirs. -/
def signTest (D D' : SignedList) (e : ℤ) (h : List GenWord) (q : SignCert) : Bool :=
  componentTest D.sideComplex q.1.1.1 q.1.1.2 &&
    componentTest D'.sideComplex q.1.2.1.1 q.1.2.1.2 &&
    conjTest D'.presentation [(mirrorGen D'.complex q.1.2.1.1, true)]
      (substitute h [(mirrorGen D.complex q.1.1.1, true)]) q.1.2.2 &&
    loopImageTest D D' h ((q.1.1.2, q.1.2.1.1, q.1.2.2.1), q.2.1) &&
    componentCocycleTest D'.sideComplex q.1.2.1.2 q.2.2.1 &&
    componentCocycleTest D'.sideComplex q.1.2.1.2 q.2.2.2 &&
    !decide (D.chainPairing (pairValue (pullList D.sideComplex q.1.1.2 q.2.2.1 q.2.1))
        (pairValue (pullList D.sideComplex q.1.1.2 q.2.2.2 q.2.1)) =
      e * D'.chainPairing (pairValue q.2.2.1) (pairValue q.2.2.2))

/-- The listed pullback is the pullback. -/
theorem pairValue_pullList (d : ℕ × List (List ℕ)) (Q : List (List ℕ)) (cl : List ℤ)
    (Wl : List (List ℕ × Derivation)) :
    pairValue (pullList d Q cl Wl) =
      pullback d Q (pairValue cl) fun x y => (Wl.getD (Nat.pair x y) ([], [])).1 := by
  funext x y
  rw [pullback]
  rcases lt_or_ge (Nat.pair x y) (pairBound d) with hlt | hge
  · rw [pairValue, List.getD_eq_getElem _ _ (by simpa [pullList] using hlt)]
    by_cases hc : InComponent d Q x y <;> simp [pullList, hc]
  · rw [pairValue, List.getD_eq_default _ _ (by simpa [pullList] using hge), if_neg]
    exact fun hc => absurd (pair_lt_pairBound hc.1.1 hc.1.2.1) (not_lt.2 hge)

/-- A conjugator gives the equation of conjugation. -/
theorem eq_conj_of_conjTest {P : Presentation} {u w : GenWord} {q : GenWord × Derivation}
    (h : conjTest P u w q = true) :
    listedVal P w = listedVal P q.1 * listedVal P u * (listedVal P q.1)⁻¹ := by
  have := eq_one_of_isTrivialWord h
  simp only [listedVal_append, listedVal_invRev, mul_inv_eq_one] at this
  exact this.symm

/-- An equation of conjugation has a derivation. -/
theorem exists_conjTest_of_eq {P : Presentation} {u w g : GenWord}
    (h : listedVal P w = listedVal P g * listedVal P u * (listedVal P g)⁻¹) :
    ∃ d, conjTest P u w (g, d) = true :=
  exists_isTrivialWord (P := P) (w := g ++ u ++ FreeGroup.invRev g ++ FreeGroup.invRev w) (by
    simp [h])

variable {D D' : SignedList} {col col' : List ℕ} {h : List GenWord} {e : ℤ}
  {Φ : D.group →* D'.group}

/-- **Failure to keep colours has exactly the passing certificates.** -/
theorem exists_colourTest_iff
    (hΦ : ∀ w, Φ (listedVal D.presentation w) = listedVal D'.presentation (substitute h w)) :
    (∃ q, colourTest D D' col col' h q = true) ↔ ¬ MirrorKeepsColours D D' col col' Φ := by
  constructor
  · rintro ⟨⟨⟨v, w⟩, q⟩, hq⟩ hk
    simp only [colourTest, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, and_assoc] at hq
    obtain ⟨hv, hw, hne, hconj⟩ := hq
    refine hne (hk v w hv hw ?_)
    rw [SignedList.mirror, mirrorVal, hΦ, eq_conj_of_conjTest hconj]
    exact (isConj_iff.2 ⟨_, rfl⟩).symm
  · intro hk
    simp only [MirrorKeepsColours, not_forall] at hk
    obtain ⟨v, w, hv, hw, hconj, hne⟩ := hk
    rw [SignedList.mirror, mirrorVal, hΦ] at hconj
    obtain ⟨q, hq⟩ := exists_conjTest hconj.symm
    exact ⟨((v, w), q), by
      simp only [colourTest, hv, hw, hne, hq, decide_true, decide_false, Bool.not_false,
        Bool.and_self]⟩

/-- A passing certificate refutes the sign. -/
theorem not_mirrorHasSign_of_signTest
    (hΦ : ∀ w, Φ (listedVal D.presentation w) = listedVal D'.presentation (substitute h w))
    {q : SignCert} (hq : signTest D D' e h q = true) : ¬ MirrorHasSign D D' Φ e := by
  obtain ⟨⟨⟨v, Q⟩, ⟨w, Q'⟩, gw, dg⟩, Wl, cl₁, cl₂⟩ := q
  simp only [signTest, loopImageTest, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.all_eq_true, List.mem_range, Bool.or_eq_true, and_assoc,
    pairValue_pullList] at hq
  obtain ⟨hQ, hQ', hconj, hW, hc₁, hc₂, hne⟩ := hq
  refine fun hs => hne (hs v Q w Q' (listedVal _ gw) _ _ _ hQ hQ' ?_ (fun x y hxy => ?_)
    (isComponentCocycle_of_test hc₁) (isComponentCocycle_of_test hc₂))
  · rw [SignedList.mirror, mirrorVal, hΦ, eq_conj_of_conjTest hconj]
    rfl
  · have := hW _ (pair_lt_pairBound hxy.1.1 hxy.1.2.1)
    simp only [Nat.unpair_pair, hxy, not_true, false_or] at this
    refine ⟨this.1, this.2.imp (fun h' => ?_) fun h' => ?_⟩
    · rw [SignedList.walk, hΦ, eq_conj_of_conjTest h']
    · rw [SignedList.walk, hΦ, eq_conj_of_conjTest h', listedVal_append]
      rfl

/-- **Failure to have a sign has exactly the passing certificates.** -/
theorem exists_signTest_iff
    (hΦ : ∀ w, Φ (listedVal D.presentation w) = listedVal D'.presentation (substitute h w)) :
    (∃ q, signTest D D' e h q = true) ↔ ¬ MirrorHasSign D D' Φ e := by
  refine ⟨fun ⟨q, hq⟩ => not_mirrorHasSign_of_signTest hΦ hq, fun hs => ?_⟩
  simp only [MirrorHasSign, not_forall] at hs
  obtain ⟨v, Q, w, Q', g, W, c₁, c₂, hQ, hQ', hv, hW, hc₁, hc₂, hne⟩ := hs
  obtain ⟨gw, rfl⟩ := exists_listedVal_eq g
  rw [SignedList.mirror, mirrorVal, hΦ] at hv
  obtain ⟨dg, hdg⟩ := exists_conjTest_of_eq hv
  have hp : ∀ k < pairBound D.sideComplex, ∃ b : List ℕ × Derivation,
      (decide (b.1 = W k.unpair.1 k.unpair.2) &&
        (!decide (InComponent D.sideComplex Q k.unpair.1 k.unpair.2) ||
          (isWalk D'.sideComplex w w b.1 &&
            (conjTest D'.presentation (walkWord b.1)
                (substitute h (walkWord (edgeLoop Q k.unpair.1 k.unpair.2))) (gw, b.2) ||
              conjTest D'.presentation (walkWord b.1 ++ [(mirrorGen D'.complex w, true)])
                (substitute h (walkWord (edgeLoop Q k.unpair.1 k.unpair.2))) (gw, b.2))))) =
          true := by
    intro k _
    by_cases hk : InComponent D.sideComplex Q k.unpair.1 k.unpair.2
    · obtain ⟨hwalk, heq⟩ := hW _ _ hk
      rw [SignedList.walk, hΦ] at heq
      rcases heq with heq | heq
      · obtain ⟨d, hd⟩ := exists_conjTest_of_eq heq
        exact ⟨(W k.unpair.1 k.unpair.2, d), by simp [hwalk, hd]⟩
      · rw [SignedList.walk, SignedList.mirror, mirrorVal, ← listedVal_append] at heq
        obtain ⟨d, hd⟩ := exists_conjTest_of_eq heq
        exact ⟨(W k.unpair.1 k.unpair.2, d), by simp [hwalk, hd]⟩
    · exact ⟨(W k.unpair.1 k.unpair.2, []), by simp [hk]⟩
  obtain ⟨Wl, hWl⟩ := exists_list_certificates ([], []) hp
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hWl
  obtain ⟨cl₁, hcl₁, rfl⟩ := exists_componentCocycleTest hc₁
  obtain ⟨cl₂, hcl₂, rfl⟩ := exists_componentCocycleTest hc₂
  have hpull : ∀ cl, pairValue (pullList D.sideComplex Q cl Wl) =
      pullback D.sideComplex Q (pairValue cl) W := fun cl => by
    rw [pairValue_pullList]
    funext x y
    simp only [pullback]
    refine ite_congr rfl (fun hxy => ?_) fun _ => rfl
    rw [(hWl _ (pair_lt_pairBound hxy.1.1 hxy.1.2.1)).1, Nat.unpair_pair]
  refine ⟨(((v, Q), (w, Q'), gw, dg), Wl, cl₁, cl₂), ?_⟩
  simp only [signTest, loopImageTest, hQ, hQ', hcl₁, hcl₂, hdg, hpull, Bool.true_and,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true,
    List.mem_range, and_true]
  exact ⟨fun k hk => (hWl k hk).2, hne⟩

section Primrec

open Primrec

/-- The listed pullback is primitive recursive. -/
theorem primrec_pullList :
    Primrec fun p : ((ℕ × List (List ℕ)) × List (List ℕ)) × List ℤ × List (List ℕ × Derivation) =>
      pullList p.1.1 p.1.2 p.2.1 p.2.2 := by
  let α := ((ℕ × List (List ℕ)) × List (List ℕ)) × List ℤ × List (List ℕ × Derivation)
  have hl : Primrec fun q : α × ℕ => (q.1.2.2.getD q.2 ([], [])).1 :=
    fst.comp ((list_getD ([], [])).comp (snd.comp (snd.comp fst)) snd)
  have hsum : Primrec fun q : α × ℕ =>
      walkSum (pairValue q.1.2.1) (q.1.2.2.getD q.2 ([], [])).1 :=
    (primrec_intSum (list_map (primrec_walkWord.comp hl)
      ((list_getD 0).comp (fst.comp (snd.comp (fst.comp fst))) (fst.comp snd)).to₂)).of_eq
      fun q => by
        simp only [walkSum, walkWord, List.map_map]
        rfl
  exact list_map (list_range.comp (primrec_pairBound.comp (fst.comp fst)))
    (Primrec.cond (primrecPred_inComponent (fst.comp (fst.comp fst)) (snd.comp (fst.comp fst))
      (fst.comp (unpair.comp snd)) (snd.comp (unpair.comp snd))).decide hsum (const 0)).to₂

/-- The sides of a signed list as a complex are primitive recursive. -/
theorem primrec_sideComplex : Primrec SignedList.sideComplex :=
  (fst.comp (fst.comp fst)).pair (fst.comp snd)

/-- The presentation of a signed list is primitive recursive. -/
theorem primrec_signedPresentation : Primrec SignedList.presentation :=
  primrec_mirrorPresentation.comp
    ((fst.comp fst).pair ((snd.comp fst).pair (fst.comp snd)))

/-- The word of a mirror is primitive recursive. -/
theorem primrec_mirrorWord :
    Primrec fun p : SignedList × ℕ => [(mirrorGen p.1.complex p.2, true)] :=
  list_cons.comp ((nat_add.comp (primrec_pairBound.comp (fst.comp (fst.comp fst))) snd).pair
    (const true)) (const [])

/-- The test of colours is primitive recursive. -/
theorem primrec_colourTest :
    Primrec fun p : ((SignedList × SignedList) × (List ℕ × List ℕ) × List GenWord) × ColourCert =>
      colourTest p.1.1.1 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2 := by
  let α := ((SignedList × SignedList) × (List ℕ × List ℕ) × List GenWord) × ColourCert
  have hD : Primrec fun p : α => p.1.1.1 := fst.comp (fst.comp fst)
  have hD' : Primrec fun p : α => p.1.1.2 := snd.comp (fst.comp fst)
  have hcol : Primrec fun p : α => p.1.2.1 := fst.comp (snd.comp fst)
  have hv : Primrec fun p : α => p.2.1.1 := fst.comp (fst.comp snd)
  have hw : Primrec fun p : α => p.2.1.2 := snd.comp (fst.comp snd)
  have hargs : Primrec fun p : α => ((p.1.1.2.presentation,
      [(mirrorGen p.1.1.2.complex p.2.1.2, true)],
      substitute p.1.2.2 [(mirrorGen p.1.1.1.complex p.2.1.1, true)]), p.2.2) :=
    (((primrec_signedPresentation.comp hD').pair ((primrec_mirrorWord.comp (hD'.pair hw)).pair
      (primrec_substitute.comp (snd.comp (snd.comp fst))
        (primrec_mirrorWord.comp (hD.pair hv))))).pair (snd.comp snd) :)
  refine Primrec.of_eq ?_ fun p => (rfl : _ = colourTest p.1.1.1 p.1.1.2 p.1.2.1.1 p.1.2.1.2
    p.1.2.2 p.2)
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (primrecPred_sameMember (primrec_sideComplex.comp hD) hv hv).decide
    (primrecPred_sameMember (primrec_sideComplex.comp hD') hw hw).decide)
    (Primrec.not.comp (Primrec.eq.comp ((list_getD 0).comp (fst.comp hcol) hv)
      ((list_getD 0).comp (snd.comp hcol) hw)).decide))
    (primrec_conjTest.comp hargs :)

/-- The test of images of loops is primitive recursive. -/
theorem primrec_loopImageTest :
    Primrec fun p : ((SignedList × SignedList) × List GenWord) ×
        (List (List ℕ) × ℕ × GenWord) × List (List ℕ × Derivation) =>
      loopImageTest p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  let α := ((SignedList × SignedList) × List GenWord) ×
    (List (List ℕ) × ℕ × GenWord) × List (List ℕ × Derivation)
  have hD : Primrec fun p : α => p.1.1.1 := fst.comp (fst.comp fst)
  have hD' : Primrec fun p : α × ℕ => p.1.1.1.2 := snd.comp (fst.comp (fst.comp fst))
  have hQ : Primrec fun p : α × ℕ => p.1.2.1.1 := fst.comp (fst.comp (snd.comp fst))
  have hw : Primrec fun p : α × ℕ => p.1.2.1.2.1 :=
    fst.comp (snd.comp (fst.comp (snd.comp fst)))
  have hb : Primrec fun p : α × ℕ => p.1.2.2.getD p.2 ([], []) :=
    (list_getD ([], [])).comp (snd.comp (snd.comp fst)) snd
  have hx : Primrec fun p : α × ℕ => p.2.unpair.1 := fst.comp (unpair.comp snd)
  have hy : Primrec fun p : α × ℕ => p.2.unpair.2 := snd.comp (unpair.comp snd)
  have hloop : Primrec fun p : α × ℕ => edgeLoop p.1.2.1.1 p.2.unpair.1 p.2.unpair.2 :=
    list_append.comp ((list_getD []).comp hQ hx) (list_reverse.comp ((list_getD []).comp hQ hy))
  have hargs : Primrec fun p : α × ℕ => ((p.1.1.1.2.presentation,
      walkWord (p.1.2.2.getD p.2 ([], [])).1,
      substitute p.1.1.2 (walkWord (edgeLoop p.1.2.1.1 p.2.unpair.1 p.2.unpair.2))),
      (p.1.2.1.2.2, (p.1.2.2.getD p.2 ([], [])).2)) :=
    (((primrec_signedPresentation.comp hD').pair ((primrec_walkWord.comp (fst.comp hb)).pair
      (primrec_substitute.comp (snd.comp (fst.comp fst)) (primrec_walkWord.comp hloop)))).pair
      ((snd.comp (snd.comp (fst.comp (snd.comp fst)))).pair (snd.comp hb)) :)
  have hin : Primrec fun p : α × ℕ => decide
      (InComponent p.1.1.1.1.sideComplex p.1.2.1.1 p.2.unpair.1 p.2.unpair.2) :=
    (primrecPred_inComponent (primrec_sideComplex.comp (hD.comp fst)) hQ hx hy).decide
  have hwalk : Primrec fun p : α × ℕ => isWalk p.1.1.1.2.sideComplex p.1.2.1.2.1 p.1.2.1.2.1
      (p.1.2.2.getD p.2 ([], [])).1 :=
    (primrec_isWalk.comp ((primrec_sideComplex.comp hD').pair ((hw.pair hw).pair (fst.comp hb))) :)
  have hargs' : Primrec fun p : α × ℕ => ((p.1.1.1.2.presentation,
      walkWord (p.1.2.2.getD p.2 ([], [])).1 ++ [(mirrorGen p.1.1.1.2.complex p.1.2.1.2.1, true)],
      substitute p.1.1.2 (walkWord (edgeLoop p.1.2.1.1 p.2.unpair.1 p.2.unpair.2))),
      (p.1.2.1.2.2, (p.1.2.2.getD p.2 ([], [])).2)) :=
    (((fst.comp (fst.comp hargs)).pair ((list_append.comp (fst.comp (snd.comp (fst.comp hargs)))
      (primrec_mirrorWord.comp (hD'.pair hw))).pair
      (snd.comp (snd.comp (fst.comp hargs))))).pair (snd.comp hargs) :)
  have hconj' : Primrec fun p : α × ℕ => conjTest p.1.1.1.2.presentation
      (walkWord (p.1.2.2.getD p.2 ([], [])).1 ++ [(mirrorGen p.1.1.1.2.complex p.1.2.1.2.1, true)])
      (substitute p.1.1.2 (walkWord (edgeLoop p.1.2.1.1 p.2.unpair.1 p.2.unpair.2)))
      (p.1.2.1.2.2, (p.1.2.2.getD p.2 ([], [])).2) :=
    (primrec_conjTest.comp hargs' :)
  have hconj : Primrec fun p : α × ℕ => conjTest p.1.1.1.2.presentation
      (walkWord (p.1.2.2.getD p.2 ([], [])).1)
      (substitute p.1.1.2 (walkWord (edgeLoop p.1.2.1.1 p.2.unpair.1 p.2.unpair.2)))
      (p.1.2.1.2.2, (p.1.2.2.getD p.2 ([], [])).2) :=
    (primrec_conjTest.comp hargs :)
  have hbound : Primrec fun p : α => pairBound p.1.1.1.sideComplex :=
    primrec_pairBound.comp (primrec_sideComplex.comp hD)
  exact NormalSurfaces.Conjugacy.primrec_all_range hbound
    (Primrec.or.comp (Primrec.not.comp hin)
      (Primrec.and.comp hwalk (Primrec.or.comp hconj hconj'))).to₂

/-- The test of the sign is primitive recursive. -/
theorem primrec_signTest :
    Primrec fun p : ((SignedList × SignedList) × ℤ × List GenWord) × SignCert =>
      signTest p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2 := by
  let α := ((SignedList × SignedList) × ℤ × List GenWord) × SignCert
  have hD : Primrec fun p : α => p.1.1.1 := fst.comp (fst.comp fst)
  have hD' : Primrec fun p : α => p.1.1.2 := snd.comp (fst.comp fst)
  have hh : Primrec fun p : α => p.1.2.2 := snd.comp (snd.comp fst)
  have hroot : Primrec fun p : α => p.2.1.1 := fst.comp (fst.comp snd)
  have hroot' : Primrec fun p : α => p.2.1.2.1 := fst.comp (snd.comp (fst.comp snd))
  have hg : Primrec fun p : α => p.2.1.2.2 := snd.comp (snd.comp (fst.comp snd))
  have hWl : Primrec fun p : α => p.2.2.1 := fst.comp (snd.comp snd)
  have hcl : Primrec fun p : α => p.2.2.2 := snd.comp (snd.comp snd)
  have hconj : Primrec fun p : α => ((p.1.1.2.presentation,
      [(mirrorGen p.1.1.2.complex p.2.1.2.1.1, true)],
      substitute p.1.2.2 [(mirrorGen p.1.1.1.complex p.2.1.1.1, true)]), p.2.1.2.2) :=
    (((primrec_signedPresentation.comp hD').pair
      ((primrec_mirrorWord.comp (hD'.pair (fst.comp hroot'))).pair
        (primrec_substitute.comp hh (primrec_mirrorWord.comp (hD.pair (fst.comp hroot)))))).pair
      hg :)
  have hpull : Primrec fun p : α => (pullList p.1.1.1.sideComplex p.2.1.1.2 p.2.2.2.1 p.2.2.1,
      pullList p.1.1.1.sideComplex p.2.1.1.2 p.2.2.2.2 p.2.2.1) :=
    ((primrec_pullList.comp (((primrec_sideComplex.comp hD).pair (snd.comp hroot)).pair
      ((fst.comp hcl).pair hWl))).pair
    (primrec_pullList.comp (((primrec_sideComplex.comp hD).pair (snd.comp hroot)).pair
      ((snd.comp hcl).pair hWl))) :)
  have hchain : ∀ {f : α → SignedList}, Primrec f → Primrec fun p =>
      ((f p).tetra, (f p).signs, (f p).sides) := fun hf =>
    (fst.comp (snd.comp (snd.comp hf))).pair
      ((snd.comp (snd.comp (snd.comp hf))).pair (fst.comp (snd.comp hf)))
  have hc : Primrec fun p : α => componentTest p.1.1.1.sideComplex p.2.1.1.1 p.2.1.1.2 :=
    (primrec_componentTest.comp ((primrec_sideComplex.comp hD).pair hroot) :)
  have hc' : Primrec fun p : α => componentTest p.1.1.2.sideComplex p.2.1.2.1.1 p.2.1.2.1.2 :=
    (primrec_componentTest.comp ((primrec_sideComplex.comp hD').pair hroot') :)
  have hmir : Primrec fun p : α => conjTest p.1.1.2.presentation
      [(mirrorGen p.1.1.2.complex p.2.1.2.1.1, true)]
      (substitute p.1.2.2 [(mirrorGen p.1.1.1.complex p.2.1.1.1, true)]) p.2.1.2.2 :=
    (primrec_conjTest.comp hconj :)
  have himg : Primrec fun p : α => loopImageTest p.1.1.1 p.1.1.2 p.1.2.2
      ((p.2.1.1.2, p.2.1.2.1.1, p.2.1.2.2.1), p.2.2.1) :=
    (primrec_loopImageTest.comp (((hD.pair hD').pair hh).pair
      (((snd.comp hroot).pair ((fst.comp hroot').pair (fst.comp hg))).pair hWl)) :)
  have hco : ∀ {f : α → List ℤ}, Primrec f → Primrec fun p =>
      componentCocycleTest p.1.1.2.sideComplex p.2.1.2.1.2 (f p) := fun hf =>
    (primrec_componentCocycleTest.comp ((primrec_sideComplex.comp hD').pair
      ((snd.comp hroot').pair hf)) :)
  have hl : Primrec fun p : α => p.1.1.1.chainPairing
      (pairValue (pullList p.1.1.1.sideComplex p.2.1.1.2 p.2.2.2.1 p.2.2.1))
      (pairValue (pullList p.1.1.1.sideComplex p.2.1.1.2 p.2.2.2.2 p.2.2.1)) :=
    (primrec_pairing.comp ((hchain hD).pair hpull) :)
  have hr : Primrec fun p : α => p.1.2.1 *
      p.1.1.2.chainPairing (pairValue p.2.2.2.1) (pairValue p.2.2.2.2) :=
    (NormalSurfaces.Conjugacy.primrec_int_mul.comp (fst.comp (snd.comp fst))
      (primrec_pairing.comp ((hchain hD').pair hcl)) :)
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp hc hc') hmir) himg) (hco (fst.comp hcl)))
    (hco (snd.comp hcl))) (Primrec.not.comp (Primrec.eq.comp hl hr).decide)

end Primrec

end LowDimensionalTopology.ListedGroup
