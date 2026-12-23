/-
The parts of coordinates and the components of their flags.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellHomology
import Canon.Lemmas.NormalSurface.Gluing.Parts
import Canon.Lemmas.NormalSurfaces.Pattern.EdgeSwitches

/-!
# Parts and components

A set of pieces that holds both or neither of any two adjacent pieces cuts coordinates into two
parts.  The flags of the part keep their pieces, renumbered, so the components of the two parts
are no more than those of the whole
(`NormalSurfaces.numFlagComponents_part_le`).  Hence compatible solutions are sums of no more
connected ones than their flags have components, and when the Euler characteristic is twice
that number, every summand has Euler characteristic two
(`NormalSurfaces.exists_eq_sum_two`).

This file contains lemmas and auxiliary definitions only.
-/

open StateCircles

namespace NormalSurfaces

open TetrahedralGluing NormalSurface FlagSurface

variable {τ : Type} (g : TetrahedralGluing τ) {x : τ × Fin 10 → ℕ}

/-- The number of components of the flags of a solution. -/
noncomputable def numFlagComponents
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)) : ℕ :=
  Nat.card (Quotient (flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx)))

/-- Adjacency of pieces is symmetric. -/
theorem piecesAdjacent_symm {p q : τ × Fin 10 × ℕ} (h : g.PiecesAdjacent x p q) :
    g.PiecesAdjacent x q p := by
  obtain ⟨a, b, i, hab, hp, hq, hqa⟩ := h
  have h₁ := g.partner_partner (p.1, a)
  have h₂ := g.vertexMap_partner (p.1, a)
  have he : (q.1, (g.partner (p.1, a)).2) = g.partner (p.1, a) := Prod.ext hq rfl
  refine ⟨(g.partner (p.1, a)).2, g.vertexMap (p.1, a) b, i,
    g.vertexMap_self (p.1, a) ▸ (g.vertexMap _).injective.ne hab, hqa, ?_, ?_⟩
  · rw [he, h₁]
  · rw [he, h₁, h₂]
    simpa using hp

/-- The set holds both or neither of two adjacent pieces. -/
def IsPieceSet (x : τ × Fin 10 → ℕ) (R : Set (τ × Fin 10 × ℕ)) : Prop :=
  ∀ p q, g.PiecesAdjacent x p q → (p ∈ R ↔ q ∈ R)

variable {g} {R : Set (τ × Fin 10 × ℕ)}

/-- The complement of such a set is one again. -/
theorem IsPieceSet.compl (h : IsPieceSet g x R) : IsPieceSet g x Rᶜ := fun p q e =>
  not_congr (h p q e)

open scoped Classical in
/-- The numbers of the pieces in a set. -/
noncomputable def piecePart (x : τ × Fin 10 → ℕ) (R : Set (τ × Fin 10 × ℕ))
    (r : τ × Fin 10) : ℕ :=
  Nat.count (fun j => (r.1, r.2, j) ∈ R) (x r)

/-- An arc is on a piece of the set. -/
def IsArcInSet (x : τ × Fin 10 → ℕ) (R : Set (τ × Fin 10 × ℕ)) (f : τ × Fin 4) (b : Fin 4)
    (i : ℕ) : Prop :=
  ∃ p ∈ R, p.1 = f.1 ∧ IsPieceArc x p f.2 b i

/-- A part is at most the whole. -/
theorem piecePart_le : piecePart x R ≤ x := fun r => by
  classical
  exact Nat.count_le _

/-- Two complementary parts add up to the whole. -/
theorem piecePart_add_compl : piecePart x R + piecePart x Rᶜ = x := funext fun r => by
  classical
  simp only [Pi.add_apply, piecePart, Nat.count_eq_card_filter_range, Set.mem_compl_iff]
  exact (Finset.card_filter_add_card_filter_not _).trans (Finset.card_range _)

/-- A part solves the matching equations. -/
theorem arcSum_piecePart_eq (hc : IsCompatible x)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    (hR : IsPieceSet g x R) (f : τ × Fin 4) (b : Fin 4) :
    arcSum (piecePart x R) f b = arcSum (piecePart x R) (g.partner f) (g.vertexMap f b) := by
  classical
  have he : piecePart x R =
      fun p => ((Finset.range (x p)).filter fun j => (p.1, p.2, j) ∈ R).card :=
    funext fun p => Nat.count_eq_card_filter_range _ _
  rw [he]
  convert g.arcSum_part_eq hc hx (fun p q e hp => (hR p q e).1 hp) f b using 3

variable (hc : IsCompatible x)

include hc in
/-- An arc is on a piece of the set when its piece is in the set. -/
theorem isArcInSet_iff {p : τ × Fin 10 × ℕ} {a b : Fin 4} {i : ℕ} (hp : IsPieceArc x p a b i) :
    IsArcInSet x R (p.1, a) b i ↔ p ∈ R :=
  ⟨fun ⟨_, hq, ht, ha⟩ => hc.isPieceArc_inj ha hp ht ▸ hq, fun h => ⟨p, h, rfl, hp⟩⟩

include hc in
/-- Glued arcs are both or neither on pieces of the set. -/
theorem IsPieceSet.isArcInSet_iff_partner
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    (hR : IsPieceSet g x R) {t : τ} {a b : Fin 4} {i : ℕ} (hab : a ≠ b)
    (hi : i < arcSum x (t, a) b) :
    IsArcInSet x R (t, a) b i ↔ IsArcInSet x R (g.partner (t, a)) (g.vertexMap (t, a) b) i := by
  obtain ⟨p, rfl, hp⟩ := hc.exists_isPieceArc hi
  obtain ⟨q, hq, hqa⟩ := hc.exists_isPieceArc (hi.trans_eq (hx (p.1, a) b))
  have h := isArcInSet_iff (R := R) hc hqa
  rw [hq] at h
  rw [isArcInSet_iff hc hp]
  exact (hR p q ⟨a, b, i, hab, hp, hq, hqa⟩).trans h.symm

open scoped Classical in
/-- The piece with its number in the part. -/
noncomputable def partPiece (R : Set (τ × Fin 10 × ℕ)) (p : τ × Fin 10 × ℕ) :
    τ × Fin 10 × ℕ :=
  (p.1, p.2.1, Nat.count (fun j => (p.1, p.2.1, j) ∈ R) p.2.2)

/-- A piece of the set has a number in the part. -/
theorem partPiece_lt {p : τ × Fin 10 × ℕ} (hp : p ∈ R) (hj : p.2.2 < x (p.1, p.2.1)) :
    (partPiece R p).2.2 < piecePart x R (p.1, p.2.1) := by
  classical
  exact lt_of_lt_of_le (Nat.lt_succ_self _)
    ((Nat.count_succ_eq_succ_count (p := fun j => (p.1, p.2.1, j) ∈ R) hp).symm.le.trans
      (Nat.count_monotone _ hj))

include hc in
open scoped Classical in
/-- **The number of an arc in the part counts the arcs of the part below it.** -/
theorem pieceLayer_partPiece {p : τ × Fin 10 × ℕ} (hR : p ∈ R) {a b : Fin 4} {i : ℕ}
    (hp : IsPieceArc x p a b i) :
    pieceLayer (piecePart x R) p.1 p.2.1 (partPiece R p).2.2 b =
      Nat.count (IsArcInSet x R (p.1, a) b) i := by
  obtain ⟨t, k, j⟩ := p
  obtain ⟨hj, hk, rfl⟩ := hp
  dsimp only at hj hk ⊢
  have hab := ne_of_arcNumber hk
  have htri : ∀ n, n ≤ x (t, b.castLE (by norm_num)) →
      Nat.count (IsArcInSet x R (t, a) b) n =
        Nat.count (fun i => (t, b.castLE (by norm_num), i) ∈ R) n := by
    intro n hn
    simp only [Nat.count_eq_card_filter_range]
    refine congrArg Finset.card (Finset.filter_congr fun i hi => ?_)
    have harc : IsPieceArc x (t, b.castLE (by norm_num), i) a b i :=
      ⟨lt_of_lt_of_le (Finset.mem_range.1 hi) hn, arcNumber_corner hab, by simp [pieceLayer]⟩
    exact isArcInSet_iff hc harc
  rcases eq_or_isMiddleType_of_arcNumber hk with hkb | hm
  · obtain rfl : k = b.castLE (by norm_num) := Fin.ext hkb
    simp only [pieceLayer, if_pos hkb, partPiece]
    exact (htri j hj.le).symm
  have hne : k.val ≠ b.val := by
    unfold IsMiddleType at hm
    omega
  set T := x (t, b.castLE (by norm_num)) with hT
  have hpT : piecePart x R (t, b.castLE (by norm_num)) =
      Nat.count (IsArcInSet x R (t, a) b) T := (htri T le_rfl).symm
  have hshift : ∀ i < x (t, k),
      IsArcInSet x R (t, a) b (T + i) ↔
        (t, k, if k.val < 7 ∧ ¬(b.val = 0 ∨ b.val = k.val - 3) then x (t, k) - 1 - i else i) ∈
          R := by
    intro i hi
    refine isArcInSet_iff hc (p := (t, k, _)) ⟨?_, hk, ?_⟩
    · dsimp only
      split_ifs <;> omega
    · simp only [pieceLayer, if_neg hne]
      split_ifs <;> omega
  by_cases hrev : k.val < 7 ∧ ¬(b.val = 0 ∨ b.val = k.val - 3)
  · simp only [pieceLayer, if_neg hne, if_pos hrev, partPiece]
    change _ = Nat.count _ (T + (x (t, k) - 1 - j))
    rw [Nat.count_add, hpT]
    have hcount := NormalSurfaces.count_reverse (M := x (t, k))
      (P := fun i => (t, k, i) ∈ R) (P' := fun i => IsArcInSet x R (t, a) b (T + i))
      (fun i hi => by simpa only [if_pos hrev] using hshift i hi) (x (t, k) - 1 - j) (by omega)
    rw [show x (t, k) - (x (t, k) - 1 - j) = j + 1 by omega,
      Nat.count_succ_eq_succ_count (p := fun i => (t, k, i) ∈ R) hR] at hcount
    simp only [piecePart] at hcount ⊢
    omega
  · simp only [pieceLayer, if_neg hne, if_neg hrev, partPiece]
    rw [Nat.count_add, hpT]
    refine congrArg _ ?_
    simp only [Nat.count_eq_card_filter_range]
    refine congrArg Finset.card (Finset.filter_congr fun i hi => ?_)
    have := hshift i ((Finset.mem_range.1 hi).trans hj)
    rw [if_neg hrev] at this
    exact this.symm

/-- The flag in the part with the renumbered piece and the same seat. -/
noncomputable def partFlag (φ : CellFlag x) (h : φ.pieceOf hc ∈ R) : CellFlag (piecePart x R) :=
  (CellFlag.exists_flag (hc.mono piecePart_le) (p := partPiece R (φ.pieceOf hc))
    (partPiece_lt h (φ.pieceOf_spec hc).2.1) (φ.isFlagSeat_seat hc)).choose

include hc in
/-- The piece and the seat of a flag of the part. -/
theorem partFlag_spec (φ : CellFlag x) (h : φ.pieceOf hc ∈ R) :
    (partFlag hc φ h).pieceOf (hc.mono piecePart_le) = partPiece R (φ.pieceOf hc) ∧
      (partFlag hc φ h).seat = φ.seat :=
  (CellFlag.exists_flag (hc.mono piecePart_le) (p := partPiece R (φ.pieceOf hc))
    (partPiece_lt h (φ.pieceOf_spec hc).2.1) (φ.isFlagSeat_seat hc)).choose_spec

include hc in
open scoped Classical in
/-- The number of a flag of the part. -/
theorem partFlag_index (φ : CellFlag x) (h : φ.pieceOf hc ∈ R) :
    (partFlag hc φ h).index =
      Nat.count (IsArcInSet x R (φ.tetrahedron, φ.face) φ.corner) φ.index := by
  obtain ⟨hp, hs⟩ := partFlag_spec hc φ h
  obtain ⟨h₁, h₂⟩ := φ.pieceOf_spec hc
  have hy := ((partFlag hc φ h).pieceOf_spec (hc.mono piecePart_le)).2.2.2
  simp only [CellFlag.seat, Prod.mk.injEq] at hs
  rw [hp, hs.2.1] at hy
  rw [← hy, ← h₁]
  exact pieceLayer_partPiece hc h h₂

include hc in
/-- Changing the end commutes with renumbering. -/
theorem partFlag_endPerm (φ : CellFlag x) (h : φ.pieceOf hc ∈ R)
    (h' : (endPerm x φ).pieceOf hc ∈ R) :
    partFlag hc (endPerm x φ) h' = endPerm (piecePart x R) (partFlag hc φ h) := by
  obtain ⟨hp, hs⟩ := partFlag_spec hc φ h
  obtain ⟨hp', hs'⟩ := partFlag_spec hc (endPerm x φ) h'
  obtain ⟨e₁, e₂⟩ := φ.endPerm_pieceOf hc
  obtain ⟨k₁, k₂⟩ := (partFlag hc φ h).endPerm_pieceOf (hc.mono piecePart_le)
  exact CellFlag.eq_of_pieceOf _ (by rw [hp', e₁, k₁, hp]) (by rw [hs', e₂, k₂, hs])

variable (hoct : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1)

include hc hoct in
/-- Changing the face at the end commutes with renumbering. -/
theorem partFlag_sidePerm (φ : CellFlag x) (h : φ.pieceOf hc ∈ R)
    (h' : (sidePerm x φ).pieceOf hc ∈ R) :
    partFlag hc (sidePerm x φ) h' = sidePerm (piecePart x R) (partFlag hc φ h) := by
  obtain ⟨hp, hs⟩ := partFlag_spec hc φ h
  obtain ⟨hp', hs'⟩ := partFlag_spec hc (sidePerm x φ) h'
  obtain ⟨e₁, e₂⟩ := φ.sidePerm_pieceOf hc hoct
  obtain ⟨k₁, k₂⟩ := (partFlag hc φ h).sidePerm_pieceOf (hc.mono piecePart_le)
    fun t k hk => (piecePart_le _).trans (hoct t k hk)
  exact CellFlag.eq_of_pieceOf _ (by rw [hp', e₁, k₁, hp]) (by rw [hs', e₂, k₂, hp, hs, partPiece])

variable (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))

include hc in
/-- The piece across the arc is in the set with the piece. -/
theorem IsPieceSet.mem_sheetPerm_iff (hR : IsPieceSet g x R) (φ : CellFlag x) :
    φ.pieceOf hc ∈ R ↔ (g.sheetPerm hx φ).pieceOf hc ∈ R := by
  obtain ⟨h₁, h₂⟩ := φ.pieceOf_spec hc
  obtain ⟨k₁, k₂⟩ := (g.sheetPerm hx φ).pieceOf_spec hc
  refine hR _ _ ⟨φ.face, φ.corner, φ.index, φ.face_ne_corner, h₂, ?_⟩
  rw [h₁]
  exact ⟨k₁, k₂⟩

include hc in
/-- Changing the tetrahedron commutes with renumbering. -/
theorem partFlag_sheetPerm (hR : IsPieceSet g x R) (φ : CellFlag x) (h : φ.pieceOf hc ∈ R)
    (h' : (g.sheetPerm hx φ).pieceOf hc ∈ R) :
    partFlag hc (g.sheetPerm hx φ) h' =
      g.sheetPerm (arcSum_piecePart_eq hc hx hR) (partFlag hc φ h) := by
  classical
  obtain ⟨hp, hs⟩ := partFlag_spec hc φ h
  obtain ⟨hp', hs'⟩ := partFlag_spec hc (g.sheetPerm hx φ) h'
  have ht : (partFlag hc φ h).tetrahedron = φ.tetrahedron := by
    rw [← ((partFlag hc φ h).pieceOf_spec (hc.mono piecePart_le)).1, hp,
      ← (φ.pieceOf_spec hc).1, partPiece]
  have ht' : (partFlag hc (g.sheetPerm hx φ) h').tetrahedron =
      (g.sheetPerm hx φ).tetrahedron := by
    rw [← ((partFlag hc _ h').pieceOf_spec (hc.mono piecePart_le)).1, hp',
      ← ((g.sheetPerm hx φ).pieceOf_spec hc).1, partPiece]
  simp only [CellFlag.seat, Prod.mk.injEq] at hs hs'
  have hi : (partFlag hc (g.sheetPerm hx φ) h').index = (partFlag hc φ h).index := by
    rw [partFlag_index hc _ h', partFlag_index hc φ h]
    simp only [Nat.count_eq_card_filter_range]
    refine congrArg Finset.card (Finset.filter_congr fun i hi => ?_)
    exact (hR.isArcInSet_iff_partner hc hx φ.face_ne_corner
      ((Finset.mem_range.1 hi).trans φ.index_lt)).symm
  refine CellFlag.ext ?_ ?_ ?_ ?_ ?_
  · show _ = (g.partner ((partFlag hc φ h).tetrahedron, (partFlag hc φ h).face)).1
    rw [ht, hs.1]
    exact ht'
  · show _ = (g.partner ((partFlag hc φ h).tetrahedron, (partFlag hc φ h).face)).2
    rw [ht, hs.1]
    exact hs'.1
  · show _ = g.vertexMap ((partFlag hc φ h).tetrahedron, (partFlag hc φ h).face)
      (partFlag hc φ h).corner
    rw [ht, hs.1, hs.2.1]
    exact hs'.2.1
  · show _ = g.vertexMap ((partFlag hc φ h).tetrahedron, (partFlag hc φ h).face)
      (partFlag hc φ h).far
    rw [ht, hs.1, hs.2.2]
    exact hs'.2.2
  · exact hi

include hc hoct in
/-- **The components of the two parts are no more than those of the whole.** -/
theorem numFlagComponents_part_le [Finite τ] (hR : IsPieceSet g x R) :
    numFlagComponents g (arcSum_piecePart_eq hc hx hR) +
        numFlagComponents g (arcSum_piecePart_eq hc hx hR.compl) ≤
      numFlagComponents g hx := by
  classical
  let sY := flagSetoid (endPerm (piecePart x R)) (sidePerm (piecePart x R))
    (g.sheetPerm (arcSum_piecePart_eq hc hx hR))
  let sZ := flagSetoid (endPerm (piecePart x Rᶜ)) (sidePerm (piecePart x Rᶜ))
    (g.sheetPerm (arcSum_piecePart_eq hc hx hR.compl))
  let proj : CellFlag x → Quotient sY ⊕ Quotient sZ := fun φ =>
    if h : φ.pieceOf hc ∈ R then .inl (Quotient.mk sY (partFlag hc φ h))
    else .inr (Quotient.mk sZ (partFlag hc φ h))
  have hinv : flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) ≤ Setoid.ker proj := by
    refine flagSetoid_le (fun φ => ?_) (fun φ => ?_) (fun φ => ?_) <;> rw [Setoid.ker_def]
    · have e := (φ.endPerm_pieceOf hc).1
      by_cases h : φ.pieceOf hc ∈ R
      · simp only [proj, dif_pos h, dif_pos (e.symm ▸ h : (endPerm x φ).pieceOf hc ∈ R)]
        rw [partFlag_endPerm hc φ h]
        exact congrArg _ (Quotient.sound (flagSetoid_apply₀ _ _ _ _))
      · simp only [proj, dif_neg h, dif_neg (e.symm ▸ h : ¬(endPerm x φ).pieceOf hc ∈ R)]
        rw [partFlag_endPerm (R := Rᶜ) hc φ h]
        exact congrArg _ (Quotient.sound (flagSetoid_apply₀ _ _ _ _))
    · have e := (φ.sidePerm_pieceOf hc hoct).1
      by_cases h : φ.pieceOf hc ∈ R
      · simp only [proj, dif_pos h, dif_pos (e.symm ▸ h : (sidePerm x φ).pieceOf hc ∈ R)]
        rw [partFlag_sidePerm hc hoct φ h]
        exact congrArg _ (Quotient.sound (flagSetoid_apply₁ _ _ _ _))
      · simp only [proj, dif_neg h, dif_neg (e.symm ▸ h : ¬(sidePerm x φ).pieceOf hc ∈ R)]
        rw [partFlag_sidePerm (R := Rᶜ) hc hoct φ h]
        exact congrArg _ (Quotient.sound (flagSetoid_apply₁ _ _ _ _))
    · have e := hR.mem_sheetPerm_iff hc hx φ
      by_cases h : φ.pieceOf hc ∈ R
      · simp only [proj, dif_pos h, dif_pos (e.1 h)]
        rw [partFlag_sheetPerm hc hx hR φ h]
        exact congrArg _ (Quotient.sound (flagSetoid_apply₂ _ _ _ _))
      · simp only [proj, dif_neg h, dif_neg fun h' => h (e.2 h')]
        rw [partFlag_sheetPerm (R := Rᶜ) hc hx hR.compl φ h]
        exact congrArg _ (Quotient.sound (flagSetoid_apply₂ _ _ _ _))
  have hlift : ∀ (S : Set (τ × Fin 10 × ℕ)) (ψ : CellFlag (piecePart x S)),
      ∃ φ, ∃ h : φ.pieceOf hc ∈ S, partFlag hc φ h = ψ := by
    intro S ψ
    have hcy := hc.mono (piecePart_le (x := x) (R := S))
    obtain ⟨⟨t, k, r⟩, hp⟩ : ∃ p, ψ.pieceOf hcy = p := ⟨_, rfl⟩
    have hr := (ψ.pieceOf_spec hcy).2.1
    have hs := ψ.isFlagSeat_seat hcy
    rw [hp] at hr hs
    obtain ⟨j, hj, hjS, hjr⟩ := NormalSurfaces.exists_count_eq (P := fun i => (t, k, i) ∈ S) _ _ hr
    obtain ⟨φ, hφ, hφs⟩ := CellFlag.exists_flag hc (p := (t, k, j)) hj hs
    have h : φ.pieceOf hc ∈ S := hφ ▸ hjS
    obtain ⟨k₁, k₂⟩ := partFlag_spec hc φ h
    refine ⟨φ, h, CellFlag.eq_of_pieceOf hcy ?_ (k₂.trans hφs)⟩
    rw [k₁, hφ, hp, partPiece, hjr]
  have hsurj : Function.Surjective (Quotient.lift proj fun _ _ e => hinv e) := by
    rintro (u | u) <;> induction u using Quotient.inductionOn with
    | _ ψ =>
      obtain ⟨φ, h, rfl⟩ := hlift _ ψ
      refine ⟨Quotient.mk _ φ, ?_⟩
      first
        | exact dif_pos h
        | exact dif_neg (show ¬φ.pieceOf hc ∈ R from h)
  exact Nat.card_sum.symm.trans_le (Nat.card_le_card_of_surjective _ hsurj)

/-- A compatible solution that is not zero has a component. -/
theorem numFlagComponents_pos [Finite τ] (hc : IsCompatible x) (h : ∃ p, 0 < x p) :
    1 ≤ numFlagComponents g hx := by
  obtain ⟨⟨t, k⟩, hp⟩ := h
  obtain ⟨s, hs⟩ := exists_isFlagSeat k
  obtain ⟨φ, -⟩ := CellFlag.exists_flag hc (p := (t, k, 0)) hp hs
  exact Nat.one_le_iff_ne_zero.2 (Nat.card_ne_zero.2 ⟨⟨Quotient.mk _ φ⟩, inferInstance⟩)

/-- **A compatible solution is a sum of no more connected ones than it has components.** -/
theorem exists_eq_sum_connected_card [Finite τ] (x : τ × Fin 10 → ℕ) :
    ∀ hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b), IsCompatible x →
      (∀ t k, 7 ≤ k.val → x (t, k) ≤ 1) →
        ∃ L : Multiset (τ × Fin 10 → ℕ), L.sum = x ∧ L.card ≤ numFlagComponents g hx ∧
          ∀ c ∈ L, (∀ f b, arcSum c f b = arcSum c (g.partner f) (g.vertexMap f b)) ∧
            g.IsConnectedCoordinates c ∧ c ≤ x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro hx hc hoct
    by_cases h0 : x = 0
    · exact ⟨0, by simp [h0], by simp, by simp⟩
    obtain ⟨k, hk⟩ := Function.ne_iff.1 h0
    have hpos : ∃ p, 0 < x p := ⟨k, Nat.pos_of_ne_zero hk⟩
    by_cases hcon : g.IsConnectedCoordinates x
    · refine ⟨{x}, by simp, by simpa using numFlagComponents_pos hx hc hpos, fun c hm => ?_⟩
      rw [Multiset.mem_singleton] at hm
      subst hm
      exact ⟨hx, hcon, le_rfl⟩
    obtain ⟨p, q, hp, hq, hpq⟩ : ∃ p q : τ × Fin 10 × ℕ, p.2.2 < x (p.1, p.2.1) ∧
        q.2.2 < x (q.1, q.2.1) ∧ ¬ Relation.ReflTransGen (g.PiecesAdjacent x) p q := by
      by_contra! h
      exact hcon ⟨hpos, h⟩
    let R : Set (τ × Fin 10 × ℕ) := {r | Relation.ReflTransGen (g.PiecesAdjacent x) p r}
    have hR : IsPieceSet g x R := fun a b e =>
      ⟨fun h => h.tail e, fun h => h.tail (piecesAdjacent_symm g e)⟩
    have hlt : ∀ (S : Set (τ × Fin 10 × ℕ)) (r : τ × Fin 10 × ℕ), r.2.2 < x (r.1, r.2.1) →
        r ∈ Sᶜ → piecePart x S < x := by
      intro S r hr hrS
      refine lt_of_le_of_ne piecePart_le fun e => ?_
      have h := congrFun (piecePart_add_compl (x := x) (R := S)) (r.1, r.2.1)
      have h₁ := partPiece_lt hrS hr
      rw [Pi.add_apply, e] at h
      omega
    obtain ⟨L, hL, hLn, hL'⟩ := ih _ (hlt R q hq hpq) (arcSum_piecePart_eq hc hx hR)
      (hc.mono piecePart_le) fun t k hk => (piecePart_le _).trans (hoct t k hk)
    obtain ⟨M, hM, hMn, hM'⟩ :=
      ih _ (hlt Rᶜ p hp (fun h => h Relation.ReflTransGen.refl))
        (arcSum_piecePart_eq hc hx hR.compl) (hc.mono piecePart_le) fun t k hk =>
          (piecePart_le _).trans (hoct t k hk)
    refine ⟨L + M, by rw [Multiset.sum_add, hL, hM, piecePart_add_compl], ?_, fun c hm => ?_⟩
    · rw [Multiset.card_add]
      exact (Nat.add_le_add hLn hMn).trans (numFlagComponents_part_le hc hoct hx hR)
    · rcases Multiset.mem_add.1 hm with h | h
      · exact ⟨(hL' c h).1, (hL' c h).2.1, (hL' c h).2.2.trans piecePart_le⟩
      · exact ⟨(hM' c h).1, (hM' c h).2.1, (hM' c h).2.2.trans piecePart_le⟩

include hoct in
/-- Connected solutions whose Euler characteristics add up to at most twice their number. -/
theorem euler_le_of_connected [Fintype τ] (hrev : g.HasNoReversedEdge) (hc : IsCompatible x)
    (L : Multiset (τ × Fin 10 → ℕ)) :
    (∀ c ∈ L, (∀ f b, arcSum c f b = arcSum c (g.partner f) (g.vertexMap f b)) ∧
      g.IsConnectedCoordinates c ∧ c ≤ x) →
    (∀ f b, arcSum L.sum f b = arcSum L.sum (g.partner f) (g.vertexMap f b)) ∧
      ∀ χ, g.HasEulerCharacteristic L.sum χ → χ ≤ 2 * L.card ∧
        (χ = 2 * L.card → ∀ c ∈ L, g.HasEulerCharacteristic c 2) := by
  induction L using Multiset.induction with
  | empty =>
    intro _
    refine ⟨fun f b => by simp [arcSum], fun χ hχ => ?_⟩
    unfold HasEulerCharacteristic eulerTwice coordinateWeight at hχ
    simp [edgeCount, arcSum] at hχ
    exact ⟨by simp; omega, by simp⟩
  | cons d L ih =>
    intro hL
    obtain ⟨hd, hdc, hdx⟩ := hL d (Multiset.mem_cons_self d L)
    obtain ⟨hLs, hLχ⟩ := ih fun c hm => hL c (Multiset.mem_cons_of_mem hm)
    rw [Multiset.sum_cons]
    refine ⟨g.arcSum_add_eq_partner hd hLs, fun χ hχ => ?_⟩
    obtain ⟨χd, hχd⟩ := g.exists_hasEulerCharacteristic hd
    obtain ⟨χL, hχL⟩ := g.exists_hasEulerCharacteristic hLs
    have he := hχ.unique g (HasEulerCharacteristic.add g hrev hd hχd hχL)
    have h2 := HasEulerCharacteristic.le_two g hd (hc.mono hdx)
      (fun t k hk => (hdx _).trans (hoct t k hk)) hrev hdc hχd
    obtain ⟨hb, hb'⟩ := hLχ χL hχL
    rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    refine ⟨by omega, fun heq c hm => ?_⟩
    rcases Multiset.mem_cons.1 hm with rfl | hm
    · exact (show χd = 2 by omega) ▸ hχd
    · exact hb' (by omega) c hm

include hc hoct in
/-- **When the Euler characteristic is twice the number of components, the solution is a sum of
connected ones of Euler characteristic two.** -/
theorem exists_eq_sum_two [Fintype τ] (hrev : g.HasNoReversedEdge)
    (hχ : g.HasEulerCharacteristic x (2 * numFlagComponents g hx)) :
    ∃ L : Multiset (τ × Fin 10 → ℕ), L.sum = x ∧ L.card = numFlagComponents g hx ∧
      ∀ c ∈ L, (∀ f b, arcSum c f b = arcSum c (g.partner f) (g.vertexMap f b)) ∧
        g.IsConnectedCoordinates c ∧ c ≤ x ∧ g.HasEulerCharacteristic c 2 := by
  obtain ⟨L, hL, hn, hL'⟩ := exists_eq_sum_connected_card (g := g) x hx hc hoct
  obtain ⟨hb, hb'⟩ := (euler_le_of_connected hoct hrev hc L hL').2
    (2 * numFlagComponents g hx) (by simp only [hL]; exact hχ)
  exact ⟨L, hL, by omega, fun c hm => ⟨(hL' c hm).1, (hL' c hm).2.1, (hL' c hm).2.2,
    hb' (by omega) c hm⟩⟩

end NormalSurfaces
