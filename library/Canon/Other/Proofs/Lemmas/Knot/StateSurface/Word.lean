import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Sides
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Readings of band paths

A band path is a list of slots, each crossing the band of its crossing from the side of the slot
to the side of its band partner, without turning back. Between two bands it runs along a side, and
this run reads as the quotient of the two faces on the left in the free group on faces. A
non-trivial product of syllables that alternate between two free factors does not vanish.
-/

namespace Canon.UnorientedDiagram

variable (D : UnorientedDiagram)

/-- The reading of a run along a side from one slot to another. -/
def transfer (S : Finset (Fin D.numCrossings)) (a b : Fin D.numCrossings × Fin 4) :
    FreeGroup (D.GluedFace S) :=
  FreeGroup.of (D.leftFace S a) * (FreeGroup.of (D.leftFace S b))⁻¹

/-- The reading of a band path between two slots at which it starts and ends. -/
def reading (S : Finset (Fin D.numCrossings)) :
    (Fin D.numCrossings × Fin 4) → List (Fin D.numCrossings × Fin 4) →
      (Fin D.numCrossings × Fin 4) → FreeGroup (D.GluedFace S)
  | k, [], k' => D.transfer S k k'
  | k, x :: L, k' => D.transfer S k x * reading S (D.arcPartner true x) L k'

/-- The bands of a list follow one another along sides, from the side of `k` to that of `k'`. -/
def SidesJoin : (Fin D.numCrossings × Fin 4) → List (Fin D.numCrossings × Fin 4) →
    (Fin D.numCrossings × Fin 4) → Prop
  | k, [], k' => D.side k = D.side k'
  | k, x :: L, k' => D.side k = D.side x ∧ SidesJoin (D.arcPartner true x) L k'

/-- No band of a list is followed by the same band backwards. -/
def NoBacktrack (L : List (Fin D.numCrossings × Fin 4)) : Prop :=
  L.IsChain fun x y => y ≠ D.arcPartner true x

/-- Band paths in `S` that return to their circle read trivially only from one face of a side to
another one of the same side. -/
def PathsInject (S : Finset (Fin D.numCrossings)) : Prop :=
  ∀ k L k', L ≠ [] → D.SidesJoin k L k' → D.NoBacktrack L → (∀ x ∈ L, x.1 ∈ S) →
    D.circleAt k = D.circleAt k' → D.reading S k L k' = 1 →
      D.side k = D.side k' ∧ D.leftFace S k ≠ D.leftFace S k'

variable {D} {S T : Finset (Fin D.numCrossings)} {a b c k k' : Fin D.numCrossings × Fin 4}
  {L L₁ L₂ : List (Fin D.numCrossings × Fin 4)}

/-- Standing still reads trivially. -/
@[simp] theorem transfer_self : D.transfer S a a = 1 := mul_inv_cancel _

/-- A run along a side reads trivially exactly when its two faces agree. -/
theorem transfer_eq_one_iff : D.transfer S a b = 1 ↔ D.leftFace S a = D.leftFace S b := by
  rw [transfer, mul_inv_eq_one]
  exact FreeGroup.of_injective.eq_iff

/-- Runs compose. -/
@[simp] theorem transfer_mul_transfer : D.transfer S a b * D.transfer S b c = D.transfer S a c := by
  simp [transfer, mul_assoc]

/-- A reading splits at a band. -/
theorem reading_append (x : Fin D.numCrossings × Fin 4) :
    D.reading S k (L₁ ++ x :: L₂) k' =
      D.reading S k L₁ x * D.reading S (D.arcPartner true x) L₂ k' := by
  induction L₁ generalizing k with
  | nil => rfl
  | cons y L₁ ih => simp only [List.cons_append, reading, ih, mul_assoc]

/-- Joining splits at a band. -/
theorem sidesJoin_append (x : Fin D.numCrossings × Fin 4) :
    D.SidesJoin k (L₁ ++ x :: L₂) k' ↔
      D.SidesJoin k L₁ x ∧ D.SidesJoin (D.arcPartner true x) L₂ k' := by
  induction L₁ generalizing k with
  | nil => rfl
  | cons y L₁ ih => simp only [List.cons_append, SidesJoin, ih, and_assoc]

/-- A reading goes to the reading with faces glued further. -/
theorem map_coarsen_reading (h : T ⊆ S) :
    FreeGroup.map (coarsen h) (D.reading S k L k') = D.reading T k L k' := by
  induction L generalizing k with
  | nil => simp [reading, transfer]
  | cons x L ih => simp [reading, transfer, ih]

/-- Injectivity passes to the larger sets of bands, for paths in the smaller one. -/
theorem PathsInject.of_subset (hT : D.PathsInject T) (h : T ⊆ S) (hne : L ≠ [])
    (hj : D.SidesJoin k L k') (hn : D.NoBacktrack L) (hL : ∀ x ∈ L, x.1 ∈ T)
    (hc : D.circleAt k = D.circleAt k') (h1 : D.reading S k L k' = 1) :
    D.side k = D.side k' ∧ D.leftFace S k ≠ D.leftFace S k' := by
  obtain ⟨hs, hf⟩ := hT k L k' hne hj hn hL hc (by rw [← map_coarsen_reading h, h1, map_one])
  exact ⟨hs, fun he => hf (by rw [← coarsen_leftFace h, he, coarsen_leftFace])⟩

section Syllables

variable {ι : Type*} {β : ι → Type*}

/-- An element of one of two or more free factors, in their free product. -/
abbrev syllable (P : ι) : FreeGroup (β P) →* FreeGroup (Σ P, β P) := FreeGroup.map (Sigma.mk P)

/-- The reduced word of an element begins in the factor `P`. -/
def StartsIn [DecidableEq ι] [∀ P, DecidableEq (β P)] (P : ι) (g : FreeGroup (Σ P, β P)) : Prop :=
  ∃ l ∈ g.toWord.head?, l.1.1 = P

variable [DecidableEq ι] [∀ P, DecidableEq (β P)] {P P' : ι} {g : FreeGroup (Σ P, β P)}

/-- An element that begins in a factor is not trivial. -/
theorem StartsIn.ne_one (h : StartsIn P g) : g ≠ 1 := by
  rintro rfl
  obtain ⟨l, hl, -⟩ := h
  simp at hl

/-- The reduced word of a syllable is the word of its element in its factor. -/
theorem toWord_syllable (x : FreeGroup (β P)) :
    (syllable P x).toWord = x.toWord.map fun l => (⟨P, l.1⟩, l.2) := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := x), syllable, FreeGroup.map.mk, FreeGroup.toWord_mk]
  refine FreeGroup.IsReduced.reduce_eq ?_
  exact (List.isChain_map _).2 (FreeGroup.isReduced_toWord.imp fun a b h he =>
    h (eq_of_heq (Sigma.mk.inj_iff.1 he).2))

/-- A non-trivial syllable before an element that begins in another factor begins in its own. -/
theorem startsIn_syllable_mul {x : FreeGroup (β P)} (hx : x ≠ 1)
    (hg : g = 1 ∨ ∃ P', P' ≠ P ∧ StartsIn P' g) : StartsIn P (syllable P x * g) := by
  have hne : x.toWord ≠ [] := fun h => hx (FreeGroup.toWord_eq_nil_iff.1 h)
  have hred : FreeGroup.IsReduced ((syllable P x).toWord ++ g.toWord) := by
    refine List.isChain_append.2 ⟨FreeGroup.isReduced_toWord, FreeGroup.isReduced_toWord, ?_⟩
    intro a ha b hb he
    rcases hg with rfl | ⟨P', hP', l, hl, rfl⟩
    · simp at hb
    · rw [toWord_syllable, List.getLast?_map] at ha
      obtain ⟨a', -, rfl⟩ := Option.mem_map.1 ha
      obtain rfl : l = b := Option.mem_unique hl hb
      exact absurd (congrArg Sigma.fst he).symm hP'
  obtain ⟨l, t, hl⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨(⟨P, l.1⟩, l.2), ?_, rfl⟩
  rw [FreeGroup.toWord_mul, hred.reduce_eq, toWord_syllable, hl]
  simp

end Syllables

end Canon.UnorientedDiagram
