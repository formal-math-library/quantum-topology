/-
Two disjoint annuli with marks and labels on their four boundary circles.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory
import Canon.Lemmas.OpenClosedTFT.DisjointCylinders

/-!
# Two disjoint annuli

An open-closed surface which is not connected and whose boundary circles may be closed string
boundaries or boundary-sector curves.

* `OpenClosedAnnulus.twoAnnuli ε l`: the disjoint union of two copies of the closed annulus
  `circle × [0, 1]`; its four boundary circles, those of the first annulus and then those of
  the second, bear the marks `ε` and the labels `l`.
* `OpenClosedAnnulus.isString_twoAnnuli_iff`, `OpenClosedAnnulus.isEnumeration_twoAnnuli`: its
  string boundaries and their enumerations.
* `OpenClosedAnnulus.not_nonempty_homeomorph_twoAnnuli`: it is not homeomorphic to a connected
  space, so it is neither a cylinder nor a disc.
-/

open Set Surface.CutExamples
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedAnnulus

open OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory

variable {L : Type}

/-- The pieces of `twoAnnuli`: the four boundary circles of the two annuli, in the order of
`cylinderPiece`, with the marks `ε`. -/
def annuliPiece (ε : Fin 4 → Bool) (i : Fin 4) : Piece (Annulus ⊕ Annulus) :=
  ((cylinderPiece i).carrier, Sum.inl (ε i))

/-- The disjoint union of two closed annuli.  Its four boundary circles, the circles
`circle × {0}` and `circle × {1}` of the first annulus and then those of the second, bear the
marks `ε` and the labels `l`. -/
def twoAnnuli (ε : Fin 4 → Bool) (l : Fin 4 → Option L) : OpenClosedBorderedSurface.{0} L where
  W := Annulus ⊕ Annulus
  orientation := annulusOrientation.sum annulusOrientation
  n := 4
  piece := annuliPiece ε
  label := l
  isPieceOf := by
    intro i
    fin_cases i
    exacts [(twoCylinders L).isPieceOf (0 : Fin 4), (twoCylinders L).isPieceOf (1 : Fin 4),
      (twoCylinders L).isPieceOf (2 : Fin 4), (twoCylinders L).isPieceOf (3 : Fin 4)]
  boundary_subset := (twoCylinders L).boundary_subset
  meet := by
    intro i j hij z hz
    have h := ((twoCylinders L).meet i j hij z hz).1
    fin_cases i <;> exact absurd h (Set.notMem_empty z)
  ends_subset := fun i z hz => absurd hz (Set.notMem_empty z)

/-- The circle `k` of `twoAnnuli ε l` is a string exactly when it has no label; it is then a
closed string, incoming when its mark is `true` and outgoing when its mark is `false`. -/
theorem isString_twoAnnuli_iff (ε : Fin 4 → Bool) (l : Fin 4 → Option L) (e : Bool)
    (s : Option (L × L)) (k : Fin 4) :
    IsString (twoAnnuli ε l) e s k ↔ l k = none ∧ ε k = e ∧ s = none := by
  constructor
  · rintro ⟨hl, hd, hs⟩
    refine ⟨hl, hd, ?_⟩
    cases s with
    | none => rfl
    | some ab =>
      obtain ⟨a, b⟩ := ab
      obtain ⟨-, I, x, y, hp, -⟩ := hs
      have h2 := congrArg Prod.snd hp
      exact absurd h2 (by simp [twoAnnuli, annuliPiece])
  · rintro ⟨hl, hd, rfl⟩
    exact ⟨hl, hd, rfl⟩

/-- An enumeration of the closed strings of `twoAnnuli ε l`. -/
theorem isEnumeration_twoAnnuli (ε : Fin 4 → Bool) (l : Fin 4 → Option L) {m n : ℕ}
    (inc : Fin m → Fin 4) (out : Fin n → Fin 4) (hinc : Function.Injective inc)
    (hout : Function.Injective out) (h1 : ∀ i, l (inc i) = none ∧ ε (inc i) = true)
    (h2 : ∀ j, l (out j) = none ∧ ε (out j) = false)
    (h3 : ∀ k, l k = none → ε k = true → k ∈ range inc)
    (h4 : ∀ k, l k = none → ε k = false → k ∈ range out) :
    IsEnumeration (twoAnnuli ε l) (fun _ => none) (fun _ => none) inc out :=
  ⟨hinc, hout, fun i => (isString_twoAnnuli_iff ε l true none (inc i)).2
      ⟨(h1 i).1, (h1 i).2, rfl⟩,
    fun j => (isString_twoAnnuli_iff ε l false none (out j)).2 ⟨(h2 j).1, (h2 j).2, rfl⟩,
    fun k s hk => by
      obtain ⟨a, b, -⟩ := (isString_twoAnnuli_iff ε l true s k).1 hk
      exact h3 k a b,
    fun k s hk => by
      obtain ⟨a, b, -⟩ := (isString_twoAnnuli_iff ε l false s k).1 hk
      exact h4 k a b⟩

/-- Two disjoint annuli are not homeomorphic to a connected space. -/
theorem not_nonempty_homeomorph_twoAnnuli (ε : Fin 4 → Bool) (l : Fin 4 → Option L) (X : Type)
    [TopologicalSpace X] [ConnectedSpace X] : ¬ Nonempty ((twoAnnuli ε l).W ≃ₜ X) := by
  rintro ⟨f⟩
  have : ConnectedSpace (Annulus ⊕ Annulus) :=
    f.symm.surjective.connectedSpace f.symm.continuous
  rcases isClopen_iff.1 (isClopen_range_inl (X := Annulus) (Y := Annulus)) with h | h
  · have h0 : Sum.inl (annulusPt 0) ∈ range (Sum.inl : Annulus → Annulus ⊕ Annulus) :=
      mem_range_self _
    rw [h] at h0
    exact Set.notMem_empty _ h0
  · have h0 : Sum.inr (annulusPt 0) ∈ range (Sum.inl : Annulus → Annulus ⊕ Annulus) := by
      rw [h]
      exact mem_univ _
    obtain ⟨x, hx⟩ := h0
    exact Sum.inl_ne_inr hx

end OpenClosedAnnulus

end
