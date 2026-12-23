import Canon.Other.Proofs.Lemmas.Knot.Flyping.CycleCount
import Canon.Other.Proofs.Lemmas.Knot.Flyping.LeafRegion

/-!
# The counting bound of a flip

A leaf `T` of the upper sphere is bounded by one curve `γ`. Off `γ` the upper sphere keeps all
other curves. In the lower sphere `T` ties the ends of the chords of `γ` to its pieces, and the
two pieces at each edge without points to each other; these ties and any further ones merge the
curves by no more than the chords of `γ` in black faces, the bands at `T` and the further ties
allow, less the dimension of any cycles among the ties of the chords.
-/

namespace Canon.Flyping.State

variable {C : Type*} {F : Frame C} (S : State F)

/-- Setting a curve aside leaves one curve less in the upper sphere. -/
theorem classCount_topStep_ne_add_one [Finite C] (γ : S.TopNode) :
    classCount (fun a b : {a : S.TopPoint // (⟦a⟧ : S.TopNode) ≠ γ} =>
      S.TopStep (.inl a.1) (.inl b.1)) + 1 = S.numTop :=
  classCount_ne_add_one _ γ

/-- The pieces of the faces in a region. -/
abbrev RegionPiece (T : S.TopRegion) : Type _ :=
  {q : S.FacePiece // S.vertexRegion (.inl q) = T} ⊕
    {q : S.HolePiece // S.vertexRegion (.inr (.inl q)) = T}

/-- A flip in the lower sphere: the arcs less the chords of `γ`, the ends of those chords tied to
the pieces beside them on `T`, the pieces at each edge without points at `T` tied, and further
ties `E`. -/
inductive FlipStep (T : S.TopRegion) (γ : S.TopNode)
    (E : Set ((S.Point ⊕ S.RegionPiece T) × (S.Point ⊕ S.RegionPiece T))) :
    S.Point ⊕ S.RegionPiece T → S.Point ⊕ S.RegionPiece T → Prop
  | link {a b : S.Point} (h : S.BottomLink a b) : FlipStep T γ E (.inl a) (.inl b)
  | faceChord (p : S.FaceItem) (h : S.node (.inl p) ≠ γ) :
      FlipStep T γ E (.inl (.inl (.inl p))) (.inl (.inl (.inl (S.faceMate p))))
  | holeChord (q : S.HoleItem) (h : S.node (.inr q) ≠ γ) :
      FlipStep T γ E (.inl (.inl (S.holeBottom q))) (.inl (.inl (S.holeBottom (S.holeMate q))))
  | faceEnd (p : S.FaceItem) (g : {g : S.Gap // S.IsFaceGap g})
      (hg : g.1 = S.faceBefore p ∨ g.1 = S.faceAfter p) (hT : S.regionAt g.1 = T) :
      FlipStep T γ E (.inl (.inl (.inl p))) (.inr (.inl ⟨Quotient.mk _ g, hT⟩))
  | holeEnd (q : S.HoleItem) (g : {g : S.Gap // S.IsHoleGap g})
      (hg : g.1 = S.holeBefore q ∨ g.1 = S.holeAfter q) (hT : S.regionAt g.1 = T) :
      FlipStep T γ E (.inl (.inl (S.holeBottom q))) (.inr (.inr ⟨Quotient.mk _ g, hT⟩))
  | empty (k : C × Bool) (hb : S.band k.1 = false) (h0 : S.numEnds k = 0)
      (hT : S.regionAt (.blackSide k (Fin.last _)) = T) :
      FlipStep T γ E (.inr (.inl ⟨Quotient.mk _ ⟨.whiteSide k (Fin.last _), trivial⟩,
          (S.regionAt_last k).symm.trans hT⟩))
        (.inr (.inr ⟨Quotient.mk _ ⟨.blackSide k (Fin.last _), trivial⟩, hT⟩))
  | extra {u v : S.Point ⊕ S.RegionPiece T} (h : (u, v) ∈ E) : FlipStep T γ E u v

/-- The chords of the curve of a leaf, by their ends before which the leaf lies. -/
abbrev LeafChord (T : S.TopRegion) : Type _ :=
  {p // S.regionAt (S.faceBefore p) = T} ⊕ {q // S.regionAt (S.holeBefore q) = T}

/-- The tie of a chord: from its end to the piece before that. -/
def chordTie (T : S.TopRegion) :
    S.LeafChord T → (S.Point ⊕ S.RegionPiece T) × (S.Point ⊕ S.RegionPiece T)
  | .inl p => (.inl (.inl (.inl p.1)), .inr (.inl
      ⟨Quotient.mk _ ⟨S.faceBefore p.1, by rcases p.1 with p | v <;> trivial⟩, p.2⟩))
  | .inr q => (.inl (.inl (S.holeBottom q.1)), .inr (.inr
      ⟨Quotient.mk _ ⟨S.holeBefore q.1, by rcases q.1 with q | v <;> trivial⟩, q.2⟩))

open Classical in
/-- **The bound of a flip.** On a leaf `T` of `γ` the flipped lower sphere has at least one curve
and one for each band at `T` more than the old one, less the chords of `γ` in black faces and the
further ties; and one more for each dimension of weights on the chords of `γ` that are orthogonal
to the differences at their ties of all weights constant on the old curves. -/
theorem numBottom_add_one_le [Fintype C] (hF : F.IsSpherical) (hS : S.IsNonCrossing)
    {T : S.TopRegion} {γ : S.TopNode} (hT : ∀ x, S.regionAt (S.before x) = T → S.node x = γ)
    (E : Set ((S.Point ⊕ S.RegionPiece T) × (S.Point ⊕ S.RegionPiece T)))
    {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (d : M →ₗ[ZMod 2] (S.LeafChord T → ZMod 2))
    (hd : ∀ g, ∀ f : S.Point ⊕ S.RegionPiece T → ZMod 2,
      (∀ a b, S.BottomStep a b → f (.inl a) = f (.inl b)) →
        ∑ i, d g i * (f (S.chordTie T i).1 + f (S.chordTie T i).2) = 0) :
    S.numBottom + 1 + Nat.card {c // S.band c = true ∧ S.regionAt (.corner (c, true) 0) = T} +
        Module.finrank (ZMod 2) (LinearMap.range d) ≤
      classCount (S.FlipStep T γ E) + Nat.card {q // S.regionAt (S.holeBefore q) = T} +
        Nat.card E := by
  classical
  have : Finite S.FacePiece := Quotient.finite _
  have : Finite S.HolePiece := Quotient.finite _
  let Empty' := {k // (S.band k.1 = false ∧ S.numEnds k = 0) ∧
    S.regionAt (.blackSide k (Fin.last _)) = T}
  let ι := {p // S.regionAt (S.faceBefore p) = T} ⊕ {q // S.regionAt (S.holeBefore q) = T} ⊕
    Empty' ⊕ E
  let a : ι → S.Point ⊕ S.RegionPiece T
    | .inl p => .inl (.inl (.inl p.1))
    | .inr (.inl q) => .inl (.inl (S.holeBottom q.1))
    | .inr (.inr (.inl k)) => .inr (.inl ⟨Quotient.mk _ ⟨.whiteSide k.1 (Fin.last _), trivial⟩,
        (S.regionAt_last k.1).symm.trans k.2.2⟩)
    | .inr (.inr (.inr e)) => e.1.1
  let b : ι → S.Point ⊕ S.RegionPiece T
    | .inl p => .inr (.inl
        ⟨Quotient.mk _ ⟨S.faceBefore p.1, by rcases p.1 with p | v <;> trivial⟩, p.2⟩)
    | .inr (.inl q) => .inr (.inr
        ⟨Quotient.mk _ ⟨S.holeBefore q.1, by rcases q.1 with q | v <;> trivial⟩, q.2⟩)
    | .inr (.inr (.inl k)) =>
        .inr (.inr ⟨Quotient.mk _ ⟨.blackSide k.1 (Fin.last _), trivial⟩, k.2.2⟩)
    | .inr (.inr (.inr e)) => e.1.2
  let R : S.Point ⊕ S.RegionPiece T → S.Point ⊕ S.RegionPiece T → Prop :=
    fun x y => ∃ u v, S.BottomStep u v ∧ x = .inl u ∧ y = .inl v
  have hstep : ∀ x y, S.FlipStep T γ E x y →
      Relation.EqvGen (fun x y => R x y ∨ ∃ i, a i = x ∧ b i = y) x y := by
    intro x y h
    cases h with
    | link h => exact .rel _ _ (.inl ⟨_, _, .inr (.inl h), rfl, rfl⟩)
    | faceChord p h => exact .rel _ _ (.inl ⟨_, _, .inl ⟨p, rfl, rfl⟩, rfl, rfl⟩)
    | holeChord q h => exact .rel _ _ (.inl ⟨_, _, .inr (.inr ⟨q, rfl, rfl⟩), rfl, rfl⟩)
    | faceEnd p g hg hT' =>
      obtain ⟨g, hgap⟩ := g
      rcases hg with rfl | rfl
      · exact .rel _ _ (.inr ⟨.inl ⟨p, hT'⟩, rfl, rfl⟩)
      · have hstep : S.FaceStep (S.faceBefore (S.faceMate p)) (S.faceAfter p) :=
          .inr ⟨S.faceMate p, rfl, by rw [S.faceMate_mate]⟩
        refine .trans _ (.inl (.inl (.inl (S.faceMate p)))) _
          (.rel _ _ (.inl ⟨_, _, .inl ⟨p, rfl, rfl⟩, rfl, rfl⟩)) (.rel _ _ (.inr
            ⟨.inl ⟨S.faceMate p, (S.regionAt_of_faceStep hstep).trans hT'⟩, rfl, ?_⟩))
        exact congrArg (Sum.inr ∘ Sum.inl)
          (Subtype.ext (Quotient.sound (Relation.EqvGen.rel _ _ hstep)))
    | holeEnd q g hg hT' =>
      obtain ⟨g, hgap⟩ := g
      rcases hg with rfl | rfl
      · exact .rel _ _ (.inr ⟨.inr (.inl ⟨q, hT'⟩), rfl, rfl⟩)
      · have hstep : S.HoleStep (S.holeBefore (S.holeMate q)) (S.holeAfter q) :=
          .inr ⟨S.holeMate q, rfl, by rw [S.holeMate_mate]⟩
        refine .trans _ (.inl (.inl (S.holeBottom (S.holeMate q)))) _
          (.rel _ _ (.inl ⟨_, _, .inr (.inr ⟨q, rfl, rfl⟩), rfl, rfl⟩)) (.rel _ _ (.inr
            ⟨.inr (.inl ⟨S.holeMate q, (S.regionAt_of_holeStep hstep).trans hT'⟩), rfl, ?_⟩))
        exact congrArg (Sum.inr ∘ Sum.inr)
          (Subtype.ext (Quotient.sound (Relation.EqvGen.rel _ _ hstep)))
    | empty k hb h0 hT' =>
      exact .rel _ _ (.inr ⟨.inr (.inr (.inl ⟨k, ⟨hb, h0⟩, hT'⟩)), rfl, rfl⟩)
    | extra h => exact .rel _ _ (.inr ⟨.inr (.inr (.inr ⟨_, h⟩)), rfl, rfl⟩)
  have h₁ := classCount_le_of_forall hstep
  let := Fintype.ofFinite E
  let d' : M →ₗ[ZMod 2] (ι → ZMod 2) := LinearMap.pi fun
    | .inl p => LinearMap.proj (.inl p) ∘ₗ d
    | .inr (.inl q) => LinearMap.proj (.inr q) ∘ₗ d
    | .inr (.inr _) => 0
  have hd' : ∀ g, ∀ f : S.Point ⊕ S.RegionPiece T → ZMod 2, (∀ x y, R x y → f x = f y) →
      ∑ i, d' g i * (f (a i) + f (b i)) = 0 := by
    intro g f hf
    have key := hd g f fun u v h => hf _ _ ⟨u, v, h, rfl, rfl⟩
    rw [Fintype.sum_sum_type] at key
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
      Finset.sum_eq_zero (f := fun x : Empty' ⊕ E => d' g (.inr (.inr x)) *
        (f (a (.inr (.inr x))) + f (b (.inr (.inr x))))) fun x _ => zero_mul _, add_zero]
    exact key
  have h₂ := classCount_add_finrank_le R a b d' hd'
  have hrank : Module.finrank (ZMod 2) (LinearMap.range d) ≤
      Module.finrank (ZMod 2) (LinearMap.range d') := by
    have hker : LinearMap.ker d' ≤ LinearMap.ker d := fun g hg => by
      refine LinearMap.mem_ker.2 (funext ?_)
      rintro (p | q)
      exacts [congrFun hg (.inl p), congrFun hg (.inr (.inl q))]
    have := Module.Finite.equiv (LinearMap.quotKerEquivRange d').symm
    exact (LinearMap.quotKerEquivRange d).symm.finrank_eq.trans_le <| le_of_le_of_eq
      (LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective hker))
      (LinearMap.quotKerEquivRange d').finrank_eq
  have h₃ : classCount R = S.numBottom + Nat.card (S.RegionPiece T) :=
    classCount_sum_isolated S.BottomStep
  have h₄ := S.le_card_pieces_of_leaf hF hS hT
  have hι : Nat.card ι = Nat.card {p // S.regionAt (S.faceBefore p) = T} +
      (Nat.card {q // S.regionAt (S.holeBefore q) = T} + (Nat.card Empty' + Nat.card E)) := by
    rw [Nat.card_sum, Nat.card_sum, Nat.card_sum]
  have h₅ : Nat.card Empty' = Nat.card {k // (S.band k.1 = false ∧ S.numEnds k = 0) ∧
      S.regionAt (.blackSide k (Fin.last _)) = T} := rfl
  rw [Nat.card_sum] at h₃
  omega

/-- Half of the items of a leaf's curve in black faces lie with their first side on the leaf. -/
theorem two_mul_card_holeBefore_eq [Fintype C] (hF : F.IsSpherical) (hS : S.IsNonCrossing)
    {T : S.TopRegion} {γ : S.TopNode}
    (hT : ∀ x, S.node x = γ ↔ S.regionAt (S.before x) = T ∨ S.regionAt (S.after x) = T) :
    2 * Nat.card {q // S.regionAt (S.holeBefore q) = T} =
      Nat.card {q // S.node (.inr q) = γ} := by
  classical
  have hafter : ∀ q, S.regionAt (S.holeBefore (S.holeMate q)) = S.regionAt (S.holeAfter q) :=
    fun q => by
      have h := S.regionAt_before_chord (.inr (S.holeMate q))
      rw [chord_inr, S.holeMate_mate] at h
      exact h
  have hmate : Nat.card {q // S.regionAt (S.holeAfter q) = T} =
      Nat.card {q // S.regionAt (S.holeBefore q) = T} :=
    Nat.card_congr (Equiv.subtypeEquiv S.holeMate fun q => by rw [hafter])
  have hdisj : ∀ q, ¬ (S.regionAt (S.holeBefore q) = T ∧ S.regionAt (S.holeAfter q) = T) :=
    fun q h => S.regionAt_before_ne_after hF hS (.inr q) (h.1.trans h.2.symm)
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun q => hT (.inr q))]
  simp only [Marks.before, Marks.after, Sum.elim_inr]
  rw [Nat.card_congr (subtypeOrEquiv _ _ (Pi.disjoint_iff.2 fun q =>
      Prop.disjoint_iff.2 (hdisj q))),
    Nat.card_sum, hmate]
  omega

end Canon.Flyping.State
