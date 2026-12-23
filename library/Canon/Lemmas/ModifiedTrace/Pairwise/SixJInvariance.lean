/-
Modified 6j-symbols of a pairwise ambidextrous family.
-/
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.TrivalentInvariance
import Canon.Lemmas.FurtherTheory.RelativeModular.AmbidextrousTrace
import Canon.Lemmas.ModifiedTrace.Pairwise.Graphs

/-!
# Modified 6j-symbols of a pairwise ambidextrous family

For a pairwise ambidextrous family the modified 6j-symbol of a labelled tetrahedron with colours in
the family is the renormalised invariant of its graph on the sphere: every cut of that graph at a
colour in the family gives the same number. When the family has shifts, this independence of the cut
holds for every graph on the sphere.

A pairwise ambidextrous family is a trivalent-ambidextrous pair, so its symbols are multilinear in
the vectors at the vertices and unchanged by the reversal of an edge and by the rotations of the
tetrahedron.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w v u

namespace ModifiedTrace

open PivotalCategoryB TensorCat TetrahedralLabelling

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {A : ObjectProperty C} {d : C → k}

attribute [local instance] leftDualPairing edgePairing

variable (h : IsPairwiseAmbidextrous k A d)

include h in
/-- The value of a stable marked drawing is the renormalised invariant of its graph. -/
theorem IsPairwiseAmbidextrous.cutValue_eq (P : MarkedDrawing C) (hP : A P.edge.1)
    (hs : ¬HasColoredRow (IsUnstable A d) (P.lower ≫ P.upper)) :
    P.cutValue k d = h.renormalizedValue (P.lower ≫ P.upper) := by
  rw [h.renormalizedValue_eq_partialTrace (obj := id) hP P.lower P.upper P.rowIso hs]
  dsimp only [MarkedDrawing.cutValue, MarkedDrawing.cutEnd]
  rw [partialTraceMinus_eq_ptrLeft, partialTracePlus_eq_ptrRight]
  rfl

include h in
/-- Two cuts of one stable graph on the sphere at colours in the family give the same number. -/
theorem IsPairwiseAmbidextrous.cutValue_eq_of_stable {P P' : MarkedDrawing C}
    (hs : ¬HasColoredRow (IsUnstable A d) (P.lower ≫ P.upper))
    (hP : A P.edge.1) (hP' : A P'.edge.1) (hG : P.SameGraph P') :
    P.cutValue k d = P'.cutValue k d := by
  have hm := Quot.eqvGen_exact hG
  rw [h.cutValue_eq P hP hs,
    h.cutValue_eq P' hP' (mt (hasColoredRow_iff_of_sphereMoves hm).2 hs)]
  exact h.renormalizedValue_eq_of_sphereMoves hm hs

include h in
/-- With shifts, two cuts of any graph on the sphere at colours in the family give the same
number. -/
theorem IsPairwiseAmbidextrous.cutValue_eq_of_sameGraph (hA : HasShifts A) {P P' : MarkedDrawing C}
    (hP : A P.edge.1) (hP' : A P'.edge.1) (hG : P.SameGraph P') :
    P.cutValue k d = P'.cutValue k d :=
  h.cutValue_eq_of_stable (h.not_hasColoredRow_isUnstable hA _) hP hP' hG

omit [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] in
/-- The rows of the tetrahedral graph have no colour but those of the six edges. -/
theorem not_hasColoredRow_tetrahedralGraph {B : ObjectProperty C} {L : TetrahedralLabelling C}
    (hL : ∀ a b h, ¬B (L.edgeEnd a b h).1) (x : ∀ τ, L.multiplicitySpace τ) :
    ¬HasColoredRow B ((L.tetrahedralGraph x).lower ≫ (L.tetrahedralGraph x).upper) := by
  have hends : ∀ τ, ¬IsColoredRow id B (L.ends τ) := fun τ => by
    simp [IsColoredRow, TetrahedralLabelling.ends, hL]
  have hv : ∀ p τ q, ¬IsColoredRow id B p → ¬IsColoredRow id B q →
      ¬HasColoredRow B (L.vertexAmong x p τ q) := fun p τ q hp hq hu => by
    obtain hu | hu := (hasColoredRow_map_of _).1 hu
    · exact (isColoredRow_append.1 hu).elim hp hq
    · exact (isColoredRow_append.1 hu).elim hp
        fun hu => (isColoredRow_append.1 hu).elim (hends τ) hq
  have hc : ∀ p a b hab q, ¬IsColoredRow id B p → ¬IsColoredRow id B q →
      ¬HasColoredRow B (L.capAmong p a b hab q) := fun p a b hab q hp hq hu => by
    obtain hu | hu := (hasColoredRow_map_of _).1 hu
    · refine (isColoredRow_append.1 hu).elim hp fun hu => ?_
      obtain ⟨e, he, hBe⟩ := hu
      obtain rfl | he := List.mem_cons.1 he
      · exact hL a b hab hBe
      obtain rfl | he := List.mem_cons.1 he
      · exact hL b a _ hBe
      exact hq ⟨e, he, hBe⟩
    · exact (isColoredRow_append.1 hu).elim hp hq
  have hcomp : ∀ {a b c : Drawings (graphCoupons C)} (f : a ⟶ b) (g : b ⟶ c),
      ¬HasColoredRow B f → ¬HasColoredRow B g → ¬HasColoredRow B (f ≫ g) :=
    fun f g hf hg hu => ((hasColoredRow_comp f g).1 hu).elim hf hg
  refine hcomp _ _ ?_ (hc _ _ _ _ _ not_isColoredRow_nil not_isColoredRow_nil)
  refine hcomp _ _ (hv _ _ _ ?_ ?_) <| hcomp _ _ (hv _ _ _ ?_ ?_) <| hcomp _ _ (hv _ _ _ ?_ ?_) <|
    hcomp _ _ (hc _ _ _ _ _ ?_ ?_) <| hcomp _ _ (hc _ _ _ _ _ ?_ ?_) <|
    hcomp _ _ (hv _ _ _ ?_ ?_) <| hcomp _ _ (hc _ _ _ _ _ ?_ ?_) <|
    hcomp _ _ (hc _ _ _ _ _ ?_ ?_) <| hc _ _ _ _ _ ?_ ?_
  all_goals simp [IsColoredRow, TetrahedralLabelling.ends, hL]

include h in
/-- Every cut of the graph of a labelled tetrahedron at a colour in the family gives the modified
6j-symbol, when the six colours are in the family. -/
theorem IsPairwiseAmbidextrous.cutValue_eq_modifiedSixJ_of_sameGraph {L : TetrahedralLabelling C}
    (hL : ∀ a b h, A (L.edgeEnd a b h).1) (x : ∀ τ, L.multiplicitySpace τ) {P : MarkedDrawing C}
    (hP : A P.edge.1) (hG : (L.tetrahedralGraph x).SameGraph P) :
    P.cutValue k d = L.modifiedSixJ k A d x :=
  (modifiedSixJ_eq_cutValue L (hL 2 0 _) x).trans (h.cutValue_eq_of_stable
    (not_hasColoredRow_tetrahedralGraph (fun a b hab => h.not_isUnstable (hL a b hab)) x)
    (hL 2 0 _) hP hG) |>.symm

include h

/-- The object of an end of a colour in the family is in the family, with the same value of
`d`. -/
theorem IsPairwiseAmbidextrous.signedEnd {e : C × Bool} (he : A e.1) :
    A (PivotalCategoryB.signedEnd id e) ∧ d (PivotalCategoryB.signedEnd id e) = d e.1 :=
  h.isTrivalentAmbidextrous.signedEnd he

/-- The rotations of the tetrahedron keep the modified 6j-symbol of symmetrised vectors. -/
theorem IsPairwiseAmbidextrous.isRelabelInvariant (σ : alternatingGroup (Fin 4))
    (L : TetrahedralLabelling C) (hL : ∀ a b h, A (L.edgeEnd a b h).1)
    (x : ∀ τ, L.multiplicitySpace τ) (hx : L.IsSymmetrized x) :
    (L.relabel σ).modifiedSixJ k A d (fun τ => x (σ * τ)) = L.modifiedSixJ k A d x :=
  h.isTrivalentAmbidextrous.isRelabelInvariant σ L hL x hx

variable (L : TetrahedralLabelling C) (hL : ∀ a b h, A (L.edgeEnd a b h).1)

include hL

/-- The modified 6j-symbol is multilinear in the vectors at the frame. -/
theorem IsPairwiseAmbidextrous.exists_multilinearMap_frame :
    ∃ Ψ : MultilinearMap k (fun v => L.multiplicitySpace (frame v)) k,
      ∀ x, L.modifiedSixJ k A d x = Ψ fun v => x (frame v) :=
  h.isTrivalentAmbidextrous.exists_multilinearMap_frame L hL

/-- The modified 6j-symbol is multilinear in one chosen vector at each vertex. -/
theorem IsPairwiseAmbidextrous.exists_multilinearMap (t : Fin 4 → alternatingGroup (Fin 4))
    (ht : ∀ v, (t v).1 0 = v) :
    ∃ Φ : MultilinearMap k (fun v => L.multiplicitySpace (t v)) k,
      ∀ x, L.IsSymmetrized x → L.modifiedSixJ k A d x = Φ fun v => x (t v) :=
  h.isTrivalentAmbidextrous.exists_multilinearMap L hL t ht

/-- The reversal of an edge with the dual colour keeps the modified 6j-symbol. -/
theorem IsPairwiseAmbidextrous.modifiedSixJ_reverse (s : Sym2 (Fin 4))
    (x : ∀ τ, L.multiplicitySpace τ) :
    (L.reverse s).modifiedSixJ k A d (L.reverseVectors s x) = L.modifiedSixJ k A d x :=
  h.isTrivalentAmbidextrous.modifiedSixJ_reverse L hL s x

end ModifiedTrace
