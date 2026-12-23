import Canon.Lemmas.WFoam.CappedWen

/-!
# Arrow diagrams on the strand with a wen

The value of a homomorphic expansion on the wen is an arrow diagram on one strand placed on
the strand after the wen (Bar-Natan and Dancso, *Finite type invariants of w-knotted objects
II*, Section 4.6). This file shows that every arrow diagram on the skeleton of the wen is of
this form.

A diagram on this skeleton is one open strand whose word has an odd number of wens
(`WFoamB.WenStrand.eq_strandMarks_of_counts`). The relations FR move the wens of a valid
diagram to the ends of its edges, at the price of a sign for every arrow tail, and W² removes
them in pairs (`WFoamB.ArrowSpace.exists_of_eq_smul_mapWords_wenNorm`); the factor is not zero,
so the wen that is left can be brought to the start of the strand. Hence every element of the
space of arrow diagrams of degree `m` on the skeleton of the wen is an element of degree `m` of
the algebra of arrow diagrams on one strand, placed after the wen
(`WFoamB.ArrowSpace.part_wen_le_map`), and every family of maps has a value on the wen
(`WFoamB.ArrowSpace.exists_isWenValue_of_family`).
-/

namespace WFoamB

open Diagram

/-! ### Words with their wens at the end -/

/-- The word of the arrow ends of a word, followed by one wen when the number of wens of the
word is odd. -/
def wenNorm (w : List Mark) : List Mark :=
  (w.filter fun x => x ≠ Mark.wen) ++ List.replicate (wenCount w % 2) Mark.wen

/-- A word in which no wen is followed by a mark is the word of its arrow ends, followed by one
wen when the number of its wens is odd. -/
theorem wenNorm_eq_self : ∀ w : List Mark, (∀ x, ¬[Mark.wen, x] <:+: w) → wenNorm w = w
  | [], _ => rfl
  | a :: t, ht => by
    by_cases ha : a = Mark.wen
    · subst ha
      cases t with
      | nil => rfl
      | cons b t => exact absurd (List.infix_cons_iff.2 (Or.inl (by simp))) (ht b)
    · have ih := wenNorm_eq_self t fun x hx => ht x (List.infix_cons_iff.2 (Or.inr hx))
      have hc : wenCount (a :: t) = wenCount t := List.count_cons_of_ne ha
      unfold wenNorm at ih ⊢
      rw [List.filter_cons_of_pos (by simpa using ha), hc, List.cons_append, ih]

/-- Two words with the same arrow ends and the same parity of the number of wens have the same
word with the wens at the end. -/
theorem wenNorm_congr {u v : List Mark}
    (hf : (u.filter fun x => x ≠ Mark.wen) = v.filter fun x => x ≠ Mark.wen)
    (hc : wenCount u % 2 = wenCount v % 2) : wenNorm u = wenNorm v := by
  unfold wenNorm
  rw [hf, hc]

namespace ArrowSpace

variable (K : Type*) [Field K]

/-- **The wens of an arrow diagram move to the ends of the edges**: a valid arrow diagram is,
in the space of arrow diagrams on skeleta with wens, a multiple by a factor that is not zero
of the diagram in which every word is the word of its arrow ends, followed by one wen when the
number of its wens is odd. The relations FR move the wens along each edge and W² removes them
in pairs. -/
theorem exists_of_eq_smul_mapWords_wenNorm {d : Diagram Unit} (hd : d.Valid) :
    ∃ c : K, c ≠ 0 ∧ of K false d = c • of K false (d.mapWords wenNorm) := by
  induction h : d.wenWeight using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    by_cases hex : ∃ w ∈ d.words, ∃ x, [Mark.wen, x] <:+: w
    · obtain ⟨w, hw, x, hx⟩ := hex
      obtain ⟨g, c, hf, hc, hlt, hc0, e⟩ := exists_of_eq_smul_mapWords K hd hw hx
      have hv : (d.mapWords g).Valid := hd.mapWords fun u => List.Perm.of_eq (hf u)
      obtain ⟨c', hc0', e'⟩ := ih _ (h ▸ hlt) hv rfl
      refine ⟨c * c', mul_ne_zero hc0 hc0', ?_⟩
      have hfg : wenNorm ∘ g = wenNorm := funext fun u => wenNorm_congr (hf u) (hc u)
      rw [e, e', mapWords_mapWords, hfg, mul_smul]
    · have hm : ∀ w ∈ d.words, wenNorm w = w := fun w hw =>
        wenNorm_eq_self w fun x hx => hex ⟨w, hw, x, hx⟩
      exact ⟨1, one_ne_zero, by rw [mapWords_eq_self hm, one_smul]⟩

end ArrowSpace

namespace WenStrand

open ArrowWord StrandDiagram VertexPush CappedStrand

/-! ### Diagrams on one open strand -/

/-- The arrow diagram on one open strand with the word `z` of marks and `q` arrows: the strand
runs from the tangle end `0` to the tangle end `1`. -/
def strandMarks (z : List Mark) (q : ℕ) : Diagram Unit :=
  Diagram.mk 2 [] 0 [(End.tangle 0, z, End.tangle 1)] [] (List.replicate q ())

/-- A diagram on one open strand is valid exactly when the arrow ends of its word are the ends
of its arrows. -/
theorem valid_strandMarks_iff (z : List Mark) (q : ℕ) :
    (strandMarks z q).Valid ↔ (z.filter fun x => x ≠ Mark.wen).Perm
      ((List.range q).flatMap fun c => [Mark.over c, Mark.under c]) := by
  have h1 : (strandMarks z q).strandEnds = [End.tangle 0, End.tangle 1] := rfl
  have h2 : (strandMarks z q).skeletonEnds = [End.tangle 0, End.tangle 1] := rfl
  have h3 : (strandMarks z q).marks = z ++ [] := rfl
  have h4 : (strandMarks z q).chords.length = q := List.length_replicate
  unfold Valid
  rw [h1, h2, h3, h4, List.append_nil]
  exact and_iff_right (List.Perm.refl _)

/-- A diagram on one strand placed after the wen is the diagram on one open strand whose word
is a wen followed by the word of the diagram. -/
theorem place_wen (D : StrandDiagram 1) :
    StrandDiagram.place wen ![End.tangle 0] D =
      strandMarks (Mark.wen :: (D.1 0).map ofEnd) D.degree := by
  change Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.wen] ++ ((D.1 0).map ofEnd ++ []),
    End.tangle 1)] [] (List.replicate D.degree ()) = _
  rw [List.append_nil]
  rfl

/-- Which diagrams lie on the skeleton of the wen: an arrow diagram that has the numbers of
tangle ends, of vertices, of caps and of closed components of the wen, and its edge with its
wen parity, is a diagram on one open strand with an odd number of wens. -/
theorem eq_strandMarks_of_counts {d : Diagram Unit}
    (hl : d.loops.length = (wen : Diagram Bool).loops.length)
    (he : d.ends = (wen : Diagram Bool).ends)
    (hv : d.vertices.length = (wen : Diagram Bool).vertices.length)
    (hc : d.caps = (wen : Diagram Bool).caps)
    (hp : d.edgeParities.Perm (wen : Diagram Bool).edgeParities) :
    ∃ w : List Mark, d = strandMarks w d.chords.length ∧ wenCount w % 2 = 1 := by
  have hvn : d.vertices = [] := List.eq_nil_of_length_eq_zero hv
  have hln : d.loops = [] := List.eq_nil_of_length_eq_zero hl
  have hp' : d.edgeParities = [(End.tangle 0, true, End.tangle 1)] := List.perm_singleton.1 hp
  unfold edgeParities edgeParitiesOf at hp'
  obtain ⟨s, hs, hs'⟩ := List.map_eq_singleton_iff.1 hp'
  obtain ⟨a, w, b⟩ := s
  simp only [Prod.mk.injEq] at hs'
  obtain ⟨rfl, hpar, rfl⟩ := hs'
  refine ⟨w, ?_, ?_⟩
  · have hch : d.chords = List.replicate d.chords.length () :=
      eq_of_length_eq_unit (by rw [List.length_replicate])
    conv_lhs => rw [← mk_eta d, he, hvn, hc, hln, hs, hch]
    rfl
  · unfold edgeParity at hpar
    by_contra hne
    simp [End.isCap, hne] at hpar
    exact hpar rfl

/-- The arrow ends of a valid diagram on one open strand form a diagram on one strand, with as
many arrows. -/
theorem isValid_arrows {z : List Mark} {q : ℕ} (hd : (strandMarks z q).Valid) :
    ArrowWord.IsValid (fun _ : Fin 1 => arrows z) ∧
      (StrandDiagram.ofWord fun _ : Fin 1 => arrows z).degree = q := by
  have hc : (cappedMarks z q).Valid :=
    (valid_cappedMarks_iff z q).2 ((valid_strandMarks_iff z q).1 hd)
  have hon : OnCap (cappedMarks z q) z := ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨(hon.isValid hc).2, (degree_ofWord_arrows hc hon).trans List.length_replicate⟩

variable (K : Type*) [Field K]

/-- **The wens of a diagram on one open strand gather at its start**: in the space of arrow
diagrams on skeleta with wens, a valid diagram on one open strand with an odd number of wens is
a multiple of the diagram of its arrow ends placed after the wen. For a linear map `φ` that
sends the class of a combination of diagrams on one strand to the class of the combination
placed after the wen, it is the image of an element of the algebra of arrow diagrams on one
strand of the degree of the diagram. -/
theorem of_strandMarks_mem (φ : ArrowAlgebra K 1 →ₗ[K] ArrowSpace.Raw K false)
    (hφ : ∀ x : MonoidAlgebra K (StrandDiagram 1), φ (ArrowAlgebra.mk K 1 x) =
      ArrowSpace.mk K false (Finsupp.mapDomain
        (StrandDiagram.place wen ![End.tangle 0]) x.coeff))
    (z : List Mark) (q : ℕ) (hd : (strandMarks z q).Valid) (hodd : wenCount z % 2 = 1) :
    ArrowSpace.of K false (strandMarks z q) ∈ (ArrowAlgebra.degreePart K 1 q).map φ := by
  obtain ⟨hval, hdeg⟩ := isValid_arrows hd
  have hD : (StrandDiagram.ofWord fun _ : Fin 1 => arrows z).1 0 = arrows z :=
    congrFun (StrandDiagram.ofWord_val hval) 0
  have hf : (((Mark.wen :: (arrows z).map ofEnd).filter fun x => x ≠ Mark.wen)) =
      z.filter fun x => x ≠ Mark.wen := by
    have hw : Mark.wen ∉ z.filter fun x => x ≠ Mark.wen := fun h => by
      simpa using (List.mem_filter.1 h).2
    have h1 := map_ofEnd_arrows hw
    rw [arrows_filter] at h1
    rw [List.filter_cons_of_neg (by simp), h1, List.filter_filter]
    simp
  have hd' : (strandMarks (Mark.wen :: (arrows z).map ofEnd) q).Valid := by
    rw [valid_strandMarks_iff] at hd ⊢
    rwa [hf]
  have hn : wenNorm (Mark.wen :: (arrows z).map ofEnd) = wenNorm z := by
    refine wenNorm_congr hf ?_
    have h4 : Mark.wen ∉ (arrows z).map ofEnd := by
      intro h
      obtain ⟨y, -, hy⟩ := List.mem_map.1 h
      rcases y with y | y
      exacts [over_ne_wen y hy, under_ne_wen y hy]
    have h2 : wenCount (Mark.wen :: (arrows z).map ofEnd) = 1 := by
      unfold wenCount
      rw [List.count_cons_self, List.count_eq_zero.2 h4]
    rw [h2, hodd]
  obtain ⟨c, -, e⟩ := ArrowSpace.exists_of_eq_smul_mapWords_wenNorm K hd
  obtain ⟨c', hc', e'⟩ := ArrowSpace.exists_of_eq_smul_mapWords_wenNorm K hd'
  have e1 : (strandMarks z q).mapWords wenNorm = strandMarks (wenNorm z) q := rfl
  have e2 : (strandMarks (Mark.wen :: (arrows z).map ofEnd) q).mapWords wenNorm =
      strandMarks (wenNorm z) q := by
    rw [← hn]
    rfl
  rw [e1] at e
  rw [e2] at e'
  have e3 : ArrowSpace.of K false (strandMarks (wenNorm z) q) =
      c'⁻¹ • ArrowSpace.of K false (strandMarks (Mark.wen :: (arrows z).map ofEnd) q) := by
    rw [e', smul_smul, inv_mul_cancel₀ hc', one_smul]
  rw [e, e3]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    ⟨ArrowAlgebra.of K (StrandDiagram.ofWord fun _ : Fin 1 => arrows z),
      Submodule.subset_span ⟨_, hdeg, rfl⟩, ?_⟩)
  rw [ArrowSpace.placeMap_of K false wen ![End.tangle 0] φ hφ, place_wen, hD, hdeg]

end WenStrand

namespace ArrowSpace

open WenStrand

variable (K : Type*) [Field K]

/-- **The arrow diagrams on the strand with a wen are arrow diagrams on one strand, placed after
the wen**: for a linear map `φ` that sends the class of a combination of diagrams on one strand
to the class of the combination placed after the wen, every element of the space of arrow
diagrams of degree `m` on the skeleton of the wen is the image under `φ` of an element of
degree `m` of the algebra of arrow diagrams on one strand. -/
theorem part_wen_le_map (φ : ArrowAlgebra K 1 →ₗ[K] Raw K false)
    (hφ : ∀ x : MonoidAlgebra K (StrandDiagram 1), φ (ArrowAlgebra.mk K 1 x) =
      mk K false (Finsupp.mapDomain (StrandDiagram.place wen ![End.tangle 0]) x.coeff))
    (m : ℕ) :
    part K false (wTF.gen (Sum.inr ())).1 m ≤ (ArrowAlgebra.degreePart K 1 m).map φ := by
  intro x hx
  obtain ⟨y, rfl, hy⟩ := exists_mk_eq_of_mem_part_false_of_mk_eq K _ m hx (e := wen) rfl
  have hsum : mk K false y = ∑ d ∈ y.support, y d • of K false d :=
    map_mk_eq_sum K false LinearMap.id y
  rw [hsum]
  refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ ?_
  obtain ⟨hv, hm, hl, he, hvl, hc, hp⟩ := hy d hd
  obtain ⟨w, hw, hodd⟩ := eq_strandMarks_of_counts hl he hvl hc hp
  rw [hm] at hw
  rw [hw] at hv ⊢
  exact of_strandMarks_mem K φ hφ w m hv hodd

/-- **Every family of maps has a value on the wen**: for every family `Z` of maps from the
w-tangled foams of each skeleton to the sequences of arrow diagrams on that skeleton there is
an element `W` of the completed algebra of arrow diagrams on one strand that is the value of
`Z` on the wen. -/
theorem exists_isWenValue_of_family
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m) :
    ∃ W : GradedCompletion (ArrowAlgebra.degreePart K 1), IsWenValue K Z W := by
  obtain ⟨φ, hφ⟩ := exists_placeMap K false wen ![End.tangle 0] (by decide) (by decide)
    (by decide)
  exact exists_isPlaced_of_mem_map K wen ![End.tangle 0] φ hφ _ fun m =>
    part_wen_le_map K φ hφ m (Z (wTF.gen (Sum.inr ())).1 (wTF.gen (Sum.inr ())).2 m).2

end ArrowSpace

end WFoamB
