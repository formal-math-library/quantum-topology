/-
Modified 6j-symbols of six indices, as numbers.
-/
import Canon.Lemmas.ComplementaryLemmas.SimpleFamily
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.RecouplingTetrahedron
import Canon.Lemmas.ModifiedTrace.Pairwise.RelativeSpherical
import Canon.RelativeModular.Spherical.BasicData

/-!
# The modified 6j-symbols of basic data

Basic data are simple objects `V i` indexed by a set with an involution `i ↦ i*`, with isomorphisms
`V i ≅ (V i*)ᘁ` for which the two pairings of `V i*` with `V i` agree. Here one object may have
several indices. A tetrahedron labelled by indices has the module `Hom(𝟙, V a ⊗ V b ⊗ V c)` at a
vertex, where `a`, `b`, `c` are the indices of its ends: `i` for an edge `i` that points to the
vertex and `i*` for one that points away. With a vector `e a b c` in each of these modules,
compatible with the cyclic isomorphisms, the modified 6j-symbol of six indices is a number.

## Main definitions

* `FurtherTheory.PublishedSixJ.gptLabelling`: the tetrahedron with six labels.
* `FurtherTheory.PublishedSixJ.BasicData`: basic data, where an object may have several indices.
* `FurtherTheory.PublishedSixJ.BasicData.Choice`: the vectors `e a b c`.
* `FurtherTheory.PublishedSixJ.BasicData.Choice.symbol`: the modified 6j-symbol as a number.

## Main results

* `FurtherTheory.PublishedSixJ.nonempty_basicData_iff`: where no object has two indices, these are
  the basic data `FurtherTheory.BasicData` of a linear category.
* `FurtherTheory.PublishedSixJ.BasicData.Choice.symbol_symm`: the symmetries of the symbol.
* `FurtherTheory.PublishedSixJ.BasicData.Choice.symbol_eq_zero`: where the symbol vanishes.
-/

open CategoryTheory MonoidalCategory StringDiagram PivotalCategoryB TetrahedralLabelling
open RelativeModular

namespace FurtherTheory.PublishedSixJ

universe w₁ w₂ w v u

section Graph

variable {I : Type w₁}

/-- The ends of the six edges of the tetrahedron with the labels `i, j, k, l, m, n`. -/
def gptEdge (i j k l m n : I) : Fin 4 → Fin 4 → I × Bool :=
  ![![(i, true), (l, false), (n, true), (j, false)], ![(l, true), (i, true), (m, false), (k, true)],
    ![(n, false), (m, true), (i, true), (i, false)], ![(j, true), (k, false), (i, true), (i, true)]]

/-- The tetrahedron with the labels `i, j, k, l, m, n` of the published 6j-symbol. The indices at
its vertices are `(i, j, k*)`, `(k, l, m*)`, `(n, l*, j*)` and `(m, n*, i*)`. -/
def gptLabelling (i j k l m n : I) : TetrahedralLabelling I where
  edgeEnd a b _ := gptEdge i j k l m n a b
  edgeEnd_symm a b h := by fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | rfl

/-- The index at an end: `i` for an edge `i` that points to the vertex and `i*` for one that points
away. -/
def endIndex (star : I → I) (e : I × Bool) : I := bif e.2 then e.1 else star e.1

/-- The index at the other end of an edge is the dual one. -/
theorem star_endIndex {star : I → I} (hs : Function.Involutive star) (T : TetrahedralLabelling I)
    (a b : Fin 4) (h : a ≠ b) :
    star (endIndex star (T.edgeEnd a b h)) = endIndex star (T.edgeEnd b a h.symm) := by
  rw [T.edgeEnd_symm a b h]
  obtain ⟨i, _ | _⟩ := T.edgeEnd a b h
  · exact hs i
  · rfl

end Graph

variable {I : Type w₁} {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tetrahedron with the object `V i` in place of an index `i`. -/
def coloured (V : I → C) (T : TetrahedralLabelling I) : TetrahedralLabelling C where
  edgeEnd a b h := (V (T.edgeEnd a b h).1, (T.edgeEnd a b h).2)
  edgeEnd_symm a b h := by rw [T.edgeEnd_symm a b h]

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- Basic data on the objects `V i`: they are simple, without non-zero morphisms between two that
are not isomorphic, there is an involution `i ↦ i*` of the indices, and there are isomorphisms
`w i : V i ≅ (V i*)ᘁ` such that the pairing `V i* ⊗ V i ⟶ 𝟙` of `w i*` and the evaluation is that
of `w i` and the evaluation on the other side.

One object may have several indices, as the modules `V a ≅ V (a + 6)` of quantum `sl(2)` at the
sixth root of unity do. The source allows one index for each object; its basic data are those of a
family in which no two objects are isomorphic, see `nonempty_basicData_iff`. -/
structure BasicData (star : I → I) (V : I → C) extends ComplementaryLemmas.IsSimpleFamily V where
  /-- The map `i ↦ i*` is an involution. -/
  involutive : Function.Involutive star
  /-- The isomorphism of `V i` with the dual of `V j`, where `j` is `i*`. -/
  w : ∀ i j, star i = j → (V i ≅ ((V j)ᘁ : C))
  /-- The two pairings of `V j` with `V i` agree. -/
  pairing_eq : ∀ i j (h : star i = j) (h' : star j = i),
    (w j i h').hom ▷ V i ≫ ε_ (V i) ((V i)ᘁ : C) = V j ◁ (w i j h).hom ≫
      (pivotalIso (V j)).hom ▷ ((V j)ᘁ : C) ≫ ε_ ((V j)ᘁ : C) (((V j)ᘁ : C)ᘁ : C)

variable {star : I → I} {V : I → C}

/-- No object of basic data is a zero object, unless the unit object has only one endomorphism. -/
theorem BasicData.not_isZero (D : BasicData star V) [Nontrivial (𝟙_ C ⟶ 𝟙_ C)] (i : I) :
    ¬Limits.IsZero (V i) := fun h =>
  have ⟨_, _, hab⟩ := exists_pair_ne (𝟙_ C ⟶ 𝟙_ C)
  hab ((D.bijective_unitScalar i).1 (h.eq_of_src _ _))

/-- In a linear category with simple unit object the objects `V i` have the basic data of the
source, `FurtherTheory.BasicData`, exactly when they have basic data and no two of them are
isomorphic. -/
theorem nonempty_basicData_iff {𝕜 : Type w} [Field 𝕜] [Preadditive C] [Linear 𝕜 C]
    [MonoidalPreadditive C] [MonoidalLinear 𝕜 C] (h : ModifiedTrace.IsSimple 𝕜 (𝟙_ C)) :
    Nonempty (FurtherTheory.BasicData 𝕜 V) ↔
      (∃ star, Nonempty (BasicData star V)) ∧ ∀ i j, Nonempty (V i ≅ V j) → i = j := by
  constructor
  · rintro ⟨D⟩
    refine ⟨⟨D.star, ⟨{ (ComplementaryLemmas.isSimpleFamily_iff h).2 ⟨D.isSimple, fun i j hij =>
        D.hom_eq_zero i j fun e => hij.false (eqToIso (congrArg V e))⟩ with
      involutive := D.star_star, w := D.iso, pairing_eq := D.pairing_eq }⟩⟩, fun i j ⟨e⟩ => ?_⟩
    by_contra hij
    refine one_ne_zero (α := 𝕜) ((D.isSimple i).1 ?_)
    simp only [one_smul, zero_smul, ← e.hom_inv_id, D.hom_eq_zero i j hij, Limits.zero_comp]
  · rintro ⟨⟨star, ⟨D⟩⟩, hV⟩
    have hs := (ComplementaryLemmas.isSimpleFamily_iff h).1 D.toIsSimpleFamily
    exact ⟨⟨star, D.involutive, hs.1, fun i j hij => hs.2 i j ⟨fun e => hij (hV i j ⟨e⟩)⟩, D.w,
      D.pairing_eq⟩⟩

/-- The object of the index at an end is the object at the end: the identity of `V i` for an edge
that points to the vertex, and `w i* : V i* ≅ (V i)ᘁ` for one that points away. -/
def BasicData.endIso (D : BasicData star V) :
    ∀ e : I × Bool, V (endIndex star e) ≅ signedEnd id (V e.1, e.2)
  | (_, true) => Iso.refl _
  | (i, false) => D.w (star i) i (D.involutive i)

/-- The vectors `e a b c` of the indices `a`, `b`, `c` at the vertices of a labelled tetrahedron. -/
def BasicData.atVertices (D : BasicData star V) (e : ∀ a b c : I, 𝟙_ C ⟶ V a ⊗ (V b ⊗ V c))
    (T : TetrahedralLabelling I) (τ : alternatingGroup (Fin 4)) :
    (coloured V T).multiplicitySpace τ :=
  e (endIndex star (T.edgeEnd (τ.1 0) (τ.1 1) (τ.1.injective.ne (by decide))))
      (endIndex star (T.edgeEnd (τ.1 0) (τ.1 3) (τ.1.injective.ne (by decide))))
      (endIndex star (T.edgeEnd (τ.1 0) (τ.1 2) (τ.1.injective.ne (by decide)))) ≫
    ((D.endIso _).hom ⊗ₘ ((D.endIso _).hom ⊗ₘ (D.endIso _).hom))

/-- A choice of a vector in the symmetrised multiplicity module of every three indices. -/
structure BasicData.Choice (D : BasicData star V) where
  /-- The vector in `Hom(𝟙, V a ⊗ V b ⊗ V c)`. -/
  vec : ∀ a b c : I, 𝟙_ C ⟶ V a ⊗ (V b ⊗ V c)
  /-- The vectors of `(a, b, c)`, `(b, c, a)` and `(c, a, b)` correspond under the cyclic
  isomorphisms, at the vertices of every tetrahedron. -/
  isSymmetrized : ∀ T : TetrahedralLabelling I, (coloured V T).IsSymmetrized (D.atVertices vec T)

/-- The modified 6j-symbol of six indices, as the number that it takes at the chosen vectors. -/
noncomputable def BasicData.Choice.symbol {D : BasicData star V} (x : D.Choice) (𝕜 : Type w)
    [Field 𝕜] [Preadditive C] [Linear 𝕜 C] (I₀ : ObjectProperty C) (d : C → 𝕜)
    (i j k l m n : I) : 𝕜 :=
  (coloured V (gptLabelling i j k l m n)).modifiedSixJ 𝕜 I₀ d
    (D.atVertices x.vec (gptLabelling i j k l m n))

/-! ### Cyclic vectors -/

attribute [local instance] leftDualPairing edgePairing

/-- Vectors that correspond under the cyclic isomorphisms are a choice. -/
theorem isSymmetrized_atVertices (D : BasicData star V) {e : ∀ a b c : I, 𝟙_ C ⟶ V a ⊗ (V b ⊗ V c)}
    (he : ∀ a b c, e b c a = Pivotal.rotateFirst ((V a)ᘁ : C) (e a b c))
    (T : TetrahedralLabelling I) : (coloured V T).IsSymmetrized (D.atVertices e T) := by
  intro τ
  have ne : ∀ i j : Fin 4, i ≠ j → τ.1 i ≠ τ.1 j := fun i j hij => τ.1.injective.ne hij
  refine Eq.trans ?_ ((coloured V T).cyclicMap_eq τ _).symm
  refine Eq.trans ?_ (rotateFirst_naturality
    (A₂ := (coloured V T).edgeObj (τ.1 0) (τ.1 1) (ne 0 1 (by decide)))
    (B₂ := (coloured V T).edgeObj (τ.1 0) (τ.1 3) (ne 0 3 (by decide)))
    (D₂ := (coloured V T).edgeObj (τ.1 0) (τ.1 2) (ne 0 2 (by decide)))
    ((V (endIndex star (T.edgeEnd (τ.1 0) (τ.1 1) (ne 0 1 (by decide)))))ᘁ : C)
    ((coloured V T).edgeObj (τ.1 1) (τ.1 0) (ne 1 0 (by decide)))
    (matesAgree _) ((coloured V T).edgePairing_compatible _ _ _)
    (D.endIso (T.edgeEnd (τ.1 0) (τ.1 1) (ne 0 1 (by decide)))).hom
    (D.endIso (T.edgeEnd (τ.1 0) (τ.1 3) (ne 0 3 (by decide)))).hom
    (D.endIso (T.edgeEnd (τ.1 0) (τ.1 2) (ne 0 2 (by decide)))).hom _).symm
  rw [← he]
  rfl

/-! ### Reversed edges -/

/-- The evaluation at an edge is the pairing of the indices at its ends. -/
theorem BasicData.endIso_comp_evaluation (D : BasicData star V) {e e' : I × Bool}
    (h : e' = (e.1, !e.2)) (h' : (V e.1, e.2) = (V e'.1, !e'.2))
    (hs : star (endIndex star e) = endIndex star e') :
    ((D.endIso e).hom ⊗ₘ (D.endIso e').hom) ≫
        @ExactPairing.evaluation _ _ _ (signedEnd id (V e'.1, e'.2)) (signedEnd id (V e.1, e.2))
          (endPairing h') =
      (D.w _ _ hs).hom ▷ V (endIndex star e') ≫ ε_ (V (endIndex star e')) _ := by
  obtain ⟨i, _ | _⟩ := e <;> subst h
  · change ((D.w (star i) i (D.involutive i)).hom ⊗ₘ 𝟙 (V i)) ≫ ε_ (V i) ((V i)ᘁ : C) = _
    rw [tensorHom_id]
    rfl
  · change (𝟙 (V i) ⊗ₘ (D.w (star i) i (D.involutive i)).hom) ≫
      (pivotalIso (V i)).hom ▷ ((V i)ᘁ : C) ≫ ε_ ((V i)ᘁ : C) (((V i)ᘁ : C)ᘁ : C) = _
    rw [id_tensorHom]
    exact (D.pairing_eq (star i) i (D.involutive i) rfl).symm

/-- The pairings of equal indices are equal. -/
theorem BasicData.eqToHom_comp_w (D : BasicData star V) {i i' j j' : I} (hi : i = i') (hj : j = j')
    (h : star i = j) (h' : star i' = j') :
    (eqToHom (congrArg V hi) ⊗ₘ eqToHom (congrArg V hj)) ≫ (D.w i' j' h').hom ▷ V j' ≫
      ε_ (V j') ((V j')ᘁ : C) = (D.w i j h).hom ▷ V j ≫ ε_ (V j) ((V j)ᘁ : C) := by
  subst hi hj
  simp

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- Pairings that agree after isomorphisms are carried to each other. -/
theorem pairing_of_iso {X Y A B X' Y' A' B' : C} (f : X ≅ A) (g : Y ≅ B) (f' : X' ≅ A')
    (g' : Y' ≅ B') {p : X ⟶ X'} {q : Y ⟶ Y'} {r : A ⊗ B ⟶ 𝟙_ C} {r' : A' ⊗ B' ⟶ 𝟙_ C}
    {t : X ⊗ Y ⟶ 𝟙_ C} {t' : X' ⊗ Y' ⟶ 𝟙_ C} (h : (f.hom ⊗ₘ g.hom) ≫ r = t)
    (h' : (f'.hom ⊗ₘ g'.hom) ≫ r' = t') (hpq : (p ⊗ₘ q) ≫ t' = t) :
    ((f.inv ≫ p ≫ f'.hom) ⊗ₘ (g.inv ≫ q ≫ g'.hom)) ≫ r' = r := by
  rw [← cancel_epi (f.hom ⊗ₘ g.hom), h, ← hpq, ← h']
  simp

section SameIndices

variable (D : BasicData star V) {T T' : TetrahedralLabelling I}
  (hT : ∀ a b h, endIndex star (T.edgeEnd a b h) = endIndex star (T'.edgeEnd a b h))

/-- The ends of two labelled tetrahedra that have the same indices at their ends. -/
def BasicData.compareEnds (a b : Fin 4) (h : a ≠ b) :
    (coloured V T).edgeObj a b h ≅ (coloured V T').edgeObj a b h :=
  (D.endIso (T.edgeEnd a b h)).symm ≪≫ eqToIso (congrArg V (hT a b h)) ≪≫
    D.endIso (T'.edgeEnd a b h)

/-- The isomorphisms of the ends carry the evaluations to each other. -/
theorem BasicData.compareEnds_comp_evaluation (a b : Fin 4) (h : a ≠ b) :
    ((D.compareEnds hT a b h).hom ⊗ₘ (D.compareEnds hT b a h.symm).hom) ≫
        ε_ ((coloured V T').edgeObj b a h.symm) ((coloured V T').edgeObj a b h) =
      ε_ ((coloured V T).edgeObj b a h.symm) ((coloured V T).edgeObj a b h) :=
  pairing_of_iso _ _ _ _
    (D.endIso_comp_evaluation (T.edgeEnd_symm a b h) ((coloured V T).edgeEnd_symm b a h.symm)
      (star_endIndex D.involutive T a b h))
    (D.endIso_comp_evaluation (T'.edgeEnd_symm a b h) ((coloured V T').edgeEnd_symm b a h.symm)
      (star_endIndex D.involutive T' a b h))
    (D.eqToHom_comp_w (hT a b h) (hT b a h.symm) (star_endIndex D.involutive T a b h)
      (star_endIndex D.involutive T' a b h))

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- Vectors of equal indices are equal. -/
theorem vec_eqToHom (e : ∀ a b c : I, 𝟙_ C ⟶ V a ⊗ (V b ⊗ V c)) {a b c a' b' c' : I} (ha : a = a')
    (hb : b = b') (hc : c = c') : e a b c ≫ (eqToHom (congrArg V ha) ⊗ₘ
      (eqToHom (congrArg V hb) ⊗ₘ eqToHom (congrArg V hc))) = e a' b' c' := by
  subst ha hb hc
  simp

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- Isomorphisms of three factors cancel. -/
theorem tensor_iso_comp {X₁ X₂ X₃ A₁ A₂ A₃ Y₁ Y₂ Y₃ B₁ B₂ B₃ : C} (f₁ : X₁ ≅ A₁) (f₂ : X₂ ≅ A₂)
    (f₃ : X₃ ≅ A₃) (p₁ : X₁ ⟶ Y₁) (p₂ : X₂ ⟶ Y₂) (p₃ : X₃ ⟶ Y₃) (g₁ : Y₁ ≅ B₁) (g₂ : Y₂ ≅ B₂)
    (g₃ : Y₃ ≅ B₃) :
    (f₁.hom ⊗ₘ (f₂.hom ⊗ₘ f₃.hom)) ≫ ((f₁.inv ≫ p₁ ≫ g₁.hom) ⊗ₘ
        ((f₂.inv ≫ p₂ ≫ g₂.hom) ⊗ₘ (f₃.inv ≫ p₃ ≫ g₃.hom))) =
      (p₁ ⊗ₘ (p₂ ⊗ₘ p₃)) ≫ (g₁.hom ⊗ₘ (g₂.hom ⊗ₘ g₃.hom)) := by
  simp

/-- The isomorphisms of the ends carry the vectors at the vertices to each other. -/
theorem BasicData.atVertices_comp (e : ∀ a b c : I, 𝟙_ C ⟶ V a ⊗ (V b ⊗ V c))
    (τ : alternatingGroup (Fin 4)) :
    D.atVertices e T τ ≫ ((D.compareEnds hT _ _ (τ.1.injective.ne (by decide))).hom ⊗ₘ
      ((D.compareEnds hT _ _ (τ.1.injective.ne (by decide))).hom ⊗ₘ
        (D.compareEnds hT _ _ (τ.1.injective.ne (by decide))).hom)) = D.atVertices e T' τ := by
  have ne : ∀ i j : Fin 4, i ≠ j → τ.1 i ≠ τ.1 j := fun i j hij => τ.1.injective.ne hij
  refine Eq.trans ?_ (congrArg (· ≫ ((D.endIso _).hom ⊗ₘ ((D.endIso _).hom ⊗ₘ (D.endIso _).hom)))
    (vec_eqToHom e (hT _ _ (ne 0 1 (by decide))) (hT _ _ (ne 0 3 (by decide)))
      (hT _ _ (ne 0 2 (by decide)))))
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (e _ _ _ ≫ ·)
    (tensor_iso_comp _ _ _ _ _ _ _ _ _)) (Category.assoc _ _ _).symm)

end SameIndices

/-! ### Symmetries -/

variable {𝕜 : Type w} [Field 𝕜] [Preadditive C] [Linear 𝕜 C] [MonoidalPreadditive C]
  [MonoidalLinear 𝕜 C] {G : Type w₂} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d : C → 𝕜}

/-- Labelled tetrahedra with the same indices at their ends have the same symbol. -/
theorem BasicData.modifiedSixJ_eq_of_endIndex (D : BasicData star V) {T T' : TetrahedralLabelling I}
    (hT : ∀ a b h, endIndex star (T.edgeEnd a b h) = endIndex star (T'.edgeEnd a b h))
    (hC : IsAmbidextrousSpherical 𝕜 𝒞 X d) (hV : ∀ i, IsGenericSimple 𝕜 𝒞 X (V i))
    (e : ∀ a b c : I, 𝟙_ C ⟶ V a ⊗ (V b ⊗ V c)) :
    (coloured V T').modifiedSixJ 𝕜 (IsGenericSimple 𝕜 𝒞 X) d (D.atVertices e T') =
      (coloured V T).modifiedSixJ 𝕜 (IsGenericSimple 𝕜 𝒞 X) d (D.atVertices e T) := by
  have h := hC.isPairwiseAmbidextrous
  rw [ModifiedTrace.modifiedSixJ_eq_tetraEnd _ (hV _),
    ModifiedTrace.modifiedSixJ_eq_tetraEnd _ (hV _)]
  refine congrArg₂ (· * ·) ?_ (TensorCat.endScalar_eq_of_iso 𝕜
    (D.compareEnds hT 2 0 (by decide)) ?_).symm
  · rw [← (h.signedEnd (hV _)).2, ← (h.signedEnd (hV _)).2]
    exact hC.dim_eq_of_iso _ _ (h.signedEnd (hV _)).1 (h.signedEnd (hV _)).1
      (D.compareEnds hT 2 0 (by decide)).symm
  · refine ((coloured V T).tetraEnd_naturality (coloured V T')
      (fun a b h => (D.compareEnds hT a b h).hom) (D.compareEnds_comp_evaluation hT)
      _ _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact congr (congr (congr (congrArg (coloured V T').tetraEnd
      (D.atVertices_comp hT e (frame 2))) (D.atVertices_comp hT e (frame 1)))
        (D.atVertices_comp hT e (frame 0))) (D.atVertices_comp hT e (frame 3))

/-- The rotations of a labelled tetrahedron keep its symbol. -/
theorem BasicData.Choice.modifiedSixJ_relabel {D : BasicData star V} (x : D.Choice)
    (hC : IsAmbidextrousSpherical 𝕜 𝒞 X d) (hV : ∀ i, IsGenericSimple 𝕜 𝒞 X (V i))
    (T : TetrahedralLabelling I) (σ : alternatingGroup (Fin 4)) :
    (coloured V (T.relabel σ)).modifiedSixJ 𝕜 (IsGenericSimple 𝕜 𝒞 X) d
        (D.atVertices x.vec (T.relabel σ)) =
      (coloured V T).modifiedSixJ 𝕜 (IsGenericSimple 𝕜 𝒞 X) d (D.atVertices x.vec T) :=
  hC.isPairwiseAmbidextrous.isRelabelInvariant σ (coloured V T) (fun _ _ _ => hV _)
    (D.atVertices x.vec T) (x.isSymmetrized T)

/-- The symbols of six indices agree when a rotation gives the same indices at the ends. -/
theorem BasicData.Choice.symbol_eq_of_rotation {D : BasicData star V} (x : D.Choice)
    (hC : IsAmbidextrousSpherical 𝕜 𝒞 X d) (hV : ∀ i, IsGenericSimple 𝕜 𝒞 X (V i))
    (σ : alternatingGroup (Fin 4)) {i j k l m n i' j' k' l' m' n' : I}
    (h : ∀ a b (h : a ≠ b), endIndex star (((gptLabelling i j k l m n).relabel σ).edgeEnd a b h) =
      endIndex star ((gptLabelling i' j' k' l' m' n').edgeEnd a b h)) :
    x.symbol 𝕜 (IsGenericSimple 𝕜 𝒞 X) d i' j' k' l' m' n' =
      x.symbol 𝕜 (IsGenericSimple 𝕜 𝒞 X) d i j k l m n :=
  (D.modifiedSixJ_eq_of_endIndex h hC hV x.vec).trans
    (x.modifiedSixJ_relabel hC hV (gptLabelling i j k l m n) σ)

/-- The symbols of `(i, j, k, l, m, n)`, `(j, k*, i*, m, n, l)` and `(k, l, m, n*, i, j*)` agree. -/
theorem BasicData.Choice.symbol_symm {D : BasicData star V} (x : D.Choice)
    (hC : IsAmbidextrousSpherical 𝕜 𝒞 X d) (hV : ∀ i, IsGenericSimple 𝕜 𝒞 X (V i))
    (i j k l m n : I) :
    x.symbol 𝕜 (IsGenericSimple 𝕜 𝒞 X) d j (star k) (star i) m n l =
        x.symbol 𝕜 (IsGenericSimple 𝕜 𝒞 X) d i j k l m n ∧
      x.symbol 𝕜 (IsGenericSimple 𝕜 𝒞 X) d k l m (star n) i (star j) =
        x.symbol 𝕜 (IsGenericSimple 𝕜 𝒞 X) d i j k l m n := by
  have hs := D.involutive
  constructor
  · refine x.symbol_eq_of_rotation hC hV ⟨Equiv.swap 0 1 * Equiv.swap 1 2,
      Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩ fun a b h => ?_
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl h | rfl | exact (hs _) | exact (hs _).symm
  · refine x.symbol_eq_of_rotation hC hV ⟨Equiv.swap 1 2 * Equiv.swap 2 3,
      Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩ fun a b h => ?_
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl h | rfl | exact (hs _) | exact (hs _).symm

/-- The symbol is zero when the vector at one of the four vertices is. -/
theorem BasicData.Choice.symbol_eq_zero {D : BasicData star V} (x : D.Choice)
    (hC : IsAmbidextrousSpherical 𝕜 𝒞 X d) (hV : ∀ i, IsGenericSimple 𝕜 𝒞 X (V i)) {i j k l m n : I}
    (h : x.vec (star l) (star j) n = 0 ∨ x.vec (star m) k l = 0 ∨ x.vec (star n) (star i) m = 0 ∨
      x.vec j (star k) i = 0) :
    x.symbol 𝕜 (IsGenericSimple 𝕜 𝒞 X) d i j k l m n = 0 := by
  obtain ⟨Ψ, hΨ⟩ := hC.isPairwiseAmbidextrous.exists_multilinearMap_frame
    (coloured V (gptLabelling i j k l m n)) fun _ _ _ => hV _
  have e : ∀ {a b c : I} {A B E : C} (f : V a ⊗ (V b ⊗ V c) ⟶ A ⊗ (B ⊗ E)), x.vec a b c = 0 →
      x.vec a b c ≫ f = 0 := fun f h => by rw [h, Limits.zero_comp]
  rw [BasicData.Choice.symbol, hΨ]
  obtain h | h | h | h := h
  · exact Ψ.map_coord_zero 0 (e _ h)
  · exact Ψ.map_coord_zero 1 (e _ h)
  · exact Ψ.map_coord_zero 2 (e _ h)
  · exact Ψ.map_coord_zero 3 (e _ h)

end FurtherTheory.PublishedSixJ
