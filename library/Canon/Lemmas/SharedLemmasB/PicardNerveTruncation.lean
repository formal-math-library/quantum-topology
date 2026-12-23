/-
The nerve of the Picard 2-group over the nerve of the Picard categorical group.
-/
import Canon.Lemmas.SharedLemmasB.NerveTruncation
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.GroupoidPresentation

/-!
# The nerve of the Picard 2-group and that of the Picard categorical group

Let `C` be a non-degenerate braided fusion category.  In the Picard categorical group
`FurtherTheory.PicardGroupoid k C` the equivalences of module categories are taken up to
isomorphism, in the Picard 2-group they are not.  So there is a map from the nerve
`TensorCat.picardSSet C` of the latter to the nerve `FurtherTheory.FourthInvariant.classifyingSSet`
of the former.

## Main results

* `SharedLemmasB.PicardTruncation.toClassifying`: the map.  It keeps the module categories on the
  edges and makes a product on a triangle a morphism out of the tensor product.
* `SharedLemmasB.PicardTruncation.toClassifying_surjective`: it is onto in every dimension.
* `SharedLemmasB.PicardTruncation.homOf_eq_iff`: products give the same morphism exactly when they
  are isomorphic.
-/

noncomputable section

universe w t v₁ u₁

namespace SharedLemmasB.PicardTruncation

open CategoryTheory MonoidalCategory TensorCat TensorCat.BimodClass FurtherTheory ModuleGroupoid
open TensorCat.BimodClass.GroupPresentation

section General

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
  {S : BimodClass.{w, w, w + 1, t} k C} {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
  {pres : S.GroupPresentation P} {X Y Z : P} {M N L : S.Obj} {F : pres.named X ⟶ S.toBimod M}
  {G : pres.named Y ⟶ S.toBimod N} {H : pres.named Z ⟶ S.toBimod L}
  {c c' : FinBimodCat.Composite (S.toBimod M) (S.toBimod N) (S.toBimod L)} {f f' : X ⊗ Y ⟶ Z}

/-- Two composites name the same morphism exactly when they are isomorphic. -/
theorem names_eq_iff (hH : S.IsEquiv H) (h : pres.Names c F G H f)
    (h' : pres.Names c' F G H f') : f = f' ↔ c.IsInduced c' (𝟙 _) (𝟙 _) (𝟙 _) := by
  have comp : ∀ {K}, c.IsInduced c' (𝟙 _) (𝟙 _) K →
      (pres.tensor X Y).IsInduced c' F G ((pres.map f ≫ H) ≫ K) := fun {K} hK =>
    IsInducedFunctor.congr c'.isBimoduleBalanced (Bicategory.rightUnitor F)
      (Bicategory.rightUnitor G) (IsInducedFunctor.comp h hK)
  refine ⟨fun e => ?_, fun e => Names.unique hH.2
    (IsInducedFunctor.of_iso (Bicategory.rightUnitor _) (comp e)) h'⟩
  obtain ⟨K, hK, -⟩ := c.exists_isInduced_isEquivalence c' (𝟙 _) (𝟙 _)
    (inferInstanceAs (𝟭 (S.toBimod M).carrier).IsEquivalence)
    (inferInstanceAs (𝟭 (S.toBimod N).carrier).IsEquivalence)
  subst e
  obtain ⟨i⟩ := FinBimodCat.Composite.IsInduced.iso_of_iso (comp hK) h' (Iso.refl F) (Iso.refl G)
  obtain ⟨j⟩ := FinBimodCat.nonempty_iso_id_of_comp ((pres.map_isEquiv f).comp hH).2 i
  exact IsInducedFunctor.of_iso j hK

end General

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] (hC : HasTrivialMugerCenter C.carrier)

/-- The Picard categorical group, presented by the invertible module categories. -/
def presentation : PicardPresentation k C hC (PicardGroupoid k C) :=
  picardGroupoidPresentation

/-- An invertible module category as an object of the Picard categorical group. -/
def object (M : (picardClass k C hC).Obj) : PicardGroupoid k C :=
  ⟨M.1, M.2⟩

variable {hC} {M N L : (picardClass k C hC).Obj}

/-- The identity of a module category is an equivalence of the 2-group. -/
theorem isEquiv_id (M : (picardClass k C hC).Obj) :
    (picardClass k C hC).IsEquiv (𝟙 ((picardClass k C hC).toBimod M)) :=
  ⟨(picardClass k C hC).isHom_id M, (isModuleEquivalence_id M.1).2⟩

/-- The product `c` of module categories gives the morphism `f`. -/
abbrev NamesHom (c : FinBimodCat.Composite ((picardClass k C hC).toBimod M)
      ((picardClass k C hC).toBimod N) ((picardClass k C hC).toBimod L))
    (f : object hC M ⊗ object hC N ⟶ object hC L) : Prop :=
  (presentation hC).Names (M := M) (N := N) (L := L) c (𝟙 _) (𝟙 _) (𝟙 _) f

variable {c c' : FinBimodCat.Composite ((picardClass k C hC).toBimod M)
  ((picardClass k C hC).toBimod N) ((picardClass k C hC).toBimod L)}

/-- Every product of module categories gives a morphism. -/
theorem exists_namesHom (hc : (picardClass k C hC).IsComposite c) : ∃ f, NamesHom c f :=
  exists_names hc (isEquiv_id M) (isEquiv_id N) (isEquiv_id L)

/-- The morphism that a product gives. -/
def homOf (hc : (picardClass k C hC).IsComposite c) : object hC M ⊗ object hC N ⟶ object hC L :=
  (exists_namesHom hc).choose

/-- It is given by the product. -/
theorem namesHom_homOf (hc : (picardClass k C hC).IsComposite c) : NamesHom c (homOf hc) :=
  (exists_namesHom hc).choose_spec

variable {ι : Type}

/-- The simplex of the Picard categorical group given by one of the Picard 2-group. -/
def truncate [Preorder ι] (x : (picardClass k C hC).Simplex ι) :
    FourthInvariant.Simplex (PicardGroupoid k C) ι where
  edge i j p := object hC (x.edge i j p)
  triangle p q := homOf (x.triangle_isComposite p q)
  triangle_assoc p q r := Eq.symm ((nonempty_assocIso_iff (isEquiv_id _).2 (namesHom_homOf _)
    (namesHom_homOf _) (namesHom_homOf _) (namesHom_homOf _)).1 ⟨x.tetrahedron p q r⟩)
  exists_unit _ := NerveTruncation.exists_unit_of_mul _

variable (hC) in
/-- The map from the nerve of the Picard 2-group to that of the Picard categorical group. -/
def toClassifying : picardSSet C hC ⟶ FourthInvariant.classifyingSSet (PicardGroupoid k C) where
  app _ := ↾fun x => truncate x
  naturality _ _ _ := rfl

/-- Every simplex of the Picard categorical group is given by one of the Picard 2-group. -/
theorem truncate_surjective [LinearOrder ι] [OrderBot ι] :
    Function.Surjective (truncate (hC := hC) (ι := ι)) := by
  intro y
  have : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
  let e (i j : ι) (p : i ≤ j) : (picardClass k C hC).Obj :=
    ⟨(y.edge i j p).obj, (y.edge i j p).property⟩
  have hc : ∀ (i j l : ι) (p : i ≤ j) (q : j ≤ l), _ := fun i j l p q =>
    exists_composite_names (pres := presentation hC) (isEquiv_id (e i j p)) (isEquiv_id (e j l q))
      (isEquiv_id (e i l (p.trans q))) (y.triangle p q)
  choose c hc hn using hc
  let T : SimplexFrame (picardClass k C hC) ι := ⟨e, fun p q => c _ _ _ p q⟩
  have hT : ∀ (i j l m : ι) (p : i ≤ j) (q : j ≤ l) (r : l ≤ m),
      Nonempty (T.Tetrahedron p q r) := fun i j l m p q r =>
    (nonempty_assocIso_iff (isEquiv_id _).2 (hn _ _ _ p q) (hn _ _ _ (p.trans q) r)
      (hn _ _ _ q r) (hn _ _ _ p (q.trans r))).2 (y.triangle_assoc p q r).symm
  let X : PreSimplex (picardClass k C hC) ι := ⟨T, fun p q r => (hT _ _ _ _ p q r).some⟩
  refine ⟨(X.rescale (X.defect ⊥)).toSimplex (fun p q => hc _ _ _ p q)
    (NerveTruncation.defect_rescale_bot X), ?_⟩
  unfold truncate
  congr 1
  funext i j l p q
  exact Names.unique (isEquiv_id _).2 (namesHom_homOf _) (hn i j l p q)

/-- **The nerve of the Picard categorical group is a quotient of that of the Picard 2-group.** -/
theorem toClassifying_surjective (n : SimplexCategoryᵒᵖ) :
    Function.Surjective ((toClassifying hC).app n) :=
  truncate_surjective

/-- Two products give the same morphism exactly when they are isomorphic. -/
theorem homOf_eq_iff (hc : (picardClass k C hC).IsComposite c)
    (hc' : (picardClass k C hC).IsComposite c') :
    homOf hc = homOf hc' ↔ c.IsInduced c' (𝟙 _) (𝟙 _) (𝟙 _) :=
  names_eq_iff (isEquiv_id L) (namesHom_homOf hc) (namesHom_homOf hc')

end SharedLemmasB.PicardTruncation
