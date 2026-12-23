import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.DistinctPieces
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.SymmetricSheaves

/-!
# Homology over the marks at tuples of distinct points

Over the Ran space of a proper curve, times a prestack, the finite subsets with marks in `ι` have a
left adjoint of pullback that satisfies base change.  At the tuples of distinct points indexed by
`K` they are a disjoint union of copies, so there the left adjoint is a sum over the maps `ι → K`.

See more: Gaitsgory, *Contractibility of the space of rational maps*, Section 1.5.

## Main definitions

* `SatakeTheory.MainEquivalence.distinctRange`, `SatakeTheory.MainEquivalence.distinctMarked`: the set
  of entries of tuples of distinct points, with marks among them.

## Main results

* `SatakeTheory.MainEquivalence.exists_pieces`: the disjoint union.
* `SatakeTheory.MainEquivalence.bijective_pullArrow_distinctMarked`: the sum.
-/

universe u

open CategoryTheory Opposite Limits SSet InfinityCat DerivedGeometry AlgebraicGeometry
  LanglandsStatement LanglandsSpectral
open DerivedGeometry.Prestack (sheafPullback sheafPullback_id qcohHo algebraPoints prod.map)

noncomputable section

namespace SatakeTheory.MainEquivalence

open Tori

variable {k : Type u} [Field k]

/-- Products with a prestack keep fibre products. -/
theorem isPullback_prodMap_square (S : Prestack k) {A B C D : Prestack k} {a : A ⟶ B} {b : A ⟶ C}
    {f : B ⟶ D} {g : C ⟶ D} (sq : IsPullback (Prestack.Hom.points a) (Prestack.Hom.points b)
      (Prestack.Hom.points f) (Prestack.Hom.points g)) :
    IsPullback (Prestack.Hom.points (prod.map (𝟙 S) a)) (Prestack.Hom.points (prod.map (𝟙 S) b))
      (Prestack.Hom.points (prod.map (𝟙 S) f)) (Prestack.Hom.points (prod.map (𝟙 S) g)) := by
  have hb := Tori.isPullback_prodMap_id S b
  have w : a ≫ f = b ≫ g := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
  refine IsPullback.of_right (h₁₂ := Prestack.Hom.points (Prestack.prod.snd S B))
    (h₂₂ := Prestack.Hom.points (Prestack.prod.snd S D)) (v₁₃ := Prestack.Hom.points f) ?_
    (congrArg Prestack.Hom.points ((prodMap_of_comp S w).trans (prodMap_of_comp S rfl).symm))
    (Tori.isPullback_prodMap_id S f).flip
  have e₁ : Prestack.Hom.points (prod.map (𝟙 S) a) ≫ Prestack.Hom.points (Prestack.prod.snd S B) =
      Prestack.Hom.points (Prestack.prod.snd S A) ≫ Prestack.Hom.points a :=
    congrArg Prestack.Hom.points (Prestack.prod.map_snd (𝟙 S) a)
  have e₂ : Prestack.Hom.points (prod.map (𝟙 S) g) ≫ Prestack.Hom.points (Prestack.prod.snd S D) =
      Prestack.Hom.points (Prestack.prod.snd S C) ≫ Prestack.Hom.points g :=
    congrArg Prestack.Hom.points (Prestack.prod.map_snd (𝟙 S) g)
  rw [e₁, e₂]
  exact hb.flip.paste_horiz sq

variable (X : Over (Spec (CommRingCat.of k))) (K ι : Type u)

variable {X K} in
/-- Maps of functors of points at tuples of distinct points. -/
theorem comp_distinctInclusion_tuplesMarks
    {e : (functorDeRham k).obj (distinctMarks X K).toFunctor ≅ distinctTuples X K}
    (he : e.hom ≫ distinctInclusion X K = distinctMarksToTuples X K) {G : CommAlgCat.{u} k ⥤ Type u}
    (m : marks (algebraPoints X) K ⟶ G) :
    distinctInclusion X K ≫ (tuplesMarks X K).hom ≫ (functorDeRham k).map m =
      e.inv ≫ (functorDeRham k).map ((distinctMarks X K).ι ≫ m) := by
  refine (Iso.eq_inv_comp _).2 ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (tuplesMarks X K).hom ≫ (functorDeRham k).map m) he).trans ?_))
  exact (Category.assoc _ _ _).trans ((congrArg ((functorDeRham k).map (distinctMarks X K).ι ≫ ·)
    (Iso.inv_hom_id_assoc (tuplesMarks X K) _)).trans ((functorDeRham k).map_comp _ _).symm)

variable [Finite K] [Nonempty K]

/-- Distinct points with marks, as a finite subset with marks. -/
def distinctToSubsets :
    (distinctWithMarks X K ι).toFunctor ⟶ (subsetsWithMarks (algebraPoints X) ι).toFunctor where
  app R := ↾fun p => ⟨((rangeMarks X K).app R p.1.1.1, p.1.2), p.2⟩
  naturality R R' f := by
    ext p
    exact Subtype.ext (Prod.ext (Subtype.ext
      (Set.range_comp ((algebraPoints X).map f) p.1.1.1)) rfl)

/-- The marks are those of the finite subset. -/
theorem isPullback_distinctToSubsets :
    IsPullback (distinctToSubsets X K ι) ((distinctWithMarks X K ι).ι ≫ FunctorToTypes.prod.fst)
      ((subsetsWithMarks (algebraPoints X) ι).ι ≫ FunctorToTypes.prod.fst)
      ((distinctMarks X K).ι ≫ rangeMarks X K) := by
  refine IsPullback.of_forall_isPullback_app fun R => ?_
  rw [Types.isPullback_iff]
  refine ⟨rfl, fun p q ⟨h₁, h₂⟩ => ?_, fun p y h => ?_⟩
  · exact Subtype.ext (Prod.ext h₂ (congrArg (fun r => r.1.2) h₁))
  · exact ⟨⟨(y, p.1.2), p.2.trans (congrArg Subtype.val h).le⟩, Subtype.ext (Prod.ext h.symm rfl),
      rfl⟩

/-- The set of entries of tuples of distinct points. -/
def distinctRange : distinctTuples X K ⟶ Prestack.ranSpace X :=
  distinctInclusion X K ≫ tupleRange X K

variable {ι} in
/-- The set of entries of tuples of distinct points, with the marks that a map of labels chooses. -/
def distinctMarked (f : ι → K) : distinctTuples X K ⟶ markedRan X ι :=
  distinctInclusion X K ≫ tupleMarked X f

variable {X K ι} in
theorem distinctMarked_subset (f : ι → K) :
    distinctMarked X K f ≫ markedRan.subset X ι = distinctRange X K :=
  (Category.assoc _ _ _).trans (congrArg _ (tupleMarked_subset X f))

variable {X K ι}

variable [CharZero k] [Finite ι] (S : Prestack k)

variable (X K ι) in
/-- **The pieces of the distinct points with marks**: the finite subsets of `K` distinct points with
marks are the disjoint union of copies of the tuples of distinct points. -/
theorem exists_pieces : ∃ (M : Prestack k) (a : M ⟶ markedRan X ι) (q : M ⟶ distinctTuples X K)
    (n : ℕ) (c : Fin n ≃ (ι → K)) (ρ : Fin n → (distinctTuples X K ⟶ M)),
    IsPullback (Prestack.Hom.points a) (Prestack.Hom.points q)
      (Prestack.Hom.points (markedRan.subset X ι)) (Prestack.Hom.points (distinctRange X K)) ∧
    (∀ i, ρ i ≫ q = 𝟙 _) ∧ (∀ i, ρ i ≫ a = distinctMarked X K (c i)) ∧
    ∀ x y, Function.Bijective fun (ψ : x ⟶ y) i =>
      (sheafPullback (prod.map (𝟙 S) (ρ i))).map ψ := by
  obtain ⟨e, he⟩ := exists_iso_distinctTuples X K
  obtain ⟨n, ⟨c⟩⟩ := Finite.exists_equiv_fin (ι → K)
  refine ⟨_, (functorDeRham k).map (distinctToSubsets X K ι),
    (functorDeRham k).map ((distinctWithMarks X K ι).ι ≫ FunctorToTypes.prod.fst) ≫ e.hom, n,
    c.symm, fun i => e.inv ≫ (functorDeRham k).map (markPiece X K (c.symm i)), ?_, fun i => ?_,
    fun i => ?_, ?_⟩
  · have sq := Prestack.isPullback_functorDeRham (isPullback_distinctToSubsets X K ι)
    have h := comp_distinctInclusion_tuplesMarks he (rangeMarks X K)
    refine sq.of_iso (Iso.refl _) (Iso.refl _) ((ObjectProperty.ι _ ⋙ Over.forget _).mapIso e)
      (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (congrArg Prestack.Hom.points ((Iso.eq_inv_comp e).1 h)).symm
  · refine (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom)
      ((functorDeRham k).map_comp (markPiece X K _) _).symm).trans ?_)
    exact (congrArg (· ≫ e.hom) ((functorDeRham k).map_id _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_
      (comp_distinctInclusion_tuplesMarks he (marksRange X (c.symm i))).symm)
    exact congrArg (e.inv ≫ ·) ((functorDeRham k).map_comp _ _).symm
  · have : IsIso (prod.map (𝟙 S) e.inv) :=
      ⟨prod.map (𝟙 S) e.hom, (prodMap_of_comp S e.inv_hom_id).trans (prodMap_id S _),
        (prodMap_of_comp S e.hom_inv_id).trans (prodMap_id S _)⟩
    exact bijective_map_pi (T := sheafPullback (prod.map (𝟙 S) e.inv))
      (fun i => sheafPullback_of_comp (prodMap_of_comp S rfl))
      (isEquivalence_pi'_markPiece X K ι S c.symm)
      (Prestack.isEquivalence_sheafPullback_of_isIso _)

variable [IsProper X.hom]

/-- **Homology over the marks at tuples of distinct points** is the sum over the maps of labels that
choose the marks. -/
theorem bijective_pullArrow_distinctMarked
    {F : qcohHo.obj (op (Prestack.prod S (markedRan X ι)))}
    {G : qcohHo.obj (op (Prestack.prod S (Prestack.ranSpace X)))}
    {u : F ⟶ (sheafPullback (prod.map (𝟙 S) (markedRan.subset X ι))).obj G}
    (hu : (sheafPullback (prod.map (𝟙 S) (markedRan.subset X ι))).IsUniversalArrowTo u)
    (Z : qcohHo.obj (op (Prestack.prod S (distinctTuples X K)))) :
    Function.Bijective fun (φ : (sheafPullback (prod.map (𝟙 S) (distinctRange X K))).obj G ⟶ Z)
      (f : ι → K) => pullArrow (prod.map (𝟙 S) (distinctMarked X K f))
        (prodMap_of_comp S (distinctMarked_subset f)) u ≫ φ := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨M, a, q, n, c, ρ, sq, h₁, h₂, h₃⟩ := exists_pieces X K ι S
  have w : a ≫ markedRan.subset X ι = q ≫ distinctRange X K :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
  have w' := (prodMap_of_comp S w).trans (prodMap_of_comp S rfl).symm
  have hk := ((isUniversallyLeftAdjointable_prodMap_subset X ι S).isLeftAdjointableAt_field
    (𝟙 _)).isKeptUniversal_of_isPullback (MorphismProperty.of_isPullback
      (P := SSet.leftHornInclusions.rlp) (Tori.isPullback_prodMap_id S _).flip
        (leftFibrations_markedRan_subset X ι)) (isPullback_prodMap_square S sq) w' hu
  exact bijective_restrictArrow_of_pieces c (Prestack.sheafPullback_square w')
    (isUniversalArrowTo_restrictArrow _ hk) h₃
    (fun i => (sheafPullback_of_comp ((prodMap_of_comp S (h₁ i)).trans (prodMap_id S _))).trans
      (sheafPullback_id _))
    (fun i => sheafPullback_of_comp (prodMap_of_comp S (h₂ i)))
    (fun f => sheafPullback_of_comp (prodMap_of_comp S (distinctMarked_subset f))) Z

end SatakeTheory.MainEquivalence
