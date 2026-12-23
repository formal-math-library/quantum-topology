import Canon.Lemmas.CategoryTheory.Triangulated.IdempotentSplitting
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.FunctorTimes
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LeftAdjointColours
import Canon.Lemmas.MainEquivalence.DegreeParts.InvariantSums
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.Multiples
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.RanStrata
import Canon.Lemmas.MainEquivalence.DegreeParts.StrataEquivalence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.ProperPoint

/-!
# Homology over the Ran space by degrees

Let `b` be a sheaf on the product of a prestack `S` with the Ran space of a proper connected curve
`X`, for example the functions on sections of a family of cones near finite subsets.  Let `c i` be
symmetric sheaves on the product of `S` with powers of `X`, for example the part of degree `n` of
these functions at the zeros of the sections, and let invariant arrows `c i ⟶ b` over the finite
subsets with marks present `b` as the sum of the `c i` at all tuples of distinct points.  Then the
homology of `b` over the Ran space is the sum of the homologies of the `c i` over divisors.

See more: Gaitsgory, *Contractibility of the space of rational maps*, Section 1.5.

## Main results

* `SatakeTheory.MainEquivalence.full_and_faithful_prodMap_tuple`: the finite subsets with given marks
  are contractible.
* `SatakeTheory.MainEquivalence.exists_equiv_invariantArrows`: arrows from `b` to sheaves on `S`.
* `SatakeTheory.MainEquivalence.exists_isInvariantSum_homology`: the homology of `b`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSpectral
  SSet InfinityCat
open CategoryTheory.Limits (Cofan IsColimit HasColimitsOfShape PreservesColimitsOfShape)
open DerivedGeometry.Prestack (sheafPullback qcohHo prod.map prod.fst ranSpace)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (S : Prestack k)

/-- Marks are forgotten with a left adjoint. -/
theorem isRightAdjoint_prodMap_subset (ι : Type u) [Finite ι] :
    (sheafPullback (prod.map (𝟙 S) (markedRan.subset X ι))).IsRightAdjoint := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  exact CoarseFunctor.isRightAdjoint_sheafPullback _ (isRightAdjoint_colourPullback
    (isCoCartesianFamily_moduleFamilyProj k) (isUniversallyLeftAdjointable_prodMap_subset X ι S))

/-- Fully faithful functors after an equivalence. -/
theorem full_and_faithful_of_comp {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {F : A ⥤ B} {G : B ⥤ C} {K : A ⥤ C} (e : F ⋙ G = K) (hF : F.IsEquivalence)
    (hG : G.Full ∧ G.Faithful) : K.Full ∧ K.Faithful := by
  subst e
  have := hG.1
  have := hG.2
  exact ⟨inferInstance, inferInstance⟩

/-- Contractibility of the finite subsets with given marks. -/
theorem full_and_faithful_prodMap_tuple [GeometricallyConnected X.hom] (ι : Type u) [Finite ι] :
    (sheafPullback (prod.map (𝟙 S) (markedRan.tuple X ι))).Full ∧
      (sheafPullback (prod.map (𝟙 S) (markedRan.tuple X ι))).Faithful := by
  have : IsIso (prod.map (𝟙 S) (tuplesMarks X ι).inv) :=
    ⟨prod.map (𝟙 S) (tuplesMarks X ι).hom,
      (prodMap_of_comp S (tuplesMarks X ι).inv_hom_id).trans (prodMap_id S _),
      (prodMap_of_comp S (tuplesMarks X ι).hom_inv_id).trans (prodMap_id S _)⟩
  exact full_and_faithful_of_comp (sheafPullback_of_comp (prodMap_of_comp S rfl))
    (Prestack.isEquivalence_sheafPullback_of_isIso (prod.map (𝟙 S) (tuplesMarks X ι).inv))
    (full_and_faithful_sheafPullback_prodMap_markedSubsets X S
      (subsetsWithMarks (Prestack.algebraPoints X) ι) (fun _ _ h => h)
      fun _ p p' h₁ h₂ hp => by
        change Set.range p'.2 ⊆ p'.1.1
        rw [← h₂]
        exact Set.Subset.trans hp h₁)

variable {S} [GeometricallyConnected X.hom]

/-- **Homology over the Ran space by degrees**: when `b` is at all tuples of distinct points the sum
of symmetric sheaves `c i` on powers of the curve, its arrows to sheaves from the base are the
families of invariant arrows from the `c i`. -/
theorem exists_equiv_invariantArrows {I : Type} {ι : I → Type u} [∀ i, Finite (ι i)]
    (c : ∀ i, SymmetricSheaf S X (ι i)) {b : qcohHo.obj (op (Prestack.prod S (ranSpace X)))}
    {w : ∀ i, (c i).marked.obj ⟶ (sheafPullback (prod.map (𝟙 S) (markedRan.subset X (ι i)))).obj b}
    (hw : ∀ i, (c i).onMarkedArrows.IsInvariant (w i))
    (hb : ∀ (K : Type u) [Finite K] [Nonempty K], ∃ (L : I → Type u) (v : ∀ i, L i → ι i → K),
      (∀ i f, ∃ l, ∃ σ : Equiv.Perm (ι i), v i l ∘ σ = f) ∧
        Nonempty (IsColimit (Cofan.mk ((sheafPullback (prod.map (𝟙 S) (distinctRange X K))).obj b)
          fun l : Σ i, L i => pullArrow (prod.map (𝟙 S) (distinctMarked X K (v l.1 l.2)))
            (prodMap_of_comp S (distinctMarked_subset _)) (w l.1))))
    (N : qcohHo.obj (op S)) :
    ∃ e : (b ⟶ (sheafPullback (prod.fst S (ranSpace X))).obj N) ≃
        {x : ∀ i, (c i).obj ⟶ (sheafPullback (prod.fst S (tuplesDeRham X (ι i)))).obj N //
          ∀ i, (c i).onArrows.IsInvariant (x i)},
      ∀ φ i, w i ≫ pullArrow (prod.map (𝟙 S) (markedRan.subset X (ι i))) (prodMap_fst S _) φ =
        pullArrow (prod.map (𝟙 S) (markedRan.tuple X (ι i))) (prodMap_fst S _) ((e φ).1 i) := by
  obtain ⟨_, _, _, _, _, _, _, _, h₁, h₂, -⟩ := Prestack.exists_triangulated_qcohHo (k := k)
  have h₃ (J : Type) (T : Prestack k) : HasColimitsOfShape (Discrete J) (qcohHo.obj (op T)) :=
    have := h₁ T (ULift.{u} J)
    Limits.hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift)
  have {S T : Prestack k} (φ : S ⟶ T) : PreservesColimitsOfShape (Discrete I) (sheafPullback φ) :=
    have := h₂ φ (ULift.{u} I)
    Limits.preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift) _
  have : IsIdempotentComplete (qcohHo.obj (op (Prestack.prod S (ranSpace X)))) :=
    Triangulated.IdempotentSplitting.isIdempotentComplete_of_hasCoproducts
  have := fun i => (full_and_faithful_prodMap_tuple (X := X) S (ι i)).1
  have := fun i => (full_and_faithful_prodMap_tuple (X := X) S (ι i)).2
  have (K : {K : Type u // Finite K ∧ Nonempty K}) : Finite K.1 := K.2.1
  have (K : {K : Type u // Finite K ∧ Nonempty K}) : Nonempty K.1 := K.2.2
  have hb' (K : {K : Type u // Finite K ∧ Nonempty K}) := hb K.1
  refine exists_equiv_of_strata c (κ := {K : Type u // Finite K ∧ Nonempty K})
    (J := fun K => sheafPullback (prod.map (𝟙 S) (distinctRange X K.1)))
    (E := fun K i => ι i → K.1)
    (S := fun K i f => sheafPullback (prod.map (𝟙 S) (distinctMarked X K.1 f)))
    (hS := fun K i f => sheafPullback_of_comp (prodMap_of_comp S (distinctMarked_subset f)))
    (hu := fun i => ?_) (hG := fun n hn M => @isIso_nsmul_id k _ _ _ (_) n hn M)
    (hJ := fun f h => isIso_of_forall_distinctRange f fun K h₁ h₂ => h ⟨K, h₁, h₂⟩)
    (hE := fun K i _ u hu Z => bijective_pullArrow_distinctMarked S hu Z) (hw := hw)
    (hb := fun K => ?_) _ _ _ _ _ N
  · have := isRightAdjoint_prodMap_subset (X := X) S (ι i)
    exact ⟨_, _, (Adjunction.ofIsRightAdjoint _).isUniversalArrowTo_unit _⟩
  · obtain ⟨L, v, h, h'⟩ := hb' K
    refine ⟨L, v, fun i f => ?_, h'⟩
    obtain ⟨l, σ, rfl⟩ := h i f
    exact ⟨l, σ, sheafPullback_of_comp (prodMap_of_comp S ((Category.assoc _ _ _).trans
      (congrArg _ (tupleMarked_relabelMarks X _ _))))⟩

/-- **Homology over the Ran space as a sum over divisors**: the homology of `b` is the sum of the
invariants of the homologies of the `c i`. -/
theorem exists_isInvariantSum_homology {I : Type} {ι : I → Type u} [∀ i, Finite (ι i)]
    (c : ∀ i, SymmetricSheaf S X (ι i)) {b : qcohHo.obj (op (Prestack.prod S (ranSpace X)))}
    {w : ∀ i, (c i).marked.obj ⟶ (sheafPullback (prod.map (𝟙 S) (markedRan.subset X (ι i)))).obj b}
    (hw : ∀ i, (c i).onMarkedArrows.IsInvariant (w i))
    (hb : ∀ (K : Type u) [Finite K] [Nonempty K], ∃ (L : I → Type u) (v : ∀ i, L i → ι i → K),
      (∀ i f, ∃ l, ∃ σ : Equiv.Perm (ι i), v i l ∘ σ = f) ∧
        Nonempty (IsColimit (Cofan.mk ((sheafPullback (prod.map (𝟙 S) (distinctRange X K))).obj b)
          fun l : Σ i, L i => pullArrow (prod.map (𝟙 S) (distinctMarked X K (v l.1 l.2)))
            (prodMap_of_comp S (distinctMarked_subset _)) (w l.1))))
    {N : qcohHo.obj (op S)} {η : b ⟶ (sheafPullback (prod.fst S (ranSpace X))).obj N}
    (hη : (sheafPullback (prod.fst S (ranSpace X))).IsUniversalArrowTo η)
    {G : I → qcohHo.obj (op S)}
    {u : ∀ i, (c i).obj ⟶ (sheafPullback (prod.fst S (tuplesDeRham X (ι i)))).obj (G i)}
    (hu : ∀ i, (sheafPullback (prod.fst S (tuplesDeRham X (ι i)))).IsUniversalArrowTo (u i)) :
    ∃ ω : ∀ i, G i ⟶ N, IsInvariantSum (fun i => (c i).onArrows.move (hu i)) ω ∧ ∀ i,
      w i ≫ pullArrow (prod.map (𝟙 S) (markedRan.subset X (ι i))) (prodMap_fst S _) η =
        pullArrow (prod.map (𝟙 S) (markedRan.tuple X (ι i))) (prodMap_fst S _)
          (u i ≫ (sheafPullback (prod.fst S (tuplesDeRham X (ι i)))).map (ω i)) := by
  have := fun i => (full_and_faithful_prodMap_tuple (X := X) S (ι i)).2
  exact exists_isInvariantSum (fun i => (c i).onArrows)
    (t := fun i => sheafPullback (prod.map (𝟙 S) (markedRan.tuple X (ι i))))
    (R := fun i => sheafPullback (prod.map (𝟙 S) (markedRan.subset X (ι i))))
    (fun i => sheafPullback_of_comp (prodMap_fst S _))
    (fun i => sheafPullback_of_comp (prodMap_fst S _)) (exists_equiv_invariantArrows c hw hb) hη hu

end SatakeTheory.MainEquivalence
