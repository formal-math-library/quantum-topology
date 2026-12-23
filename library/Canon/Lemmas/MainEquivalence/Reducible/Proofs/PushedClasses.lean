import Canon.Lemmas.MainEquivalence.Reducible.Proofs.OneLabel

/-!
# Homology of classes of sheaves

The homology of a sheaf along a map of prestacks is the value of the left adjoint of pullback, where
it is defined. Up to isomorphism it depends on the class of the sheaf alone. For classes, homology
along a composite is homology along the two maps, and it is compatible with base change and with
products.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsPushedClass`: homology of classes.
* `SatakeTheory.MainEquivalence.IsPushedClass.comp_iff`: composites.
* `SatakeTheory.MainEquivalence.IsPushedClass.mul_pullback`: base change and products.
-/

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Opposite SSet Simplicial InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory.CoarseFunctor SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Universal arrows between isomorphic objects. -/
theorem exists_isUniversalArrowTo_iff {C D : Type*} [Category* C] [Category* D] {G : D ⥤ C}
    {M M' : C} {N N' : D} (i : M ≅ M') (j : N ≅ N') :
    (∃ η : M ⟶ G.obj N, G.IsUniversalArrowTo η) ↔ ∃ η : M' ⟶ G.obj N', G.IsUniversalArrowTo η :=
  ⟨fun ⟨η, hη⟩ => ⟨i.inv ≫ η ≫ G.map j.hom, (Functor.IsUniversalArrowTo.precomp_iff _ _).2
      ((Functor.IsUniversalArrowTo.postcomp_iff _ _).2 hη)⟩,
    fun ⟨η, hη⟩ => ⟨i.hom ≫ η ≫ G.map j.inv, (Functor.IsUniversalArrowTo.precomp_iff _ _).2
      ((Functor.IsUniversalArrowTo.postcomp_iff _ _).2 hη)⟩⟩

variable {k : Type u} [Field k] [CharZero k] {P S B Q : Prestack k} {p : P ⟶ S}
  {f : SheafClasses P} {e : SheafClasses S}

/-- The class `e` is the **homology of the class `f`** along `p`: sheaves of these classes are
joined by a universal arrow for pullback along `p`. -/
def IsPushedClass (p : P ⟶ S) (f : SheafClasses P) (e : SheafClasses S) : Prop :=
  ∃ (F : sheafColours P) (E : sheafColours S) (η : F ⟶ (colourPullback p).obj E),
    (colourPullback p).IsUniversalArrowTo η ∧ toSkeleton F = f ∧ toSkeleton E = e

/-- All sheaves of the classes are joined by universal arrows. -/
theorem IsPushedClass.exists_isUniversalArrowTo {F : sheafColours P} {E : sheafColours S}
    (h : IsPushedClass p (toSkeleton F) (toSkeleton E)) :
    ∃ η : F ⟶ (colourPullback p).obj E, (colourPullback p).IsUniversalArrowTo η := by
  obtain ⟨F', E', η, hη, hF, hE⟩ := h
  obtain ⟨i⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 hF
  obtain ⟨j⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 hE
  exact (exists_isUniversalArrowTo_iff i j).1 ⟨η, hη⟩

/-- Homology of classes in terms of sheaves. -/
theorem isPushedClass_sheafClass_iff {x : (QCoh P : SSet.{u + 1}) _⦋0⦌}
    {y : (QCoh S : SSet.{u + 1}) _⦋0⦌} : IsPushedClass p (sheafClass x) (sheafClass y) ↔
      ∃ η : (hoObj x : qcohHo.obj (op P)) ⟶ (sheafPullback p).obj (hoObj y),
        (sheafPullback p).IsUniversalArrowTo η := by
  have := quasicategory_dgAlgebra k
  have : (toSheafColours P).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor P)
  refine ⟨fun h => ?_, fun ⟨η, hη⟩ => ⟨_, _, _, (isUniversalArrowTo_colourPullback_iff p η).2 hη,
    rfl, rfl⟩⟩
  obtain ⟨η, hη⟩ := IsPushedClass.exists_isUniversalArrowTo
    (F := (toSheafColours P).obj (hoObj x)) (E := (toSheafColours S).obj (hoObj y)) h
  let ν := (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback p)).app (hoObj y)
  obtain ⟨θ, hθ⟩ := (toSheafColours P).map_surjective (η ≫ ν.hom)
  have hν : (toSheafColours P).map θ ≫ ν.inv = η := by simp [hθ]
  exact ⟨θ, (isUniversalArrowTo_colourPullback_iff p θ).1 (hν.symm ▸ hη)⟩

/-- Homology along the identity. -/
theorem isPushedClass_id (e : SheafClasses S) : IsPushedClass (𝟙 S) e e := by
  obtain ⟨y, rfl⟩ := exists_sheafClass_eq e
  rw [isPushedClass_sheafClass_iff, sheafPullback_id]
  exact ⟨_, Adjunction.id.isUniversalArrowTo_unit _⟩

/-- Homology exists along universally left adjointable maps. -/
theorem exists_isPushedClass (hp : IsUniversallyLeftAdjointable p) (f : SheafClasses P) :
    ∃ e, IsPushedClass p f e := by
  have := quasicategory_dgAlgebra k
  obtain ⟨F, rfl⟩ : ∃ F : sheafColours P, toSkeleton F = f := Quotient.exists_rep f
  have : (colourPullback p).IsRightAdjoint :=
    isRightAdjoint_colourPullback (isCoCartesianFamily_moduleFamilyProj k) hp
  exact ⟨_, F, _, _, (Adjunction.ofIsRightAdjoint (colourPullback p)).isUniversalArrowTo_unit F,
    rfl, rfl⟩

/-- **Base change and products** of homology. -/
theorem IsPushedClass.mul_pullback {q : Q ⟶ P} {b : Q ⟶ B} {r : B ⟶ S} (h : IsPushedClass p f e)
    (hp : IsUniversallyLeftAdjointable p) (hp' : SSet.leftFibrations p.hom.left)
    (sq : IsPullback q.hom.left b.hom.left p.hom.left r.hom.left) (c : SheafClasses B) :
    IsPushedClass b (pullbackClass q f * pullbackClass b c) (pullbackClass r e * c) := by
  obtain ⟨F, E, η, hη, rfl, rfl⟩ := h
  obtain ⟨K, rfl⟩ : ∃ K : sheafColours B, toSkeleton K = c := Quotient.exists_rep c
  have w : q ≫ p = b ≫ r := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
  obtain ⟨e, -, he⟩ := exists_colourPullback_square w
  refine ⟨_, _, _, isUniversalArrowTo_pullback_tensor hp hp' sq (fun A => ⟨_, he A⟩) hη K, ?_, ?_⟩
  · rw [Skeleton.toSkeleton_tensorObj, toSkeleton_colourPullback, toSkeleton_colourPullback]
  · rw [Skeleton.toSkeleton_tensorObj, toSkeleton_colourPullback]

/-- Homology along a composite: after the first map. -/
theorem IsPushedClass.comp_iff {q : S ⟶ B} (h : IsPushedClass p f e) {g : SheafClasses B} :
    IsPushedClass (p ≫ q) f g ↔ IsPushedClass q e g := by
  obtain ⟨F, E, η, hη, rfl, rfl⟩ := h
  obtain ⟨G, rfl⟩ : ∃ G : sheafColours B, toSkeleton G = g := Quotient.exists_rep g
  let i : colourPullback q ⋙ colourPullback p ≅ colourPullback (p ≫ q) :=
    colourMapComp (isSymmetricMonoidalFunctor_pullback q) (isSymmetricMonoidalFunctor_pullback p)
      (isSymmetricMonoidalFunctor_pullback (p ≫ q)) (pullback_comp p q).symm
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨ζ, hζ⟩ := h.exists_isUniversalArrowTo
    obtain ⟨θ, hθ⟩ := (hη _).2 (ζ ≫ i.inv.app G)
    refine ⟨E, G, θ, (Functor.IsUniversalArrowTo.comp_iff hη θ).1 ?_, rfl, rfl⟩
    have h : η ≫ (colourPullback p).map θ = ζ ≫ i.inv.app G := hθ
    rw [h]
    exact (Functor.IsUniversalArrowTo.comp_iso_iff i.symm ζ).2 hζ
  · obtain ⟨ζ, hζ⟩ := h.exists_isUniversalArrowTo
    exact ⟨F, G, _, (Functor.IsUniversalArrowTo.comp_iso_iff i _).2
      ((Functor.IsUniversalArrowTo.comp_iff hη ζ).2 hζ), rfl, rfl⟩

end SatakeTheory.MainEquivalence
