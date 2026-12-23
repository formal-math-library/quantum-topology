import Canon.Lemmas.InfinityCat.Proofs.GeneratedTransformations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableIsomorphisms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.SpreadAdjoint

/-!
# Transformations with values in colours

Colours with given labels are sheaves on the spread prestack of the classifying stack of a reductive
group, and crystals on tuples of points are some of them.  Let a transformation `T` of functors to
colours that preserve small colimits have as values the products of arrows `t` with colours.  If the
products with crystals generate and the arrows `t` are colocal for crystals, these are isomorphisms.

## Main results

* `SatakeTheory.CoarseFunctor.isIso_of_colourValues`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsStatement AlgebraicGeometry SatakeTheory.Tori
open InfinityCat.SegalFibration (mapHo mapHo_comp homotopyHo)
open InfinityCat.SymmetricMonoidalInfinityCategory
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {B : Prestack k} {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
  (hH : HopfAlgebra.IsReductive k H) (hL : IsPerfectArtinStack (localSystems X B))
  {J : Type u} [Finite J] [Nonempty J]

include hη hH hL

/-- **Arrows of colours are isomorphisms** if they are colocal for crystals and their products with
colours are values of a transformation of functors that preserve small colimits, such that the
products with crystals generate. -/
theorem isIso_of_colourValues {D M : SSet.{u + 1}} [Quasicategory D] [Quasicategory M]
    {E : (QCoh (spreadPrestack X B J) : SSet.{u + 1}) ⟶ D} (hE : IsEquivalence E)
    {Φ : ((truncation 2).obj D).HomotopyCategory ⥤ sheafColours (spreadPrestack X B J)}
    (e : mapHo E ⋙ Φ ≅ toSheafColours (spreadPrestack X B J))
    -- the transformation
    {T : M ⊗ Δ[1] ⟶ D} {a b : M ⟶ D} (T₀ : ι₀ ≫ T = a) (T₁ : ι₁ ≫ T = b)
    (ha : SSet.PreservesSmallColimits.{u} a) (hb : SSet.PreservesSmallColimits.{u} b)
    -- its values
    {I : Type*} {x y : I → ((truncation 2).obj D).HomotopyCategory} (t : ∀ i, x i ⟶ y i)
    (hv : ∀ V i, ∃ m : M _⦋0⦌, Nonempty (Arrow.mk (Φ.map ((homotopyHo T T₀ T₁).app
      (HomotopyCategory.mk m))) ≅ Arrow.mk (Φ.map (t i) ▷ V)))
    {S : Set (M _⦋0⦌)} (hS : GeneratesUnderColimits (fun K => ∀ n, Small.{u} (K.obj n)) S)
    (hS' : ∀ m ∈ S, ∃ N i, Nonempty (Arrow.mk (Φ.map ((homotopyHo T T₀ T₁).app
      (HomotopyCategory.mk m))) ≅ Arrow.mk (Φ.map (t i) ▷
        (LanglandsSpectral.colourPullback (spreadProj X B J)).obj N)))
    (ht : ∀ i, IsColocal (LanglandsSpectral.colourPullback (spreadProj X B J)) (Φ.map (t i)))
    (i : I) : IsIso (t i) := by
  have : Algebra.Smooth k H := hH.1
  have := Fintype.ofFinite J
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  let p := LanglandsSpectral.colourPullback (spreadProj X B J)
  obtain ⟨G, adj, hG, -⟩ := exists_cocontinuous_pushforward_reductive (J := J) hη hH hL hq
  obtain ⟨F, ⟨c⟩, ⟨c'⟩, -⟩ := exists_adjoints_of_isEquivalence
    (C := underlyingQCat (qcohMonoidal hq (spreadPrestack X B J)))
    (D := ⟨D, inferInstance⟩) (Φ := ObjectProperty.homMk E) hE
  obtain ⟨c⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨c⟩
  obtain ⟨c'⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨c'⟩
  obtain ⟨d⟩ := adj.nonempty_comp c
  -- arrows of colours that the pushforward to tuples of points inverts
  have hK (Z : Prestack k) : (toSheafColours Z).IsEquivalence := isEquivalence_underlyingToColours _
  have hQ (Z : Prestack k) : Quasicategory (QCoh Z : SSet.{u + 1}) := quasicategory_qcoh Z
  have : (mapHo E).IsEquivalence := isEquivalence_hoFunctor_map hE
  have : (mapHo E ⋙ Φ).IsEquivalence := @Functor.isEquivalence_of_iso _ _ _ _ _ _ e.symm (hK _)
  have : Φ.IsEquivalence := Functor.isEquivalence_of_comp_left (mapHo E) Φ
  let Γ : D ⟶ (QCoh (tuplesDeRham X J) : SSet.{u + 1}) := F.hom ≫ G.hom
  have hΓ : SSet.PreservesSmallColimits.{u} Γ := PresentableObj.preservesSmallColimits_comp
    (InfinityCat.preservesSmallColimits_of_adjunction c') hG
  have hcol {x y} (f : x ⟶ y) : IsColocal p (Φ.map f) ↔ IsIso ((mapHo Γ).map f) := by
    let P : qcohHo.obj (op (tuplesDeRham X J)) ⥤ ((truncation 2).obj D).HomotopyCategory :=
      mapHo (underlyingPullback (spreadProj X B J) ≫ E)
    let α : P ⋙ Φ ≅ toSheafColours (tuplesDeRham X J) ⋙ p :=
      eqToIso (congrArg (· ⋙ Φ) (mapHo_comp _ E)) ≪≫
        Functor.isoWhiskerLeft (sheafPullback (spreadProj X B J)) e ≪≫
          (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _)).symm
    exact (isColocal_map_iff α).trans (isColocal_iff_isIso d.homotopyCategoryAdjunction)
  have key (m : M _⦋0⦌) : IsInvertibleEdge (MapEdge.component (T ≫ Γ) rfl rfl m) ↔
      IsColocal p (Φ.map ((homotopyHo T T₀ T₁).app (HomotopyCategory.mk m))) := by
    have e : ((MapEdge.component T T₀ T₁ m).map Γ).edge =
        (MapEdge.component (T ≫ Γ) rfl rfl m).edge := by
      change Γ.app _ (SSet.yonedaEquiv (lift (SSet.const m) (𝟙 Δ[1]) ≫ T)) =
        SSet.yonedaEquiv (lift (SSet.const m) (𝟙 Δ[1]) ≫ T ≫ Γ)
      rw [← SSet.yonedaEquiv_comp, Category.assoc]
    rw [hcol]
    exact (Iff.intro (isInvertibleEdge_of_edge_eq e.symm) (isInvertibleEdge_of_edge_eq e)).trans
      (isInvertibleEdge_iff_isIso_class _)
  have hiso {f g : Arrow (sheafColours (spreadPrestack X B J))} (i : f ≅ g)
      (h : IsColocal p f.hom) : IsColocal p g.hom :=
    h.of_iso (Arrow.leftFunc.mapIso i).symm (Arrow.rightFunc.mapIso i).symm i.inv.w
  have hinv : IsInvertibleTransformation (T ≫ Γ) := by
    refine hS.isInvertibleTransformation _ (fun K hK => ?_) (fun K hK => ?_)
      fun m hm => (key m).2 ?_
    · rw [← Category.assoc, T₀]
      exact (preservesSmallColimits_iff _).1 (PresentableObj.preservesSmallColimits_comp ha hΓ) K hK
    · rw [← Category.assoc, T₁]
      exact (preservesSmallColimits_iff _).1 (PresentableObj.preservesSmallColimits_comp hb hΓ) K hK
    · obtain ⟨N, j, ⟨α⟩⟩ := hS' m hm
      exact hiso α.symm (isColocal_whiskerRight_reductive hη hH hL (ht j) N)
  have hall (m : M _⦋0⦌) :
      IsColocal p (Φ.map ((homotopyHo T T₀ T₁).app (HomotopyCategory.mk m))) :=
    (key m).1 ((isInvertibleEdge_iff_isIso_class _).2
      ((MapEdge.isInvertibleTransformation_iff _ rfl rfl).1 hinv m))
  have : IsIso (Φ.map (t i)) := isIso_of_isColocal_spread X (hm := hq)
    (isPerfectArtinStack_of_isClassifyingStack hη) hη.2.1 fun _ _ A _ => by
      obtain ⟨m, ⟨α⟩⟩ := hv A i
      exact (isColocal_map_iff (E := toSheafColours _) (E' := 𝟭 _) (Functor.rightUnitor _ ≪≫
        (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _)).symm)).1 (hiso α (hall m))
  exact isIso_of_reflects_iso (t i) Φ

end SatakeTheory.CoarseFunctor

end
