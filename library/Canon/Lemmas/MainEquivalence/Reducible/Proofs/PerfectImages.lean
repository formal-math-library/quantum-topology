import Canon.Lemmas.LanglandsSpectral.TORI.Proofs.TorusPerfect
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.ConstantFibres
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.PartsTimes
import Canon.Lemmas.MainEquivalence.Reducible.CouniversalImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.CompactColours
import Canon.Lemmas.SatakeTheory.Tori.Mates.ProjectionMaps

/-!
# Direct images along maps with perfect fibres

Let `f` be a map of prestacks with perfect fibres, for example an affine map or the projection of a
product with a perfect stack.  Direct images along `f` preserve coproducts and satisfy the
projection formula, so multiples of the functions along `f` are direct images.  If the functions
are a telescope, all direct images are telescopes, naturally.

## Main definitions and results

* `MainEquivalence.isIso_projectionMapRight_of_hasPerfectFibres`: the projection formula.
* `MainEquivalence.hasPerfectFibres_localSystemsMap_fst`: local systems with values in a product.
* `MainEquivalence.functionsMap`: multiples of the functions.
* `MainEquivalence.exists_telescope_directImages`: direct images as telescopes.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  MonoidalCategory Pretriangulated Functor.LaxMonoidal Functor.OplaxMonoidal
  Triangulated.CompactThick InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor SatakeTheory.Tori

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Local systems with values in a product, over those with values in the first factor, have perfect
fibres if the local systems with values in the second factor form a perfect stack. -/
theorem hasPerfectFibres_localSystemsMap_fst {X : Over (Spec (CommRingCat.of k))}
    {V T : Prestack k} (hT : IsPerfectArtinStack (localSystems X T)) :
    HasPerfectFibres (localSystemsMap X (prod.fst V T)) := by
  let e := localSystemsProdIso X V T
  have : IsIso e.hom.hom.left :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map e.hom))
  have : IsIso (𝟙 (localSystems X V) : localSystems X V ⟶ _).hom.left :=
    inferInstanceAs (IsIso (𝟙 (localSystems X V).obj.left))
  have h : e.hom ≫ prod.fst _ _ = localSystemsMap X (prod.fst V T) :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))
  refine hasPerfectFibres_of_isPullback (hasPerfectFibres_prodFst hT (localSystems X V))
    (s := 𝟙 _) (t := e.hom) (MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _)
    (IsPullback.of_vert_isIso ⟨?_⟩)
  rw [← h]
  exact Category.comp_id _

variable [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {Z W Y : Prestack k} {f : Z ⟶ W}

section Adjoints

variable (hf : HasPerfectFibres f) {R : ColoursQCoh hm Z ⥤ ColoursQCoh hm W}
  (aR : pullbackColourMap hm f ⊣ R)

include hf aR

/-- **Direct images along maps with perfect fibres** preserve coproducts. -/
theorem preservesCoproducts_directImage (J : Type u) : PreservesColimitsOfShape (Discrete J) R := by
  obtain ⟨G, ⟨a⟩, hG⟩ := exists_cocontinuous_pushforward_of_perfect_fibres f hf
    (underlyingQCat (qcohMonoidal hm Z)).property (underlyingQCat (qcohMonoidal hm W)).property
  exact preservesCoproducts_colourRightAdjoint (C := qcohMonoidal hm W) (D := qcohMonoidal hm Z)
    (isSymMonFunctor_pullback hm f) (isCocomplete_qcoh _) a hG aR J

/-- **The projection formula** for maps with perfect fibres. -/
theorem isIso_projectionMapRight_of_hasPerfectFibres (M : ColoursQCoh hm Z)
    (N : ColoursQCoh hm W) : IsIso (aR.projectionMapRight M N) := by
  obtain ⟨_, a, h⟩ := exists_colourPullback_adjunction f hf
  have : IsIso ((show pullbackColourMap hm f ⊣ _ from a).projectionMapRight M N) := h M N
  have : NatTrans.IsMonoidal (Iso.refl (pullbackColourMap hm f)).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 _))
  exact isIso_projectionMapRight_of_iso (F := pullbackColourMap hm f) a (Iso.refl _) aR M N

end Adjoints

/-- The map from a multiple of the functions `𝓜` along `f` to the inverse image. -/
def functionsMap {𝓜 : ColoursQCoh hm W} (α : (pullbackColourMap hm f).obj 𝓜 ⟶ 𝟙_ _)
    (A : ColoursQCoh hm W) :
    (pullbackColourMap hm f).obj (𝓜 ⊗ A) ⟶ (pullbackColourMap hm f).obj A :=
  δ (pullbackColourMap hm f) 𝓜 A ≫ α ▷ _ ≫ (λ_ _).hom

/-- These maps are natural. -/
theorem functionsMap_naturality {𝓜 : ColoursQCoh hm W} (α : (pullbackColourMap hm f).obj 𝓜 ⟶ 𝟙_ _)
    {A B : ColoursQCoh hm W} (φ : A ⟶ B) :
    (pullbackColourMap hm f).map (𝓜 ◁ φ) ≫ functionsMap α B =
      functionsMap α A ≫ (pullbackColourMap hm f).map φ := by
  rw [functionsMap, functionsMap, ← δ_natural_right_assoc, whisker_exchange_assoc,
    leftUnitor_naturality, Category.assoc, Category.assoc]

/-- **Multiples of the functions are direct images.** -/
theorem bijective_functionsMap (hf : HasPerfectFibres f) {𝓜 : ColoursQCoh hm W}
    {α : (pullbackColourMap hm f).obj 𝓜 ⟶ 𝟙_ _}
    (hα : ∀ N, Function.Bijective fun φ : N ⟶ 𝓜 => (pullbackColourMap hm f).map φ ≫ α)
    (A N : ColoursQCoh hm W) : Function.Bijective fun φ : N ⟶ 𝓜 ⊗ A =>
      (pullbackColourMap hm f).map φ ≫ functionsMap α A := by
  obtain ⟨_, a, -⟩ := exists_colourPullback_adjunction f hf
  have := isIso_projectionMapRight_of_hasPerfectFibres (hm := hm) hf a (𝟙_ _) A
  have h := bijective_map_comp_iso (bijective_whiskerRight_of_couniversal a hα A)
    (λ_ ((pullbackColourMap hm f).obj A)).hom N
  simpa only [functionsMap, Category.assoc] using h

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours commShiftRightColours
  isTriangulatedRightColours commShiftPullback isTriangulated_pullbackColourMap
  preservesCoproducts_tensorRight

/-- **If the functions along `f` are a telescope**, all direct images are telescopes, naturally. -/
theorem exists_telescope_directImages (hf : HasPerfectFibres f) {𝓜 : ColoursQCoh hm W}
    {α : (pullbackColourMap hm f).obj 𝓜 ⟶ 𝟙_ _}
    (hα : ∀ N, Function.Bijective fun φ : N ⟶ 𝓜 => (pullbackColourMap hm f).map φ ≫ α)
    {E : ℕ → ColoursQCoh hm W} {s : ∀ n, E n ⟶ E (n + 1)} {a : _ ⟶ 𝓜} {b : 𝓜 ⟶ _}
    (hE : Triangle.mk (telescopeMap.{u} E s) a b ∈ distTriang (ColoursQCoh hm W))
    {g : W ⟶ Y} {P : ColoursQCoh hm W ⥤ ColoursQCoh hm Y} (aP : pullbackColourMap hm g ⊣ P)
    (hP : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) P) {q : Z ⟶ Y} (hq : f ≫ g = q)
    {Q : ColoursQCoh hm Z ⥤ ColoursQCoh hm Y} (aQ : pullbackColourMap hm q ⊣ Q) :
    ∃ c : ∀ n, tensorLeft (E n) ⋙ P ⟶ pullbackColourMap hm f ⋙ Q,
      (∀ n N, P.map (s n ▷ N) ≫ (c (n + 1)).app N = (c n).app N) ∧
        ∀ N, ∃ b, Triangle.mk (telescopeMap.{u} (fun n => P.obj (E n ⊗ N)) fun n => P.map (s n ▷ N))
          (Sigma.desc fun n => (c n.down).app N) b ∈ distTriang (ColoursQCoh hm Y) := by
  subst hq
  let := aP.rightAdjointCommShift ℤ
  have := aP.commShift_of_leftAdjoint ℤ
  have : P.IsTriangulated := aP.isTriangulated_rightAdjoint
  let κ := pullbackColourMapComp hm f g
  let θ : tensorLeft 𝓜 ⋙ P ⟶ pullbackColourMap hm f ⋙ Q :=
    { app N := directImageArrow κ aP aQ (functionsMap α N)
      naturality _ _ φ := map_comp_directImageArrow κ aP aQ (functionsMap_naturality α φ) }
  have hθ N : IsIso (θ.app N) := isIso_directImageArrow κ aP aQ (bijective_functionsMap hf hα N)
  refine ⟨fun n => Functor.whiskerRight ((tensoringLeft _).map (Sigma.ι
      (fun n : ULift.{u} ℕ => E n.down) ⟨n⟩ ≫ a)) P ≫ θ, fun n N => ?_, fun N => ?_⟩
  · have h := step_comp_telescope (comp_distTriang_mor_zero₁₂ _ hE) n
    exact (P.map_comp_assoc _ _ _).symm.trans (congr(P.map $((comp_whiskerRight _ _ _).symm.trans
      congr($h ▷ N)) ≫ θ.app N))
  · have (J : Type u) : PreservesColimitsOfShape (Discrete J) (tensorRight N ⋙ P) :=
      comp_preservesColimitsOfShape _ _
    exact exists_telescope_functor hE (tensorRight N ⋙ P) (asIso (θ.app N))

end MainEquivalence

end
