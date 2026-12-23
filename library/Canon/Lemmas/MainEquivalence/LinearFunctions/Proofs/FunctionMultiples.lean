import Canon.Lemmas.MainEquivalence.LinearFunctions.SectionSteps
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.TelescopeImages
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PerfectImages

/-!
# Direct images of telescopes of labels

Let `g : L ⟶ Y` be an affine map and `e` its functions, as a sheaf on `Y`.  A telescope on `L` of
sheaves that come from labels on `Y` has as its direct image the telescope of their products
with `e`.

## Main results

* `MainEquivalence.bijective_vectorMul`: multiples of the functions are direct images.
* `MainEquivalence.exists_telescope_multiples`: the direct image of the telescope.
-/

universe u

open CategoryTheory MonoidalCategory Limits DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne Pretriangulated Triangulated.CompactThick SatakeTheory
  SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence InfinityCat Functor.LaxMonoidal
  Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- Multiples of the functions along an affine map are direct images. -/
theorem bijective_vectorMul {L Y : Prestack k} {g : L ⟶ Y} (hg : IsAffineMorphism (Hom.points g))
    {e : ColoursQCoh hm Y} {ε₁ : (pullbackColourMap hm g).obj e ⟶ 𝟙_ _}
    (hε : ∀ N, Function.Bijective fun φ : N ⟶ e => (pullbackColourMap hm g).map φ ≫ ε₁)
    (K N : ColoursQCoh hm Y) : Function.Bijective fun φ : N ⟶ K ⊗ e =>
      (pullbackColourMap hm g).map φ ≫ vectorMul (pullbackColourMap hm g) (𝟙 _) ε₁ := by
  have h : vectorMul (pullbackColourMap hm g) (𝟙 ((pullbackColourMap hm g).obj K)) ε₁ =
      (pullbackColourMap hm g).map (β_ K e).hom ≫ functionsMap ε₁ K := by
    rw [vectorMul, functionsMap, id_tensorHom, Functor.map_braiding, Category.assoc,
      Category.assoc, Functor.Monoidal.μ_δ_assoc, ← BraidedCategory.braiding_naturality_right_assoc,
      braiding_leftUnitor]
  rw [h]
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
    ((bijective_functionsMap (hasPerfectFibres_of_isAffineMorphism hg) hε K N).comp
      (β_ K e).homToEquiv.bijective)
  exact (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _)

/-- **Direct images of telescopes of labels** are telescopes of multiples of the functions. -/
theorem exists_telescope_multiples {V L Y : Prestack k} {g : L ⟶ Y}
    (hg : IsAffineMorphism (Hom.points g)) {p : V ⟶ L} {q : V ⟶ Y} (hq : p ≫ g = q) {𝒟 : Type*}
    [Category* 𝒟] [MonoidalCategory 𝒟] {Ψ : 𝒟 ⥤ ColoursQCoh hm Y} [Ψ.Monoidal] {l : 𝒟}
    {κ : 𝟙_ _ ⟶ (Ψ ⋙ pullbackColourMap hm g).obj l} {K : ℕ → 𝒟} {r : ∀ m, K m ⊗ l ⟶ K (m + 1)}
    {T : ColoursQCoh hm L} {a : _ ⟶ T} {b : T ⟶ _}
    (hT : Triangle.mk (telescopeMap.{u} (fun m => (Ψ ⋙ pullbackColourMap hm g).obj (K m)) fun m =>
      sectionMul (Ψ ⋙ pullbackColourMap hm g) κ (r m)) a b ∈ distTriang (ColoursQCoh hm L))
    {β : (pullbackColourMap hm p).obj T ⟶ 𝟙_ _}
    (hβ : ∀ N, Function.Bijective fun φ : N ⟶ T => (pullbackColourMap hm p).map φ ≫ β)
    {e : ColoursQCoh hm Y} {ε₁ : (pullbackColourMap hm g).obj e ⟶ 𝟙_ _}
    (hε : ∀ N, Function.Bijective fun φ : N ⟶ e => (pullbackColourMap hm g).map φ ≫ ε₁)
    {A : ColoursQCoh hm Y} {ψ : (pullbackColourMap hm q).obj A ⟶ 𝟙_ _}
    (hψ : ∀ N, Function.Bijective fun φ : N ⟶ A => (pullbackColourMap hm q).map φ ≫ ψ) :
    ∃ (σ : ∀ m, Ψ.obj (K m) ⊗ e ⟶ Ψ.obj (K (m + 1)) ⊗ e) (a' : _ ⟶ A) (b' : A ⟶ _),
      (∀ m, (pullbackColourMap hm g).map (σ m) ≫ vectorMul (pullbackColourMap hm g) (𝟙 _) ε₁ =
        vectorMul (pullbackColourMap hm g) (𝟙 _) ε₁ ≫
          sectionMul (Ψ ⋙ pullbackColourMap hm g) κ (r m)) ∧
      Triangle.mk (telescopeMap.{u} (fun m => Ψ.obj (K m) ⊗ e) σ) a' b' ∈
        distTriang (ColoursQCoh hm Y) ∧
      ∀ m, (pullbackColourMap hm q).map
        (Sigma.ι (fun m : ULift.{u} ℕ => Ψ.obj (K m.down) ⊗ e) ⟨m⟩ ≫ a') ≫ ψ =
          eqToHom (colourPullback_obj_of_comp hq _) ≫ (pullbackColourMap hm p).map
            (vectorMul (pullbackColourMap hm g) (𝟙 _) ε₁ ≫ Sigma.ι (fun m : ULift.{u} ℕ =>
              (Ψ ⋙ pullbackColourMap hm g).obj (K m.down)) ⟨m⟩ ≫ a) ≫ β := by
  choose σ hσ using fun m => (bijective_vectorMul hg hε (Ψ.obj (K (m + 1))) (Ψ.obj (K m) ⊗ e)).2
    (vectorMul (pullbackColourMap hm g) (𝟙 _) ε₁ ≫ sectionMul (Ψ ⋙ pullbackColourMap hm g) κ (r m))
  obtain ⟨a', b', h, h'⟩ := exists_triangle_directImage_values hg hq hT hβ
    (ω := fun m => vectorMul (pullbackColourMap hm g) (𝟙 _) ε₁)
    (fun m => bijective_vectorMul hg hε (Ψ.obj (K m))) hσ hψ
  exact ⟨σ, a', b', hσ, h, h'⟩

end MainEquivalence

end
