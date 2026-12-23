import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Maps.Proofs.LevelMaps
import Canon.Lemmas.SatakeTheory.Existence.Spinor.TwoCoordinates

/-!
# Maps of half-twisted crystals of systems

The half-twisted crystals on the chains of one step over the curve that belong to systems of
D-modules have the maps of the systems: this holds over opens with a coordinate, and the curve is
the union of two of them.

## Main results

* `SatakeTheory.bijective_map_of_two`: functors seen by two others.
* `SatakeTheory.bijective_map_of_two_charts`: functors to crystals, seen on two charts.
* `SatakeTheory.bijective_map_systemCrystals`: maps of half-twisted crystals.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory
open LanglandsTheory.CrystalPoint (smooth_of_fullSubcategory isSeparated_of_fullSubcategory)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open DerivedGeometry.ClassicalPrestack (dmodPullback)
open SatakeTheory.LocalHecke (chartChains)
open SatakeTheory.OneLabel SatakeTheory.OpenWindow
open scoped Simplicial

namespace SatakeTheory

/-- A functor is bijective on maps if this is so after two functors that see all maps together, and
it is injective after a functor that both determine. -/
theorem bijective_map_of_two {A B B₁ B₂ B₁₂ : Type*} [Category* A] [Category* B] [Category* B₁]
    [Category* B₂] [Category* B₁₂] {G : A ⥤ B} {R₁ : B ⥤ B₁} {R₂ : B ⥤ B₂} {R : B ⥤ B₁₂}
    {T₁ : B₁ ⥤ B₁₂} {T₂ : B₂ ⥤ B₁₂} (hR₁ : R = R₁ ⋙ T₁) (hR₂ : R = R₂ ⋙ T₂) {a b : A}
    (h₁ : Function.Bijective ((G ⋙ R₁).map : (a ⟶ b) → _))
    (h₂ : Function.Surjective ((G ⋙ R₂).map : (a ⟶ b) → _))
    (h : Function.Injective ((G ⋙ R).map : (a ⟶ b) → _))
    (hR : ∀ f g : G.obj a ⟶ G.obj b, R₁.map f = R₁.map g → R₂.map f = R₂.map g → f = g) :
    Function.Bijective (G.map : (a ⟶ b) → _) := by
  refine ⟨fun f g hfg => h₁.1 (congrArg R₁.map hfg), fun φ => ?_⟩
  obtain ⟨f, hf⟩ := h₁.2 (R₁.map φ)
  obtain ⟨g, hg⟩ := h₂ (R₂.map φ)
  have h₁₂ : R.map (G.map f) = R.map φ := by
    subst hR₁
    exact congrArg T₁.map hf
  have h₁₂' : R.map (G.map g) = R.map φ := by
    subst hR₂
    exact congrArg T₂.map hg
  obtain rfl : f = g := h (h₁₂.trans h₁₂'.symm)
  exact ⟨f, hR _ _ hf hg⟩

/-- A functor to crystals is bijective on maps if this is so on two charts and on their common part,
and maps are seen on the two charts. -/
theorem bijective_map_of_two_charts {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {A : Type*}
    [Category* A] {Z T₁ T₂ T : ClassicalPrestack k} {K₁ : T₁.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    {K₂ : T₂.toBasedCategory ⥤ᵇ Z.toBasedCategory} {K : T.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    {i₁ : T.toBasedCategory ⥤ᵇ T₁.toBasedCategory} {i₂ : T.toBasedCategory ⥤ᵇ T₂.toBasedCategory}
    (h₁ : K = i₁.comp K₁) (h₂ : K = i₂.comp K₂) {n : ℤ}
    (hK : ∀ {M N : (Prestack.QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌},
      (dmodPullback K₁).app _ M ∈ InfinityCat.leftOrthogonal _ {N | HasChartBound _ n N} →
      HasChartBound _ n ((dmodPullback K₁).app _ N) →
      (dmodPullback K₂).app _ M ∈ InfinityCat.leftOrthogonal _ {N | HasChartBound _ n N} →
      HasChartBound _ n ((dmodPullback K₂).app _ N) → ∀ {f g : SSet.hoObj M ⟶ SSet.hoObj N},
      (hoPullback K₁).map f = (hoPullback K₁).map g →
      (hoPullback K₂).map f = (hoPullback K₂).map g → f = g)
    {G : A ⥤ Crystals Z} {S₁ : A ⥤ Crystals T₁} {S₂ : A ⥤ Crystals T₂} {S : A ⥤ Crystals T}
    (hS₁ : S₁ = G ⋙ crystalPullback K₁) (hS₂ : S₂ = G ⋙ crystalPullback K₂)
    (hS : S = G ⋙ crystalPullback K) {a b : A}
    (b₁ : Function.Bijective (S₁.map : (a ⟶ b) → _))
    (b₂ : Function.Bijective (S₂.map : (a ⟶ b) → _))
    (b₁₂ : Function.Bijective (S.map : (a ⟶ b) → _))
    (c₁ : ∀ a, HasChartBound T₁ n (S₁.obj a).as.as ∧
      (S₁.obj a).as.as ∈ InfinityCat.leftOrthogonal _ {M | HasChartBound _ n M})
    (c₂ : ∀ a, HasChartBound T₂ n (S₂.obj a).as.as ∧
      (S₂.obj a).as.as ∈ InfinityCat.leftOrthogonal _ {M | HasChartBound _ n M}) :
    Function.Bijective (G.map : (a ⟶ b) → _) := by
  subst h₁ hS₁ hS₂ hS
  exact bijective_map_of_two (crystalPullback_comp i₁ K₁)
    ((congrArg crystalPullback h₂).trans (crystalPullback_comp i₂ K₂)) b₁ b₂.2 b₁₂.1
      fun _ _ => hK (c₁ _).2 (c₁ _).1 (c₂ _).2 (c₂ _).1

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)

/-- The charted points over a smaller open. -/
def chartedOpenMono {V V' : X.left.Opens} (h : V' ≤ V) :
    (chartedOpen V' 𝒜 F hH).toBasedCategory ⥤ᵇ (chartedOpen V 𝒜 F hH).toBasedCategory where
  toFunctor := ObjectProperty.lift _ (ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ ObjectProperty.ι _) fun a i => (a.obj.property i).trans fun _ hx => h hx)
      fun a => a.property
  w := rfl

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : BorelTorus k H Λ) (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {σ : MatrixRealisation k H} (hσ : IsSelfDual σ)
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (CrystalPoint.schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (Prestack.underlyingPullback
          ((Prestack.schemeDeRham k).map f.hom))).toFunctor))
  {hP : ∀ N M, σ.IsSatakeModule P N M →
    σ.IsSatakeModule P (N + 1) ((pushforwardDModule (σ.ambientInclusion N k)).obj M)}
  (L : LatticeCrystals σ hP) (hLE : L.crystal = levelCrystal σ P E)

include hσ hE hloc hpull hLE

/-- **Maps of the half-twisted crystals of systems** are the maps of the systems. -/
theorem bijective_map_systemCrystals
    (A B : (eventually k (fun N => pushforwardDModule (σ.ambientInclusion N k))
      (σ.IsSatakeModule P)).FullSubcategory) :
    Function.Bijective ((systemCrystals hH P 𝒜 F hL L).map : (A ⟶ B) → _) := by
  obtain ⟨V₁, V₂, s₁, s₂, s, x, hV, hV₁, hV₂, hV₁₂, hs₁, hs₂, hs, hx⟩ := exists_two_isCoordinate X
  obtain ⟨p⟩ : Nonempty (testScheme (CommAlgCat.of k k)).left :=
    inferInstanceAs (Nonempty (PrimeSpectrum k))
  have : Nonempty (V₁ ⊓ V₂ : X.left.Opens) := ⟨⟨_, hx ⟨p, rfl⟩⟩⟩
  have : Nonempty V₁ := ⟨⟨_, (hx ⟨p, rfl⟩).1⟩⟩
  have : Nonempty V₂ := ⟨⟨_, (hx ⟨p, rfl⟩).2⟩⟩
  exact bijective_map_of_two_charts (K := chartChains hL (V₁ ⊓ V₂) hH 𝒜 F)
    (i₁ := chartedOpenMono hH 𝒜 F inf_le_left) (i₂ := chartedOpenMono hH 𝒜 F inf_le_right) rfl rfl
    (LocalHecke.eq_of_map_chartChains hL hH 𝒜 F hV hV₁ hV₂ hs₁ hs₂)
    (S₁ := chartedSystems hH P 𝒜 F hL V₁ L) (S₂ := chartedSystems hH P 𝒜 F hL V₂ L)
    (S := chartedSystems hH P 𝒜 F hL (V₁ ⊓ V₂) L) rfl rfl rfl
    (bijective_map_chartedSystems hH P 𝒜 F hL hV₁ hs₁ hσ hE hloc hpull L hLE A B)
    (bijective_map_chartedSystems hH P 𝒜 F hL hV₂ hs₂ hσ hE hloc hpull L hLE A B)
    (bijective_map_chartedSystems hH P 𝒜 F hL hV₁₂ hs hσ hE hloc hpull L hLE A B)
    (hasChartBound_chartedSystems hH P 𝒜 F hL hV₁ hs₁ hσ hE hloc hpull L hLE)
    (hasChartBound_chartedSystems hH P 𝒜 F hL hV₂ hs₂ hσ hE hloc hpull L hLE)

end SatakeTheory

end
