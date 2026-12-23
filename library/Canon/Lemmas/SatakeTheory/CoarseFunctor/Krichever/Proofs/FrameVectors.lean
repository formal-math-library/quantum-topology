import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PowerVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafPullback
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.SectionCoproducts

/-!
# Vectors of representations at a frame

Let a map `e : E ⟶ B` have objects for the representations of a group, like the trivial torsor on a
classifying stack.  At a point of `E` the covectors of a representation are vectors in the fibre of
its sheaf on `B`.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.vectorAt`: a vector over `E` at a point of `E`.
* `SatakeTheory.CoarseFunctor.frameVector`: the vectors of a representation, with
  `SatakeTheory.CoarseFunctor.isSpanning_frameVector`.
-/

universe v₁ v₂ u₁ u₂ u

open CategoryTheory Limits MonoidalCategory SSet DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsSpectral.RankOne HopfAlgebra SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Vectors that make an object a coproduct, in the image under a monoidal functor. -/
theorem isSpanning_map {D E ι : Type*} [Category* D] [MonoidalCategory D] [Category* E]
    [MonoidalCategory E] (G : D ⥤ E) [G.Monoidal] [PreservesColimitsOfShape (Discrete ι) G]
    (hE : ∀ M : E, PreservesColimitsOfShape (Discrete ι) (tensorRight M)) {A : D}
    {c : ι → (𝟙_ D ⟶ A)} (hc : ∀ Q, Function.Bijective fun (g : A ⟶ Q) i => c i ≫ g) :
    IsSpanning fun i => Functor.LaxMonoidal.ε G ≫ G.map (c i) := by
  intro Y Q g g' h
  have := hE Y
  obtain ⟨hs⟩ := Triangulated.nonempty_isColimit_of_bijective hc
  refine Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit (G ⋙ tensorRight Y) _ c hs) _ _
    fun i => ?_
  refine (cancel_epi (Functor.LaxMonoidal.ε G ▷ Y)).1 ((cancel_epi (λ_ Y).inv).1 ?_)
  have h := h i
  simp only [coordAt, comp_whiskerRight, Category.assoc] at h
  exact h

section Vectors

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒜 : 𝒮 → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜)
  {T A B : 𝒮} (a : T ⟶ A) {m : A ⟶ B} {O : 𝒜 B}

/-- A vector over `A` at a point of `A`. -/
def vectorAt (u : 𝟙_ (𝒜 A) ⟶ (F.map m).obj O) : 𝟙_ (𝒜 T) ⟶ (F.map (a ≫ m)).obj O :=
  Functor.LaxMonoidal.ε (F.map a) ≫ (F.map a).map u ≫ (F.comp rfl).hom.app O

/-- Vectors that make an object a coproduct are spanning at every point. -/
theorem isSpanning_vectorAt {ι : Type*} [PreservesColimitsOfShape (Discrete ι) (F.map a)]
    (hT : ∀ M : 𝒜 T, PreservesColimitsOfShape (Discrete ι) (tensorRight M))
    {c : ι → (𝟙_ (𝒜 A) ⟶ (F.map m).obj O)}
    (hc : ∀ Q, Function.Bijective fun (g : (F.map m).obj O ⟶ Q) i => c i ≫ g) :
    IsSpanning fun i => vectorAt F a (c i) := by
  intro Y Q g g' h
  refine (cancel_epi (((F.comp rfl).hom.app O) ▷ Y)).1 (isSpanning_map (F.map a) hT hc _ _ _ _
    fun i => ?_)
  refine (coordAt_comp _ _ _).symm.trans (Eq.trans ?_ (coordAt_comp _ _ _))
  simpa only [vectorAt, Category.assoc] using h i

end Vectors

attribute [local instance] preadditiveColours linearColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {H : Type u} [CommRing H] [HopfAlgebra k H]
  {E B : Prestack k} {e : E ⟶ B} (V : RepresentationVectors (pullbackColourMap hm e) k H)
  (a : point k ⟶ E) {V₀ : FDComod.{u, u} k H}

/-- The vectors of a representation at a frame. -/
def frameVector (ξ : Module.Dual k V₀) :
    𝟙_ _ ⟶ (pullbackColourMap hm (a ≫ e)).obj (V.obj V₀) :=
  vectorAt (colourPullbacks hm) a (V.vector V₀ ξ)

/-- The vectors of a dual basis are spanning. -/
theorem isSpanning_frameVector {d : ℕ} {β : Module.Basis (Fin d) k V₀}
    (hV : ∀ Q, Function.Bijective fun (g : (pullbackColourMap hm e).obj (V.obj V₀) ⟶ Q) i =>
      V.vector V₀ (β.coord i) ≫ g) : IsSpanning fun i => frameVector V a (β.coord i) := by
  have hJ := Discrete.equivalence (Equiv.ulift.{u} (α := Fin d))
  have := preservesCoproducts_pullbackColourMap (hq := hm) a (ULift.{u} (Fin d))
  have : PreservesColimitsOfShape (Discrete (Fin d)) ((colourPullbacks hm).map a) :=
    preservesColimitsOfShape_of_equiv hJ (pullbackColourMap hm a)
  exact isSpanning_vectorAt (colourPullbacks hm) a (fun M => by
    have := preservesCoproducts_tensorLeft (hq := hm) M (ULift.{u} (Fin d))
    have : PreservesColimitsOfShape (Discrete (Fin d)) (tensorLeft M) :=
      preservesColimitsOfShape_of_equiv hJ _
    exact preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M)) hV

end SatakeTheory.CoarseFunctor

end
