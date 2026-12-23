/-
The module category of a punctured surface with its monodromy, compared with a universal cocone.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureReading
import Canon.Lemmas.Supplements.AnnulusTensor.Proofs.ActionComparison
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# The module category of a punctured surface as that of a universal cocone

The module category of a punctured surface is equivalent to the category of a universal cocone.
The equivalence is one of module categories and takes the loops round the puncture to the
monodromy.

* `Supplements.exists_loopedEquivalence`
-/

universe w

open CategoryTheory Limits MonoidalCategory MonoidalRightAction Functor.OplaxRightLinear
open FactorizationHomology FactorizationHomology.Bridge FactorizationHomology.Bridge.Puncture
open Canon (DiscEmbeddings PresentableLinearCategory IsCocontinuousLinear)

noncomputable section

namespace Supplements

/-- The counit of an adjunction is epi if the right adjoint reflects isomorphisms and preserves
coequalizers. -/
theorem epi_counit_app {C D : Type*} [Category* C] [Category* D] [HasCoequalizers D] {F : C ⥤ D}
    {G : D ⥤ C} (adj : F ⊣ G) [G.ReflectsIsomorphisms]
    [PreservesColimitsOfShape WalkingParallelPair G] (X : D) : Epi (adj.counit.app X) := by
  have : G.Faithful := ⟨fun {_ _ f g} h => by
    have : IsIso (G.map (coequalizer.π f g)) := isIso_colimit_cocone_parallelPair_of_eq h
      (isColimitCoforkMapOfIsColimit G _ (coequalizerIsCoequalizer f g))
    have := isIso_of_reflects_iso (coequalizer.π f g) G
    rw [← cancel_mono (coequalizer.π f g), coequalizer.condition]⟩
  infer_instance

attribute [local instance] endofunctorMonoidalCategory
attribute [local instance] Canon.MarkedInterval.BoundaryAction.monoidal

variable {k : Type w} [Field k] {A : Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier]
  {S S' : Surface.{w + 1} false} [BoundarylessManifold S.corners S]
  [BoundarylessManifold S'.corners S'] {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] {h : S ≃ₜ M₀}
  {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S} {c : Surface.plane.{w + 1} false ⟶ S'}
  {hc : Surface.IsPlaneBesidePuncture e j c} {hp : Surface.IsProperAtEnd c}

/-- The category of a universal cocone is equivalent to the module category of the punctured
surface.  The equivalence is one of module categories, and it takes the distinguished object to `O`
and the loops round the puncture to the monodromy. -/
theorem exists_loopedEquivalence
    {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} {hθ : TensorCat.IsTwist θ} {M : Pr.{w, w, w + 1} k}
    [MonoidalRightAction A.carrier M.carrier] {O : M.carrier}
    {Γ : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a}
    (hread : PunctureReading h hc hp hθ M O fun a b => Γ (O ⊙ᵣ a) b)
    (hΓ : ∀ {m m' : M.carrier} (f : m ⟶ m') (a : A.carrier),
      f ⊵ᵣ a ≫ (Γ m' a).hom = (Γ m a).hom ≫ f ⊵ᵣ a) :
    letI := balancedBraided hθ
    ∀ {E : PresentableLinearCategory.{w, w, w + 1} k} [HasCoequalizers E.carrier]
      {σ : Canon.DiscCocone k A.carrier E.carrier (punctured (chartDisc h e))}
      (_ : σ.IsUniversal) (B : (chartDisc h e).punctureInterval.BoundaryAction σ)
      (L : Canon.LoopedAction B.act),
      (∀ {r : ℕ} (x : DiscEmbeddings (punctured (chartDisc h e)) r) (a : A.carrier)
        (X : Fin r → A.carrier),
        (L.loop a).hom.app (σ.value.obj x X) = (B.insertion.loopIso x a X).hom) →
      ∀ {G : E.carrier ⥤ A.carrier} (_ : B.act.flip.obj σ.distinguished ⊣ G)
        [G.ReflectsIsomorphisms] [PreservesColimitsOfShape WalkingParallelPair G],
        letI := actionOfMonoidalFunctorToEndofunctor B.act
        ∃ (Φ : E.carrier ⥤ M.carrier) (_ : Φ.OplaxRightLinear A.carrier),
          Φ.IsEquivalence ∧ IsCocontinuousLinear k Φ ∧ Nonempty (Φ.obj σ.distinguished ≅ O) ∧
          (∀ (X : E.carrier) (x : A.carrier), IsIso (δᵣ Φ X x)) ∧
          ∀ (X : E.carrier) (x : A.carrier),
            Φ.map ((L.loop x).hom.app X) ≫ δᵣ Φ X x = δᵣ Φ X x ≫ (Γ (Φ.obj X) x).hom := by
  let := balancedBraided hθ
  intro E _ σ hσ B L hL G adj _ _
  have := locallyCompactSpace_copy h hc
  obtain ⟨hbil, ν, hν, ω, T, P, R, g, hg, p, hpg, hread⟩ := hread
  obtain ⟨Φ, ω', ψ, hΦ, -, htensor, hloop⟩ :=
    exists_comparison h hc hp hσ B (fun a => (L.loop a).hom) (fun a {r} x X => hL x a X) hν hbil T
  let := actionOfMonoidalFunctorToEndofunctor B.act
  let F : E.carrier ⥤ M.carrier := Φ.functor
  let N : M.carrier := ν.distinguished
  let χ (X : E.carrier) (x : A.carrier) : F.obj (X ⊙ᵣ x) ≅ F.obj X ⊙ᵣ x := (ψ.app x).app X
  let ω₀ : F.obj σ.distinguished ≅ N := ω'
  let κ (x : A.carrier) : F.obj (σ.distinguished ⊙ᵣ x) ≅ N ⊙ᵣ x :=
    χ σ.distinguished x ≪≫ (actionRight M.carrier x).mapIso ω₀
  have hχ {X Y : E.carrier} (f : X ⟶ Y) (x : A.carrier) :
      F.map (f ⊵ᵣ x) ≫ (χ Y x).hom = (χ X x).hom ≫ F.map f ⊵ᵣ x := (ψ.hom.app x).naturality f
  have hχ' (X : E.carrier) {x y : A.carrier} (f : x ⟶ y) :
      F.map (X ⊴ᵣ f) ≫ (χ X y).hom = (χ X x).hom ≫ F.obj X ⊴ᵣ f :=
    congr_app (ψ.hom.naturality f) X
  have hκ {x y : A.carrier} (f : x ⟶ y) :
      F.map (σ.distinguished ⊴ᵣ f) ≫ (κ y).hom = (κ x).hom ≫ N ⊴ᵣ f := by
    change _ ≫ _ ≫ ω₀.hom ⊵ᵣ y = (_ ≫ ω₀.hom ⊵ᵣ x) ≫ _
    rw [reassoc_of% hχ', action_exchange, Category.assoc]
  have hO (X : E.carrier) : ∃ (a : A.carrier) (p : σ.distinguished ⊙ᵣ a ⟶ X), Epi p :=
    ⟨G.obj X, adj.counit.app X, epi_counit_app adj X⟩
  have : F.IsEquivalence := hΦ
  have (x : A.carrier) : (actionRight E.carrier x).PreservesEpimorphisms := by
    have := (B.colinear.cocontinuousLinear_left x).preservesColimits
    have := preservesSmallestColimits_of_preservesColimits (B.act.obj x)
    exact inferInstanceAs (B.act.obj x).PreservesEpimorphisms
  -- the associativity at the distinguished objects, and the twists by which it fails
  let t (x y : A.carrier) : (N ⊙ᵣ x) ⊙ᵣ y ≅ N ⊙ᵣ (x ⊗ y) := T.tensorIso (assocPath h hc hp) x y
  let τ (x y : A.carrier) : (N ⊙ᵣ x) ⊙ᵣ y ≅ (N ⊙ᵣ x) ⊙ᵣ y := (αᵣ N x y).symm ≪≫ (t x y).symm
  have hτ (x y : A.carrier) : (τ x y).hom = P x ⊵ᵣ y ≫ (N ⊙ᵣ x) ⊴ᵣ (R.app y).hom :=
    (Iso.inv_comp_eq _).2 (hread x y).1
  have hχτ (x y : A.carrier) : (χ (σ.distinguished ⊙ᵣ x) y).hom ≫ (κ x).hom ⊵ᵣ y =
      (twice κ x y).hom ≫ (τ x y).hom := by
    have h : F.map (αᵣ σ.distinguished x y).inv ≫ (κ (x ⊗ y)).hom =
        (χ _ y).hom ≫ (κ x).hom ⊵ᵣ y ≫ (t x y).hom := htensor x y
    simp only [twice, τ, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      Iso.hom_inv_id_assoc, reassoc_of% h, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨hF, hF', hδ⟩ := exists_oplaxRightLinear_of_twisted hχ hχ' hκ hO (R := fun x => R.app x)
    (fun f => R.inv.naturality f) fun x y => hτ x y ▸ hχτ x y
  refine ⟨F, hF, hΦ, ?_, ⟨ω₀ ≪≫ ω⟩, hF',
    map_loop_comp_δᵣ hO hδ (L := fun X x => (L.loop x).hom.app X)
      (fun f x => (L.loop x).hom.naturality f) (Γ := fun m x => (Γ m x).hom) hΓ fun x y => ?_⟩
  · exact ⟨Φ.additive, Φ.linear, Φ.preservesColimits⟩
  · let l : (N ⊙ᵣ x) ⊙ᵣ y ≅ (N ⊙ᵣ x) ⊙ᵣ y :=
      T.doubleValue x y ≪≫ ν.value.transport p _ ≪≫ (T.doubleValue x y).symm
    have h₁ : F.map ((L.loop y).hom.app (σ.distinguished ⊙ᵣ x)) ≫ (χ _ y).hom ≫ (κ x).hom ⊵ᵣ y =
        ((χ _ y).hom ≫ (κ x).hom ⊵ᵣ y) ≫ l.hom := hloop g hg p hpg x y
    have h₂ : (τ x y).hom ≫ l.hom = (Γ (N ⊙ᵣ x) y).hom ≫ (τ x y).hom := by
      let ω₁ : N ≅ O := ω
      have h : (τ x y).hom ≫ l.hom = ((ω₁.hom ⊵ᵣ x) ⊵ᵣ y ≫ (Γ (O ⊙ᵣ x) y).hom ≫
          (ω₁.inv ⊵ᵣ x) ⊵ᵣ y) ≫ (τ x y).hom := hτ x y ▸ (hread x y).2
      rw [h, ← hΓ, ← comp_actionHomLeft_assoc, hom_inv_actionHomLeft, id_actionHomLeft,
        Category.id_comp]
    rw [← cancel_mono (τ x y).hom, Category.assoc, ← hχτ, h₁, hχτ, Category.assoc, h₂,
      Category.assoc]

end Supplements

end
