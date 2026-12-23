import Canon.Lemmas.InfinityCat.Proofs.GeneratedTransformations
import Canon.Lemmas.SatakeTheory.Tori.Mates.PairMates
import Canon.Lemmas.SatakeTheory.Tori.Mates.TwistedWords

/-!
# Words that keep couniversal arrows to generated modules

An arrow `F U ⟶ n` is couniversal if every arrow from an image to `n` factors through it in one way.
Let the values of colours be compared with the universal colours of modules.  The modules to which a
word keeps couniversal arrows, up to arrows that a functor with colimits inverts, are closed under
the colimits that the word and the universal colours preserve.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main definitions and results

* `SatakeTheory.KeepsCouniversal`: words that keep couniversal arrows to an object.
* `SatakeTheory.ColourEmbedding.keepsCouniversal_of_generators`
-/

universe w

open CategoryTheory Functor SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  Limits InfinityCat LanglandsStatement LanglandsTheory SegalAction
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)
open InfinityCat.MapEdge (component isInvertibleTransformation_iff)

noncomputable section

namespace SatakeTheory

section

variable {𝒟 𝒜 𝒳 𝒩 𝒢 : Type*} [Category* 𝒟] [Category* 𝒜] [Category* 𝒳] [Category* 𝒩] [Category* 𝒢]
  {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {r' : 𝒩 ⥤ 𝒜} {o : 𝒟} {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop}
  (F : LinearHom q r r') (hr : IsTensored q r o T) (hr' : IsTensored q r' o T)
  (t : 𝒢 ⥤ (r ⋙ q).Fiber o) (W : Word q o T)

/-- A word keeps the couniversal arrows from images to an object, among the arrows out of the images
of some objects. -/
def KeepsCouniversal (n : (r' ⋙ q).Fiber o) : Prop :=
  ∀ ⦃U⦄ ⦃e : F.fibreFunctor.obj U ⟶ n⦄,
    (∀ V, Function.Bijective fun d : V ⟶ U => F.fibreFunctor.map d ≫ e) → ∀ G,
      Function.Bijective fun d : t.obj G ⟶ hr.valueFiber W U =>
        F.fibreFunctor.map d ≫ actHom F hr hr' W e

variable {F hr hr' t W}

/-- This depends on the isomorphism class of the object. -/
theorem KeepsCouniversal.of_iso {n n' : (r' ⋙ q).Fiber o} (h : KeepsCouniversal F hr hr' t W n)
    (i : n ≅ n') : KeepsCouniversal F hr hr' t W n' := by
  intro U e he G
  have he' (V) : Function.Bijective fun d : V ⟶ U => F.fibreFunctor.map d ≫ e ≫ i.inv :=
    (congrArg Function.Bijective (funext fun d => Category.assoc _ _ _)).mp
      (i.symm.homToEquiv.bijective.comp (he V))
  exact bijective_actHom_of_couniversal F hr hr' he' he i (h he' G)

end

namespace ColourEmbedding

open LabelledOperator

variable {E R : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}
  {col : E ⟶ R} (Y : ColourEmbedding q r col) (hq : IsCoCartesianFibration q)
  (hr : IsCoCartesianFibration r) (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)

/-- **Words that keep couniversal arrows to generators.** -/
theorem keepsCouniversal_of_generators {m : ℕ}
    (hten : IsTensored (indexFunctor (relabelledProj r)) (mapHo Y.keptMap)
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
    (hten' : IsTensored (indexFunctor (relabelledProj r)) (mapHo (moduleColours hcol))
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
    {P₀ : FactorisationOperad.{w}} (ht : ForgetsColours m (labelled P₀ m).toModuleAlone)
    {s : labelled P₀ m ⟶ labelled ⟨FinPtd.of 0, Fin.elim0⟩ m} {C N : SSet.{w}} [Quasicategory N]
    {P : C ⟶ fibre (relabelledProj r) (nerveEquiv.symm (labelled P₀ m))}
    {M : N ⟶ fibre (pullback.snd q (nerveMap relabel))
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
    {a : C ⊗ N ⟶ fibre (pullback.snd q (nerveMap relabel)) (nerveEquiv.symm (labelled P₀ m))}
    (ha : AreNaturallyEquivalent (a ≫ fibreMap (moduleColours hcol) (moduleColours_comp hcol) _)
      (fst _ _ ≫ P))
    (haM : Carries (pullback.snd q (nerveMap relabel)) (labelled P₀ m).toModuleAlone a
      (snd _ _ ≫ M))
    {b : C ⊗ N ⟶ fibre (pullback.snd q (nerveMap relabel)) (nerveEquiv.symm _)}
    (hb : Carries (pullback.snd q (nerveMap relabel)) s a b)
    {c : C ⊗ N ⟶ fibre (pullback.snd r (nerveMap colours)) (nerveEquiv.symm _)}
    (hc : Carries (pullback.snd r (nerveMap colours)) s (a ≫ fibreMap Y.adjoint Y.isOver.2.1 _) c)
    -- the test objects
    {Z : SSet.{w}} [Quasicategory Z] {G : (fibre (pullback.snd r (nerveMap colours))
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)) : SSet.{w}) ⟶ Z} {𝒢 : Type*}
    [Category* 𝒢] {τ : 𝒢 ⥤ (mapHo Y.keptMap ⋙ indexFunctor (relabelledProj r)).Fiber
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)}
    (hτ : ∀ {x y : ((truncation 2).obj (fibre (pullback.snd r (nerveMap colours))
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)) : SSet.{w})).HomotopyCategory}
      (f : x ⟶ y), IsColocal τ ((hoFibre Y.keptMap_comp _).map f) ↔ IsIso ((mapHo G).map f))
    -- the generators
    {𝒲 : SSet.{w} → Prop} {S : Set (N _⦋0⦌)} (hS : GeneratesUnderColimits 𝒲 S) (V : C _⦋0⦌)
    (h₀ : ∀ J, 𝒲 J → InfinityCat.PreservesColimitsOfShape J (lift (SSet.const V) (𝟙 N) ≫ c ≫ G))
    (h₁ : ∀ J, 𝒲 J → InfinityCat.PreservesColimitsOfShape J
      (lift (SSet.const V) (𝟙 N) ≫ (b ≫ fibreMap Y.adjoint Y.isOver.2.1 _) ≫ G)) :
    let F := Y.orbitHom hq hr hcol
    let W := ((mapHo P ⋙ fibreToFiber _ _) ⋙ fibreWord s ht).obj (HomotopyCategory.mk V)
    let n (x : N _⦋0⦌) :=
      (hoFibre (moduleColours_comp hcol) _).obj (HomotopyCategory.mk (M.app _ x))
    (∀ x ∈ S, KeepsCouniversal F hten hten' τ W (n x)) →
      ∀ x, KeepsCouniversal F hten hten' τ W (n x) := by
  intro F W n h x
  obtain ⟨θ, θ₀, θ₁, hθ⟩ := Y.exists_pairMate hq hr hcol hten hten' ht ha haM hb hc
  let g : N ⊗ Δ[1] ⟶ Z := lift (SSet.const V) (𝟙 N) ▷ Δ[1] ≫ θ ≫ G
  have hc (x) := bijective_counitHom (F := F) Y.adjunction.homotopyCategoryAdjunction
    (Y.isHomLift_adjoint hcol) (Y.isHomLift_counit hcol) (n x)
  have key (x : N _⦋0⦌) : IsInvertibleEdge (component g rfl rfl x) ↔
      KeepsCouniversal F hten hten' τ W (n x) := by
    have e : ((component θ θ₀ θ₁ (V, x)).map G).edge = (component g rfl rfl x).edge := by
      refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
      have hx : (lift (SSet.const V) (𝟙 N)).app _ x = (V, x) :=
        Prod.ext (SSet.const_app_vertex V x) rfl
      rw [← Category.assoc (lift _ _) _ (θ ≫ G), lift_whiskerRight, const_comp, hx, Category.assoc]
    have h₁ : IsInvertibleEdge (component g rfl rfl x) ↔
        IsInvertibleEdge ((component θ θ₀ θ₁ (V, x)).map G) :=
      ⟨isInvertibleEdge_of_edge_eq e.symm, isInvertibleEdge_of_edge_eq e⟩
    have h₂ := (hτ (HomotopyCategory.homMk (component θ θ₀ θ₁ (V, x)).toTruncated)).symm.trans
      (forall_congr' fun U' => (hθ (V, x)).2 (τ.obj U'))
    rw [h₁, isInvertibleEdge_iff_isIso_class]
    exact h₂.trans ⟨fun h U e he U' => bijective_actHom_of_couniversal F hten hten' (hc x) he
      (Iso.refl _) (h U'), fun h => h (hc x)⟩
  refine (key x).1 ((isInvertibleEdge_iff_isIso_class _).2 ((isInvertibleTransformation_iff g rfl
    rfl).1 (hS.isInvertibleTransformation g (fun J hJ => ?_) (fun J hJ => ?_) fun y hy =>
      (key y).2 (h y hy)) x))
  · have e : ι₀ ≫ g = lift (SSet.const V) (𝟙 N) ≫ c ≫ G := by
      rw [← θ₀, Category.assoc]
      exact ι₀_comp_assoc _ _
    exact e ▸ h₀ J hJ
  · have e : ι₁ ≫ g = lift (SSet.const V) (𝟙 N) ≫ (b ≫ fibreMap Y.adjoint Y.isOver.2.1 _) ≫ G := by
      rw [← θ₁, Category.assoc]
      exact ι₁_comp_assoc _ _
    exact e ▸ h₁ J hJ

end ColourEmbedding

end SatakeTheory
