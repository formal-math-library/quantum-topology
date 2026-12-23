import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.ActionMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LabelArrows

/-!
# Couniversal arrows near the entries of tuples from actions

Colours given by sheaves over tuples of points act on modules, which are sheaves over the Ran space.
If the actions are universal, and couniversal after further labels are added, then they are
couniversal arrows of sheaves near the entries of tuples: these do not depend on the order of the
entries and are natural in the sheaf.

See more: Beilinson–Drinfeld, *Chiral algebras*, Section 3.4.

## Main results

* `SatakeTheory.CoarseFunctor.exists_tupleArrows_of_actions`: the couniversal arrows.
-/

universe w v₁ v₂ u₁ u₂ u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory DerivedGeometry InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne TensorPullback
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory

open NewLabels

section

variable {𝒟 : Type*} [Category* 𝒟]
  {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {Y : (NewLabels.{w} 0)ᵒᵖ ⥤ S} {first : union.op ⋙ Y ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y}
  {second : union.op ⋙ Y ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y} {O : S}
  {z : ∀ J, Y.obj (op J) ⟶ O} {N : 𝒟 ⥤ 𝒜 O}

/-- Arrows over pairs with a map of sheaves. -/
private theorem PairArrows.isMap {Q : NewLabels.{w} 0} {C C' : 𝒜 (Y.obj (op Q))} {R R' : 𝒟 ⥤ 𝒟}
    (θ : PairArrows F first second z N C R) (θ' : PairArrows F first second z N C' R')
    {f : C ⟶ C'} {G : 𝒟} {ρ : R'.obj G ⟶ R.obj G}
    (h : ∀ J, _ ◁ (F.map (first.app (op (J, Q)))).map ((F.map (z J)).map (N.map ρ)) ≫ θ.arrow J G =
      (F.map (second.app (op (J, Q)))).map f ▷ _ ≫ θ'.arrow J G) : θ.IsMap θ' f ρ :=
  h

end

namespace CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒟 𝒬 𝒳 𝒴 : Type*} [Category* 𝒟] [Category* 𝒬] [Category* 𝒳] [Category* 𝒴]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {B : 𝒳 ⥤ 𝒴} {D : 𝒟 ⥤ 𝒴}
  {V : SheafEvaluation P P' B D} {c : 𝒴 ⥤ 𝒳} (hc : IsColouring P P' c)
  (hB : KeepsLifts P P' PlainOperator.besideModule B) (β : B ⋙ c ≅ 𝟭 𝒳)
  (hβ : ∀ K, P.IsHomLift (𝟙 (P.obj K)) (β.hom.app K)) (hP : SplitsColours P)
  (K : SheafColours P (colourPullbacks hm) (labelledSpreads X W) (firstLabels X W)
    (secondLabels X W)) {N : 𝒟 ⥤ ColoursQCoh hm (ranSpread X W)}
  (ν : ∀ G J, V.sheaf.obj (G, J) ≅ (K.colour J).obj (((colourPullbacks hm).map
    (spreadRange X W (Labels.{u} J.card))).obj (N.obj G)))
  (hν : ∀ G J, P.IsHomLift (𝟙 (NewLabels.colour.obj J)) (ν G J).hom)
  (hν' : ∀ {G G' J J'} (g : G ⟶ G') (t : J ⟶ J'),
    V.sheaf.map ((g, t) : (G, J) ⟶ (G', J')) ≫ (ν G' J').hom =
      (ν G J).hom ≫ (K.restrict t).app _ ≫ (K.colour J').map
        (((colourPullbacks hm).comp (labelledSpreads_map_comp_spreadRange X W t)).hom.app
          (N.obj G) ≫ ((colourPullbacks hm).map _).map (N.map g)))
  {m : ℕ} (σ : 𝒬 ⥤ ColoursQCoh hm (spreadPrestack X W (Labels.{u} m))) {R : 𝒬 → 𝒟 ⥤ 𝒟}
  (A : ∀ C F, ActionArrow V c ⟨m, Fin.elim0⟩ ((K.colour ⟨m, Fin.elim0⟩).obj (σ.obj C))
    ((R C).obj F) F)
  (hA : ∀ C F, (A C F).IsUniversal) (hA' : ∀ C F, (A C F).IsCouniversal)
  (hR : ∀ C {F F'} (h : F ⟶ F'), (A C F).IsMap (A C F') (𝟙 _) (𝟙 _) ((R C).map h) h)
  (ρ : ∀ {C C'} (_ : C ⟶ C') F, (R C').obj F ⟶ (R C).obj F)
  (hρ : ∀ {C C'} (f : C ⟶ C') F, ∃ A₀ : ActionArrow V c ⟨m, Fin.elim0⟩
    ((K.colour ⟨m, Fin.elim0⟩).obj (σ.obj C)) ((R C').obj F) F,
      A₀.IsMap (A C' F) (𝟙 _) ((K.colour _).map (σ.map f)) (𝟙 _) (𝟙 F) ∧
        A₀.IsMap (A C F) (𝟙 _) (𝟙 _) (ρ f F) (𝟙 F))

include hc hB β hβ hP hν hν' hA hA' hR hρ in
/-- **Couniversal arrows near the entries of tuples** from universal actions of colours. -/
theorem exists_tupleArrows_of_actions {κ : Type*} (J : κ → Type u) [∀ i, Finite (J i)]
    [∀ i, Nonempty (J i)] :
    ∃ θ : ∀ C, TupleArrows hm W J (N ⋙ (colourPullbacks hm).map (allSpreadIso X W).hom)
        (((colourPullbacks hm).map (tuplesSpreadIso X W (Labels.{u} m)).hom).obj (σ.obj C)) (R C),
      (∀ C, (θ C).IsSymmetric) ∧
      (∀ {C C'} (s : Equiv.Perm (Labels.{u} m)) f F,
        ∃ ρ, (θ C).IsCompatibleWith (θ C') s (F := F) f ρ) ∧
      ∀ {C C'} (f : C ⟶ C') (i : κ) (F : 𝒟),
        _ ◁ ((colourPullbacks hm).map _).map (((colourPullbacks hm).map _).map
            (((colourPullbacks hm).map _).map (N.map (ρ f F)))) ≫ (θ C).arrow i F =
          ((colourPullbacks hm).map _).map (((colourPullbacks hm).map _).map (σ.map f)) ▷ _ ≫
            (θ C').arrow i F := by
  let E (C) : ActionFamily V c ⟨m, Fin.elim0⟩ ((K.colour ⟨m, Fin.elim0⟩).obj (σ.obj C)) (R C) :=
    ⟨A C, hA' C, hR C⟩
  obtain ⟨θ, hθ₁, hθ₂, hθ₃⟩ := exists_couniversalArrows V hc hB β hβ hP K
    (labelledSpreads_map_comp_spreadRange X W) ν hν hν'
  obtain ⟨F, hF₁, hF₂, hF₃⟩ := exists_tupleArrows_of_labelArrows (W := W) (m := m) (N := N) J
  refine ⟨fun C => F (θ (E C)), fun C => hF₁ _ fun t _ => hθ₁ (E C) t, ?_, ?_⟩
  · intro C C' s f G
    obtain ⟨t, ht, f₀, hf₀⟩ := hF₂ s f
    obtain ⟨φ, A₀, ρ, h₁, h₂, h₃⟩ := K.exists_isMap hc (hA C G) (A C' G) t f₀
    exact ⟨ρ, hf₀ _ _ _ (hθ₃ (E C) (E C') t f₀ ρ A₀ φ h₁ h₂ h₃)⟩
  · intro C C' f i G
    obtain ⟨A₀, h₁, h₂⟩ := hρ f G
    exact hF₃ (σ.map f) (θ (E C)) (θ (E C')) _
      (PairArrows.isMap _ _ (hθ₂ (E C) (E C') _ _ A₀ h₁ h₂)) i

end CoarseFunctor

end SatakeTheory

end
