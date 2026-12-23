import Canon.Lemmas.MainEquivalence.Reducible.FormTelescopes
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.FunctionImages

/-!
# Direct images of exterior products as telescopes, with forms

Let `V` be a prestack over the local systems of a product of two prestacks such that the functions
on `V` are a telescope of values at `x` of exterior products.  Direct images from `V` to the local
systems of the first factor are telescopes, too.  If a smaller prestack `U` maps to `V` and the
functions restrict to products of forms on `U`, then the maps from the terms of the telescopes to
direct images from `U` are contractions with these forms.

## Main results

* `MainEquivalence.exists_telescope_forms`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  MonoidalCategory Pretriangulated Functor.LaxMonoidal Functor.OplaxMonoidal
  Triangulated.CompactThick
open LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor SatakeTheory.Tori

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  (x : point k ⟶ schemeDeRham X) {BG BL V U : Prestack k}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours commShiftRightColours
  isTriangulatedRightColours commShiftPullback isTriangulated_pullbackColourMap
  preservesCoproducts_tensorRight

/-- **Direct images of exterior products as telescopes.**  The maps from the terms to direct images
from `U` are contractions with forms. -/
theorem exists_telescope_forms {i : V ⟶ localSystems X (prod BG BL)} (hi : HasPerfectFibres i)
    {𝓡 𝓜 : ColoursQCoh hm (localSystems X (prod BG BL))}
    {γ : (pullbackColourMap hm i).obj 𝓡 ⟶ 𝟙_ _}
    (hγ : ∀ N, Function.Bijective fun φ : N ⟶ 𝓡 => (pullbackColourMap hm i).map φ ≫ γ)
    -- the telescope of the functions
    {χ : ℕ → ColoursQCoh hm BL} (p : ∀ n, χ 1 ⊗ χ n ≅ χ (n + 1)) (e : 𝟙_ _ ≅ χ 0)
    {𝒱 : ℕ → ColoursQCoh hm BG} (π : ∀ n, 𝒱 1 ⊗ 𝒱 n ⟶ 𝒱 (n + 1))
    (u : 𝓜 ⟶ 𝓜 ⊗ (pullbackColourMap hm (evaluationAt x (prod BG BL))).obj
      ((pullbackColourMap hm (prod.snd BG BL)).obj (χ 1) ⊗
        (pullbackColourMap hm (prod.fst BG BL)).obj (𝒱 1)))
    {a : _ ⟶ 𝓡} {b : 𝓡 ⟶ _}
    (h𝓡 : let E := pullbackColourMap hm (evaluationAt x (prod BG BL))
      let F := pullbackColourMap hm (prod.fst BG BL)
      let G := pullbackColourMap hm (prod.snd BG BL)
      Triangle.mk (telescopeMap.{u} (fun n => 𝓜 ⊗ E.obj (G.obj (χ n) ⊗ F.obj (𝒱 n))) fun n =>
        u ▷ _ ≫ (α_ _ _ _).hom ≫ 𝓜 ◁ (μ E _ _ ≫ E.map (exteriorMul G F (p n).hom (π n)))) a b ∈
          distTriang (ColoursQCoh hm (localSystems X (prod BG BL))))
    -- direct images
    {P : ColoursQCoh hm (localSystems X (prod BG BL)) ⥤ ColoursQCoh hm (localSystems X BG)}
    (aP : pullbackColourMap hm (localSystemsMap X (prod.fst BG BL)) ⊣ P)
    (hP : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) P)
    [∀ M N, IsIso (aP.projectionMapRight M N)]
    {q : V ⟶ localSystems X BG} (hq : i ≫ localSystemsMap X (prod.fst BG BL) = q)
    {r : V ⟶ localSystems X BL} (hr : i ≫ localSystemsMap X (prod.snd BG BL) = r)
    {Q : ColoursQCoh hm V ⥤ ColoursQCoh hm (localSystems X BG)} (aQ : pullbackColourMap hm q ⊣ Q)
    -- the second inverse image
    {s : U ⟶ V} {q' : U ⟶ localSystems X BG} (hq' : s ≫ q = q') {r' : U ⟶ localSystems X BL}
    (hr' : s ≫ r = r') {R : ColoursQCoh hm U ⥤ ColoursQCoh hm (localSystems X BG)}
    (aR : pullbackColourMap hm q' ⊣ R)
    {ψ : (pullbackColourMap hm i ⋙ pullbackColourMap hm s).obj 𝓜 ⟶ 𝟙_ _}
    {f : ∀ n, (pullbackColourMap hm r').obj
        ((pullbackColourMap hm (evaluationAt x BL)).obj (χ n)) ⊗ (pullbackColourMap hm q').obj
          ((pullbackColourMap hm (evaluationAt x BG)).obj (𝒱 n)) ⟶ 𝟙_ _}
    (hf : ∀ n : ℕ, (pullbackColourMap hm s).map ((pullbackColourMap hm i).map (Sigma.ι
        (fun n : ULift.{u} ℕ => 𝓜 ⊗ (pullbackColourMap hm (evaluationAt x (prod BG BL))).obj
          ((pullbackColourMap hm (prod.snd BG BL)).obj (χ n.down) ⊗
            (pullbackColourMap hm (prod.fst BG BL)).obj (𝒱 n.down))) ⟨n⟩ ≫ a) ≫ γ) ≫
              Functor.OplaxMonoidal.η (pullbackColourMap hm s) =
      unitMap (pullbackColourMap hm i ⋙ pullbackColourMap hm s) ψ _ ≫
        (pullbackColourMap hm i ⋙ pullbackColourMap hm s).map
          (exteriorIso (evaluationIso x (prod.fst BG BL)) (evaluationIso x (prod.snd BG BL)) (χ n)
            (𝒱 n)).hom ≫
        (boxIso
          (compositeIso (pullbackColourMapOfEq hm hr).symm (pullbackColourMapOfEq hm hr').symm)
          (compositeIso (pullbackColourMapOfEq hm hq).symm (pullbackColourMapOfEq hm hq').symm)
            _ _).hom ≫ f n)
    {K : ℕ → ColoursQCoh hm (localSystems X BL)}
    (c : ∀ n, (pullbackColourMap hm (evaluationAt x BL)).obj (χ 1) ⊗ K n ≅ K (n + 1))
    (Y : ColoursQCoh hm (localSystems X BG)) :
    let v := pullbackColourMap hm (evaluationAt x BG)
    let G := pullbackColourMap hm (localSystemsMap X (prod.snd BG BL))
    let κ := (pullbackColourMapOfEq hm hq').symm
    let ρ := (pullbackColourMapOfEq hm hr').symm
    ∃ (y : _ ⟶ Q.obj ((pullbackColourMap hm r).obj (K 0) ⊗ (pullbackColourMap hm q).obj Y)) (b : _),
      Triangle.mk (telescopeMap.{u} (fun n => P.obj (𝓜 ⊗ G.obj (K n)) ⊗ v.obj (𝒱 n) ⊗ Y) fun n =>
        imageStep G (u ≫ 𝓜 ◁ (exteriorIso (evaluationIso x (prod.fst BG BL))
          (evaluationIso x (prod.snd BG BL)) (χ 1) (𝒱 1)).hom) (c n).hom aP ▷ (v.obj (𝒱 n) ⊗ Y) ≫
            (α_ _ _ _).hom ≫ _ ◁ ((α_ _ _ _).inv ≫ (μ v _ _ ≫ v.map (π n)) ▷ Y)) y b ∈
              distTriang (ColoursQCoh hm (localSystems X BG)) ∧
      ∀ {N : ColoursQCoh hm U}
        (φ : (pullbackColourMap hm r').obj (K 0) ⊗ (pullbackColourMap hm q').obj Y ⟶ N) (n : ℕ),
        Sigma.ι (fun n : ULift.{u} ℕ => P.obj (𝓜 ⊗ G.obj (K n.down)) ⊗ v.obj (𝒱 n.down) ⊗ Y) ⟨n⟩ ≫
            y ≫ directImageArrow κ aQ aR ((boxIso ρ κ (K 0) Y).hom ≫ φ) =
          aR.homEquiv _ _ (δ (pullbackColourMap hm q') _ _ ≫ (imageCounit ψ aP
            (compositeIso (pullbackColourMapOfEq hm hq).symm κ)
              (compositeIso (pullbackColourMapOfEq hm hr).symm ρ)).app (K n) ▷ _ ≫
            contraction (pullbackColourMap hm r') (pullbackColourMap hm q')
              (chainIso (pullbackColourMap hm (evaluationAt x BL)) p e c n).hom (f n) Y ≫ φ) := by
  intro v G κ ρ
  let := aP.rightAdjointCommShift ℤ
  have := aP.commShift_of_leftAdjoint ℤ
  have : P.IsTriangulated := aP.isTriangulated_rightAdjoint
  have : IsIso (directImageArrow (pullbackColourMapOfEq hm hq).symm aP aQ
      (unitMap (pullbackColourMap hm i) γ
        ((pullbackColourMap hm (localSystemsMap X (prod.snd BG BL))).obj (K 0) ⊗
          (pullbackColourMap hm (localSystemsMap X (prod.fst BG BL))).obj Y))) :=
    isIso_directImageArrow (pullbackColourMapOfEq hm hq).symm aP aQ (bijective_functionsMap hi hγ _)
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) (tensorRight
      ((pullbackColourMap hm (localSystemsMap X (prod.snd BG BL))).obj (K 0) ⊗
        (pullbackColourMap hm (localSystemsMap X (prod.fst BG BL))).obj Y) ⋙ P) :=
    comp_preservesColimitsOfShape _ _
  have {Y Z W : Prestack k} {f : Y ⟶ Z} {g : Z ⟶ W} {h : Y ⟶ W} (e : f ≫ g = h) :
      NatTrans.IsMonoidal (pullbackColourMapOfEq hm e).symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (pullbackColourMapOfEq hm e).inv)
  exact exists_telescope_of_forms (evaluationIso x (prod.fst BG BL))
    (evaluationIso x (prod.snd BG BL)) aP aR (pullbackColourMapOfEq hm hr).symm
    (pullbackColourMapOfEq hm hr').symm (pullbackColourMapOfEq hm hq).symm
    (pullbackColourMapOfEq hm hq').symm aQ p e π u h𝓡 hf c Y

end MainEquivalence
