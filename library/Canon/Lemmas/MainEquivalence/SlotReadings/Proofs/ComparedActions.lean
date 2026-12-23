import Canon.Lemmas.MainEquivalence.Reducible.CouniversalSpans
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.CrystalActions

/-!
# Actions of crystals on two modules

Let a functor take modules with colours to sheaves on spaces with points, and keep the colours of
crystals on tuples of points of the curve.  A map of modules sends the actions of a crystal on one
module to those on the other one.

## Main results

* `SatakeTheory.MainEquivalence.CrystalFunctor.bijective_comp`: this is bijective if it is so for the
  sheaves.
* `SatakeTheory.MainEquivalence.CrystalFunctor.bijective_value_comp`: actions on couniversal modules.
-/

universe u

open CategoryTheory MonoidalCategory SSet DerivedGeometry InfinityCat LanglandsStatement
  AlgebraicGeometry InfinityCat.Operators LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack (pullbackColourMap)
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence.CrystalFunctor

section

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {𝒴 : Type*} [Category* 𝒴] {P₀ : 𝒴 ⥤ PlainOperator.{u + 1}} {E₀ : SSet.{u + 1}}
  {p₀ : E₀ ⟶ nerve FactorisationOperad.{u + 1}} {g₀ : tupleFamily X ⟶ E₀}
  {hg₀ : g₀ ≫ p₀ = tupleFamily.proj X} {c₀ : 𝒴 ⥤ hoFunctor.obj E₀}
  {𝒴₁ : Type*} [Category* 𝒴₁] {P : 𝒴₁ ⥤ HeckeActionOperad.{u + 1}} {E : SSet.{u + 1}}
  {p : E ⟶ nerve FactorisationOperad.{u + 1}} {g : tupleFamily X ⟶ E}
  {hg : g ≫ p = tupleFamily.proj X} {c : 𝒴₁ ⥤ hoFunctor.obj E} {F : 𝒴 ⥤ 𝒴₁}
  {G : PointedSpaces X} {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)]
  {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)] {I : ∀ n, ℳ n ⥤ sheafColours (G.space n)}
  {T : BundleRead G P Z I} {hc : KeepsLifts P (indexFunctor p) HeckeActionOperad.algebraPart c}
  (K : CrystalOps T hg hm hc) (Φ : CrystalFunctor P₀ hg₀ c₀ P hg c F hm) {n s : ℕ}
  {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))} {v : 𝒴} (x : CrystalPair P₀ hg₀ c₀ A s v)
  {M : ℳ s} {i : F.obj v ≅ (T.module s).obj M}
  (hi : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} s)) i.hom) {l : Fin s → Fin (n + 1)}
  {N N' : 𝒴} {L L' : ℳ (n + 1)} {j : F.obj N ≅ (T.module (n + 1)).obj L}
  (hj : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j.hom)
  {j' : F.obj N' ≅ (T.module (n + 1)).obj L'}
  (hj' : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j'.hom)

/-- **Actions of a crystal on two modules** correspond if the maps of sheaves do. -/
theorem bijective_comp {b : N ⟶ N'}
    (hb : P₀.IsHomLift (𝟙 (PlainOperator.moduleObject.{u + 1} (n + 1))) b) {κ : L ⟶ L'}
    (hκ : j.hom ≫ (T.module (n + 1)).map κ = F.map b ≫ j'.hom) {O : sheafColours (G.space (n + 1))}
    {e : O ⟶ (G.pullSheaves l).obj ((I s).obj M)}
    (h₁ : Function.Bijective fun h : {h : x.object ⟶ N // P₀.IsHomLift (actingCrystal n l) h} =>
      _ ◁ e ≫ Φ.value K x hi h.2 hj)
    (h₂ : Function.Bijective fun h : {h : x.object ⟶ N' // P₀.IsHomLift (actingCrystal n l) h} =>
      _ ◁ e ≫ Φ.value K x hi h.2 hj')
    (h : Function.Bijective fun r : (pullbackColourMap hm (G.tuple (n + 1))).obj A ⊗ O ⟶
      (I (n + 1)).obj L => r ≫ (I (n + 1)).map κ) :
    Function.Bijective fun h : {h : x.object ⟶ N // P₀.IsHomLift (actingCrystal n l) h} =>
      (⟨h.1 ≫ b, h.2.comp_right_id hb⟩ :
        {h : x.object ⟶ N' // P₀.IsHomLift (actingCrystal n l) h}) := by
  refine (Function.Bijective.of_comp_iff' h₂ _).1 ?_
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp (h.comp h₁)
  exact (Category.assoc _ _ _).trans (congrArg (_ ◁ e ≫ ·)
    (Φ.value_comp K x hi f.2 hj hj' hκ (f.2.comp_right_id hb) rfl).symm)

end

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {𝒴 𝒵 𝒴₁ : Type*} [Category* 𝒴] [Category* 𝒵] [Category* 𝒴₁] {P₀ : 𝒴 ⥤ PlainOperator.{u + 1}}
  {E₀ : SSet.{u + 1}} {p₀ : E₀ ⟶ nerve FactorisationOperad.{u + 1}} {g₀ : tupleFamily X ⟶ E₀}
  {hg₀ : g₀ ≫ p₀ = tupleFamily.proj X} {c₀ : 𝒴 ⥤ hoFunctor.obj E₀}
  {P : 𝒴₁ ⥤ HeckeActionOperad.{u + 1}} {E : SSet.{u + 1}}
  {p : E ⟶ nerve FactorisationOperad.{u + 1}} {g : tupleFamily X ⟶ E}
  {hg : g ≫ p = tupleFamily.proj X} {c : 𝒴₁ ⥤ hoFunctor.obj E} {S : 𝒴 ⥤ 𝒵} {F : 𝒵 ⥤ 𝒴₁}
  {G : PointedSpaces X} {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)]
  {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)] {I : ∀ n, ℳ n ⥤ sheafColours (G.space n)}
  {T : BundleRead G P Z I} {hc : KeepsLifts P (indexFunctor p) HeckeActionOperad.algebraPart c}
  (K : CrystalOps T hg hm hc) (Φ : CrystalFunctor P₀ hg₀ c₀ P hg c (S ⋙ F) hm) {n s : ℕ}
  {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))} {v : 𝒴} (x : CrystalPair P₀ hg₀ c₀ A s v)
  {M : ℳ s} {i : (S ⋙ F).obj v ≅ (T.module s).obj M}
  (hi : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} s)) i.hom) {l : Fin s → Fin (n + 1)}
  {N : 𝒴} {N' : 𝒵} {L L' : ℳ (n + 1)} {j : (S ⋙ F).obj N ≅ (T.module (n + 1)).obj L}
  (hj : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j.hom)
  {j' : F.obj N' ≅ (T.module (n + 1)).obj L'}
  (hj' : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j'.hom)

include hj' in
/-- **Actions on couniversal modules** are the maps of sheaves. -/
theorem bijective_value_comp (hI : IsColouring (indexFunctor p₀) P₀ c₀)
    {P₁ : 𝒵 ⥤ PlainOperator.{u + 1}} (hS : KeepsLifts P₀ P₁ (𝟭 _) S)
    (hF : IsPullbackFunctor F P₁ PlainOperator.toHecke P) {θ : S.obj N ⟶ N'}
    (hθ : P₁.IsHomLift (𝟙 (PlainOperator.moduleObject (n + 1))) θ)
    (h : IsCouniversalOver P₀ P₁ S (PlainOperator.moduleObject (n + 1)) θ) {κ : L ⟶ L'}
    (hκ : j.hom ≫ (T.module (n + 1)).map κ = F.map θ ≫ j'.hom) :
    Function.Bijective fun f : {f : x.object ⟶ N // P₀.IsHomLift (actingCrystal n l) f} =>
      Φ.value K x hi f.2 hj ≫ (I (n + 1)).map κ := by
  have hx := @IsHomLift.domain_eq _ _ _ _ P₀ _ _ _ _ _ _
    x.isStronglyCocartesian_module.toIsHomLift
  have hN' := @IsHomLift.codomain_eq _ _ _ _ P₁ _ _ _ _ _ _ hθ
  have hj'' := IsHomLift.lift_id_inv P (HeckeActionOperad.moduleObject.{u + 1} (n + 1)) j'
  obtain ⟨Z, z, hz⟩ := hI.exists_lift (actingCrystal n l) hx
  have hz' := hS.isStronglyCocartesian hz
  have lift {f : x.object ⟶ N} (hf : P₀.IsHomLift (actingCrystal n l) f) :
      P₁.IsHomLift (actingCrystal n l) (S.map f ≫ θ) := (hS.isHomLift hf).comp_right_id hθ
  have lift' {f : S.obj x.object ⟶ N'} (hf : P₁.IsHomLift (actingCrystal n l) f) :
      P.IsHomLift (PlainOperator.toHecke.map (actingCrystal.{u} n l)) (F.map f ≫ j'.hom) :=
    (hF.isHomLift_map _ _ hf).comp_right_id hj'
  have key {f : x.object ⟶ N} (hf : P₀.IsHomLift (actingCrystal n l) f) :
      Φ.value K x hi hf hj ≫ (I (n + 1)).map κ = (Φ.pair K x hi l).value (lift' (lift hf)) := by
    have e : (F.map (S.map f) ≫ j.hom) ≫ (T.module (n + 1)).map κ =
        F.map (S.map f ≫ θ) ≫ j'.hom := by
      rw [Category.assoc, hκ, F.map_comp, Category.assoc]
    have h' := (Φ.pair K x hi l).value_comp (Φ.isHomLift_action x hf hj) κ
      (e ▸ lift' (lift hf))
    refine h'.symm.trans ?_
    congr 1
  have hZ := @IsHomLift.codomain_eq _ _ _ _ P₀ _ _ _ _ _ _ hz.toIsHomLift
  refine ⟨fun ⟨f, hf⟩ ⟨f', hf'⟩ e => Subtype.ext ?_, fun w => ?_⟩
  · have e₁ := ((Φ.pair K x hi l).existsUnique_action _).unique ⟨lift' (lift hf), rfl⟩
      ⟨lift' (lift hf'), ((key hf).symm.trans (e.trans (key hf'))).symm⟩
    have e₂ := hF.hom_ext _ (lift hf) (lift hf') ((cancel_mono j'.hom).1 e₁)
    obtain ⟨r, ⟨hr, rfl⟩, -⟩ := hz.existsUnique_comp (Category.comp_id _) hf
    obtain ⟨r', ⟨hr', rfl⟩, -⟩ := hz.existsUnique_comp (Category.comp_id _) hf'
    have hr₁ := (hS.isHomLift hr').comp_right_id hθ
    have e₃ : S.map r ≫ θ = S.map r' ≫ θ :=
      hz'.hom_ext ((hS.isHomLift hr).comp_right_id hθ) hr₁ (by simpa using e₂)
    exact congrArg (z ≫ ·) ((h hZ hr₁).unique ⟨hr, e₃⟩ ⟨hr', rfl⟩)
  · obtain ⟨a, ⟨ha, rfl⟩, -⟩ := (Φ.pair K x hi l).existsUnique_action w
    obtain ⟨g, ⟨hg, hg'⟩, -⟩ := hF.existsUnique_hom (actingCrystal.{u} n l)
      (@IsHomLift.domain_eq _ _ _ _ P₁ _ _ _ _ _ _ hz'.toIsHomLift) hN' (a ≫ j'.inv)
      (ha.comp_right_id hj'')
    obtain ⟨g', ⟨hg₁, rfl⟩, -⟩ := hz'.existsUnique_comp (Category.comp_id _) hg
    obtain ⟨r, ⟨hr, rfl⟩, -⟩ := h hZ hg₁
    refine ⟨⟨z ≫ r, hz.toIsHomLift.comp_right_id hr⟩, (key _).trans ?_⟩
    congr 1
    rw [S.map_comp, Category.assoc, hg', Category.assoc, j'.inv_hom_id, Category.comp_id]

end SatakeTheory.MainEquivalence.CrystalFunctor

end
