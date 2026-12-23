import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.CrystalActions

/-!
# Families of crystals beside modules

Let crystals on tuples of points of a curve act on modules in a family, and let a functor take
modules with colours to sheaves on spaces with points, and keep the colours of crystals.  It takes
the values to tensor products with the pullbacks of the crystals, naturally in both.

## Main definitions and results

* `SatakeTheory.MainEquivalence.CrystalPairs`: families of crystals beside modules.
* `SatakeTheory.MainEquivalence.CrystalPairs.valueIso`: the values are tensor products.
* `SatakeTheory.MainEquivalence.CrystalPairs.bijective_value`: actions that are determined by their
  values after a map to the sheaf of the module.
-/

universe u

open CategoryTheory MonoidalCategory SSet DerivedGeometry InfinityCat LanglandsStatement
  AlgebraicGeometry InfinityCat.Operators LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre
open DerivedGeometry.Prestack (pullbackColourMap)
open LanglandsTheory.RanTuples (Labels)
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {𝒴 : Type*} [Category* 𝒴] (P₀ : 𝒴 ⥤ PlainOperator.{u + 1}) {E₀ : SSet.{u + 1}}
  {p₀ : E₀ ⟶ nerve FactorisationOperad.{u + 1}} {g₀ : tupleFamily X ⟶ E₀}
  (hg₀ : g₀ ≫ p₀ = tupleFamily.proj X) (c₀ : 𝒴 ⥤ hoFunctor.obj E₀)
  {𝒬 ℋ : Type*} [Category* 𝒬] [Category* ℋ] {n : ℕ}
  (a : 𝒬 ⥤ ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))) (s : ℕ) (J : ℋ ⥤ 𝒴)

/-- **Crystals beside modules**, in a family. -/
structure CrystalPairs where
  /-- The pairs. -/
  object : 𝒬 × ℋ ⥤ 𝒴
  isHomLift_object {Z Z' : 𝒬 × ℋ} (f : Z ⟶ Z') :
    P₀.IsHomLift (𝟙 (⟨baseColour.{u + 1} n, s⟩ : PlainOperator.{u + 1})) (object.map f)
  /-- Their colours. -/
  colour : object ⋙ c₀ ≅ CategoryTheory.Prod.fst _ _ ⋙ a ⋙
    (tupleCrystal X n hm ⋙ Functor.Fiber.fiberInclusion) ⋙ mapHo g₀
  isHomLift_colour (Z : 𝒬 × ℋ) :
    (indexFunctor p₀).IsHomLift (𝟙 (baseColour.{u + 1} n)) (colour.hom.app Z)
  /-- Their modules. -/
  module : object ⟶ CategoryTheory.Prod.snd _ _ ⋙ J
  isStronglyCocartesian_module (Z : 𝒬 × ℋ) : P₀.IsStronglyCocartesian
    (PlainOperator.toModule ⟨baseColour.{u + 1} n, s⟩) (module.app Z)

namespace CrystalPairs

private theorem isStronglyCocartesian_of_iso {𝒮 𝒳 : Type*} [Category* 𝒮] [Category* 𝒳]
    {p : 𝒳 ⥤ 𝒮} {S : 𝒮} {a b : 𝒳} (i : a ≅ b) (h : p.IsHomLift (𝟙 S) i.hom) :
    p.IsStronglyCocartesian (𝟙 S) i.hom :=
  .of_iso _ _ i

variable {P₀ hg₀ c₀ a s J} (w : CrystalPairs P₀ (p₀ := p₀) (g₀ := g₀) c₀ a s J)

/-- One of the pairs. -/
def pair (Z : 𝒬 × ℋ) : CrystalPair P₀ hg₀ c₀ (a.obj Z.1) s (J.obj Z.2) where
  object := w.object.obj Z
  colour := w.colour.hom.app Z
  isStronglyCocartesian_colour :=
    isStronglyCocartesian_of_iso (w.colour.app Z) (w.isHomLift_colour Z)
  module := w.module.app Z
  isStronglyCocartesian_module := w.isStronglyCocartesian_module Z


variable {𝒴₁ : Type*} [Category* 𝒴₁] {P : 𝒴₁ ⥤ HeckeActionOperad.{u + 1}} {E : SSet.{u + 1}}
  {p : E ⟶ nerve FactorisationOperad.{u + 1}} {g : tupleFamily X ⟶ E}
  {hg : g ≫ p = tupleFamily.proj X} {c : 𝒴₁ ⥤ hoFunctor.obj E} {F : 𝒴 ⥤ 𝒴₁}
  {G : PointedSpaces X} {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)]
  {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)] {I : ∀ n, ℳ n ⥤ sheafColours (G.space n)}
  {T : BundleRead G P Z I} {hc : KeepsLifts P (indexFunctor p) HeckeActionOperad.algebraPart c}
  (K : CrystalOps T hg hm hc) (Φ : CrystalFunctor P₀ hg₀ c₀ P hg c F hm) {l : Fin s → Fin (n + 1)}
  {D : ℋ ⥤ ℳ s} {i : J ⋙ F ≅ D ⋙ T.module s}
  (hi : ∀ A, P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} s)) (i.hom.app A))
  {ℋ₁ : Type*} [Category* ℋ₁] {Λ : ℋ₁ ⥤ 𝒴} {V : ℋ₁ ⥤ ℳ (n + 1)}
  {j : Λ ⋙ F ≅ V ⋙ T.module (n + 1)}
  (hj : ∀ N, P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) (j.hom.app N))
  {B : 𝒬 × ℋ ⥤ ℋ₁} {ω : w.object ⟶ B ⋙ Λ}
  (hω : ∀ Z, P₀.IsStronglyCocartesian (actingCrystal n l) (ω.app Z))

/-- **The values of the action** are tensor products, naturally. -/
def valueIso : (a ⋙ pullbackColourMap hm (G.tuple (n + 1))).prod (D ⋙ I s ⋙ G.pullSheaves l) ⋙
    tensor _ ≅ B ⋙ V ⋙ I (n + 1) :=
  NatIso.ofComponents (fun Z => @asIso _ _ _ _ (Φ.value K (w.pair (hg₀ := hg₀) Z)
      (i := i.app Z.2) (hi Z.2) (hω Z).toIsHomLift (j := j.app (B.obj Z)) (hj _))
        (Φ.isIso_value K _ _ _ (hω Z))) fun {Z Z'} f => by
    refine (Φ.value_map K (w.pair Z) (hi Z.2) (hω Z).toIsHomLift (hj _) (x' := w.pair Z') (hi Z'.2)
      (w.isHomLift_object f) (α := a.map f.1) ?_ (w := J.map f.2) ?_ (β := D.map f.2) ?_
        (hω Z').toIsHomLift (hj _) (b := Λ.map (B.map f)) ?_ (κ := V.map (B.map f)) ?_).symm
    · exact w.colour.hom.naturality f
    · exact w.module.naturality f
    · exact (i.hom.naturality f.2).symm
    · exact (ω.naturality f).symm
    · exact (j.hom.naturality (B.map f)).symm

/-- **Universal actions**: after a map `e` to the sheaf of the module, each map to a sheaf is one
action, if this is so for maps out of the value. -/
theorem bijective_value {q : 𝒬} {A : ℋ} {N : ℋ₁} {O : sheafColours (G.space (n + 1))}
    {e : O ⟶ (G.pullSheaves l).obj ((I s).obj (D.obj A))}
    (hΛ : ∀ {M : ℋ₁} {f : Λ.obj M ⟶ Λ.obj N},
      P₀.IsHomLift (𝟙 (PlainOperator.moduleObject (n + 1))) f → ∃! f', Λ.map f' = f)
    (hΛ' : ∀ {M : ℋ₁} (f : M ⟶ N), P₀.IsHomLift (𝟙 (PlainOperator.moduleObject (n + 1))) (Λ.map f))
    (h : Function.Bijective fun f : B.obj (q, A) ⟶ N =>
      (_ ◁ e ≫ (w.valueIso K Φ hi hj hω).hom.app (q, A)) ≫ (I (n + 1)).map (V.map f)) :
    Function.Bijective fun f : {f : w.object.obj (q, A) ⟶ Λ.obj N //
        P₀.IsHomLift (actingCrystal n l) f} =>
      _ ◁ e ≫ Φ.value K (w.pair (hg₀ := hg₀) (q, A)) (i := i.app A) (hi A) f.2 (j := j.app N)
        (hj N) := by
  let R (f : B.obj (q, A) ⟶ N) : {f : w.object.obj (q, A) ⟶ Λ.obj N //
      P₀.IsHomLift (actingCrystal n l) f} :=
    ⟨ω.app (q, A) ≫ Λ.map f, (hω (q, A)).toIsHomLift.comp_right_id (hΛ' f)⟩
  have hR : Function.Bijective R := by
    refine ⟨fun f f' e => ?_, fun f => ?_⟩
    · have e' := (hω (q, A)).hom_ext (hΛ' f) (hΛ' f') (congrArg Subtype.val e)
      exact (hΛ (hΛ' f)).unique rfl e'.symm
    · obtain ⟨f₀, ⟨hf₀, e⟩, -⟩ := (hω (q, A)).existsUnique_comp (Category.comp_id _) f.2
      obtain ⟨f₁, rfl, -⟩ := hΛ hf₀
      exact ⟨f₁, Subtype.ext e⟩
  refine (Function.Bijective.of_comp_iff _ hR).1 ?_
  convert h using 2 with f
  rw [Category.assoc]
  exact congrArg (_ ◁ e ≫ ·) (Φ.value_comp K _ _ (hω (q, A)).toIsHomLift (hj _) (hj N)
    (j.hom.naturality f).symm _ rfl)

end CrystalPairs

end SatakeTheory.MainEquivalence
