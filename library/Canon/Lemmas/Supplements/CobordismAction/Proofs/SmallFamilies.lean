import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.FullyDualizable
import Canon.Lemmas.Supplements.CobordismAction.EndomorphismComposition
import Canon.Lemmas.Supplements.CobordismAction.Proofs.ElementaryLifts
import Canon.Lemmas.Supplements.CobordismAction.Proofs.MapSubdiagrams

/-!
# Small subdiagrams with given 2-endomorphisms

Let a small space be equivalent to a union of components of the objects of the source of a map of
`Γ`-objects, and let the 2-endomorphisms of its points be small.  It lies in a small subdiagram in
which it has the same 2-endomorphisms and is equivalent to a union of components.

## Main result

* `Supplements.exists_small_subDiagram`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat CobordismLurie.AnyUniverse

universe u

noncomputable section

namespace Supplements

/-- Constructions with countable support detect paths on subdiagrams onto which countable diagrams
retract. -/
theorem detectsPaths_map {J : Type} [SmallCategory J] {G : (J ⥤ SSet.{u}) ⥤ SSet.{u}}
    (hG : IsCountablySupportedSpace G) {X : J ⥤ SSet.{u}} {Y : SubDiagram X}
    (hY : RetractsCountable Y) : DetectsPaths (G.map Y.incl) := by
  intro l a b p ha hb
  let K : SSet.{u} := ∂Δ[l]
  have hK : ∀ m, Countable (K.obj m) := countable_boundary_obj l
  have hC : ∀ m, Countable ((Δ[1] ⊗ K : SSet.{u}).obj m) := fun m ↦
    have := countable_stdSimplex_obj.{u} ⦋1⦌ m
    have := hK m
    inferInstanceAs (Countable ((Δ[1] : SSet.{u}).obj m × K.obj m))
  let HK := G ⋙ coyoneda.obj (op K)
  let HC := G ⋙ coyoneda.obj (op (Δ[1] ⊗ K))
  have hHK : IsCountablySupported HK := hG.hom K hK
  let η : HC ⟶ FunctorToTypes.prod HK HK := FunctorToTypes.prod.lift
    (Functor.whiskerLeft G (coyoneda.map (pathSpace.incl K 0).op))
    (Functor.whiskerLeft G (coyoneda.map (pathSpace.incl K 1).op))
  obtain ⟨s, hs⟩ := (hHK.prod hHK).mem_range_app (hG.hom _ hC) η hY (a, b)
    ⟨MonoidalClosed.uncurry p, Prod.ext ((pathSpace.comp_ev p 0).symm.trans ha.symm)
      ((pathSpace.comp_ev p 1).symm.trans hb.symm)⟩
  refine ⟨MonoidalClosed.curry s, ?_, ?_⟩ <;>
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry]
  exacts [(congrArg Prod.fst hs).symm, (congrArg Prod.snd hs).symm]

/-- The shapes of families of cells are countable. -/
theorem isCountableDiagram_familyShape (a : (Fin 3 → SimplexCategory) × SimplexCategory) :
    IsCountableDiagram (familyShape.{u}.obj a) := fun k m ↦ by
  have := countable_stdSimplex_obj.{u} a.2 m
  have : Countable (k.unop ⟶ a.1) := inferInstance
  exact inferInstanceAs (Countable (ULift.{u} (k.unop ⟶ a.1) ×
    (SSet.stdSimplex.obj a.2 : SSet.{u}).obj m))

/-- The looped parts of the shapes of families of cells are countable. -/
theorem isCountableDiagram_loopedFamilyShape (a : (Fin 3 → SimplexCategory) × SimplexCategory) :
    IsCountableDiagram (loopedFamilyShape.{u}.obj a) := fun k m ↦ by
  have := countable_stdSimplex_obj.{u} a.2 m
  have : Countable ((loopedCell.obj a.1).obj k) :=
    inferInstanceAs (Countable {φ : k.unop ⟶ a.1 // _})
  exact inferInstanceAs (Countable (ULift.{u} ((loopedCell.obj a.1).obj k) ×
    (SSet.stdSimplex.obj a.2 : SSet.{u}).obj m))

/-- The levels of the inclusion of a subdiagram are injective. -/
theorem mono_incl_app {J : Type} [SmallCategory J] {X : J ⥤ SSet.{u}} (Y : SubDiagram X) (j : J) :
    Mono (Y.incl.app j) := by
  have : ∀ m, Mono ((Y.incl.app j).app m) := fun m ↦
    (mono_iff_injective _).2 (Y.incl_injective _ m)
  exact NatTrans.mono_of_mono_app _

/-- The multi-indices at the object `1` of the source or the target of a map. -/
def mapIndexAt (b : Fin 2) : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ MapIndex 3 where
  obj k := (b, ((1 : ℕ), k))
  map f := (𝟙 b, (𝟙 _, f))

/-- The step from the source to the target at the object `1`. -/
def mapStepAt : mapIndexAt 0 ⟶ mapIndexAt 1 where
  app k := mapStep ((1 : ℕ), k)
  naturality _ _ _ := Prod.ext (Subsingleton.elim _ _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

variable {P : MapIndex 3 ⥤ SSet.{u}}

/-- The inclusion of a subdiagram of a map, as a commutative square at the object `1`. -/
theorem mapArrow_incl (Y : SubDiagram P) :
    (mapArrow Y.diagram).app (1 : ℕ) ≫ ((mapEnd 1).map Y.incl).app (1 : ℕ) =
      ((mapEnd 0).map Y.incl).app (1 : ℕ) ≫ (mapArrow P).app (1 : ℕ) :=
  congr_app (mapArrow_naturality Y.incl) (1 : ℕ)

/-- **A small union of components of objects with small 2-endomorphisms lies in a small
subdiagram**, with the same 2-endomorphisms, and is a union of components there. -/
theorem exists_small_subDiagram (hP : ∀ d, SSet.KanComplex (P.obj d)) {X : SSet.{u}}
    (hX : ∀ m, Small.{0} (X.obj m)) (s : X ⟶ (((mapEnd 0).obj P).obj (1 : ℕ)).core)
    (hs : IsWeakEquivalence (toMetComponents s))
    (hT : ∀ (x : X.Elements) k, ∃ (L : SSet.{u}) (f : L ⟶ ((CategoryOfElements.map s ⋙
      twoEndomorphismFamilies ((mapArrow P).app (1 : ℕ))).obj x).obj k),
        (∀ m, Small.{0} (L.obj m)) ∧ IsWeakEquivalence f) :
    ∃ (Y : SubDiagram P) (s' : X ⟶ (((mapEnd 0).obj Y.diagram).obj (1 : ℕ)).core),
      Y.IsSmall ∧ RetractsCountable Y ∧ s' ≫ coreMap ((mapEnd 0).map Y.incl) = s ∧
      IsWeakEquivalence (toMetComponents s') ∧
      ∀ (x : X.Elements) k, IsWeakEquivalence (((twoEndomorphismFamilies.postcomp _ _
        (mapArrow_incl Y)).app ((CategoryOfElements.map s').obj x)).app k) := by
  have hev : IsCountablySupportedSpace ((evaluation _ SSet.{u}).obj
      ((0, ((1 : ℕ), op (zeroIndex 3))) : MapIndex 3)) := isCountablySupportedSpace_evaluation _
  choose L f hL hf using hT
  obtain ⟨T₁, hT₁, h₁⟩ := exists_support hev (fun Y ↦ mono_incl_app Y _) hX s
  choose T₂ hT₂ h₂ using fun (x : X.Elements) k ↦ exists_support_liftSpace mapStepAt _ _
    (isCountableDiagram_loopedFamilyShape _) (isCountableDiagram_familyShape _) (hL x k) (f x k)
  obtain ⟨Y, hTY, hYs, hY⟩ := exists_small_retractsCountable
    (T₁ ⊔ ⨆ p : X.Elements × (Fin 3 → SimplexCategory)ᵒᵖ, T₂ p.1 p.2)
    (hT₁.sup (by
      have : Small.{0} X.Elements := inferInstanceAs (Small.{0} (Σ m, X.obj m))
      exact isSmall_iSup fun p ↦ hT₂ p.1 p.2))
  obtain ⟨s', hs'⟩ : ∃ s' : X ⟶ (((mapEnd 0).obj Y.diagram).obj (1 : ℕ)).core,
      s' ≫ coreMap ((mapEnd 0).map Y.incl) = s := h₁ Y (le_sup_left.trans hTY)
  subst hs'
  have hK : ∀ d, SSet.KanComplex (Y.diagram.obj d) := hY.kanComplex hP
  refine ⟨Y, s', hYs, hY, rfl, ?_, fun x k ↦ ?_⟩
  · have : SSet.KanComplex (((mapEnd 0).obj P).obj (1 : ℕ)).core := hP _
    have : SSet.KanComplex (((mapEnd 0).obj Y.diagram).obj (1 : ℕ)).core := hK _
    have hd : DetectsPaths (coreMap ((mapEnd 0).map Y.incl)) := detectsPaths_map hev hY
    exact hd.isWeakEquivalence_toMetComponents hs
  · let a : (((mapEnd 0).obj Y.diagram).obj (1 : ℕ)).core.Elements ×
        (Fin 3 → SimplexCategory)ᵒᵖ := ((CategoryOfElements.map s').obj x, k)
    obtain ⟨f', hf'⟩ := h₂ x k Y ((le_iSup (fun p : X.Elements × _ ↦ T₂ p.1 p.2) (x, k)).trans
      (le_sup_right.trans hTY)) ((familyCells _).obj a).2 (mapArrow_incl Y)
      (postcomp_familyCells _ a)
    have hd := detectsPaths_liftSpace mapStepAt (loopedFamilyShape.ι.{u}.app (k.unop, x.1.unop))
      (familyShape.param.app _) (isCountableDiagram_loopedFamilyShape _)
      (isCountableDiagram_familyShape _) hY (z := ((familyCells _).obj a).2) (mapArrow_incl Y)
      (postcomp_familyCells _ a)
    have i₁ := kanComplex_liftSpace (i := loopedFamilyShape.ι.{u}.app (k.unop, x.1.unop))
      (r := familyShape.param.app _) ((mapArrow Y.diagram).app (1 : ℕ)) (fun _ ↦ hK _)
      (fun _ ↦ hK _) ((familyCells _).obj a).2
    have i₂ := kanComplex_liftSpace (i := loopedFamilyShape.ι.{u}.app (k.unop, x.1.unop))
      (r := familyShape.param.app _) ((mapArrow P).app (1 : ℕ)) (fun _ ↦ hP _) (fun _ ↦ hP _)
      ((familyCells _).obj ((mapFamilies (((mapEnd 0).map Y.incl).app (1 : ℕ))).obj a)).2
    exact @DetectsPaths.isWeakEquivalence _ _ _ _ i₁ i₂ hd f' (hf'.symm ▸ hf x k)

end Supplements

end
