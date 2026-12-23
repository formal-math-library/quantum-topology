import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.ModulePushes
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence

/-!
# Chains of all outputs over the module as chains on the curve

Over an operation with the module as output the chains of all outputs are chains on the curve with
roots, which gives a morphism of prestacks back from them.

## Main definitions

* `SatakeTheory.ModuleFibre.curveProjection`: a strict inverse of
  `LanglandsTheory.Hecke.curveInclusion`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)

namespace SatakeTheory.ModuleFibre

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  (hlift : ∀ (a : HeckeChain χ hχ) {d : HeckeOperationWithAlgebra k}
    (f : (HeckeChain.toBase χ hχ).obj a ⟶ d),
    ∃ (b : HeckeChain χ hχ) (φ : a ⟶ b), (HeckeChain.toBase χ hχ).IsHomLift f φ)
  (hfac : ∀ {a b c : HeckeChain χ hχ} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (HeckeChain.toBase χ hχ).obj b ⟶ (HeckeChain.toBase χ hχ).obj c),
    (HeckeChain.toBase χ hχ).map φ ≫ w = (HeckeChain.toBase χ hχ).map g →
      ∃! χ' : b ⟶ c, (HeckeChain.toBase χ hχ).map χ' = w ∧ φ ≫ χ' = g)

/-- Operations with the module as output are equal when they are so as operations. -/
theorem eq_of_toOperationObj_eq {ρ σ : ModuleOperation.{u + 1}}
    (h : ρ.toOperationObj = σ.toOperationObj) : ρ = σ := by
  obtain ⟨τ₁, τ₂, τ₃⟩ := ρ
  obtain ⟨ρ₁, ρ₂, ρ₃⟩ := σ
  simp only [ModuleOperation.toOperationObj] at h
  cases h
  rfl

variable (ρ : ModuleOperation.{u + 1})

/-- The chain on the curve of a chain over an operation with the module as output. -/
def curveObj : (operationFibre (HeckeChain.toBase χ hχ) hlift hfac
    (ModuleOperation.toOperation.obj ρ)).obj → (rootedCurveFibre L ρ).obj
  | ⟨.left A, h⟩ => ⟨A, eq_of_toOperationObj_eq h⟩
  | ⟨.right (.inl B), h⟩ => ((isEmpty_colour_to_module B.operation ρ).false (eqToHom h)).elim
  | ⟨.right (.inr s), h⟩ => ((isEmpty_scalar_to_module s.1 ρ).false (eqToHom h)).elim

theorem curveInclusion_curveObj (z : (operationFibre (HeckeChain.toBase χ hχ) hlift hfac
    (ModuleOperation.toOperation.obj ρ)).obj) :
    (curveInclusion χ hχ hlift hfac ρ).obj (curveObj χ hχ hlift hfac ρ z) = z := by
  obtain ⟨A | B | s, h⟩ := z
  · rfl
  · exact ((isEmpty_colour_to_module B.operation ρ).false (eqToHom h)).elim
  · exact ((isEmpty_scalar_to_module s.1 ρ).false (eqToHom h)).elim

/-- A morphism of chains on the curve over the identity among chains of all outputs is over the
identity. -/
theorem isHomLift_of_inclusion {a b : (rootedCurveFibre L ρ).obj} (m : a.1 ⟶ b.1)
    (φ : (curveInclusion χ hχ hlift hfac ρ).obj a ⟶ (curveInclusion χ hχ hlift hfac ρ).obj b)
    (h : φ.1 = (Collage.inclLeft (P := partMaps χ hχ)).map m) :
    (rootedCurveBase L ⋙ CategoryTheory.Prod.fst _ _).IsHomLift (𝟙 ρ) m := by
  have : ModuleOperation.toOperation.{u + 1}.Faithful := ⟨fun h => h⟩
  have e : ((HeckeChain.toBase χ hχ).map φ.1).1 = _ := fiber_map_fst (HeckeChain.toBase χ hχ) φ
  rw [h] at e
  have hop : ((rootedCurveBase L).map m).1 = eqToHom (a.2.trans b.2.symm) :=
    ModuleOperation.toOperation.map_injective
      (e.trans (eqToHom_map ModuleOperation.toOperation (a.2.trans b.2.symm)).symm)
  exact IsHomLift.of_fac' _ _ _ a.2 b.2 (hop.trans (by simp))

/-- The morphism of chains on the curve of a morphism over an operation with the module as
output. -/
def curveMap : ∀ {z z' : (operationFibre (HeckeChain.toBase χ hχ) hlift hfac
    (ModuleOperation.toOperation.obj ρ)).obj} (_ : z ⟶ z'),
    curveObj χ hχ hlift hfac ρ z ⟶ curveObj χ hχ hlift hfac ρ z'
  | ⟨.left A, h⟩, ⟨.left A', h'⟩, m =>
    ⟨(show A ⟶ A' from m.1), isHomLift_of_inclusion χ hχ hlift hfac ρ
      (a := ⟨A, eq_of_toOperationObj_eq h⟩) (b := ⟨A', eq_of_toOperationObj_eq h'⟩) _ m rfl⟩
  | ⟨.right (.inl B), h⟩, _, _ =>
    ((isEmpty_colour_to_module B.operation ρ).false (eqToHom h)).elim
  | ⟨.right (.inr s), h⟩, _, _ => ((isEmpty_scalar_to_module s.1 ρ).false (eqToHom h)).elim
  | ⟨.left _, _⟩, ⟨.right (.inl B), h⟩, _ =>
    ((isEmpty_colour_to_module B.operation ρ).false (eqToHom h)).elim
  | ⟨.left _, _⟩, ⟨.right (.inr s), h⟩, _ =>
    ((isEmpty_scalar_to_module s.1 ρ).false (eqToHom h)).elim

/-- **Chains of all outputs over the module as chains on the curve.** -/
def curveProjection : (operationFibre (HeckeChain.toBase χ hχ) hlift hfac
      (ModuleOperation.toOperation.obj ρ)).toBasedCategory ⥤ᵇ
    (rootedCurveFibre L ρ).toBasedCategory where
  obj := curveObj χ hχ hlift hfac ρ
  map := curveMap χ hχ hlift hfac ρ
  map_id z := by
    obtain ⟨A | B | s, h⟩ := z
    · rfl
    · exact ((isEmpty_colour_to_module B.operation ρ).false (eqToHom h)).elim
    · exact ((isEmpty_scalar_to_module s.1 ρ).false (eqToHom h)).elim
  map_comp {z z' z''} m n := by
    obtain ⟨A | B | s, h⟩ := z
    · obtain ⟨A' | B | s, h'⟩ := z'
      · obtain ⟨A'' | B | s, h''⟩ := z''
        · rfl
        · exact ((isEmpty_colour_to_module B.operation ρ).false (eqToHom h'')).elim
        · exact ((isEmpty_scalar_to_module s.1 ρ).false (eqToHom h'')).elim
      · exact ((isEmpty_colour_to_module B.operation ρ).false (eqToHom h')).elim
      · exact ((isEmpty_scalar_to_module s.1 ρ).false (eqToHom h')).elim
    · exact ((isEmpty_colour_to_module B.operation ρ).false (eqToHom h)).elim
    · exact ((isEmpty_scalar_to_module s.1 ρ).false (eqToHom h)).elim
  w := by
    refine CategoryTheory.Functor.hext (fun z => ?_) fun z z' m => ?_
    · obtain ⟨A | B | s, h⟩ := z
      · rfl
      · exact ((isEmpty_colour_to_module B.operation ρ).false (eqToHom h)).elim
      · exact ((isEmpty_scalar_to_module s.1 ρ).false (eqToHom h)).elim
    · obtain ⟨A | B | s, h⟩ := z
      · obtain ⟨A' | B | s, h'⟩ := z'
        · exact HEq.rfl
        · exact ((isEmpty_colour_to_module B.operation ρ).false (eqToHom h')).elim
        · exact ((isEmpty_scalar_to_module s.1 ρ).false (eqToHom h')).elim
      · exact ((isEmpty_colour_to_module B.operation ρ).false (eqToHom h)).elim
      · exact ((isEmpty_scalar_to_module s.1 ρ).false (eqToHom h)).elim

/-- A chain on the curve comes back. -/
theorem curveInclusion_comp_curveProjection :
    (curveInclusion χ hχ hlift hfac ρ).comp (curveProjection χ hχ hlift hfac ρ) =
      BasedFunctor.id _ :=
  rfl

/-- Back among the chains of all outputs nothing changes. -/
theorem curveProjection_comp_curveInclusion :
    (curveProjection χ hχ hlift hfac ρ).toFunctor ⋙ (curveInclusion χ hχ hlift hfac ρ).toFunctor =
      𝟭 _ := by
  refine CategoryTheory.Functor.hext (curveInclusion_curveObj χ hχ hlift hfac ρ)
    fun z z' m => ?_
  obtain ⟨A | B | s, h⟩ := z
  · obtain ⟨A' | B | s, h'⟩ := z'
    · exact HEq.rfl
    · exact ((isEmpty_colour_to_module B.operation ρ).false (eqToHom h')).elim
    · exact ((isEmpty_scalar_to_module s.1 ρ).false (eqToHom h')).elim
  · exact ((isEmpty_colour_to_module B.operation ρ).false (eqToHom h)).elim
  · exact ((isEmpty_scalar_to_module s.1 ρ).false (eqToHom h)).elim

/-- It is an equivalence. -/
instance isEquivalence_curveProjection :
    (curveProjection χ hχ hlift hfac ρ).toFunctor.IsEquivalence :=
  (CategoryTheory.Equivalence.mk (curveProjection χ hχ hlift hfac ρ).toFunctor
    (curveInclusion χ hχ hlift hfac ρ).toFunctor
    (eqToIso (curveProjection_comp_curveInclusion χ hχ hlift hfac ρ).symm)
    (eqToIso (congrArg BasedFunctor.toFunctor
      (curveInclusion_comp_curveProjection χ hχ hlift hfac ρ)))).isEquivalence_functor

/-- It reaches every chain on the curve. -/
theorem reachesPoints_curveProjection :
    LanglandsTheory.BunPicard.ReachesPoints (curveProjection χ hχ hlift hfac ρ) := fun a =>
  ⟨(curveInclusion χ hχ hlift hfac ρ).obj a, 𝟙 a, IsHomLift.id rfl⟩

/-- Followed by an equivalence over an algebra it is one. -/
theorem isEquivalence_fibre_curveProjection_comp {Z : ClassicalPrestack k}
    (Φ : (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ Z.toBasedCategory) (R : CommAlgCat.{u} k)
    (h : (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Φ R)).IsEquivalence) :
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
      ((curveProjection χ hχ hlift hfac ρ).comp Φ) R)).IsEquivalence :=
  have := LanglandsTheory.BunPicard.isEquivalence_fibre_of_fullyFaithful _
    (reachesPoints_curveProjection χ hχ hlift hfac ρ) R
  Functor.isEquivalence_trans (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
    (curveProjection χ hχ hlift hfac ρ) R)) (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq Φ R))

end SatakeTheory.ModuleFibre

end
