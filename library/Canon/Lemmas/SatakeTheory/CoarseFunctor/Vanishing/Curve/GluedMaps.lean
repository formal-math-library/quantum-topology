import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.GluedExtensions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.PoleBundles

/-!
# Maps out of glued D-modules

Let two affine opens `W₀`, `W₁` cover a smooth separated scheme. The D-module glued from the
operators on both opens by an invertible operator `σ` on the overlap has a generator over each of
them. Its maps to a D-module `M` correspond to pairs of a section `m₀` of `M` over `W₀` and a
section `m₁` over `W₁` with `m₀ = σ • m₁` on the overlap.

## Main results

* `SatakeTheory.CoarseFunctor.existsUnique_glued_hom`
-/

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace ClassicalLanglands
open DerivedGeometry DerivedGeometry.SmoothCrystals

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [X.left.IsSeparated] {W₀ W₁ : X.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁)

/-- The value on a generator of a map into the extension from an affine open. -/
theorem app_eq_of_comp_extendUnit {W : X.left.Opens} (hW : IsAffineOpen W) {P M : DModule X}
    {f : P ⟶ extendOperators hW} {g : P.obj.val.obj (op W)}
    (hg : f.hom.val.app (op W) g = (1 : OperatorsOn (W ⊓ W))) {l : P ⟶ M} {m : M.obj.val.obj (op W)}
    (h : l ≫ extendUnit hW M = f ≫ timesSectionHom hW hW le_rfl m) :
    l.hom.val.app (op W) g = m := by
  refine (bijective_resHom (M := M) inf_le_right (le_inf le_rfl le_rfl)).1 ?_
  refine congr(($h).hom.val.app (op W) g).trans ?_
  refine (congrArg ((timesSectionHom hW hW le_rfl m).hom.val.app (op W)) hg).trans ?_
  refine (timesSection_apply le_rfl m (1 : OperatorsOn (W ⊓ W))).trans ?_
  rw [map_one, one_smul]

variable {σ : OperatorsOn (W₀ ⊓ W₁)} (hσ : IsUnit σ)
  {g₀ : (glued h₀ h₁ σ).obj.val.obj (op W₀)} {g₁ : (glued h₀ h₁ σ).obj.val.obj (op W₁)}
  (hg₀ : (gluedFst h₀ h₁ σ).hom.val.app (op W₀) g₀ = (1 : OperatorsOn (W₀ ⊓ W₀)))
  (hg₁ : (gluedSnd h₀ h₁ σ).hom.val.app (op W₁) g₁ = (1 : OperatorsOn (W₁ ⊓ W₁)))

include hσ hg₀ hg₁

/-- The values of a map on the generators are compatible. -/
theorem resHom_app_eq {M : DModule X} (l : glued h₀ h₁ σ ⟶ M) :
    resHom M.obj inf_le_left (l.hom.val.app (op W₀) g₀) =
      σ • resHom M.obj inf_le_right (l.hom.val.app (op W₁) g₁) := by
  rw [← resHom_app, ← resHom_app, resHom_eq_smul_resHom h₀ h₁ hσ hg₀ hg₁]
  exact map_smul (l.hom.val.app (op (W₀ ⊓ W₁))).hom σ _

omit [CharZero k] [Smooth X.hom] [X.left.IsSeparated] hσ hg₀ hg₁ in
/-- Maps of D-modules that agree on generators over an affine open agree on the sections there. -/
theorem operatorSections_map_eq {W : X.left.Opens} {P M : DModule X} {g : P.obj.val.obj (op W)}
    (hg : Function.Surjective fun r : OperatorsOn W => r • g) {l l' : P ⟶ M}
    (h : l.hom.val.app (op W) g = l'.hom.val.app (op W) g) :
    (operatorSections W).map l = (operatorSections W).map l' :=
  ModuleCat.hom_ext (LinearMap.ext fun y => by
    obtain ⟨r, rfl⟩ := hg y
    exact (map_smul ((operatorSections W).map l).hom r g).trans ((congrArg (r • ·) h).trans
      (map_smul ((operatorSections W).map l').hom r g).symm))

/-- Maps out of glued modules are determined by their values on the generators. -/
theorem glued_hom_ext_of_generators (hW : W₀ ⊔ W₁ = ⊤) {M : DModule X} {l l' : glued h₀ h₁ σ ⟶ M}
    (h : l.hom.val.app (op W₀) g₀ = l'.hom.val.app (op W₀) g₀)
    (h' : l.hom.val.app (op W₁) g₁ = l'.hom.val.app (op W₁) g₁) : l = l' := by
  have := isIso_operatorSections_gluedFst h₀ h₁ σ
  have := isIso_operatorSections_gluedSnd h₀ h₁ hσ
  refine sub_eq_zero.1 (eq_zero_of_operatorSections (W := fun b : Bool => bif b then W₀ else W₁)
    (by simpa using ⟨h₁, h₀⟩) (fun x => ?_) (Bool.forall_bool.2 ⟨?_, ?_⟩))
  · obtain hx | hx : x ∈ W₀ ∨ x ∈ W₁ := (hW.ge trivial : x ∈ W₀ ⊔ W₁)
    exacts [⟨true, hx⟩, ⟨false, hx⟩]
  · rw [Functor.map_sub, sub_eq_zero]
    exact operatorSections_map_eq (bijective_smul_of_isIso h₁ (gluedSnd h₀ h₁ σ) hg₁).2 h'
  · rw [Functor.map_sub, sub_eq_zero]
    exact operatorSections_map_eq (bijective_smul_of_isIso h₀ (gluedFst h₀ h₁ σ) hg₀).2 h

/-- **Maps out of glued modules** are given by compatible values on the generators. -/
theorem existsUnique_glued_hom (hW : W₀ ⊔ W₁ = ⊤) {M : DModule X} {m₀ : M.obj.val.obj (op W₀)}
    {m₁ : M.obj.val.obj (op W₁)}
    (h : resHom M.obj inf_le_left m₀ = σ • resHom M.obj inf_le_right m₁) :
    ∃! l : glued h₀ h₁ σ ⟶ M, l.hom.val.app (op W₀) g₀ = m₀ ∧ l.hom.val.app (op W₁) g₁ = m₁ := by
  obtain ⟨l, hl₀, hl₁⟩ := exists_glued_hom h₀ h₁ hW m₀ m₁ h
  have e₀ := app_eq_of_comp_extendUnit h₀ hg₀ hl₀
  have e₁ := app_eq_of_comp_extendUnit h₁ hg₁ hl₁
  exact ⟨l, ⟨e₀, e₁⟩, fun l' hl' => glued_hom_ext_of_generators h₀ h₁ hσ hg₀ hg₁ hW
    (hl'.1.trans e₀.symm) (hl'.2.trans e₁.symm)⟩

end SatakeTheory.CoarseFunctor

end
