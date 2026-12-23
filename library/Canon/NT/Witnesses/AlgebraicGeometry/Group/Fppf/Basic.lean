import Canon.AlgebraicGeometry.Group.Fppf.Basic
import Canon.AlgebraicGeometry.Group.Fppf.Basic.Sanity
import Mathlib.Algebra.Field.ZMod

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open scoped MonObj

namespace NT.Witnesses.AlgebraicGeometry.Group.Fppf.Basic

variable {S : Scheme.{u}}

/-- The split extension `A → A × C → C` of group schemes over any `S`: `i = (1_A, 1)`, `q = pr₂`. -/
theorem isExtension_lift_snd (A C : Over S) [GrpObj A] [GrpObj C] :
    GroupScheme.IsExtension (lift (𝟙 A) (toUnit A ≫ η[C])) (snd A C) where
  comp_eq_one := by rw [lift_snd, Hom.one_def]
  isIso_lift := ⟨⟨pullback.fst _ _ ≫ fst A C, by
      rw [← Category.assoc, pullback.lift_fst, lift_fst], by
      refine pullback.hom_ext ?_ (toUnit_unique _ _)
      rw [Category.id_comp, Category.assoc, Category.assoc, pullback.lift_fst]
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      rw [Category.assoc, Category.assoc, lift_snd, pullback.condition,
        toUnit_unique (pullback.snd _ _) (toUnit _)]
      simp only [← Category.assoc]
      exact congrArg (· ≫ η[C]) (toUnit_unique _ _)⟩⟩
  surjective T c := ⟨T, 𝟙 T, lift (toUnit T ≫ η[A]) c, GroupScheme.fppf_id T.left, by simp⟩

/-- The split extension `A → A × C → C` exhibits `pr₂` as a cokernel of `(1_A, 1)` when `C` is
fppf. -/
theorem isCokernel_lift_snd (A C : Over S) [GrpObj A] [GrpObj C] (hC : GroupScheme.IsFppf C) :
    GroupScheme.IsCokernel (lift (𝟙 A) (toUnit A ≫ η[C])) (snd A C) := by
  have h := isExtension_lift_snd A C
  have := h.isIso_lift
  refine ⟨hC, ⟨h.comp_eq_one, fun T c => ⟨T, 𝟙 T,
    c ≫ inv (pullback.lift _ (toUnit A) (h.comp_eq_one.trans Hom.one_def)),
    GroupScheme.fppf_id T.left, ?_⟩⟩, h.surjective⟩
  rw [Category.id_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- `α₂ = ker(F : 𝔾_a → 𝔾_a)` over `Spec 𝔽₂`, of order `2`. -/
abbrev alphaTwo : Over (Spec (.of (ZMod 2))) :=
  (GroupScheme.alphaP (ZMod 2) 2).X

/-- The split extension `1 → α₂ → α₂ × α₂ → α₂ → 1` over `Spec 𝔽₂`: first-factor inclusion,
second-factor projection. Kernel and quotient are `α₂`, finite flat of order `2`. -/
theorem inhabitant_IsExtension :
    GroupScheme.IsExtension (lift (𝟙 alphaTwo) (toUnit alphaTwo ≫ η[alphaTwo]))
      (snd alphaTwo alphaTwo) :=
  isExtension_lift_snd alphaTwo alphaTwo

/-- The projection `α₂ × α₂ → α₂` over `Spec 𝔽₂` is a cokernel of the first-factor inclusion
`α₂ → α₂ × α₂` (`α₂` is fppf). -/
theorem inhabitant_IsCokernel :
    GroupScheme.IsCokernel (lift (𝟙 alphaTwo) (toUnit alphaTwo ≫ η[alphaTwo]))
      (snd alphaTwo alphaTwo) :=
  isCokernel_lift_snd alphaTwo alphaTwo (GroupScheme.isFppf_alphaP (ZMod 2) 2)

end NT.Witnesses.AlgebraicGeometry.Group.Fppf.Basic
