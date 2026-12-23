import Canon.Other.Proofs.Lemmas.Category.LaxLinearRigid

/-!
# Right lineators at dualizable objects

The comparison of a lax or oplax right linear functor at a single object that has a dual is an
isomorphism; the category acting need not be rigid.
-/

open CategoryTheory MonoidalCategory

namespace Canon

open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] {N : Type u₃} [Category.{v₃} N]
  [MonoidalRightAction C M] [MonoidalRightAction C N]

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

/-- A lax right lineator at an object with a left dual is invertible. -/
theorem isIso_μᵣ_of_hasLeftDual (G : M ⥤ N) [G.LaxRightLinear C] (m : M) (c : C)
    [HasLeftDual c] : IsIso (μᵣ G m c) := by
  let _ : G.LaxLeftLinear Cᴹᵒᵖ :=
    { μₗ := fun c m => μᵣ G m c.unmop
      μₗ_naturality_left := fun f m => μᵣ_naturality_right G m f.unmop
      μₗ_naturality_right := fun c _ _ f => μᵣ_naturality_left G f c.unmop
      μₗ_associativity := fun c c' m => μᵣ_associativity G m c'.unmop c.unmop
      μₗ_unitality := fun m => μᵣ_unitality G m }
  let _ : HasRightDual (MonoidalOpposite.mop c) :=
    { rightDual := MonoidalOpposite.mop (ᘁc), exact := mopExactPairing (ᘁc) c }
  exact isIso_μₗ (C := Cᴹᵒᵖ) G (MonoidalOpposite.mop c) m

/-- An oplax right lineator at an object with a right dual is invertible. -/
theorem isIso_δᵣ_of_hasRightDual (G : M ⥤ N) [G.OplaxRightLinear C] (m : M) (c : C)
    [HasRightDual c] : IsIso (δᵣ G m c) := by
  let _ : G.OplaxLeftLinear Cᴹᵒᵖ :=
    { δₗ := fun c m => δᵣ G m c.unmop
      δₗ_naturality_left := fun f m => δᵣ_naturality_right G m f.unmop
      δₗ_naturality_right := fun c _ _ f => δᵣ_naturality_left G f c.unmop
      δₗ_associativity := fun c c' m => δᵣ_associativity G m c'.unmop c.unmop
      δₗ_unitality_inv := fun m => δᵣ_unitality_inv G m }
  let _ : HasLeftDual (MonoidalOpposite.mop c) :=
    { leftDual := MonoidalOpposite.mop cᘁ, exact := mopExactPairing c cᘁ }
  exact isIso_δₗ (C := Cᴹᵒᵖ) G (MonoidalOpposite.mop c) m

end Canon
