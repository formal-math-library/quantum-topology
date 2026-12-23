import Canon.Lemmas.MainEquivalence.HighestParts.SimpleValues
import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Contravariant functors on a part of a semisimple category

Additive contravariant functors on a part of a semisimple category that contains the summands of its
objects are isomorphic if they agree on simple objects.

## Main result

* `MainEquivalence.nonempty_iso_of_simple_op`
-/

universe w v u v' u'

open CategoryTheory Opposite TensorCat

namespace MainEquivalence

/-- **Contravariant linear functors on a part of a semisimple category** are isomorphic when their
values at simple objects are. -/
theorem nonempty_iso_of_simple_op {k : Type w} [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [IsLocallyFinite k C] [IsSemisimple C]
    {P : ObjectProperty C} (hP : ∀ {V W : C} (i : W ⟶ V) (r : V ⟶ W), i ≫ r = 𝟙 W → P V → P W)
    {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] {F G : P.FullSubcategoryᵒᵖ ⥤ D}
    [F.Additive] [G.Additive]
    (h : ∀ V : P.FullSubcategory, Simple V.obj → Nonempty (F.obj (op V) ≅ G.obj (op V)))
    (hF : ∀ (V : P.FullSubcategory) (c : k), F.map (P.homMk (c • 𝟙 V.obj)).op = c • 𝟙 _)
    (hG : ∀ (V : P.FullSubcategory) (c : k), G.map (P.homMk (c • 𝟙 V.obj)).op = c • 𝟙 _) :
    Nonempty (F ≅ G) := by
  obtain ⟨i⟩ := nonempty_iso_of_simple (k := k) hP (F := F.rightOp) (G := G.rightOp)
    (fun V hV => (h V hV).map fun e => e.symm.op) fun V c t => Quiver.Hom.unop_inj (by
      let s : G.obj (op V) ⟶ F.obj (op V) := t.unop
      change s ≫ F.map _ = G.map _ ≫ s
      rw [hF, hG, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp])
  exact ⟨NatIso.ofComponents (fun V => (i.app V.unop).unop.symm) fun f =>
    congrArg Quiver.Hom.unop (i.inv.naturality f.unop).symm⟩

end MainEquivalence
