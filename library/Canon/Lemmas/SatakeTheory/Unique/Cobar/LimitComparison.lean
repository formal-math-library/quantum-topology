import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.Limits.LimitHomotopyCategory

/-!
# Limits of equivalent diagrams

Limits of naturally equivalent diagrams in a quasicategory are equivalent.

## Main result

* `SatakeTheory.exists_isInvertibleEdge_of_isFinalCone`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (cls)

namespace SatakeTheory

variable {K D : SSet.{u}} [Quasicategory D] {p p' : K ⟶ D}

/-- **Limits of naturally equivalent diagrams are equivalent.** -/
theorem exists_isInvertibleEdge_of_isFinalCone (hp : AreNaturallyEquivalent p p')
    {h h' : K ⊗ Δ[1] ⟶ D} {x x' : D _⦋0⦌} (h₀ : ι₀ ≫ h = SSet.const x) (h₁ : ι₁ ≫ h = p)
    (h₀' : ι₀ ≫ h' = SSet.const x') (h₁' : ι₁ ≫ h' = p') (hh : IsFinalCone h x)
    (hh' : IsFinalCone h' x') : ∃ e : Edge x x', InfinityCat.IsInvertibleEdge e := by
  obtain ⟨W, W₀, W₁, hW⟩ := hp
  have := MapEdge.isIso_cls W W₀ W₁ hW
  obtain ⟨a, ha⟩ := hh'.exists_constCls_comp_cls_eq h₀' h₁' (cls h h₀ h₁ ≫ cls W W₀ W₁)
  obtain ⟨b, hb⟩ := hh.exists_constCls_comp_cls_eq h₀ h₁ (cls h' h₀' h₁' ≫ inv (cls W W₀ W₁))
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated)
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk b.toTruncated ≫ HomotopyCategory.homMk a.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff a b c).2 hc.symm
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff b a d).2 hd.symm
  have ec := hh.homMk_eq_of_constCls_comp_eq h₀ h₁ c (Edge.id _) (by
    rw [← constCls_comp s, constCls_id, Category.id_comp, Category.assoc, hb, ← Category.assoc, ha,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id])
  have ed := hh'.homMk_eq_of_constCls_comp_eq h₀' h₁' d (Edge.id _) (by
    rw [← constCls_comp t, constCls_id, Category.id_comp, Category.assoc, ha, ← Category.assoc, hb,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id])
  exact ⟨a, (isInvertibleEdge_iff_isIso_class a).2 ⟨HomotopyCategory.homMk b.toTruncated,
    hc.symm.trans (ec.trans (HomotopyCategory.homMk_id _)),
    hd.symm.trans (ed.trans (HomotopyCategory.homMk_id _))⟩⟩

end SatakeTheory
