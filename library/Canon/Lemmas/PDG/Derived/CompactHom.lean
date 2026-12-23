import Canon.Lemmas.PDG.Derived.Compact
import Mathlib.Algebra.DirectSum.Basic

/-!
# Compact objects and direct sums

In an additive category with coproducts an object is compact exactly when the functor that it
represents commutes with direct sums: `PDG.isCompact_iff_commutes`.
-/

open CategoryTheory Limits

namespace PDG

universe u w v

open Classical in
/-- **`Hom(X, -)` commutes with direct sums.**  An object `X` of an additive category with
coproducts is compact if and only if, for every family `Y`, the map from the direct sum of the
groups `Hom(X, Y i)` to `Hom(X, ⨁ Y)` is bijective. -/
theorem isCompact_iff_commutes {C : Type v} [Category.{w} C] [Preadditive C] [HasCoproducts.{u} C]
    (X : C) : IsCompact.{u} X ↔ ∀ (ι : Type u) (Y : ι → C), Function.Bijective
      (DirectSum.toAddMonoid fun i => Preadditive.rightComp X (Sigma.ι Y i)) := by
  rw [isCompact_iff_exists_sigma]
  refine forall₂_congr fun ι Y => ?_
  set φ := DirectSum.toAddMonoid fun i => Preadditive.rightComp X (Sigma.ι Y i)
  have hφ (i : ι) (a : X ⟶ Y i) : φ (DirectSum.of _ i a) = a ≫ Sigma.ι Y i :=
    DirectSum.toAddMonoid_of _ _ _
  have hinj : Function.Injective φ := fun x y h => DFinsupp.ext fun j => by
    have e : (Preadditive.rightComp X (Sigma.π Y j)).comp φ = DFinsupp.evalAddMonoidHom j := by
      refine DirectSum.addHom_ext fun i a => ?_
      change φ _ ≫ _ = (DFinsupp.single i a : Π₀ i, X ⟶ Y i) j
      rw [hφ, Category.assoc]
      rcases eq_or_ne i j with rfl | hij
      · simp
      · rw [Sigma.ι_π_of_ne Y hij, comp_zero, DFinsupp.single_eq_of_ne hij.symm]
    exact (DFunLike.congr_fun e x).symm.trans
      ((congrArg (· ≫ Sigma.π Y j) h).trans (DFunLike.congr_fun e y))
  refine ⟨fun h => ⟨hinj, fun f => ?_⟩, fun h f => ?_⟩
  · obtain ⟨s, g, rfl⟩ := h f
    refine ⟨∑ i ∈ s, DirectSum.of _ i
      ((g ≫ Sigma.desc fun i : s => Sigma.ι Y i) ≫ Sigma.π Y i), ?_⟩
    simp only [map_sum, hφ, Category.assoc, ← Preadditive.comp_sum]
    congr 1
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [Sigma.ι_desc_assoc, Sigma.ι_desc, Preadditive.comp_sum, Finset.sum_eq_single i.1]
    · simp
    · intro j _ hj
      rw [← Category.assoc, Sigma.ι_π_of_ne Y hj.symm, zero_comp]
    · exact fun hi => (hi i.2).elim
  · obtain ⟨x, rfl⟩ := h.2 f
    refine ⟨x.support, exists_factor_of_comp_proj_eq_zero Y x.support _ ?_⟩
    rw [← DirectSum.sum_support_of x, map_sum, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hφ, Category.assoc, Sigma.ι_desc, DirectSum.sum_support_of, if_pos hi, comp_zero]

end PDG
