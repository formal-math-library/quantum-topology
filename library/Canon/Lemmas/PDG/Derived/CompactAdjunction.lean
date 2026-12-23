import Canon.Lemmas.PDG.Derived.Compact

/-!
# Compactness along adjunctions

A left adjoint takes compact objects to compact objects when its right adjoint preserves
coproducts (`PDG.IsCompact.map_leftAdjoint`), in particular when that is a left adjoint too.
-/

noncomputable section

open CategoryTheory Limits

namespace PDG

universe u w w' v v'

variable {C : Type v} [Category.{w} C] {D : Type v'} [Category.{w'} D]

/-- A left adjoint preserves compactness if its right adjoint preserves coproducts. -/
theorem IsCompact.map_leftAdjoint [HasCoproducts.{u} C] [HasCoproducts.{u} D] {L : C ⥤ D}
    {R : D ⥤ C} (adj : L ⊣ R) [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) R] {X : C}
    (h : IsCompact.{u} X) : IsCompact.{u} (L.obj X) := by
  rw [isCompact_iff_exists_sigma] at h ⊢
  intro ι Y f
  obtain ⟨s, g, hg⟩ := h ι (fun i => R.obj (Y i))
    (adj.homEquiv _ _ f ≫ inv (sigmaComparison R Y))
  refine ⟨s, (adj.homEquiv _ _).symm (g ≫ sigmaComparison R fun i : s => Y i), ?_⟩
  have hd : sigmaComparison R (fun i : s => Y i) ≫
      R.map (Limits.Sigma.desc fun i : s => Sigma.ι Y i) =
      Limits.Sigma.desc (fun i : s => Sigma.ι (fun i => R.obj (Y i)) i) ≫ sigmaComparison R Y :=
    Sigma.hom_ext _ _ fun i => by simp
  rw [← adj.homEquiv_naturality_right_symm, Equiv.symm_apply_eq, Category.assoc, hd,
    ← Category.assoc, hg, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end PDG
