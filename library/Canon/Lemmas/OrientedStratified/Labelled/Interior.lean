/-
Equivalences of labelled bordisms from their interior.
-/
import Canon.Lemmas.OrientedStratified.GluingLaws
import Canon.Lemmas.OrientedStratified.Labelled.Basic

/-!
# Equivalences of labelled bordisms from their interior

A homeomorphism between two labelled bordisms that carries the collars to one another near the
boundary is an equivalence as soon as it respects strata and labels in the interior.

## Main result

* `OrientedStratified.LabelledBord.equiv_of_interior`
-/

open Set Filter Topology

universe u v

namespace OrientedStratified

variable {n : ℕ}

/-- A homeomorphism of bordisms that carries collars to collars near the boundary is an equivalence
if it respects the strata of the interior. -/
theorem Bord.isEquiv_of_interior {M N : Closed.{u} n} {W W' : Bord M N}
    {h : W.carrier ≃ₜ W'.carrier} (hi : ∀ x ∈ W.strat.interior, W.strat.IsIsoAt W'.strat h x)
    {δ : ℝ} (hδ : 0 < δ) (hin : ∀ p : M.carrier × (Ici 0 : Set ℝ), (p.2 : ℝ) < δ →
      h (W.inCollar.toFun p) = W'.inCollar.toFun p)
    (hout : ∀ p : N.carrier × (Ici 0 : Set ℝ), (p.2 : ℝ) < δ →
      h (W.outCollar.toFun p) = W'.outCollar.toFun p) : IsEquiv W W' h := by
  have hδ' : ∀ {A : Type u} [TopologicalSpace A] (y : A),
      ∀ᶠ p : A × (Ici 0 : Set ℝ) in 𝓝 (y, halfLineZero), (p.2 : ℝ) < δ := fun y =>
    (continuous_subtype_val.comp continuous_snd).continuousAt.eventually (gt_mem_nhds hδ)
  refine ⟨fun x => ?_, δ, hδ, hin, hout⟩
  by_cases hx : x ∈ W.strat.interior
  · exact hi x hx
  rcases W.boundary_eq.subset hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact (W.inCollar.isOrientedIsoAt _).2.of_comp_right (W.inCollar.isOrientedIsoAt _).map_nhds
      ((W'.inCollar.isOrientedIsoAt _).2.congr ((hδ' y).mono hin))
  · exact (W.outCollar.isOrientedIsoAt _).2.of_comp_right (W.outCollar.isOrientedIsoAt _).map_nhds
      ((W'.outCollar.isOrientedIsoAt _).2.congr ((hδ' y).mono hout))

/-- A homeomorphism of labelled bordisms that carries collars to collars near the boundary is an
equivalence if it respects the strata and labels of the interior. -/
theorem LabelledBord.equiv_of_interior {Λ : Type v} {M N : LabelledClosed.{u} Λ n}
    {W W' : LabelledBord M N} (h : W.carrier ≃ₜ W'.carrier)
    (hi : ∀ x ∈ W.strat.interior, W.strat.IsIsoAt W'.strat h x ∧ W'.label (h x) = W.label x)
    {δ : ℝ} (hδ : 0 < δ) (hin : ∀ p : M.carrier × (Ici 0 : Set ℝ), (p.2 : ℝ) < δ →
      h (W.inCollar.toFun p) = W'.inCollar.toFun p)
    (hout : ∀ p : N.carrier × (Ici 0 : Set ℝ), (p.2 : ℝ) < δ →
      h (W.outCollar.toFun p) = W'.outCollar.toFun p) : Equiv W W' := by
  refine ⟨h, Bord.isEquiv_of_interior (fun x hx => (hi x hx).1) hδ hin hout, fun x => ?_⟩
  by_cases hx : x ∈ W.strat.interior
  · exact (hi x hx).2
  rcases W.boundary_eq.subset hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact (congrArg W'.label (hin (y, halfLineZero) hδ)).trans
      ((W'.label_in _).trans (W.label_in (y, halfLineZero)).symm)
  · exact (congrArg W'.label (hout (y, halfLineZero) hδ)).trans
      ((W'.label_out _).trans (W.label_out (y, halfLineZero)).symm)

end OrientedStratified
