/-
Isomorphisms of fat graphs and the homeomorphisms of their spaces.
-/
import Canon.Lemmas.Surface.FatGraph.Space

/-!
# Relabelling fat graphs

A bijection of the darts which commutes with rotation and reversal carries intervals to intervals
and strips to strips.  For a graph without marked vertices the inclusion of its darts into the
blown up graph is such a bijection.

* `Surface.FatGraph.relabelSpace`, `Surface.FatGraph.relabelThickening`: the homeomorphisms.
* `Surface.FatGraph.blowUpEquiv`: the darts of the blow-up of an unmarked graph.
* `Surface.FatGraph.blowUpHomeomorph`: its thickening is that of the graph.
-/

noncomputable section

open unitInterval

namespace Surface

namespace FatGraph

variable {G H : FatGraph} (e : G.Dart ≃ H.Dart) (hσ : ∀ d, e (G.σ d) = H.σ (e d))
  (hτ : ∀ d, e (G.τ d) = H.τ (e d))

include hσ hτ

/-- An isomorphism commutes with the successor along the boundary. -/
theorem relabel_next (d : G.Dart) : e (G.next d) = H.next (e d) := by
  rw [next, next, hσ, hτ]

omit hσ in
/-- The inverse of a map commuting with reversal commutes with it. -/
theorem relabel_symm_τ (d : H.Dart) : e.symm (H.τ d) = G.τ (e.symm d) := by
  rw [Equiv.symm_apply_eq, hτ, e.apply_symm_apply]

omit hτ in
/-- The inverse of a map commuting with rotation commutes with it. -/
theorem relabel_symm_σ (d : H.Dart) : e.symm (H.σ d) = G.σ (e.symm d) := by
  rw [Equiv.symm_apply_eq, hσ, e.apply_symm_apply]

/-- The homeomorphism of graphs of an isomorphism of fat graphs. -/
def relabelSpace : G.Space ≃ₜ H.Space where
  toFun := Quot.map (fun p => (e p.1, p.2)) fun _ _ h => by
    cases h with
    | rev d t => rw [hτ]; exact .rev _ t
    | vertex d => rw [hσ]; exact .vertex _
  invFun := Quot.map (fun p => (e.symm p.1, p.2)) fun _ _ h => by
    cases h with
    | rev d t => rw [relabel_symm_τ e hτ]; exact .rev _ t
    | vertex d => rw [relabel_symm_σ e hσ]; exact .vertex _
  left_inv := by rintro ⟨d, t⟩; exact congrArg (Space.mk · t) (e.symm_apply_apply d)
  right_inv := by rintro ⟨d, t⟩; exact congrArg (Space.mk · t) (e.apply_symm_apply d)
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp
    ((continuous_of_discreteTopology.comp continuous_fst).prodMk continuous_snd))
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp
    ((continuous_of_discreteTopology.comp continuous_fst).prodMk continuous_snd))

/-- The homeomorphism of thickenings of an isomorphism of fat graphs. -/
def relabelThickening : G.Thickening ≃ₜ H.Thickening where
  toFun := Quot.map (fun p => (e p.1, p.2)) fun _ _ h => by
    cases h with
    | bottom d t => rw [hτ]; exact .bottom _ t
    | side d y => rw [relabel_next e hσ hτ]; exact .side _ y
  invFun := Quot.map (fun p => (e.symm p.1, p.2)) fun _ _ h => by
    cases h with
    | bottom d t => rw [relabel_symm_τ e hτ]; exact .bottom _ t
    | side d y =>
      rw [relabel_next e.symm (relabel_symm_σ e hσ) (relabel_symm_τ e hτ)]
      exact .side _ y
  left_inv := by rintro ⟨d, t, y⟩; exact congrArg (Thickening.mk · t y) (e.symm_apply_apply d)
  right_inv := by rintro ⟨d, t, y⟩; exact congrArg (Thickening.mk · t y) (e.apply_symm_apply d)
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp
    ((continuous_of_discreteTopology.comp continuous_fst).prodMk continuous_snd))
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp
    ((continuous_of_discreteTopology.comp continuous_fst).prodMk continuous_snd))

/-- The point of a dart goes to the point of its image. -/
theorem relabelSpace_mk (d : G.Dart) (t : I) :
    relabelSpace e hσ hτ (Space.mk d t) = Space.mk (e d) t :=
  rfl

/-- The two homeomorphisms agree on the graph. -/
theorem relabelThickening_toThickening (x : G.Space) :
    relabelThickening e hσ hτ (G.toThickening x) =
      H.toThickening (relabelSpace e hσ hτ x) := by
  induction x using Quot.ind with
  | mk p => rfl

omit hσ hτ

/-- The darts of the blow-up of a graph without marked vertices are those of the graph. -/
def blowUpEquiv (hG : G.marked = ∅) : G.Dart ≃ G.blowUp.Dart :=
  haveI : IsEmpty ({d // d ∈ G.marked} × Bool) :=
    ⟨fun p => (Set.eq_empty_iff_forall_notMem.1 hG) p.1.1 p.1.2⟩
  (Equiv.sumEmpty G.Dart ({d // d ∈ G.marked} × Bool)).symm

/-- The blow-up of a graph without marked vertices keeps the rotation. -/
theorem blowUpEquiv_σ (hG : G.marked = ∅) (d : G.Dart) :
    blowUpEquiv hG (G.σ d) = G.blowUp.σ (blowUpEquiv hG d) :=
  show Sum.inl (G.σ d) = G.blowUp.σ (Sum.inl d) by
    classical
    change Sum.inl (G.σ d) =
      (if h : d ∈ G.marked then Sum.inr (⟨d, h⟩, true) else Sum.inl (G.σ d) :
        G.Dart ⊕ ({d // d ∈ G.marked} × Bool))
    rw [dif_neg ((Set.eq_empty_iff_forall_notMem.1 hG) d)]

/-- The blow-up of a graph without marked vertices keeps the reversal. -/
theorem blowUpEquiv_τ (hG : G.marked = ∅) (d : G.Dart) :
    blowUpEquiv hG (G.τ d) = G.blowUp.τ (blowUpEquiv hG d) :=
  rfl

/-- The thickening of the blow-up of a graph without marked vertices is that of the graph. -/
def blowUpHomeomorph (hG : G.marked = ∅) : G.blowUp.Thickening ≃ₜ G.Thickening :=
  (relabelThickening (blowUpEquiv hG) (blowUpEquiv_σ hG) (blowUpEquiv_τ hG)).symm

end FatGraph

end Surface

end
