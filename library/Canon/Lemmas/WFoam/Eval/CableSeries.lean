import Canon.Lemmas.WFoam.Eval.Series
import Canon.Lemmas.WFoam.StrandMap.Cable

/-!
# Cabling of series of arrow diagrams on strands

Cabling keeps the number of arrows, so it acts on the completed algebras.

## Main definitions

* `WFoamB.ArrowAlgebra.cableSeries`: cabling, on series.
-/

namespace WFoamB

namespace ArrowAlgebra

variable (K : Type*) [Field K] {n m k : ℕ}

/-- Cabling along `f`, on series. -/
noncomputable def cableSeries (f : Fin m → Fin n) : Series K n →ₐ[K] Series K m :=
  GradedCompletion.map (cable K f) fun d _ hx => cable_mem_degreePart f d hx

variable {K}

theorem component_cableSeries (f : Fin m → Fin n) (d : ℕ) (X : Series K n) :
    GradedCompletion.component (degreePart K m) d (cableSeries K f X) =
      cable K f (GradedCompletion.component (degreePart K n) d X) :=
  GradedCompletion.component_map _ _ d X

/-- Cabling along the identity changes nothing. -/
theorem cableSeries_id (X : Series K n) : cableSeries K (fun i : Fin n => i) X = X := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_cableSeries, cable_id]

/-- Cabling twice is cabling along the composite. -/
theorem cableSeries_cableSeries (f : Fin m → Fin n) (g : Fin k → Fin m) (X : Series K n) :
    cableSeries K g (cableSeries K f X) = cableSeries K (f ∘ g) X := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_cableSeries, component_cableSeries, component_cableSeries, cable_cable]

/-- Cabling commutes with placing series, along a pullback square. -/
theorem cableSeries_placeSeries {p q : ℕ} {h : Fin p → Fin n} (hh : Function.Injective h)
    {h' : Fin q → Fin m} (hh' : Function.Injective h') (f : Fin m → Fin n) (f' : Fin q → Fin p)
    (hcomm : ∀ r, f (h' r) = h (f' r)) (hpb : ∀ j i, f j = h i → ∃ r, h' r = j)
    (X : Series K p) :
    cableSeries K f (placeSeries K h hh X) = placeSeries K h' hh' (cableSeries K f' X) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_cableSeries, component_placeSeries, component_placeSeries, component_cableSeries,
    cable_placeHom hh hh' f f' hcomm hpb]

end ArrowAlgebra

end WFoamB
