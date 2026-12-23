/-
The parameters of the covers by model curves, counted.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Perturbation.Dimension
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Orders
import Canon.Lemmas.StableMappingClass.Moduli.Necks.Count

/-!
# Counting parameters

For a stable curve of genus `g` with `n` marks and a cover normalised by discs, with `N` poles:
the cover has `2 N + 2 (g - 1) - 2 · nodes` critical points, and with enough poles on each
component the functions on the curve with at most simple poles at them form a space of dimension
`N + 1 - g`.  So the parameters of the model covers, one for each critical point, two for each
node and one for each mark, are `3 g - 3 + n` more than the parameters of a function of this
space with moving poles, `2 N + 1 - g` in number.

## Main results

* `StableMappingClass.Moduli.CoverDiscs.Normalises.crit_eq_of_genus`.
* `StableMappingClass.Moduli.CoverDiscs.Normalises.finrank_polarFunctions_add_genus`.
* `StableMappingClass.Moduli.CoverDiscs.Normalises.parameter_count`.
-/

open Set RiemannSurface Module
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {C : StableNodalCurve g n}

/-- **The number of critical points of a normalised cover.** -/
theorem CoverDiscs.Normalises.crit_eq_of_genus {F : CoverDiscs C} {f : C.carrier → ℂ}
    {P : Finset C.carrier} {r : ℂ} (hF : F.Normalises f P r) :
    (F.crit : ℤ) + 2 * C.nodes + 2 = 2 * P.card + 2 * g := by
  classical
  set c : Fin F.crit → C.carrier := fun j => F.center (.inl (.inl j))
  have hc : Function.Injective c := fun i j h => by
    simpa using F.center_injective h
  have h := card_critical_of_stableNodalCurve C (Q := Finset.univ.image c)
    hF.mdifferentiableAt hF.order_pole ?_ ?_ ?_
  · rw [Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin] at h
    omega
  · refine Finset.disjoint_left.2 fun x hx hxP => ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact hF.pole_notMem _ hxP (.inl (.inl j)) ⟨0, by simp, rfl⟩
  · intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact (hF.ramification_center j).1
  · exact fun x hxP hxQ => hF.regular x hxP fun j h => hxQ (by simp [c, h])

/-- **The functions with simple poles at the poles of a normalised cover**, counted: with enough
poles on every component they form a space of dimension `N + 1 - g`. -/
theorem CoverDiscs.Normalises.finrank_polarFunctions_add_genus {F : CoverDiscs C}
    {f : C.carrier → ℂ} {P : Finset C.carrier} {r : ℂ} (hF : F.Normalises f P r)
    (hmany : ∀ x, 2 * finrank ℂ (holomorphicOneForms C.carrier) + 1 + 2 * C.nodes ≤
      ((P : Set C.carrier) ∩ connectedComponent x).ncard) :
    finrank ℂ (polarFunctions C.node fun p : P => (p : C.carrier)) + g = P.card + 1 := by
  rw [Moduli.finrank_polarFunctions_add_genus C (p := fun p : P => (p : C.carrier))
    Subtype.val_injective (fun p => ?_) fun x => by simpa using hmany x, Fintype.card_coe]
  rintro (⟨k, hk⟩ | ⟨k, hk⟩)
  · exact hF.pole_notMem _ p.2 (.inl (.inr (k, false)))
      ⟨0, by simp, by rw [F.coord_branch]; simpa using hk⟩
  · exact hF.pole_notMem _ p.2 (.inl (.inr (k, true)))
      ⟨0, by simp, by rw [F.coord_branch]; simpa using hk⟩

/-- **The dimension identity.** -/
theorem CoverDiscs.Normalises.parameter_count {F : CoverDiscs C} {f : C.carrier → ℂ}
    {P : Finset C.carrier} {r : ℂ} (hF : F.Normalises f P r)
    (hmany : ∀ x, 2 * finrank ℂ (holomorphicOneForms C.carrier) + 1 + 2 * C.nodes ≤
      ((P : Set C.carrier) ∩ connectedComponent x).ncard) :
    (3 * (g : ℤ) - 3 + n) +
        (P.card + finrank ℂ (polarFunctions C.node (Subtype.val : P → C.carrier))) =
      F.crit + 2 * C.nodes + n := by
  have h1 := hF.crit_eq_of_genus
  have h2 : finrank ℂ (polarFunctions C.node (Subtype.val : P → C.carrier)) + g = P.card + 1 :=
    hF.finrank_polarFunctions_add_genus hmany
  omega

end StableMappingClass.Moduli
