/-
Counting special points component by component.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Orders
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Ramification
import Canon.Lemmas.StableMappingClass.Moduli.Maps.DisjointUnion

/-!
# The Euler characteristic of a component by special points

Twice the genus less two is the degree of the differential of the cover.  With the marks and
branches added, every component of a model curve gets `-2` for each pole, `1` for each cut disc
and `1` for each mark that it contains.

## Main results

* `finsum_mem_ramification`: the degree of `df` on a component is twice its genus less two.
* `finsum_mem_component_eq_sum`, `sum_card_fiber`.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- The degree of the differential of a function with finitely many poles is, on every
component of a compact Riemann surface, twice the genus less two. -/
theorem finsum_mem_ramification {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [CompactSpace X] {f : X → ℂ} {P : Finset X}
    (hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hneg : ∀ p ∈ P, RiemannSurface.order f p < 0)
    (hne : ∀ x, RiemannSurface.order (fun y => f y - f x) x ≠ ⊤) (x₀ : X) :
    ∑ᶠ x ∈ connectedComponent x₀, ramification f x =
      2 * (Surface.genus (connectedComponent x₀) : ℤ) - 2 :=
  finsum_mem_order_sub_one hhol hneg x₀ fun x _ => hne x

variable {X : Type*} [TopologicalSpace X]

open scoped Classical in
/-- A function given by weights at indexed points, summed over a component. -/
theorem finsum_mem_component_eq_sum {S : Type*} [Fintype S] (pt : S → X) (v : S → ℤ) (h : X → ℤ)
    (hh : ∀ x, h x = ∑ i with pt i = x, v i) (x₀ : X) :
    ∑ᶠ x ∈ connectedComponent x₀, h x =
      ∑ i with ConnectedComponents.mk (pt i) = ConnectedComponents.mk x₀, v i := by
  set T := ((Finset.univ : Finset S).image pt).filter (· ∈ connectedComponent x₀)
  have hsupp : connectedComponent x₀ ∩ support h = ↑T ∩ support h := by
    ext x
    simp only [T, mem_inter_iff, Function.mem_support, Finset.coe_filter, Finset.mem_image,
      Finset.mem_univ, true_and, mem_ofPred_eq]
    refine ⟨fun ⟨hx, h0⟩ => ⟨⟨?_, hx⟩, h0⟩, fun hx => ⟨hx.1.2, hx.2⟩⟩
    by_contra hno
    refine h0 ((hh x).trans (Finset.sum_eq_zero fun i hi => ?_))
    exact absurd ⟨i, (Finset.mem_filter.1 hi).2⟩ hno
  rw [finsum_mem_eq_sum_of_inter_support_eq _ hsupp]
  rw [← Finset.sum_fiberwise_of_maps_to (t := T) (g := pt)
    (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
      ConnectedComponents.coe_eq_coe'.1 (Finset.mem_filter.1 hi).2⟩) v]
  refine Finset.sum_congr rfl fun x hx => (hh x).trans (Finset.sum_congr ?_ fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_and_self]
  rintro rfl
  exact ConnectedComponents.coe_eq_coe'.2 (Finset.mem_filter.1 hx).2

open scoped Classical in
/-- A number of points is a sum of ones. -/
theorem natCard_eq_sum_ite {S : Type*} [Fintype S] (p : S → Prop) :
    (Nat.card {i // p i} : ℤ) = ∑ i, if p i then 1 else 0 := by
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

open scoped Classical in
/-- The sizes of the fibres of a map to a finite type add up. -/
theorem sum_card_fiber {S K : Type*} [Finite S] [Fintype K] (φ : S → K) :
    ∑ k, Nat.card {i // φ i = k} = Nat.card S := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv φ)

end StableMappingClass.Moduli
