import Canon.Lemmas.OblomkovRozansky.ChartQuasiIso
import Mathlib.Data.ZMod.Basic

/-!
# The homology of a two-periodic complex and of the sum of its terms

A two-periodic complex `M 0 → M 1 → M 0` gives an endomorphism with square zero of the sum of its
terms.  A map of such complexes is bijective on the homology of the endomorphisms if and only if it
is bijective on cycles modulo boundaries in each degree.

## Main definitions

* `OblomkovRozansky.sumDifferential`: the endomorphism.

## Main results

* `OblomkovRozansky.bijective_sumMap_iff`: the comparison.
-/

noncomputable section

namespace OblomkovRozansky

variable {A : Type} [CommRing A] {M N : ZMod 2 → Type} [∀ i, AddCommGroup (M i)]
  [∀ i, Module A (M i)] [∀ i, AddCommGroup (N i)] [∀ i, Module A (N i)]
  {d : ∀ i j, M i →ₗ[A] M j} {e : ∀ i j, N i →ₗ[A] N j}

/-- The differential on the sum of the terms of a two-periodic complex. -/
def sumDifferential (d : ∀ i j, M i →ₗ[A] M j) : (∀ i, M i) →ₗ[A] ∀ i, M i :=
  LinearMap.pi fun i => d (i - 1) i ∘ₗ LinearMap.proj (i - 1)

theorem sumDifferential_apply (m : ∀ i, M i) {i j : ZMod 2} (h : i + 1 = j) :
    sumDifferential d m j = d i j (m i) := by
  obtain rfl := eq_sub_of_add_eq h
  rfl

theorem sumDifferential_eq_zero_iff {m : ∀ i, M i} :
    sumDifferential d m = 0 ↔ ∀ i, d i (i + 1) (m i) = 0 :=
  ⟨fun h i => (sumDifferential_apply m rfl).symm.trans (congrFun h _), fun h => funext fun j => by
    obtain ⟨i, rfl⟩ := (Equiv.addRight 1).surjective j
    exact (sumDifferential_apply m rfl).trans (h i)⟩

theorem sumDifferential_single {i j : ZMod 2} (h : i + 1 = j) (x : M i) :
    sumDifferential d (Pi.single i x) = Pi.single j (d i j x) := by
  funext k
  obtain rfl | hk := eq_or_ne k j
  · rw [sumDifferential_apply _ h, Pi.single_eq_same, Pi.single_eq_same]
  · rw [sumDifferential_apply _ (sub_add_cancel k 1), Pi.single_eq_of_ne hk, Pi.single_eq_of_ne,
      map_zero]
    exact fun hi => hk (by rw [← h, ← hi, sub_add_cancel])

/-- **A map of two-periodic complexes is bijective on the homology of the sum** if and only if in
each degree cycles that become boundaries are boundaries, and every cycle is homologous to the image
of one. -/
theorem bijective_sumMap_iff (f : ∀ i, M i →ₗ[A] N i)
    (hf : ∀ m, LinearMap.piMap f (sumDifferential d m) = sumDifferential e (LinearMap.piMap f m)) :
    Function.Bijective (endomorphismHomologyMap (LinearMap.piMap f) hf) ↔ ∀ i,
      (∀ z, e i (i + 1) z = 0 → ∃ x w, d i (i + 1) x = 0 ∧ z = f i x + e (i - 1) i w) ∧
        ∀ x w, d i (i + 1) x = 0 → f i x = e (i - 1) i w → ∃ y, x = d (i - 1) i y := by
  have shift {P : ZMod 2 → Type} (w : ∀ j, P (j - 1)) : ∃ w' : ∀ i, P i, ∀ j, w' (j - 1) = w j :=
    ⟨Equiv.piCongrLeft P (Equiv.subRight 1) w, Equiv.piCongrLeft_apply_apply P (Equiv.subRight 1) w⟩
  rw [bijective_endomorphismHomologyMap_iff]
  refine ⟨fun ⟨h1, h2⟩ i => ⟨fun z hz => ?_, fun x w hx hw => ?_⟩, fun h =>
    ⟨fun x z hx hz => ?_, fun y hy => ?_⟩⟩
  · obtain ⟨x, w, hx, hw⟩ := h2 (Pi.single i z) (by
      rw [sumDifferential_single rfl, hz, Pi.single_zero])
    exact ⟨x i, w (i - 1), sumDifferential_eq_zero_iff.1 hx i,
      (Pi.single_eq_same i z).symm.trans (congrFun hw i)⟩
  · obtain ⟨y, hy⟩ := h1 (Pi.single i x) (Pi.single (i - 1) w)
      (by rw [sumDifferential_single rfl, hx, Pi.single_zero]) (by
        rw [sumDifferential_single (sub_add_cancel i 1), ← hw]
        exact funext (Pi.apply_single (fun i => f i) (fun i => map_zero (f i)) i x))
    exact ⟨y (i - 1), (Pi.single_eq_same i x).symm.trans (congrFun hy i).symm⟩
  · choose y hy using fun i =>
      (h i).2 (x i) (z (i - 1)) (sumDifferential_eq_zero_iff.1 hx i) (congrFun hz i)
    obtain ⟨w, hw⟩ := shift y
    exact ⟨w, funext fun i => (congrArg (d (i - 1) i) (hw i)).trans (hy i).symm⟩
  · choose x w hx hw using fun i => (h i).1 (y i) (sumDifferential_eq_zero_iff.1 hy i)
    obtain ⟨w', hw'⟩ := shift w
    exact ⟨x, w', sumDifferential_eq_zero_iff.2 hx, funext fun i => (hw i).trans
      (congrArg (fun v => f i (x i) + e (i - 1) i v) (hw' i).symm)⟩

end OblomkovRozansky
