import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.Twist
import Canon.Other.Proofs.Lemmas.FiniteType.TopologicallyFreeBraiding
import Canon.Other.Proofs.Algebra.CompletedTensorPower

/-!
# Calculus of maps of legs

Maps of legs compose, keep invariance, and their images commute when every leg of the one is
either apart from the other or takes in all of it and that element is invariant.

## Main statements

* `Canon.FiniteType.EnvelopingPower.legMap_legMap`: maps of legs compose.
* `Canon.FiniteType.EnvelopingPower.IsInvariant.legMap`: maps of legs keep invariance.
* `Canon.FiniteType.commute_legMapSeries`: the criterion for images to commute, for series.
-/

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType

open EnvelopingPower

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g] {a b c n : ℕ}

namespace EnvelopingPower

/-- Algebra maps out of a tensor power that agree on the legs are equal. -/
theorem algHom_ext_leg {B : Type*} [Ring B] [Algebra k B] {φ ψ : EnvelopingPower k g n →ₐ[k] B}
    (h : ∀ i x, φ (leg i x) = ψ (leg i x)) : φ = ψ :=
  PiTensorProduct.algHom_ext fun i ↦ UniversalEnvelopingAlgebra.hom_ext k
    (LieHom.ext fun x ↦ h i x)

/-- A map of legs sends a leg to the sum of the legs over it. -/
theorem legMap_apply_leg (f : Fin b → Option (Fin a)) (i : Fin a) (x : g) :
    legMap f (leg (k := k) i x) = ∑ j with f j = some i, leg j x := by
  rw [legMap, lift_leg, legFibre_apply]

/-- Two maps of legs in succession are the map of legs of the composite. -/
theorem legMap_legMap (f : Fin b → Option (Fin a)) (h : Fin c → Option (Fin b))
    (u : EnvelopingPower k g a) :
    legMap h (legMap f u) = legMap (fun j ↦ (h j).bind f) u := by
  refine AlgHom.congr_fun (φ₁ := (legMap h).comp (legMap f))
    (algHom_ext_leg fun i x ↦ ?_) u
  simp only [AlgHom.comp_apply, legMap_apply_leg, map_sum]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h j with _ | l <;> simp
  · intro p _ q _ hpq
    simp only [Function.onFun, Finset.disjoint_filter]
    intro j _ hp hq
    exact hpq (Option.some_injective _ (hp.symm.trans hq))

/-- The identity map of legs. -/
theorem legMap_some_apply (u : EnvelopingPower k g n) :
    legMap (k := k) (g := g) (some : Fin n → _) u = u := by
  have h : legMap (k := k) (g := g) (some : Fin n → _) = AlgHom.id k (EnvelopingPower k g n) :=
    algHom_ext_leg fun i x ↦ by
      rw [legMap_apply_leg, AlgHom.id_apply,
        show Finset.univ.filter (fun j : Fin n ↦ some j = some i) = {i} by ext j; simp,
        Finset.sum_singleton]
  rw [h, AlgHom.id_apply]

/-- What commutes with all legs over the image of a map of legs commutes with that image. -/
theorem commute_legMap_of_leg {z : EnvelopingPower k g b} (f : Fin b → Option (Fin a))
    (h : ∀ i x, Commute z (∑ j with f j = some i, leg j x)) (u : EnvelopingPower k g a) :
    Commute z (legMap f u) := by
  have hu : u ∈ Algebra.adjoin k (Set.range fun p : Fin a × g ↦ leg (k := k) p.1 p.2) := by
    rw [BraidedPair.adjoin_leg]; trivial
  induction hu using Algebra.adjoin_induction with
  | mem _ hp =>
    obtain ⟨⟨i, x⟩, rfl⟩ := hp
    rw [legMap_apply_leg]
    exact h i x
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right r _
  | add u w _ _ hu hw => rw [map_add]; exact hu.add_right hw
  | mul u w _ _ hu hw => rw [map_mul]; exact hu.mul_right hw

/-- An element on some legs commutes with the other legs. -/
theorem commute_legMap_leg (f : Fin b → Option (Fin a)) {j : Fin b} (hj : f j = none)
    (u : EnvelopingPower k g a) (x : g) : Commute (leg (k := k) j x) (legMap f u) :=
  commute_legMap_of_leg f (fun i y ↦ Commute.sum_right _ _ _ fun l hl ↦ commute_leg (by
    rintro rfl
    exact Option.some_ne_none i ((Finset.mem_filter.1 hl).2.symm.trans hj)) x y) u

/-- An invariant element commutes with every sum of legs that takes in all legs it occupies. -/
theorem IsInvariant.commute_sum_leg {u : EnvelopingPower k g a} (hu : IsInvariant u)
    (f : Fin b → Option (Fin a)) (S : Finset (Fin b)) (hS : ∀ j, f j ≠ none → j ∈ S) (x : g) :
    Commute (∑ j ∈ S, leg (k := k) j x) (legMap f u) := by
  have hsum : ∑ j with f j ≠ none, leg (k := k) j x = legMap f (∑ i, leg i x) := by
    simp only [map_sum, legMap_apply_leg]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp [Option.ne_none_iff_exists']
    · intro p _ q _ hpq
      simp only [Function.onFun, Finset.disjoint_filter]
      intro j _ hp hq
      exact hpq (Option.some_injective _ (hp.symm.trans hq))
  rw [← Finset.sum_sdiff (s₁ := Finset.univ.filter fun j ↦ f j ≠ none) (s₂ := S)
    fun j hj ↦ hS j (Finset.mem_filter.1 hj).2, hsum]
  refine Commute.add_left (Commute.sum_left _ _ _ fun j hj ↦ commute_legMap_leg f ?_ u x)
    ((hu x).map (legMap f))
  simpa using (Finset.mem_sdiff.1 hj).2

/-- Maps of legs keep invariance. -/
theorem IsInvariant.legMap {u : EnvelopingPower k g a} (hu : IsInvariant u)
    (f : Fin b → Option (Fin a)) : IsInvariant (EnvelopingPower.legMap f u) :=
  fun x ↦ hu.commute_sum_leg f Finset.univ (fun _ _ ↦ Finset.mem_univ _) x

/-- Images of maps of legs commute if each leg of the second is apart from the first or takes in
all of it, the element in the first being invariant. -/
theorem IsInvariant.commute_legMap {u : EnvelopingPower k g a} (hu : IsInvariant u)
    (f : Fin c → Option (Fin a)) (h : Fin c → Option (Fin b))
    (hfh : ∀ i, (∀ j, h j = some i → f j = none) ∨ ∀ j, f j ≠ none → h j = some i)
    (v : EnvelopingPower k g b) :
    Commute (EnvelopingPower.legMap f u) (EnvelopingPower.legMap h v) :=
  commute_legMap_of_leg h (fun i x ↦ by
    rcases hfh i with hd | hs
    · exact (Commute.sum_left _ _ _ fun j hj ↦
        commute_legMap_leg f (hd j (Finset.mem_filter.1 hj).2) u x).symm
    · exact (hu.commute_sum_leg f _
        (fun j hj ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, hs j hj⟩) x).symm) v

/-- Images in disjoint sets of legs commute. -/
theorem commute_legMap_of_disjoint (f : Fin c → Option (Fin a)) (h : Fin c → Option (Fin b))
    (hfh : ∀ j, f j = none ∨ h j = none) (u : EnvelopingPower k g a)
    (v : EnvelopingPower k g b) : Commute (legMap f u) (legMap h v) :=
  commute_legMap_of_leg h (fun i x ↦ (Commute.sum_left _ _ _ fun j hj ↦
    commute_legMap_leg f ((hfh j).resolve_right (by simp [(Finset.mem_filter.1 hj).2])) u x).symm)
    v

/-- Placing factors in legs is a map of legs. -/
theorem placeLegs_eq_legMap (σ : Fin a ↪ Fin b) (f : Fin b → Option (Fin a))
    (hf : ∀ j i, f j = some i ↔ σ i = j) (u : EnvelopingPower k g a) :
    placeLegs σ u = legMap f u := by
  refine AlgHom.congr_fun (φ₁ := placeLegs σ) (algHom_ext_leg fun i x ↦ ?_) u
  rw [legMap_apply_leg, show Finset.univ.filter (fun j ↦ f j = some i) = {σ i} by
    ext j; simp [hf, eq_comm], Finset.sum_singleton]
  exact tensorPowerLift_single _ _ i _

end EnvelopingPower

/-- Maps of legs on series compose. -/
theorem legMapSeries_legMapSeries (f : Fin b → Option (Fin a)) (h : Fin c → Option (Fin b))
    (u : PowerSeries (EnvelopingPower k g a)) :
    legMapSeries h (legMapSeries f u) = legMapSeries (fun j ↦ (h j).bind f) u :=
  PowerSeries.ext fun N ↦ by simp [legMapSeries, legMap_legMap]

/-- The identity map of legs on series. -/
theorem legMapSeries_some (u : PowerSeries (EnvelopingPower k g n)) :
    legMapSeries (k := k) (g := g) (some : Fin n → _) u = u :=
  PowerSeries.ext fun N ↦ by simp [legMapSeries, legMap_some_apply]

/-- Maps of legs on series keep invariance. -/
theorem IsInvariantSeries.legMapSeries {u : PowerSeries (EnvelopingPower k g a)}
    (hu : IsInvariantSeries u) (f : Fin b → Option (Fin a)) :
    IsInvariantSeries (FiniteType.legMapSeries f u) := fun N ↦ by
  simpa [FiniteType.legMapSeries] using (hu N).legMap f

/-- The criterion for images of maps of legs to commute, for series. -/
theorem commute_legMapSeries {u : PowerSeries (EnvelopingPower k g a)}
    (hu : IsInvariantSeries u) (f : Fin c → Option (Fin a)) (h : Fin c → Option (Fin b))
    (hfh : ∀ i, (∀ j, h j = some i → f j = none) ∨ ∀ j, f j ≠ none → h j = some i)
    (v : PowerSeries (EnvelopingPower k g b)) :
    Commute (legMapSeries f u) (legMapSeries h v) :=
  HAdic.commute_of_coeff fun i j ↦ by
    simpa [legMapSeries] using (hu i).commute_legMap f h hfh (PowerSeries.coeff j v)

/-- Series in disjoint sets of legs commute. -/
theorem commute_legMapSeries_of_disjoint (f : Fin c → Option (Fin a))
    (h : Fin c → Option (Fin b)) (hfh : ∀ j, f j = none ∨ h j = none)
    (u : PowerSeries (EnvelopingPower k g a)) (v : PowerSeries (EnvelopingPower k g b)) :
    Commute (legMapSeries f u) (legMapSeries h v) :=
  HAdic.commute_of_coeff fun i j ↦ by
    simpa [legMapSeries] using commute_legMap_of_disjoint f h hfh _ _

end Canon.FiniteType

end
