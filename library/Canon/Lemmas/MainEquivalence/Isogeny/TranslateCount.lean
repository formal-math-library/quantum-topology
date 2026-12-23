import Canon.Lemmas.MainEquivalence.Isogeny.ShiftCount
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Counting the terms of a sum of shifts by translates

Let `F` be an object of a linear category such that the maps from `F` to the objects of a class are
products of those from shifts of an object `E`.  If the identity of `F` is a sum of `n` maps through
images of `E` under equivalences that fix `F`, then there are at most `n` factors.

## Main results

* `MainEquivalence.natCard_le_of_sum_translates`: the bound.
* `MainEquivalence.sum_finrank_le_natCard`: graded spaces with one vector for each factor.
-/

open CategoryTheory

namespace MainEquivalence

section Graded

variable {K J : Type*} [Field K] {ν : J → ℤ} {V : ℤ → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module K (V i)]

/-- A graded space with one vector for each index has finitely many indices in degrees bounded
below, if it is finite in each degree and bounded above. -/
theorem finite_le_of_linearEquiv (t : ∀ i, Nonempty (V i ≃ₗ[K] ({j // ν j = -i} →₀ K)))
    (hV : ∀ i, Module.Finite K (V i)) (hb : ∃ b, ∀ i, b < i → ∀ c : V i, c = 0) (i : ℤ) :
    Finite {j // ν j ≤ i} := by
  obtain ⟨b, hb⟩ := hb
  refine ((Set.finite_Icc (-b) i).biUnion (t := fun m => {j | ν j = m}) fun m _ => ?_).subset
    fun j (hj : ν j ≤ i) => Set.mem_biUnion (x := ν j) ⟨?_, hj⟩ rfl
  · obtain ⟨e⟩ := t (-m)
    have := hV (-m)
    have : Finite {j // ν j = - -m} := (Module.finite_finsupp_self_iff.1 (.equiv e)).resolve_left
      (not_subsingleton K)
    rwa [neg_neg] at this
  · by_contra h
    obtain ⟨e⟩ := t (-ν j)
    have h₀ := hb (-ν j) (by lia) (e.symm (.single ⟨j, (neg_neg _).symm⟩ 1))
    exact one_ne_zero (Finsupp.single_eq_zero.1 (e.symm.map_eq_zero_iff.1 h₀))

/-- The dimension of a graded space with one vector for each index is at most their number. -/
theorem sum_finrank_le_natCard [Finite J]
    (t : ∀ i, Nonempty (V i ≃ₗ[K] ({j // ν j = -i} →₀ K))) (s : Finset ℤ) :
    ∑ i ∈ s, Module.finrank K (V i) ≤ Nat.card J := by
  classical
  let := Fintype.ofFinite J
  have h (i) : Module.finrank K (V i) = (Finset.univ.filter fun j => -ν j = i).card := by
    obtain ⟨e⟩ := t i
    rw [e.finrank_eq, Module.finrank_finsupp_self, Fintype.card_subtype]
    exact congrArg Finset.card (Finset.filter_congr fun j _ => by lia)
  simp_rw [h]
  rw [Finset.sum_card_fiberwise_eq_card_filter, Nat.card_eq_fintype_card]
  exact Finset.card_le_univ _

end Graded

variable {K C : Type*} [Field K] [Category* C] [Preadditive C] [Linear K C] [HasShift C ℤ] {n : ℕ}
  {E F x : C} {v : E ⟶ F} {T : Fin n → C ⥤ C} [∀ l, (T l).IsEquivalence] [∀ l, (T l).Additive]
  [∀ l, (T l).Linear K] [∀ l, (T l).CommShift ℤ] {g : ∀ l, F ⟶ (T l).obj E}
  {τ : ∀ l, (T l).obj F ≅ F}

/-- **Counting translates.** An object whose maps are products of those of shifts of `E` has at most
`n` factors, if its identity is a sum of `n` maps through translates of `E`. -/
theorem natCard_le_of_sum_translates (h : ∑ l, g l ≫ (T l).map v ≫ (τ l).hom = 𝟙 F)
    {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms] (hx : P x)
    (hP : ∀ l y, P ((T l).obj y) → P y) {J : Type*} {ν : J → ℤ} (hν : ∀ i, Finite {j // ν j ≤ i})
    (e : ∀ y, P y → ∀ i : ℤ, Nonempty ((F ⟶ y⟦i⟧) ≃ₗ[K] ∀ j, E ⟶ y⟦i - ν j⟧))
    (hf : ∀ i : ℤ, Module.Finite K (E ⟶ x⟦i⟧)) (hf' : Finite {i : ℤ // Nontrivial (E ⟶ x⟦i⟧)})
    (h₀ : ∃ i : ℤ, Nontrivial (E ⟶ x⟦i⟧)) : Finite J ∧ Nat.card J ≤ n := by
  let y (l) := (T l).objPreimage x
  let c (l) : (T l).obj (y l) ≅ x := (T l).objObjPreimageIso x
  -- maps to the preimages are maps from the translates
  let t (l) (A : C) (i : ℤ) : (A ⟶ (y l)⟦i⟧) ≃ₗ[K] ((T l).obj A ⟶ x⟦i⟧) :=
    LinearEquiv.ofBijective ((T l).mapLinearMap K) ⟨(T l).map_injective, (T l).map_surjective⟩ ≪≫ₗ
      Linear.homCongr K (Iso.refl _)
        (((T l).commShiftIso i).app _ ≪≫ (shiftFunctor C i).mapIso (c l))
  have hy (l) : P (y l) := hP l _ (P.prop_of_iso (c l).symm hx)
  refine natCard_le_of_linearEquiv_pi hν (V := fun i => E ⟶ x⟦i⟧) (W := fun l i => E ⟶ (y l)⟦i⟧) hf
    hf' h₀ (fun l i => ?_) fun i => ?_
  · obtain ⟨a⟩ := e _ (hy l) i
    obtain ⟨b⟩ := e x hx i
    exact ⟨a.symm ≪≫ₗ t l F i ≪≫ₗ Linear.homCongr K (τ l) (Iso.refl _) ≪≫ₗ b⟩
  · obtain ⟨b⟩ := e x hx i
    let f : (F ⟶ x⟦i⟧) →ₗ[K] ∀ l, E ⟶ (y l)⟦i⟧ := LinearMap.pi fun l =>
      (t l E i).symm.toLinearMap ∘ₗ Linear.leftComp K _ ((T l).map v ≫ (τ l).hom)
    refine ⟨f ∘ₗ b.symm.toLinearMap, Function.Injective.comp (g := f) ?_ b.symm.injective⟩
    refine (injective_iff_map_eq_zero f).2 fun w hw => ?_
    have hw' (l) : ((T l).map v ≫ (τ l).hom) ≫ w = 0 := (t l E i).symm.injective
      ((congrFun hw l).trans (map_zero _).symm)
    rw [← Category.id_comp w, ← h, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun l _ => by rw [Category.assoc, hw', Limits.comp_zero]

end MainEquivalence
