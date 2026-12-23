import Canon.Lemmas.StableMappingClass.GroupCompletion.WeakEquivalence

/-!
# Cohomology over a field is dual to homology

Over a field a map that is injective in homology of a degree is surjective in cohomology of that
degree, and one that is surjective is injective. So isomorphisms in homology are isomorphisms in
cohomology.

## Main results

* `StableMappingClass.surjective_cohomologyMap_of_boundaries`,
  `StableMappingClass.injective_cohomologyMap_of_cycles`.
* `StableMappingClass.IsHomologyIso.bijective_cohomologyMap`.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace StableMappingClass

open Classifying

variable {k : Type u} [Field k] {X Y : SSet.{u}} (f : X ⟶ Y) {n : ℕ}

/-- A coboundary kills the cycles. -/
theorem IsCoboundary.linearCombination_eq_zero {a : X _⦋n⦌ → k} (ha : IsCoboundary a)
    {z : Chains k X n} (hz : IsCycle z) : Finsupp.linearCombination k a z = 0 := by
  cases n with
  | zero => rw [show a = 0 from ha]; simp
  | succ m =>
    obtain ⟨b, rfl⟩ := ha
    rw [linearCombination_coboundary, isCycle_succ_iff.1 hz, map_zero]

/-- A cocycle kills the boundaries. -/
theorem linearCombination_chainBoundary_eq_zero {a : X _⦋n⦌ → k} (ha : SSet.coboundary a = 0)
    (e : Chains k X (n + 1)) : Finsupp.linearCombination k a (chainBoundary n e) = 0 := by
  rw [← linearCombination_coboundary, ha]
  simp

/-- Over a field a functional on a subspace extends along a linear map, vanishing on a subspace
of the target, when it kills what is sent into that subspace. -/
theorem exists_functional_comp_eq {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (S : Submodule k M) (B : Submodule k N) (g : M →ₗ[k] N) (φ : M →ₗ[k] k)
    (h : ∀ z ∈ S, g z ∈ B → φ z = 0) :
    ∃ χ : N →ₗ[k] k, (∀ b ∈ B, χ b = 0) ∧ ∀ z ∈ S, χ (g z) = φ z := by
  let L : S →ₗ[k] N ⧸ B := B.mkQ ∘ₗ g ∘ₗ S.subtype
  have hker : LinearMap.ker L ≤ LinearMap.ker (φ ∘ₗ S.subtype) := fun z hz =>
    h z.1 z.2 ((Submodule.Quotient.mk_eq_zero B).1 hz)
  obtain ⟨χ, hχ⟩ := LinearMap.exists_extend
    ((LinearMap.ker L).liftQ (φ ∘ₗ S.subtype) hker ∘ₗ
      (LinearMap.quotKerEquivRange L).symm.toLinearMap)
  refine ⟨χ ∘ₗ B.mkQ, fun b hb => ?_, fun z hz => ?_⟩
  · rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero B).2 hb,
      map_zero]
  · refine (LinearMap.congr_fun hχ ⟨_, LinearMap.mem_range_self L ⟨z, hz⟩⟩).trans ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.quotKerEquivRange_symm_apply_image]
    rfl

/-- A map that only sends boundaries to boundaries is surjective in cohomology. -/
theorem surjective_cohomologyMap_of_boundaries
    (h : ∀ z : Chains k X n, IsCycle z → ∀ e, chainMap f n z = chainBoundary n e →
      ∃ e', z = chainBoundary n e') :
    Function.Surjective (cohomologyMap k f n) := by
  classical
  intro β
  obtain ⟨⟨a, ha⟩, rfl⟩ := classOf_surjective β
  obtain ⟨Zc, hZ⟩ : ∃ Zc : Submodule k (Chains k X n), ∀ z, z ∈ Zc ↔ IsCycle z := by
    cases n with
    | zero => exact ⟨⊤, fun _ => ⟨fun _ => trivial, fun _ => Submodule.mem_top⟩⟩
    | succ m => exact ⟨LinearMap.ker (chainBoundary m), fun _ => isCycle_succ_iff.symm⟩
  obtain ⟨χ, hB, hval⟩ := exists_functional_comp_eq Zc (LinearMap.range (chainBoundary n))
    (chainMap f n) (Finsupp.linearCombination k a) (by
      rintro z hz ⟨e, he⟩
      obtain ⟨e', rfl⟩ := h z ((hZ z).1 hz) e he.symm
      exact linearCombination_chainBoundary_eq_zero (mem_cocycles.1 ha) e')
  obtain ⟨c, hc⟩ := exists_cochain_of_functional χ
  have hcoc : SSet.coboundary c = 0 := coboundary_eq_zero_of_functional fun e =>
    (hc _).trans (hB _ ⟨e, rfl⟩)
  refine ⟨classOf ⟨c, mem_cocycles.2 hcoc⟩, ?_⟩
  rw [cohomologyMap_classOf, classOf_eq_iff, mem_coboundaries_iff]
  refine isCoboundary_of_cycles fun z hz => ?_
  have h₁ : Finsupp.linearCombination k (SSet.pullCochain f c) z =
      Finsupp.linearCombination k a z := by
    rw [linearCombination_pullCochain, hc]
    exact hval z ((hZ z).2 hz)
  change Finsupp.linearCombination k (SSet.pullCochain f c - a) z = 0
  have hlin : Finsupp.linearCombination k (SSet.pullCochain f c - a) z =
      Finsupp.linearCombination k (SSet.pullCochain f c) z -
        Finsupp.linearCombination k a z := by
    simp [Finsupp.linearCombination_apply, mul_sub, Finsupp.sum_sub]
  rw [hlin, h₁, sub_self]

/-- A map onto the cycles up to boundaries is injective in cohomology. -/
theorem injective_cohomologyMap_of_cycles
    (h : ∀ c : Chains k Y n, IsCycle c → ∃ z, IsCycle z ∧ ∃ e,
      c - chainMap f n z = chainBoundary n e) :
    Function.Injective (cohomologyMap k f n) := by
  refine (injective_iff_map_eq_zero _).2 fun α hα => ?_
  obtain ⟨⟨a, ha⟩, rfl⟩ := classOf_surjective α
  rw [cohomologyMap_classOf, classOf_eq_zero_iff, mem_coboundaries_iff] at hα
  rw [classOf_eq_zero_iff, mem_coboundaries_iff]
  refine isCoboundary_of_cycles fun c hc => ?_
  obtain ⟨z, hz, e, he⟩ := h c hc
  rw [← sub_add_cancel c (chainMap f n z), he, map_add,
    linearCombination_chainBoundary_eq_zero (mem_cocycles.1 ha), ← linearCombination_pullCochain,
    zero_add]
  exact hα.linearCombination_eq_zero hz

/-- **Isomorphisms in homology over a field are isomorphisms in cohomology.** -/
theorem IsHomologyIso.bijective_cohomologyMap {f : X ⟶ Y} (hf : IsHomologyIso k f) (n : ℕ) :
    Function.Bijective (cohomologyMap k f n) :=
  ⟨injective_cohomologyMap_of_cycles f (hf.1 n),
    surjective_cohomologyMap_of_boundaries f (hf.2 n)⟩

end StableMappingClass
