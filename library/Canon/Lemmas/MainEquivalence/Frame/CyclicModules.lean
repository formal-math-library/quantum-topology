import Canon.Lemmas.MainEquivalence.Frame.CharacteristicCriterion

/-!
# Characteristic varieties of cyclic modules

A point lies outside the characteristic variety of a cyclic module if and only if the generator is
annihilated by an operator whose symbol does not vanish there. The elements with this property form
a submodule of every module.

## Main results

* `DifferentialFrame.notMem_characteristicPrimes_span_iff`: cyclic modules.
* `DifferentialFrame.exists_submodule_off`: the submodule.
-/

noncomputable section

open MvPolynomial

namespace DifferentialFrame

variable {R D : Type*} [CommRing R] [IsNoetherianRing R] [Ring D] {n : ℕ}
  {Φ : DifferentialFrame R D n} {M : Type*} [AddCommGroup M] [Module D M]

/-- **Cyclic modules**: a point lies outside the characteristic variety if and only if the generator
is annihilated by an operator whose symbol does not vanish there. -/
theorem notMem_characteristicPrimes_span_iff {θ : PrimeSpectrum (MvPolynomial (Fin n) R)} {x : M} :
    θ ∉ Φ.characteristicPrimes (Submodule.span D {x}) ↔
      ∃ a, ∃ P ∈ Φ.orderLT (a + 1), Φ.symbol a P ∉ θ.asIdeal ∧ P • x = 0 := by
  constructor
  · intro h
    obtain ⟨a, P, hP, hPθ, hx⟩ := notMem_characteristicPrimes_iff.1 h
      ⟨x, Submodule.mem_span_singleton_self x⟩
    exact ⟨a, P, hP, hPθ, congrArg Subtype.val hx⟩
  · rintro ⟨a, P, hP, hPθ, hx⟩ h
    have hs : Submodule.span D (({⟨x, Submodule.mem_span_singleton_self x⟩} :
        Finset (Submodule.span D {x})) : Set (Submodule.span D {x})) = ⊤ := by
      rw [Finset.coe_singleton, eq_top_iff]
      rintro ⟨y, hy⟩ -
      obtain ⟨P, rfl⟩ := Submodule.mem_span_singleton.1 hy
      exact Submodule.mem_span_singleton.2 ⟨P, rfl⟩
    have hG := spanFiltration_isGood (Φ := Φ) _ hs
    set G := Φ.spanFiltration _ hs
    rw [hG.characteristicPrimes_eq] at h
    refine hPθ (h (Module.mem_annihilator.2 fun y => ?_))
    induction y using G.gr_induction with
    | zero => rw [smul_zero]
    | add y z hy hz => rw [smul_add, hy, hz, add_zero]
    | cls j y =>
      rw [G.symbol_smul_cls hP, G.cls_eq_zero_iff]
      obtain ⟨y, hy⟩ := y
      change P • y ∈ G.level (a + j)
      induction hy using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨Q, hQ, g, hg, rfl⟩ := hy
        obtain rfl := Finset.mem_singleton.1 (Finset.mem_coe.1 hg)
        refine AddSubgroup.subset_closure ⟨P * Q - Q * P, Φ.commutator_mem_orderLT hP hQ, _, hg, ?_⟩
        rw [sub_smul, mul_smul, mul_smul, eq_comm, sub_eq_self]
        exact Subtype.ext (by
          show Q • P • x = 0
          rw [hx, smul_zero])
      | zero => rw [smul_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
      | neg y _ hy => rw [smul_neg]; exact neg_mem hy

/-- **The elements away from a point of the characteristic variety** form a submodule. -/
theorem exists_submodule_off (θ : PrimeSpectrum (MvPolynomial (Fin n) R)) :
    ∃ T : Submodule D M, ∀ x, x ∈ T ↔
      ∃ a, ∃ P ∈ Φ.orderLT (a + 1), Φ.symbol a P ∉ θ.asIdeal ∧ P • x = 0 := by
  simp only [← notMem_characteristicPrimes_span_iff]
  have key {S T : Submodule D M} (h : S ≤ T) (hT : θ ∉ Φ.characteristicPrimes T) :
      θ ∉ Φ.characteristicPrimes S := fun hS =>
    hT (characteristicPrimes_subset_of_injective _ (Submodule.inclusion_injective h) hS)
  refine ⟨⟨⟨⟨{x | θ ∉ Φ.characteristicPrimes (Submodule.span D {x})}, fun {x y} hx hy => ?_⟩, ?_⟩,
    fun P x hx => key (Submodule.span_singleton_smul_le D P x) hx⟩, fun x => Iff.rfl⟩
  · have h1 : Submodule.span D {x + y} ≤ Submodule.span D {x} ⊔ Submodule.span D {y} := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact add_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y))
    refine key h1 fun h2 => ?_
    rw [Submodule.sup_eq_range] at h2
    have h3 := characteristicPrimes_subset_of_surjective _ (LinearMap.surjective_rangeRestrict _) h2
    rw [characteristicPrimes_prod] at h3
    exact h3.elim hx hy
  · refine notMem_characteristicPrimes_span_iff.2 ⟨0, 1, Φ.one_mem_orderLT, ?_, smul_zero _⟩
    rw [← Φ.nf_one, Φ.symbol_nf (isHomogeneous_one _ _)]
    exact θ.asIdeal.ne_top_iff_one.1 θ.2.ne_top

end DifferentialFrame
