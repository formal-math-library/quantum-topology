import Canon.Lemmas.SphereCells.Free
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Collapses onto one-point compactifications

The complement of an open subspace of a compact Hausdorff space is collapsed by a map to the
one-point compactification of the subspace. In particular the quotient of `S^Z ∧ I` by its end
`S^Z` is `S^(Z × ℝ)`.

* `CoordinateFree.exists_isCollapse_of_isOpenEmbedding`: the collapse of the complement of an open
  subspace.
* `CoordinateFree.exists_isCollapse_interval`: the collapse `S^Z × I → S^(Z × ℝ)`.
* `CoordinateFree.exists_isCollapse`: the collapse of any set.
-/

universe v

open OnePoint Set Topology unitInterval

noncomputable section

namespace CoordinateFree

/-- The complement of an open subspace of a compact Hausdorff space is collapsed by a map to the
one-point compactification of the subspace. -/
theorem exists_isCollapse_of_isOpenEmbedding {K Z : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [TopologicalSpace Z] [T2Space Z] [WeaklyLocallyCompactSpace Z] {j : Z → K}
    (hj : IsOpenEmbedding j) (hne : (range j)ᶜ.Nonempty) :
    ∃ κ : C(K, OnePoint Z), IsCollapse κ (range j)ᶜ ∞ := by
  let κ : K → OnePoint Z := Function.extend j (↑) fun _ => ∞
  have h₁ (z : Z) : κ (j z) = z := hj.injective.extend_apply _ _ z
  have h₂ (k : K) (hk : k ∉ range j) : κ k = ∞ := Function.extend_apply' _ _ k hk
  have hκ : Continuous κ := by
    refine continuous_def.2 fun O hO => ?_
    by_cases h : ∞ ∈ O
    · have e : κ ⁻¹' O = (j '' ((↑) ⁻¹' O)ᶜ)ᶜ := by
        ext k
        by_cases hk : k ∈ range j
        · obtain ⟨z, rfl⟩ := hk
          simp [h₁, hj.injective.eq_iff]
        · refine iff_of_true (show κ k ∈ O by rwa [h₂ k hk]) ?_
          rintro ⟨z, -, rfl⟩
          exact hk ⟨z, rfl⟩
      rw [e]
      exact (((isOpen_iff_of_mem' h).1 hO).1.image hj.continuous).isClosed.isOpen_compl
    · have e : κ ⁻¹' O = j '' ((↑) ⁻¹' O) := by
        ext k
        by_cases hk : k ∈ range j
        · obtain ⟨z, rfl⟩ := hk
          simp [h₁, hj.injective.eq_iff]
        · refine iff_of_false (fun hO => h ((h₂ k hk).symm ▸ hO)) ?_
          rintro ⟨z, -, rfl⟩
          exact hk ⟨z, rfl⟩
      rw [e]
      exact hj.isOpenMap _ (hO.preimage continuous_coe)
  have hs : Function.Surjective κ := fun y => by
    induction y using OnePoint.rec with
    | infty => exact hne.imp fun k hk => h₂ k hk
    | coe z => exact ⟨j z, h₁ z⟩
  refine ⟨⟨κ, hκ⟩, hκ.isClosedMap.isQuotientMap hκ hs, fun k => ⟨?_, h₂ k⟩, ?_⟩
  · rintro hk ⟨z, rfl⟩
    exact coe_ne_infty z ((h₁ z).symm.trans hk)
  · rw [compl_compl]
    rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩ h
    exact congrArg j (coe_injective ((h₁ z).symm.trans (h.trans (h₁ z'))))

/-- The quotient of `S^Z ∧ I` by its end `S^Z` is `S^(Z × ℝ)`. -/
theorem exists_isCollapse_interval {Z Z' : Type*} [TopologicalSpace Z] [T2Space Z]
    [WeaklyLocallyCompactSpace Z] [TopologicalSpace Z'] [T2Space Z'] [WeaklyLocallyCompactSpace Z']
    (θ : Z' ≃ₜ Z × ℝ) :
    ∃ κ : C(OnePoint Z × I, OnePoint Z'),
      IsCollapse κ {p | p.1 = ∞ ∨ p.2 = 0 ∨ p.2 = 1} ∞ := by
  have hj : IsOpenEmbedding (Prod.map ((↑) : Z → OnePoint Z) unitInterval.sigmoid ∘ θ) :=
    (isOpenEmbedding_coe.prodMap ⟨isEmbedding_sigmoid,
      unitInterval.range_sigmoid ▸ isOpen_Ioo⟩).comp θ.isOpenEmbedding
  have e : (range (Prod.map ((↑) : Z → OnePoint Z) unitInterval.sigmoid ∘ θ))ᶜ =
      {p | p.1 = ∞ ∨ p.2 = 0 ∨ p.2 = 1} := by
    rw [θ.surjective.range_comp, range_prodMap, unitInterval.range_sigmoid]
    ext ⟨x, t⟩
    rw [mem_compl_iff, mem_prod, not_and_or, notMem_range_coe_iff]
    refine or_congr Iff.rfl ?_
    change ¬ (0 < t ∧ t < 1) ↔ _
    rw [not_and_or, not_lt, not_lt]
    exact or_congr ⟨fun h => le_antisymm h t.2.1, le_of_eq⟩ ⟨fun h => le_antisymm t.2.2 h, ge_of_eq⟩
  obtain ⟨κ, hκ⟩ := exists_isCollapse_of_isOpenEmbedding hj (e ▸ ⟨(∞, 0), .inl rfl⟩)
  exact ⟨κ, e ▸ hκ⟩

/-- Any set of points may be collapsed. -/
theorem exists_isCollapse {P : Type v} [TopologicalSpace P] {S : Set P} (hS : S.Nonempty) :
    ∃ (Q : Type v) (_ : TopologicalSpace Q) (y₀ : Q) (κ : C(P, Q)), IsCollapse κ S y₀ := by
  let s : Setoid P :=
    { r := fun a b => a = b ∨ a ∈ S ∧ b ∈ S
      iseqv :=
        { refl := fun _ => .inl rfl
          symm := fun h => h.imp Eq.symm And.symm
          trans := by
            rintro a b c (rfl | h) (rfl | h')
            exacts [.inl rfl, .inr h', .inr h, .inr ⟨h.1, h'.2⟩] } }
  have hs (a b : P) : Quotient.mk s a = Quotient.mk s b ↔ a = b ∨ a ∈ S ∧ b ∈ S := Quotient.eq
  obtain ⟨p₀, hp₀⟩ := hS
  refine ⟨Quotient s, inferInstance, Quotient.mk s p₀, ⟨Quotient.mk s, continuous_quotient_mk'⟩,
    isQuotientMap_quotient_mk', fun p => (hs p p₀).trans ⟨?_, fun h => .inr ⟨h, hp₀⟩⟩,
    fun p hp q _ h => ((hs p q).1 h).elim id fun h => absurd h.1 hp⟩
  rintro (rfl | h)
  exacts [hp₀, h.1]

end CoordinateFree
