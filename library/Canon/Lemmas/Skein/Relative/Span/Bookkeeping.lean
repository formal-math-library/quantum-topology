/-
Spanning families compared through a linear map with independent values.
-/
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Spanning families compared through a linear map with independent values

Let `Φ : M →ₗ[R] N` be a linear map and `v : ι → N` a linearly independent family.  If a spanning
family of `M` is sent by `Φ` to unit multiples of the vectors of `v`, then `Φ` is injective, and
every family `x` with `Φ (x i)` a unit multiple of `v i` for all `i` spans `M` as well, provided
that two vectors of the spanning family over the same vector of `v` are unit multiples of each
other.

This is the bookkeeping step of a basis theorem for skein modules: the map `Φ` reads a link
diagram off a link, the family `v` consists of the classes of the diagrams without crossings, and
the lemma transfers spanning from one convenient choice of framed links over these diagrams to any
other choice.

## Main results

* `LinearMap.injective_of_span_eq_top_of_units_smul`: a linear map sending a spanning family to
  unit multiples of a linearly independent family is injective.
* `LinearMap.span_range_eq_top_of_units_smul_of_fibres`: a family with the values `v i` up to
  units spans, when a spanning family has several vectors over each vector of the independent
  family, any two of them unit multiples of each other.
-/

namespace LinearMap

variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- A linear map which sends a spanning family to unit multiples of a linearly independent family
is injective. -/
theorem injective_of_span_eq_top_of_units_smul (Φ : M →ₗ[R] N) {v : ι → N}
    (hv : LinearIndependent R v) {x' : ι → M} (hx' : ∀ i, ∃ u : Rˣ, Φ (x' i) = u • v i)
    (hspan : Submodule.span R (Set.range x') = ⊤) : Function.Injective Φ := by
  choose u' hu' using hx'
  have hind : LinearIndependent R (Φ ∘ x') := by
    have h := hv.units_smul u'
    have he : Φ ∘ x' = u' • v := by
      funext i
      simp [hu' i]
    rwa [he]
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  have hmem : z ∈ Submodule.span R (Set.range x') := hspan ▸ Submodule.mem_top
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hmem
  have h0 : Finsupp.linearCombination R (Φ ∘ x') c = 0 := by
    have hz' : Φ (c.sum fun i a => a • x' i) = 0 := hz
    rw [Finsupp.linearCombination_apply]
    simpa [map_finsuppSum] using hz'
  have hc : c = 0 := (linearIndependent_iff.1 hind) c h0
  simp [hc]

/-- Let `Φ` be a linear map and `v` a linearly independent family indexed by `ι`.  Let `y` be a
spanning family, indexed by `κ`, each of whose vectors is sent by `Φ` to a unit multiple of
`v (c k)` for a map `c : κ → ι`, and such that two vectors `y k`, `y k'` with `c k = c k'` are
unit multiples of each other.  If `Φ` sends `x i` to a unit multiple of `v i` for every `i`,
the family `x` spans. -/
theorem span_range_eq_top_of_units_smul_of_fibres (Φ : M →ₗ[R] N) {v : ι → N}
    (hv : LinearIndependent R v) {x : ι → M} {κ : Type*} {y : κ → M} {c : κ → ι}
    (hx : ∀ i, ∃ u : Rˣ, Φ (x i) = u • v i) (hy : ∀ k, ∃ u : Rˣ, Φ (y k) = u • v (c k))
    (hU : ∀ k k', c k = c k' → ∃ u : Rˣ, y k' = u • y k)
    (hspan : Submodule.span R (Set.range y) = ⊤) : Submodule.span R (Set.range x) = ⊤ := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton M := Module.subsingleton R M
    exact Subsingleton.elim _ _
  -- one vector of `y` for each index in the range of `c`
  have hk : ∀ i : Set.range c, ∃ k, c k = i := fun i => i.2
  choose k hk using hk
  set y' : Set.range c → M := fun i => y (k i) with hy'
  have hv' : LinearIndependent R (fun i : Set.range c => v i) :=
    hv.comp _ Subtype.val_injective
  have hΦy' : ∀ i : Set.range c, ∃ u : Rˣ, Φ (y' i) = u • v i := fun i => by
    obtain ⟨u, hu⟩ := hy (k i)
    exact ⟨u, by rw [hy', hu, hk i]⟩
  have hspan' : Submodule.span R (Set.range y') = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨k₀, rfl⟩
    obtain ⟨u, hu⟩ := hU (k ⟨c k₀, k₀, rfl⟩) k₀ (hk _)
    rw [hu, Units.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  have hinj := injective_of_span_eq_top_of_units_smul Φ hv' hΦy' hspan'
  -- every index lies in the range of `c`
  have hmem : ∀ i, i ∈ Set.range c := by
    intro i
    by_contra hi
    obtain ⟨u, hu⟩ := hx i
    have h1 : Φ (x i) ∈ Submodule.span R (v '' Set.range c) := by
      have h2 : x i ∈ Submodule.span R (Set.range y') := hspan' ▸ Submodule.mem_top
      have h3 : Φ (x i) ∈ Submodule.map Φ (Submodule.span R (Set.range y')) :=
        Submodule.mem_map_of_mem h2
      rw [Submodule.map_span] at h3
      refine Submodule.span_le.2 ?_ h3
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      obtain ⟨w, hw⟩ := hΦy' j
      rw [SetLike.mem_coe, hw, Units.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, j.2, rfl⟩)
    have h4 : v i ∈ Submodule.span R (v '' Set.range c) := by
      have h5 : v i = (u⁻¹ : Rˣ) • Φ (x i) := by rw [hu, smul_smul, inv_mul_cancel, one_smul]
      rw [h5, Units.smul_def]
      exact Submodule.smul_mem _ _ h1
    exact hv.notMem_span_image hi h4
  rw [eq_top_iff, ← hspan', Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨u, hu⟩ := hx i
  obtain ⟨w, hw⟩ := hΦy' i
  have h6 : y' i = ((w * u⁻¹ : Rˣ) : R) • x i := by
    apply hinj
    rw [map_smul, hu, hw, Units.smul_def, Units.smul_def, smul_smul]
    congr 1
    simp [mul_assoc]
  rw [SetLike.mem_coe, h6]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

end LinearMap
