import Canon.Lemmas.SatakeTheory.Existence.Spinor.CliffordMaps

/-!
# Submodules moved to each other by spinors

Products of vectors of invertible length move submodules of a quadratic module to each other.  This
is an equivalence relation, and isometries keep it.

## Main definitions and results

* `SatakeTheory.AreMoved Q L L'`: some product moves `L` to `L'`.
* `SatakeTheory.AreMoved.map`: the images under an isometry.
-/

namespace SatakeTheory

variable {R V V' : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
  {Q : QuadraticForm R V} {Q' : QuadraticForm R V'} {L L' L'' : Submodule R V}

variable (Q L L') in
/-- A product of vectors of invertible length moves the first submodule to the second. -/
def AreMoved : Prop :=
  ∃ c ∈ vectorGroup Q, ∃ ρ ν ε, IsSpinor Q ρ ν ε c ∧ L.map (ρ : V →ₗ[R] V) = L'

namespace AreMoved

variable (Q L) in
/-- Every submodule is moved to itself. -/
protected theorem refl : AreMoved Q L L :=
  ⟨1, one_mem _, 1, 1, 1, .one, Submodule.map_id L⟩

/-- Moves have inverses. -/
protected theorem symm (h : AreMoved Q L L') : AreMoved Q L' L := by
  obtain ⟨c, hc, ρ, ν, ε, hs, rfl⟩ := h
  refine ⟨c⁻¹, inv_mem hc, _, _, _, hs.inv, ?_⟩
  rw [← Submodule.map_comp]
  exact (congrArg (L.map ·) (LinearMap.ext ρ.symm_apply_apply)).trans (Submodule.map_id L)

/-- Moves compose. -/
protected theorem trans (h : AreMoved Q L L') (h' : AreMoved Q L' L'') : AreMoved Q L L'' := by
  obtain ⟨c, hc, ρ, ν, ε, hs, rfl⟩ := h
  obtain ⟨c', hc', ρ', ν', ε', hs', rfl⟩ := h'
  exact ⟨c' * c, mul_mem hc' hc, _, _, _, hs'.mul hs, Submodule.map_comp _ _ L⟩

/-- **Isometries** keep the relation. -/
theorem map [Invertible (2 : R)] (h : AreMoved Q L L') {g : V →ₗ[R] V'}
    (hg : ∀ x, Q' (g x) = Q x) : AreMoved Q' (L.map g) (L'.map g) := by
  obtain ⟨c, hc, ρ, ν, ε, hs, rfl⟩ := h
  obtain ⟨c', hc', hcc'⟩ := exists_mem_vectorGroup_map g hg hc
  obtain ⟨ρ', ν', ε', hs'⟩ := exists_isSpinor_of_mem_vectorGroup hc'
  refine ⟨c', hc', ρ', ν', ε', hs', ?_⟩
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  exact congrArg (L.map ·) (LinearMap.ext (hs.of_cliffordMap g hg hs' hcc').1)

end AreMoved

end SatakeTheory
