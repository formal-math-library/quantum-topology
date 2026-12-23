/-
Joint generalized eigenspaces of commuting families of endomorphisms.
-/
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Joint generalized eigenspaces of a commuting family

For a family `T i` of commuting endomorphisms of a vector space and a family of scalars `c i`,
the joint generalized eigenspace is the intersection over `i` of the generalized eigenspaces of
`T i` for the eigenvalue `c i`.  These spaces are independent.  Two consequences are recorded:

* a combination of joint eigenvectors that lies in the joint generalized eigenspace of `c` is a
  combination of those eigenvectors whose eigenvalues are `c`;
* along a surjective linear map that intertwines two commuting families, every vector of a joint
  generalized eigenspace of the target is the image of a vector of the joint generalized
  eigenspace of the source with the same scalars, when the source is finite-dimensional over an
  algebraically closed field.
-/

namespace QuantumGroup

variable {ι k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The joint generalized eigenspaces of a family of commuting endomorphisms are independent. -/
theorem iSupIndep_iInf_maxGenEigenspace (T : ι → Module.End k V)
    (hT : ∀ i j, Commute (T i) (T j)) :
    iSupIndep fun c : ι → k => ⨅ i, (T i).maxGenEigenspace (c i) :=
  Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo T fun i j φ =>
    Module.End.mapsTo_maxGenEigenspace_of_comm (hT j i) φ

/-- A joint eigenvector lies in the joint generalized eigenspace of its eigenvalues. -/
theorem mem_iInf_maxGenEigenspace_of_apply_eq_smul (T : ι → Module.End k V) {v : V} {c : ι → k}
    (h : ∀ i, T i v = c i • v) : v ∈ ⨅ i, (T i).maxGenEigenspace (c i) := by
  rw [Submodule.mem_iInf]
  intro i
  exact Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 (h i))

/-- Let `x a` be joint eigenvectors of a commuting family `T`, with eigenvalues `χ a`.  A vector
of their span that lies in the joint generalized eigenspace of the scalars `c` is already in the
span of those `x a` whose eigenvalues `χ a` are `c`. -/
theorem mem_span_image_of_mem_iInf_maxGenEigenspace (T : ι → Module.End k V)
    (hT : ∀ i j, Commute (T i) (T j)) {α : Type*} (x : α → V) (χ : α → ι → k)
    (hx : ∀ a i, T i (x a) = χ a i • x a) (c : ι → k) {u : V}
    (hu : u ∈ Submodule.span k (Set.range x))
    (huc : u ∈ ⨅ i, (T i).maxGenEigenspace (c i)) :
    u ∈ Submodule.span k (x '' {a | χ a = c}) := by
  have hind := iSupIndep_iInf_maxGenEigenspace T hT
  have hmem : ∀ a, x a ∈ ⨅ i, (T i).maxGenEigenspace (χ a i) := fun a =>
    mem_iInf_maxGenEigenspace_of_apply_eq_smul T (hx a)
  have hsplit : Set.range x = x '' {a | χ a = c} ∪ x '' {a | χ a ≠ c} := by
    rw [← Set.image_union, ← Set.image_univ]
    congr 1
    ext a
    simp [em]
  rw [hsplit, Submodule.span_union] at hu
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.1 hu
  have h₁ : u₁ ∈ ⨅ i, (T i).maxGenEigenspace (c i) := by
    refine Submodule.span_le.2 ?_ hu₁
    rintro _ ⟨a, ha, rfl⟩
    have h := hmem a
    rw [show χ a = c from ha] at h
    exact h
  have h₂ : u₂ ∈ ⨆ (c') (_ : c' ≠ c), ⨅ i, (T i).maxGenEigenspace (c' i) := by
    refine Submodule.span_le.2 ?_ hu₂
    rintro _ ⟨a, ha, rfl⟩
    exact Submodule.mem_iSup_of_mem (χ a) (Submodule.mem_iSup_of_mem ha (hmem a))
  have h₂' : u₂ ∈ ⨅ i, (T i).maxGenEigenspace (c i) := by
    have h := Submodule.sub_mem _ huc h₁
    rwa [add_sub_cancel_left] at h
  have h0 : u₂ = 0 := by
    have h := (hind c).le_bot (Submodule.mem_inf.2 ⟨h₂', h₂⟩)
    simpa using h
  rw [h0, add_zero]
  exact hu₁

/-- Let `π` be a surjective linear map from a finite-dimensional space over an algebraically
closed field that intertwines two commuting families `T` and `T'` of endomorphisms.  Then every
vector of the joint generalized eigenspace of `T'` for the scalars `c` is the image under `π` of
a vector of the joint generalized eigenspace of `T` for the same scalars. -/
theorem exists_lift_mem_iInf_maxGenEigenspace [IsAlgClosed k] [FiniteDimensional k V]
    {W : Type*} [AddCommGroup W] [Module k W] (π : V →ₗ[k] W) (hπ : Function.Surjective π)
    (T : ι → Module.End k V) (T' : ι → Module.End k W) (hT : ∀ i j, Commute (T i) (T j))
    (hT' : ∀ i j, Commute (T' i) (T' j)) (hπT : ∀ i v, π (T i v) = T' i (π v)) (c : ι → k)
    {y : W} (hy : y ∈ ⨅ i, (T' i).maxGenEigenspace (c i)) :
    ∃ v, π v = y ∧ v ∈ ⨅ i, (T i).maxGenEigenspace (c i) := by
  have htop : ⨆ c' : ι → k, ⨅ i, (T i).maxGenEigenspace (c' i) = ⊤ :=
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute T
      (fun i j _ => hT i j) fun i => Module.End.iSup_maxGenEigenspace_eq_top (T i)
  have hind := iSupIndep_iInf_maxGenEigenspace T' hT'
  have hpow : ∀ (i : ι) (a : k) (n : ℕ) (v : V),
      π (((T i - a • (1 : Module.End k V)) ^ n) v) =
        ((T' i - a • (1 : Module.End k W)) ^ n) (π v) := by
    intro i a n
    induction n with
    | zero =>
      intro v
      simp
    | succ n ih =>
      intro v
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
      simp [hπT]
  have hmap : ∀ (c' : ι → k) (v : V), v ∈ ⨅ i, (T i).maxGenEigenspace (c' i) →
      π v ∈ ⨅ i, (T' i).maxGenEigenspace (c' i) := by
    intro c' v hv
    rw [Submodule.mem_iInf] at hv ⊢
    intro i
    obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 (hv i)
    exact (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨n, by rw [← hpow, hn, map_zero]⟩
  have key : ∀ v₀ : V, ∃ v ∈ ⨅ i, (T i).maxGenEigenspace (c i),
      π (v₀ - v) ∈ ⨆ (c') (_ : c' ≠ c), ⨅ i, (T' i).maxGenEigenspace (c' i) := by
    intro v₀
    have hv₀ : v₀ ∈ ⨆ c' : ι → k, ⨅ i, (T i).maxGenEigenspace (c' i) := by
      rw [htop]
      trivial
    refine Submodule.iSup_induction _ (motive := fun v₀ => ∃ v ∈ ⨅ i, (T i).maxGenEigenspace (c i),
      π (v₀ - v) ∈ ⨆ (c') (_ : c' ≠ c), ⨅ i, (T' i).maxGenEigenspace (c' i)) hv₀ ?_ ?_ ?_
    · intro c' v hv
      by_cases h : c' = c
      · subst h
        exact ⟨v, hv, by simp⟩
      · refine ⟨0, Submodule.zero_mem _, ?_⟩
        rw [sub_zero]
        exact Submodule.mem_iSup_of_mem c' (Submodule.mem_iSup_of_mem h (hmap c' v hv))
    · exact ⟨0, Submodule.zero_mem _, by simp⟩
    · rintro v w ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
      refine ⟨a + b, Submodule.add_mem _ ha hb, ?_⟩
      have e : v + w - (a + b) = (v - a) + (w - b) := by abel
      rw [e, map_add]
      exact Submodule.add_mem _ ha' hb'
  obtain ⟨v₀, rfl⟩ := hπ y
  obtain ⟨v, hv, hv'⟩ := key v₀
  refine ⟨v, ?_, hv⟩
  have h1 : π (v₀ - v) ∈ ⨅ i, (T' i).maxGenEigenspace (c i) := by
    rw [map_sub]
    exact Submodule.sub_mem _ hy (hmap c v hv)
  have h0 : π (v₀ - v) = 0 := by
    have h := (hind c).le_bot (Submodule.mem_inf.2 ⟨h1, hv'⟩)
    simpa using h
  rw [map_sub, sub_eq_zero] at h0
  exact h0.symm

end QuantumGroup
