/-
Monomials in Kashiwara's operators on a module with a global datum.
-/
import Canon.Lemmas.Tilting.Ribbon.GlobalDatum
import Canon.Lemmas.Crystal.MonomialSpan
import Canon.Lemmas.Crystal.UqString

/-!
# Monomials in Kashiwara's operators on a module with a global datum

Let `D` be a global datum on a module `M` of the generic quantum group, with basis `G`, and let
`L` be the span of `G` over the ring `A₀` of rational functions regular at `q = 0`.

* `Tilting.GlobalDatum.X_smul_span_le`: `q L ⊆ L`.
* `Tilting.GlobalDatum.kashiwaraF_mem_span`, `Tilting.GlobalDatum.kashiwaraF_mem_X_smul_span`:
  Kashiwara's operators `f̃_i` preserve `L` and `q L`.
* `Tilting.GlobalDatum.prod_kashiwaraF_G`: modulo `q L`, every monomial
  `f̃_{i₁} ⋯ f̃_{iᵣ} (G b)` is a member of the basis or `0`.
-/

open scoped Pointwise

namespace Tilting

open QuantumGroup

variable {I : Type*} {C : CartanDatum I} {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  [Module (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) M]
  [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) M]

namespace GlobalDatum

/-- The lattice `L` of a global datum, the span of the basis over the functions regular at
`q = 0`, contains `q L`. -/
theorem X_smul_span_le (D : GlobalDatum C M) :
    (RatFunc.X : RatFunc ℚ) • Submodule.span Crystal.regularAtZero (Set.range D.G) ≤
      Submodule.span Crystal.regularAtZero (Set.range D.G) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  exact Submodule.smul_mem _
    (⟨RatFunc.X, Crystal.X_mem_regularAtZero⟩ : Crystal.regularAtZero) hy

/-- Kashiwara's operators `f̃_i` preserve the lattice `L` of a global datum: they are linear
over `ℚ(q)` and send every member of the basis into `L`. -/
theorem kashiwaraF_mem_span (D : GlobalDatum C M) (i : I) {x : M}
    (hx : x ∈ Submodule.span Crystal.regularAtZero (Set.range D.G)) :
    Uq.kashiwaraF (genericParameter ℚ) (RootDatum.rootLattice C) M i x ∈
      Submodule.span Crystal.regularAtZero (Set.range D.G) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    rcases D.kashiwaraF_G i b with ⟨b', h⟩ | h
    · have h1 := Submodule.add_mem _ (D.X_smul_span_le h) (Submodule.subset_span ⟨b', rfl⟩)
      rwa [sub_add_cancel] at h1
    · exact D.X_smul_span_le h
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    change Uq.kashiwaraF (genericParameter ℚ) (RootDatum.rootLattice C) M i
      ((a : RatFunc ℚ) • x) ∈ _
    rw [map_smul]
    exact Submodule.smul_mem _ a hx

/-- Kashiwara's operators `f̃_i` preserve `q L`, for the lattice `L` of a global datum. -/
theorem kashiwaraF_mem_X_smul_span (D : GlobalDatum C M) (i : I) {x : M}
    (hx : x ∈ (RatFunc.X : RatFunc ℚ) •
      Submodule.span Crystal.regularAtZero (Set.range D.G)) :
    Uq.kashiwaraF (genericParameter ℚ) (RootDatum.rootLattice C) M i x ∈
      (RatFunc.X : RatFunc ℚ) • Submodule.span Crystal.regularAtZero (Set.range D.G) := by
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  rw [map_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ (D.kashiwaraF_mem_span i hy)

/-- Monomials in Kashiwara's operators: modulo `q L`, every `f̃_{i₁} ⋯ f̃_{iᵣ} (G b)` is a
member of the basis or `0`. -/
theorem prod_kashiwaraF_G (D : GlobalDatum C M) (l : List I) (b : D.ι) :
    (∃ b', (l.map (Uq.kashiwaraF (genericParameter ℚ) (RootDatum.rootLattice C) M)).prod
        (D.G b) - D.G b' ∈
        (RatFunc.X : RatFunc ℚ) • Submodule.span Crystal.regularAtZero (Set.range D.G)) ∨
      (l.map (Uq.kashiwaraF (genericParameter ℚ) (RootDatum.rootLattice C) M)).prod (D.G b) ∈
        (RatFunc.X : RatFunc ℚ) • Submodule.span Crystal.regularAtZero (Set.range D.G) := by
  induction l with
  | nil =>
    refine Or.inl ⟨b, ?_⟩
    rw [List.map_nil, List.prod_nil, Module.End.one_apply, sub_self]
    exact Submodule.zero_mem _
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rcases ih with ⟨b', h⟩ | h
    · have h1 := D.kashiwaraF_mem_X_smul_span i h
      rw [map_sub] at h1
      rcases D.kashiwaraF_G i b' with ⟨b'', h'⟩ | h'
      · refine Or.inl ⟨b'', ?_⟩
        have h2 := Submodule.add_mem _ h1 h'
        rwa [sub_add_sub_cancel] at h2
      · refine Or.inr ?_
        have h2 := Submodule.add_mem _ h1 h'
        rwa [sub_add_cancel] at h2
    · exact Or.inr (D.kashiwaraF_mem_X_smul_span i h)

end GlobalDatum

end Tilting
