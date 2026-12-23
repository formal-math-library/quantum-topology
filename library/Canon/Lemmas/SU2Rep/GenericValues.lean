import Canon.SU2Rep.GrowthExponent
import Canon.Lemmas.SU2Rep.Noetherian
import Canon.Lemmas.Topology.IrreducibleSubset

/-!
# Generic values of `h¹ - h⁰` on a set of representations

First properties of `SU2Rep.genericValues S` and `SU2Rep.halfGenericMax S` for a set `S` of
representations of a group in `SU(2)`.

* The irreducible components of the set of all representations are those of the real algebraic
  set `Hom(Γ, SU(2))`, so that the lemmas of `Canon.Lemmas.SU2Rep.CoordinateRing`, stated for the
  set of generic values written out in full, apply to `SU2Rep.genericValues Set.univ`.
* Every generic value on `S` is a value at a point of `S`; where `h¹ - h⁰` is constant on `S`, its
  value is the only generic value.
* For a finitely generated group, every irreducible component of `S` has exactly one generic
  value, the smallest value of `h¹ - h⁰` on it, and a non-empty `S` has a largest generic value.
-/

namespace SU2Rep

open Matrix Topology AlgebraicSet IrreducibleSubset

variable {Γ : Type*} [Group Γ]

/-! ### Generic values on a set of representations -/

/-- The generic values on the set of all representations are the generic values of the
irreducible components of the real algebraic set `Hom(Γ, SU(2))`. -/
theorem genericValues_univ :
    genericValues (Set.univ : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) =
      {c : ℤ | ∃ C ∈ AlgebraicSet.irreducibleComponents (coordinateRing Γ),
        ∃ U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ),
          IsOpen[zariskiTopology (coordinateRing Γ)] U ∧
            (U ∩ C).Nonempty ∧ ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c} := by
  let := zariskiTopology (coordinateRing Γ)
  ext c
  constructor
  · rintro ⟨C, hC, h⟩
    exact ⟨C, maximal_subset_univ_isIrreducible_iff.mp hC, h⟩
  · rintro ⟨C, hC, h⟩
    exact ⟨C, maximal_subset_univ_isIrreducible_iff.mpr hC, h⟩

/-- Every generic value of `h¹ - h⁰` on `S` is the value of `h¹ - h⁰` at a point of `S`. -/
theorem exists_mem_eq_of_mem_genericValues {S : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    {c : ℤ} (hc : c ∈ genericValues S) : ∃ ρ ∈ S, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c := by
  obtain ⟨C, hC, U, -, ⟨ρ, hρ⟩, h⟩ := hc
  exact ⟨ρ, hC.1.1 hρ.2, h ρ hρ⟩

/-- A value that `h¹ - h⁰` takes on all of a non-empty set `S` is the only generic value on
`S`. -/
theorem genericValues_eq_singleton_of_forall {S : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hS : S.Nonempty) {c : ℤ} (hc : ∀ ρ ∈ S, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c) :
    genericValues S = {c} := by
  let := zariskiTopology (coordinateRing Γ)
  apply Set.eq_singleton_iff_unique_mem.mpr
  constructor
  · obtain ⟨ρ₀, hρ₀⟩ := hS
    obtain ⟨C, hC, hρ₀C⟩ := TopologicalSpace.NoetherianSpace.exists_maximal_isIrreducible_mem hρ₀
    exact ⟨C, hC, Set.univ, isOpen_univ, ⟨ρ₀, trivial, hρ₀C⟩, fun ρ hρ => hc ρ (hC.1.1 hρ.2)⟩
  · intro c' hc'
    obtain ⟨ρ, hρ, rfl⟩ := exists_mem_eq_of_mem_genericValues hc'
    exact hc ρ hρ

/-- On a one-point set the only generic value of `h¹ - h⁰` is its value at the point. -/
theorem genericValues_singleton (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    genericValues {ρ} = {(h1 ρ : ℤ) - (h0 ρ : ℤ)} :=
  genericValues_eq_singleton_of_forall (Set.singleton_nonempty ρ) fun σ hσ => by
    rw [Set.mem_singleton_iff.mp hσ]

/-- If two disjoint sets of representations are both relatively Zariski-open in their union, the
generic values on the union are those on the one set together with those on the other. -/
theorem genericValues_union {S T V W : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hV : IsOpen[zariskiTopology (coordinateRing Γ)] V)
    (hW : IsOpen[zariskiTopology (coordinateRing Γ)] W) (hS : V ∩ (S ∪ T) = S)
    (hT : W ∩ (S ∪ T) = T) (hST : Disjoint S T) :
    genericValues (S ∪ T) = genericValues S ∪ genericValues T := by
  let := zariskiTopology (coordinateRing Γ)
  ext c
  constructor
  · rintro ⟨C, hC, h⟩
    rcases (maximal_subset_union_isIrreducible_iff hV hW hS hT hST).mp hC with hC' | hC'
    · exact Or.inl ⟨C, hC', h⟩
    · exact Or.inr ⟨C, hC', h⟩
  · rintro (⟨C, hC, h⟩ | ⟨C, hC, h⟩)
    · exact ⟨C, (maximal_subset_union_isIrreducible_iff hV hW hS hT hST).mpr (Or.inl hC), h⟩
    · exact ⟨C, (maximal_subset_union_isIrreducible_iff hV hW hS hT hST).mpr (Or.inr hC), h⟩

/-- For a finitely generated group, the generic values on `S` are the values that `h¹ - h⁰`
takes on all of a non-empty relatively Zariski-open subset of `S` itself: the irreducible
components of `S` need not be named. -/
theorem genericValues_eq_setOf_exists_isOpen [Group.FG Γ]
    (S : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) :
    genericValues S =
      {c : ℤ | ∃ U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ),
        IsOpen[zariskiTopology (coordinateRing Γ)] U ∧ (U ∩ S).Nonempty ∧
          ∀ ρ ∈ U ∩ S, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c} :=
  (setOf_exists_isOpen_eq_setOf_exists_maximal S fun ρ => (h1 ρ : ℤ) - (h0 ρ : ℤ)).symm

/-- If the set of generic values on `S` has a largest element `c`, then
`SU2Rep.halfGenericMax S = c / 2`. -/
theorem halfGenericMax_eq_of_isGreatest {S : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)} {c : ℤ}
    (h : IsGreatest (genericValues S) c) : halfGenericMax S = (c : ℝ) / 2 :=
  sSup_image_div_of_isGreatest h two_pos

/-! ### Finitely generated groups -/

/-- On an irreducible set of representations, two values of `h¹ - h⁰` that are each taken on a
whole non-empty relatively Zariski-open subset are equal. -/
theorem generic_unique_of_isIrreducible {C : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hC : @IsIrreducible _ (zariskiTopology (coordinateRing Γ)) C)
    {U U' : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hU : IsOpen[zariskiTopology (coordinateRing Γ)] U)
    (hU' : IsOpen[zariskiTopology (coordinateRing Γ)] U')
    (hne : (U ∩ C).Nonempty) (hne' : (U' ∩ C).Nonempty) {c c' : ℤ}
    (hc : ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c)
    (hc' : ∀ ρ ∈ U' ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c') : c = c' := by
  let := zariskiTopology (coordinateRing Γ)
  obtain ⟨ρ, hρC, hρU, hρU'⟩ := hC.2 U U' hU hU'
    (by rwa [Set.inter_comm] at hne) (by rwa [Set.inter_comm] at hne')
  rw [← hc ρ ⟨hρU, hρC⟩, ← hc' ρ ⟨hρU', hρC⟩]

/-- For a finitely generated group, every irreducible set `C` of representations has a non-empty
relatively Zariski-open subset on which `h¹ - h⁰` is constant, equal to its smallest value on
`C`. -/
theorem exists_generic_of_isIrreducible [Group.FG Γ]
    {C : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hC : @IsIrreducible _ (zariskiTopology (coordinateRing Γ)) C) :
    ∃ c : ℤ, (∃ U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ),
      IsOpen[zariskiTopology (coordinateRing Γ)] U ∧ (U ∩ C).Nonempty ∧
        ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c) ∧
      ∀ ρ ∈ C, c ≤ (h1 ρ : ℤ) - (h0 ρ : ℤ) := by
  let := zariskiTopology (coordinateRing Γ)
  obtain ⟨ρ₁, hρ₁⟩ := hC.1
  obtain ⟨m, ⟨ρ₀, hρ₀, rfl⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun z => ∃ ρ ∈ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = z)
    ⟨-3, fun z ⟨ρ, _, hz⟩ => hz ▸ neg_three_le_h1_sub_h0 ρ⟩ ⟨_, ρ₁, hρ₁, rfl⟩
  refine ⟨(h1 ρ₀ : ℤ) - (h0 ρ₀ : ℤ), ⟨{ρ | (h1 ρ : ℤ) - (h0 ρ : ℤ) ≤ (h1 ρ₀ : ℤ) - (h0 ρ₀ : ℤ)},
    isOpen_setOf_h1_sub_h0_le _,
    ⟨ρ₀, show (h1 ρ₀ : ℤ) - (h0 ρ₀ : ℤ) ≤ (h1 ρ₀ : ℤ) - (h0 ρ₀ : ℤ) from le_refl _, hρ₀⟩,
    fun ρ hρ => ?_⟩, fun ρ hρ => ?_⟩
  · exact le_antisymm hρ.1 (hmin _ ⟨ρ, hρ.2, rfl⟩)
  · exact hmin _ ⟨ρ, hρ, rfl⟩

/-- For a finitely generated group, every representation `ρ₀` of a set `S` is accompanied by a
generic value on `S` that is at least `-h⁰(ρ₀)`: on an irreducible component of `S` through
`ρ₀`, the representations with `h⁰ ≤ h⁰(ρ₀)` form a non-empty relatively open subset, which
meets the one where `h¹ - h⁰` takes its generic value. -/
theorem exists_mem_genericValues_neg_h0_le [Group.FG Γ]
    {S : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)} {ρ₀ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hρ₀ : ρ₀ ∈ S) : ∃ c ∈ genericValues S, -(h0 ρ₀ : ℤ) ≤ c := by
  let := zariskiTopology (coordinateRing Γ)
  obtain ⟨C, hC, hρ₀C⟩ := TopologicalSpace.NoetherianSpace.exists_maximal_isIrreducible_mem hρ₀
  obtain ⟨c, ⟨U, hU, hne, hc⟩, -⟩ := exists_generic_of_isIrreducible hC.1.2
  refine ⟨c, ⟨C, hC, U, hU, hne, hc⟩, ?_⟩
  obtain ⟨ρ, hρC, hρU, hρV⟩ := hC.1.2.2 U {ρ | h0 ρ ≤ h0 ρ₀} hU (isOpen_setOf_h0_le _)
    (by rwa [Set.inter_comm] at hne) ⟨ρ₀, hρ₀C, le_refl (h0 ρ₀)⟩
  rw [← hc ρ ⟨hρU, hρC⟩]
  have h1 : h0 ρ ≤ h0 ρ₀ := hρV
  omega

/-- For a group generated by `n` elements, the generic values on any set of representations lie
between `-3` and `3 n - 3`. -/
theorem genericValues_subset_Icc_of_closure_eq_top {n : ℕ} {s : Fin n → Γ}
    (hs : Subgroup.closure (Set.range s) = ⊤) (S : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) :
    genericValues S ⊆ Set.Icc (-3 : ℤ) (3 * (n : ℤ) - 3) := by
  intro c hc
  obtain ⟨ρ, -, rfl⟩ := exists_mem_eq_of_mem_genericValues hc
  exact ⟨neg_three_le_h1_sub_h0 ρ, h1_sub_h0_le_of_closure_eq_top ρ hs⟩

/-- For a finitely generated group, a non-empty set of representations has a largest generic
value of `h¹ - h⁰`. -/
theorem exists_isGreatest_genericValues [Group.FG Γ]
    {S : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)} (hS : S.Nonempty) :
    ∃ c : ℤ, IsGreatest (genericValues S) c := by
  obtain ⟨n, s, hs⟩ := exists_fin_closure_eq_top (Γ := Γ)
  obtain ⟨ρ₀, hρ₀⟩ := hS
  obtain ⟨c₀, hc₀, -⟩ := exists_mem_genericValues_neg_h0_le hρ₀
  obtain ⟨c, hc, hmax⟩ := Int.exists_greatest_of_bdd (P := fun c => c ∈ genericValues S)
    ⟨3 * (n : ℤ) - 3, fun z hz => (genericValues_subset_Icc_of_closure_eq_top hs S hz).2⟩
    ⟨c₀, hc₀⟩
  exact ⟨c, hc, fun z hz => hmax z hz⟩

/-- For a finitely generated group, every representation `ρ` of a set `S` bounds
`SU2Rep.halfGenericMax S` from below: `-h⁰(ρ) / 2 ≤ halfGenericMax S`. -/
theorem neg_h0_div_two_le_halfGenericMax [Group.FG Γ]
    {S : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)} {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hρ : ρ ∈ S) : -(h0 ρ : ℝ) / 2 ≤ halfGenericMax S := by
  obtain ⟨c, hc, hle⟩ := exists_mem_genericValues_neg_h0_le hρ
  obtain ⟨m, hm⟩ := exists_isGreatest_genericValues (S := S) ⟨ρ, hρ⟩
  rw [halfGenericMax_eq_of_isGreatest hm]
  have h1 : (c : ℝ) ≤ m := by exact_mod_cast hm.2 hc
  have h2 : -(h0 ρ : ℝ) ≤ c := by exact_mod_cast hle
  linarith

end SU2Rep
