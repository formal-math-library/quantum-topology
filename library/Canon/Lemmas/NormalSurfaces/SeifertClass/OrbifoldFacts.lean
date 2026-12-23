/-
Cone orders and infiniteness of the presented orbifold group.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.BaseTypes
import Canon.Lemmas.NormalSurfaces.SeifertClass.OrbifoldQuotients
import Canon.Lemmas.NormalSurfaces.SeifertClass.Relators

/-!
# Orders of the cones and infinite orbifold groups

The finite and projective quotients show that in the presented orbifold group each cone has its
multiplicity as order, unless the base is a sphere with at most two cone points, and that the
group is infinite unless the base is spherical: with a handle or two crosscaps it maps onto the
integers, and otherwise a commutator of two cones has infinite order in a quotient.

## Main results

* `orderOf_orbifold_cone`: the orders of the cones.
* `exists_not_isOfFinOrder_orbifold`, `infinite_orbifoldGroup`: the infinite cases.
* `orderOf_orbifold_cone_of_symbol`, `infinite_orbifoldGroup_of_symbol`: for symbols off the
  exceptional list.
-/

namespace NormalSurfaces.SeifertClass

open Manifold3
open scoped commutatorElement

variable {ε : Bool} {g r : ℕ} {α : Fin r → ℕ}

/-- Values killing the relators give a homomorphism. -/
theorem exists_orbifold_hom {G : Type*} [Group G] (f : Gen ε g r → G)
    (hcone : ∀ i, f (cone i) ^ α i = 1)
    (hbase : (List.ofFn fun i => f (cone i)).prod * FreeGroup.lift f (surfaceWord ε g r) = 1) :
    ∃ φ : OrbifoldGroup ε g α →* G, ∀ a, φ (PresentedGroup.of a) = f a := by
  refine ⟨PresentedGroup.toGroup (f := f) ?_, fun a => PresentedGroup.toGroup.of _⟩
  rintro W (rfl | ⟨i, rfl⟩)
  · rw [baseWord, map_mul, map_list_prod, List.map_map, ← hbase, List.ofFn_eq_map]
    simp [Function.comp_def]
  · rw [coneWord, map_pow, FreeGroup.lift_apply_of, hcone]

/-- A handle or crosscap taking one value, the others trivial. -/
theorem exists_orbifold_hom_surface {G : Type*} [Group G] (hg : g ≠ 0) (x : Fin r → G) (a b : G)
    (hx : ∀ i, x i ^ α i = 1)
    (ho : ε = true → (List.ofFn x).prod = ⁅a, b⁆) (hn : ε = false → (List.ofFn x).prod = a * a) :
    ∃ φ : OrbifoldGroup ε g α →* G, ∀ i, φ (PresentedGroup.of (cone i)) = x i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg
  cases ε
  · obtain ⟨φ, hφ⟩ := exists_orbifold_hom (ε := false) (g := m + 1) (α := α)
      (Sum.elim x fun p : Fin (m + 1) × Unit => if p.1 = 0 then a⁻¹ else 1) (fun i => hx i) (by
        simp only [cone, Sum.elim_inl]
        rw [hn rfl]
        simp [surfaceWord, map_list_prod, List.map_map, List.finRange_succ, Function.comp_def,
          pow_two, mul_assoc])
    exact ⟨φ, fun i => hφ (cone i)⟩
  · obtain ⟨φ, hφ⟩ := exists_orbifold_hom (ε := true) (g := m + 1) (α := α)
      (Sum.elim x fun p : Fin (m + 1) × Bool =>
        if p.1 = 0 then (if p.2 then a else b) else 1) (fun i => hx i) (by
        simp only [cone, Sum.elim_inl]
        rw [ho rfl]
        simp [surfaceWord, map_list_prod, List.map_map, List.finRange_succ, Function.comp_def,
          commutatorElement_def, mul_assoc])
    exact ⟨φ, fun i => hφ (cone i)⟩

/-- **The orders of the cones.** -/
theorem orderOf_orbifold_cone (htwo : ∀ i, 2 ≤ α i) (hcross : ε = false → g ≠ 0)
    (hsphere : ε = true → g = 0 → 3 ≤ r) (i : Fin r) :
    orderOf (PresentedGroup.of (cone i) : OrbifoldGroup ε g α) = α i := by
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (PresentedGroup.one_of_mem
    (Set.mem_insert_of_mem _ (⟨i, rfl⟩ : coneWord ε g α i ∈ Set.range (coneWord ε g α))))) ?_
  by_cases hg : g = 0
  · cases ε
    · exact absurd hg (hcross rfl)
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 3 := ⟨r - 3, by have := hsphere rfl hg; omega⟩
    subst hg
    obtain ⟨F, _, _, x, hx, hprod⟩ := exists_finite_sphere α htwo
    obtain ⟨φ, hφ⟩ := exists_orbifold_hom (ε := true) (g := 0) (α := α)
      (Sum.elim x fun p : Fin 0 × Bool => p.1.elim0)
      (fun i => by simp [cone, ← hx i, pow_orderOf_eq_one])
      (by simp only [cone, Sum.elim_inl]; rw [hprod]; simp [surfaceWord])
    rw [← hx i, ← show φ (PresentedGroup.of (cone i)) = x i from hφ (cone i)]
    exact orderOf_map_dvd φ _
  · obtain ⟨F, _, _, x, a, b, hx, hsq, hcomm⟩ :=
      exists_finite_surface α fun i => by have := htwo i; omega
    obtain ⟨φ, hφ⟩ := exists_orbifold_hom_surface (ε := ε) (α := α) hg x a b
      (fun i => by rw [← hx i, pow_orderOf_eq_one]) (fun _ => hcomm) fun _ => hsq
    rw [← hx i, ← hφ i]
    exact orderOf_map_dvd φ _

/-- An element with an image of infinite order has infinite order. -/
theorem exists_not_isOfFinOrder_of_map {Q G : Type*} [Group Q] [Group G] (φ : Q →* G) (q : Q)
    (h : ¬ IsOfFinOrder (φ q)) : ∃ q : Q, ¬ IsOfFinOrder q :=
  ⟨q, fun hq => h (φ.isOfFinOrder hq)⟩

/-- **Elements of infinite order in orbifold groups**: there is one unless the base is
spherical. -/
theorem exists_not_isOfFinOrder_orbifold (htwo : ∀ i, 2 ≤ α i) (hcross : ε = false → g ≠ 0)
    (hproj : ε = false → g = 1 → 2 ≤ r)
    (hsphere : ε = true → g = 0 → 4 ≤ r ∨ ∃ h : r = 3,
      α (Fin.cast h.symm 1) * α (Fin.cast h.symm 2) + α (Fin.cast h.symm 0) * α (Fin.cast h.symm 2)
          + α (Fin.cast h.symm 0) * α (Fin.cast h.symm 1) ≤
        α (Fin.cast h.symm 0) * α (Fin.cast h.symm 1) * α (Fin.cast h.symm 2)) :
    ∃ q : OrbifoldGroup ε g α, ¬ IsOfFinOrder q := by
  have hone : ¬ IsOfFinOrder (Multiplicative.ofAdd (1 : ℤ)) := fun h => by
    obtain ⟨k, hk, hk1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    have := congrArg Multiplicative.toAdd hk1
    simp only [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, mul_one] at this
    omega
  cases ε
  · have hg := hcross rfl
    obtain hg1 | hg2 : g = 1 ∨ 2 ≤ g := by omega
    · subst hg1
      obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by have := hproj rfl rfl; omega⟩
      obtain ⟨x, a, hx, hprod, hinf⟩ := exists_infinite_projective α htwo
      obtain ⟨φ, hφ⟩ := exists_orbifold_hom_surface (ε := false) (α := α) hg x a a
        (fun i => by rw [← hx i, pow_orderOf_eq_one]) nofun fun _ => hprod
      exact exists_not_isOfFinOrder_of_map φ ⁅PresentedGroup.of (cone 0), PresentedGroup.of (cone 1)⁆
        (by rwa [map_commutatorElement, hφ, hφ])
    · obtain ⟨m, rfl⟩ : ∃ m, g = m + 2 := ⟨g - 2, by omega⟩
      obtain ⟨φ, hφ⟩ := exists_orbifold_hom (ε := false) (g := m + 2) (α := α)
        (Sum.elim (fun _ => 1) fun p : Fin (m + 2) × Unit =>
          if p.1 = 0 then Multiplicative.ofAdd (1 : ℤ)
          else if p.1 = 1 then (Multiplicative.ofAdd (1 : ℤ))⁻¹ else 1) (fun i => by simp [cone])
        (by simp [cone, surfaceWord, map_list_prod, List.map_map, List.finRange_succ,
          Function.comp_def, Fin.succ_ne_zero, Fin.succ_succ_ne_one, pow_two, ← mul_assoc])
      refine exists_not_isOfFinOrder_of_map φ (PresentedGroup.of (Sum.inr ((0 : Fin (m + 2)), ()))) ?_
      rw [hφ]
      simpa using hone
  · obtain hg0 | hg1 : g = 0 ∨ 1 ≤ g := by omega
    · subst hg0
      rcases hsphere rfl rfl with hr | ⟨h, hineq⟩
      · obtain ⟨n, rfl⟩ : ∃ n, r = n + 3 := ⟨r - 3, by omega⟩
        obtain ⟨x, hx, hprod, hinf⟩ := exists_infinite_sphere (by omega) α htwo
        obtain ⟨φ, hφ⟩ := exists_orbifold_hom (ε := true) (g := 0) (α := α)
          (Sum.elim x fun p : Fin 0 × Bool => p.1.elim0)
          (fun i => by simp [cone, ← hx i, pow_orderOf_eq_one])
          (by simp only [cone, Sum.elim_inl]; rw [hprod]; simp [surfaceWord])
        exact exists_not_isOfFinOrder_of_map φ
          ⁅PresentedGroup.of (cone 0), PresentedGroup.of (cone 1)⁆
          (by rwa [map_commutatorElement, hφ, hφ, Sum.elim_inl, Sum.elim_inl])
      · subst h
        obtain ⟨x, y, hx, hy, hz, hinf⟩ :=
          exists_infinite_triangle (htwo 0) (htwo 1) (htwo 2) hineq
        obtain ⟨φ, hφ⟩ := exists_orbifold_hom (ε := true) (g := 0) (α := α)
          (Sum.elim ![x, y, (x * y)⁻¹] fun p : Fin 0 × Bool => p.1.elim0)
          (fun i => by
            simp only [cone, Sum.elim_inl]
            fin_cases i
            · simp [← hx, pow_orderOf_eq_one]
            · simp [← hy, pow_orderOf_eq_one]
            · show (x * y)⁻¹ ^ α 2 = 1
              rw [← hz, inv_pow, pow_orderOf_eq_one, inv_one])
          (by simp [cone, surfaceWord, List.ofFn_succ, mul_assoc])
        exact exists_not_isOfFinOrder_of_map φ
          ⁅PresentedGroup.of (cone 0), PresentedGroup.of (cone 1)⁆
          (by rw [map_commutatorElement, hφ, hφ]; simpa using hinf)
    · obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
      obtain ⟨φ, hφ⟩ := exists_orbifold_hom (ε := true) (g := m + 1) (α := α)
        (Sum.elim (fun _ => 1) fun p : Fin (m + 1) × Bool =>
          if p.1 = 0 ∧ p.2 = false then Multiplicative.ofAdd (1 : ℤ) else 1)
        (fun i => by simp [cone])
        (by simp [cone, surfaceWord, map_list_prod, List.map_map, List.finRange_succ,
          Function.comp_def, Fin.succ_ne_zero])
      refine exists_not_isOfFinOrder_of_map φ
        (PresentedGroup.of (Sum.inr ((0 : Fin (m + 1)), false))) ?_
      rw [hφ]
      simpa using hone

/-- **The infinite orbifold groups.** -/
theorem infinite_orbifoldGroup (htwo : ∀ i, 2 ≤ α i) (hcross : ε = false → g ≠ 0)
    (hproj : ε = false → g = 1 → 2 ≤ r)
    (hsphere : ε = true → g = 0 → 4 ≤ r ∨ ∃ h : r = 3,
      α (Fin.cast h.symm 1) * α (Fin.cast h.symm 2) + α (Fin.cast h.symm 0) * α (Fin.cast h.symm 2)
          + α (Fin.cast h.symm 0) * α (Fin.cast h.symm 1) ≤
        α (Fin.cast h.symm 0) * α (Fin.cast h.symm 1) * α (Fin.cast h.symm 2)) :
    Infinite (OrbifoldGroup ε g α) :=
  let ⟨q, hq⟩ := exists_not_isOfFinOrder_orbifold htwo hcross hproj hsphere
  not_finite_iff_infinite.1 fun _ => hq (isOfFinOrder_of_finite q)

section Symbol

variable {I : SeifertSymbol} {β : Fin r → ℤ} (hI : I.IsNormalised) (hX : ¬ I.IsExceptional)
  (hcross : I.orientableBase = false → I.genus ≠ 0)
  (hpairs : I.pairs = Finset.univ.val.map fun i => (α i, β i))
include hI hX hcross hpairs

omit hX hcross in
/-- The multiplicities of a symbol listed by `α` are at least two. -/
theorem two_le_of_pairs (i : Fin r) : 2 ≤ α i :=
  two_le_of_mem hI (x := (α i, β i))
    (hpairs ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))

/-- **The orders of the cones off the exceptional list.** -/
theorem orderOf_orbifold_cone_of_symbol (i : Fin r) :
    orderOf (PresentedGroup.of (cone i) : OrbifoldGroup I.orientableBase I.genus α) = α i := by
  refine orderOf_orbifold_cone (two_le_of_pairs hI hpairs) hcross (fun ho hg => ?_) i
  by_contra hr
  refine hX (isExceptional_of_sphere ho hg ?_)
  simp [hpairs]
  omega

/-- **The orbifold group of a base off the list is infinite unless it is spherical.** -/
theorem infinite_orbifoldGroup_of_symbol (hchar : baseChar I ≤ 0) :
    Infinite (OrbifoldGroup I.orientableBase I.genus α) := by
  refine infinite_orbifoldGroup (two_le_of_pairs hI hpairs) hcross (fun ho hg => ?_)
    fun ho hg => ?_
  · by_contra hr
    refine hX (isExceptional_of_projectivePlane ho hg ?_)
    simp [hpairs]
    omega
  · obtain hr | hr | hr : r ≤ 2 ∨ r = 3 ∨ 4 ≤ r := by omega
    · exact absurd (isExceptional_of_sphere ho hg (by simp [hpairs]; omega)) hX
    swap
    · exact Or.inl hr
    subst hr
    refine Or.inr ⟨rfl, ?_⟩
    have h2 := two_le_of_pairs hI hpairs
    rw [baseChar_of_triple ho hg (a := α 0) (b := α 1) (c := α 2)
      (by rw [hpairs]; simp [Fin.univ_succ, Multiset.insert_eq_cons])] at hchar
    have ha : (0 : ℚ) < α 0 := by exact_mod_cast (by have := h2 0; omega : 0 < α 0)
    have hb : (0 : ℚ) < α 1 := by exact_mod_cast (by have := h2 1; omega : 0 < α 1)
    have hc : (0 : ℚ) < α 2 := by exact_mod_cast (by have := h2 2; omega : 0 < α 2)
    field_simp at hchar
    simp only [Fin.cast_eq_self]
    exact_mod_cast (by linarith :
      (α 1 : ℚ) * α 2 + α 0 * α 2 + α 0 * α 1 ≤ α 0 * α 1 * α 2)

end Symbol

end NormalSurfaces.SeifertClass
