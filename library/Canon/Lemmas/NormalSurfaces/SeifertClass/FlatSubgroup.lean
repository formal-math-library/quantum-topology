/-
Free abelian subgroups of rank two in groups of Seifert fibred manifolds.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.FibreOrder
import Canon.Lemmas.NormalSurfaces.SeifertClass.OrbifoldFacts
import Canon.Lemmas.NormalSurfaces.SeifertClass.SphericalTriangles
import Mathlib.GroupTheory.Index

/-!
# Free abelian subgroups of rank two in Seifert groups

An orbifold group is finite or has an element of infinite order. In the first case the subgroup
of the fibre has finite index in the Seifert group. In the second the fibre has infinite order,
and with the square of a lift of that element it generates a free abelian subgroup of rank two.

## Main results

* `NormalSurfaces.SeifertClass.finite_or_exists_not_isOfFinOrder_orbifold`: the alternative.
* `NormalSurfaces.SeifertClass.exists_injective_int_prod_or_finiteIndex`: the free abelian
  subgroup, or the cyclic subgroup of finite index.
-/

open Function Subgroup
open scoped Pointwise

namespace NormalSurfaces.SeifertClass

variable {ε : Bool} {g r : ℕ} {α : Fin r → ℕ}

/-- A group whose generators are powers of one element of finite order is finite. -/
theorem finite_of_generators_mem_zpowers {X : Type*} {R : Set (FreeGroup X)}
    {z : PresentedGroup R} (hz : IsOfFinOrder z)
    (h : ∀ a, PresentedGroup.of a ∈ zpowers z) : Finite (PresentedGroup R) := by
  have htop : zpowers z = ⊤ := by
    rw [eq_top_iff, ← PresentedGroup.closure_range_of, closure_le]
    rintro _ ⟨a, rfl⟩
    exact h a
  have : Finite (zpowers z) := hz.finite_zpowers
  exact Finite.of_surjective (zpowers z).subtype fun q => ⟨⟨q, htop ▸ mem_top q⟩, rfl⟩

/-- Two involutions with product of finite order generate a finite group. -/
theorem finite_of_involutions {Q : Type*} [Group Q] {x y : Q} (hgen : closure {x, y} = ⊤)
    (hx : x * x = 1) (hy : y * y = 1) (hxy : IsOfFinOrder (x * y)) : Finite Q := by
  set N := zpowers (x * y) with hN
  have hy' : y = x * (x * y) := by rw [← mul_assoc, hx, one_mul]
  have hflip : ∀ n ∈ N, x * n * x ∈ N := fun n hn => by
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hn
    refine mem_zpowers_iff.2 ⟨-k, ?_⟩
    have hxi : x⁻¹ = x := inv_eq_of_mul_eq_one_left hx
    have hyi : y⁻¹ = y := inv_eq_of_mul_eq_one_left hy
    conv_rhs => arg 2; rw [← hxi]
    rw [← conj_zpow, hxi, ← mul_assoc, hx, one_mul, zpow_neg, ← inv_zpow, mul_inv_rev, hxi, hyi]
  have hmem : ∀ q, q ∈ N ∨ x * q ∈ N := fun q => by
    have hq : q ∈ closure {x, y} := hgen ▸ mem_top q
    induction hq using closure_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · exact Or.inr (by rw [hx]; exact one_mem N)
      · exact Or.inr (mem_zpowers _)
    | one => exact Or.inl (one_mem N)
    | mul a b _ _ ha hb =>
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact Or.inl (mul_mem ha hb)
      · refine Or.inr ?_
        have := mul_mem (hflip a ha) hb
        rwa [mul_assoc, ← mul_assoc x x b, hx, one_mul, mul_assoc] at this
      · exact Or.inr (mul_assoc x a b ▸ mul_mem ha hb)
      · refine Or.inl ?_
        have := mul_mem (hflip _ ha) hb
        rwa [← mul_assoc x x a, hx, one_mul, mul_assoc, ← mul_assoc x x b, hx, one_mul] at this
    | inv a _ ha =>
      rcases ha with ha | ha
      · exact Or.inl (inv_mem ha)
      · refine Or.inr ?_
        have := hflip _ (inv_mem ha)
        rw [mul_inv_rev, inv_eq_of_mul_eq_one_left hx] at this
        rwa [mul_assoc, mul_assoc, hx, mul_one] at this
  have hfinN : ((N : Set Q)).Finite := hxy.finite_zpowers
  refine Set.finite_univ_iff.1 ((hfinN.union (hfinN.image (x * ·))).subset fun q _ => ?_)
  rcases hmem q with hq | hq
  · exact Or.inl hq
  · exact Or.inr ⟨x * q, hq, by show x * (x * q) = q; rw [← mul_assoc, hx, one_mul]⟩

/-- The relation of a cone in an orbifold group. -/
theorem orbifold_cone_rel (i : Fin r) :
    (PresentedGroup.of (cone i) : OrbifoldGroup ε g α) ^ α i = 1 :=
  PresentedGroup.one_of_mem (rels := orbifoldRels ε g α) (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

/-- The relation of the base in an orbifold group. -/
theorem orbifold_base_rel :
    (List.ofFn fun i : Fin r => (PresentedGroup.of (cone i) : OrbifoldGroup ε g α)).prod *
      PresentedGroup.mk (orbifoldRels ε g α) (surfaceWord ε g r) = 1 := by
  have h := PresentedGroup.one_of_mem (rels := orbifoldRels ε g α) (Set.mem_insert _ _)
  rw [baseWord, map_mul, map_list_prod, List.map_map] at h
  rw [List.ofFn_eq_map]
  exact h

/-- A cone element has finite order. -/
theorem isOfFinOrder_cone (hα : ∀ i, 2 ≤ α i) (i : Fin r) :
    IsOfFinOrder (PresentedGroup.of (cone i) : OrbifoldGroup ε g α) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨α i, by have := hα i; omega, orbifold_cone_rel i⟩

/-- The spherical orbifold groups over the sphere are finite. -/
theorem finite_orbifold_sphere {α : Fin r → ℕ} (hα : ∀ i, 2 ≤ α i) (hr : r ≤ 3)
    (hlt : ∀ h : r = 3,
      α (Fin.cast h.symm 0) * α (Fin.cast h.symm 1) * α (Fin.cast h.symm 2) <
        α (Fin.cast h.symm 1) * α (Fin.cast h.symm 2) + α (Fin.cast h.symm 0) * α (Fin.cast h.symm 2)
          + α (Fin.cast h.symm 0) * α (Fin.cast h.symm 1)) :
    Finite (OrbifoldGroup true 0 α) := by
  have hrel := orbifold_base_rel (ε := true) (g := 0) (α := α)
  simp only [surfaceWord, List.finRange_zero, List.map_nil, List.prod_nil, map_one,
    mul_one] at hrel
  obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  · refine finite_of_generators_mem_zpowers (z := 1) IsOfFinOrder.one ?_
    rintro (i | ⟨i, -⟩) <;> exact i.elim0
  · refine finite_of_generators_mem_zpowers (isOfFinOrder_cone hα 0) ?_
    rintro (i | ⟨i, -⟩)
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact mem_zpowers _
    · exact i.elim0
  · simp [List.ofFn_succ] at hrel
    refine finite_of_generators_mem_zpowers (isOfFinOrder_cone hα 0) ?_
    rintro (i | ⟨i, -⟩)
    · fin_cases i
      · exact mem_zpowers _
      · exact mem_zpowers_iff.2 ⟨-1, by simpa using inv_eq_of_mul_eq_one_right hrel⟩
    · exact i.elim0
  simp only [Fin.cast_eq_self, forall_true_left] at hlt
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Fin.succ_zero_eq_one] at hrel
  -- two cones of order two
  have htwo : ∀ i j k : Fin 3, (∀ t, t = i ∨ t = j ∨ t = k) →
      (PresentedGroup.of (cone i) : OrbifoldGroup true 0 α) * PresentedGroup.of (cone j) *
        PresentedGroup.of (cone k) = 1 → α i = 2 → α j = 2 →
      Finite (OrbifoldGroup true 0 α) := by
    intro i j k hcov hijk hi hj
    have hk : (PresentedGroup.of (cone i) : OrbifoldGroup true 0 α) * PresentedGroup.of (cone j) =
        (PresentedGroup.of (cone k))⁻¹ := eq_inv_of_mul_eq_one_left hijk
    refine finite_of_involutions (x := PresentedGroup.of (cone i))
      (y := PresentedGroup.of (cone j)) ?_ ?_ ?_ (hk ▸ (isOfFinOrder_cone hα k).inv)
    · rw [eq_top_iff, ← PresentedGroup.closure_range_of, closure_le]
      rintro _ ⟨t | ⟨t, -⟩, rfl⟩
      · rcases hcov t with rfl | rfl | rfl
        · exact subset_closure (by simp)
        · exact subset_closure (by simp)
        · show PresentedGroup.of (cone t) ∈ Subgroup.closure _
          rw [eq_inv_of_mul_eq_one_right hijk]
          exact inv_mem (mul_mem (subset_closure (by simp)) (subset_closure (by simp)))
      · exact t.elim0
    · rw [← pow_two]; exact hi ▸ orbifold_cone_rel i
    · rw [← pow_two]; exact hj ▸ orbifold_cone_rel j
  have h012 : (PresentedGroup.of (cone 0) : OrbifoldGroup true 0 α) * PresentedGroup.of (cone 1) *
      PresentedGroup.of (cone 2) = 1 := by rw [mul_assoc]; exact hrel
  by_cases h01 : α 0 = 2 ∧ α 1 = 2
  · exact htwo 0 1 2 (by decide) h012 h01.1 h01.2
  by_cases h12 : α 1 = 2 ∧ α 2 = 2
  · exact htwo 1 2 0 (by decide) (mul_eq_one_comm.1 hrel) h12.1 h12.2
  by_cases h20 : α 2 = 2 ∧ α 0 = 2
  · exact htwo 2 0 1 (by decide) (by rw [mul_assoc]; exact mul_eq_one_comm.1 h012) h20.1 h20.2
  -- one cone of order two, the others three and at most five
  have key : ∀ a b c : ℕ, 2 ≤ a → 3 ≤ b → 3 ≤ c →
      a * b * c < b * c + a * c + a * b → a = 2 ∧
        (b = 3 ∧ c = 3 ∨ b = 3 ∧ c = 4 ∨ b = 4 ∧ c = 3 ∨ b = 3 ∧ c = 5 ∨ b = 5 ∧ c = 3) := by
    intro a b c ha hb hc h
    have ha2 : a = 2 := by
      by_contra hne
      have ha3 : 3 ≤ a := by omega
      nlinarith [Nat.mul_le_mul_right (b * c) ha3, Nat.mul_le_mul_right (a * c) hb,
        Nat.mul_le_mul_right (a * b) hc]
    subst ha2
    have hb5 : b ≤ 5 := by
      by_contra hne
      nlinarith [Nat.mul_le_mul_right c (show 6 ≤ b by omega), Nat.mul_le_mul_left b hc]
    have hc5 : c ≤ 5 := by
      by_contra hne
      nlinarith [Nat.mul_le_mul_left b (show 6 ≤ c by omega), Nat.mul_le_mul_right c hb]
    refine ⟨rfl, ?_⟩
    interval_cases b <;> interval_cases c <;> omega
  obtain ⟨n, hn, hperm⟩ : ∃ n, (n = 3 ∨ n = 4 ∨ n = 5) ∧
      Finset.univ.val.map α = {2, 3, n} := by
    have := hα 0; have := hα 1; have := hα 2
    have hm : Finset.univ.val.map α = {α 0, α 1, α 2} := by
      simp [Fin.univ_succ, Multiset.insert_eq_cons]
    rw [hm]
    by_cases h0 : α 0 = 2
    · obtain ⟨-, h⟩ := key (α 0) (α 1) (α 2) (by omega) (by omega) (by omega) (by linarith)
      rw [h0]
      rcases h with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ <;> rw [p, q]
      exacts [⟨3, by omega, rfl⟩, ⟨4, by omega, rfl⟩, ⟨4, by omega, by decide⟩,
        ⟨5, by omega, rfl⟩, ⟨5, by omega, by decide⟩]
    by_cases h1 : α 1 = 2
    · obtain ⟨-, h⟩ := key (α 1) (α 0) (α 2) (by omega) (by omega) (by omega) (by linarith)
      rw [h1]
      rcases h with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ <;> rw [p, q]
      exacts [⟨3, by omega, by decide⟩, ⟨4, by omega, by decide⟩, ⟨4, by omega, by decide⟩,
        ⟨5, by omega, by decide⟩, ⟨5, by omega, by decide⟩]
    obtain ⟨h2, h⟩ := key (α 2) (α 0) (α 1) (by omega) (by omega) (by omega) (by linarith)
    rw [h2]
    rcases h with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ <;> rw [p, q]
    exacts [⟨3, by omega, by decide⟩, ⟨4, by omega, by decide⟩, ⟨4, by omega, by decide⟩,
      ⟨5, by omega, by decide⟩, ⟨5, by omega, by decide⟩]
  exact (sphericalTriangle_facts hn hperm).1

/-- The spherical orbifold groups over the projective plane are finite. -/
theorem finite_orbifold_projective {α : Fin r → ℕ} (hα : ∀ i, 2 ≤ α i) (hr : r ≤ 1) :
    Finite (OrbifoldGroup false 1 α) := by
  have hrel := orbifold_base_rel (ε := false) (g := 1) (α := α)
  set a : OrbifoldGroup false 1 α := PresentedGroup.of (Sum.inr ((0 : Fin 1), ())) with ha
  have hsurf : PresentedGroup.mk (orbifoldRels false 1 α) (surfaceWord false 1 r) = a ^ 2 := by
    simp [surfaceWord, List.finRange_succ, ha, PresentedGroup.of]
  rw [hsurf] at hrel
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  · refine finite_of_generators_mem_zpowers (z := a)
      (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by simpa using hrel⟩) ?_
    rintro (i | ⟨i, u⟩)
    · exact i.elim0
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact mem_zpowers _
  · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at hrel
    have hfin : IsOfFinOrder (a ^ 2) :=
      eq_inv_of_mul_eq_one_right hrel ▸ (isOfFinOrder_cone hα 0).inv
    refine finite_of_generators_mem_zpowers (z := a) (hfin.of_pow two_ne_zero) ?_
    rintro (i | ⟨i, u⟩)
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact eq_inv_of_mul_eq_one_left hrel ▸ inv_mem (pow_mem (mem_zpowers _) 2)
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact mem_zpowers _

/-- **An orbifold group is finite or has an element of infinite order.** -/
theorem finite_or_exists_not_isOfFinOrder_orbifold (htwo : ∀ i, 2 ≤ α i)
    (hcross : ε = false → g ≠ 0) :
    Finite (OrbifoldGroup ε g α) ∨ ∃ q : OrbifoldGroup ε g α, ¬ IsOfFinOrder q := by
  by_cases hproj : ε = false → g = 1 → 2 ≤ r
  swap
  · obtain ⟨rfl, rfl, hr⟩ : ε = false ∧ g = 1 ∧ r < 2 := by simpa using hproj
    exact Or.inl (finite_orbifold_projective htwo (by omega))
  by_cases hsphere : ε = true → g = 0 → 4 ≤ r ∨ ∃ h : r = 3,
      α (Fin.cast h.symm 1) * α (Fin.cast h.symm 2) + α (Fin.cast h.symm 0) * α (Fin.cast h.symm 2)
          + α (Fin.cast h.symm 0) * α (Fin.cast h.symm 1) ≤
        α (Fin.cast h.symm 0) * α (Fin.cast h.symm 1) * α (Fin.cast h.symm 2)
  · exact Or.inr (exists_not_isOfFinOrder_orbifold htwo hcross hproj hsphere)
  · push Not at hsphere
    obtain ⟨rfl, rfl, hr, hlt⟩ := hsphere
    exact Or.inl (finite_orbifold_sphere htwo (by omega) hlt)

/-- Commuting elements of which the first has infinite order and the second no power other than
the zeroth in the powers of the first generate a free abelian group of rank two. -/
theorem exists_injective_int_prod_of_commute {G : Type*} [Group G] {h a : G}
    (hc : Commute h a) (hh : ¬ IsOfFinOrder h) (ha : ∀ n : ℤ, a ^ n ∈ zpowers h → n = 0) :
    ∃ f : Multiplicative (ℤ × ℤ) →* G, Injective f := by
  let f : Multiplicative (ℤ × ℤ) →* G :=
    { toFun := fun x => h ^ x.toAdd.1 * a ^ x.toAdd.2
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        exact Commute.mul_mul_mul_comm (hc.zpow_zpow _ _) _ _ }
  refine ⟨f, (injective_iff_map_eq_one f).2 fun x hx => ?_⟩
  have h2 : x.toAdd.2 = 0 :=
    ha _ (mem_zpowers_iff.2 ⟨-x.toAdd.1, by rw [zpow_neg]; exact inv_eq_of_mul_eq_one_right hx⟩)
  have h1 : h ^ x.toAdd.1 = 1 := by simpa [f, h2] using hx
  refine Multiplicative.toAdd.injective (Prod.ext ?_ h2)
  exact injective_zpow_iff_not_isOfFinOrder.2 hh (h1.trans (zpow_zero h).symm)

/-- **The group of a Seifert fibred manifold has a free abelian subgroup of rank two, or a
cyclic subgroup of finite index.** -/
theorem exists_injective_int_prod_or_finiteIndex (β : Fin r → ℤ) (b : ℤ) (htwo : ∀ i, 2 ≤ α i)
    (hcross : ε = false → g ≠ 0) :
    (∃ f : Multiplicative (ℤ × ℤ) →* SeifertGroup ε g α β b, Injective f) ∨
      ∃ z : SeifertGroup ε g α β b, (zpowers z).FiniteIndex := by
  rcases finite_or_exists_not_isOfFinOrder_orbifold htwo hcross with hfin | ⟨q, hq⟩
  · refine Or.inr ⟨PresentedGroup.of none, ?_⟩
    rw [← ker_toOrbifold]
    exact ⟨by
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 toOrbifold_surjective, card_top]
      exact Nat.card_pos.ne'⟩
  have : Infinite (OrbifoldGroup ε g α) :=
    not_finite_iff_infinite.1 fun _ => hq (isOfFinOrder_of_finite q)
  have hsphere : ε = true → g = 0 → 3 ≤ r := by
    rintro rfl rfl
    by_contra hr
    have := finite_orbifold_sphere htwo (by omega) fun h => absurd h (by omega)
    exact not_finite (OrbifoldGroup true 0 α)
  have hfib : ¬ IsOfFinOrder (PresentedGroup.of none : SeifertGroup ε g α β b) :=
    not_isOfFinOrder_fibre (fun i => by have := htwo i; omega)
      (orderOf_orbifold_cone htwo hcross hsphere)
  obtain ⟨a, rfl⟩ := toOrbifold_surjective (β := β) (b := b) q
  refine Or.inl (exists_injective_int_prod_of_commute (a := a ^ 2) ?_ hfib fun n hn => ?_)
  · have h := conj_fibre (a ^ 2)
    simp only [map_pow, Int.units_sq, Units.val_one, zpow_one] at h
    exact (mul_inv_eq_iff_eq_mul.1 h).symm
  · rw [← ker_toOrbifold, MonoidHom.mem_ker, map_zpow, map_pow] at hn
    by_contra hn0
    refine hq (isOfFinOrder_iff_zpow_eq_one.2 ⟨2 * n, by omega, ?_⟩)
    rw [zpow_mul, zpow_two, ← pow_two]
    exact hn

end NormalSurfaces.SeifertClass
