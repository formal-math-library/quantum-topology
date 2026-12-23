/-
The translation lattices of the four Euclidean bases whose translations form normal subgroups.
-/
import Canon.Lemmas.LowDimensionalTopology.ClosedFibred.Lattice
import Canon.Lemmas.LowDimensionalTopology.ClosedFibred.Maps
import Canon.Lemmas.NormalSurfaces.SeifertClass.FlatSubgroup
import Canon.Lemmas.NormalSurfaces.SeifertClass.TorusBase

/-!
# The Seifert groups over the torus, the Klein bottle, the pillow and the projective plane

For each of the torus and the Klein bottle without cones, the sphere with four cones of order two
and the projective plane with two, two lifts of translations are written down, with their
commutator `h ^ N`; here `N` is a multiple of the Euler number, so the group is Nil or flat as
that number is not or is zero.

## Main results

* `LowDimensionalTopology.ClosedFibred.exists_fibreLattice_torus`, `exists_fibreLattice_klein`,
  `exists_fibreLattice_pillow`, `exists_fibreLattice_projective`.
-/

open NormalSurfaces.SeifertClass
open Subgroup hiding subset_closure

namespace LowDimensionalTopology.ClosedFibred

section Identities

variable {G : Type*} [Group G]

/-- The commutator of translations over the pillow. -/
theorem pillow_conj {c₁ c₂ c₃ c₄ h : G} {b : ℤ} (h₂ : Commute c₂ h) (h₃ : Commute c₃ h)
    (h₁ : Commute c₁ h) (e₁ : c₁ * c₁ = h⁻¹) (e₂ : c₂ * c₂ = h⁻¹) (e₃ : c₃ * c₃ = h⁻¹)
    (e₄ : c₄ * c₄ = h⁻¹) (hp : c₁ * c₂ * c₃ * c₄ = h ^ b) :
    c₁ * c₂ * (c₂ * c₃) * (c₁ * c₂)⁻¹ = c₂ * c₃ * h ^ (-2 * (b + 2)) := by
  have h₁₂₃ : Commute (c₁ * c₂ * c₃) h := (h₁.mul_left h₂).mul_left h₃
  have hc₄ : c₄ = (c₁ * c₂ * c₃)⁻¹ * h ^ b := eq_inv_mul_iff_mul_eq.2 hp
  have hsq : c₁ * c₂ * c₃ * (c₁ * c₂ * c₃) = h ^ (2 * b + 1) := by
    rw [hc₄, show ∀ x y : G, x⁻¹ * y * (x⁻¹ * y) = x⁻¹ * (y * x⁻¹) * y from fun x y => by group,
      ← ((h₁₂₃.zpow_right b).inv_left).eq] at e₄
    have e : (c₁ * c₂ * c₃)⁻¹ * (c₁ * c₂ * c₃)⁻¹ = h⁻¹ * h ^ (-b) * h ^ (-b) := by
      rw [← e₄]
      group
    rw [← mul_inv_rev] at e
    rw [← inv_inv (c₁ * c₂ * c₃ * (c₁ * c₂ * c₃)), e]
    group
  have hL : c₁ * c₂ * (c₂ * c₃) = c₁ * c₃ * h⁻¹ := by
    rw [mul_assoc c₁, ← mul_assoc c₂, e₂, ← h₃.inv_right.eq, mul_assoc]
  have hR : c₂ * c₃ * (c₁ * c₂) = c₁ * c₃ * h ^ (2 * b + 3) := by
    have e : c₂ * c₃ * (c₁ * c₂) = c₁⁻¹ * (c₁ * c₂ * c₃ * (c₁ * c₂ * c₃)) * c₃⁻¹ := by group
    have i₁ : c₁⁻¹ = c₁ * h := by
      rw [inv_eq_iff_mul_eq_one, ← mul_assoc, e₁, inv_mul_cancel]
    have i₃ : c₃⁻¹ = c₃ * h := by
      rw [inv_eq_iff_mul_eq_one, ← mul_assoc, e₃, inv_mul_cancel]
    rw [e, hsq, i₁, i₃, mul_assoc c₁ h, ← zpow_one_add, ← mul_assoc, mul_assoc c₁,
      (h₃.zpow_right _).symm.eq, ← mul_assoc, mul_assoc, ← zpow_add_one]
    congr 2
    ring
  have hk := ((h₁.mul_left h₂).zpow_right (-2 * (b + 2))).eq
  rw [mul_inv_eq_iff_eq_mul, mul_assoc (c₂ * c₃), ← hk, ← mul_assoc (c₂ * c₃), hR, hL,
      mul_assoc (c₁ * c₃),
    ← zpow_add, ← zpow_neg_one]
  congr 2
  ring

/-- The commutator of translations over the Klein bottle. -/
theorem klein_conj {a₁ a₂ h : G} {b : ℤ} (h₁ : a₁ * h * a₁⁻¹ = h⁻¹) (h₂ : a₂ * h * a₂⁻¹ = h⁻¹)
    (hp : a₁ * a₁ * (a₂ * a₂) = h ^ b) :
    a₁ * a₁ * (a₁ * a₂) * (a₁ * a₁)⁻¹ = a₁ * a₂ * h ^ (-2 * b) := by
  have m₂ : ∀ k : ℤ, a₂ * h ^ k * a₂⁻¹ = h ^ (-k) := fun k => by
    rw [← conj_zpow, h₂, inv_zpow']
  have i₂ : ∀ k : ℤ, a₂⁻¹ * h ^ k * a₂ = h ^ (-k) := fun k => by
    have := m₂ (-k)
    rw [neg_neg] at this
    rw [← this]
    group
  have m₁ : ∀ k : ℤ, a₁ * h ^ k * a₁⁻¹ = h ^ (-k) := fun k => by
    rw [← conj_zpow, h₁, inv_zpow']
  have hA : a₁ * a₁ = h ^ b * (a₂ * a₂)⁻¹ := eq_mul_inv_of_mul_eq hp
  -- `a₂` commutes with its square
  have e₂ : a₂ * (a₁ * a₁) * a₂⁻¹ = h ^ (-2 * b) * (a₁ * a₁) := by
    rw [hA, show a₂ * (h ^ b * (a₂ * a₂)⁻¹) * a₂⁻¹ = a₂ * h ^ b * a₂⁻¹ * (a₂ * a₂)⁻¹ by group,
      m₂, ← mul_assoc, ← zpow_add]
    congr 2
    ring
  have e₃ : a₂ * (a₁ * a₁) = h ^ (-2 * b) * (a₁ * a₁) * a₂ := mul_inv_eq_iff_eq_mul.1 e₂
  have e₄ : a₂⁻¹ * (a₁ * a₁) * a₂ = h ^ (-2 * b) * (a₁ * a₁) := by
    have h3 := congrArg (fun x => a₂⁻¹ * x * a₂) e₂
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at h3
    rw [show a₂⁻¹ * (h ^ (-2 * b) * (a₁ * (a₁ * a₂))) =
      a₂⁻¹ * h ^ (-2 * b) * a₂ * (a₂⁻¹ * (a₁ * a₁) * a₂) by group, i₂] at h3
    conv_rhs => rw [h3]
    rw [← mul_assoc (h ^ (-2 * b)), ← zpow_add,
      show -2 * b + -(-2 * b) = 0 by ring, zpow_zero, one_mul]
  rw [mul_inv_eq_iff_eq_mul, mul_assoc (a₁ * a₂), ← e₄]
  group

/-- The commutator of translations over the projective plane with two cones. -/
theorem projective_conj {c₁ c₂ a h : G} {b : ℤ} (h₁ : Commute c₁ h) (h₂ : Commute c₂ h)
    (ha : a * h * a⁻¹ = h⁻¹) (e₁ : c₁ * c₁ = h⁻¹) (e₂ : c₂ * c₂ = h⁻¹)
    (hp : c₁ * c₂ * (a * a) = h ^ b) :
    a * c₁ * a⁻¹ * c₁ * (c₁ * c₂) * (a * c₁ * a⁻¹ * c₁)⁻¹ = c₁ * c₂ * h ^ (-4 * (b + 1)) := by
  have hA : Commute (c₁ * c₂) h := h₁.mul_left h₂
  have mh : ∀ k : ℤ, a * h ^ k * a⁻¹ = h ^ (-k) := fun k => by rw [← conj_zpow, ha, inv_zpow']
  have mh' : ∀ k : ℤ, a⁻¹ * h ^ k * a = h ^ (-k) := fun k => by
    have := mh (-k)
    rw [neg_neg] at this
    rw [← this]
    group
  have haa : a * a = (c₁ * c₂)⁻¹ * h ^ b := eq_inv_mul_iff_mul_eq.2 hp
  have i₁ : c₁⁻¹ = c₁ * h := by rw [inv_eq_iff_mul_eq_one, ← mul_assoc, e₁, inv_mul_cancel]
  have i₂ : c₂⁻¹ = c₂ * h := by rw [inv_eq_iff_mul_eq_one, ← mul_assoc, e₂, inv_mul_cancel]
  set A := c₁ * c₂ with hAdef
  have hAinv : A⁻¹ = c₂ * c₁ * h ^ (2 : ℤ) := by
    rw [hAdef, mul_inv_rev, i₁, i₂, mul_assoc c₂, ← mul_assoc h, ← h₁.eq, zpow_two]
    simp only [mul_assoc]
  have hcA : c₁ * A * c₁⁻¹ = A⁻¹ * h ^ (-2 : ℤ) := by
    rw [hAdef] at hAinv ⊢
    rw [hAinv, show c₁ * (c₁ * c₂) * c₁⁻¹ = c₁ * c₁ * (c₂ * c₁⁻¹) by group, e₁, i₁,
      ← mul_assoc c₂, ← mul_assoc, ← ((h₂.mul_left h₁).inv_right).eq, inv_mul_cancel_right,
      mul_assoc (c₂ * c₁), ← zpow_add]
    norm_num
  have haA : a * A * a⁻¹ = A * h ^ (-2 * b) := by
    have e : A = h ^ b * (a * a)⁻¹ := eq_mul_inv_of_mul_eq hp
    rw [show a * A * a⁻¹ = a * (h ^ b * (a * a)⁻¹) * a⁻¹ by rw [← e],
      show a * (h ^ b * (a * a)⁻¹) * a⁻¹ = a * h ^ b * a⁻¹ * (a * a)⁻¹ by group, mh,
      show (a * a)⁻¹ = h ^ (-b) * A by rw [haa]; group, ← mul_assoc, ← zpow_add,
      ← (hA.zpow_right _).eq]
    congr 2
    ring
  have haA' : a⁻¹ * A * a = A * h ^ (-2 * b) := by
    have h4 := congrArg (fun x => a⁻¹ * x * a) haA
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at h4
    rw [show a⁻¹ * (A * (h ^ (-2 * b) * a)) =
      a⁻¹ * A * a * (a⁻¹ * h ^ (-2 * b) * a) by group, mh', ← mul_inv_eq_iff_eq_mul] at h4
    rw [← h4, ← zpow_neg, neg_neg]
  -- the inner conjugation
  have hin : c₁ * (a⁻¹ * (c₁ * A * c₁⁻¹) * a) * c₁⁻¹ = A * h ^ (2 * b + 2 + 2) := by
    have e : a⁻¹ * (c₁ * A * c₁⁻¹) * a = A⁻¹ * h ^ (2 * b + 2) := by
      rw [hcA, show a⁻¹ * (A⁻¹ * h ^ (-2 : ℤ)) * a = (a⁻¹ * A * a)⁻¹ * (a⁻¹ * h ^ (-2 : ℤ) * a) by
        group, haA', mh', mul_inv_rev, ← zpow_neg, ← ((hA.zpow_right _).inv_left).eq,
        mul_assoc, ← zpow_add]
      congr 2
      ring
    rw [e, show c₁ * (A⁻¹ * h ^ (2 * b + 2)) * c₁⁻¹ =
      (c₁ * A * c₁⁻¹)⁻¹ * (c₁ * h ^ (2 * b + 2) * c₁⁻¹) by group,
      mul_inv_eq_of_eq_mul (h₁.zpow_right _).eq, hcA, mul_inv_rev, inv_inv, ← zpow_neg,
      ← (hA.zpow_right _).eq, mul_assoc, ← zpow_add]
    congr 2
    ring
  have hout : a * (A * h ^ (2 * b + 2 + 2)) * a⁻¹ = A * h ^ (-4 * (b + 1)) := by
    rw [show a * (A * h ^ (2 * b + 2 + 2)) * a⁻¹ =
      a * A * a⁻¹ * (a * h ^ (2 * b + 2 + 2) * a⁻¹) by group, haA, mh, mul_assoc, ← zpow_add]
    congr 2
    ring
  rw [← hout, ← hin]
  group

end Identities

section Families

variable {ε : Bool} {g r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ}

/-- The image of a generator in the orbifold group. -/
theorem toOrbifold_of (a : Gen ε g r) :
    toOrbifold ε g α β b (PresentedGroup.of (some a)) = PresentedGroup.of a :=
  PresentedGroup.toGroup.of _

end Families

/-- **The lattice over the torus.** -/
theorem exists_fibreLattice_torus {α : Fin 0 → ℕ} {β : Fin 0 → ℤ} (b : ℤ) :
    ∃ A B : SeifertGroup true 1 α β b,
      IsFibreLattice (toOrbifold true 1 α β b) (PresentedGroup.of none) A B b := by
  refine ⟨PresentedGroup.of (some (Sum.inr (0, false))),
    PresentedGroup.of (some (Sum.inr (0, true))), commute_fibre_torus _, commute_fibre_torus _,
    by rw [conj_torus_gen]; exact ((commute_fibre_torus _).zpow_right b).symm.eq, ?_⟩
  rw [toOrbifold_of, toOrbifold_of]
  refine index_ne_zero_of_reps (PresentedGroup.closure_range_of _) (fun _ : Fin 1 => 1)
    ⟨0, one_mem _⟩ ?_
  rintro _ ⟨a, rfl⟩ -
  refine ⟨0, ?_⟩
  rcases torus_gen_cases a with rfl | rfl <;>
    exact by simpa using Subgroup.subset_closure (by simp)

/-- **The lattice over the Klein bottle.** -/
theorem exists_fibreLattice_klein {α : Fin 0 → ℕ} {β : Fin 0 → ℤ} (b : ℤ) :
    ∃ A B : SeifertGroup false 2 α β b,
      IsFibreLattice (toOrbifold false 2 α β b) (PresentedGroup.of none) A B (-2 * b) := by
  have F := isSeifertFamily_of (ε := false) (g := 2) (α := α) (β := β) (b := b)
  set h : SeifertGroup false 2 α β b := PresentedGroup.of none
  set a₁ : SeifertGroup false 2 α β b := PresentedGroup.of (some (Sum.inr (0, ()))) with ha₁
  set a₂ : SeifertGroup false 2 α β b := PresentedGroup.of (some (Sum.inr (1, ()))) with ha₂
  have h₁ : a₁ * h * a₁⁻¹ = h⁻¹ := by simpa [baseSign] using F.conj (Sum.inr (0, ()))
  have h₂ : a₂ * h * a₂⁻¹ = h⁻¹ := by simpa [baseSign] using F.conj (Sum.inr (1, ()))
  have hp : a₁ * a₁ * (a₂ * a₂) = h ^ b := by
    simpa [surfaceWord, List.finRange_succ, pow_two, ha₁, ha₂] using F.base
  have hc : ∀ x y : SeifertGroup false 2 α β b, x * h * x⁻¹ = h⁻¹ → y * h * y⁻¹ = h⁻¹ →
      Commute (x * y) h := fun x y hx hy => by
    have e : x * y * h * (x * y)⁻¹ = h := by
      rw [show x * y * h * (x * y)⁻¹ = x * (y * h * y⁻¹) * x⁻¹ by group, hy,
        show x * h⁻¹ * x⁻¹ = (x * h * x⁻¹)⁻¹ by group, hx, inv_inv]
    exact mul_inv_eq_iff_eq_mul.1 e
  refine ⟨a₁ * a₁, a₁ * a₂, hc _ _ h₁ h₁, hc _ _ h₁ h₂, klein_conj h₁ h₂ hp, ?_⟩
  simp only [map_mul, ha₁, ha₂, toOrbifold_of]
  set u : OrbifoldGroup false 2 α := PresentedGroup.of (Sum.inr (0, ())) with hu
  set v : OrbifoldGroup false 2 α := PresentedGroup.of (Sum.inr (1, ())) with hv
  have huv : u * u * (v * v) = 1 := by
    simpa [surfaceWord, List.finRange_succ, pow_two, hu, hv, PresentedGroup.of] using
      orbifold_base_rel (ε := false) (g := 2) (α := α)
  set H := closure {u * u, u * v}
  have hA : u * u ∈ H := Subgroup.subset_closure (by simp)
  have hB : u * v ∈ H := Subgroup.subset_closure (by simp)
  refine index_ne_zero_of_reps (PresentedGroup.closure_range_of _) ![1, u] ⟨0, one_mem H⟩ ?_
  rintro _ ⟨a | ⟨j, ⟨⟩⟩, rfl⟩ i
  · exact a.elim0
  fin_cases j <;> fin_cases i
  · exact ⟨1, by simp [hu]⟩
  · exact ⟨0, by simpa [hu] using hA⟩
  · refine ⟨1, ?_⟩
    show u⁻¹ * (v * 1) ∈ H
    rw [show u⁻¹ * (v * 1) = (u * u)⁻¹ * (u * v) by group]
    exact mul_mem (inv_mem hA) hB
  · refine ⟨0, ?_⟩
    show (1 : OrbifoldGroup false 2 α)⁻¹ * (v * u) ∈ H
    rw [show (1 : OrbifoldGroup false 2 α)⁻¹ * (v * u) = v⁻¹ * (v * v) * u by group,
      eq_inv_of_mul_eq_one_right huv, show v⁻¹ * (u * u)⁻¹ * u = (u * v)⁻¹ by group]
    exact inv_mem hB

/-- **The lattice over the pillow.** -/
theorem exists_fibreLattice_pillow {α : Fin 4 → ℕ} {β : Fin 4 → ℤ} (b : ℤ) (hα : ∀ i, α i = 2)
    (hβ : ∀ i, β i = 1) :
    ∃ A B : SeifertGroup true 0 α β b,
      IsFibreLattice (toOrbifold true 0 α β b) (PresentedGroup.of none) A B (-2 * (b + 2)) := by
  have F := isSeifertFamily_of (ε := true) (g := 0) (α := α) (β := β) (b := b)
  set h : SeifertGroup true 0 α β b := PresentedGroup.of none
  have hsq : ∀ i, (PresentedGroup.of (some (cone i)) : SeifertGroup true 0 α β b) *
      PresentedGroup.of (some (cone i)) = h⁻¹ := fun i => by
    have := F.powers i
    rw [hα, hβ, pow_two, zpow_one, mul_eq_one_iff_eq_inv] at this
    exact this
  have hp := F.base
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, surfaceWord, List.finRange_zero, List.map_nil,
    map_one, ← mul_assoc] at hp
  have hc := fun i => commute_cone_fibre (ε := true) (g := 0) (α := α) (β := β) (b := b) i
  refine ⟨PresentedGroup.of (some (cone 0)) * PresentedGroup.of (some (cone 1)),
    PresentedGroup.of (some (cone 1)) * PresentedGroup.of (some (cone 2)),
    (hc 0).mul_left (hc 1), (hc 1).mul_left (hc 2),
    pillow_conj (hc 1) (hc 2) (hc 0) (hsq 0) (hsq 1) (hsq 2) (hsq 3) hp, ?_⟩
  simp only [map_mul, toOrbifold_of]
  set c : Fin 4 → OrbifoldGroup true 0 α := fun i => PresentedGroup.of (cone i) with hcdef
  have hinv : ∀ i, (c i)⁻¹ = c i := fun i => by
    have h1 := orbifold_cone_rel (ε := true) (g := 0) (α := α) i
    rw [hα, pow_two] at h1
    exact inv_eq_of_mul_eq_one_left h1
  have hprod : c 0 * c 1 * c 2 * c 3 = 1 := by
    have h1 := orbifold_base_rel (ε := true) (g := 0) (α := α)
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, surfaceWord, List.finRange_zero, List.map_nil,
      map_one, ← mul_assoc] at h1
    exact h1
  change (closure {c 0 * c 1, c 1 * c 2}).index ≠ 0
  set H := closure {c 0 * c 1, c 1 * c 2}
  have hA : c 0 * c 1 ∈ H := Subgroup.subset_closure (by simp)
  have hB : c 1 * c 2 ∈ H := Subgroup.subset_closure (by simp)
  have hA' : c 1 * c 0 ∈ H := by simpa [mul_inv_rev, hinv] using inv_mem hA
  have hB' : c 2 * c 1 ∈ H := by simpa [mul_inv_rev, hinv] using inv_mem hB
  have h3 : c 3 = c 2 * c 1 * c 0 := by
    rw [eq_inv_of_mul_eq_one_right hprod]
    simp [mul_inv_rev, hinv, mul_assoc]
  have key : ∀ j, c 1 * c j ∈ H ∧ c j * c 1 ∈ H := fun j => by
    have h11 : c 1 * c 1 = 1 := by
      conv_lhs => arg 1; rw [← hinv 1]
      exact inv_mul_cancel _
    fin_cases j <;> refine ⟨?_, ?_⟩
    exacts [hA', hA, h11 ▸ one_mem H, h11 ▸ one_mem H, hB, hB',
      show c 1 * c 3 ∈ H by rw [h3]; simpa [mul_assoc] using mul_mem hB hA',
      show c 3 * c 1 ∈ H by rw [h3]; simpa [mul_assoc] using mul_mem hB' hA]
  refine index_ne_zero_of_reps (PresentedGroup.closure_range_of _) ![1, c 1] ⟨0, one_mem H⟩ ?_
  rintro _ ⟨j | ⟨j, -⟩, rfl⟩ i
  swap; · exact j.elim0
  fin_cases i
  · refine ⟨1, ?_⟩
    show (c 1)⁻¹ * (c j * 1) ∈ H
    rw [hinv, mul_one]
    exact (key j).1
  · refine ⟨0, ?_⟩
    show (1 : OrbifoldGroup true 0 α)⁻¹ * (c j * c 1) ∈ H
    rw [inv_one, one_mul]
    exact (key j).2

/-- **The lattice over the projective plane with two cones.** -/
theorem exists_fibreLattice_projective {α : Fin 2 → ℕ} {β : Fin 2 → ℤ} (b : ℤ)
    (hα : ∀ i, α i = 2) (hβ : ∀ i, β i = 1) :
    ∃ A B : SeifertGroup false 1 α β b,
      IsFibreLattice (toOrbifold false 1 α β b) (PresentedGroup.of none) A B (-4 * (b + 1)) := by
  have F := isSeifertFamily_of (ε := false) (g := 1) (α := α) (β := β) (b := b)
  set h : SeifertGroup false 1 α β b := PresentedGroup.of none
  have hsq : ∀ i, (PresentedGroup.of (some (cone i)) : SeifertGroup false 1 α β b) *
      PresentedGroup.of (some (cone i)) = h⁻¹ := fun i => by
    have := F.powers i
    rw [hα, hβ, pow_two, zpow_one, mul_eq_one_iff_eq_inv] at this
    exact this
  set a : SeifertGroup false 1 α β b := PresentedGroup.of (some (Sum.inr (0, ()))) with ha'
  have ha : a * h * a⁻¹ = h⁻¹ := by simpa [baseSign] using F.conj (Sum.inr (0, ()))
  have hp : PresentedGroup.of (some (cone 0)) * PresentedGroup.of (some (cone 1)) * (a * a) =
      h ^ b := by
    simpa [surfaceWord, List.finRange_succ, List.ofFn_succ, pow_two, ha'] using F.base
  have hc := fun i => commute_cone_fibre (ε := false) (g := 1) (α := α) (β := β) (b := b) i
  have hB : Commute (a * PresentedGroup.of (some (cone 0)) * a⁻¹ *
      PresentedGroup.of (some (cone 0))) h := by
    have hah : a⁻¹ * h * a = h⁻¹ := by
      have h4 := congrArg (fun x => a⁻¹ * x⁻¹ * a) ha
      simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel,
        mul_one] at h4
      rw [mul_assoc, ← h4]
    refine Commute.mul_left ?_ (hc 0)
    rw [commute_iff_eq, ← mul_inv_eq_iff_eq_mul]
    rw [show a * PresentedGroup.of (some (cone 0)) * a⁻¹ * h *
        (a * PresentedGroup.of (some (cone 0)) * a⁻¹)⁻¹ = a * (PresentedGroup.of (some (cone 0)) *
          (a⁻¹ * h * a) * (PresentedGroup.of (some (cone 0)))⁻¹) * a⁻¹ by group, hah,
      mul_inv_eq_of_eq_mul (hc 0).inv_right.eq, show a * h⁻¹ * a⁻¹ = (a * h * a⁻¹)⁻¹ by group,
      ha, inv_inv]
  refine ⟨_, _, hB, (hc 0).mul_left (hc 1), projective_conj (hc 0) (hc 1) ha (hsq 0) (hsq 1) hp,
    ?_⟩
  simp only [map_mul, map_inv, ha', toOrbifold_of]
  set u : OrbifoldGroup false 1 α := PresentedGroup.of (cone 0) with hu
  set w : OrbifoldGroup false 1 α := PresentedGroup.of (cone 1) with hw
  set t : OrbifoldGroup false 1 α := PresentedGroup.of (Sum.inr (0, ())) with ht
  have huu : u * u = 1 := by
    simpa [hα, pow_two] using orbifold_cone_rel (ε := false) (g := 1) (α := α) 0
  have hww : w * w = 1 := by
    simpa [hα, pow_two] using orbifold_cone_rel (ε := false) (g := 1) (α := α) 1
  have hrel : u * w * (t * t) = 1 := by
    simpa [surfaceWord, List.finRange_succ, List.ofFn_succ, pow_two, hu, hw, ht,
      PresentedGroup.of] using orbifold_base_rel (ε := false) (g := 1) (α := α)
  have ui : u⁻¹ = u := inv_eq_of_mul_eq_one_left huu
  have wi : w⁻¹ = w := inv_eq_of_mul_eq_one_left hww
  have htt : t * t = w * u := by
    rw [eq_inv_of_mul_eq_one_right hrel, mul_inv_rev, ui, wi]
  have utu : u * (t * t) * u = (t * t)⁻¹ := by
    rw [htt, mul_inv_rev, ui, wi, mul_assoc, mul_assoc, huu, mul_one]
  set H := closure {t * u * t⁻¹ * u, u * w}
  have hBm : t * u * t⁻¹ * u ∈ H := Subgroup.subset_closure (by simp)
  have hAm : u * w ∈ H := Subgroup.subset_closure (by simp)
  have httm : t * t ∈ H := by
    rw [eq_inv_of_mul_eq_one_right hrel]
    exact inv_mem hAm
  have k₁ : u * t⁻¹ * u * t ∈ H := by
    have e : u * t⁻¹ * u * t * (t * u * t⁻¹ * u) = t * t * (t * t) := by
      rw [show u * t⁻¹ * u * t * (t * u * t⁻¹ * u) =
        u * t⁻¹ * (u * (t * t) * u) * t⁻¹ * u by group, utu,
        show u * t⁻¹ * (t * t)⁻¹ * t⁻¹ * u = u * (t * t)⁻¹ * (t * t)⁻¹ * u by group, ← utu]
      simp only [mul_assoc, huu, mul_one]
      simp only [← mul_assoc, huu, one_mul]
    rw [← eq_mul_inv_iff_mul_eq] at e
    rw [e]
    exact mul_mem (mul_mem httm httm) (inv_mem hBm)
  have k₂ : t⁻¹ * u * t * u ∈ H := by
    have e : t⁻¹ * u * t * u = (t * t)⁻¹ * (t * u * t⁻¹ * u) * (t * t)⁻¹ := by
      rw [← utu]
      simp only [← mul_assoc]
      rw [show u * t * t * u * t * u * t⁻¹ * u * u * t * t * u =
        u * (t * t) * u * t * u * t⁻¹ * (u * u) * t * t * u by group, utu, huu]
      group
    rw [e]
    exact mul_mem (mul_mem (inv_mem httm) hBm) (inv_mem httm)
  have hwu : u * (w * u) * u = u * w := by rw [mul_assoc, mul_assoc, huu, mul_one]
  refine index_ne_zero_of_reps (PresentedGroup.closure_range_of _) ![1, u, t, t * u]
    ⟨0, one_mem H⟩ ?_
  rintro _ ⟨j | ⟨j, ⟨⟩⟩, rfl⟩ i
  · fin_cases j <;> fin_cases i
    · exact ⟨1, show u⁻¹ * (u * 1) ∈ H by rw [mul_one, inv_mul_cancel]; exact one_mem H⟩
    · exact ⟨0, show (1 : OrbifoldGroup false 1 α)⁻¹ * (u * u) ∈ H by
        rw [huu, mul_one, inv_one]; exact one_mem H⟩
    · exact ⟨3, show (t * u)⁻¹ * (u * t) ∈ H by
        rw [mul_inv_rev, ui]; simpa [mul_assoc] using k₁⟩
    · exact ⟨2, show t⁻¹ * (u * (t * u)) ∈ H by simpa [mul_assoc] using k₂⟩
    · exact ⟨1, show u⁻¹ * (w * 1) ∈ H by rw [ui, mul_one]; exact hAm⟩
    · exact ⟨0, show (1 : OrbifoldGroup false 1 α)⁻¹ * (w * u) ∈ H by
        rw [inv_one, one_mul, ← htt]; exact httm⟩
    · refine ⟨3, show (t * u)⁻¹ * (w * t) ∈ H from ?_⟩
      rw [show (t * u)⁻¹ * (w * t) = u⁻¹ * t⁻¹ * (w * u) * (u⁻¹ * t) by group, ui, ← htt,
        show u * t⁻¹ * (t * t) * (u * t) = (u * (t * t) * u) * (u * t⁻¹ * u * t) by
          rw [show u * (t * t) * u * (u * t⁻¹ * u * t) =
            u * (t * t) * (u * u) * t⁻¹ * u * t by group, huu]; group, utu]
      exact mul_mem (inv_mem httm) k₁
    · refine ⟨2, show t⁻¹ * (w * (t * u)) ∈ H from ?_⟩
      rw [show t⁻¹ * (w * (t * u)) = t⁻¹ * (w * u) * (u⁻¹ * (t * u)) by group, ui, ← htt,
        show t⁻¹ * (t * t) * (u * (t * u)) = t * t * (t⁻¹ * u * t * u) by group]
      exact mul_mem httm k₂
  · rw [Subsingleton.elim j 0]
    fin_cases i
    · exact ⟨2, show t⁻¹ * (t * 1) ∈ H by rw [mul_one, inv_mul_cancel]; exact one_mem H⟩
    · exact ⟨3, show (t * u)⁻¹ * (t * u) ∈ H by rw [inv_mul_cancel]; exact one_mem H⟩
    · exact ⟨0, show (1 : OrbifoldGroup false 1 α)⁻¹ * (t * t) ∈ H by
        rw [inv_one, one_mul]; exact httm⟩
    · exact ⟨1, show u⁻¹ * (t * (t * u)) ∈ H by
        rw [ui, ← mul_assoc t, ← mul_assoc, utu]; exact inv_mem httm⟩

end LowDimensionalTopology.ClosedFibred
