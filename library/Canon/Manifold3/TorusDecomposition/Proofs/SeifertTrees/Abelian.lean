/-
Free abelian subgroups of rank two of a group with two actions on trees.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.Axis

/-!
# Free abelian subgroups and two trees

A group acts on two trees: the stabilisers of the first lie in the kernel of a homomorphism, and
in the second an element that fixes an edge, or is killed and fixes a vertex, has a power among
the powers of `h`.  An injective free abelian subgroup of rank two then contains a power of `h`,
as the axis of an element without fixed vertex has a kernel, and it has an element without fixed
vertex in one of the trees, as otherwise it would be virtually cyclic.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_zpow_mem_range_of_trees`
* `NormalSurfaces.TorusUniqueness.exists_free_of_trees`

This file contains auxiliary lemmas only.
-/

open Function Canon.TreeSplitting

namespace NormalSurfaces.TorusUniqueness

variable {A G : Type*} [Group A] [Group G]

/-- A surjection of a free abelian group of rank two to the integers kills some element other
than one. -/
theorem exists_ne_one_of_kernel (e : A ≃* Multiplicative (ℤ × ℤ)) (χ : A →* Multiplicative ℤ) :
    ∃ a : A, a ≠ 1 ∧ χ a = 1 := by
  set u := e.symm (.ofAdd (1, 0)) with hu
  set v := e.symm (.ofAdd (0, 1)) with hv
  by_cases h : (χ u).toAdd = 0
  · exact ⟨u, fun h1 => by simpa [hu] using congrArg (fun a => (e a).toAdd.1) h1,
      Multiplicative.toAdd.injective h⟩
  · refine ⟨u ^ (χ v).toAdd * v ^ (-(χ u).toAdd), fun h1 => h ?_, ?_⟩
    · have h2 := congrArg (fun a => (e a).toAdd.2) h1
      simpa [hu, hv] using h2
    · refine Multiplicative.toAdd.injective ?_
      simp only [map_mul, map_zpow, toAdd_mul, toAdd_zpow, toAdd_one, smul_eq_mul]
      ring

variable {V₁ V₂ : Type*} [MulAction G V₁] [MulAction G V₂] {T₁ : SimpleGraph V₁}
  {T₂ : SimpleGraph V₂} {H : Type*} [Group H] {π : G →* H} {h : G} {φ : A →* G}
  (e : A ≃* Multiplicative (ℤ × ℤ))

include e

/-- A power of an element of infinite order among the powers of `h` is a power other than
zero. -/
theorem exists_zpow_mem_range (hφ : Injective φ) {a : A} (ha : a ≠ 1) {n : ℤ} (hn : n ≠ 0)
    (hmem : φ a ^ n ∈ Subgroup.zpowers h) : ∃ j : ℤ, j ≠ 0 ∧ h ^ j ∈ φ.range := by
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hmem
  refine ⟨j, fun h0 => ha ?_, a ^ n, by rw [map_zpow, hj]⟩
  rw [h0, zpow_zero, ← map_zpow, eq_comm, ← map_one φ] at hj
  have h2 : e a ^ n = 1 := by rw [← map_zpow, hφ hj, map_one]
  exact e.injective ((zpow_left_injective hn (h2.trans (one_zpow n).symm)).trans (map_one e).symm)

/-- An injective free abelian subgroup of rank two contains a power of `h`. -/
theorem exists_zpow_mem_range_of_trees (hφ : Injective φ) (hT₁ : T₁.IsTree)
    (hadj₁ : PreservesAdj G T₁) (hinv₁ : NoInversion G T₁)
    (hker : ∀ (g : G) (v : V₁), g • v = v → π g = 1) (hT₂ : T₂.IsTree)
    (hadj₂ : PreservesAdj G T₂) (hinv₂ : NoInversion G T₂)
    (hedge : ∀ (g : G) (u v : V₂), T₂.Adj u v → g • u = u → g • v = v →
      ∃ n : ℤ, n ≠ 0 ∧ g ^ n ∈ Subgroup.zpowers h)
    (hvert : ∀ (g : G) (v : V₂), g • v = v → π g = 1 →
      ∃ n : ℤ, n ≠ 0 ∧ g ^ n ∈ Subgroup.zpowers h) :
    ∃ j : ℤ, j ≠ 0 ∧ h ^ j ∈ φ.range := by
  have hcomm : ∀ a b : A, a * b = b * a := fun a b => e.injective (by
    rw [map_mul, map_mul, mul_comm])
  let _ : MulAction A V₁ := MulAction.compHom V₁ φ
  let _ : MulAction A V₂ := MulAction.compHom V₂ φ
  have hsmul₁ : ∀ (a : A) (v : V₁), a • v = φ a • v := fun _ _ => rfl
  have hsmul₂ : ∀ (a : A) (v : V₂), a • v = φ a • v := fun _ _ => rfl
  by_cases h₂ : ∃ a : A, ∀ v : V₂, a • v ≠ v
  · obtain ⟨γ, L, χ, -, -, -, hstep, hshift, -⟩ := exists_axis_of_commute hT₂
      (fun a => hadj₂ (φ a)) (fun a => hinv₂ (φ a)) hcomm h₂
    obtain ⟨a, ha, hχ⟩ := exists_ne_one_of_kernel e χ
    have hfix : ∀ i, φ a • γ i = γ i := fun i => by
      rw [← hsmul₂, hshift, hχ, toAdd_one, mul_zero, add_zero]
    obtain ⟨n, hn, hmem⟩ := hedge _ _ _ (hstep 0) (hfix 0) (hfix _)
    exact exists_zpow_mem_range e hφ ha hn hmem
  · push Not at h₂
    obtain ⟨a, ha, hπ⟩ : ∃ a : A, a ≠ 1 ∧ π (φ a) = 1 := by
      by_cases h₁ : ∃ a : A, ∀ v : V₁, a • v ≠ v
      · obtain ⟨γ, L, χ, -, -, -, -, hshift, -⟩ := exists_axis_of_commute hT₁
          (fun a => hadj₁ (φ a)) (fun a => hinv₁ (φ a)) hcomm h₁
        obtain ⟨a, ha, hχ⟩ := exists_ne_one_of_kernel e χ
        exact ⟨a, ha, hker _ (γ 0) (by rw [← hsmul₁, hshift, hχ, toAdd_one, mul_zero, add_zero])⟩
      · push Not at h₁
        refine ⟨e.symm (.ofAdd (1, 0)), fun h1 => ?_, ?_⟩
        · simpa using congrArg (fun a => (e a).toAdd.1) h1
        · obtain ⟨v, hv⟩ := h₁ (e.symm (.ofAdd (1, 0)))
          exact hker _ v hv
    obtain ⟨v, hv⟩ := h₂ a
    obtain ⟨n, hn, hmem⟩ := hvert _ v hv hπ
    exact exists_zpow_mem_range e hφ ha hn hmem

/-- An injective free abelian subgroup of rank two has an element without fixed vertex in one
of the trees. -/
theorem exists_free_of_trees (hφ : Injective φ)
    (hker : ∀ (g : G) (v : V₁), g • v = v → π g = 1)
    (hvert : ∀ (g : G) (v : V₂), g • v = v → π g = 1 →
      ∃ n : ℤ, n ≠ 0 ∧ g ^ n ∈ Subgroup.zpowers h) :
    (∃ g ∈ φ.range, ∀ v : V₁, g • v ≠ v) ∨ ∃ g ∈ φ.range, ∀ v : V₂, g • v ≠ v := by
  by_contra hno
  push Not at hno
  have hpow : ∀ a : A, a ≠ 1 → ∃ n j : ℤ, n ≠ 0 ∧ j ≠ 0 ∧ φ a ^ n = h ^ j := fun a ha => by
    obtain ⟨v, hv⟩ := hno.1 _ ⟨a, rfl⟩
    obtain ⟨w, hw⟩ := hno.2 _ ⟨a, rfl⟩
    obtain ⟨n, hn, hmem⟩ := hvert _ w hw (hker _ v hv)
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hmem
    refine ⟨n, j, hn, fun h0 => ha ?_, hj.symm⟩
    rw [h0, zpow_zero, ← map_zpow, eq_comm, ← map_one φ] at hj
    have h2 : e a ^ n = 1 := by rw [← map_zpow, hφ hj, map_one]
    exact e.injective
      ((zpow_left_injective hn (h2.trans (one_zpow n).symm)).trans (map_one e).symm)
  obtain ⟨p, i, hp, -, hu⟩ := hpow (e.symm (.ofAdd (1, 0))) fun h1 => by
    simpa using congrArg (fun a => (e a).toAdd.1) h1
  obtain ⟨q, j, hq, hj, hv⟩ := hpow (e.symm (.ofAdd (0, 1))) fun h1 => by
    simpa using congrArg (fun a => (e a).toAdd.2) h1
  have h1 : e.symm (.ofAdd (1, 0)) ^ (p * j) = e.symm (.ofAdd (0, 1)) ^ (q * i) := hφ (by
    rw [map_zpow, map_zpow, zpow_mul, zpow_mul, hu, hv, ← zpow_mul, ← zpow_mul, mul_comm])
  have h2 := congrArg (fun a => (e a).toAdd.1) h1
  simp [hp, hj] at h2

end NormalSurfaces.TorusUniqueness
