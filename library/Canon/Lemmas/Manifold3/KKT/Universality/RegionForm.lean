/-
Configuration densities as forms of top degree.
-/
import Canon.Lemmas.Jacobi.ConfigurationOrientation
import Canon.Lemmas.Jacobi.Vacuum.Glue
import Canon.Lemmas.Manifold.Integral.Frame
import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Configuration densities as forms of top degree

The wedge product over the edges of a graph is alternating and linear in the three frame vectors
at each vertex.  So linear maps of the tangent spaces of the factors multiply it by the product
of their determinants, and it is natural for maps which carry the two-form of the one manifold to
that of the other at the pairs of points of the configuration.

## Main results

* `Jacobi.Diagram.isLinearTopForm_configurationDensity`;
* `Jacobi.Diagram.configurationDensity_map`.

This file contains lemmas and auxiliary definitions only.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Jacobi.Diagram

private abbrev 𝔼 : Type := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ} {M : Type*}

/-- A function of configurations and of frames of their factors is a form of top degree: linear
maps of the factors multiply it by the product of their determinants. -/
def IsLinearTopForm (F : (Fin m → M) → (Fin m × Fin 3 → 𝔼) → ℝ) : Prop :=
  ∀ x u (G : Fin m → 𝔼 →ₗ[ℝ] 𝔼),
    F x (fun a => G a.1 (u a)) = (∏ v, LinearMap.det (G v)) * F x u

theorem slotVector_update (t : Fin m) (u : Fin m × Fin 3 → 𝔼) (a b : Fin m × Fin 3) (z : 𝔼) :
    slotVector t (Function.update u a z) b =
      if b = a then (if a.1 = t then z else 0) else slotVector t u b := by
  by_cases h : b = a
  · subst h; simp [slotVector]
  · simp [slotVector, h]

/-- Of the two slots of an edge one is the tail. -/
theorem exists_tail (D : Diagram (Fin m) Empty) (k : Fin m × Fin 3) :
    ∃ h ∈ D.tailSlots, k = h ∨ k = D.slotPair h := by
  rcases lt_or_gt_of_ne fun e : toLex k = toLex (D.slotPair k) =>
    Vacuum.slotPair_ne D k (toLex.injective e.symm) with hlt | hgt
  · exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, Or.inl rfl⟩
  · refine ⟨D.slotPair k, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
      Or.inr (Vacuum.slotPair_slotPair D k).symm⟩
    rw [Vacuum.slotPair_slotPair]
    exact hgt

/-- A slot is the end of one edge only. -/
theorem eq_of_tail (D : Diagram (Fin m) Empty) {h h' k : Fin m × Fin 3} (hh : h ∈ D.tailSlots)
    (hh' : h' ∈ D.tailSlots) (hk : k = h ∨ k = D.slotPair h)
    (hk' : k = h' ∨ k = D.slotPair h') : h' = h := by
  have a := (Finset.mem_filter.1 hh).2
  have b := (Finset.mem_filter.1 hh').2
  rcases hk with rfl | rfl <;> rcases hk' with e | e
  · exact e.symm
  · rw [e, Vacuum.slotPair_slotPair] at a
    exact absurd a (lt_asymm b)
  · rw [← e, Vacuum.slotPair_slotPair] at b
    exact absurd b (lt_asymm a)
  · exact (D.slotPair.injective e).symm

variable [TopologicalSpace M] [ChartedSpace 𝔼 M] [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The density is linear in each vector of the frame. -/
theorem configurationDensity_update_add_smul (D : Diagram (Fin m) Empty)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) (x : Fin m → M)
    (u : Fin m × Fin 3 → 𝔼) (a : Fin m × Fin 3) (s t : ℝ) (z w : 𝔼) :
    D.configurationDensity η x (Function.update u a (s • z + t • w)) =
      s * D.configurationDensity η x (Function.update u a z) +
        t * D.configurationDensity η x (Function.update u a w) := by
  classical
  simp only [configurationDensity, edgeWedge]
  rw [← mul_left_comm _ s, ← mul_left_comm _ t, ← mul_add]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_left_comm s, mul_left_comm t, ← mul_add]
  congr 1
  obtain ⟨h₀, hh₀, hk⟩ := exists_tail D (σ.symm a)
  rw [← Finset.mul_prod_erase _ _ hh₀, ← Finset.mul_prod_erase _ _ hh₀,
    ← Finset.mul_prod_erase _ _ hh₀]
  have hrest : ∀ y, ∀ h ∈ D.tailSlots.erase h₀, ∀ b, b = h ∨ b = D.slotPair h →
      ∀ v, slotVector v (Function.update u a y) (σ b) = slotVector v u (σ b) := by
    intro y h hh b hb v
    rw [slotVector_update, if_neg]
    intro e
    refine (Finset.mem_erase.1 hh).1 (eq_of_tail D hh₀ (Finset.mem_erase.1 hh).2 hk ?_)
    rwa [← e, Equiv.symm_apply_apply]
  have key : ∀ y, ∏ h ∈ D.tailSlots.erase h₀, η (x h.1, x (D.slotPair h).1)
      ![(slotVector h.1 (Function.update u a y) (σ h),
          slotVector (D.slotPair h).1 (Function.update u a y) (σ h)),
        (slotVector h.1 (Function.update u a y) (σ (D.slotPair h)),
          slotVector (D.slotPair h).1 (Function.update u a y) (σ (D.slotPair h)))] =
      ∏ h ∈ D.tailSlots.erase h₀, η (x h.1, x (D.slotPair h).1)
      ![(slotVector h.1 u (σ h), slotVector (D.slotPair h).1 u (σ h)),
        (slotVector h.1 u (σ (D.slotPair h)), slotVector (D.slotPair h).1 u (σ (D.slotPair h)))] :=
    fun y => Finset.prod_congr rfl fun h hh => by
      rw [hrest y h hh h (Or.inl rfl), hrest y h hh h (Or.inl rfl),
        hrest y h hh _ (Or.inr rfl), hrest y h hh _ (Or.inr rfl)]
  simp only [key, ← mul_assoc, ← add_mul]
  congr 1
  set L : MultilinearMap ℝ (fun _ : Fin 2 => 𝔼 × 𝔼) ℝ :=
    (η (x h₀.1, x (D.slotPair h₀).1)).toMultilinearMap
  let P : 𝔼 → 𝔼 × 𝔼 := fun y => (if a.1 = h₀.1 then y else 0,
    if a.1 = (D.slotPair h₀).1 then y else 0)
  have hP : P (s • z + t • w) = s • P z + t • P w := by
    simp only [P, Prod.smul_mk, Prod.mk_add_mk, smul_ite, smul_zero]
    congr 1 <;> split_ifs <;> simp
  have hne : σ (D.slotPair h₀) ≠ σ h₀ := fun e => Vacuum.slotPair_ne D h₀ (σ.injective e)
  rcases hk with hk | hk <;> rw [Equiv.symm_apply_eq] at hk
  · have hv : ∀ v y, slotVector v (Function.update u a y) (σ (D.slotPair h₀)) =
        slotVector v u (σ (D.slotPair h₀)) := fun v y => by
      rw [slotVector_update, if_neg (hk ▸ hne)]
    simp only [slotVector_update, if_pos hk.symm, if_neg (hk ▸ hne)]
    set B : 𝔼 × 𝔼 := (slotVector h₀.1 u (σ (D.slotPair h₀)),
      slotVector (D.slotPair h₀).1 u (σ (D.slotPair h₀)))
    change L ![P (s • z + t • w), B] = s * L ![P z, B] + t * L ![P w, B]
    rw [hP]
    have e : ∀ A : 𝔼 × 𝔼, ![A, B] = Function.update (![0, B] : Fin 2 → 𝔼 × 𝔼) 0 A := fun A => by
      ext i <;> fin_cases i <;> simp
    rw [e (s • P z + t • P w), e (P z), e (P w), L.map_update_add, L.map_update_smul,
      L.map_update_smul, smul_eq_mul, smul_eq_mul]
  · simp only [slotVector_update, if_pos hk.symm, if_neg (hk ▸ hne.symm)]
    set A : 𝔼 × 𝔼 := (slotVector h₀.1 u (σ h₀), slotVector (D.slotPair h₀).1 u (σ h₀))
    change L ![A, P (s • z + t • w)] = s * L ![A, P z] + t * L ![A, P w]
    rw [hP]
    have e : ∀ B : 𝔼 × 𝔼, ![A, B] = Function.update (![A, 0] : Fin 2 → 𝔼 × 𝔼) 1 B := fun B => by
      ext i <;> fin_cases i <;> simp
    rw [e (s • P z + t • P w), e (P z), e (P w), L.map_update_add, L.map_update_smul,
      L.map_update_smul, smul_eq_mul, smul_eq_mul]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The density with the frame at one vertex replaced, as an alternating map. -/
def vertexMap (D : Diagram (Fin m) Empty)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) (x : Fin m → M)
    (u : Fin m × Fin 3 → 𝔼) (v : Fin m) : 𝔼 [⋀^Fin 3]→ₗ[ℝ] ℝ where
  toFun w := D.configurationDensity η x fun a => if a.1 = v then w a.2 else u a
  map_update_add' := by
    intro inst w i y z
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin 3)
    have e : ∀ y, (fun a : Fin m × Fin 3 => if a.1 = v then Function.update w i y a.2 else u a) =
        Function.update (fun a => if a.1 = v then w a.2 else u a) (v, i) y := fun y => by
      funext a
      obtain ⟨p, j⟩ := a
      by_cases hp : p = v <;> by_cases hj : j = i <;> simp [hp, hj]
    simp only [e]
    simpa using configurationDensity_update_add_smul D η x
      (fun a => if a.1 = v then w a.2 else u a) (v, i) 1 1 y z
  map_update_smul' := by
    intro inst w i c y
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin 3)
    have e : ∀ y, (fun a : Fin m × Fin 3 => if a.1 = v then Function.update w i y a.2 else u a) =
        Function.update (fun a => if a.1 = v then w a.2 else u a) (v, i) y := fun y => by
      funext a
      obtain ⟨p, j⟩ := a
      by_cases hp : p = v <;> by_cases hj : j = i <;> simp [hp, hj]
    simp only [e]
    simpa using configurationDensity_update_add_smul D η x
      (fun a => if a.1 = v then w a.2 else u a) (v, i) c 0 y y
  map_eq_zero_of_eq' := by
    intro w i j hw hij
    set f : Fin m × Fin 3 → 𝔼 := fun a => if a.1 = v then w a.2 else u a
    set π : Equiv.Perm (Fin m × Fin 3) := Equiv.swap (v, i) (v, j)
    have hfst : ∀ a, (π a).1 = a.1 ∧ f (π a) = f a := by
      intro a
      rcases eq_or_ne a (v, i) with rfl | h1
      · simp [π, f, hw]
      rcases eq_or_ne a (v, j) with rfl | h2
      · simp [π, f, hw]
      · simp [π, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hcomp : (fun a t => slotVector t f a) ∘ π = fun a t => slotVector t f a := by
      funext a t
      simp [slotVector, (hfst a).1, (hfst a).2]
    have h := edgeWedge_comp_perm D (fun _ => η) x (fun a t => slotVector t f a) π
    rw [hcomp, Equiv.Perm.sign_swap (by simp [hij])] at h
    push_cast at h
    change D.edgeWedge (fun _ => η) x (fun a t => slotVector t f a) = 0
    linarith

omit [IsManifold (𝓡 3) ∞ M] in
/-- Linear maps of the factors multiply the density by the product of their determinants. -/
theorem isLinearTopForm_configurationDensity (D : Diagram (Fin m) Empty)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) :
    IsLinearTopForm (D.configurationDensity η) := by
  classical
  intro x u G
  suffices h : ∀ s : Finset (Fin m),
      D.configurationDensity η x (fun a => if a.1 ∈ s then G a.1 (u a) else u a) =
        (∏ v ∈ s, LinearMap.det (G v)) * D.configurationDensity η x u by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    set f := fun a : Fin m × Fin 3 => if a.1 ∈ s then G a.1 (u a) else u a
    set b : Basis (Fin 3) ℝ 𝔼 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    set g := vertexMap D η x f v
    have h1 : g (⇑(G v) ∘ fun i => u (v, i)) = LinearMap.det (G v) * g fun i => u (v, i) := by
      rw [Manifold.alternatingMap_eq_det_smul b g, Manifold.alternatingMap_eq_det_smul b g
        (fun i => u (v, i)), Basis.det_comp, smul_eq_mul, smul_eq_mul, mul_assoc]
    have h2 : (fun a : Fin m × Fin 3 => if a.1 = v then (⇑(G v) ∘ fun i => u (v, i)) a.2 else f a) =
        fun a => if a.1 ∈ insert v s then G a.1 (u a) else u a := by
      funext ⟨p, i⟩
      by_cases hp : p = v
      · subst hp; simp
      · simp [hp, f]
    have h3 : (fun a : Fin m × Fin 3 => if a.1 = v then u (v, a.2) else f a) = f := by
      funext ⟨p, i⟩
      by_cases hp : p = v
      · subst hp; simp [f, hv]
      · simp [hp]
    rw [← h2, Finset.prod_insert hv, mul_assoc, ← ih]
    refine h1.trans ?_
    exact congrArg (LinearMap.det (G v) * D.configurationDensity η x ·) h3

omit [IsManifold (𝓡 3) ∞ M] in
/-- The density is natural for linear maps of the factors which carry the two-form at the pairs
of points of the configuration to the other one. -/
theorem configurationDensity_map {M' : Type*} [TopologicalSpace M'] [ChartedSpace 𝔼 M']
    (D : Diagram (Fin m) Empty) (hD : ∀ h, (D.slotPair h).1 ≠ h.1)
    {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    {η' : (p : M' × M') → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    {x : Fin m → M} {x' : Fin m → M'} (G : Fin m → 𝔼 →ₗ[ℝ] 𝔼)
    (hη : ∀ p q, p ≠ q → ∀ a a' b b' : 𝔼,
      η' (x' p, x' q) ![(G p a, G q b), (G p a', G q b')] = η (x p, x q) ![(a, b), (a', b')])
    (u : Fin m × Fin 3 → 𝔼) :
    D.configurationDensity η' x' (fun a => G a.1 (u a)) = D.configurationDensity η x u := by
  have e : ∀ t a, slotVector t (fun b => G b.1 (u b)) a = G t (slotVector t u a) := by
    intro t a
    by_cases h : a.1 = t
    · subst h; simp [slotVector]
    · simp [slotVector, h]
  simp only [configurationDensity, edgeWedge, e]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _
    (Finset.prod_congr rfl fun h _ => ?_))
  exact hη _ _ (hD h).symm _ _ _ _

end Jacobi.Diagram
