import Canon.KnotResurgence.ThreeDIndex
import Canon.QuantumTeichmuller.KnotTriangulations
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The directions in the space of fully balanced shapes

An ideal triangulation has as many edges as tetrahedra, so the directions in the space of its fully
balanced shapes are too many for the symplectic form of Neumann and Zagier to vanish on them.

## Main definitions

* `RefinedNotions.AngledVolume.direction`: the directions that keep the sums of the angles.
* `RefinedNotions.AngledVolume.balancedDirections`: the directions between fully balanced shapes.
* `RefinedNotions.AngledVolume.signedPairing`: the form of Neumann and Zagier.

## Main results

* `RefinedNotions.AngledVolume.exists_signedPairing_ne_zero`
* `RefinedNotions.AngledVolume.exists_slope_lt`: slopes that differ on a fibre of a linear form.
* `RefinedNotions.AngledVolume.exists_quadratic`: polynomials of degree at most two on complex lines.
-/

noncomputable section

open Finset QuantumTeichmuller OrderedTriangulation TuraevViro Module

namespace RefinedNotions.AngledVolume

open MvPolynomial Complex in
/-- A real polynomial of degree at most two on a complex line. -/
theorem exists_quadratic {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) (hp : p.totalDegree ≤ 2) :
    ∃ (c : ℝ) (A : (σ → ℝ) →ₗ[ℝ] ℝ) (S : (σ → ℝ) →ₗ[ℝ] (σ → ℝ) →ₗ[ℝ] ℝ), ∀ (a v : σ → ℝ) (w : ℂ),
      aeval (fun i => (a i : ℂ) + w * v i) p =
        c + (A a + w * A v) + (S a a + w * (S a v + S v a) + w ^ 2 * S v v) := by
  have key : ∀ s : Multiset σ, s.card ≤ 2 → ∀ k : ℝ, 
      ∃ (c : ℝ) (A : (σ → ℝ) →ₗ[ℝ] ℝ) (S : (σ → ℝ) →ₗ[ℝ] (σ → ℝ) →ₗ[ℝ] ℝ), ∀ (a v : σ → ℝ) (w : ℂ),
      k * (s.map fun i => (a i : ℂ) + w * v i).prod =
        c + (A a + w * A v) + (S a a + w * (S a v + S v a) + w ^ 2 * S v v) := by
    intro s hs k
    interval_cases h : s.card
    · rw [Multiset.card_eq_zero] at h
      subst h
      exact ⟨k, 0, 0, fun a v w => by simp⟩
    · obtain ⟨i, rfl⟩ := Multiset.card_eq_one.1 h
      exact ⟨0, k • LinearMap.proj i, 0, fun a v w => by simp; ring⟩
    · obtain ⟨i, j, rfl⟩ := Multiset.card_eq_two.1 h
      refine ⟨0, 0, k • LinearMap.mk₂ ℝ (fun a v : σ → ℝ => a i * v j) ?_ ?_ ?_ ?_, fun a v w => ?_⟩
      · intros; simp [add_mul]
      · intros; simp [mul_assoc]
      · intros; simp [mul_add]
      · intros; simp; ring
      · simp
        ring
  have hm : ∀ m ∈ p.support, (Finsupp.toMultiset m).card ≤ 2 := fun m hm => by
    rw [Finsupp.card_toMultiset]
    exact (le_totalDegree hm).trans hp
  have hprod : ∀ (m : σ →₀ ℕ) (g : σ → ℂ), m.prod (fun i k => g i ^ k) =
      ((Finsupp.toMultiset m).map g).prod := fun m g => by
    rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index] <;>
      simp [pow_add]
  choose! c A S h using fun m (hm' : m ∈ p.support) => key _ (hm m hm') (p.coeff m)
  refine ⟨∑ m ∈ p.support, c m, ∑ m ∈ p.support, A m, ∑ m ∈ p.support, S m, fun a v w => ?_⟩
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
  rw [Finset.sum_congr rfl fun m hm => by
    rw [aeval_monomial, hprod, coe_algebraMap, h m hm a v w]]
  simp only [LinearMap.sum_apply, ofReal_sum, Finset.sum_add_distrib, Finset.mul_sum, mul_add]

/-- Slopes that differ on a fibre of a linear form, from a bilinear form that is not symmetric. -/
theorem exists_slope_lt {T : Type*} [AddCommGroup T] [Module ℝ T] {l A : T →ₗ[ℝ] ℝ}
    {M : T →ₗ[ℝ] T →ₗ[ℝ] ℝ} {v₀ : T} (h₀ : l v₀ = 1) {u v : T} (hM : M u v ≠ M v u) {U : Set T}
    (hU : ∀ u, ∃ r > 0, ∀ s : ℝ, |s| ≤ r → s • u ∈ U) :
    ∃ u₁ ∈ U, ∃ u₂ ∈ U, l u₁ = l u₂ ∧ ∃ v₁ v₂, l v₁ = 1 ∧ l v₂ = 1 ∧
      A v₁ + M u₁ v₁ < A v₂ + M u₂ v₂ := by
  by_contra! H
  have hU0 : (0 : T) ∈ U := by
    obtain ⟨r, hr, h⟩ := hU 0
    simpa using h 0 (by simpa using hr.le)
  have key : ∀ u₁ ∈ U, ∀ u₂ ∈ U, l u₁ = l u₂ → ∀ v₁ v₂, l v₁ = 1 → l v₂ = 1 →
      A v₁ + M u₁ v₁ = A v₂ + M u₂ v₂ := fun u₁ h₁ u₂ h₂ h v₁ v₂ hv₁ hv₂ =>
    le_antisymm (H u₂ h₂ u₁ h₁ h.symm v₂ v₁ hv₂ hv₁) (H u₁ h₁ u₂ h₂ h v₁ v₂ hv₁ hv₂)
  have h1 : ∀ u v, l v = 0 → M u v = 0 := fun u v hv => by
    obtain ⟨r, hr, h⟩ := hU u
    have e0 := key 0 hU0 0 hU0 rfl (v₀ + v) v₀ (by simp [h₀, hv]) h₀
    have e1 := key _ (h r (abs_of_pos hr).le) _ (h r (abs_of_pos hr).le) rfl (v₀ + v) v₀
      (by simp [h₀, hv]) h₀
    simp only [map_zero, LinearMap.zero_apply, map_add, map_smul, LinearMap.smul_apply,
      smul_eq_mul] at e0 e1
    have : r * M u v = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hr.ne'
  have h2 : ∀ u, l u = 0 → M u v₀ = 0 := fun u hu => by
    obtain ⟨r, hr, h⟩ := hU u
    have e1 := key _ (h r (abs_of_pos hr).le) 0 hU0 (by simp [hu]) v₀ v₀ h₀ h₀
    simp only [map_zero, LinearMap.zero_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at e1
    have : r * M u v₀ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hr.ne'
  have h3 : ∀ u v, M u v = l u * l v * M v₀ v₀ := fun u v => by
    have e1 := h1 u (v - l v • v₀) (by simp [h₀])
    have e2 := h2 (u - l u • v₀) (by simp [h₀])
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at e1 e2
    linear_combination e1 + l v * e2
  exact hM (by rw [h3, h3 v u]; ring)

/-- Each angle stands at two edges of a tetrahedron. -/
theorem sum_parameterIndex (f : Fin 3 → ℝ) :
    ∑ s : TetEdge, f s.parameterIndex = 2 * ∑ j, f j := by
  rw [← sum_fiberwise univ TetEdge.parameterIndex, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2], sum_const,
    card_parameterIndex, nsmul_eq_mul]
  norm_num

variable (X : OrderedTriangulation)

open Classical in
/-- The sums of the angles around the edges. -/
def edgeSum : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] X.Edge → ℝ :=
  LinearMap.pi fun e => ∑ x : X.Tet × TetEdge, if X.edge x.1 x.2 = e then
    LinearMap.proj x.2.parameterIndex ∘ₗ LinearMap.proj x.1 else 0

open Classical in
theorem edgeSum_apply (β : X.Tet → Fin 3 → ℝ) (e : X.Edge) : edgeSum X β e =
    ∑ x : X.Tet × TetEdge, if X.edge x.1 x.2 = e then β x.1 x.2.parameterIndex else 0 := by
  simp only [edgeSum, LinearMap.pi_apply, LinearMap.sum_apply]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> rfl

theorem sum_edgeSum (β : X.Tet → Fin 3 → ℝ) :
    ∑ e, edgeSum X β e = 2 * ∑ t, ∑ j, β t j := by
  classical
  simp only [edgeSum_apply]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true]
  rw [Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun t _ => sum_parameterIndex _

/-- The directions that keep the sum of the angles of every tetrahedron, by two coordinates. -/
def direction : ((X.Tet → ℝ) × (X.Tet → ℝ)) →ₗ[ℝ] X.Tet → Fin 3 → ℝ where
  toFun v t := ![v.1 t, -v.1 t - v.2 t, v.2 t]
  map_add' v w := by
    funext t j
    fin_cases j <;> simp; ring
  map_smul' r v := by
    funext t j
    fin_cases j <;> simp; ring

theorem sum_direction (v : (X.Tet → ℝ) × (X.Tet → ℝ)) (t : X.Tet) : ∑ j, direction X v t j = 0 := by
  simp only [direction, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three, Matrix.cons_val]
  ring

/-- The symplectic form of Neumann and Zagier. -/
def signedPairing : ((X.Tet → ℝ) × (X.Tet → ℝ)) →ₗ[ℝ] ((X.Tet → ℝ) × (X.Tet → ℝ)) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => ∑ t, ((X.sign t : ℤ) : ℝ) * (v.2 t * w.1 t - v.1 t * w.2 t))
    (fun v v' w => by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun t _ => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)
    (fun r v w => by
      rw [smul_eq_mul, mul_sum]
      exact sum_congr rfl fun t _ => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring)
    (fun v w w' => by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun t _ => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)
    (fun r v w => by
      rw [smul_eq_mul, mul_sum]
      exact sum_congr rfl fun t _ => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring)

theorem signedPairing_apply (v w : (X.Tet → ℝ) × (X.Tet → ℝ)) : signedPairing X v w =
    ∑ t, ((X.sign t : ℤ) : ℝ) * (v.2 t * w.1 t - v.1 t * w.2 t) :=
  rfl

/-- The form is non-degenerate. -/
theorem eq_zero_of_signedPairing {v : (X.Tet → ℝ) × (X.Tet → ℝ)} (h : signedPairing X v = 0) :
    v = 0 := by
  classical
  have hs : ∀ t, ((X.sign t : ℤ) : ℝ) ≠ 0 := fun t => by
    rcases Int.units_eq_one_or (X.sign t) with h | h <;> simp [h]
  refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
  · have h1 := LinearMap.congr_fun h (0, Pi.single t 1)
    simpa [signedPairing_apply, Pi.single_apply, hs] using h1
  · have h1 := LinearMap.congr_fun h (Pi.single t 1, 0)
    simpa [signedPairing_apply, Pi.single_apply, hs] using h1

/-- The directions in the space of fully balanced shapes. -/
def balancedDirections : Submodule ℝ ((X.Tet → ℝ) × (X.Tet → ℝ)) :=
  LinearMap.ker (edgeSum X ∘ₗ direction X)

variable {X}

/-- There are as many edges as tetrahedra. -/
theorem card_edge_eq {α : X.Shape} (hα : α.IsFullyBalanced) :
    Fintype.card X.Edge = Fintype.card X.Tet := by
  have h1 := sum_edgeSum X α.angle
  have h2 : ∀ e, edgeSum X α.angle e = 2 * Real.pi := fun e => by
    rw [edgeSum_apply, ← (hα e).2, Shape.weight]
  simp only [h2, α.sum_angle, sum_const, card_univ, nsmul_eq_mul] at h1
  have h3 : (Fintype.card X.Edge : ℝ) * (2 * Real.pi) = Fintype.card X.Tet * (2 * Real.pi) := by
    linarith
  exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' h3

/-- The form does not vanish on the directions in the space of fully balanced shapes. -/
theorem exists_signedPairing_ne_zero [Nonempty X.Tet] {α : X.Shape} (hα : α.IsFullyBalanced) :
    ∃ u ∈ balancedDirections X, ∃ v ∈ balancedDirections X, signedPairing X u v ≠ 0 := by
  by_contra! H
  set T := balancedDirections X with hT
  have h1 : finrank ℝ T ≤ finrank ℝ T.dualAnnihilator := by
    refine LinearMap.finrank_le_finrank_of_injective
      (f := (((signedPairing X).domRestrict T).codRestrict T.dualAnnihilator fun u =>
        (Submodule.mem_dualAnnihilator _).2 fun v hv => H u u.2 v hv)) ?_
    refine (injective_iff_map_eq_zero _).2 fun u hu => Subtype.ext ?_
    exact eq_zero_of_signedPairing X (congrArg Subtype.val hu)
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq T
  have h3 := LinearMap.finrank_range_add_finrank_ker (edgeSum X ∘ₗ direction X)
  set S : (X.Edge → ℝ) →ₗ[ℝ] ℝ := ∑ e, LinearMap.proj e with hS
  have h4 : LinearMap.range (edgeSum X ∘ₗ direction X) ≤ LinearMap.ker S := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, hS, LinearMap.sum_apply]
    simp [sum_edgeSum, sum_direction]
  have h5 := LinearMap.finrank_range_add_finrank_ker S
  have h6 : finrank ℝ (LinearMap.range S) = 1 := by
    have hpos : 0 < Fintype.card X.Edge := by
      rw [card_edge_eq hα]
      exact Fintype.card_pos
    have h7 : S ≠ 0 := fun h => by
      have := LinearMap.congr_fun h fun _ => 1
      simp only [hS, LinearMap.sum_apply, LinearMap.proj_apply, sum_const, card_univ, nsmul_eq_mul,
        mul_one, LinearMap.zero_apply, Nat.cast_eq_zero] at this
      omega
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective h7), finrank_top, finrank_self]
  have h7 := Submodule.finrank_mono h4
  rw [finrank_fintype_fun_eq_card, card_edge_eq hα] at h5
  change _ + finrank ℝ T = _ at h3
  rw [finrank_prod, finrank_fintype_fun_eq_card] at h2 h3
  omega

end RefinedNotions.AngledVolume

end
