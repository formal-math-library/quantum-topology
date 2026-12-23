/-
Jordan's theorem on finite subgroups of GL(n, ℂ).
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Jordan's bound

A finite group with a faithful complex representation of dimension `n` has an abelian normal
subgroup whose index is bounded in terms of `n` alone.  After averaging the group is unitary; the
elements at distance less than `1 / 2` from the identity commute, by Frobenius's argument with
commutators, and they generate the subgroup; the unit ball is covered by boundedly many balls of
radius `1 / 4`.

## Main results

* `MasbaumReid.exists_jordan_bound`
-/

noncomputable section

open Finset
open scoped commutatorElement

namespace MasbaumReid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {G : Type*} [Group G]

/-- A finite group of invertible operators is conjugate to a group of isometries. -/
theorem exists_isometric_conj [Finite G] (F : G →* (E →L[ℂ] E)) (hF : Function.Injective F) :
    ∃ u : G →* (E →L[ℂ] E), Function.Injective u ∧ ∀ g x, ‖u g x‖ = ‖x‖ := by
  classical
  cases nonempty_fintype G
  set P : E →L[ℂ] E := ∑ g, star (F g) * F g with hP
  have hpos : IsStrictlyPositive P := by
    rw [hP, ← add_sum_erase _ _ (mem_univ (1 : G)), map_one, star_one, one_mul]
    exact IsStrictlyPositive.add_nonneg isStrictlyPositive_one
      (sum_nonneg fun g _ => star_mul_self_nonneg _)
  obtain ⟨S, hS, hPS⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hpos
  obtain ⟨S, rfl⟩ := hS
  have hinv : ∀ g, star (F g) * P * F g = P := fun g => by
    rw [hP, mul_sum, sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
    simp [map_mul, mul_assoc]
  let u : G →* (E →L[ℂ] E) :=
    { toFun := fun g => (S : E →L[ℂ] E) * F g * ↑S⁻¹
      map_one' := by simp
      map_mul' := fun g h => by simp [mul_assoc] }
  refine ⟨u, fun g h e => hF ?_, fun g x => ?_⟩
  · simpa [u] using e
  have hu : star (u g) * u g = 1 := by
    show star ((S : E →L[ℂ] E) * F g * ↑S⁻¹) * ((S : E →L[ℂ] E) * F g * ↑S⁻¹) = 1
    calc _ = star (↑S⁻¹ : E →L[ℂ] E) * (star (F g) * (star (S : E →L[ℂ] E) * S) * F g) *
          ↑S⁻¹ := by simp [star_mul, mul_assoc]
      _ = star (↑S⁻¹ : E →L[ℂ] E) * (star (S : E →L[ℂ] E) * S) * ↑S⁻¹ := by
          rw [← hPS, hinv]
      _ = _ := by simp [← mul_assoc, ← star_mul]
  exact (u g).norm_map_iff_adjoint_comp_self.2 hu x

variable {u : G →* (E →L[ℂ] E)} (hu : ∀ g x, ‖u g x‖ = ‖x‖)



include hu

omit [FiniteDimensional ℂ E] in
theorem norm_mul_left (g : G) (X : E →L[ℂ] E) : ‖u g * X‖ = ‖X‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_)
  · rw [mul_apply_eq_comp, hu]; exact X.le_opNorm x
  · rw [← hu g (X x)]; exact (u g * X).le_opNorm x

omit [FiniteDimensional ℂ E] in
theorem norm_mul_right (g : G) (X : E →L[ℂ] E) : ‖X * u g‖ = ‖X‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_)
  · rw [mul_apply_eq_comp, ← hu g x]; exact X.le_opNorm _
  · have h : u g (u g⁻¹ x) = x := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
    calc ‖X x‖ = ‖(X * u g) (u g⁻¹ x)‖ := by rw [mul_apply_eq_comp, h]
      _ ≤ ‖X * u g‖ * ‖x‖ := by
          rw [← hu g⁻¹ x]; exact (X * u g).le_opNorm _

omit [FiniteDimensional ℂ E] in
theorem norm_conj_sub_one (h g : G) : ‖u (h * g * h⁻¹) - 1‖ = ‖u g - 1‖ := by
  rw [show u (h * g * h⁻¹) - 1 = u h * (u g - 1) * u h⁻¹ by
    rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one],
    norm_mul_right hu, norm_mul_left hu]

omit [FiniteDimensional ℂ E] in
theorem norm_commutator_sub_one_le (a b : G) : ‖u ⁅a, b⁆ - 1‖ ≤ 2 * ‖u a - 1‖ * ‖u b - 1‖ := by
  have h : u ⁅a, b⁆ - 1 =
      ((u a - 1) * (u b - 1) - (u b - 1) * (u a - 1)) * u (a⁻¹ * b⁻¹) := by
    have e : (u a - 1) * (u b - 1) - (u b - 1) * (u a - 1) = u (a * b) - u (b * a) := by
      rw [map_mul, map_mul]; noncomm_ring
    rw [e, sub_mul, ← map_mul, ← map_mul, commutatorElement_def,
      show b * a * (a⁻¹ * b⁻¹) = 1 by group, map_one, mul_assoc (a * b)]
  rw [h, norm_mul_right hu]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq ?_)
  ring

variable (hinj : Function.Injective u)
include hinj

/-- **Frobenius.**  If two elements commute with their commutator and one of them is close to the
identity, they commute. -/
theorem commutator_eq_one [Finite G] {a b : G} (ha : Commute a ⁅a, b⁆) (hb : Commute b ⁅a, b⁆)
    (hd : ‖u b - 1‖ < 1 / 2) : ⁅a, b⁆ = 1 := by
  set c := ⁅a, b⁆ with hc
  by_contra hne
  obtain ⟨k, hk, hck⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite c)
  let Q : Module.End ℂ E := (∑ i ∈ range k, u c ^ i : E →L[ℂ] E).toLinearMap
  have hQ : LinearMap.ker Q ≠ ⊥ := by
    intro hker
    have h := geom_sum_mul (u c) k
    rw [← map_pow, hck, map_one, sub_self] at h
    refine hne (hinj ?_)
    rw [map_one, ← sub_eq_zero]
    ext x
    have := congrArg (fun T : E →L[ℂ] E => T x) h
    exact LinearMap.ker_eq_bot'.1 hker _ this
  have hcQ : ∀ x ∈ LinearMap.ker Q, (u c).toLinearMap x ∈ LinearMap.ker Q := fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    have hcm : Commute (∑ i ∈ range k, u c ^ i) (u c) :=
      Commute.sum_left _ _ _ fun i _ => Commute.pow_self _ _
    have := congrArg (fun T : E →L[ℂ] E => T x) hcm.eq
    exact this.trans ((congrArg (u c) hx).trans (map_zero _))
  have : Nontrivial (LinearMap.ker Q) := Submodule.nontrivial_iff_ne_bot.2 hQ
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue ((u c).toLinearMap.restrict hcQ)
  obtain ⟨⟨v, hvQ⟩, hv⟩ := hl.exists_hasEigenvector
  have hv0 : v ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have hcv : u c v = l • v := congrArg Subtype.val hv.apply_eq_smul
  have hsum : ∑ i ∈ range k, l ^ i = 0 := by
    have hpow : ∀ i, (u c ^ i) v = l ^ i • v := fun i => by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ, mul_apply_eq_comp, hcv, map_smul, ih, smul_smul, ← pow_succ']
    have h : (∑ i ∈ range k, u c ^ i) v = 0 := hvQ
    rw [_root_.sum_apply, sum_congr rfl fun i _ => hpow i, ← sum_smul, smul_eq_zero] at h
    exact h.resolve_right hv0
  let W : Submodule ℂ E := Module.End.eigenspace (u c).toLinearMap l
  have hW : ∀ g, Commute g c → ∀ x ∈ W, (u g).toLinearMap x ∈ W := fun g hg x hx => by
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have hx' : u c x = l • x := hx
    show u c (u g x) = l • u g x
    rw [← mul_apply_eq_comp, ← map_mul, ← hg.eq, map_mul,
      mul_apply_eq_comp, hx', map_smul]
  have : Nontrivial W :=
    Submodule.nontrivial_iff_ne_bot.2 fun h => hv0 (by
      have : v ∈ W := Module.End.mem_eigenspace_iff.2 hcv
      rwa [h, Submodule.mem_bot] at this)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((u b).toLinearMap.restrict (hW b hb))
  obtain ⟨⟨w, hwW⟩, hw⟩ := hμ.exists_hasEigenvector
  have hw0 : w ≠ 0 := fun h => hw.2 (Subtype.ext h)
  have hbw : u b w = μ • w := congrArg Subtype.val hw.apply_eq_smul
  -- `b` sends the translate of `w` by a power of `a` to itself times `μ l⁻ⁱ`
  have horb : ∀ i : ℕ, ∃ x ∈ W, x ≠ 0 ∧ l ^ i • u b x = μ • x := fun i => by
    induction i with
    | zero => exact ⟨w, hwW, hw0, by rw [pow_zero, one_smul, hbw]⟩
    | succ i ih =>
      obtain ⟨x, hxW, hx0, hx⟩ := ih
      refine ⟨u a x, hW a ha x hxW, fun h => hx0 ?_, ?_⟩
      · rw [← norm_eq_zero, ← hu a x, h, norm_zero]
      · have e : c * (b * a) = a * b := by rw [hc, commutatorElement_def]; group
        have hbW : u c (u b (u a x)) = l • u b (u a x) :=
          Module.End.mem_eigenspace_iff.1 (hW b hb _ (hW a ha x hxW))
        have := congrArg (fun g => u g x) e
        simp only [map_mul, mul_apply_eq_comp] at this
        rw [pow_succ, mul_smul, ← hbW, this, ← map_smul, hx, map_smul]
  have hre : ∀ i : ℕ, ‖μ - l ^ i‖ < ‖l ^ i‖ / 2 := fun i => by
    obtain ⟨x, -, hx0, hx⟩ := horb i
    have hne : l ^ i ≠ 0 := pow_ne_zero _ fun h => by
      rw [h, zero_smul] at hcv
      exact hv0 (norm_eq_zero.1 (by rw [← hu c v, hcv, norm_zero]))
    have h1 : (μ - l ^ i) • x = l ^ i • (u b - 1) x := by
      simp [sub_smul, smul_sub, hx]
    have h2 : ‖μ - l ^ i‖ * ‖x‖ ≤ ‖l ^ i‖ * (‖u b - 1‖ * ‖x‖) := by
      rw [← norm_smul, h1, norm_smul]
      exact mul_le_mul_of_nonneg_left ((u b - 1).le_opNorm x) (norm_nonneg _)
    have hx' := norm_pos_iff.2 hx0
    have hl' := norm_pos_iff.2 hne
    nlinarith [mul_pos hx' hl']
  -- all powers of `l` lie in the disc about `μ` and sum to zero
  have hl1 : ∀ i : ℕ, ‖l ^ i‖ = 1 := fun i => by
    have h := congrArg norm hcv
    rw [hu, norm_smul] at h
    rw [norm_pow, mul_eq_right₀ (norm_ne_zero_iff.2 hv0) |>.1 h.symm, one_pow]
  have hsum' : (k : ℂ) * μ = ∑ i ∈ range k, (μ - l ^ i) := by
    rw [sum_sub_distrib, hsum, sum_const, card_range, nsmul_eq_mul, sub_zero]
  have hμ1 : 1 / 2 < ‖μ‖ := by
    have := hre 0
    rw [pow_zero, norm_one] at this
    have := norm_sub_norm_le (1 : ℂ) μ
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hkμ : (k : ℝ) * ‖μ‖ ≤ k * (1 / 2) := by
    have h := norm_sum_le_of_le (range k) fun i _ => (hre i).le
    rw [← hsum', norm_mul, Complex.norm_natCast] at h
    refine h.trans_eq ?_
    simp [hl1]
  have : (0 : ℝ) < k := by exact_mod_cast hk
  nlinarith

/-- The elements near the identity commute. -/
theorem commute_of_norm_lt [Finite G] {x y : G} (hx : ‖u x - 1‖ < 1 / 2) (hy : ‖u y - 1‖ < 1 / 2) :
    Commute x y := by
  classical
  cases nonempty_fintype G
  by_contra hxy
  let T : Finset G := {b | ‖u b - 1‖ < 1 / 2 ∧ ∃ a, ‖u a - 1‖ < 1 / 2 ∧ ¬Commute a b}
  obtain ⟨b, hbT, hmin⟩ :=
    T.exists_min_image (fun b => ‖u b - 1‖) ⟨y, by simp [T]; exact ⟨by simpa using hy, x, by simpa using hx, hxy⟩⟩
  simp only [T, mem_filter, mem_univ, true_and] at hbT
  obtain ⟨hb, a, ha, hab⟩ := hbT
  have hb0 : 0 < ‖u b - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hab (by
    have : b = 1 := hinj (by rw [h, map_one])
    simp [this]))
  have hc : ‖u ⁅a, b⁆ - 1‖ < ‖u b - 1‖ :=
    (norm_commutator_sub_one_le hu a b).trans_lt (by nlinarith)
  have hcomm : ∀ z, ‖u z - 1‖ < 1 / 2 → Commute z ⁅a, b⁆ := fun z hz => by
    by_contra hn
    exact hc.not_ge (hmin _ (by simp only [T, mem_filter, mem_univ, true_and]
                                exact ⟨hc.trans hb, z, hz, hn⟩))
  exact hab (commutatorElement_eq_one_iff_commute.1
    (commutator_eq_one hu hinj (hcomm a ha) (hcomm b hb) hb))

omit hu hinj

/-- **Jordan's theorem.** -/
theorem exists_jordan_bound (n : ℕ) : ∃ J : ℕ, ∀ (G : Type) [Group G] [Finite G]
    (f : G →* Matrix (Fin n) (Fin n) ℂ), Function.Injective f →
      ∃ A : Subgroup G, A.Normal ∧ (∀ x ∈ A, ∀ y ∈ A, Commute x y) ∧ A.index ≤ J := by
  classical
  obtain ⟨t, -, ht, hcover⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) 1)
    (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨ht.toFinset.card, fun G _ _ f hf => ?_⟩
  let e : Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] _ := Matrix.toEuclideanCLM
  obtain ⟨u, hinj, hu⟩ := exists_isometric_conj
    ((MonoidHomClass.toMonoidHom e).comp f) ((EquivLike.injective e).comp hf)
  let A : Subgroup G := Subgroup.closure {g | ‖u g - 1‖ < 1 / 2}
  have hN : A.Normal := by
    refine ⟨fun g hg h => ?_⟩
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact Subgroup.subset_closure ((norm_conj_sub_one hu h x).trans_lt hx)
    | one => simp
    | mul x y _ _ hx hy => simpa [mul_assoc] using A.mul_mem hx hy
    | inv x _ hx => simpa [mul_assoc] using A.inv_mem hx
  refine ⟨A, hN, ?_, ?_⟩
  · intro x hx y hy
    have := Subgroup.isMulCommutative_closure (fun p (hp : ‖u p - 1‖ < 1 / 2) q
      (hq : ‖u q - 1‖ < 1 / 2) => (commute_of_norm_lt hu hinj hp hq).eq)
    exact congrArg Subtype.val (this.is_comm.comm (⟨x, hx⟩ : A) ⟨y, hy⟩)
  · have hmem : ∀ g, ∃ T ∈ t, dist (u g) T < 1 / 4 := fun g => by
      have : u g ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n) →L[ℂ] _) 1 := by
        rw [mem_closedBall_zero_iff]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [hu, one_mul]
      simpa using hcover this
    choose c hc hd using hmem
    cases nonempty_fintype (G ⧸ A)
    rw [Subgroup.index, Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_le_of_injective
      (fun q : G ⧸ A => (⟨c q.out, ht.mem_toFinset.2 (hc _)⟩ : ht.toFinset)) fun q₁ q₂ hq => ?_
    rw [← q₁.out_eq, ← q₂.out_eq]
    refine QuotientGroup.eq.2 (Subgroup.subset_closure ?_)
    show ‖u (q₁.out⁻¹ * q₂.out) - 1‖ < 1 / 2
    have hd' := dist_triangle_right (u q₂.out) (u q₁.out) (c q₁.out)
    have e1 := hd q₁.out
    have e2 := hd q₂.out
    have hc' : c q₁.out = c q₂.out := congrArg Subtype.val hq
    rw [← hc'] at e2
    rw [← norm_mul_left hu q₁.out, mul_sub, mul_one, ← map_mul, mul_inv_cancel_left, ← dist_eq_norm]
    linarith

end MasbaumReid
