import Canon.Other.Proofs.FiniteType.LieWeightSystem.Evaluation
import Canon.Other.Proofs.Lemmas.FiniteType.LieWeight.Pairing

/-!
# The vertex form of a metrised Lie superalgebra

Its symmetries, the form of the Jacobi identity used for IHX, and the contraction of an edge between
two vertices.
-/

namespace Canon.FiniteType

open Module

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] {g : LieSuperalgebra K L}
  {B : LinearMap.BilinForm K L}

@[simp] theorem LieSuperalgebra.vertexForm_apply (g : LieSuperalgebra K L)
    (B : LinearMap.BilinForm K L)
    (x : Fin 3 → L) : g.vertexForm B x = -B (g.bracket (x 0) (x 1)) (x 2) :=
  rfl

theorem blockForm_apply (f : MultilinearMap K (fun _ : Fin 3 => L) K) (v : ℕ) {k : ℕ}
    (Ψ : MultilinearMap K (fun _ : Fin k => L) K) (x : Fin (v * 3 + k) → L) :
    blockForm f v Ψ x =
      (∏ w : Fin v, f fun i => x (finSumFinEquiv (.inl (finProdFinEquiv (w, i))))) *
        Ψ fun q => x (finSumFinEquiv (.inr q)) := by
  simp [blockForm, Function.comp_def]
  exact Or.inl rfl

theorem JacobiDiagram.legsEquiv_apply (D : JacobiDiagram (Skeleton.circles 0) (Fin 3))
    (hD : Function.Bijective D.colour) (c : Fin 3) :
    D.legsEquiv hD c = .inr ((Equiv.ofBijective _ hD).symm c) :=
  rfl

/-- The Jacobi identity moved to the left bracketing. -/
theorem LieSuperalgebra.bracket_jacobi {a c d : L} {i j k : ZMod 2} (ha : a ∈ g.part i)
    (hc : c ∈ g.part j)
    (hd : d ∈ g.part k) :
    g.bracket (g.bracket a c) d + koszulSign K (i + j) k • g.bracket (g.bracket d a) c +
      koszulSign K i (j + k) • g.bracket (g.bracket c d) a = 0 := by
  have h := congrArg (koszulSign K k i • ·) (g.jacobi _ ha _ hc _ hd)
  simp only [smul_add, smul_zero, smul_smul] at h
  rw [g.skew _ (g.bracket_mem _ ha _ hc) _ hd, g.skew _ (g.bracket_mem _ hd _ ha) _ hc,
    g.skew _ (g.bracket_mem _ hc _ hd) _ ha]
  rw [← neg_eq_zero] at h
  refine Eq.trans ?_ h
  simp only [smul_neg, smul_smul, koszulSign_add_left, koszulSign_add_right, neg_add]
  rw [koszulSign_comm k i, koszulSign_comm k j, koszulSign_comm j i, koszulSign_mul_self]
  have hik := koszulSign_mul_self (R := K) i k
  have hjk := koszulSign_mul_self (R := K) j k
  have hij := koszulSign_mul_self (R := K) i j
  match_scalars
  · ring1
  · linear_combination (-koszulSign K i k * koszulSign K i j) * hjk
  · linear_combination (-(koszulSign K i j * koszulSign K i j)) * hik - hij

namespace LieSuperalgebra.IsMetric

variable (hB : g.IsMetric B)
include hB

theorem vertexForm_eq_zero {x : Fin 3 → L} {t : Fin 3 → ZMod 2} (hx : ∀ i, x i ∈ g.part (t i))
    (ht : ∑ i, t i ≠ 0) : g.vertexForm B x = 0 := by
  rw [vertexForm_apply, hB.even (i := t 0 + t 1) (j := t 2) ?_ _ (g.bracket_mem _ (hx 0) _ (hx 1)) _
    (hx 2), neg_zero]
  intro h
  refine ht ?_
  rw [Fin.sum_univ_three, h]
  rcases zmod_two_eq (t 2) with h | h <;> rw [h] <;> rfl

theorem vertexForm_cycle {a c d : L} {i j k : ZMod 2} (ha : a ∈ g.part i) (hc : c ∈ g.part j)
    (hd : d ∈ g.part k) :
    g.vertexForm B ![c, d, a] = koszulSign K i (j + k) * g.vertexForm B ![a, c, d] := by
  simp only [vertexForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hB.invariant a d c, hB.supersymm _ ha _ (g.bracket_mem _ hc _ hd), mul_neg, ← mul_assoc,
    koszulSign_mul_self, one_mul]

theorem vertexForm_swap (a : L) {c d : L} {j k : ZMod 2} (hc : c ∈ g.part j)
    (hd : d ∈ g.part k) :
    g.vertexForm B ![a, d, c] = -(koszulSign K j k * g.vertexForm B ![a, c, d]) := by
  simp only [vertexForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hB.invariant a d c, hB.invariant a d c |>.symm, hB.invariant a c d, hB.invariant a d c,
    g.skew _ hd _ hc, koszulSign_comm j k, map_neg, map_smul, smul_eq_mul]
  ring

/-- Rotating the three arguments of the vertex form costs the Koszul sign of the rotation. -/
theorem vertexForm_rotate {x : Fin 3 → L} {t : Fin 3 → ZMod 2} (hx : ∀ i, x i ∈ g.part (t i))
    (r : Fin 3) :
    g.vertexForm B (fun i => x (i - r)) =
      orderSign K (id : Fin 3 → Fin 3) (fun i => i + r) t * g.vertexForm B x := by
  have h₁ := hB.vertexForm_cycle (hx 0) (hx 1) (hx 2)
  have h₂ := hB.vertexForm_cycle (hx 2) (hx 0) (hx 1)
  have hxe : ![x 0, x 1, x 2] = x := by ext i; fin_cases i <;> rfl
  rw [hxe] at h₁
  fin_cases r
  · have ho : orderSign K (id : Fin 3 → Fin 3) (fun i => i) t = 1 := orderSign_self id t
    simp [ho]
  · have he : (fun i : Fin 3 => x (i - 1)) = ![x 2, x 0, x 1] := by
      ext i; fin_cases i <;> rfl
    have ho : orderSign K (id : Fin 3 → Fin 3) (fun i => i + 1) t =
        koszulSign K (t 2) (t 0 + t 1) := by
      simp [orderSign, Fin.prod_univ_three, koszulSign_add_left, koszulSign_comm (t 2)]
    simp only [Fin.mk_one, he, ho]
    rw [hxe] at h₂
    rw [h₂, ← mul_assoc, koszulSign_mul_self, one_mul]
  · have he : (fun i : Fin 3 => x (i - 2)) = ![x 1, x 2, x 0] := by
      ext i; fin_cases i <;> rfl
    have ho : orderSign K (id : Fin 3 → Fin 3) (fun i => i + 2) t =
        koszulSign K (t 0) (t 1 + t 2) := by
      simp [orderSign, Fin.prod_univ_three, koszulSign_add_right]
    simp only [Fin.reduceFinMk, he, ho]
    exact h₁

variable {I : Type*} [Fintype I] [DecidableEq I] {b : Basis I K L} {p : I → ZMod 2}
  (hb : IsHomogeneousBasis g.toSuperGrading b p)
include hb

/-- The Casimir tensor, paired in its first factor with a vector, returns that vector up to the
sign of its parity. -/
theorem sum_inv_toMatrix_smul {u : L} {k : ZMod 2} (hu : u ∈ g.part k) :
    ∑ c, (∑ a, (LinearMap.BilinForm.toMatrix b B)⁻¹ a c * B (b a) u) • b c =
      koszulSign K k k • u := by
  set M := LinearMap.BilinForm.toMatrix b B with hM
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.2
    ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hB.nondegenerate)
  have hMB : ∀ a, B (b a) u = (M.mulVec (b.repr u)) a := fun a => by
    conv_lhs => rw [← b.sum_repr u]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, hM,
      LinearMap.BilinForm.toMatrix_apply, mul_comm]
  have key : ∀ c, ∑ a, M⁻¹ a c * B (b a) u = koszulSign K (p c) (p c) * b.repr u c := by
    intro c
    have h : ∀ a, M⁻¹ a c = koszulSign K (p c) (p c) * M⁻¹ c a := fun a => by
      rw [hb.inv_toMatrix_comm hB.nondegenerate hB.even hB.supersymm a c]
      by_cases hac : p a = p c
      · rw [hac]
      · rw [hb.inv_toMatrix_eq_zero hB.nondegenerate hB.even (Ne.symm hac), mul_zero, mul_zero]
    simp only [h, hMB, mul_assoc, ← Finset.mul_sum]
    congr 1
    have : (M⁻¹.mulVec (M.mulVec (b.repr u))) c = b.repr u c := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    exact this
  simp only [key, mul_smul]
  conv_rhs => rw [← b.sum_repr u, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : p c = k
  · rw [hc]
  · rw [hb.repr_eq_zero hu hc, zero_smul, smul_zero, smul_zero]

theorem sum_inv_toMatrix_apply {u : L} {k : ZMod 2} (hu : u ∈ g.part k) (φ : L →ₗ[K] K) :
    ∑ a, ∑ c, (LinearMap.BilinForm.toMatrix b B)⁻¹ a c * B (b a) u * φ (b c) =
      koszulSign K k k * φ u := by
  have := congrArg φ (hB.sum_inv_toMatrix_smul hb hu)
  simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul] at this
  rw [Finset.sum_comm, this]

/-- An edge between two vertices contracts their forms to the form at the bracket. -/
theorem sum_inv_toMatrix_vertexForm {a c : L} {i j : ZMod 2} (ha : a ∈ g.part i)
    (hc : c ∈ g.part j) (z w : L) :
    ∑ x, ∑ y, (LinearMap.BilinForm.toMatrix b B)⁻¹ x y * g.vertexForm B ![b x, a, c] *
        g.vertexForm B ![b y, z, w] =
      koszulSign K (i + j) (i + j) * B (g.bracket (g.bracket a c) z) w := by
  let φ : L →ₗ[K] K := B.flip w ∘ₗ g.bracket.flip z
  refine Eq.trans ?_ (hB.sum_inv_toMatrix_apply hb (g.bracket_mem _ ha _ hc) φ)
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp [φ, hB.invariant (b x) c a]

end LieSuperalgebra.IsMetric

end Canon.FiniteType
