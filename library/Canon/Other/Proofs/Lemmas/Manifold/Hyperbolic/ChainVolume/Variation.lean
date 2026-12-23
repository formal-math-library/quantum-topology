import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.BlochWignerDeriv
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.TriangleDecoration
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.EdgeWalk
import Mathlib.GroupTheory.Coset.Basic

/-!
# The variation of the volume of a representation on a peripheral chain

Along a path of representations that fix a direction `v` on the peripheral pair, the derivative of
the volume on a peripheral chain is a multiple of `log |M| d arg L - log |L| d arg M`, where `M`
and `L` are the two eigenvalues. The derivative of each simplex is the alternating sum over its
faces of a function of triangles that is invariant under translation, so the sum over the chain is
the value of that function on the boundary.

## Main definitions

* `Canon.peripheralForm`

## Main results

* `Canon.hasDerivAt_chainVolume`
-/

noncomputable section

open Matrix Filter Topology
open scoped MatrixGroups Pointwise

namespace Canon

open IdealTetrahedron

/-- Twice `log |M| d arg L - log |L| d arg M`, from the values and the derivatives. -/
def peripheralForm (M L M' L' : ℂ) : ℝ :=
  2 * (Real.log ‖M‖ * (L' / L).im - Real.log ‖L‖ * (M' / M).im)

/-- The alternating form `(a, b), (c, d) ↦ a d - c b` on the pairs `(log |f|, d arg f)`. -/
def logArgPairing : ℝ × ℝ →+ ℝ × ℝ →+ ℝ :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => x.1 * y.2 - y.1 * x.2)
    (fun y y' => by simp only [Prod.fst_add, Prod.snd_add]; ring))
    (fun x x' => by ext y; simp; ring)

/-- The pairing of two pairs. -/
theorem logArgPairing_apply (x y : ℝ × ℝ) : logArgPairing x y = x.1 * y.2 - y.1 * x.2 := rfl

/-- The pairing is alternating. -/
theorem logArgPairing_self (x : ℝ × ℝ) : logArgPairing x x = 0 := sub_self _

variable {f g : ℝ → ℂ} {t : ℝ}

/-- The logarithm of the modulus of a path and the derivative of its argument. -/
def logArgDeriv (f : ℝ → ℂ) (t : ℝ) : ℝ × ℝ :=
  (Real.log ‖f t‖, (deriv f t / f t).im)

/-- Paths that agree near a point have the same logarithmic data there. -/
theorem logArgDeriv_congr (h : f =ᶠ[𝓝 t] g) : logArgDeriv f t = logArgDeriv g t := by
  rw [logArgDeriv, logArgDeriv, h.deriv_eq, h.self_of_nhds]

/-- A change of sign leaves the logarithmic data unchanged. -/
theorem logArgDeriv_neg (f : ℝ → ℂ) (t : ℝ) :
    logArgDeriv (fun s => -f s) t = logArgDeriv f t := by
  simp [logArgDeriv, deriv.fun_neg, neg_div_neg_eq]

/-- The logarithmic data of a product add. -/
theorem logArgDeriv_mul (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (hf0 : f t ≠ 0) (hg0 : g t ≠ 0) :
    logArgDeriv (fun s => f s * g s) t = logArgDeriv f t + logArgDeriv g t := by
  have e : (deriv f t * g t + f t * deriv g t) / (f t * g t) =
      deriv f t / f t + deriv g t / g t := by field_simp
  simp [logArgDeriv, deriv_fun_mul hf hg, Real.log_mul, hf0, hg0, e]

/-- The logarithmic data of a quotient subtract. -/
theorem logArgDeriv_div (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (hf0 : f t ≠ 0) (hg0 : g t ≠ 0) :
    logArgDeriv (fun s => f s / g s) t = logArgDeriv f t - logArgDeriv g t := by
  have hd : DifferentiableAt ℝ (fun s => f s / g s) t := hf.fun_div hg hg0
  rw [eq_sub_iff_add_eq, ← logArgDeriv_mul hd hg (div_ne_zero hf0 hg0) hg0]
  refine logArgDeriv_congr ?_
  filter_upwards [hg.continuousAt.eventually_ne hg0] with s hs using div_mul_cancel₀ _ hs

namespace PeripheralVariation

variable {G : Type*} [Group G] (ρ : ℝ → G →* SL(2, ℂ)) (v : Fin 2 → ℂ) (k : Fin 2) (t : ℝ)
  (P : Subgroup G)

/-- The factor of `v` in a coordinate. -/
def eigenvalue (g : G) (s : ℝ) : ℂ := ((ρ s g).1 *ᵥ v) k / v k

/-- The determinant of two vertices along the path. -/
def vertexDet (x y : G) (s : ℝ) : ℂ := vecDet ((ρ s x).1 *ᵥ v) ((ρ s y).1 *ᵥ v)

/-- The vertices with their classes modulo the peripheral subgroup, eigenvalue and determinant. -/
def decoration : TriangleDecoration G (G ⧸ P) (ℝ × ℝ) where
  cls g := g
  scalar g := logArgDeriv (eigenvalue ρ v k ((g : G ⧸ P).out⁻¹ * g)) t
  pairing c d := logArgDeriv (vertexDet ρ v c.out d.out) t
  pairing_comm c d := by
    rw [← logArgDeriv_neg]
    congr 1
    ext s
    simp only [vertexDet, vecDet]
    ring
  pairing_self c := by simp [logArgDeriv, vertexDet]

/-- A triangle is nondegenerate when vertices of different classes have different directions. -/
def IsGood (x : Fin 3 → G) : Prop :=
  ∀ i j, (x i : G ⧸ P) ≠ x j → vertexDet ρ v (x i) (x j) t ≠ 0

open scoped Classical in
/-- The value of a triangle. -/
def faceFunction (x : Fin 3 → G) : ℝ :=
  if IsGood ρ v t P x then
    (decoration ρ v k t P).faceValue logArgPairing (x 0) (x 1) (x 2)
  else 0

variable {ρ v k t P}

/-- Translation leaves the determinants of vertices unchanged. -/
theorem vertexDet_mul_left (g x y : G) : vertexDet ρ v (g * x) (g * y) = vertexDet ρ v x y := by
  ext s
  simp only [vertexDet, map_mul, SpecialLinearGroup.coe_mul, ← mulVec_mulVec,
    IdealGluing.vecDet_mulVec]

variable (hd : ∀ g i j, DifferentiableAt ℝ (fun s => (ρ s g).1 i j) t)

include hd in
/-- The coordinates of a vertex are differentiable. -/
theorem differentiableAt_coord (g : G) (i : Fin 2) :
    DifferentiableAt ℝ (fun s => ((ρ s g).1 *ᵥ v) i) t := by
  simp only [mulVec, dotProduct, Fin.sum_univ_two]
  exact ((hd g i 0).mul_const _).add ((hd g i 1).mul_const _)

include hd in
/-- The factor of `v` is differentiable. -/
theorem differentiableAt_eigenvalue (g : G) : DifferentiableAt ℝ (eigenvalue ρ v k g) t :=
  (differentiableAt_coord hd g k).div_const _

include hd in
/-- The determinant of two vertices is differentiable. -/
theorem differentiableAt_vertexDet (x y : G) : DifferentiableAt ℝ (vertexDet ρ v x y) t :=
  ((differentiableAt_coord hd x 0).mul (differentiableAt_coord hd y 1)).sub
    ((differentiableAt_coord hd x 1).mul (differentiableAt_coord hd y 0))

variable (hk : v k ≠ 0)
  (hP : ∀ p ∈ P, ∀ᶠ s in 𝓝 t, (ρ s p).1 *ᵥ v = eigenvalue ρ v k p s • v)

include hk in
/-- At an eigenvector the factor is the eigenvalue. -/
theorem eigenvalue_eq {g : G} {s : ℝ} {a : ℂ} (h : (ρ s g).1 *ᵥ v = a • v) :
    eigenvalue ρ v k g s = a := by
  simp [eigenvalue, h, hk]

include hk in
/-- Products of the elements with eigenvector `v`. -/
theorem eigenvalue_mul {g h : G} {s : ℝ} (hg : (ρ s g).1 *ᵥ v = eigenvalue ρ v k g s • v)
    (hh : (ρ s h).1 *ᵥ v = eigenvalue ρ v k h s • v) :
    (ρ s (g * h)).1 *ᵥ v = eigenvalue ρ v k (g * h) s • v ∧
      eigenvalue ρ v k (g * h) s = eigenvalue ρ v k g s * eigenvalue ρ v k h s := by
  have e : (ρ s (g * h)).1 *ᵥ v = (eigenvalue ρ v k g s * eigenvalue ρ v k h s) • v := by
    rw [map_mul, SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hh, mulVec_smul, hg, smul_smul,
      mul_comm]
  rw [eigenvalue_eq hk e]
  exact ⟨e, rfl⟩

include hk in
/-- The eigenvalue of an invertible matrix is not zero. -/
theorem eigenvalue_ne_zero {g : G} {s : ℝ}
    (h : (ρ s g).1 *ᵥ v = eigenvalue ρ v k g s • v) : eigenvalue ρ v k g s ≠ 0 := fun e => by
  have h' := congrArg ((ρ s g⁻¹).1 *ᵥ ·) h
  simp only [e, zero_smul, mulVec_zero, mulVec_mulVec, ← SpecialLinearGroup.coe_mul, ← map_mul,
    inv_mul_cancel, map_one, SpecialLinearGroup.coe_one, one_mulVec] at h'
  exact hk (by rw [h']; rfl)

include hd hk hP in
/-- The eigenvalue is a character of the peripheral subgroup. -/
theorem logArgDeriv_eigenvalue_mul {p q : G} (hp : p ∈ P) (hq : q ∈ P) :
    logArgDeriv (eigenvalue ρ v k (p * q)) t =
      logArgDeriv (eigenvalue ρ v k p) t + logArgDeriv (eigenvalue ρ v k q) t := by
  rw [← logArgDeriv_mul (differentiableAt_eigenvalue hd p) (differentiableAt_eigenvalue hd q)
    (eigenvalue_ne_zero hk (hP p hp).self_of_nhds) (eigenvalue_ne_zero hk (hP q hq).self_of_nhds)]
  refine logArgDeriv_congr ?_
  filter_upwards [hP p hp, hP q hq] with s hs hs' using (eigenvalue_mul hk hs hs').2

/-- An element differs from the representative of its class by a peripheral element. -/
theorem out_inv_mul_mem (g : G) : ((g : G ⧸ P).out⁻¹ * g) ∈ P :=
  QuotientGroup.eq.1 (g : G ⧸ P).out_eq'

include hd hk hP in
/-- Translation moves the scalars of a class by one amount. -/
theorem scalar_mul (g x : G) :
    (decoration ρ v k t P).scalar (g * x) =
      (decoration ρ v k t P).scalar (g * (x : G ⧸ P).out) +
        (decoration ρ v k t P).scalar x := by
  have e : ((g * (x : G ⧸ P).out : G) : G ⧸ P) = ((g * x : G) : G ⧸ P) :=
    QuotientGroup.eq.2 (by simpa [mul_assoc] using out_inv_mul_mem (P := P) x)
  have m := out_inv_mul_mem (P := P) (g * (x : G ⧸ P).out)
  simp only [decoration]
  rw [e] at m ⊢
  rw [← logArgDeriv_eigenvalue_mul hd hk hP m (out_inv_mul_mem x)]
  congr 2
  group

include hP in
/-- The determinant of two vertices from that of the representatives. -/
theorem eventually_vertexDet (x y : G) :
    vertexDet ρ v x y =ᶠ[𝓝 t] fun s => eigenvalue ρ v k ((x : G ⧸ P).out⁻¹ * x) s *
      eigenvalue ρ v k ((y : G ⧸ P).out⁻¹ * y) s *
        vertexDet ρ v (x : G ⧸ P).out (y : G ⧸ P).out s := by
  filter_upwards [hP _ (out_inv_mul_mem x), hP _ (out_inv_mul_mem y)] with s hs hs'
  have split : ∀ z : G, (ρ s z).1 *ᵥ v =
      (ρ s (z : G ⧸ P).out).1 *ᵥ ((ρ s ((z : G ⧸ P).out⁻¹ * z)).1 *ᵥ v) := fun z => by
    rw [mulVec_mulVec, ← SpecialLinearGroup.coe_mul, ← map_mul, mul_inv_cancel_left]
  rw [vertexDet, split x, split y, hs, hs']
  simp only [mulVec_smul, vertexDet, vecDet, Pi.smul_apply, smul_eq_mul]
  ring

include hP in
/-- Vertices with different directions have representatives with different directions. -/
theorem vertexDet_out_ne_zero {x y : G} (h : vertexDet ρ v x y t ≠ 0) :
    vertexDet ρ v (x : G ⧸ P).out (y : G ⧸ P).out t ≠ 0 := fun e =>
  h (by simp only [(eventually_vertexDet hP x y).self_of_nhds, e, mul_zero])

include hd hk hP in
/-- An edge between different classes. -/
theorem edge_eq {x y : G} (h : vertexDet ρ v x y t ≠ 0) :
    (decoration ρ v k t P).edge x y = logArgDeriv (vertexDet ρ v x y) t := by
  have hx := out_inv_mul_mem (P := P) x
  have hy := out_inv_mul_mem (P := P) y
  have nx := eigenvalue_ne_zero hk (hP _ hx).self_of_nhds
  have ny := eigenvalue_ne_zero hk (hP _ hy).self_of_nhds
  have dx := differentiableAt_eigenvalue (k := k) (v := v) hd ((x : G ⧸ P).out⁻¹ * x)
  have dy := differentiableAt_eigenvalue (k := k) (v := v) hd ((y : G ⧸ P).out⁻¹ * y)
  rw [logArgDeriv_congr (eventually_vertexDet hP x y),
    logArgDeriv_mul (dx.fun_mul dy) (differentiableAt_vertexDet hd _ _) (mul_ne_zero nx ny)
      (vertexDet_out_ne_zero hP h), logArgDeriv_mul dx dy nx ny]
  rfl

/-- Translation preserves the partition into classes. -/
theorem coe_mul_eq_iff (g : G) {x y : G} :
    ((g * x : G) : G ⧸ P) = ((g * y : G) : G ⧸ P) ↔ (x : G ⧸ P) = y := by
  simp [QuotientGroup.eq, mul_assoc]

include hd hk hP in
/-- The value of a triangle is invariant under left translation. -/
theorem faceFunction_mul_left (g : G) (x : Fin 3 → G) :
    faceFunction ρ v k t P (fun i => g * x i) = faceFunction ρ v k t P x := by
  classical
  have hgood : IsGood ρ v t P (fun i => g * x i) ↔ IsGood ρ v t P x := by
    simp only [IsGood, vertexDet_mul_left, ne_eq, coe_mul_eq_iff]
  by_cases h : IsGood ρ v t P x
  swap
  · rw [faceFunction, faceFunction, if_neg h, if_neg (mt hgood.1 h)]
  rw [faceFunction, faceFunction, if_pos h, if_pos (hgood.2 h)]
  refine TriangleDecoration.faceValue_rescale (S := decoration ρ v k t P)
    (S' := decoration ρ v k t P) logArgPairing logArgPairing_self
    (f := fun c : G ⧸ P => g • c) (MulAction.injective g)
    (fun c => (decoration ρ v k t P).scalar (g * c.out)) (g := fun y => g * y)
    (fun y => rfl) (fun y => scalar_mul hd hk hP g y) _ _ _ ?_
  intro i hi j hj hne
  have hx : ∀ i ∈ [x 0, x 1, x 2], ∃ a, x a = i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro i (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  obtain ⟨a, rfl⟩ := hx i hi
  obtain ⟨b, rfl⟩ := hx j hj
  have h0 := vertexDet_out_ne_zero hP (h a b hne)
  rw [← vertexDet_mul_left g] at h0
  have e := edge_eq hd hk hP h0
  rw [vertexDet_mul_left] at e
  have eo : ∀ c : G ⧸ P, ((g * c.out : G) : G ⧸ P) = g • c := fun c => by
    conv_rhs => rw [← c.out_eq']
    rfl
  have hcls : ∀ z, (decoration ρ v k t P).cls z = (z : G ⧸ P) := fun _ => rfl
  simp only [TriangleDecoration.edge, hcls, eo] at e ⊢
  change _ = logArgDeriv (vertexDet ρ v (x a : G ⧸ P).out (x b : G ⧸ P).out) t - _ - _
  rw [← e]
  abel

include hP in
/-- A simplex with two vertices in one class has cross ratio `0` or `1`, so volume zero. -/
theorem eventually_idealVolume_eq_zero {w : Fin 4 → G} {i j : Fin 4} (hij : i ≠ j)
    (h : (w i : G ⧸ P) = w j) :
    (fun s => idealVolume fun a => (ρ s (w a)).1 *ᵥ v) =ᶠ[𝓝 t] fun _ => 0 := by
  filter_upwards [hP _ (QuotientGroup.eq.1 h)] with s hs
  set z : Fin 4 → Fin 2 → ℂ := fun a => (ρ s (w a)).1 *ᵥ v
  have hp : z j = eigenvalue ρ v k ((w i)⁻¹ * w j) s • z i := by
    simp only [z]
    rw [← mulVec_smul, ← hs, mulVec_mulVec, ← SpecialLinearGroup.coe_mul, ← map_mul,
      mul_inv_cancel_left]
  have z01 : crossRatio (z 0) (z 1) (z 2) (z 3) = 0 ∨ crossRatio (z 0) (z 1) (z 2) (z 3) = 1 := by
    rw [or_iff_not_imp_left]
    intro hne
    simp only [crossRatio, div_eq_zero_iff, mul_eq_zero, not_or] at hne ⊢
    rw [div_eq_one_iff_eq (mul_ne_zero hne.2.1 hne.2.2)]
    have hs' : vecDet (z i) (z j) = 0 := by
      simp only [hp, vecDet, Pi.smul_apply, smul_eq_mul]
      ring
    have plucker : vecDet (z 0) (z 1) * vecDet (z 2) (z 3) -
        vecDet (z 0) (z 2) * vecDet (z 1) (z 3) + vecDet (z 1) (z 2) * vecDet (z 0) (z 3) = 0 := by
      simp only [vecDet]
      ring
    have hs'' : vecDet (z j) (z i) = 0 := by
      simp only [vecDet] at hs' ⊢
      linear_combination -hs'
    fin_cases i <;> fin_cases j <;> simp_all
    all_goals linear_combination -plucker
  rcases z01 with e | e <;> simp [idealVolume, z, e, blochWigner, triangleValue, lobachevsky]

include hd hk hP in
/-- The derivative of one simplex is minus the alternating sum of the values of its faces. -/
theorem hasDerivAt_idealVolume {w : Fin 4 → G}
    (hw : ∀ i j, (w i : G ⧸ P) ≠ w j → vertexDet ρ v (w i) (w j) t ≠ 0) :
    HasDerivAt (fun s => idealVolume fun a => (ρ s (w a)).1 *ᵥ v)
      (-∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * faceFunction ρ v k t P (w ∘ i.succAbove)) t := by
  classical
  set S := decoration ρ v k t P
  have hgood : ∀ i : Fin 4, IsGood ρ v t P (w ∘ i.succAbove) := fun i a b => hw _ _
  have hsum : -∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * faceFunction ρ v k t P (w ∘ i.succAbove) =
      S.crossValue logArgPairing (w 0) (w 1) (w 2) (w 3) := by
    simp only [faceFunction, hgood, if_true, Fin.sum_univ_four]
    have := S.sum_faceValue logArgPairing logArgPairing_self (w 0) (w 1) (w 2) (w 3)
    rw [show S.crossValue logArgPairing (w 0) (w 1) (w 2) (w 3) = _ from
      (neg_eq_iff_eq_neg.2 this).symm]
    simp [Function.comp_apply, Fin.succAbove, S]
    ring
  rw [hsum]
  by_cases hdist : ∀ i j, i ≠ j → (w i : G ⧸ P) ≠ w j
  swap
  · push Not at hdist
    obtain ⟨i, j, hij, h⟩ := hdist
    rw [S.crossValue_eq_zero logArgPairing logArgPairing_self]
    · exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (eventually_idealVolume_eq_zero hP hij h)
    · fin_cases i <;> fin_cases j <;> simp_all
  have n : ∀ i j : Fin 4, i ≠ j → vertexDet ρ v (w i) (w j) t ≠ 0 :=
    fun i j h => hw i j (hdist i j h)
  have d : ∀ i j : Fin 4, DifferentiableAt ℝ (vertexDet ρ v (w i) (w j)) t :=
    fun i j => differentiableAt_vertexDet hd _ _
  have pair : ∀ i j : Fin 4, i ≠ j →
      S.pairing (w i) (w j) =
        logArgDeriv (vertexDet ρ v (w i) (w j)) t - S.scalar (w i) - S.scalar (w j) :=
      fun i j h => by
    rw [← edge_eq hd hk hP (n i j h), TriangleDecoration.edge]
    change _ = _ + S.pairing (w i) (w j) - _ - _
    abel
  set A := fun s => vertexDet ρ v (w 0) (w 2) s * vertexDet ρ v (w 1) (w 3) s with hA
  set B := fun s => vertexDet ρ v (w 1) (w 2) s * vertexDet ρ v (w 0) (w 3) s with hB
  set C := fun s => vertexDet ρ v (w 0) (w 1) s * vertexDet ρ v (w 2) (w 3) s with hC
  have dA : DifferentiableAt ℝ A t := (d 0 2).mul (d 1 3)
  have dB : DifferentiableAt ℝ B t := (d 1 2).mul (d 0 3)
  have dC : DifferentiableAt ℝ C t := (d 0 1).mul (d 2 3)
  have nA : A t ≠ 0 := mul_ne_zero (n 0 2 (by decide)) (n 1 3 (by decide))
  have nB : B t ≠ 0 := mul_ne_zero (n 1 2 (by decide)) (n 0 3 (by decide))
  have nC : C t ≠ 0 := mul_ne_zero (n 0 1 (by decide)) (n 2 3 (by decide))
  set z := fun s => A s / B s with hz
  have dz : DifferentiableAt ℝ z t := dA.fun_div dB nB
  have one_sub : (fun s => 1 - z s) =ᶠ[𝓝 t] fun s => -(C s / B s) := by
    filter_upwards [dB.continuousAt.eventually_ne nB] with s hs
    simp only [hz]
    rw [one_sub_div hs, ← neg_div]
    congr 1
    simp only [hA, hB, hC, vertexDet, vecDet]
    ring
  have z0 : z t ≠ 0 := div_ne_zero nA nB
  have z1 : z t ≠ 1 := fun e => (neg_ne_zero.2 (div_ne_zero nC nB))
    (by simpa [e] using one_sub.self_of_nhds.symm)
  have D := (hasFDerivAt_blochWigner z0 z1).comp_hasDerivAt t dz.hasDerivAt
  refine D.congr_deriv ?_
  have d1 : deriv (fun s => 1 - z s) t = -deriv z t := deriv_const_sub _
  rw [blochWignerDifferential_apply, ← d1]
  change logArgPairing (logArgDeriv z t) (logArgDeriv (fun s => 1 - z s) t) = _
  rw [logArgDeriv_congr one_sub, logArgDeriv_neg]
  simp only [hz]
  rw [
    logArgDeriv_div dC dB nC nB, logArgDeriv_div dA dB nA nB,
    TriangleDecoration.crossValue, pair 0 2 (by decide), pair 1 3 (by decide), pair 0 3 (by decide),
    pair 1 2 (by decide), pair 0 1 (by decide), pair 2 3 (by decide)]
  simp only [hA, hB, hC]
  rw [logArgDeriv_mul (d 0 2) (d 1 3) (n 0 2 (by decide)) (n 1 3 (by decide)),
    logArgDeriv_mul (d 1 2) (d 0 3) (n 1 2 (by decide)) (n 0 3 (by decide)),
    logArgDeriv_mul (d 0 1) (d 2 3) (n 0 1 (by decide)) (n 2 3 (by decide))]
  simp only [logArgPairing_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  ring

end PeripheralVariation

open PeripheralVariation

variable {G : Type*} [Group G] {m l : G} {c : (Fin 4 → G) →₀ ℤ} {N : ℕ}

/-- The variation of the volume on a peripheral chain, where the directions of the vertices of
different peripheral classes differ. -/
theorem hasDerivAt_chainVolume (hc : IsPeripheralChain m l c N) {ρ : ℝ → G →* SL(2, ℂ)}
    {v : Fin 2 → ℂ} (hv : v ≠ 0) {M L : ℝ → ℂ} {M' L' : ℂ} {t : ℝ}
    (hd : ∀ g i j, DifferentiableAt ℝ (fun s => (ρ s g).1 i j) t)
    (hM : ∀ᶠ s in 𝓝 t, (ρ s m).1 *ᵥ v = M s • v) (hL : ∀ᶠ s in 𝓝 t, (ρ s l).1 *ᵥ v = L s • v)
    (hM' : HasDerivAt M M' t) (hL' : HasDerivAt L L' t)
    (hsep : ∀ x ∈ c.support, ∀ i j, vecDet v ((ρ t ((x i)⁻¹ * x j)).1 *ᵥ v) = 0 →
      (x i)⁻¹ * x j ∈ Subgroup.closure {m, l}) :
    HasDerivAt (fun s => chainVolume c (ρ s) v) (N * peripheralForm (M t) (L t) M' L') t := by
  classical
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
  replace hk : v k ≠ 0 := hk
  set P := Subgroup.closure ({m, l} : Set G) with hPdef
  have hP : ∀ p ∈ P, ∀ᶠ s in 𝓝 t, (ρ s p).1 *ᵥ v = eigenvalue ρ v k p s • v := fun p hp => by
    induction hp using Subgroup.closure_induction with
    | mem p hp =>
      rcases hp with rfl | rfl
      · filter_upwards [hM] with s hs
        rwa [eigenvalue_eq hk hs]
      · filter_upwards [hL] with s hs
        rwa [eigenvalue_eq hk hs]
    | one => exact .of_forall fun s => by simp [eigenvalue, hk]
    | mul p q _ _ hp hq => filter_upwards [hp, hq] with s a b using (eigenvalue_mul hk a b).1
    | inv p _ hp =>
      filter_upwards [hp] with s a
      have e : (ρ s p⁻¹).1 *ᵥ v = (eigenvalue ρ v k p s)⁻¹ • v := by
        have h' := congrArg ((ρ s p⁻¹).1 *ᵥ ·) a
        simp only [mulVec_smul, mulVec_mulVec, ← SpecialLinearGroup.coe_mul, ← map_mul,
          inv_mul_cancel, map_one, SpecialLinearGroup.coe_one, one_mulVec] at h'
        rw [eq_inv_smul_iff₀ (eigenvalue_ne_zero hk a)]
        exact h'.symm
      rwa [eigenvalue_eq hk e]
  set f := faceFunction ρ v k t P
  have hterm : ∀ x ∈ c.support, HasDerivAt (fun s => idealVolume fun a => (ρ s (x a)).1 *ᵥ v)
      (-∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * f (x ∘ i.succAbove)) t := fun x hx => by
    refine hasDerivAt_idealVolume hd hk hP fun i j h e => h (QuotientGroup.eq.2 (hsep x hx i j ?_))
    rw [← e, ← vertexDet_mul_left (x i)⁻¹, vertexDet, inv_mul_cancel, map_one,
      SpecialLinearGroup.coe_one, one_mulVec]
  have hsum : HasDerivAt (fun s => chainVolume c (ρ s) v)
      (-(c.sum fun x n => (n : ℝ) * ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * f (x ∘ i.succAbove))) t := by
    simp only [chainVolume, Finsupp.sum, ← Finset.sum_neg_distrib]
    simp only [← mul_neg (c _ : ℝ)]
    exact HasDerivAt.fun_sum fun x hx => (hterm x hx).const_mul _
  refine hsum.congr_deriv ?_
  rw [hc f (faceFunction_mul_left hd hk hP)]
  have hm : m ∈ P := Subgroup.subset_closure (Set.mem_insert _ _)
  have hl : l ∈ P := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have em : logArgDeriv (eigenvalue ρ v k m) t = (Real.log ‖M t‖, (M' / M t).im) := by
    rw [logArgDeriv_congr (g := M) (hM.mono fun s hs => eigenvalue_eq hk hs), logArgDeriv,
      hM'.deriv]
  have el : logArgDeriv (eigenvalue ρ v k l) t = (Real.log ‖L t‖, (L' / L t).im) := by
    rw [logArgDeriv_congr (g := L) (hL.mono fun s hs => eigenvalue_eq hk hs), logArgDeriv,
      hL'.deriv]
  have value : ∀ a b : G, a ∈ P → b ∈ P → f ![1, a, a * b] =
      -logArgPairing (logArgDeriv (eigenvalue ρ v k a) t)
        (logArgDeriv (eigenvalue ρ v k b) t) := fun a b ha hb => by
    set S := decoration ρ v k t P
    have hone : ∀ p ∈ P, (p : G ⧸ P) = ((1 : G) : G ⧸ P) := fun p hp =>
      QuotientGroup.eq.2 (by simpa using inv_mem hp)
    have hall : ∀ i, ((![1, a, a * b] i : G) : G ⧸ P) = ((1 : G) : G ⧸ P) :=
      Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_two.2 ⟨hone a ha, hone _ (mul_mem ha hb)⟩⟩
    have hg : IsGood ρ v t P ![1, a, a * b] := fun i j h => absurd ((hall i).trans (hall j).symm) h
    have hs : ∀ p ∈ P, S.scalar p = S.scalar 1 + logArgDeriv (eigenvalue ρ v k p) t :=
        fun p hp => by
      simp only [S, decoration, hone p hp]
      rw [← logArgDeriv_eigenvalue_mul hd hk hP (out_inv_mul_mem 1) hp, mul_one]
    simp only [f, faceFunction, hg, if_true]
    change S.faceValue logArgPairing 1 a (a * b) = _
    rw [TriangleDecoration.faceValue, TriangleDecoration.edge, TriangleDecoration.edge,
      TriangleDecoration.edge, TriangleDecoration.correction, TriangleDecoration.correction,
      TriangleDecoration.correction, hs a ha, hs _ (mul_mem ha hb),
      logArgDeriv_eigenvalue_mul hd hk hP ha hb]
    simp only [show ∀ z, S.cls z = (z : G ⧸ P) from fun _ => rfl, hone a ha,
      hone _ (mul_mem ha hb), if_true, S.pairing_self, logArgPairing_apply, Prod.fst_add,
      Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
    ring
  rw [value m l hm hl, value l m hl hm, em, el, peripheralForm]
  simp only [logArgPairing_apply]
  ring

end Canon

end
