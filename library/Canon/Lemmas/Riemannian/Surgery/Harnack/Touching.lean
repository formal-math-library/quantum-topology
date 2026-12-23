/-
The Harnack tensor at a first point where it stops being positive.
-/
import Canon.Lemmas.Riemannian.Geometrisation.TraceFree
import Canon.Lemmas.Riemannian.Surgery.Harnack.Components

/-!
# The Harnack tensor at a touching point

* `TensorCalc.IsNonnegOperator.quadPair_eq_zero`: a null matrix of a nonnegative operator is in
  its kernel.
* `Riemannian.Coord.FlowData.heat_le_of_touching`: if `S + μ (k ∧ k)` is nonnegative until a time
  and has a null matrix then, `μ` satisfies a differential inequality there.
-/

open scoped ContDiff Topology
open Set Function TensorCalc Finset Filter

namespace TensorCalc

variable {κ : Type*} [Fintype κ]

theorem quadForm_sum {σ : Type*} [Fintype σ] (T : σ → κ → κ → κ → κ → ℝ) (U : κ → κ → ℝ) :
    quadForm (fun b c p q => ∑ x, T x b c p q) U = ∑ x, quadForm (T x) U := by
  simp only [quadForm, sum_mul]
  exact ((sum_congr rfl fun b _ => (sum_congr rfl fun c _ => (sum_congr rfl fun p _ =>
    sum_comm).trans sum_comm).trans sum_comm).trans sum_comm)

theorem quadPair_self (T : κ → κ → κ → κ → ℝ) (U : κ → κ → ℝ) :
    quadPair T U U = quadForm T U := rfl

/-- A null matrix of a nonnegative operator is in its kernel, on both sides. -/
theorem IsNonnegOperator.quadPair_eq_zero [DecidableEq κ] {T : κ → κ → κ → κ → ℝ}
    (hT : IsNonnegOperator T) {U : κ → κ → ℝ} (h : quadForm T U = 0) (V : κ → κ → ℝ) :
    quadPair T U V = 0 ∧ quadPair T V U = 0 := by
  obtain ⟨φ, hφ, hT₁⟩ := hT.exists_gram
  let X : κ × κ → (κ → κ → ℝ) → ℝ := fun r W => ∑ b, ∑ c, φ r b c * W b c
  have e : ∀ W W' : κ → κ → ℝ, quadPair T W W' = ∑ r, X r W * ∑ p, ∑ q, φ r q p * W' q p := by
    intro W W'
    calc quadPair T W W'
        = ∑ x : κ × κ, ∑ y : κ × κ, ∑ r, φ r x.1 x.2 * W x.1 x.2 * (φ r y.2 y.1 * W' y.2 y.1) := by
          simp only [quadPair, Fintype.sum_prod_type, hT₁, sum_mul]
          exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun p _ =>
            sum_congr rfl fun q _ => sum_congr rfl fun r _ => sum_congr rfl fun r' _ => by ring
      _ = ∑ r, (∑ x : κ × κ, φ r x.1 x.2 * W x.1 x.2) *
            ∑ y : κ × κ, φ r y.2 y.1 * W' y.2 y.1 := by
          simp only [sum_mul_sum]
          exact (sum_congr rfl fun x _ => sum_comm).trans sum_comm
      _ = _ := by simp only [X, Fintype.sum_prod_type]
  have hX : ∀ r, ∑ p, ∑ q, φ r q p * U q p = X r U := fun r => sum_comm
  rw [← quadPair_self, e] at h
  simp only [hX] at h
  have h0 : ∀ r, X r U = 0 := fun r => by
    have := (sum_eq_zero_iff_of_nonneg fun r _ => mul_self_nonneg (X r U)).1 h r (mem_univ r)
    exact mul_self_eq_zero.1 this
  exact ⟨by simp [e, h0], by simp [e, hX, h0]⟩

theorem quadPair_zero_left (T : κ → κ → κ → κ → ℝ) (V : κ → κ → ℝ) :
    quadPair T (fun _ _ => 0) V = 0 ∧ quadPair T V (fun _ _ => 0) = 0 := by
  simp [quadPair]

/-- A matrix is zero if its form for a nondegenerate Gram matrix vanishes. -/
theorem eq_zero_of_pairForm_eq_zero {k kinv : κ → κ → ℝ} (hk : IsGram k) [DecidableEq κ]
    (hinv : ∀ a c, ∑ b, kinv a b * k b c = if a = c then 1 else 0) {U : κ → κ → ℝ}
    (h : pairForm k k U = 0) : ∀ b c, U b c = 0 := by
  obtain ⟨B, hB⟩ := id hk
  have e : ∀ r s, ∑ b, ∑ c, B r b * B s c * U b c = 0 := by
    have h' : pairForm k k U = ∑ r, ∑ s, (∑ b, ∑ c, B r b * B s c * U b c) ^ 2 := by
      calc pairForm k k U = ∑ x : κ × κ, ∑ y : κ × κ, ∑ z : κ × κ,
            (B z.1 x.1 * B z.2 x.2 * U x.1 x.2) * (B z.1 y.1 * B z.2 y.2 * U y.1 y.2) := by
            simp only [pairForm, Fintype.sum_prod_type, hB, mul_sum, sum_mul]
            exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun p _ =>
              sum_congr rfl fun q _ => sum_comm.trans
                (sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring)
        _ = ∑ z : κ × κ, (∑ x : κ × κ, B z.1 x.1 * B z.2 x.2 * U x.1 x.2) ^ 2 := by
            simp only [sq, sum_mul_sum]
            exact (sum_congr rfl fun x _ => sum_comm).trans sum_comm
        _ = _ := by simp only [Fintype.sum_prod_type]
    rw [h'] at h
    intro r s
    have h1 := (sum_eq_zero_iff_of_nonneg fun r _ => sum_nonneg fun s _ => sq_nonneg _).1 h r
      (mem_univ r)
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg _).1 h1 s (mem_univ s))
  have e2 : ∀ b' c', ∑ b, ∑ c, k b' b * k c' c * U b c = 0 := fun b' c' => by
    calc _ = ∑ x : κ × κ, ∑ z : κ × κ,
          B z.1 b' * B z.2 c' * (B z.1 x.1 * B z.2 x.2 * U x.1 x.2) := by
          simp only [Fintype.sum_prod_type, hB, mul_sum, sum_mul]
          exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_comm.trans
            (sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring)
      _ = ∑ z : κ × κ, B z.1 b' * B z.2 c' *
            ∑ x : κ × κ, B z.1 x.1 * B z.2 x.2 * U x.1 x.2 := by
          simp only [mul_sum]
          exact sum_comm
      _ = 0 := by simp [Fintype.sum_prod_type, e]
  intro a c
  calc U a c = ∑ x : κ × κ, (if a = x.1 then 1 else 0) * (if c = x.2 then 1 else 0) * U x.1 x.2 := by
        simp [Fintype.sum_prod_type]
    _ = ∑ x : κ × κ, ∑ y : κ × κ, kinv a y.1 * kinv c y.2 * (k y.1 x.1 * k y.2 x.2 * U x.1 x.2) := by
        simp only [← hinv, Fintype.sum_prod_type, mul_sum, sum_mul]
        exact sum_congr rfl fun b _ => sum_congr rfl fun c' _ => sum_comm.trans
          (sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring)
    _ = ∑ y : κ × κ, kinv a y.1 * kinv c y.2 *
          ∑ x : κ × κ, k y.1 x.1 * k y.2 x.2 * U x.1 x.2 := by
        simp only [mul_sum]
        exact sum_comm
    _ = 0 := by simp [Fintype.sum_prod_type, e2]

theorem pairForm_sum {σ : Type*} [Fintype σ] (k : σ → κ → κ → ℝ) (k' U : κ → κ → ℝ) :
    pairForm (fun b c => ∑ x, k x b c) k' U = ∑ x, pairForm (k x) k' U := by
  simp only [pairForm, sum_mul]
  exact ((sum_congr rfl fun b _ => (sum_congr rfl fun c _ => (sum_congr rfl fun p _ =>
    sum_comm).trans sum_comm).trans sum_comm).trans sum_comm)

theorem pairForm_smul (r : ℝ) (k k' U : κ → κ → ℝ) :
    pairForm (fun b c => r * k b c) k' U = r * pairForm k k' U := by
  simp only [pairForm, mul_sum, mul_assoc]

theorem pairForm_add (k₁ k₂ k' U : κ → κ → ℝ) :
    pairForm (fun b c => k₁ b c + k₂ b c) k' U = pairForm k₁ k' U + pairForm k₂ k' U := by
  simp only [pairForm, add_mul, sum_add_distrib]

/-- The inequality of Cauchy and Schwarz for a Gram matrix. -/
theorem IsGram.sq_le {G : κ → κ → ℝ} (hG : IsGram G) (x y : κ → ℝ) :
    (∑ a, ∑ b, G a b * (x a * y b)) ^ 2 ≤
      (∑ a, ∑ b, G a b * (x a * x b)) * ∑ a, ∑ b, G a b * (y a * y b) := by
  obtain ⟨B, hB⟩ := hG
  have e : ∀ u v : κ → ℝ, ∑ a, ∑ b, G a b * (u a * v b) =
      ∑ r, (∑ a, B r a * u a) * ∑ b, B r b * v b := fun u v => by
    simp only [hB, mul_sum, sum_mul]
    exact ((sum_congr rfl fun a _ => sum_comm).trans sum_comm).trans
      (sum_congr rfl fun r _ => sum_comm.trans
        (sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring))
  simp only [e]
  refine (sum_mul_sq_le_sq_mul_sq univ _ _).trans_eq ?_
  simp only [sq]

/-- A contraction by a Gram matrix, in its frame. -/
theorem IsGram.exists_frame {G : κ → κ → ℝ} (hG : IsGram G) :
    ∃ B : κ → κ → ℝ, ∀ Φ : κ → κ → ℝ,
      ∑ a, ∑ b, G a b * Φ a b = ∑ r, ∑ a, B r a * ∑ b, B r b * Φ a b := by
  obtain ⟨B, hB⟩ := hG
  refine ⟨B, fun Φ => ?_⟩
  simp only [hB, mul_sum, sum_mul, mul_assoc]
  exact ((sum_congr rfl fun a _ => sum_comm).trans sum_comm)

theorem IsGram.form_nonneg {G : κ → κ → ℝ} (hG : IsGram G) (x : κ → ℝ) :
    0 ≤ ∑ a, ∑ b, G a b * (x a * x b) := by
  obtain ⟨B, hB⟩ := hG.exists_frame
  rw [hB]
  refine sum_nonneg fun r _ => ?_
  refine le_of_le_of_eq (mul_self_nonneg (∑ a, B r a * x a)) ?_
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun b _ => by ring

/-- The norm of a two-tensor with respect to a Gram matrix in both slots. -/
theorem IsGram.norm_nonneg {G : κ → κ → ℝ} (hG : IsGram G) (N : κ → κ → ℝ) :
    0 ≤ ∑ a, ∑ b, G a b * ∑ p, ∑ q, G p q * (N a p * N b q) := by
  obtain ⟨B, hB⟩ := hG.exists_frame
  rw [hB]
  refine sum_nonneg fun r _ => ?_
  have e : ∑ a, B r a * ∑ b, B r b * ∑ p, ∑ q, G p q * (N a p * N b q) =
      ∑ p, ∑ q, G p q * ((∑ a, B r a * N a p) * ∑ b, B r b * N b q) := by
    simp only [mul_sum, sum_mul]
    refine (((sum_congr rfl fun a _ => sum_comm).trans sum_comm).trans
      (sum_congr rfl fun p _ => ?_))
    refine (((sum_congr rfl fun a _ => sum_comm).trans sum_comm).trans
      (sum_congr rfl fun q _ => ?_))
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring
  rw [e]
  exact hG.form_nonneg _

/-- The inequality of Cauchy and Schwarz for a covector, a two-tensor and a vector. -/
theorem IsGram.sq_le_norm [DecidableEq κ] {G g : κ → κ → ℝ} (hG : IsGram G)
    (hinv : ∀ a c, ∑ b, g a b * G b c = if a = c then 1 else 0) (hgs : ∀ a b, g a b = g b a)
    (N : κ → κ → ℝ) (ξ u : κ → ℝ) :
    (∑ a, ∑ b, G a b * (ξ a * ∑ i, N b i * u i)) ^ 2 ≤
      (∑ a, ∑ b, G a b * (ξ a * ξ b)) * (∑ a, ∑ b, G a b * ∑ p, ∑ q, G p q * (N a p * N b q)) *
        ∑ a, ∑ b, g a b * (u a * u b) := by
  refine (hG.sq_le ξ fun b => ∑ i, N b i * u i).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hG.form_nonneg ξ)
  let w : κ → ℝ := fun l => ∑ i, g l i * u i
  have hu : ∀ a, ∑ l, G l a * w l = u a := fun a => by
    calc _ = ∑ i, u i * ∑ l, g i l * G l a := by
          simp only [w, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by rw [hgs l i]; ring
      _ = u a := by simp [hinv]
  have hw : ∑ a, ∑ b, G a b * (w a * w b) = ∑ a, ∑ b, g a b * (u a * u b) := by
    calc _ = ∑ b, (∑ a, G a b * w a) * w b := by
          rw [sum_comm]
          simp only [sum_mul, mul_assoc]
      _ = _ := by
          refine sum_congr rfl fun b _ => ?_
          rw [hu b]
          simp only [w, mul_sum]
          exact sum_congr rfl fun a _ => by ring
  obtain ⟨B, hB⟩ := hG.exists_frame
  rw [hB, hB fun a b => ∑ p, ∑ q, G p q * (N a p * N b q), sum_mul]
  refine sum_le_sum fun r _ => ?_
  let ν : κ → ℝ := fun q => ∑ a, B r a * N a q
  have e1 : ∑ a, B r a * ∑ b, B r b * ((∑ i, N a i * u i) * ∑ i, N b i * u i) =
      (∑ q, ∑ l, G q l * (w q * ν l)) ^ 2 := by
    have h : ∑ q, ∑ l, G q l * (w q * ν l) = ∑ a, B r a * ∑ i, N a i * u i := by
      calc _ = ∑ l, ν l * ∑ q, G q l * w q := by
            rw [sum_comm]
            simp only [mul_sum]
            exact sum_congr rfl fun q _ => sum_congr rfl fun l _ => by ring
        _ = _ := by
            simp only [hu, ν, sum_mul, mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring
    rw [h, sq]
    have hin : ∀ a, ∑ b, B r b * ((∑ i, N a i * u i) * ∑ i, N b i * u i) =
        (∑ i, N a i * u i) * ∑ b, B r b * ∑ i, N b i * u i := fun a => by
      rw [mul_sum]
      exact sum_congr rfl fun b _ => by ring
    simp only [hin]
    rw [sum_mul]
    exact sum_congr rfl fun a _ => by ring
  have e2 : ∑ a, B r a * ∑ b, B r b * ∑ p, ∑ q, G p q * (N a p * N b q) =
      ∑ p, ∑ q, G p q * (ν p * ν q) := by
    simp only [ν, mul_sum, sum_mul]
    refine (((sum_congr rfl fun a _ => sum_comm).trans sum_comm).trans
      (sum_congr rfl fun p _ => ?_))
    refine (((sum_congr rfl fun a _ => sum_comm).trans sum_comm).trans
      (sum_congr rfl fun q _ => ?_))
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring
  rw [e1, e2, ← hw, mul_comm]
  exact hG.sq_le w ν

section Space

variable {ι : Type*} [Fintype ι]

omit [Fintype κ] in
/-- A Gram matrix of space and a nonnegative number for time make a Gram matrix of space-time. -/
theorem isGram_option {G : ι → ι → ℝ} (hG : IsGram G) {c : ℝ} (hc : 0 ≤ c)
    {M : Option ι → Option ι → ℝ} (hss : ∀ a b, M (some a) (some b) = G a b)
    (hnn : M none none = c) (hns : ∀ a, M none (some a) = 0) (hsn : ∀ a, M (some a) none = 0) :
    IsGram M := by
  obtain ⟨B, hB⟩ := hG
  let B' : Option ι → Option ι → ℝ := fun r a => match r, a with
    | none, none => √c
    | some r, some a => B r a
    | _, _ => 0
  refine ⟨B', ?_⟩
  rintro (_ | a) (_ | b) <;>
    simp [B', Fintype.sum_option, hss, hnn, hns, hsn, hB, Real.mul_self_sqrt hc]

omit [Fintype κ] in
/-- The form of two symmetrisations with the vector of time is nonpositive. -/
theorem pairForm_symTime_nonpos (ν : ι → ℝ) {U : Option ι → Option ι → ℝ}
    (hU : ∀ b c, U b c = -U c b) :
    pairForm (LeviCivita.symTime ν) (LeviCivita.symTime ν) U ≤ 0 := by
  have h0 : U none none = 0 := by linarith [hU none none]
  have e : pairForm (LeviCivita.symTime ν) (LeviCivita.symTime ν) U =
      -2 * (∑ i, ν i * U none (some i)) ^ 2 := by
    simp only [pairForm, Fintype.sum_option, LeviCivita.symTime, h0, zero_mul, mul_zero,
      sum_const_zero, zero_add, add_zero, hU (some _) none, mul_neg, neg_mul, sum_neg_distrib,
      sum_add_distrib]
    have h : ∀ i j : ι, ν i * ν j * U none (some i) * U none (some j) =
        ν i * U none (some i) * (ν j * U none (some j)) := fun i j => by ring
    have h' : ∀ i j : ι, ν i * ν j * U none (some j) * U none (some i) =
        ν i * U none (some i) * (ν j * U none (some j)) := fun i j => by ring
    simp only [h, h', ← mul_sum, ← sum_mul]
    ring
  rw [e]
  nlinarith [sq_nonneg (∑ i, ν i * U none (some i))]

omit [Fintype κ] in
/-- The form of a symmetrisation with the vector of time against the form of space-time. -/
theorem pairForm_symTime_add_nonneg [DecidableEq ι] {g : ι → ι → ℝ} (hg : IsGram g)
    {k : Option ι → Option ι → ℝ} (hss : ∀ a b, k (some a) (some b) = g a b)
    (hnn : k none none = 1) (hns : ∀ a, k none (some a) = 0) (hsn : ∀ a, k (some a) none = 0)
    {ν : ι → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hν : ∀ u : ι → ℝ, (∑ i, ν i * u i) ^ 2 ≤ s ^ 2 * ∑ a, ∑ b, g a b * (u a * u b))
    {U : Option ι → Option ι → ℝ} (r : ℝ) (hr : r ^ 2 = 1) :
    0 ≤ r * pairForm (LeviCivita.symTime ν) k U + s * pairForm k k U := by
  let Y : Option ι → Option ι → ℝ := fun b c => r * LeviCivita.symTime ν b c + s * k b c
  have hk : IsGram k := isGram_option hg zero_le_one hss hnn hns hsn
  have hY : IsGram Y := by
    refine isGram_of_posSemidef (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_)
    · refine Matrix.ext fun b c => ?_
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, Y, hk.symm c b]
      rcases b with _ | b <;> rcases c with _ | c <;> rfl
    · have e : star x ⬝ᵥ (Matrix.of Y).mulVec x = 2 * r * (x none * ∑ i, ν i * x (some i)) +
          s * (x none ^ 2 + ∑ a, ∑ b, g a b * (x (some a) * x (some b))) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Y,
          Fintype.sum_option, LeviCivita.symTime, hss, hnn, hns, hsn, mul_zero, zero_add, add_zero,
          mul_one, mul_add, sum_add_distrib, mul_sum, mul_assoc]
        have h : ∀ i, x (some i) * (r * (ν i * x none)) = r * (x none * (ν i * x (some i))) :=
          fun i => by ring
        simp only [h]
        ring_nf
        simp only [sum_mul, sq]
        ring_nf
      rw [e]
      set A := x none
      set B := ∑ i, ν i * x (some i)
      set Q := ∑ a, ∑ b, g a b * (x (some a) * x (some b))
      have hB : B ^ 2 ≤ s ^ 2 * Q := hν fun i => x (some i)
      rcases hs.eq_or_lt with h | h
      · have : B = 0 := by
          rw [← h] at hB
          nlinarith [sq_nonneg B]
        rw [this, ← h]
        simp
      · refine nonneg_of_mul_nonneg_right ?_ h
        nlinarith [sq_nonneg (s * A + r * B)]
  have h := pairForm_nonneg (U := U) hY hk
  rwa [pairForm_add, pairForm_smul, pairForm_smul] at h

end Space

end TensorCalc

namespace TensorCalc.LeviCivita

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℝ A]
  {C : LeviCivita ι A} {D : Derivation ℝ A A} {τ : A}

/-- The Laplacian of a tensor plus a multiple of another. -/
theorem lapQuad_add_mul (μ : A) (S T : Option ι → Option ι → Option ι → Option ι → A)
    (b c p q : Option ι) :
    C.lapQuad D τ (fun b c p q => S b c p q + μ * T b c p q) b c p q =
      C.lapQuad D τ S b c p q + μ * C.lapQuad D τ T b c p q + C.lapFun μ * T b c p q +
        2 * ∑ a, ∑ a', C.G a a' * (C.d a μ *
          derivQuad (C.d a') (C.spaceTimeΓ τ (some a')) T b c p q) := by
  have hswap : ∑ a, ∑ a', C.G a a' * (C.d a' μ *
        derivQuad (C.d a) (C.spaceTimeΓ τ (some a)) T b c p q) =
      ∑ a, ∑ a', C.G a a' * (C.d a μ *
        derivQuad (C.d a') (C.spaceTimeΓ τ (some a')) T b c p q) := by
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun a' _ => by rw [C.G_symm]
  rw [two_mul]
  conv_rhs => arg 2; arg 1; rw [← hswap]
  simp only [lapQuad, lapFun, sum_mul, mul_sum]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
  simp only [Fintype.sum_option, spaceTimeD, spaceTimeΓ, zero_mul, zero_add, derivQuad_add,
    derivQuad_mul, mul_add, sum_add_distrib, mul_left_comm (C.Γ _ _ _) μ, ← mul_sum]
  simp only [← mul_assoc (C.Γ _ _ _), ← sum_mul]
  ring

end TensorCalc.LeviCivita

namespace Riemannian

namespace Coord

namespace FlowData

variable {n : ℕ} {α : FlowData n}

/-- A matrix on space-time, extended as an affine function of space. -/
theorem exists_affine_extension (p : α.dom) (U : Option (Fin n) → Option (Fin n) → ℝ)
    (hU : ∀ b c, U b c = -U c b) :
    ∃ (W : Option (Fin n) → Option (Fin n) → smoothAlgebra α.dom)
      (V : Space n → Option (Fin n) → Option (Fin n) → ℝ),
      (∀ q b c, evalAt q (W b c) = V q.1.2 b c) ∧ (∀ z b c, V z b c = -V z c b) ∧
      V p.1.2 = U ∧ ∀ (a : Fin n) b c, evalAt p (derivMat (α.leviCivita.d a)
        (α.leviCivita.spaceTimeΓ α.time (some a)) W b c) = 0 := by
  let θ : Fin n → Option (Fin n) → Option (Fin n) → ℝ := fun a m b =>
    evalAt p (α.leviCivita.spaceTimeΓ α.time (some a) m b)
  let L : Fin n → Option (Fin n) → Option (Fin n) → ℝ := fun a b c =>
    -(∑ m, θ a m b * U m c + ∑ m, θ a m c * U b m)
  let V : Space n → Option (Fin n) → Option (Fin n) → ℝ := fun z b c =>
    U b c + ∑ a, L a b c * (z a - p.1.2 a)
  have hs : ∀ b c, ContDiff ℝ ∞ fun q : ℝ × Space n => V q.2 b c := fun b c =>
    contDiff_const.add (ContDiff.sum fun a _ => contDiff_const.mul
      (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) a).contDiff.comp contDiff_snd).sub
        contDiff_const))
  refine ⟨fun b c => smoothFun (fun q => V q.2 b c) (hs b c).contDiffOn, V,
    fun q b c => rfl, fun z b c => ?_, ?_, fun a b c => ?_⟩
  · have hL : ∀ a, L a c b = -L a b c := fun a => by
      simp only [L, hU c, hU _ b, mul_neg, sum_neg_distrib]
      ring
    simp only [V, hU c b, hL, neg_mul, sum_neg_distrib]
    ring
  · funext b c
    simp [V]
  · have hp : pd a (fun z => V z b c) p.1.2 = L a b c := by
      have h : HasFDerivAt (fun z => V z b c)
          (∑ i, L i b c • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i) p.1.2 :=
        (HasFDerivAt.fun_sum fun i _ => (((PiLp.proj (𝕜 := ℝ) 2
          (fun _ : Fin n => ℝ) i).hasFDerivAt).sub_const (p.1.2 i)).const_mul (L i b c)).const_add
          (U b c)
      rw [pd, h.fderiv]
      simp [vec]
    have hv : ∀ m m', evalAt p (smoothFun (fun q => V q.2 m m') (hs m m').contDiffOn :
        smoothAlgebra α.dom) = U m m' := fun m m' => by
      show V p.1.2 m m' = _
      simp [V]
    simp only [derivMat, map_add, map_sum, map_mul, hv]
    rw [evalAt_d (F := fun _ z => V z b c) (fun q => rfl), hp]
    simp only [L, θ]
    ring

theorem evalAt_wedge (p : α.dom) (k k' : Option (Fin n) → Option (Fin n) → smoothAlgebra α.dom)
    (b c r s : Option (Fin n)) :
    evalAt p (wedge k k' b c r s) =
      wedge (fun i j => evalAt p (k i j)) (fun i j => evalAt p (k' i j)) b c r s := by
  simp only [wedge, map_sub, map_mul]

theorem evalAt_quadPair (p : α.dom)
    (T : Option (Fin n) → Option (Fin n) → Option (Fin n) → Option (Fin n) → smoothAlgebra α.dom)
    (W W' : Option (Fin n) → Option (Fin n) → smoothAlgebra α.dom) :
    evalAt p (quadPair T W W') = quadPair (fun b c r s => evalAt p (T b c r s))
      (fun i j => evalAt p (W i j)) (fun i j => evalAt p (W' i j)) := by
  simp only [quadPair, map_sum, map_mul]

/-- **The heat operator at a touching point**: along a null matrix of a tensor that is nonnegative
until a time it is at most zero. -/
theorem heat_quadForm_nonpos {p : α.dom} {a : ℝ} (ha : a < p.1.1) (hsub : Ioc a p.1.1 ⊆ α.I)
    {T : Option (Fin n) → Option (Fin n) → Option (Fin n) → Option (Fin n) → smoothAlgebra α.dom}
    {F : ℝ → Space n → Option (Fin n) → Option (Fin n) → Option (Fin n) → Option (Fin n) → ℝ}
    (hF : ∀ q b c r s, evalAt q (T b c r s) = F q.1.1 q.1.2 b c r s)
    (hpos : ∀ᶠ z in 𝓝 p.1.2, IsNonnegOperator (F p.1.1 z))
    (hbefore : ∀ s ∈ Ioo a p.1.1, IsNonnegOperator (F s p.1.2))
    {U : Option (Fin n) → Option (Fin n) → ℝ} (hU : ∀ b c, U b c = -U c b)
    (h0 : quadForm (F p.1.1 p.1.2) U = 0) :
    quadForm (fun b c r s => evalAt p (derivQuad α.timeDeriv
      (α.leviCivita.timeGauge α.time) T b c r s -
        α.leviCivita.lapQuad α.timeDeriv α.time T b c r s)) U ≤ 0 := by
  set C := α.leviCivita
  obtain ⟨W, V, hW, hV, hV0, hW'⟩ := exists_affine_extension p U hU
  have hk := fun X => hpos.self_of_nhds.quadPair_eq_zero h0 X
  have hTp : (fun b c r s => evalAt p (T b c r s)) = F p.1.1 p.1.2 := by
    funext b c r s
    exact hF p b c r s
  have hWp : (fun i j => evalAt p (W i j)) = U := by
    funext i j
    rw [hW, hV0]
  let f : smoothAlgebra α.dom := quadPair T W W
  let Φ : ℝ → Space n → ℝ := fun t z => quadForm (F t z) (V z)
  have hf : ∀ q : α.dom, evalAt q f = Φ q.1.1 q.1.2 := fun q => by
    show evalAt q (quadPair T W W) = quadPair (F q.1.1 q.1.2) (V q.1.2) (V q.1.2)
    rw [evalAt_quadPair]
    simp only [hF, hW]
  have hΦ0 : Φ p.1.1 p.1.2 = 0 := by
    show quadForm _ (V p.1.2) = 0
    rw [hV0, h0]
  have htime : evalAt p (α.timeDeriv f) ≤ 0 := by
    have hd := (hasDerivWithinAt_evalAt hf p).mono hsub
    by_contra hlt
    push Not at hlt
    have hd' : HasDerivWithinAt (fun s => Φ s p.1.2) (evalAt p (α.timeDeriv f))
        (Ioo a p.1.1) p.1.1 := hd.mono Ioo_subset_Ioc_self
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hd'
    have : NeBot (𝓝[Ioo a p.1.1] p.1.1) := by
      rw [nhdsWithin_Ioo_eq_nhdsLT ha]
      infer_instance
    obtain ⟨s, hs, hsa⟩ := ((hd'.eventually_const_lt hlt).and self_mem_nhdsWithin).exists
    rw [slope_def_field, hΦ0, sub_zero] at hs
    have := (hbefore s hsa).nonneg (V p.1.2) (hV p.1.2)
    rcases div_pos_iff.mp hs with h | h
    · linarith [h.2, hsa.2]
    · linarith [h.1, show Φ s p.1.2 = quadForm (F s p.1.2) (V p.1.2) from rfl]
  have hspace : 0 ≤ evalAt p (C.lapFun f) := by
    rw [evalAt_lapFun hf]
    refine lap_nonneg_of_isLocalMin (α.isFlowOn.isMetricOn p.1.1) p.2.2 ?_ ?_
    · exact ((contDiffOn_slice (contDiffOn_extendZero f |>.congr fun q hq => by
        rw [extendZero_of_mem _ hq]
        exact (hf ⟨q, hq⟩).symm) p.2.1).contDiffAt (α.family.isOpen.mem_nhds p.2.2)).of_le
          (WithTop.coe_le_coe.2 le_top)
    · filter_upwards [hpos] with z hz
      rw [hΦ0]
      exact hz.nonneg (V z) (hV z)
  have hdiff : ∀ (E : Derivation ℝ (smoothAlgebra α.dom) (smoothAlgebra α.dom)) θ,
      evalAt p (E f) = quadForm (fun b c r s => evalAt p (derivQuad E θ T b c r s)) U := by
    intro E θ
    rw [derivation_quadPair E θ, map_add, map_add, evalAt_quadPair, evalAt_quadPair,
      evalAt_quadPair, hTp, hWp, (hk _).1, (hk _).2, add_zero, add_zero]
    rfl
  have e1 : evalAt p (α.timeDeriv f) = quadForm (fun b c r s => evalAt p
      (derivQuad α.timeDeriv (C.timeGauge α.time) T b c r s)) U := hdiff _ _
  let Θ : Fin n → Option (Fin n) → Option (Fin n) → smoothAlgebra α.dom := fun i =>
    C.spaceTimeΓ α.time (some i)
  have hz : ∀ i, (fun b c => evalAt p (derivMat (C.d i) (Θ i) W b c)) = fun _ _ => 0 := fun i =>
    funext fun b => funext fun c => hW' i b c
  have e2 : ∀ i j, evalAt p (C.d i (C.d j f)) = quadForm (fun b c r s => evalAt p
      (derivQuad (C.d i) (Θ i) (fun b c r s => derivQuad (C.d j) (Θ j) T b c r s) b c r s)) U := by
    intro i j
    rw [derivation_quadPair (C.d j) (Θ j)]
    simp only [map_add, derivation_quadPair (C.d i) (Θ i), evalAt_quadPair, hTp, hWp, hz, (hk _).1, (hk _).2,
      (quadPair_zero_left _ _).1, (quadPair_zero_left _ _).2, add_zero]
    rfl
  have e3 : evalAt p (C.lapFun f) = quadForm (fun b c r s => evalAt p
      (C.lapQuad α.timeDeriv α.time T b c r s)) U := by
    have e : ∀ b c r s, evalAt p (C.lapQuad α.timeDeriv α.time T b c r s) = ∑ i, ∑ j,
        evalAt p (C.G i j) * (evalAt p (derivQuad (C.d i) (Θ i)
          (fun b c r s => derivQuad (C.d j) (Θ j) T b c r s) b c r s) -
          ∑ l, evalAt p (C.Γ i j l) * evalAt p (derivQuad (C.d l) (Θ l) T b c r s)) := by
      intro b c r s
      simp only [LeviCivita.lapQuad, Fintype.sum_option, LeviCivita.spaceTimeD,
        LeviCivita.spaceTimeΓ, Θ, zero_mul, zero_add, map_sum, map_mul, map_sub]
    simp only [LeviCivita.lapFun, map_sum, map_mul, map_sub, e2]
    rw [show (fun b c r s => evalAt p (C.lapQuad α.timeDeriv α.time T b c r s)) = _ from
      funext fun b => funext fun c => funext fun r => funext fun s => e b c r s]
    have e4 : ∀ l, evalAt p (C.d l f) = quadForm (fun b c r s => evalAt p
        (derivQuad (C.d l) (Θ l) T b c r s)) U := fun l => hdiff _ _
    simp only [e4, sub_eq_add_neg, quadForm_sum, quadForm_smul, quadForm_add, quadForm_neg]
  rw [show (fun b c r s => evalAt p (derivQuad α.timeDeriv (C.timeGauge α.time) T b c r s -
        C.lapQuad α.timeDeriv α.time T b c r s)) = fun b c r s =>
      evalAt p (derivQuad α.timeDeriv (C.timeGauge α.time) T b c r s) +
        -1 * evalAt p (C.lapQuad α.timeDeriv α.time T b c r s) from
      funext fun b => funext fun c => funext fun r => funext fun s => by rw [map_sub]; ring,
    quadForm_add, quadForm_smul, ← e1, ← e3]
  linarith

/-- The square of the norm of the derivative of the vector of time. -/
noncomputable def _root_.Riemannian.Coord.shearNormSq
    (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (t : ℝ) (y : Space n) : ℝ :=
  t ^ 2 * tensorInner g (ric g) (ric g) y + t * scal g y + n / 4

theorem evalAt_shearSq (p : α.dom) :
    evalAt p (α.leviCivita.shearSq α.time) = shearNormSq (α.G p.1.1) p.1.1 p.1.2 := by
  set C := α.leviCivita
  have e1 : ∀ a a', ∑ q, ∑ l, C.G q l * (C.timeShear α.time a q * C.g a' l) =
      C.timeShear α.time a a' := fun a a' => by
    calc _ = ∑ q, C.timeShear α.time a q * ∑ l, C.G q l * C.g l a' := by
          simp only [mul_sum]
          exact sum_congr rfl fun q _ => sum_congr rfl fun l _ => by rw [C.g_symm a' l]; ring
      _ = _ := by simp [C.G_mul_g]
  have e2 : ∀ a a', ∑ q, ∑ l, C.G q l * (C.timeShear α.time a q * C.ric a' l) =
      α.time * ∑ l, C.ricUp a l * C.ric a' l + algebraMap ℝ _ (1 / 2) * C.ric a' a := fun a a' => by
    have h1 : ∑ q, ∑ l, C.G q l * (C.g a q * C.ric a' l) = C.ric a' a := by
      calc _ = ∑ l, C.ric a' l * ∑ q, C.g a q * C.G q l := by
            rw [sum_comm]
            simp only [mul_sum]
            exact sum_congr rfl fun l _ => sum_congr rfl fun q _ => by ring
        _ = _ := by simp [C.g_mul_G]
    have h2 : ∑ q, ∑ l, C.G q l * (C.ric a q * C.ric a' l) = ∑ l, C.ricUp a l * C.ric a' l := by
      simp only [LeviCivita.ricUp, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun l _ => sum_congr rfl fun q _ => by ring
    simp only [LeviCivita.timeShear, add_mul, mul_add, sum_add_distrib, mul_assoc,
      mul_left_comm (C.G _ _) α.time, mul_left_comm (C.G _ _) (algebraMap ℝ _ (1 / 2)), ← mul_sum,
      h1, h2]
  have e3 : C.shearSq α.time = α.time ^ 2 * (∑ a, ∑ b, C.ricUp a b * C.ricUp b a) +
      α.time * C.scalar + algebraMap ℝ _ ((n : ℝ) / 4) := by
    calc C.shearSq α.time = ∑ a, ∑ a', C.G a a' *
          (α.time * (α.time * ∑ l, C.ricUp a l * C.ric a' l + algebraMap ℝ _ (1 / 2) * C.ric a' a) +
            algebraMap ℝ _ (1 / 2) * C.timeShear α.time a a') := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => congrArg _ ?_
          rw [← e1, ← e2, mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun q _ => ?_
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun l _ => ?_
          rw [show C.timeShear α.time a' l = α.time * C.ric a' l + algebraMap ℝ _ (1 / 2) * C.g a' l
            from rfl]
          ring
      _ = _ := by
          have h1 : ∑ a, ∑ a', C.G a a' * ∑ l, C.ricUp a l * C.ric a' l =
              ∑ a, ∑ b, C.ricUp a b * C.ricUp b a := by
            refine sum_congr rfl fun a _ => ?_
            simp only [mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun b _ => ?_
            rw [show C.ricUp b a = ∑ a', C.G a a' * C.ric a' b from sum_congr rfl fun x _ => by
              rw [C.G_symm x a, C.ric_symm b x], mul_sum]
            exact sum_congr rfl fun x _ => by ring
          have h2 : ∑ a, ∑ a', C.G a a' * C.ric a' a = C.scalar :=
            sum_congr rfl fun a _ => sum_congr rfl fun a' _ => by rw [C.ric_symm a' a]
          have h3 : ∑ a, ∑ a', C.G a a' * C.g a a' = algebraMap ℝ _ (n : ℝ) := by
            have h : ∀ a, ∑ a', C.G a a' * C.g a a' = 1 := fun a => by
              rw [sum_congr rfl fun a' _ => by rw [C.g_symm a a'], C.G_mul_g, if_pos rfl]
            simp only [h, map_natCast]
            simp
          simp only [LeviCivita.timeShear, mul_add, sum_add_distrib,
            mul_left_comm (C.G _ _) α.time, mul_left_comm (C.G _ _) (algebraMap ℝ _ (1 / 2)),
            ← mul_sum, h1, h2, h3]
          rw [show algebraMap ℝ (smoothAlgebra α.dom) ((n : ℝ) / 4) = algebraMap ℝ _ (1 / 2) *
            (algebraMap ℝ _ (1 / 2) * algebraMap ℝ _ (n : ℝ)) by
              rw [← map_mul, ← map_mul]; exact congrArg _ (by ring)]
          rw [show ∑ i, ∑ j, C.G i j * C.ric i j = C.scalar from rfl]
          linear_combination (α.time * C.scalar) * LeviCivita.two_halves (A := smoothAlgebra α.dom)
  rw [e3, map_add, map_add, map_mul, map_mul, map_pow, AlgHom.commutes, evalAt_time,
    evalAt_sum_ricUp, evalAt_scalar]
  rfl

/-- **The inequality at a touching point.** If `S + μ (k ∧ k)` is nonnegative until a time and
degenerate there, and at most `L (k ∧ k)`, then
`∂μ - Δμ ≤ 4nLμ + 4Qμ + 4 √(|dμ|² Q)` with `Q = t²|Ric|² + tR + n/4`. -/
theorem heat_le_of_touching {p : α.dom} (hI : ∀ t ∈ α.I, 0 < t) {a : ℝ} (ha : a < p.1.1)
    (hsub : Ioc a p.1.1 ⊆ α.I) {μ : ℝ → Space n → ℝ}
    (hμ : ContDiffOn ℝ ∞ (fun q : ℝ × Space n => μ q.1 q.2) α.dom) (hμ0 : 0 ≤ μ p.1.1 p.1.2)
    (hpos : ∀ᶠ z in 𝓝 p.1.2, IsNonnegOperator fun b c r s => harnack α.G α.I p.1.1 z b c r s +
      μ p.1.1 z * wedge (spaceTimeForm (α.G p.1.1) z) (spaceTimeForm (α.G p.1.1) z) b c r s)
    (hbefore : ∀ t ∈ Ioo a p.1.1, IsNonnegOperator fun b c r s =>
      harnack α.G α.I t p.1.2 b c r s + μ t p.1.2 *
        wedge (spaceTimeForm (α.G t) p.1.2) (spaceTimeForm (α.G t) p.1.2) b c r s)
    {L : ℝ} (hL : 0 ≤ L)
    (hupper : IsNonnegOperator fun b c r s =>
      L * wedge (spaceTimeForm (α.G p.1.1) p.1.2) (spaceTimeForm (α.G p.1.1) p.1.2) b c r s -
        (harnack α.G α.I p.1.1 p.1.2 b c r s + μ p.1.1 p.1.2 *
          wedge (spaceTimeForm (α.G p.1.1) p.1.2) (spaceTimeForm (α.G p.1.1) p.1.2) b c r s))
    {U : Option (Fin n) → Option (Fin n) → ℝ} (hU : ∀ b c, U b c = -U c b)
    (hne : ¬∀ b c, U b c = 0)
    (h0 : quadForm (fun b c r s => harnack α.G α.I p.1.1 p.1.2 b c r s + μ p.1.1 p.1.2 *
      wedge (spaceTimeForm (α.G p.1.1) p.1.2) (spaceTimeForm (α.G p.1.1) p.1.2) b c r s) U = 0) :
    derivWithin (fun t => μ t p.1.2) α.I p.1.1 - lap (α.G p.1.1) (μ p.1.1) p.1.2 ≤
      4 * n * L * μ p.1.1 p.1.2 + 4 * shearNormSq (α.G p.1.1) p.1.1 p.1.2 * μ p.1.1 p.1.2 +
        4 * √(gradInner (α.G p.1.1) (μ p.1.1) (μ p.1.1) p.1.2 *
          shearNormSq (α.G p.1.1) p.1.1 p.1.2) := by
  set C := α.leviCivita
  obtain ⟨σ, hσ⟩ := exists_inverse_time hI
  let μA : smoothAlgebra α.dom := smoothFun (fun q => μ q.1 q.2) hμ
  let k := C.spaceTimeMetric
  let S := C.harnackTensor α.timeDeriv α.time
  let T := fun b c r s => S b c r s + μA * wedge k k b c r s
  have hμv : ∀ q : α.dom, evalAt q μA = μ q.1.1 q.1.2 := fun q => rfl
  have hkv : ∀ q : α.dom, (fun i j => evalAt q (k i j)) = spaceTimeForm (α.G q.1.1) q.1.2 :=
    fun q => funext fun i => funext fun j => evalAt_spaceTimeMetric q i j
  have hTv : ∀ q : α.dom, ∀ b c r s, evalAt q (T b c r s) =
      harnack α.G α.I q.1.1 q.1.2 b c r s + μ q.1.1 q.1.2 *
        wedge (spaceTimeForm (α.G q.1.1) q.1.2) (spaceTimeForm (α.G q.1.1) q.1.2) b c r s :=
    fun q b c r s => by
      simp only [T, S, map_add, map_mul, hμv, evalAt_harnackTensor, evalAt_wedge, hkv, C]
  have key := heat_quadForm_nonpos ha hsub (F := fun t z b c r s => harnack α.G α.I t z b c r s +
    μ t z * wedge (spaceTimeForm (α.G t) z) (spaceTimeForm (α.G t) z) b c r s) hTv hpos hbefore hU h0
  set t := p.1.1
  set y := p.1.2
  set g := α.G t
  set kR := spaceTimeForm g y
  let H : Option (Fin n) → Option (Fin n) → ℝ := fun i j => evalAt p (C.spaceG i j)
  let π : Option (Fin n) → Option (Fin n) → ℝ := fun i j => match i, j with
    | some i, some j => gram g y i j
    | _, _ => 0
  let e : Option (Fin n) → Option (Fin n) → ℝ := LeviCivita.timeForm
  let N : Fin n → Fin n → ℝ := fun i j => evalAt p (C.timeShear α.time i j)
  have hg : IsMetricOn g α.U := α.isFlowOn.isMetricOn t
  have hy : y ∈ α.U := p.2.2
  have hH : ∀ a b, H (some a) (some b) = ginv g a b y := fun a b => rfl
  have hHn : ∀ a, H none a = 0 := fun a => by
    rcases a with _ | a <;> exact map_zero (evalAt p)
  have hHn' : ∀ a, H (some a) none = 0 := fun a => map_zero (evalAt p)
  have hGg : IsGram fun i j => gram g y i j :=
    isGram_of_posSemidef (posDef_gram hg hy).posSemidef
  have hGi : IsGram fun i j => ginv g i j y :=
    isGram_of_posSemidef (posDef_gram hg hy).inv.posSemidef
  have hkg : IsGram kR := isGram_option hGg zero_le_one (fun _ _ => rfl) rfl (fun _ => rfl) fun _ => rfl
  have hπg : IsGram π := isGram_option hGg le_rfl (fun _ _ => rfl) rfl (fun _ => rfl) fun _ => rfl
  have hHg : IsGram H := isGram_option hGi le_rfl (fun _ _ => rfl) (map_zero (evalAt p))
    (fun _ => map_zero (evalAt p)) fun _ => map_zero (evalAt p)
  have heg : IsGram e := isGram_option (G := fun _ _ : Fin n => (0 : ℝ)) ⟨0, by simp⟩ zero_le_one
    (fun _ _ => rfl) rfl (fun _ => rfl) fun _ => rfl
  have hsplit : kR = fun i j => π i j + e i j := by
    funext i j
    rcases i with _ | i <;> rcases j with _ | j <;>
      simp [kR, π, e, spaceTimeForm, LeviCivita.timeForm]
  have hgGg : ∀ b d, ∑ a, ∑ a', gram g y b a * ginv g a a' y * gram g y a' d = gram g y b d := by
    intro b d
    rw [sum_comm]
    simp only [← sum_mul, sum_gram_mul_ginv hg hy, ite_mul, one_mul, zero_mul, sum_ite_eq,
      Finset.mem_univ, if_true]
  have hπ : ∀ b d, ∑ a, ∑ a', kR b a * H a a' * kR a' d = π b d := by
    rintro (_ | b) (_ | d) <;>
      simp [Fintype.sum_option, kR, π, spaceTimeForm, hH, hHn, hHn', hgGg]
  have hπ' : ∀ b d, ∑ a, ∑ a', π b a * H a a' * kR a' d = π b d := by
    rintro (_ | b) (_ | d) <;>
      simp [Fintype.sum_option, kR, π, spaceTimeForm, hH, hHn, hHn', hgGg]
  have hn : ∑ a, ∑ b, H a b * π a b = n := by
    simp [Fintype.sum_option, π, hH, hHn]
    calc _ = ∑ a : Fin n, ∑ b, gram g y a b * ginv g b a y :=
          sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
            rw [ginv_symm hg y b a, mul_comm]
      _ = n := by simp [sum_gram_mul_ginv hg hy]
  have hkk : 0 < pairForm kR kR U := by
    refine (pairForm_nonneg hkg hkg).lt_of_ne fun h => hne ?_
    let ki : Option (Fin n) → Option (Fin n) → ℝ := fun i j => match i, j with
      | some i, some j => ginv g i j y
      | none, none => 1
      | _, _ => 0
    refine eq_zero_of_pairForm_eq_zero hkg (kinv := ki) ?_ h.symm
    rintro (_ | a) (_ | c) <;> simp [Fintype.sum_option, ki, kR, spaceTimeForm]
    calc _ = ∑ b, gram g y c b * ginv g b a y := sum_congr rfl fun b _ => by
          rw [ginv_symm hg y b a, gram_symm hg y c b, mul_comm]
      _ = _ := by rw [sum_gram_mul_ginv hg hy]; simp [eq_comm]
  -- the evolution of the tensor
  have hT : ∀ b c r s, derivQuad α.timeDeriv (C.timeGauge α.time) T b c r s -
      C.lapQuad α.timeDeriv α.time T b c r s =
      reaction C.spaceG S S b c r s + (α.timeDeriv μA - C.lapFun μA) * wedge k k b c r s +
        μA * (-(2 * C.shearSq α.time) *
            (wedge LeviCivita.timeForm k b c r s + wedge k LeviCivita.timeForm b c r s) -
          2 * ∑ a, ∑ a', C.G a a' * wedge (LeviCivita.symTime (C.timeShear α.time a))
            (LeviCivita.symTime (C.timeShear α.time a')) b c r s) -
        2 * ∑ a, ∑ a', C.G a a' * (C.d a μA *
          (wedge (LeviCivita.symTime (C.timeShear α.time a')) k b c r s +
            wedge k (LeviCivita.symTime (C.timeShear α.time a')) b c r s)) := by
    intro b c r s
    have e1 := LeviCivita.timeHarnack_eq (C := C) (D := α.timeDeriv) d_time timeDeriv_time hσ
      isFlow scal_eq b c r s
    have e2 := LeviCivita.heat_wedge (C := C) (D := α.timeDeriv) d_time isFlow b c r s
    have e3 : ∀ a', derivQuad (C.d a') (C.spaceTimeΓ α.time (some a')) (wedge k k) b c r s =
        wedge (LeviCivita.symTime (C.timeShear α.time a')) k b c r s +
          wedge k (LeviCivita.symTime (C.timeShear α.time a')) b c r s := fun a' => by
      rw [derivQuad_wedge, show derivPair (C.d a') (C.spaceTimeΓ α.time (some a')) k =
        LeviCivita.symTime (C.timeShear α.time a') from funext fun i => funext fun j =>
          LeviCivita.derivPair_spaceTimeMetric (D := α.timeDeriv) a' i j]
    rw [LeviCivita.timeHarnack_eq_derivQuad, LeviCivita.lapHarnack_eq_lapQuad] at e1
    rw [LeviCivita.lapQuad_add_mul, derivQuad_add, derivQuad_mul]
    simp only [e3]
    linear_combination e1 + μA * e2
  have hev : ∀ (x y' : Option (Fin n) → Option (Fin n) → smoothAlgebra α.dom) b c r s,
      evalAt p (wedge x y' b c r s) =
        wedge (fun i j => evalAt p (x i j)) (fun i j => evalAt p (y' i j)) b c r s :=
    fun x y' b c r s => evalAt_wedge p x y' b c r s
  have hsym : ∀ a, (fun i j => evalAt p (LeviCivita.symTime (C.timeShear α.time a) i j)) =
      LeviCivita.symTime (N a) := fun a => by
    funext i j
    rcases i with _ | i <;> rcases j with _ | j <;>
      simp only [LeviCivita.symTime, map_zero, N]
  have het : (fun i j => evalAt p ((LeviCivita.timeForm : Option (Fin n) → Option (Fin n) →
      smoothAlgebra α.dom) i j)) = e := by
    funext i j
    rcases i with _ | i <;> rcases j with _ | j <;>
      simp only [LeviCivita.timeForm, map_zero, map_one, e]
  have hre : ∀ b c r s, evalAt p (reaction C.spaceG S S b c r s) =
      reaction H (harnack α.G α.I t y) (harnack α.G α.I t y) b c r s := by
    intro b c r s
    simp only [reaction, reactionSq, reactionSharp, reactionCross, map_add, map_sub, map_neg,
      map_sum, map_mul, H, S, C, evalAt_harnackTensor, t, y]
  simp only [hT, map_add, map_sub, map_mul, map_neg, map_sum, map_ofNat, hev, hsym, het, hre,
    hkv, hμv, C, evalAt_shearSq, evalAt_G] at key
  set Q := shearNormSq g t y
  set μ' := evalAt p (α.timeDeriv μA)
  have hlap : evalAt p (C.lapFun μA) = lap g (μ t) y := evalAt_lapFun (fun q => hμv q) p
  have hd : ∀ a, evalAt p (C.d a μA) = pd a (μ t) y := fun a => evalAt_d (fun q => hμv q) a p
  have hder : derivWithin (fun t' => μ t' y) α.I t = μ' :=
    (hasDerivWithinAt_evalAt (F := μ) (fun q => hμv q) p).derivWithin
      (α.family.uniqueDiffWithinAt p.2.1)
  rw [hlap] at key
  change quadForm (fun b c r s => reaction H (harnack α.G α.I t y) (harnack α.G α.I t y) b c r s +
      (μ' - lap g (μ t) y) * wedge kR kR b c r s +
      μ t y * (-(2 * Q) * (wedge e kR b c r s + wedge kR e b c r s) -
        2 * ∑ i, ∑ j, ginv g i j y *
          wedge (LeviCivita.symTime (N i)) (LeviCivita.symTime (N j)) b c r s) -
      2 * ∑ i, ∑ j, ginv g i j y * (evalAt p (C.d i μA) *
        (wedge (LeviCivita.symTime (N j)) kR b c r s +
          wedge kR (LeviCivita.symTime (N j)) b c r s))) U ≤ 0 at key
  simp only [hd, sub_eq_add_neg, quadForm_sum, quadForm_smul, quadForm_add, quadForm_neg,
    quadForm_wedge hU] at key
  simp only [pairForm_comm hU kR _] at key
  -- the signs
  have hQ : Q = ∑ i, ∑ j, ginv g i j y * ∑ q, ∑ l, ginv g q l y * (N i q * N j l) := by
    rw [show Q = evalAt p (C.shearSq α.time) from (evalAt_shearSq p).symm]
    simp only [LeviCivita.shearSq, map_sum, map_mul]
    rfl
  have hQ0 : 0 ≤ Q := hQ ▸ hGi.norm_nonneg N
  have hlin : ∀ (c : Fin n → ℝ) (X : Option (Fin n) → Option (Fin n) → ℝ),
      ∑ j, c j * pairForm (LeviCivita.symTime (N j)) X U =
        pairForm (LeviCivita.symTime fun i => ∑ j, c j * N j i) X U := by
    intro c X
    simp only [← pairForm_smul, ← pairForm_sum]
    congr
    funext i j
    rcases i with _ | i <;> rcases j with _ | j <;> simp [LeviCivita.symTime]
  have hhess : ∑ i, ∑ j, ginv g i j y *
      (2 * pairForm (LeviCivita.symTime (N i)) (LeviCivita.symTime (N j)) U) ≤ 0 := by
    have e2 : ∀ P : Fin n → Fin n → ℝ, ∑ i, ∑ j, ginv g i j y * (2 * P i j) =
        2 * ∑ i, ∑ j, ginv g i j y * P i j := fun P => by
      simp only [mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [e2 fun i j => pairForm (LeviCivita.symTime (N i)) (LeviCivita.symTime (N j)) U]
    obtain ⟨B, hB⟩ := hGi.exists_frame
    rw [hB]
    refine mul_nonpos_of_nonneg_of_nonpos two_pos.le (sum_nonpos fun r _ => ?_)
    refine le_of_eq_of_le ?_
      (pairForm_symTime_nonpos (fun i => ∑ j, B r j * N j i) hU)
    rw [← hlin]
    refine sum_congr rfl fun i _ => congrArg _ ?_
    rw [pairForm_comm hU (LeviCivita.symTime (N i)), ← hlin]
    exact sum_congr rfl fun j _ => congrArg _ (pairForm_comm hU _ _)
  have hcross : ∑ i, ∑ j, ginv g i j y * (pd i (μ t) y *
      pairForm (LeviCivita.symTime (N j)) kR U) ≤
      √(gradInner g (μ t) (μ t) y * Q) * pairForm kR kR U := by
    let c : Fin n → ℝ := fun j => ∑ i, ginv g i j y * pd i (μ t) y
    have e : ∑ i, ∑ j, ginv g i j y * (pd i (μ t) y *
        pairForm (LeviCivita.symTime (N j)) kR U) =
        pairForm (LeviCivita.symTime fun i => ∑ j, c j * N j i) kR U := by
      rw [← hlin, sum_comm]
      simp only [c, sum_mul, mul_assoc]
    have hν : ∀ u : Fin n → ℝ, (∑ i, (∑ j, c j * N j i) * u i) ^ 2 ≤
        √(gradInner g (μ t) (μ t) y * Q) ^ 2 * ∑ i, ∑ j, gram g y i j * (u i * u j) := by
      intro u
      have hgg : 0 ≤ gradInner g (μ t) (μ t) y := hGi.form_nonneg fun i => pd i (μ t) y
      rw [Real.sq_sqrt (mul_nonneg hgg hQ0)]
      have h := hGi.sq_le_norm (g := fun i j => gram g y i j) (sum_gram_mul_ginv hg hy)
        (gram_symm hg y) N (fun i => pd i (μ t) y) u
      rw [← hQ] at h
      refine le_of_eq_of_le (congrArg (· ^ 2) ?_) h
      simp only [c, sum_mul, mul_sum]
      refine ((sum_congr rfl fun i _ => sum_comm).trans sum_comm).trans ?_
      exact sum_congr rfl fun a _ => sum_comm.trans
        (sum_congr rfl fun b _ => sum_congr rfl fun i _ => by ring)
    have h := pairForm_symTime_add_nonneg hGg (k := kR) (fun _ _ => rfl) rfl (fun _ => rfl)
      (fun _ => rfl) (Real.sqrt_nonneg _) hν (U := U) (-1) (by norm_num)
    rw [e]
    linarith
  have he : pairForm e kR U ≤ pairForm kR kR U := by
    have h := pairForm_nonneg (U := U) hπg hkg
    have h' : pairForm kR kR U = pairForm π kR U + pairForm e kR U := by
      conv_lhs => arg 1; rw [hsplit]
      exact pairForm_add ..
    linarith
  have hSop : IsOperator (harnack α.G α.I t y) := by
    constructor <;> intro i j q l <;>
      rw [← evalAt_harnackTensor p, ← evalAt_harnackTensor p]
    · rw [LeviCivita.harnackTensor_antisymm, map_neg]
    · rw [LeviCivita.harnackTensor_antisymm_right, map_neg]
    · rw [LeviCivita.harnackTensor_pair]
  have hreact := le_quadForm_reaction H hU hHg hkg hπg hπ hπ'
    (S := harnack α.G α.I t y) hSop hμ0 hL hpos.self_of_nhds hupper
  rw [hn] at hreact
  rw [hder]
  have e4 : ∑ i, ∑ j, ginv g i j y * (pd i (μ t) y *
      (2 * pairForm (LeviCivita.symTime (N j)) kR U + 2 * pairForm (LeviCivita.symTime (N j)) kR U)) =
      4 * ∑ i, ∑ j, ginv g i j y * (pd i (μ t) y *
        pairForm (LeviCivita.symTime (N j)) kR U) := by
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e4] at key
  have h1 := mul_le_mul_of_nonneg_left he (mul_nonneg hQ0 hμ0)
  have h2 := mul_le_mul_of_nonneg_left hhess hμ0
  by_contra hlt
  push Not at hlt
  nlinarith [mul_lt_mul_of_pos_right hlt hkk]

end FlowData

end Coord

end Riemannian
