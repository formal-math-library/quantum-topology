/-
The Levi-Civita connection in an algebra with commuting derivations, and its commutation rules.
-/
import Canon.Lemmas.Riemannian.Tensor.Inner
import Canon.Lemmas.Riemannian.Tensor.Symbols

/-!
# Levi-Civita data

`TensorCalc.LeviCivita ι A` is the data of a metric in coordinates, read in an algebra `A` of
functions: commuting derivations `d i`, a symmetric matrix `g` with inverse `G`, and symbols `Γ`,
symmetric in the lower indices, for which `g` is parallel.  With `Γ i j l = Γ^l_{ij}` the
covariant derivative of components is `TensorCalc.cov`.

* `LeviCivita.parallel_G`: the inverse metric is parallel.
* `LeviCivita.cov_cov_sub`: the identity of Ricci, with the curvature `R i j k l = R^l_{ijk}`.
* `LeviCivita.derivation_cov`: the commutator of a further derivation and the covariant
  derivative.
* `LeviCivita.lap_cov`: the commutator of the Laplacian and the covariant derivative.
* `LeviCivita.d_inner`, `LeviCivita.lapFun_inner`: the derivative and the Laplacian of an inner
  product.
-/

namespace TensorCalc

open Finset Function

/-- A Levi-Civita connection in coordinates, over an algebra of functions with derivations. -/
structure LeviCivita (ι A : Type*) [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℝ A] where
  /-- The coordinate derivations. -/
  d : ι → Derivation ℝ A A
  /-- The metric. -/
  g : ι → ι → A
  /-- The inverse metric. -/
  G : ι → ι → A
  /-- The symbols: `Γ i j l` is the component `l` of `∇_i e_j`. -/
  Γ : ι → ι → ι → A
  d_comm : ∀ i j f, d i (d j f) = d j (d i f)
  g_symm : ∀ a b, g a b = g b a
  g_mul_G : ∀ a c, ∑ b, g a b * G b c = if a = c then 1 else 0
  Γ_symm : ∀ i j l, Γ i j l = Γ j i l
  compat : ∀ i a b, d i (g a b) = ∑ l, (Γ i a l * g l b + Γ i b l * g a l)

/-- The exchange of the two outer slots. -/
def swapEquiv (κ : Type*) : Option (Option κ) ≃ Option (Option κ) where
  toFun := fun o => o.elim (some none) fun o => o.elim none fun s => some (some s)
  invFun := fun o => o.elim (some none) fun o => o.elim none fun s => some (some s)
  left_inv := by rintro (_ | _ | s) <;> rfl
  right_inv := by rintro (_ | _ | s) <;> rfl

namespace LeviCivita

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℝ A]
  (C : LeviCivita ι A)

theorem G_symm (a c : ι) : C.G a c = C.G c a := by
  have h1 : ∀ p q, ∑ b, C.G b p * C.g b q = if p = q then 1 else 0 := fun p q => by
    have h := C.g_mul_G q p
    simp only [eq_comm (a := q)] at h
    rw [← h]
    exact sum_congr rfl fun b _ => by rw [C.g_symm q b, mul_comm]
  calc C.G a c = ∑ q, (∑ b, C.G b a * C.g b q) * C.G q c := by
        simp only [h1, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    _ = ∑ b, C.G b a * ∑ q, C.g b q * C.G q c := by
        simp only [sum_mul, mul_sum, mul_assoc]
        exact sum_comm
    _ = C.G c a := by
        simp only [C.g_mul_G, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]

theorem G_mul_g (a c : ι) : ∑ b, C.G a b * C.g b c = if a = c then 1 else 0 := by
  have h := C.g_mul_G c a
  simp only [eq_comm (a := c)] at h
  rw [← h]
  exact sum_congr rfl fun b _ => by rw [C.G_symm a b, C.g_symm c b, mul_comm]

/-- Raising the index that was lowered. -/
theorem sum_G_mul_lower (f : ι → A) (b : ι) :
    ∑ a, C.G a b * ∑ m, f m * C.g m a = f b := by
  simp only [mul_sum]
  rw [sum_comm]
  calc ∑ m, ∑ a, C.G a b * (f m * C.g m a) = ∑ m, f m * ∑ a, C.g m a * C.G a b := by
        simp only [mul_sum]
        exact sum_congr rfl fun m _ => sum_congr rfl fun a _ => by ring
    _ = f b := by simp [C.g_mul_G]

/-- Lowering the index that was raised. -/
theorem sum_raise_mul_g (f : ι → A) (l : ι) :
    ∑ c, ∑ e, C.G c e * (f c * C.g e l) = f l := by
  calc ∑ c, ∑ e, C.G c e * (f c * C.g e l) = ∑ c, f c * ∑ e, C.G c e * C.g e l := by
        simp only [mul_sum]
        exact sum_congr rfl fun c _ => sum_congr rfl fun e _ => by ring
    _ = f l := by simp [C.G_mul_g]

/-- The derivative of the inverse metric, from that of the metric. -/
theorem derivation_G (D : Derivation ℝ A A) (a b : ι) :
    D (C.G a b) = -∑ p, ∑ q, C.G a p * D (C.g p q) * C.G q b := by
  have h : ∀ p, ∑ q, (C.g p q * D (C.G q b) + C.G q b * D (C.g p q)) = 0 := fun p => by
    have h0 := congrArg D (C.g_mul_G p b)
    rw [map_sum] at h0
    simp only [Derivation.leibniz, smul_eq_mul, apply_ite D, Derivation.map_one_eq_zero, map_zero,
      ite_self] at h0
    exact h0
  calc D (C.G a b) = ∑ q, (∑ p, C.G a p * C.g p q) * D (C.G q b) := by simp [C.G_mul_g]
    _ = ∑ p, C.G a p * ∑ q, C.g p q * D (C.G q b) := by
        simp only [sum_mul, mul_sum, mul_assoc]
        exact sum_comm
    _ = _ := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun p _ => ?_
        have hp := h p
        rw [sum_add_distrib, add_eq_zero_iff_eq_neg] at hp
        rw [hp, mul_neg, mul_sum]
        exact congrArg _ (sum_congr rfl fun q _ => by ring)

/-- The inverse metric is parallel. -/
theorem parallel_G (i a b : ι) :
    C.d i (C.G a b) + ∑ l, (C.Γ i l a * C.G l b + C.Γ i l b * C.G a l) = 0 := by
  rw [C.derivation_G, neg_add_eq_zero]
  simp only [C.compat, mul_sum, sum_mul, mul_add, add_mul, sum_add_distrib]
  refine Eq.trans ?_ (add_comm _ _)
  congr 1
  · calc ∑ p, ∑ q, ∑ l, C.G a p * (C.Γ i p l * C.g l q) * C.G q b
        = ∑ p, C.G a p * ∑ l, C.Γ i p l * ∑ q, C.g l q * C.G q b := by
          refine sum_congr rfl fun p _ => ?_
          rw [sum_comm]
          simp only [mul_sum, mul_assoc]
      _ = ∑ p, C.G a p * C.Γ i p b := by simp [C.g_mul_G]
      _ = ∑ l, C.Γ i l b * C.G a l := sum_congr rfl fun l _ => mul_comm _ _
  · calc ∑ p, ∑ q, ∑ l, C.G a p * (C.Γ i q l * C.g p l) * C.G q b
        = ∑ q, C.G q b * ∑ l, C.Γ i q l * ∑ p, C.G a p * C.g p l := by
          rw [sum_comm]
          refine sum_congr rfl fun q _ => ?_
          rw [sum_comm]
          simp only [mul_sum]
          exact sum_congr rfl fun l _ => sum_congr rfl fun p _ => by ring
      _ = ∑ q, C.G q b * C.Γ i q a := by simp [C.G_mul_g]
      _ = ∑ l, C.Γ i l a * C.G l b := sum_congr rfl fun l _ => mul_comm _ _

/-- The curvature: `R i j k l` is the component `l` of `R(e_i, e_j) e_k`. -/
def R (i j k l : ι) : A :=
  C.d i (C.Γ j k l) - C.d j (C.Γ i k l) +
    ∑ m, (C.Γ i m l * C.Γ j k m - C.Γ j m l * C.Γ i k m)

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The covariant derivative of the connection. -/
abbrev nabla (T : (κ → ι) → A) : (Option κ → ι) → A := cov C.d C.Γ T

/-- The Laplacian of components. -/
def lap (T : (κ → ι) → A) : (κ → ι) → A := contr C.G (C.nabla (C.nabla T))

/-- The Laplacian of a function. -/
def lapFun (f : A) : A :=
  ∑ a, ∑ b, C.G a b * (C.d a (C.d b f) - ∑ l, C.Γ a b l * C.d l f)

/-- The identity of Ricci. -/
theorem cov_cov_sub (T : (κ → ι) → A) (i j : ι) (I : κ → ι) :
    C.nabla (C.nabla T) (cons i (cons j I)) - C.nabla (C.nabla T) (cons j (cons i I)) =
      -∑ s, ∑ l, C.R i j (I s) l * T (update I s l) :=
  TensorCalc.cov_cov_sub C.d_comm C.Γ_symm T i j I

/-- The derivative of an inner product is computed by covariant derivatives. -/
theorem d_inner (i : ι) (T S : (κ → ι) → A) :
    C.d i (inner C.G T S) = inner C.G (fun I => C.nabla T (cons i I)) S +
      inner C.G T (fun I => C.nabla S (cons i I)) := by
  rw [derivation_inner (C.d i) (fun c a => -C.Γ i c a) (fun a b => by
    rw [eq_neg_of_add_eq_zero_left (C.parallel_G i a b), ← sum_neg_distrib]
    exact sum_congr rfl fun l _ => by ring)]
  refine congrArg₂ (· + ·) (congrArg (inner C.G · S) ?_) (congrArg (inner C.G T) ?_) <;>
  · funext I
    simp only [Pi.add_apply, Finset.sum_apply, slotMul, nabla, cov_cons, neg_mul, sum_neg_distrib,
      sub_eq_add_neg]

/-- The Laplacian of the square of the norm of a tensor. -/
theorem lapFun_inner (T : (κ → ι) → A) :
    C.lapFun (inner C.G T T) =
      2 * inner C.G (C.lap T) T + 2 * inner C.G (C.nabla T) (C.nabla T) := by
  have h1 : ∀ b, C.d b (inner C.G T T) = 2 * inner C.G (fun I => C.nabla T (cons b I)) T := fun b =>
    by rw [C.d_inner, inner_comm C.G_symm T]; ring
  have h2 : ∀ a b, C.d a (inner C.G (fun I => C.nabla T (cons b I)) T) =
      inner C.G (fun I => C.nabla (C.nabla T) (cons a (cons b I))) T +
        (∑ l, C.Γ a b l * inner C.G (fun I => C.nabla T (cons l I)) T) +
        inner C.G (fun I => C.nabla T (cons b I)) (fun I => C.nabla T (cons a I)) := fun a b => by
    rw [C.d_inner]
    congr 1
    simp only [inner, mul_sum]
    rw [Finset.sum_comm (s := (univ : Finset ι)), ← sum_add_distrib]
    refine sum_congr rfl fun I _ => ?_
    rw [Finset.sum_comm (s := (univ : Finset ι)), ← sum_add_distrib]
    refine sum_congr rfl fun J _ => ?_
    have e : C.nabla (fun K => C.nabla T (cons b K)) (cons a I) =
        C.nabla (C.nabla T) (cons a (cons b I)) + ∑ l, C.Γ a b l * C.nabla T (cons l I) := by
      simp only [nabla, cov_cons, Fintype.sum_option, cons_none, cons_some, update_cons_none,
        update_cons_some]
      ring
    rw [e]
    simp only [sum_mul, mul_add, add_mul, mul_sum]
    exact congrArg _ (sum_congr rfl fun l _ => by ring)
  have h2' : ∀ a b, C.d a (2 * inner C.G (fun I => C.nabla T (cons b I)) T) =
      2 * C.d a (inner C.G (fun I => C.nabla T (cons b I)) T) := fun a b => by
    simp [two_mul, map_add]
  have h3 : inner C.G (C.lap T) T = ∑ a, ∑ b,
      C.G a b * inner C.G (fun I => C.nabla (C.nabla T) (cons a (cons b I))) T := by
    simp only [inner, lap, contr, sum_mul, mul_sum]
    calc _ = ∑ I, ∑ a, ∑ J, ∑ b, (∏ s, C.G (I s) (J s)) *
          (C.G a b * C.nabla (C.nabla T) (cons a (cons b I)) * T J) :=
          sum_congr rfl fun I _ => sum_comm
      _ = ∑ a, ∑ I, ∑ b, ∑ J, (∏ s, C.G (I s) (J s)) *
          (C.G a b * C.nabla (C.nabla T) (cons a (cons b I)) * T J) := by
          rw [sum_comm]
          exact sum_congr rfl fun a _ => sum_congr rfl fun I _ => sum_comm
      _ = _ := sum_congr rfl fun a _ => by
          rw [sum_comm]
          exact sum_congr rfl fun b _ => sum_congr rfl fun I _ => sum_congr rfl fun J _ => by ring
  have h4 : inner C.G (C.nabla T) (C.nabla T) = ∑ a, ∑ b,
      C.G a b * inner C.G (fun I => C.nabla T (cons b I)) (fun I => C.nabla T (cons a I)) := by
    rw [inner_cons]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [inner_comm C.G_symm]
  rw [lapFun, h3, h4, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  simp only [h1, h2', h2]
  have e : ∑ l, C.Γ a b l * (2 * inner C.G (fun I => C.nabla T (cons l I)) T) =
      2 * ∑ l, C.Γ a b l * inner C.G (fun I => C.nabla T (cons l I)) T := by
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by ring
  rw [e]
  ring

/-- A derivation that commutes with the coordinate derivations commutes with the covariant
derivative up to the derivative of the symbols. -/
theorem derivation_cov (D : Derivation ℝ A A) (hD : ∀ i f, D (C.d i f) = C.d i (D f))
    (T : (κ → ι) → A) (i : ι) (I : κ → ι) :
    D (C.nabla T (cons i I)) = C.nabla (fun J => D (T J)) (cons i I) -
      ∑ s, ∑ l, D (C.Γ i (I s) l) * T (update I s l) := by
  simp only [nabla, cov_cons, map_sub, map_sum, Derivation.leibniz, smul_eq_mul, hD,
    sum_add_distrib, mul_comm (T _)]
  ring

/-- The commutator of the second covariant derivative. -/
def commutator (T : (κ → ι) → A) : (Option (Option κ) → ι) → A :=
  C.nabla (C.nabla T) - reindex (swapEquiv κ) (C.nabla (C.nabla T))

omit [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℝ A] in
theorem reindex_swapEquiv {κ : Type*} (T : (Option (Option κ) → ι) → A) (a b : ι) (I : κ → ι) :
    reindex (swapEquiv κ) T (cons a (cons b I)) = T (cons b (cons a I)) :=
  congrArg T (funext fun o => by rcases o with _ | _ | s <;> rfl)

/-- The commutator of the Laplacian and the covariant derivative. -/
theorem lap_cov (T : (κ → ι) → A) :
    C.lap (C.nabla T) = C.nabla (C.lap T) +
      contr C.G (C.nabla (C.commutator T) +
        reindex (swapEquiv κ).optionCongr (C.commutator (C.nabla T))) := by
  simp only [lap, commutator, nabla]
  rw [cov_contr C.parallel_G, ← contr_add, cov_sub, cov_reindex]
  congr 1
  funext J
  obtain ⟨a, J, rfl⟩ : ∃ a J', J = cons a J' := ⟨_, _, (cons_eta J).symm⟩
  obtain ⟨b, J, rfl⟩ : ∃ b J', J = cons b J' := ⟨_, _, (cons_eta J).symm⟩
  obtain ⟨i, I, rfl⟩ : ∃ i I', J = cons i I' := ⟨_, _, (cons_eta J).symm⟩
  have e : ∀ U : (Option (Option (Option κ)) → ι) → A,
      reindex (swapEquiv κ).optionCongr U (cons a (cons b (cons i I))) =
        U (cons a (cons i (cons b I))) := fun U =>
    congrArg U (funext fun o => by rcases o with _ | _ | _ | s <;> rfl)
  simp only [Pi.add_apply, Pi.sub_apply, e, reindex_covContrEquiv, reindex_swapEquiv]
  ring

end LeviCivita

end TensorCalc
