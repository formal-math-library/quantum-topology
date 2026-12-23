import Canon.Other.Proofs.Lemmas.Analysis.VanishingOrder
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.RingTheory.Finiteness.Subalgebra

/-!
# Polynomials with prescribed jets at distinct points

The polynomial functions of degree at most `d` on a finite-dimensional space form a
finite-dimensional space of smooth functions. Distinct points are separated by polynomials that are
one to high order at one of them and vanish to high order at the others, so at boundedly many
points the jets of the multiples of a polynomial weight that does not vanish there are those of
any prescribed polynomials.
-/

noncomputable section

open Set Finset
open scoped ContDiff Pointwise

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (E) in
/-- The affine functions. -/
def affineFunctions : Submodule ℝ (E → ℝ) :=
  Submodule.span ℝ {1} ⊔
    LinearMap.range ({ toFun := fun ℓ => ⇑ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ =>
      rfl } :
      (E →L[ℝ] ℝ) →ₗ[ℝ] E → ℝ)

variable (E) in
/-- The polynomial functions of degree at most `d`. -/
def polyFunctions (d : ℕ) : Submodule ℝ (E → ℝ) := affineFunctions E ^ d

namespace polyFunctions

/-- Constants are affine. -/
lemma one_le_affine : (1 : Submodule ℝ (E → ℝ)) ≤ affineFunctions E := by
  rw [Submodule.one_eq_span]
  exact le_sup_left

/-- The degree may be raised. -/
lemma mono {a b : ℕ} (h : a ≤ b) : polyFunctions E a ≤ polyFunctions E b :=
  pow_le_pow_right' one_le_affine h

/-- Constants are polynomials. -/
lemma const_mem (c : ℝ) (d : ℕ) : (fun _ => c : E → ℝ) ∈ polyFunctions E d := by
  have h : (fun _ => c : E → ℝ) = c • (1 : E → ℝ) := by ext x; simp
  rw [h]
  refine Submodule.smul_mem _ c (mono (Nat.zero_le d) ?_)
  rw [polyFunctions, pow_zero, Submodule.one_eq_span]
  exact Submodule.mem_span_singleton_self 1

/-- Linear functions have degree one. -/
lemma linear_mem (ℓ : E →L[ℝ] ℝ) : ⇑ℓ ∈ polyFunctions E 1 := by
  rw [polyFunctions, pow_one]
  exact Submodule.mem_sup_right ⟨ℓ, rfl⟩

/-- Degrees add under products. -/
lemma mul_mem {f g : E → ℝ} {a b : ℕ} (hf : f ∈ polyFunctions E a) (hg : g ∈ polyFunctions E b) :
    f * g ∈ polyFunctions E (a + b) := by
  rw [polyFunctions, pow_add]
  exact Submodule.mul_mem_mul hf hg

/-- Degrees multiply under powers. -/
lemma pow_mem {f : E → ℝ} {a : ℕ} (hf : f ∈ polyFunctions E a) :
    ∀ n : ℕ, f ^ n ∈ polyFunctions E (n * a)
  | 0 => by simpa [Pi.one_def] using const_mem (E := E) 1 (0 * a)
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact mul_mem (pow_mem hf n) hf

/-- Products of affine functions have degree the number of factors. -/
lemma prod_mem {ι : Type*} (s : Finset ι) {u : ι → E → ℝ}
    (h : ∀ i ∈ s, u i ∈ polyFunctions E 1) : (∏ i ∈ s, u i) ∈ polyFunctions E s.card := by
  induction s using Finset.cons_induction with
  | empty => simpa [Pi.one_def] using const_mem (E := E) 1 0
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.card_cons, add_comm]
    exact mul_mem (h a (Finset.mem_cons_self a s))
      (ih fun i hi => h i (Finset.mem_cons.2 (.inr hi)))

/-- Polynomial functions are smooth. -/
lemma contDiff {f : E → ℝ} {d : ℕ} (hf : f ∈ polyFunctions E d) : ContDiff ℝ ∞ f := by
  induction d generalizing f with
  | zero =>
    rw [polyFunctions, pow_zero, Submodule.one_eq_span, Submodule.mem_span_singleton] at hf
    obtain ⟨c, rfl⟩ := hf
    exact contDiff_const.smul contDiff_const
  | succ d ih =>
    rw [polyFunctions, pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun u hu v hv => (ih hu).mul ?_) fun _ _ hu hv =>
      hu.add hv
    obtain ⟨x, hx, y, ⟨ℓ, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact (contDiff_const.smul contDiff_const).add ℓ.contDiff

variable [FiniteDimensional ℝ E]

/-- The polynomials of bounded degree form a finite-dimensional space. -/
instance finiteDimensional (d : ℕ) : FiniteDimensional ℝ (polyFunctions E d) := by
  have h : (affineFunctions E).FG := by
    refine Submodule.FG.sup (Submodule.fg_span_singleton 1) ?_
    rw [LinearMap.range_eq_map]; exact Submodule.FG.map _ Module.Finite.fg_top
  exact Module.Finite.iff_fg.2 (h.pow d)

end polyFunctions

variable {k : ℕ} {p : Fin k → E} {r : ℕ}

/-- Distinct points are separated by polynomials that are one to order `r` at one of them and
vanish to order `r` at the others. -/
theorem exists_separating_polynomial (hp : Function.Injective p) (l : Fin k) :
    ∃ β ∈ polyFunctions E (r * (r * k)),
      VanishesToOrder r (fun x => β x - 1) (p l) ∧
      ∀ j, j ≠ l → VanishesToOrder r β (p j) := by
  classical
  choose ℓ hℓ using fun j : {j // j ≠ l} =>
    SeparatingDual.exists_ne_zero (R := ℝ) (x := p l - p j) (sub_ne_zero.2 fun h => j.2 (hp h).symm)
  let u : {j // j ≠ l} → E → ℝ := fun j x => (ℓ j (p l - p j))⁻¹ * (ℓ j x - ℓ j (p j))
  have hu : ∀ j, u j ∈ polyFunctions E 1 := fun j => by
    have : u j = (ℓ j (p l - p j))⁻¹ • (⇑(ℓ j) - fun _ => ℓ j (p j)) := by ext x; simp [u]
    rw [this]
    exact Submodule.smul_mem _ _
      (Submodule.sub_mem _ (polyFunctions.linear_mem _) (polyFunctions.const_mem _ _))
  let q : E → ℝ := ∏ j, u j
  have hql : q (p l) = 1 := by
    simp only [q, Finset.prod_apply, u]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [← map_sub, inv_mul_cancel₀ (hℓ j)]
  have hqj : ∀ j, j ≠ l → q (p j) = 0 := fun j hj => by
    simp only [q, Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨j, hj⟩) (by simp [u])
  have hq : q ∈ polyFunctions E k := by
    refine polyFunctions.mono ?_ (polyFunctions.prod_mem _ fun j _ => hu j)
    exact le_trans (Fintype.card_subtype_le _) (Fintype.card_fin k).le
  have hqs : ContDiff ℝ ∞ q := polyFunctions.contDiff hq
  refine ⟨1 - (1 - q ^ r) ^ r, ?_, ?_, fun j hj => ?_⟩
  · refine Submodule.sub_mem _ (polyFunctions.const_mem 1 _) (polyFunctions.pow_mem ?_ r)
    exact Submodule.sub_mem _ (polyFunctions.const_mem 1 _) (polyFunctions.pow_mem hq r)
  · have h := ((VanishesToOrder.pow (p := p l) (f := fun x => 1 - q x ^ r)
      (contDiff_const.sub (hqs.pow r)).contDiffAt (by simp [hql]) r)).neg
    simpa using h
  · have hrw : ∀ x, 1 - (1 - q x ^ r) ^ r =
        (∑ i ∈ Finset.range r, (1 - q x ^ r) ^ i) * q x ^ r := fun x => by
      have := geom_sum_mul (1 - q x ^ r) r
      linear_combination this
    have h := VanishesToOrder.mul_left (f := fun x => ∑ i ∈ Finset.range r, (1 - q x ^ r) ^ i)
      (ContDiff.sum fun i _ => (contDiff_const.sub (hqs.pow r)).pow i).contDiffAt
      (VanishesToOrder.pow hqs.contDiffAt (hqj j hj) r)
    convert h using 1
    ext x
    simpa using hrw x

/-- A polynomial that does not vanish at a point has an inverse to order `r` there. -/
theorem exists_inverse_polynomial {w : E → ℝ} {d : ℕ} (hw : w ∈ polyFunctions E d) {x₀ : E}
    (h₀ : w x₀ ≠ 0) :
    ∃ η ∈ polyFunctions E (r * d), VanishesToOrder r (fun x => w x * η x - 1) x₀ := by
  set c := w x₀
  let u : E → ℝ := fun x => 1 - c⁻¹ * w x
  have hu : u ∈ polyFunctions E d := by
    have : u = (fun _ => (1 : ℝ)) - c⁻¹ • w := by ext x; simp [u]
    rw [this]
    exact Submodule.sub_mem _ (polyFunctions.const_mem 1 _) (Submodule.smul_mem _ _ hw)
  refine ⟨c⁻¹ • ∑ i ∈ Finset.range r, u ^ i, Submodule.smul_mem _ _ (Submodule.sum_mem _
    fun i hi => polyFunctions.mono (Nat.mul_le_mul_right d (Finset.mem_range.1 hi).le)
      (polyFunctions.pow_mem hu i)), ?_⟩
  have hrw : ∀ x, w x * (c⁻¹ * ∑ i ∈ Finset.range r, u x ^ i) - 1 = -(u x ^ r) := fun x => by
    have := geom_sum_mul (u x) r
    simp only [u] at this ⊢
    linear_combination -this
  have h := (VanishesToOrder.pow (polyFunctions.contDiff hu).contDiffAt
    (by simp [u, c, h₀]) r).neg (p := x₀)
  simpa [Finset.sum_apply, hrw] using h

/-- The multiples of a polynomial weight have, at distinct points where it does not vanish, the
jets of any prescribed polynomials. -/
theorem exists_mul_sub_vanishes (hp : Function.Injective p) {w : Fin k → E → ℝ}
    {d e : ℕ} (hw : ∀ l, w l ∈ polyFunctions E d) (h₀ : ∀ l, w l (p l) ≠ 0) {g : Fin k → E → ℝ}
    (hg : ∀ l, g l ∈ polyFunctions E e) :
    ∃ f ∈ polyFunctions E (r * (r * k) + r * d + e),
      ∀ l, VanishesToOrder r (fun x => w l x * f x - g l x) (p l) := by
  choose β hβm hβl hβj using exists_separating_polynomial (r := r) hp
  choose η hηm hηl using fun l => exists_inverse_polynomial (r := r) (hw l) (h₀ l)
  refine ⟨∑ j, β j * η j * g j, Submodule.sum_mem _ fun j _ =>
    polyFunctions.mul_mem (polyFunctions.mul_mem (hβm j) (hηm j)) (hg j), fun l => ?_⟩
  have hs : ∀ {f : E → ℝ} {n : ℕ}, f ∈ polyFunctions E n → ContDiffAt ℝ ∞ f (p l) :=
    fun h => (polyFunctions.contDiff h).contDiffAt
  have h₁ := ((hηl l).mul_right ((hs (hβm l)).mul (hs (hg l)))).add
    ((hβl l).mul_right (hs (hg l)))
  have h₂ : VanishesToOrder r
      (fun x => ∑ j ∈ Finset.univ.erase l, β j x * (w l x * η j x * g j x)) (p l) :=
    VanishesToOrder.sum fun j hj => (hβj j l (Finset.ne_of_mem_erase hj).symm).mul_right
      (((hs (hw l)).mul (hs (hηm j))).mul (hs (hg j)))
  have hrw : ∀ x, w l x * (∑ j, β j * η j * g j) x - g l x =
      ((w l x * η l x - 1) * (β l x * g l x) + (β l x - 1) * g l x) +
        ∑ j ∈ Finset.univ.erase l, β j x * (w l x * η j x * g j x) := fun x => by
    simp only [Finset.sum_apply, Pi.mul_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), mul_add, Finset.mul_sum]
    have : ∀ j, w l x * (β j x * η j x * g j x) = β j x * (w l x * η j x * g j x) :=
      fun j => by ring
    simp only [this]
    ring
  simpa only [hrw] using h₁.add h₂

end Canon

end
