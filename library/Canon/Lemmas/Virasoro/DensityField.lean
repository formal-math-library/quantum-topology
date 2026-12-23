import Canon.Lemmas.Lie.PresentationLift
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Densities on the punctured plane and their intertwining field

On the space with basis `e_{k,l,n}` (`k, l, n ∈ ℤ`; think of `z^k z̄^l` as a density of weights
`(n(1-h), n(1-h̄))`) the operators

* `ℓ_m e_{k,l,n} = -(k + n(1-h)m) e_{k+m,l,n}`,
* `ℓ̄_m e_{k,l,n} = -(l + n(1-h̄)m) e_{k,l+m,n}`

satisfy the relations of the Witt algebra and commute with each other, and the shifts
`s_{j,j'} e_{k,l,n} = e_{k+j,l+j',n+1}` obey
`[ℓ_m, s_{j,j'}] = -(j + (1-h)m) s_{j+m,j'}`, `[ℓ̄_m, s_{j,j'}] = -(j' + (1-h̄)m) s_{j,j'+m}`.
Hence the field `ψ(z, z̄) = ∑_{j,j'} s_{j,j'} z^{-j-h} z̄^{-j'-h̄}` satisfies the commutation
relations of a primary field of weights `(h, h̄)`, for all real `h` and `h̄`.
-/

noncomputable section

namespace WittDensity

/-- The space with basis `e_{k,l,n}`, `k, l, n ∈ ℤ`. -/
abbrev Space : Type := (ℤ × ℤ × ℤ) →₀ ℂ

/-- The operator `ℓ_m e_{k,l,n} = -(k + n(1-h)m) e_{k+m,l,n}`. -/
def vectorField (h : ℝ) (m : ℤ) : Module.End ℂ Space :=
  Finsupp.linearCombination ℂ fun p : ℤ × ℤ × ℤ =>
    (-((p.1 : ℂ) + (p.2.2 : ℂ) * (1 - (h : ℂ)) * (m : ℂ))) •
      Finsupp.single (p.1 + m, p.2.1, p.2.2) (1 : ℂ)

/-- The operator `ℓ̄_m e_{k,l,n} = -(l + n(1-h̄)m) e_{k,l+m,n}`. -/
def vectorFieldBar (hbar : ℝ) (m : ℤ) : Module.End ℂ Space :=
  Finsupp.linearCombination ℂ fun p : ℤ × ℤ × ℤ =>
    (-((p.2.1 : ℂ) + (p.2.2 : ℂ) * (1 - (hbar : ℂ)) * (m : ℂ))) •
      Finsupp.single (p.1, p.2.1 + m, p.2.2) (1 : ℂ)

/-- The shift `s_{j,j'} e_{k,l,n} = e_{k+j,l+j',n+1}`. -/
def shift (j j' : ℤ) : Module.End ℂ Space :=
  Finsupp.linearCombination ℂ fun p : ℤ × ℤ × ℤ =>
    Finsupp.single (p.1 + j, p.2.1 + j', p.2.2 + 1) (1 : ℂ)

@[simp]
theorem vectorField_single (h : ℝ) (m : ℤ) (k l n : ℤ) :
    vectorField h m (Finsupp.single (k, l, n) 1) =
      (-((k : ℂ) + (n : ℂ) * (1 - (h : ℂ)) * (m : ℂ))) • Finsupp.single (k + m, l, n) (1 : ℂ) := by
  simp [vectorField]

@[simp]
theorem vectorFieldBar_single (hbar : ℝ) (m : ℤ) (k l n : ℤ) :
    vectorFieldBar hbar m (Finsupp.single (k, l, n) 1) =
      (-((l : ℂ) + (n : ℂ) * (1 - (hbar : ℂ)) * (m : ℂ))) •
        Finsupp.single (k, l + m, n) (1 : ℂ) := by
  simp [vectorFieldBar]

@[simp]
theorem shift_single (j j' : ℤ) (k l n : ℤ) :
    shift j j' (Finsupp.single (k, l, n) 1) = Finsupp.single (k + j, l + j', n + 1) (1 : ℂ) := by
  simp [shift]

/-- Two endomorphisms of `Space` agreeing on the basis are equal. -/
theorem end_ext {f g : Module.End ℂ Space}
    (H : ∀ k l n : ℤ, f (Finsupp.single (k, l, n) 1) = g (Finsupp.single (k, l, n) 1)) : f = g := by
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  obtain ⟨k, l, n⟩ := p
  exact H k l n

theorem shift_ne_zero (j j' : ℤ) : shift j j' ≠ 0 := by
  intro h
  have h1 := LinearMap.congr_fun h (Finsupp.single (0, 0, 0) 1)
  rw [shift_single, LinearMap.zero_apply] at h1
  exact one_ne_zero (Finsupp.single_eq_zero.mp h1)

theorem smul_shift_inj {c d : ℂ} {j j' : ℤ} (h : c • shift j j' = d • shift j j') : c = d := by
  by_contra hne
  have h0 : (c - d) • shift j j' = 0 :=
    (sub_smul c d (shift j j')).trans (sub_eq_zero.mpr h)
  exact shift_ne_zero j j' ((smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne))

/-- `ℓ_0 s_{0,0} ≠ 0`: it sends `e_{1,0,0}` to `-e_{1,0,1}`. -/
theorem vectorField_zero_mul_shift_ne_zero (h : ℝ) : vectorField h 0 * shift 0 0 ≠ 0 := by
  intro e
  have h1 := LinearMap.congr_fun e (Finsupp.single (1, 0, 0) 1)
  rw [Module.End.mul_apply, shift_single, vectorField_single, LinearMap.zero_apply] at h1
  have h2 := congrArg (fun v : Space => v (1 + 0 + 0, 0 + 0, 0 + 1)) h1
  simp at h2

/-- The Witt relation `[ℓ_m, ℓ_n] = (m - n) ℓ_{m+n}`. -/
theorem vectorField_comm (h : ℝ) (m n : ℤ) :
    vectorField h m * vectorField h n - vectorField h n * vectorField h m =
      ((m - n : ℤ) : ℂ) • vectorField h (m + n) := by
  refine end_ext fun k l r => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, vectorField_single,
    map_smul, smul_smul]
  rw [show k + n + m = k + (m + n) by ring, show k + m + n = k + (m + n) by ring, ← sub_smul]
  congr 1
  push_cast
  ring

/-- The Witt relation `[ℓ̄_m, ℓ̄_n] = (m - n) ℓ̄_{m+n}`. -/
theorem vectorFieldBar_comm (hbar : ℝ) (m n : ℤ) :
    vectorFieldBar hbar m * vectorFieldBar hbar n - vectorFieldBar hbar n * vectorFieldBar hbar m =
      ((m - n : ℤ) : ℂ) • vectorFieldBar hbar (m + n) := by
  refine end_ext fun k l r => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    vectorFieldBar_single, map_smul, smul_smul]
  rw [show l + n + m = l + (m + n) by ring, show l + m + n = l + (m + n) by ring, ← sub_smul]
  congr 1
  push_cast
  ring

/-- The two families commute: `[ℓ_m, ℓ̄_n] = 0`. -/
theorem vectorField_vectorFieldBar_comm (h hbar : ℝ) (m n : ℤ) :
    vectorField h m * vectorFieldBar hbar n - vectorFieldBar hbar n * vectorField h m = 0 := by
  refine end_ext fun k l r => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.zero_apply, vectorField_single,
    vectorFieldBar_single, map_smul, smul_smul]
  rw [← sub_smul]
  convert zero_smul ℂ _ using 2
  ring

/-- `[ℓ_m, s_{j,j'}] = -(j + (1-h)m) s_{j+m,j'}`. -/
theorem vectorField_shift_comm (h : ℝ) (m j j' : ℤ) :
    vectorField h m * shift j j' - shift j j' * vectorField h m =
      (-((j : ℂ) + (1 - (h : ℂ)) * (m : ℂ))) • shift (j + m) j' := by
  refine end_ext fun k l r => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, vectorField_single,
    shift_single, map_smul]
  rw [show k + j + m = k + (j + m) by ring, show k + m + j = k + (j + m) by ring, ← sub_smul]
  congr 1
  push_cast
  ring

/-- `[ℓ̄_m, s_{j,j'}] = -(j' + (1-h̄)m) s_{j,j'+m}`. -/
theorem vectorFieldBar_shift_comm (hbar : ℝ) (m j j' : ℤ) :
    vectorFieldBar hbar m * shift j j' - shift j j' * vectorFieldBar hbar m =
      (-((j' : ℂ) + (1 - (hbar : ℂ)) * (m : ℂ))) • shift j (j' + m) := by
  refine end_ext fun k l r => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    vectorFieldBar_single, shift_single, map_smul]
  rw [show l + j' + m = l + (j' + m) by ring, show l + m + j' = l + (j' + m) by ring,
    ← sub_smul]
  congr 1
  push_cast
  ring

/-- The coefficient of `z^a z̄^b` in `ψ(z, z̄) = ∑_{j,j'} s_{j,j'} z^{-j-h} z̄^{-j'-h̄}`:
the shift `s_{-a-h,-b-h̄}` when both indices are integers, and `0` otherwise. -/
def field (h hbar : ℝ) (a b : ℝ) : Module.End ℂ Space :=
  if ((⌊-(a + h)⌋ : ℤ) : ℝ) = -(a + h) ∧ ((⌊-(b + hbar)⌋ : ℤ) : ℝ) = -(b + hbar) then
    shift ⌊-(a + h)⌋ ⌊-(b + hbar)⌋
  else 0

theorem field_of_isInt {h hbar a b : ℝ} (ha : ((⌊-(a + h)⌋ : ℤ) : ℝ) = -(a + h))
    (hb : ((⌊-(b + hbar)⌋ : ℤ) : ℝ) = -(b + hbar)) :
    field h hbar a b = shift ⌊-(a + h)⌋ ⌊-(b + hbar)⌋ :=
  if_pos ⟨ha, hb⟩

theorem field_of_not {h hbar a b : ℝ}
    (hc : ¬(((⌊-(a + h)⌋ : ℤ) : ℝ) = -(a + h) ∧ ((⌊-(b + hbar)⌋ : ℤ) : ℝ) = -(b + hbar))) :
    field h hbar a b = 0 :=
  if_neg hc

theorem field_of_int (h hbar : ℝ) (j j' : ℤ) :
    field h hbar (-(j : ℝ) - h) (-(j' : ℝ) - hbar) = shift j j' := by
  have e1 : -(-(j : ℝ) - h + h) = (j : ℝ) := by ring
  have e2 : -(-(j' : ℝ) - hbar + hbar) = (j' : ℝ) := by ring
  rw [field_of_isInt (by rw [e1, Int.floor_intCast]) (by rw [e2, Int.floor_intCast]), e1, e2,
    Int.floor_intCast, Int.floor_intCast]

theorem field_neg_neg (h hbar : ℝ) : field h hbar (-h) (-hbar) = shift 0 0 := by
  have e := field_of_int h hbar 0 0
  rwa [Int.cast_zero, neg_zero, zero_sub, zero_sub] at e

private theorem floor_shift (x : ℝ) (m : ℤ) :
    ⌊x + (m : ℝ)⌋ = ⌊x⌋ + m ∧ (((⌊x + (m : ℝ)⌋ : ℤ) : ℝ) = x + (m : ℝ) ↔ ((⌊x⌋ : ℤ) : ℝ) = x) := by
  have hfl : ⌊x + (m : ℝ)⌋ = ⌊x⌋ + m := Int.floor_add_intCast x m
  refine ⟨hfl, ?_⟩
  rw [hfl]
  push_cast
  constructor <;> intro hh <;> linarith

/-- `[ℓ_m, ψ_{a,b}] = (a - m + h(m+1)) ψ_{a-m,b}`. -/
theorem vectorField_field_comm (h hbar : ℝ) (m : ℤ) (a b : ℝ) :
    vectorField h m * field h hbar a b - field h hbar a b * vectorField h m =
      ((a - m + h * (m + 1) : ℝ) : ℂ) • field h hbar (a - m) b := by
  have hx : -(a - (m : ℝ) + h) = -(a + h) + (m : ℝ) := by ring
  obtain ⟨hfl, hiff⟩ := floor_shift (-(a + h)) m
  rw [← hx] at hfl hiff
  by_cases hc : ((⌊-(a + h)⌋ : ℤ) : ℝ) = -(a + h) ∧ ((⌊-(b + hbar)⌋ : ℤ) : ℝ) = -(b + hbar)
  · rw [field_of_isInt hc.1 hc.2, field_of_isInt (hiff.mpr hc.1) hc.2, hfl,
      vectorField_shift_comm]
    congr 1
    have h1 : ((⌊-(a + h)⌋ : ℤ) : ℂ) = ((-(a + h) : ℝ) : ℂ) := by
      exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hc.1
    rw [h1]
    push_cast
    ring
  · rw [field_of_not hc, field_of_not fun hh => hc ⟨hiff.mp hh.1, hh.2⟩, mul_zero, zero_mul,
      smul_zero]
    exact sub_self (0 : Module.End ℂ Space)

/-- `[ℓ̄_m, ψ_{a,b}] = (b - m + h̄(m+1)) ψ_{a,b-m}`. -/
theorem vectorFieldBar_field_comm (h hbar : ℝ) (m : ℤ) (a b : ℝ) :
    vectorFieldBar hbar m * field h hbar a b - field h hbar a b * vectorFieldBar hbar m =
      ((b - m + hbar * (m + 1) : ℝ) : ℂ) • field h hbar a (b - m) := by
  have hx : -(b - (m : ℝ) + hbar) = -(b + hbar) + (m : ℝ) := by ring
  obtain ⟨hfl, hiff⟩ := floor_shift (-(b + hbar)) m
  rw [← hx] at hfl hiff
  by_cases hc : ((⌊-(a + h)⌋ : ℤ) : ℝ) = -(a + h) ∧ ((⌊-(b + hbar)⌋ : ℤ) : ℝ) = -(b + hbar)
  · rw [field_of_isInt hc.1 hc.2, field_of_isInt hc.1 (hiff.mpr hc.2), hfl,
      vectorFieldBar_shift_comm]
    congr 1
    have h1 : ((⌊-(b + hbar)⌋ : ℤ) : ℂ) = ((-(b + hbar) : ℝ) : ℂ) := by
      exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hc.2
    rw [h1]
    push_cast
    ring
  · rw [field_of_not hc, field_of_not fun hh => hc ⟨hh.1, hiff.mp hh.2⟩, mul_zero, zero_mul,
      smul_zero]
    exact sub_self (0 : Module.End ℂ Space)

/-! ### The representation of two copies of a Lie algebra with Virasoro-type relations -/

section Rep

open FreeLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem end_zero_lie (x : Module.End ℂ Space) : ⁅(0 : Module.End ℂ Space), x⁆ = 0 := by
  change (0 : Module.End ℂ Space) * x - x * 0 = 0
  rw [zero_mul, mul_zero]
  exact sub_self (0 : Module.End ℂ Space)

private theorem end_lie_zero (x : Module.End ℂ Space) : ⁅x, (0 : Module.End ℂ Space)⁆ = 0 := by
  change x * (0 : Module.End ℂ Space) - 0 * x = 0
  rw [zero_mul, mul_zero]
  exact sub_self (0 : Module.End ℂ Space)

/-- Let `rels` be relations on generators `L_n` (`some n`) and `C` (`none`) each of which is
either `[L_m, L_n] - (m - n) L_{m+n} - c C` for some scalar `c`, or `[C, L_n]`.  Then the Lie
algebra `Q` with these generators and relations has a representation of `Q × Q` on `Space` in
which `(L_m, 0)` acts as `ℓ_m`, `(0, L_m)` acts as `ℓ̄_m`, and `C` acts as zero. -/
theorem exists_rep (rels : Set (FreeLieAlgebra ℂ (Option ℤ)))
    (hrels : ∀ r ∈ rels,
      (∃ (m n : ℤ) (c : ℂ), r = ⁅of ℂ (some m), of ℂ (some n)⁆ -
        ((m - n : ℤ) : ℂ) • of ℂ (some (m + n)) - c • of ℂ none) ∨
      ∃ n : ℤ, r = ⁅of ℂ (none : Option ℤ), of ℂ (some n)⁆)
    (h hbar : ℝ) :
    ∃ ρ :
        (FreeLieAlgebra ℂ (Option ℤ) ⧸ LieSubmodule.lieSpan ℂ (FreeLieAlgebra ℂ (Option ℤ)) rels) ×
        (FreeLieAlgebra ℂ (Option ℤ) ⧸ LieSubmodule.lieSpan ℂ (FreeLieAlgebra ℂ (Option ℤ)) rels)
          →ₗ⁅ℂ⁆ Module.End ℂ Space,
      (∀ m : ℤ, ρ (LieSubmodule.Quotient.mk (of ℂ (some m)), 0) = vectorField h m) ∧
      (∀ m : ℤ, ρ (0, LieSubmodule.Quotient.mk (of ℂ (some m))) = vectorFieldBar hbar m) ∧
      ρ (LieSubmodule.Quotient.mk (of ℂ none), 0) = 0 ∧
      ρ (0, LieSubmodule.Quotient.mk (of ℂ none)) = 0 := by
  let f : Option ℤ → Module.End ℂ Space := fun o => o.elim 0 (vectorField h)
  let g : Option ℤ → Module.End ℂ Space := fun o => o.elim 0 (vectorFieldBar hbar)
  have hf : ∀ r ∈ rels, lift ℂ f r = 0 := by
    intro r hr
    rcases hrels r hr with ⟨m, n, c, rfl⟩ | ⟨n, rfl⟩
    · have e : ⁅vectorField h m, vectorField h n⁆ = ((m - n : ℤ) : ℂ) • vectorField h (m + n) :=
        vectorField_comm h m n
      simp only [map_sub, map_smul, LieHom.map_lie, lift_of_apply, f, Option.elim_some,
        Option.elim_none, smul_zero, e]
      rw [sub_self]
      exact sub_self (0 : Module.End ℂ Space)
    · simp only [LieHom.map_lie, lift_of_apply, f, Option.elim_some, Option.elim_none]
      exact end_zero_lie _
  have hg : ∀ r ∈ rels, lift ℂ g r = 0 := by
    intro r hr
    rcases hrels r hr with ⟨m, n, c, rfl⟩ | ⟨n, rfl⟩
    · have e : ⁅vectorFieldBar hbar m, vectorFieldBar hbar n⁆ =
          ((m - n : ℤ) : ℂ) • vectorFieldBar hbar (m + n) :=
        vectorFieldBar_comm hbar m n
      simp only [map_sub, map_smul, LieHom.map_lie, lift_of_apply, g, Option.elim_some,
        Option.elim_none, smul_zero, e]
      rw [sub_self]
      exact sub_self (0 : Module.End ℂ Space)
    · simp only [LieHom.map_lie, lift_of_apply, g, Option.elim_some, Option.elim_none]
      exact end_zero_lie _
  have hfg : ∀ x y, ⁅f x, g y⁆ = 0 := by
    intro x y
    cases x with
    | none => exact end_zero_lie _
    | some m =>
      cases y with
      | none => exact end_lie_zero _
      | some n => exact vectorField_vectorFieldBar_comm h hbar m n
  have hcomm : ∀ x y, ⁅liftQuot rels f hf x, liftQuot rels g hg y⁆ = 0 := by
    intro x y
    induction x using Quotient.inductionOn' with | _ a => ?_
    induction y using Quotient.inductionOn' with | _ b => ?_
    exact lie_lift_lift_eq_zero f g hfg a b
  refine ⟨LieHom.coprodOfLieEqZero (liftQuot rels f hf) (liftQuot rels g hg) hcomm,
    fun m => ?_, fun m => ?_, ?_, ?_⟩
  · rw [LieHom.coprodOfLieEqZero_apply, map_zero, add_zero, liftQuot_mk_of]
    rfl
  · rw [LieHom.coprodOfLieEqZero_apply, map_zero, zero_add, liftQuot_mk_of]
    rfl
  · rw [LieHom.coprodOfLieEqZero_apply, map_zero, add_zero, liftQuot_mk_of]
    rfl
  · rw [LieHom.coprodOfLieEqZero_apply, map_zero, zero_add, liftQuot_mk_of]
    rfl

end Rep

end WittDensity
