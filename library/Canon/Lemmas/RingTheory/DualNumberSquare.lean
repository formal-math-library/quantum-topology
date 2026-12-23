import Canon.Lemmas.RingTheory.ExactZeroDivisors
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The square of the dual numbers

The tensor square of the dual numbers `k[ε]` is the algebra of dual numbers over them.  In it the
difference and the sum of the two `ε` are an exact pair of zero divisors, and the difference
generates the kernel of the product.  So the dual numbers have infinite projective dimension over
their square.

## Main results

* `DualNumber.isPushout_square`
* `DualNumber.not_hasProjectiveDimensionLT_square`
-/

universe u

open CategoryTheory TrivSqZeroExt
open scoped DualNumber

noncomputable section

namespace DualNumber

variable (k : Type u) [CommRing k]

/-- The first map of the dual numbers to their square. -/
def squareInl : k[ε] →ₐ[k] k[ε][ε] := inlAlgHom k k[ε] k[ε]

/-- The second map of the dual numbers to their square. -/
def squareInr : k[ε] →ₐ[k] k[ε][ε] :=
  lift ⟨(Algebra.ofId k k[ε][ε], (ε : k[ε][ε])), eps_mul_eps,
    fun a => commute_eps_left (Algebra.ofId k k[ε][ε] a)⟩

/-- The product of the dual numbers. -/
def squareMul : k[ε][ε] →ₐ[k] k[ε] :=
  lift ⟨(AlgHom.id k k[ε], (ε : k[ε])), eps_mul_eps, fun a => commute_eps_left a⟩

variable {k}

/-- The product in coordinates. -/
theorem squareMul_apply (a : k[ε][ε]) : squareMul k a = a.fst + a.snd * ε := rfl

/-- The product restricts to the identity along the first map. -/
theorem squareMul_comp_squareInl : (squareMul k).comp (squareInl k) = AlgHom.id k _ :=
  AlgHom.ext fun a => by
    change squareMul k (inl a) = a
    rw [squareMul_apply, fst_inl, snd_inl, zero_mul, add_zero]

/-- The second map sends `ε` to the new `ε`. -/
theorem squareInr_eps : squareInr k ε = ε := lift_apply_eps _

/-- The product restricts to the identity along the second map. -/
theorem squareMul_comp_squareInr : (squareMul k).comp (squareInr k) = AlgHom.id k _ :=
  algHom_ext (by
    rw [AlgHom.comp_apply, squareInr_eps, squareMul_apply]
    simp)

/-- The dual numbers over the dual numbers are their tensor square. -/
theorem isPushout_square : IsPushout (P := CommAlgCat.of k k[ε][ε])
    (CommAlgCat.ofHom (Algebra.ofId k k[ε])) (CommAlgCat.ofHom (Algebra.ofId k k[ε]))
    (CommAlgCat.ofHom (squareInl k)) (CommAlgCat.ofHom (squareInr k)) := by
  refine ⟨⟨CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] k[ε][ε]) _ _)⟩,
    ⟨Limits.PushoutCocone.IsColimit.mk _ (fun s => CommAlgCat.ofHom (X := k[ε][ε])
      (lift ⟨(s.inl.hom, s.inr.hom (ε : k[ε])), ?_, fun a => mul_comm _ _⟩)) (fun s => ?_)
      (fun s => ?_) fun s m h₁ h₂ => ?_⟩⟩
  · exact (map_mul s.inr.hom ε ε).symm.trans ((congrArg _ eps_mul_eps).trans (map_zero _))
  · refine CommAlgCat.hom_ext (AlgHom.ext fun a => ?_)
    exact lift_apply_inl _ a
  · refine CommAlgCat.hom_ext (algHom_ext ?_)
    change lift _ (squareInr k ε) = _
    rw [squareInr_eps]
    exact lift_apply_eps _
  · refine CommAlgCat.hom_ext ((Equiv.symm_apply_eq (lift (A := k[ε]))).1
      (Subtype.ext (Prod.ext (congrArg CommAlgCat.Hom.hom h₁) ?_)))
    exact (congrArg m.hom squareInr_eps).symm.trans
      (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h₂) (ε : k[ε]))

/-- The difference of the two `ε`, which generates the kernel of the product. -/
abbrev epsSub (k : Type u) [CommRing k] : k[ε][ε] := ε - inl ε

/-- The sum of the two `ε`. -/
abbrev epsAdd (k : Type u) [CommRing k] : k[ε][ε] := ε + inl ε

/-- The multiples of the sum of the two `ε`. -/
theorem epsAdd_dvd {a : k[ε][ε]} (h : a.fst = a.snd * ε) : epsAdd k ∣ a :=
  ⟨inl a.snd, TrivSqZeroExt.ext (by simp [h, mul_comm]) (by simp)⟩

/-- The multiples of the difference of the two `ε`. -/
theorem epsSub_dvd {a : k[ε][ε]} (h : a.fst = -(a.snd * ε)) : epsSub k ∣ a :=
  ⟨inl a.snd, TrivSqZeroExt.ext (by simp [h, mul_comm]) (by simp)⟩

/-- The difference and the sum of the two `ε` have product zero. -/
theorem epsSub_mul_epsAdd : epsSub k * epsAdd k = 0 :=
  TrivSqZeroExt.ext (by simp) (by simp)

/-- The sum of the two `ε` generates the annihilator of their difference. -/
theorem mul_epsSub (a : k[ε][ε]) : a * epsSub k = 0 ↔ epsAdd k ∣ a := by
  refine ⟨fun h => epsAdd_dvd ?_, ?_⟩
  · have := congrArg snd h
    simpa [add_neg_eq_zero] using this
  · rintro ⟨b, rfl⟩
    exact (mul_right_comm (epsAdd k) b (epsSub k)).trans
      ((congrArg (· * b) ((mul_comm _ _).trans epsSub_mul_epsAdd)).trans (zero_mul b))

/-- The difference of the two `ε` generates the annihilator of their sum. -/
theorem mul_epsAdd (a : k[ε][ε]) : a * epsAdd k = 0 ↔ epsSub k ∣ a := by
  refine ⟨fun h => epsSub_dvd ?_, ?_⟩
  · have := congrArg snd h
    simpa [eq_neg_iff_add_eq_zero] using this
  · rintro ⟨b, rfl⟩
    exact (mul_right_comm (epsSub k) b (epsAdd k)).trans
      ((congrArg (· * b) epsSub_mul_epsAdd).trans (zero_mul b))

/-- The difference of the two `ε` is no multiple of its square. -/
theorem not_epsSub_mul_self_dvd [Nontrivial k] : ¬ epsSub k * epsSub k ∣ epsSub k := by
  rintro ⟨c, hc⟩
  have := congrArg (fst ∘ snd) hc
  simp at this

/-- The sum of the two `ε` is no multiple of its square. -/
theorem not_epsAdd_mul_self_dvd [Nontrivial k] : ¬ epsAdd k * epsAdd k ∣ epsAdd k := by
  rintro ⟨c, hc⟩
  have := congrArg (fst ∘ snd) hc
  simp at this

/-- The difference of the two `ε` generates the kernel of the product. -/
theorem squareMul_eq_zero (a : k[ε][ε]) : squareMul k a = 0 ↔ epsSub k ∣ a := by
  refine ⟨fun h => epsSub_dvd (eq_neg_of_add_eq_zero_left h), ?_⟩
  rintro ⟨b, rfl⟩
  have h : squareMul k (epsSub k) = 0 := by
    rw [squareMul_apply]
    simp
  exact (map_mul (squareMul k) (epsSub k) b).trans ((congrArg (· * _) h).trans (zero_mul _))

/-- **The dual numbers have infinite projective dimension over their square.** -/
theorem not_hasProjectiveDimensionLT_square [Nontrivial k] (n : ℕ) :
    ¬ HasProjectiveDimensionLT ((ModuleCat.restrictScalars (squareMul k).toRingHom).obj
      (ModuleCat.of k[ε] k[ε])) n :=
  ExactZeroDivisors.not_hasProjectiveDimensionLT_restrictScalars (R := k[ε][ε])
    (fun b => ⟨inl b, AlgHom.congr_fun squareMul_comp_squareInl b⟩) squareMul_eq_zero mul_epsSub
    mul_epsAdd not_epsSub_mul_self_dvd not_epsAdd_mul_self_dvd n

end DualNumber

end
