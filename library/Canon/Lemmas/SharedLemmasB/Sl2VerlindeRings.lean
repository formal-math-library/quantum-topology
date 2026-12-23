/-
The Verlinde ring of the Cartan datum of type A₁ multiplies by the truncated Clebsch–Gordan rule.
-/
import Canon.Lemmas.RingTheory.ChebyshevQuotient
import Canon.Lemmas.Verlinde.TypeA1Class
import Canon.RingTheory.Sl2VerlindeRing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# The two descriptions of the Verlinde ring of `sl₂`

The Verlinde ring of a simple Lie algebra is a ring of functions on the weights of a level.  For
`sl₂` at level `k` it is the quotient of `ℤ[X]` by the Chebyshev polynomial `S_{k+1}`, and its
classes `V_0, …, V_k` are a basis with which it is the ring given by the truncated Clebsch–Gordan
rule.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `SharedLemmasB.Sl2Verlinde.exists_basis_isSl2VerlindeRing`: the comparison.
-/

noncomputable section

open Polynomial Polynomial.Chebyshev QuantumGroup.CartanDatum

namespace SharedLemmasB.Sl2Verlinde

variable (k : ℕ)

/-- The weights of `sl₂` of level at most `k`. -/
abbrev Weight : Type := {σ // σ ∈ Verlinde.levelWeights (typeA 1) k}

variable {k}

/-- The angle of a weight of `sl₂` at level `k`. -/
def angle (σ : Weight k) : ℝ := Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 2)

/-- The angle of a weight has a sine that is not zero. -/
theorem sin_angle_ne_zero (σ : Weight k) : Real.sin (angle σ) ≠ 0 :=
  (Verlinde.TypeA1.sin_angle_pos k σ.2).ne'

/-- The values of the Chebyshev polynomials `S` at `2 cos x`, for the angle `x` of a weight. -/
theorem eval₂_S (σ : Weight k) (n : ℤ) :
    (S ℤ n).eval₂ (Int.castRingHom ℂ) ((2 * Real.cos (angle σ) : ℝ) : ℂ) =
      ((Real.sin ((n + 1) * angle σ) / Real.sin (angle σ) : ℝ) : ℂ) := by
  have h : (S ℝ n).eval (2 * Real.cos (angle σ)) =
      Real.sin ((n + 1) * angle σ) / Real.sin (angle σ) := by
    rw [eq_div_iff (sin_angle_ne_zero σ), S_two_mul_real_cos]
  rw [← h, ← map_S (Int.castRingHom ℝ), eval_map, ← Complex.ofRealHom_eq_coe,
    ← Complex.ofRealHom_eq_coe, hom_eval₂]
  exact congrArg (fun f => eval₂ f _ _) (RingHom.ext_int _ _)

/-- The values at `2 cos x`, for the angle `x` of a weight, on the quotient by `S_{k+1}`. -/
def evalAt (σ : Weight k) : AdjoinRoot (S ℤ ((k : ℤ) + 1)) →+* ℂ :=
  AdjoinRoot.lift (Int.castRingHom ℂ) ((2 * Real.cos (angle σ) : ℝ) : ℂ) (by
    have hpos : ((k : ℝ) + 2) ≠ 0 := by positivity
    have e : ((((k : ℤ) + 1 : ℤ) : ℝ) + 1) * angle σ = ((σ.1 0 + 1 : ℤ) : ℝ) * Real.pi := by
      rw [angle]
      push_cast
      field_simp
      ring
    rw [eval₂_S, e, Real.sin_int_mul_pi, zero_div, Complex.ofReal_zero])

/-- The class of a polynomial has its values at these numbers. -/
theorem evalAt_mk (σ : Weight k) (p : ℤ[X]) :
    evalAt σ (AdjoinRoot.mk _ p) =
      p.eval₂ (Int.castRingHom ℂ) ((2 * Real.cos (angle σ) : ℝ) : ℂ) :=
  AdjoinRoot.lift_mk _ _

/-- The weights of level at most `k` are the numbers `0, …, k`. -/
def weight (i : Fin (k + 1)) : Weight k :=
  ⟨fun _ => (i : ℕ), (Verlinde.TypeA1.mem_levelWeights k _).2 ⟨Int.natCast_nonneg _,
    Int.ofNat_le.2 (Nat.lt_succ_iff.1 i.2)⟩⟩

/-- Different weights have different numbers `2 cos x`. -/
theorem two_mul_cos_injective :
    Function.Injective fun i : Fin (k + 1) => ((2 * Real.cos (angle (weight i)) : ℝ) : ℂ) := by
  intro i j h
  have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hm : ∀ i : Fin (k + 1), angle (weight i) ∈ Set.Icc 0 Real.pi := fun i => by
    have hi : ((i : ℕ) : ℝ) + 1 ≤ (k : ℝ) + 2 := by
      have : ((i : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 i.2
      linarith
    have e : angle (weight i) = Real.pi * ((((i : ℕ) : ℝ) + 1) / ((k : ℝ) + 2)) := by
      rw [angle, mul_div_assoc]
      rfl
    rw [e]
    exact ⟨by positivity, mul_le_of_le_one_right Real.pi_pos.le ((div_le_one hpos).2 hi)⟩
  have h1 := Real.injOn_cos (hm i) (hm j) (by
    have := Complex.ofReal_injective h
    linarith)
  rw [angle, angle, div_left_inj' hpos.ne', mul_right_inj' Real.pi_ne_zero, add_left_inj] at h1
  have h2 : (((i : ℕ) : ℤ) : ℝ) = (((j : ℕ) : ℤ) : ℝ) := h1
  exact Fin.ext (by exact_mod_cast h2)

/-- An element of the quotient whose values vanish at all weights is zero. -/
theorem eq_zero_of_evalAt {y : AdjoinRoot (S ℤ ((k : ℤ) + 1))}
    (h : ∀ σ : Weight k, evalAt σ y = 0) : y = 0 := by
  have hmonic : (S ℤ ((k : ℤ) + 1)).Monic := mod_cast ClebschGordanRing.monic_S (k + 1)
  have hdeg : (S ℤ ((k : ℤ) + 1)).natDegree = k + 1 :=
    mod_cast ClebschGordanRing.natDegree_S (k + 1)
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
  rw [AdjoinRoot.mk_eq_zero, ← modByMonic_eq_zero_iff_dvd hmonic]
  set r := p %ₘ S ℤ ((k : ℤ) + 1) with hr
  have hrp : AdjoinRoot.mk (S ℤ ((k : ℤ) + 1)) r = AdjoinRoot.mk _ p := by
    conv_rhs => rw [← modByMonic_add_div p (S ℤ ((k : ℤ) + 1)), map_add, map_mul,
      AdjoinRoot.mk_self, zero_mul, add_zero]
  have hlt : r.natDegree < k + 1 := by
    rw [← hdeg]
    refine natDegree_modByMonic_lt p hmonic fun h1 => ?_
    rw [h1, natDegree_one] at hdeg
    omega
  refine (map_injective (Int.castRingHom ℂ) Int.cast_injective).eq_iff.1 ?_
  rw [Polynomial.map_zero]
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (two_mul_cos_injective (k := k))
    (fun i => ?_) (natDegree_map_le.trans_lt (by rwa [Fintype.card_fin]))
  rw [eval_map, ← evalAt_mk, hrp, h]

variable (k)

/-- The algebra of functions on the weights of level at most `k`. -/
abbrev Functions : Type :=
  CommFrobAlgCat.ofTraces fun σ : Weight k => (Verlinde.projectorTrace (typeA 1) k σ : ℂ)

/-- The functions that belong to the elements of the quotient by `S_{k+1}`. -/
def toFunctions : AdjoinRoot (S ℤ ((k : ℤ) + 1)) →+* Functions k :=
  RingHom.pi fun σ : Weight k => evalAt σ

/-- The polynomial `S_n` belongs to the class of the representation of highest weight `n`. -/
theorem toFunctions_mk_S (n : ℕ) :
    toFunctions k (AdjoinRoot.mk _ (S ℤ (n : ℤ))) =
      Verlinde.simpleClass (typeA 1) k fun _ => (n : ℤ) := by
  funext σ
  exact ((evalAt_mk σ _).trans (eval₂_S σ n)).trans (Verlinde.TypeA1.simpleClass_apply k n σ).symm

/-- The quotient by `S_{k+1}` is the Verlinde ring of `sl₂`. -/
theorem range_toFunctions : (toFunctions k).range = Verlinde.ring (typeA 1) k := by
  obtain ⟨b, hb⟩ := exists_basis_mk_S k
  refine le_antisymm ?_ (Subring.closure_le.2 ?_)
  · rintro _ ⟨y, rfl⟩
    rw [← b.sum_repr y, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_zsmul, hb, toFunctions_mk_S]
    exact zsmul_mem (Subring.subset_closure (Set.mem_image_of_mem _
      (Finset.mem_coe.2 (weight i).2))) _
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h0, -⟩ := (Verlinde.TypeA1.mem_levelWeights k x).1 hx
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
    refine ⟨AdjoinRoot.mk _ (S ℤ (n : ℤ)), ?_⟩
    rw [toFunctions_mk_S]
    congr 1
    funext i
    rw [Subsingleton.elim i 0, hn]

/-- **The Verlinde ring of the Cartan datum of `sl₂` at level `k` is the ring with the truncated
Clebsch–Gordan rule**, with the classes of the simple representations as basis. -/
theorem exists_basis_isSl2VerlindeRing :
    ∃ V : Module.Basis (Fin (k + 1)) ℤ (Verlinde.ring (typeA 1) k),
      (∀ i, (V i : Functions k) = Verlinde.simpleClass (typeA 1) k fun _ => ((i : ℕ) : ℤ)) ∧
        IsSl2VerlindeRing k V id := by
  obtain ⟨b, hb⟩ := exists_basis_mk_S k
  have hinj : Function.Injective (toFunctions k) := (injective_iff_map_eq_zero _).2 fun y hy =>
    eq_zero_of_evalAt fun σ => congrFun hy σ
  let e : AdjoinRoot (S ℤ ((k : ℤ) + 1)) ≃+* Verlinde.ring (typeA 1) k :=
    (RingEquiv.ofBijective (toFunctions k).rangeRestrict
      ⟨fun a b h => hinj (congrArg Subtype.val h), (toFunctions k).rangeRestrict_surjective⟩).trans
      (RingEquiv.subringCongr (range_toFunctions k))
  have hV : ∀ i, b.map e.toAddEquiv.toIntLinearEquiv i = e (b i) := fun i => b.map_apply _ i
  refine ⟨b.map e.toAddEquiv.toIntLinearEquiv, fun i => ?_, ?_, fun _ => rfl, fun i j => ?_⟩
  · rw [hV, hb, ← toFunctions_mk_S]
    rfl
  · rw [hV, hb, Fin.val_zero, Nat.cast_zero, S_zero, map_one, map_one]
  · have hi := i.2
    have hj := j.2
    rw [hV, hV, ← map_mul, hb, hb, mk_S_mul_mk_S k (by omega) (by omega), map_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have := Finset.mem_Icc.1 hl
    rw [dif_pos (by omega), hV, hb]

end SharedLemmasB.Sl2Verlinde

end
