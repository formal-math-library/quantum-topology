import Canon.NumberTheory.HabiroRing.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic


noncomputable section

open Polynomial

namespace Nat

def Adjacent (m n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∃ e : ℤ, (m : ℚ) / n = (p : ℚ) ^ e

def IsAdjacencyLimitPoint (S : Set ℕ) (m : ℕ) : Prop :=
  {n ∈ S | m.Adjacent n}.Infinite

end Nat

namespace HabiroRing

def evalRootsOfUnity : HabiroRing →+* (CommGroup.torsion ℂˣ → ℂ) :=
  RingHom.pi fun ζ => (Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)}).val.toRingHom.comp (evalRootOfUnity ζ)

variable (ξ : CommGroup.torsion ℂˣ)

def rootOfUnityGen : Algebra.adjoin ℤ {((ξ : ℂˣ) : ℂ)} := ⟨_, Algebra.self_mem_adjoin_singleton ℤ _⟩

def taylorExpansion : HabiroRing →+* PowerSeries (Algebra.adjoin ℤ {((ξ : ℂˣ) : ℂ)}) :=
  have hr : 0 < orderOf (ξ : ℂˣ) := (ξ.2 : IsOfFinOrder (ξ : ℂˣ)).orderOf_pos
  have ha : rootOfUnityGen ξ ^ orderOf (ξ : ℂˣ) = 1 := Subtype.ext <| by
    rw [SubmonoidClass.coe_pow, rootOfUnityGen, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]; rfl
  have hdvd (n : ℕ) : (X : (Algebra.adjoin ℤ {((ξ : ℂˣ) : ℂ)})[X]) ^ n ∣
      aeval (X + C (rootOfUnityGen ξ)) (qPochhammer ℤ (n * orderOf (ξ : ℂˣ))) := by
    induction n with
    | zero => simp only [pow_zero, orderOf_submonoid, zero_mul, isUnit_one, IsUnit.dvd]
    | succ n ih =>
      have hq : qPochhammer ℤ (n * orderOf (ξ : ℂˣ) + orderOf (ξ : ℂˣ)) =
          qPochhammer ℤ (n * orderOf (ξ : ℂˣ)) * ∏ x ∈ Finset.range (orderOf (ξ : ℂˣ)),
            (1 - X ^ (n * orderOf (ξ : ℂˣ) + x + 1) : ℤ[X]) := Finset.prod_range_add _ _ _
      rw [Nat.succ_mul, hq, map_mul, pow_succ]
      refine mul_dvd_mul ih ((X_dvd_iff.2 ?_).trans (map_dvd _ (Finset.dvd_prod_of_mem
        (fun x => (1 - X ^ (n * orderOf (ξ : ℂˣ) + x + 1) : ℤ[X]))
        (Finset.mem_range.2 (Nat.sub_lt hr one_pos)))))
      rw [Nat.add_assoc, Nat.sub_add_cancel (by omega : 1 ≤ orderOf (ξ : ℂˣ)), ← Nat.succ_mul,
        coeff_zero_eq_eval_zero]
      simp only [map_sub, map_one, map_pow, aeval_X, eval_sub, eval_one, eval_pow, eval_add, eval_X,
        eval_C, zero_add, pow_mul', ha, one_pow, sub_self]
  RingHom.comp (AdicCompletion.ofAlgEquiv (Ideal.span {PowerSeries.X})).symm.toRingEquiv.toRingHom
    (AdicCompletion.liftRingHom _ (fun n =>
      (Ideal.Quotient.lift (Ideal.span {qPochhammer ℤ (n * orderOf (ξ : ℂˣ))})
        ((Ideal.Quotient.mk _).comp
          (coeToPowerSeries.ringHom.comp (aeval (X + C (rootOfUnityGen ξ))).toRingHom))
        fun p hp => by
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hp
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow,
            Ideal.mem_span_singleton]
          have h := map_dvd (coeToPowerSeries.ringHom (R := Algebra.adjoin ℤ {((ξ : ℂˣ) : ℂ)}))
            (dvd_mul_of_dvd_right (hdvd n) (aeval (X + C (rootOfUnityGen ξ)) c))
          rw [map_pow, coeToPowerSeries.ringHom_apply, Polynomial.coe_X, ← map_mul] at h
          exact h).comp
      ((Pi.evalRingHom _ (n * orderOf (ξ : ℂˣ))).comp (cyclotomicCompletionSubring ℤ).subtype))
    fun {m n} hle => RingHom.ext fun f => by
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f.1 (n * orderOf (ξ : ℂˣ)))
      have hm : f.1 (m * orderOf (ξ : ℂˣ)) = Ideal.Quotient.mk _ p := by
        rw [← f.2 _ (n * orderOf (ξ : ℂˣ)) (Nat.mul_le_mul_right _ hle), ← hp,
          Ideal.Quotient.factor_mk]
      simp only [RingHom.comp_apply, Pi.evalRingHom_apply, Subring.coe_subtype, hm, ← hp,
        Ideal.Quotient.lift_mk, Ideal.Quotient.factor_mk])

abbrev LeIndex (d : ℕ) : Type := {n : ℕ // 0 < n ∧ n.Coprime d}

def leIdeal (d : ℕ) (g : LeIndex d →₀ ℕ) : Ideal (Algebra.adjoin ℤ {(d : ℚ)⁻¹})[X] :=
  Ideal.span {g.prod fun n k => cyclotomic n.1 (Algebra.adjoin ℤ {(d : ℚ)⁻¹}) ^ k}

def leCompletionSubring (d : ℕ) :
    Subring (∀ g : LeIndex d →₀ ℕ, (Algebra.adjoin ℤ {(d : ℚ)⁻¹})[X] ⧸ leIdeal d g) where
  carrier := {f | ∀ g g' (h : g ≤ g'), Ideal.Quotient.factor
    (show leIdeal d g' ≤ leIdeal d g from Ideal.span_singleton_le_span_singleton.2 <|
      Finsupp.prod_dvd_prod_of_subset_of_dvd (Finsupp.support_mono h)
        fun n _ => pow_dvd_pow _ (h n)) (f g') = f g}
  one_mem' := fun m n h => by simp only [Pi.one_apply, map_one]
  mul_mem' := fun ha hb m n h => by simp only [Pi.mul_apply, map_mul, ha m n h, hb m n h]
  zero_mem' := fun m n h => by simp only [Pi.zero_apply, map_zero]
  add_mem' := fun ha hb m n h => by simp only [Pi.add_apply, map_add, ha m n h, hb m n h]
  neg_mem' := fun ha m n h => by simp only [Pi.neg_apply, map_neg, ha m n h]

abbrev LeCompletion (d : ℕ) : Type := leCompletionSubring d

def toLeCompletion (d : ℕ) : (Algebra.adjoin ℤ {(d : ℚ)⁻¹})[X] →+* LeCompletion d :=
  (RingHom.pi fun g => Ideal.Quotient.mk (leIdeal d g)).codRestrict _
    fun f g g' h => by simp only [RingHom.pi_apply, Ideal.Quotient.factor_mk]

def bblProduct (n : ℕ) : ℤ[X] := ∏ i ∈ Finset.range n, (1 + (-X) ^ (i + 1))

def bblCompletionSubring : Subring (∀ n : ℕ, ℤ[X] ⧸ Ideal.span {bblProduct n}) where
  carrier := {f | ∀ m n (h : m ≤ n), Ideal.Quotient.factor
    (show Ideal.span {bblProduct n} ≤ Ideal.span {bblProduct m} from
      Ideal.span_singleton_le_span_singleton.2 <|
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.2 h)) (f n) = f m}
  one_mem' := fun m n h => by simp only [Pi.one_apply, map_one]
  mul_mem' := fun ha hb m n h => by simp only [Pi.mul_apply, map_mul, ha m n h, hb m n h]
  zero_mem' := fun m n h => by simp only [Pi.zero_apply, map_zero]
  add_mem' := fun ha hb m n h => by simp only [Pi.add_apply, map_add, ha m n h, hb m n h]
  neg_mem' := fun ha m n h => by simp only [Pi.neg_apply, map_neg, ha m n h]

abbrev BBLCompletion : Type := bblCompletionSubring

def toBBLCompletion : ℤ[X] →+* BBLCompletion :=
  (RingHom.pi fun n => Ideal.Quotient.mk (Ideal.span {bblProduct n})).codRestrict _
    fun f m n h => by simp only [RingHom.pi_apply, Ideal.Quotient.factor_mk]

end HabiroRing

namespace PowerSeries

def lawrenceZagierChi (n : ℕ) : ℤ :=
  if n % 60 ∈ ({1, 11, 19, 29} : Finset ℕ) then 1
  else if n % 60 ∈ ({31, 41, 49, 59} : Finset ℕ) then -1 else 0

def lawrenceZagierSeries : PowerSeries ℤ :=
  mk fun k => if Nat.sqrt (120 * k + 1) * Nat.sqrt (120 * k + 1) = 120 * k + 1 then
    lawrenceZagierChi (Nat.sqrt (120 * k + 1)) else 0

end PowerSeries
