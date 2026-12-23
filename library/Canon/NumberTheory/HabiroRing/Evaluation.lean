import Canon.NumberTheory.HabiroRing.Basic
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.PowerSeries.Trunc


noncomputable section

open Polynomial

namespace HabiroRing

section FormalEval

variable {R : Type*} [CommRing R]

def evalIdeal (α : R) (n : ℕ) : Ideal R := Ideal.span {aeval α (qPochhammer ℤ n)}

def evalCompletionSubring (α : R) : Subring (∀ n : ℕ, R ⧸ evalIdeal α n) where
  carrier := {f | ∀ m n (h : m ≤ n), Ideal.Quotient.factor
    (show evalIdeal α n ≤ evalIdeal α m from
      Ideal.span_singleton_le_span_singleton.2 <| map_dvd (aeval α) <|
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.2 h)) (f n) = f m}
  one_mem' := fun m n h => by simp only [Pi.one_apply, map_one]
  mul_mem' := fun ha hb m n h => by simp only [Pi.mul_apply, map_mul, ha m n h, hb m n h]
  zero_mem' := fun m n h => by simp only [Pi.zero_apply, map_zero]
  add_mem' := fun ha hb m n h => by simp only [Pi.add_apply, map_add, ha m n h, hb m n h]
  neg_mem' := fun ha m n h => by simp only [Pi.neg_apply, map_neg, ha m n h]

abbrev EvalCompletion (α : R) : Type _ := evalCompletionSubring α

def formalEval (α : R) : HabiroRing →+* EvalCompletion α :=
  (RingHom.pi fun n => (Ideal.Quotient.lift (Ideal.span {qPochhammer ℤ n})
      ((Ideal.Quotient.mk (evalIdeal α n)).comp (aeval α).toRingHom) fun a ha => by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
        rw [RingHom.comp_apply, map_mul, map_mul]
        exact mul_eq_zero_of_right _
          (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))).comp
      ((Pi.evalRingHom _ n).comp (cyclotomicCompletionSubring ℤ).subtype)).codRestrict _
    fun f m n h => by
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f.1 n)
      simp only [RingHom.pi_apply, RingHom.comp_apply, Pi.evalRingHom_apply, Subring.coe_subtype]
      rw [← f.2 m n h, ← hp, Ideal.Quotient.factor_mk, Ideal.Quotient.lift_mk,
        Ideal.Quotient.lift_mk, RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.factor_mk]

abbrev ComplexEvalCompletion (α : ℂ) : Type :=
  EvalCompletion (⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ : Algebra.adjoin ℤ {α})

def formalEvalComplex (α : ℂ) : HabiroRing →+* ComplexEvalCompletion α := formalEval _

end FormalEval

section Ohtsuki

variable {S : Type*} [CommRing S]

def evalAdic (x : S) : PowerSeries ℤ →+* AdicCompletion (Ideal.span {x}) S :=
  AdicCompletion.liftRingHom _ (fun n =>
    { toFun := fun φ => Ideal.Quotient.mk _ (aeval x (PowerSeries.trunc (n + 1) φ))
      map_one' := by rw [PowerSeries.trunc_one, map_one, map_one]
      map_mul' := fun φ ψ => by
        have key (p : ℤ[X]) : aeval x (PowerSeries.trunc (n + 1) (p : PowerSeries ℤ)) -
            aeval x p ∈ Ideal.span {x} ^ n := by
          obtain ⟨r, hr⟩ : X ^ (n + 1) ∣ p - PowerSeries.trunc (n + 1) (p : PowerSeries ℤ) :=
            Polynomial.X_pow_dvd_iff.2 fun d hd => by
              simp only [coeff_sub, PowerSeries.coeff_trunc, if_pos hd, Polynomial.coeff_coe,
                sub_self]
          rw [← neg_sub, ← map_sub, hr, map_mul, map_pow, aeval_X, Ideal.span_singleton_pow]
          exact neg_mem
            (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 (pow_dvd_pow x n.le_succ)))
        rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← PowerSeries.trunc_trunc_mul_trunc,
          ← Polynomial.coe_mul]
        exact key _
      map_zero' := by rw [map_zero, map_zero, map_zero]
      map_add' := fun φ ψ => by rw [map_add, map_add, map_add] })
    fun {m n} hle => RingHom.ext fun φ => by
      have key (p : ℤ[X]) : aeval x (PowerSeries.trunc (m + 1) (p : PowerSeries ℤ)) -
          aeval x p ∈ Ideal.span {x} ^ m := by
        obtain ⟨r, hr⟩ : X ^ (m + 1) ∣ p - PowerSeries.trunc (m + 1) (p : PowerSeries ℤ) :=
          Polynomial.X_pow_dvd_iff.2 fun d hd => by
            simp only [coeff_sub, PowerSeries.coeff_trunc, if_pos hd, Polynomial.coeff_coe,
              sub_self]
        rw [← neg_sub, ← map_sub, hr, map_mul, map_pow, aeval_X, Ideal.span_singleton_pow]
        exact neg_mem
          (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 (pow_dvd_pow x m.le_succ)))
      simp only [RingHom.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        Ideal.Quotient.factor_mk]
      rw [Ideal.Quotient.eq, ← PowerSeries.trunc_trunc_of_le φ (Nat.succ_le_succ hle), ← neg_sub]
      exact neg_mem (key _)

def evalOhtsuki (ζ : CommGroup.torsion ℂˣ) : PowerSeries ℤ →+* AdicCompletion
    (Ideal.span {(⟨((ζ : ℂˣ) : ℂ), Algebra.self_mem_adjoin_singleton ℤ _⟩ :
      Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)}) - 1}) (Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)}) :=
  evalAdic _

end Ohtsuki

section Deriv

private abbrev derivDepth (k n : ℕ) : ℕ := n * (n + 1) ^ (k + 1)

private def hasseDerivComponent (k n : ℕ) :
    (ℤ[X] ⧸ Ideal.span {qPochhammer ℤ (derivDepth k n)}) →ₗ[ℤ]
      ℤ[X] ⧸ Ideal.span {qPochhammer ℤ n} :=
  (Submodule.liftQ ((Ideal.span {qPochhammer ℤ (derivDepth k n)}).restrictScalars ℤ)
      ((Ideal.Quotient.mkₐ ℤ _).toLinearMap ∘ₗ Polynomial.hasseDeriv k) fun x hx => by
        have hdvd : qPochhammer ℤ n ^ (k + 1) ∣ qPochhammer ℤ (derivDepth k n) := by
          classical
          obtain ⟨g, hg⟩ : ∃ g : ℕ × ℕ → ℕ, ∀ ti, g ti + 1 = (ti.2 + 1) * (n + 1) ^ (ti.1 + 1) :=
            ⟨fun ti => (ti.2 + 1) * (n + 1) ^ (ti.1 + 1) - 1, fun ti =>
              Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity))⟩
          have key : ∀ a b j j', j < n → a < b →
              (j + 1) * (n + 1) ^ (a + 1) < (j' + 1) * (n + 1) ^ (b + 1) :=
            fun a b j j' hj hab => by
            have h1 : (j + 1) * (n + 1) ^ (a + 1) < (n + 1) * (n + 1) ^ (a + 1) :=
              Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
            have h2 : (n + 1) * (n + 1) ^ (a + 1) ≤ (n + 1) ^ (b + 1) := by
              rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
            exact lt_of_lt_of_le h1 (h2.trans (Nat.le_mul_of_pos_left _ (by omega)))
          set s := Finset.range (k + 1) ×ˢ Finset.range n with hs
          have hinj : Set.InjOn g s := by
            rintro ⟨t, i⟩ hti ⟨t', i'⟩ hti' h
            simp only [hs, Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
              at hti hti'
            have h' : (i + 1) * (n + 1) ^ (t + 1) = (i' + 1) * (n + 1) ^ (t' + 1) :=
              (hg (t, i)).symm.trans ((congrArg (· + 1) h).trans (hg (t', i')))
            rcases lt_trichotomy t t' with htt | rfl | htt
            · exact absurd h' (key t t' i i' hti.2 htt).ne
            · have := Nat.eq_of_mul_eq_mul_right (by positivity) h'
              simp only [Prod.mk.injEq, true_and]; omega
            · exact absurd h' (key t' t i' i hti'.2 htt).ne'
          have e1 : qPochhammer ℤ n ^ (k + 1) = ∏ ti ∈ s, (1 - X ^ (ti.2 + 1) : ℤ[X]) := by
            simp only [hs, Finset.prod_product, qPochhammer, Finset.prod_const, Finset.card_range]
          have e2 :
              ∏ ti ∈ s, (1 - X ^ (ti.2 + 1) : ℤ[X]) ∣ ∏ ti ∈ s, (1 - X ^ (g ti + 1) : ℤ[X]) :=
            Finset.prod_dvd_prod_of_dvd _ _ fun ti _ => by
              rw [hg, pow_mul]; exact one_sub_dvd_one_sub_pow _ _
          have e3 :
              ∏ ti ∈ s, (1 - X ^ (g ti + 1) : ℤ[X]) = ∏ j ∈ s.image g, (1 - X ^ (j + 1) : ℤ[X]) :=
            (Finset.prod_image (f := fun j => (1 - X ^ (j + 1) : ℤ[X])) hinj).symm
          have e4 : s.image g ⊆ Finset.range (derivDepth k n) := fun j hj => by
            obtain ⟨⟨t, i⟩, hti, rfl⟩ := Finset.mem_image.1 hj
            simp only [hs, Finset.mem_product, Finset.mem_range] at hti
            have h1 : g (t, i) + 1 = (i + 1) * (n + 1) ^ (t + 1) := hg (t, i)
            have h2 : (i + 1) * (n + 1) ^ (t + 1) ≤ n * (n + 1) ^ (k + 1) :=
              Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
            rw [Finset.mem_range, derivDepth]; omega
          rw [e1]
          exact e2.trans
            (e3 ▸ Finset.prod_dvd_prod_of_subset _ _ (fun j => (1 - X ^ (j + 1) : ℤ[X])) e4)
        have hmem (I : Ideal ℤ[X]) (j : ℕ) :
            ∀ y ∈ I ^ (j + 1), Polynomial.hasseDeriv j y ∈ I := by
          induction j using Nat.strong_induction_on with
          | _ j ih =>
            intro x hx
            rw [pow_succ'] at hx
            refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun y z hy hz => ?_)
            · rw [hasseDeriv_mul]
              refine Ideal.sum_mem _ fun ij hij => ?_
              rw [Finset.mem_antidiagonal] at hij
              rcases Nat.eq_zero_or_pos ij.1 with h | h
              · rw [h, hasseDeriv_zero']; exact Ideal.mul_mem_right _ _ ha
              · exact Ideal.mul_mem_left _ _
                  (ih ij.2 (by omega) b (Ideal.pow_le_pow_right (by omega) hb))
            · rw [map_add]; exact add_mem hy hz
        refine LinearMap.mem_ker.2 <| Ideal.Quotient.eq_zero_iff_mem.2 <|
          hmem _ k x ?_
        rw [Ideal.span_singleton_pow]
        exact Ideal.span_singleton_le_span_singleton.2 hdvd hx) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv ℤ _).symm.toLinearMap



private theorem hasseDerivComponent_mk (k n : ℕ) (p : ℤ[X]) :
    hasseDerivComponent k n (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (Polynomial.hasseDeriv k p) := rfl



def hasseDeriv (k : ℕ) : HabiroRing →+ HabiroRing where
  toFun f := ⟨fun n => hasseDerivComponent k n (f.1 (derivDepth k n)), fun m n h => by
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f.1 (derivDepth k n))
    beta_reduce
    rw [← f.2 (derivDepth k m) (derivDepth k n)
        (Nat.mul_le_mul h (Nat.pow_le_pow_left (by omega) _)),
      ← hp, Ideal.Quotient.factor_mk, hasseDerivComponent_mk, hasseDerivComponent_mk,
      Ideal.Quotient.factor_mk]⟩
  map_zero' := Subtype.ext <| funext fun n => map_zero (hasseDerivComponent k n)
  map_add' f g := Subtype.ext <| funext fun n => map_add (hasseDerivComponent k n) _ _

def derivative : Derivation ℤ HabiroRing HabiroRing where
  toLinearMap := (hasseDeriv 1).toIntLinearMap
  map_one_eq_zero' := Subtype.ext <| funext fun n => by
    change hasseDerivComponent 1 n (Ideal.Quotient.mk _ 1) = 0
    rw [hasseDerivComponent_mk, hasseDeriv_one', derivative_one, map_zero]
  leibniz' f g := Subtype.ext <| funext fun n => by
    have hle : n ≤ derivDepth 1 n := Nat.le_mul_of_pos_right n (by positivity)
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f.1 (derivDepth 1 n))
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (g.1 (derivDepth 1 n))
    have hf : f.1 n = Ideal.Quotient.mk _ p := by rw [← f.2 n _ hle, ← hp]; rfl
    have hg : g.1 n = Ideal.Quotient.mk _ r := by rw [← g.2 n _ hle, ← hr]; rfl
    change hasseDerivComponent 1 n (f.1 _ * g.1 _) = f.1 n * hasseDerivComponent 1 n (g.1 _) +
      g.1 n * hasseDerivComponent 1 n (f.1 _)
    rw [← hp, ← hr, hf, hg, ← map_mul, hasseDerivComponent_mk, hasseDerivComponent_mk,
      hasseDerivComponent_mk, hasseDeriv_one', hasseDeriv_one', hasseDeriv_one', derivative_mul,
      ← map_mul, ← map_mul, ← map_add, add_comm, mul_comm p, mul_comm r]

end Deriv

section TwoPoint

variable {A : Type*} [CommRing A]

def twoPointIdeal (a b : A) (ij : ℕ × ℕ) : Ideal A[X] :=
  Ideal.span {(X - C a) ^ ij.1} ⊔ Ideal.span {(X - C b) ^ ij.2}

def twoPointCompletionSubring (a b : A) :
    Subring (∀ ij : ℕ × ℕ, A[X] ⧸ twoPointIdeal a b ij) where
  carrier := {f | ∀ ij kl : ℕ × ℕ, ∀ h : ij ≤ kl, Ideal.Quotient.factor
    (show twoPointIdeal a b kl ≤ twoPointIdeal a b ij from
      sup_le_sup (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h.1))
        (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h.2))) (f kl) = f ij}
  one_mem' := fun m n h => by simp only [Pi.one_apply, map_one]
  mul_mem' := fun ha hb m n h => by simp only [Pi.mul_apply, map_mul, ha m n h, hb m n h]
  zero_mem' := fun m n h => by simp only [Pi.zero_apply, map_zero]
  add_mem' := fun ha hb m n h => by simp only [Pi.add_apply, map_add, ha m n h, hb m n h]
  neg_mem' := fun ha m n h => by simp only [Pi.neg_apply, map_neg, ha m n h]

abbrev TwoPointCompletion (a b : A) : Type _ := twoPointCompletionSubring a b

def toTwoPointCompletion (a b : A) : A[X] →+* TwoPointCompletion a b :=
  (RingHom.pi fun ij => Ideal.Quotient.mk (twoPointIdeal a b ij)).codRestrict _
    fun f ij kl h => by simp only [RingHom.pi_apply, Ideal.Quotient.factor_mk]

private def twoPointExpansion (a b : A) (y : A[X]) (e : ℕ × ℕ → ℕ) (he : Monotone e)
    (hy : ∀ ij, Ideal.span {y ^ e ij} ≤ twoPointIdeal a b ij) :
    PowerSeries A →+* TwoPointCompletion a b :=
  have key (m : ℕ) (p : A[X]) :
      aeval y (PowerSeries.trunc m (p : PowerSeries A)) - aeval y p ∈ Ideal.span {y ^ m} := by
    obtain ⟨r, hr⟩ : X ^ m ∣ p - PowerSeries.trunc m (p : PowerSeries A) :=
      Polynomial.X_pow_dvd_iff.2 fun d hd => by
        simp only [coeff_sub, PowerSeries.coeff_trunc, if_pos hd, Polynomial.coeff_coe, sub_self]
    rw [← neg_sub, ← map_sub, hr, map_mul, map_pow, aeval_X]
    exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  (RingHom.pi fun ij =>
    { toFun := fun φ => Ideal.Quotient.mk (twoPointIdeal a b ij)
        (aeval y (PowerSeries.trunc (e ij) φ))
      map_one' := by
        rw [← map_one (Ideal.Quotient.mk _), ← map_one (aeval (R := A) y), Ideal.Quotient.eq]
        exact hy ij (Polynomial.coe_one (R := A) ▸ key (e ij) 1)
      map_mul' := fun φ ψ => by
        rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← PowerSeries.trunc_trunc_mul_trunc,
          ← Polynomial.coe_mul]
        exact hy ij (key _ _)
      map_zero' := by rw [map_zero, map_zero, map_zero]
      map_add' := fun φ ψ => by rw [map_add, map_add, map_add] }).codRestrict _
    fun φ ij kl h => by
      simp only [RingHom.pi_apply, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        Ideal.Quotient.factor_mk]
      rw [Ideal.Quotient.eq, ← PowerSeries.trunc_trunc_of_le φ (he h), ← neg_sub]
      exact neg_mem (hy ij (key _ _))

def twoPointExpansionFst (a b : A) : PowerSeries A →+* TwoPointCompletion a b :=
  twoPointExpansion a b (X - C a) Prod.fst monotone_fst fun _ => le_sup_left

def twoPointExpansionSnd (a b : A) : PowerSeries A →+* TwoPointCompletion a b :=
  twoPointExpansion a b (X - C b) Prod.snd monotone_snd fun _ => le_sup_right

abbrev TaylorRing (ζ ξ : CommGroup.torsion ℂˣ) : Type :=
  TwoPointCompletion
    (⟨((ζ : ℂˣ) : ℂ), Algebra.subset_adjoin (Set.mem_insert _ _)⟩ :
      Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ), ((ξ : ℂˣ) : ℂ)})
    (⟨((ξ : ℂˣ) : ℂ), Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩ :
      Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ), ((ξ : ℂˣ) : ℂ)})

end TwoPoint

def ord (n : ℕ) (f : HabiroRing) : ℕ∞ :=
  emultiplicity (toCyclotomicCompletion ℤ (cyclotomic n ℤ)) f

end HabiroRing
