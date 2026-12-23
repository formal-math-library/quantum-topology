/-
Completion of a quotient of a monoid algebra over formal power series.
-/
import Canon.Lemmas.Skein.RelatorAlgebra
import Mathlib.RingTheory.AdicCompletion.Exactness
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Completion of a quotient of a monoid algebra over formal power series

Let `G` be a monoid, written as a product, and `K` a commutative monoid, written as a sum, in the
applications the isotopy classes of links and the exponents of central variables.  The combinations
of elements of `G` with coefficients in `k⟦h⟧[K]` are dense in the formal power series with
coefficients in the algebra of `G × K`.  So the `h`-adic completion of the quotient of these
combinations by a submodule of relators that is stable under translation is the quotient of the
formal power series by the closure of that submodule.

## Main definition

* `Skein.RelatorAlgebra.toSeries`: a combination as a formal power series.

## Main result

* `Skein.RelatorAlgebra.exists_quotient_addEquiv_adicCompletion`
-/

open PowerSeries

noncomputable section

namespace Skein.RelatorAlgebra

variable {k G K : Type*} [CommRing k] [Monoid G] [AddCommMonoid K]

section ToSeries

private theorem commute_map_C (p : k⟦X⟧) (a : MonoidAlgebra k G) :
    Commute (PowerSeries.map (algebraMap k (MonoidAlgebra k G)) p) (PowerSeries.C a) := by
  ext1 i
  rw [coeff_mul_C, coeff_C_mul, coeff_map, Algebra.commutes]

/-- A combination of elements of `G` with coefficients in `k⟦h⟧[K]` as a formal power series with
coefficients in the algebra of `G × K`. -/
def toSeries : MonoidAlgebra (AddMonoidAlgebra k⟦X⟧ K) G →+*
    (MonoidAlgebra k (G × Multiplicative K))⟦X⟧ :=
  MonoidAlgebra.liftNCRingHom
    (AddMonoidAlgebra.liftNCRingHom
      (PowerSeries.map (algebraMap k (MonoidAlgebra k (G × Multiplicative K))))
      ((PowerSeries.C : MonoidAlgebra k (G × Multiplicative K) →+* _).toMonoidHom.comp
        ((MonoidAlgebra.of k (G × Multiplicative K)).comp (MonoidHom.inr G (Multiplicative K))))
      fun p _ => commute_map_C p _)
    ((PowerSeries.C : MonoidAlgebra k (G × Multiplicative K) →+* _).toMonoidHom.comp
      ((MonoidAlgebra.of k (G × Multiplicative K)).comp (MonoidHom.inl G (Multiplicative K))))
    fun r g => by
      induction r using AddMonoidAlgebra.induction_linear with
      | zero => rw [map_zero]; exact Commute.zero_left _
      | add x y hx hy => rw [map_add]; exact hx.add_left hy
      | single m p =>
        rw [AddMonoidAlgebra.liftNCRingHom_single]
        refine (commute_map_C p _).mul_left ?_
        exact Commute.map (f := PowerSeries.C) (by
          simp [Commute, SemiconjBy, MonoidAlgebra.single_mul_single])

theorem coeff_toSeries_single (g : G) (m : K) (p : k⟦X⟧) (i : ℕ) :
    coeff i (toSeries (.single g (.single m p))) = .single (g, .ofAdd m) (coeff i p) := by
  simp [toSeries]

/-- The coefficients of the formal power series of a combination. -/
theorem coeff_toSeries (x : MonoidAlgebra (AddMonoidAlgebra k⟦X⟧ K) G) (g : G) (m : K) (i : ℕ) :
    (coeff i (toSeries x)).coeff (g, .ofAdd m) = coeff i ((x.coeff g).coeff m) := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single g' r =>
    induction r using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [MonoidAlgebra.single_add, hx, hy]
    | single m' p =>
      rw [coeff_toSeries_single, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single]
      by_cases hg : g' = g
      · subst hg
        by_cases hm : m' = m
        · simp [hm]
        · simp [hm]
      · simp [hg]

theorem toSeries_smul (n : ℕ) (x : MonoidAlgebra (AddMonoidAlgebra k⟦X⟧ K) G) :
    toSeries ((.single 0 X ^ n : AddMonoidAlgebra k⟦X⟧ K) • x) = X ^ n * toSeries x := by
  have h : toSeries (algebraMap (AddMonoidAlgebra k⟦X⟧ K) (MonoidAlgebra _ G) (.single 0 X)) =
      (X : (MonoidAlgebra k (G × Multiplicative K))⟦X⟧) := by
    simp [toSeries, ← Prod.one_eq_mk, ← MonoidAlgebra.one_def]
  rw [Algebra.smul_def, map_mul, map_pow, map_pow, h]

/-- The multiples of `h ^ n` are the combinations whose series has order at least `n`. -/
theorem X_pow_dvd_toSeries_iff (n : ℕ) (x : MonoidAlgebra (AddMonoidAlgebra k⟦X⟧ K) G) :
    X ^ n ∣ toSeries x ↔ ∃ y, x = (.single 0 X ^ n : AddMonoidAlgebra k⟦X⟧ K) • y := by
  constructor
  · intro h
    have hx : ∀ g m, X ^ n ∣ (x.coeff g).coeff m := fun g m => by
      rw [X_pow_dvd_iff]
      intro i hi
      rw [← coeff_toSeries, X_pow_dvd_iff.1 h i hi]
      rfl
    let d : k⟦X⟧ →+ k⟦X⟧ :=
      { toFun := fun p => PowerSeries.mk fun i => coeff (i + n) p
        map_zero' := by ext; simp
        map_add' := fun p q => by ext; simp }
    have hd : ∀ p, X ^ n ∣ p → X ^ n * d p = p := by
      rintro _ ⟨q, rfl⟩
      congr 1
      ext i
      simp [d, coeff_X_pow_mul]
    refine ⟨.ofCoeff (x.coeff.mapRange (fun r => .ofCoeff (r.coeff.mapRange d (map_zero d)))
      (by simp)), ?_⟩
    ext g m : 4
    rw [AddMonoidAlgebra.single_pow, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      smul_zero, AddMonoidAlgebra.coeff_single_zero_mul]
    exact (hd _ (hx g m)).symm
  · rintro ⟨y, rfl⟩
    exact ⟨_, toSeries_smul n y⟩

/-- Every formal power series agrees with a combination up to any order. -/
theorem exists_X_pow_dvd_sub_toSeries (p : (MonoidAlgebra k (G × Multiplicative K))⟦X⟧) (n : ℕ) :
    ∃ x, X ^ n ∣ p - toSeries x := by
  let S := (toSeries (k := k) (G := G) (K := K)).rangeS
  have hC : ∀ a, PowerSeries.C a ∈ S := fun a => by
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | single g c =>
      refine ⟨.single g.1 (.single g.2.toAdd (PowerSeries.C c)), ?_⟩
      ext1 i
      rw [coeff_toSeries_single, coeff_C, coeff_C]
      split
      · rfl
      · simp
  have hX : X ∈ S := ⟨_, by simpa using toSeries_smul (k := k) (G := G) (K := K) 1 1⟩
  obtain ⟨x, hx⟩ := sum_mem (t := Finset.range n) (f := fun i => PowerSeries.C (coeff i p) * X ^ i)
    fun i _ => mul_mem (hC (coeff i p)) (pow_mem hX i)
  refine ⟨x, ?_⟩
  rw [hx, X_pow_dvd_iff]
  intro j hj
  rw [map_sub, map_sum, Finset.sum_eq_single j]
  · rw [coeff_C_mul_X_pow, if_pos rfl, sub_self]
  · intro i _ hij
    rw [coeff_C_mul_X_pow, if_neg hij.symm]
  · exact fun h => absurd (Finset.mem_range.2 hj) h

end ToSeries

section Completion

variable {R A : Type*} [CommRing R] [Ring A]

private theorem mem_span_singleton_pow_smul_top {M : Type*} [AddCommGroup M] [Module R M]
    {h : R} {n : ℕ} {y : M} :
    y ∈ (Ideal.span {h} ^ n • ⊤ : Submodule R M) ↔ ∃ z, y = h ^ n • z := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp [eq_comm]

/-- Let `t` send a module `F` into formal power series, densely and so that the multiples of
`h ^ n` are the elements of order at least `n`.  Then the `h`-adic completion of `F ⧸ N` is the
quotient of the power series by the closure of `N`. -/
theorem exists_addMonoidHom_adicCompletion {F : Type*} [AddCommGroup F] [Module R F] (h : R)
    (N : Submodule R F) (t : F →+ A⟦X⟧) (hdiv : ∀ n f, X ^ n ∣ t f ↔ ∃ g, f = h ^ n • g)
    (hdense : ∀ p n, ∃ f, X ^ n ∣ p - t f) :
    ∃ Φ : A⟦X⟧ →+ AdicCompletion (Ideal.span {h}) (F ⧸ N), Function.Surjective Φ ∧
      (∀ p n f, X ^ n ∣ p - t f → (Φ p).val n = Submodule.Quotient.mk (N.mkQ f)) ∧
      ∀ p, Φ p = 0 ↔ ∀ n, ∃ y ∈ N, X ^ n ∣ p - t y := by
  choose r hr using hdense
  have hq : ∀ p n f, X ^ n ∣ p - t f → ∀ f', X ^ n ∣ p - t f' →
      (Submodule.Quotient.mk (N.mkQ f) :
        (F ⧸ N) ⧸ (Ideal.span {h} ^ n • ⊤ : Submodule R (F ⧸ N))) =
        Submodule.Quotient.mk (N.mkQ f') := fun p n f hf f' hf' => by
    obtain ⟨g, hg⟩ := (hdiv n (f - f')).1 (by
      rw [map_sub, show t f - t f' = (p - t f') - (p - t f) by abel]
      exact dvd_sub hf' hf)
    rw [Submodule.Quotient.eq, mem_span_singleton_pow_smul_top, ← map_sub, hg]
    exact ⟨N.mkQ g, map_smul _ _ _⟩
  let Φ : A⟦X⟧ →+ AdicCompletion (Ideal.span {h}) (F ⧸ N) :=
    { toFun := fun p => ⟨fun n => Submodule.Quotient.mk (N.mkQ (r p n)), fun {m n} hmn =>
        hq p m _ ((pow_dvd_pow _ hmn).trans (hr p n)) _ (hr p m)⟩
      map_zero' := AdicCompletion.ext fun n => (hq 0 n _ (hr 0 n) 0 (by simp)).trans (by simp)
      map_add' := fun p q => AdicCompletion.ext fun n =>
        (hq (p + q) n _ (hr _ n) (r p n + r q n) (by
          rw [map_add, add_sub_add_comm]
          exact dvd_add (hr p n) (hr q n))).trans (by simp; rfl) }
  have hΦ : ∀ p n f, X ^ n ∣ p - t f → (Φ p).val n = Submodule.Quotient.mk (N.mkQ f) :=
    fun p n f hf => hq p n _ (hr p n) f hf
  refine ⟨Φ, fun y => ?_, hΦ, fun p => ?_⟩
  · obtain ⟨z, rfl⟩ := AdicCompletion.map_surjective (Ideal.span {h}) N.mkQ_surjective y
    induction z using AdicCompletion.induction_on with
    | _ f =>
      have hf : ∀ m n, m ≤ n → X ^ m ∣ t (f n) - t (f m) := fun m n hmn => by
        rw [← map_sub, hdiv, ← mem_span_singleton_pow_smul_top]
        exact SModEq.sub_mem.1 (f.2 hmn).symm
      refine ⟨PowerSeries.mk fun i => coeff i (t (f (i + 1))), AdicCompletion.ext fun n => ?_⟩
      rw [hΦ _ n (f n)]
      · rfl
      · rw [X_pow_dvd_iff]
        intro i hi
        rw [map_sub, coeff_mk, ← neg_sub, ← map_sub,
          X_pow_dvd_iff.1 (hf (i + 1) n hi) i i.lt_succ_self, neg_zero]
  · rw [AdicCompletion.ext_iff]
    refine forall_congr' fun n => ?_
    rw [hΦ p n _ (hr p n), AdicCompletion.val_zero_apply, Submodule.Quotient.mk_eq_zero,
      mem_span_singleton_pow_smul_top]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨z, rfl⟩ := N.mkQ_surjective z
      refine ⟨r p n - h ^ n • z, ?_, ?_⟩
      · rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hz, map_smul, sub_self]
      · rw [map_sub, ← sub_add]
        exact dvd_add (hr p n) ((hdiv n _).2 ⟨z, rfl⟩)
    · rintro ⟨y, hy, e⟩
      obtain ⟨g, hg⟩ := (hdiv n (r p n - y)).1 (by
        rw [map_sub, show t (r p n) - t y = (p - t y) - (p - t (r p n)) by abel]
        exact dvd_sub e (hr p n))
      refine ⟨N.mkQ g, ?_⟩
      rw [← map_smul, ← hg, map_sub, N.mkQ_apply y, (Submodule.Quotient.mk_eq_zero N).2 hy,
        sub_zero]

/-- **Completion of a quotient of a monoid algebra.**  Let `t` send the monoid algebra of `G` into
formal power series, densely and so that the multiples of `h ^ n` are the elements of order at
least `n`, and let `N` be a submodule that is stable under translation.  The closure of `N` in the
power series is a two-sided ideal, and the quotient by it is the `h`-adic completion of the
quotient of the monoid algebra by `N`. -/
theorem exists_quotient_addEquiv_adicCompletion (h : R) (t : MonoidAlgebra R G →+* A⟦X⟧)
    (hdiv : ∀ n x, X ^ n ∣ t x ↔ ∃ y, x = h ^ n • y) (hdense : ∀ p n, ∃ x, X ^ n ∣ p - t x)
    (N : Submodule R (G →₀ R)) (hl : ∀ (g : G) x, x ∈ N → Finsupp.mapDomain (g * ·) x ∈ N)
    (hr : ∀ (g : G) x, x ∈ N → Finsupp.mapDomain (· * g) x ∈ N) :
    ∃ (J : Ideal A⟦X⟧) (_ : J.IsTwoSided)
      (Ψ : A⟦X⟧ ⧸ J ≃+ AdicCompletion (Ideal.span {h}) ((G →₀ R) ⧸ N)),
      (∀ p, p ∈ J ↔ ∀ n, ∃ y ∈ N, X ^ n ∣ p - t (.ofCoeff y)) ∧
      (∀ x, Ψ (Ideal.Quotient.mk J (t x)) = AdicCompletion.of _ _ (N.mkQ x.coeff)) ∧
      ∀ (c : R) p, Ψ (Ideal.Quotient.mk J (t (algebraMap _ _ c)) * p) = c • Ψ p := by
  obtain ⟨Φ, hs, hv, hk⟩ := exists_addMonoidHom_adicCompletion h N
    (t.toAddMonoidHom.comp MonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom)
    (fun n f => by
      refine (hdiv n (.ofCoeff f)).trans ⟨?_, ?_⟩
      · rintro ⟨y, h⟩
        exact ⟨y.coeff, congrArg MonoidAlgebra.coeff h⟩
      · rintro ⟨y, rfl⟩
        exact ⟨.ofCoeff y, rfl⟩)
    fun p n => by
      obtain ⟨x, hx⟩ := hdense p n
      exact ⟨x.coeff, hx⟩
  have hJ : ∀ p, Φ p = 0 ↔ ∀ n, ∃ y ∈ N, X ^ n ∣ p - t (.ofCoeff y) := hk
  have hmul : ∀ (a b p q : A⟦X⟧) n, X ^ n ∣ p - a → X ^ n ∣ q - b → X ^ n ∣ p * q - a * b := by
    rintro a b p q n ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * q + a * d, ?_⟩
    rw [mul_add, ← mul_assoc, ← hc, ← mul_assoc, ← (commute_X_pow a n).eq, mul_assoc, ← hd,
      sub_mul, mul_sub, sub_add_sub_cancel]
  let J : Ideal A⟦X⟧ :=
    { carrier := {p | Φ p = 0}
      add_mem' := fun {a b} ha hb => by
        change Φ (a + b) = 0
        rw [map_add, show Φ a = 0 from ha, show Φ b = 0 from hb, add_zero]
      zero_mem' := map_zero Φ
      smul_mem' := fun q p hp => by
        refine (hJ _).2 fun n => ?_
        obtain ⟨y, hy, e⟩ := (hJ p).1 hp n
        obtain ⟨x, hx⟩ := hdense q n
        refine ⟨_, coeff_mul_mem_of_left N hl x (.ofCoeff y) hy, ?_⟩
        rw [MonoidAlgebra.ofCoeff_coeff, map_mul]
        exact hmul _ _ _ _ n hx e }
  have hT : J.IsTwoSided := ⟨fun {p} q hp => by
    refine (hJ _).2 fun n => ?_
    obtain ⟨y, hy, e⟩ := (hJ p).1 hp n
    obtain ⟨x, hx⟩ := hdense q n
    refine ⟨_, coeff_mul_mem_of_right N hr x (.ofCoeff y) hy, ?_⟩
    rw [MonoidAlgebra.ofCoeff_coeff, map_mul]
    exact hmul _ _ _ _ n e hx⟩
  let Ψ : A⟦X⟧ ⧸ J →+ AdicCompletion (Ideal.span {h}) ((G →₀ R) ⧸ N) :=
    QuotientAddGroup.lift J.toAddSubgroup Φ fun p hp => hp
  refine ⟨J, hT, AddEquiv.ofBijective Ψ ⟨?_, fun y => ?_⟩, hJ, fun x => ?_, fun c p => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro p hp
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
    exact Ideal.Quotient.eq_zero_iff_mem.2 hp
  · obtain ⟨p, rfl⟩ := hs y
    exact ⟨Ideal.Quotient.mk J p, rfl⟩
  · refine AdicCompletion.ext fun n => ?_
    exact hv _ n x.coeff (by simp)
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
    refine AdicCompletion.ext fun n => ?_
    obtain ⟨x, hx⟩ := hdense p n
    have hc : X ^ n ∣ t (algebraMap _ _ c) * p - t (.ofCoeff (c • x.coeff)) := by
      rw [← MonoidAlgebra.coeff_smul, MonoidAlgebra.ofCoeff_coeff, Algebra.smul_def, map_mul]
      exact hmul _ _ _ _ n (by simp) hx
    refine (hv _ n _ hc).trans ?_
    change _ = c • (Φ p).val n
    rw [hv p n x.coeff hx]
    rfl

end Completion

end Skein.RelatorAlgebra
