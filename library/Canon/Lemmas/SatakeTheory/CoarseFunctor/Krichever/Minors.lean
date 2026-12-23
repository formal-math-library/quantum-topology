import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.StableIdeal
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LaurentSeries

/-!
# Determinants of sections of a bundle with connection

The sections of a bundle on a punctured curve are tuples of Laurent series, and they represent all
tuples modulo series with bounded poles.  So some determinant of sections has a simple leading term,
and the functions on the punctured curve are finite modulo the ideal of all determinants.  A
connection keeps this ideal, and in characteristic zero an ideal with a connection and a finite
quotient is everything.  So the determinants of sections generate the unit ideal.

## Main results

* `SatakeTheory.CoarseFunctor.eq_top_of_isIntegral_quotient`: ideals with a connection.
* `SatakeTheory.CoarseFunctor.span_det_eq_top`: determinants of sections.
-/

open LaurentSeries

attribute [local instance 2000] HahnSeries.instAlgebra

namespace SatakeTheory.CoarseFunctor

/-- **Ideals with a connection.**  An ideal kept by derivations is everything if the functions whose
derivatives generate the unit ideal are integral modulo it. -/
theorem eq_top_of_isIntegral_quotient {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra ℚ S] {I : Ideal S} {d : ι → Derivation R S S} (hd : ∀ i, ∀ s ∈ I, d i s ∈ I)
    {f : ι → S} (hf : ∀ i, IsIntegral R (Ideal.Quotient.mk I (f i)))
    (htop : Ideal.span (Set.range fun i => d i (f i)) = ⊤) : I = ⊤ := by
  refine Ideal.radical_eq_top.1 (eq_top_iff.2 (htop ▸ Ideal.span_le.2 ?_))
  rintro _ ⟨i, rfl⟩
  have hrad : ∀ s ∈ I.radical, d i s ∈ I.radical := fun s =>
    map_mem_radical ((d i).restrictScalars ℤ) (hd i)
  -- the derivatives of an equation of `f i` modulo the radical
  have key : ∀ (n : ℕ) (P : Polynomial R), P.natDegree ≤ n → IsUnit (algebraMap R S (P.coeff n)) →
      Polynomial.aeval (f i) P * d i (f i) ∈ I.radical → d i (f i) ∈ I.radical := by
    intro n
    induction n with
    | zero =>
      intro P hP hu h
      rw [Polynomial.eq_C_of_natDegree_le_zero hP, Polynomial.aeval_C] at h
      exact (Ideal.unit_mul_mem_iff_mem _ hu).1 h
    | succ n ih =>
      intro P hP hu h
      refine ih P.derivative (P.natDegree_derivative_le.trans (by omega)) ?_ ?_
      · rw [Polynomial.coeff_derivative, map_mul]
        refine hu.mul ?_
        rw [← Nat.cast_succ, map_natCast, ← map_natCast (algebraMap ℚ S)]
        exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 n.succ_ne_zero)).map _
      · have h₁ := I.radical.mul_mem_left (d i (f i)) (hrad _ h)
        have h₂ := I.radical.mul_mem_left (d i (d i (f i))) h
        refine (Ideal.radical_isRadical I) ⟨3, ?_⟩
        convert I.radical.mul_mem_left (Polynomial.aeval (f i) P.derivative ^ 2)
          (I.radical.sub_mem h₁ h₂) using 1
        rw [(d i).leibniz, Derivation.map_aeval]
        simp only [smul_eq_mul]
        ring
  obtain ⟨P, hP, hP'⟩ := hf i
  refine key P.natDegree P le_rfl ?_ (I.radical.mul_mem_right _ (Ideal.le_radical ?_))
  · rw [hP.coeff_natDegree, map_one]
    exact isUnit_one
  · exact Ideal.Quotient.eq_zero_iff_mem.1
      ((Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ R I) (f i) P).symm.trans hP')

/-- The derivative of a determinant. -/
theorem derivation_det {A n : Type*} [CommRing A] [Fintype n] [DecidableEq n] {D : A →+ A}
    (hD : ∀ a b, D (a * b) = a • D b + b • D a) (v : n → n → A) :
    D (Matrix.of v).det = ∑ k, (Matrix.of (Function.update v k fun j => D (v k j))).det := by
  have hprod : ∀ (s : Finset n) (a : n → A),
      D (∏ i ∈ s, a i) = ∑ k ∈ s, ∏ i ∈ s, Function.update a k (D (a k)) i := by
    intro s a
    induction s using Finset.induction with
    | empty => simpa using hD 1 1
    | insert b s hb ih =>
      rw [Finset.prod_insert hb, hD, ih, Finset.sum_insert hb, smul_eq_mul, smul_eq_mul,
        Finset.mul_sum, add_comm, Finset.prod_insert hb, Function.update_self, mul_comm (D (a b))]
      congr 1
      · refine congrArg (· * _) (Finset.prod_congr rfl fun i hi => ?_)
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hb)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.prod_insert hb, Function.update_of_ne (ne_of_mem_of_not_mem hk hb).symm]
  have hdet : ∀ w : n → n → A, (Matrix.of w).det =
      ∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, w i (σ i) := fun w => by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    rfl
  simp_rw [hdet]
  rw [map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.smul_sum, Units.smul_def, map_zsmul, hprod]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => Finset.prod_congr rfl fun i _ => ?_)
  obtain rfl | hi := eq_or_ne i k
  · rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]

section LaurentSeries

variable {R : Type*} [CommRing R]

/-- A Laurent series without exponents below `a` is a shifted power series. -/
theorem exists_single_mul_eq {x : R⸨X⸩} {a : ℤ} (h : ∀ i < a, x.coeff i = 0) :
    ∃ p : PowerSeries R, HahnSeries.single a 1 * (p : R⸨X⸩) = x ∧
      PowerSeries.constantCoeff p = x.coeff a := by
  refine ⟨PowerSeries.mk fun m => x.coeff (m + a), ?_, by simp⟩
  ext i
  rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split_ifs with hi
  · exact (h i (by omega)).symm
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.1 hi), sub_add_cancel]

/-- The leading term of a shifted power series. -/
theorem coeff_single_mul_coe (p : PowerSeries R) (a : ℤ) :
    (∀ i < a, (HahnSeries.single a 1 * (p : R⸨X⸩)).coeff i = 0) ∧
      (HahnSeries.single a 1 * (p : R⸨X⸩)).coeff a = PowerSeries.constantCoeff p := by
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe, if_pos (by omega)]
  · rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe, sub_self, if_neg (lt_irrefl _)]
    simp

/-- The leading term of a product. -/
theorem coeff_mul_of_lt {x y : R⸨X⸩} {a b : ℤ} (hx : ∀ i < a, x.coeff i = 0)
    (hy : ∀ i < b, y.coeff i = 0) :
    (∀ i < a + b, (x * y).coeff i = 0) ∧ (x * y).coeff (a + b) = x.coeff a * y.coeff b := by
  obtain ⟨p, rfl, hp⟩ := exists_single_mul_eq hx
  obtain ⟨q, rfl, hq⟩ := exists_single_mul_eq hy
  have h : HahnSeries.single a 1 * (p : R⸨X⸩) * (HahnSeries.single b 1 * (q : R⸨X⸩)) =
      HahnSeries.single (a + b) 1 * ((p * q : PowerSeries R) : R⸨X⸩) := by
    rw [mul_mul_mul_comm, HahnSeries.single_mul_single, one_mul, PowerSeries.coe_mul]
  rw [h, ← hp, ← hq, ← map_mul]
  exact coeff_single_mul_coe _ _

/-- The leading term of a determinant whose rows start like those of a multiple of the identity. -/
theorem coeff_det {n : Type*} [Fintype n] [DecidableEq n] {v : n → n → R⸨X⸩} {N : ℤ}
    (h₀ : ∀ i j, ∀ m < N, (v i j).coeff m = 0)
    (h₁ : ∀ i j, (v i j).coeff N = if i = j then 1 else 0) :
    (∀ m < Fintype.card n * N, (Matrix.of v).det.coeff m = 0) ∧
      (Matrix.of v).det.coeff (Fintype.card n * N) = 1 := by
  choose p hp hp' using fun i j => exists_single_mul_eq (h₀ i j)
  have hv : (Matrix.of v).det = HahnSeries.single (Fintype.card n * N) 1 *
      (((Matrix.of p).det : PowerSeries R) : R⸨X⸩) := by
    have : Matrix.of v = HahnSeries.single N (1 : R) •
        (HahnSeries.ofPowerSeries ℤ R).mapMatrix (Matrix.of p) :=
      Matrix.ext fun i j => (hp i j).symm
    rw [this, Matrix.det_smul, ← RingHom.map_det, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
  have hd : PowerSeries.constantCoeff (Matrix.of p).det = 1 := by
    rw [RingHom.map_det, ← Matrix.det_one (n := n)]
    exact congrArg Matrix.det (Matrix.ext fun i j => (hp' i j).trans ((h₁ i j).trans
      Matrix.one_apply.symm))
  have h := coeff_single_mul_coe (Matrix.of p).det (Fintype.card n * N)
  rwa [← hv, hd] at h

end LaurentSeries

/-- **Determinants of sections.**  `S` are the functions on a punctured curve and `Λ` the sections
of a bundle with trivial determinant, which represent all classes modulo the series with exponents
in `J`.  If both are kept by vector fields, the determinants of the sections generate the unit
ideal. -/
theorem span_det_eq_top {R n ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype n] [DecidableEq n]
    {J : n → Set ℤ} {M : ℤ} (hJ : ∀ i, ∀ m ∈ J i, -M ≤ m) {Λ : Submodule R (n → R⸨X⸩)}
    (hΛ : ∀ w : n → R⸨X⸩, ∃ v ∈ Λ, ∀ i, ∀ m ∉ J i, (v i).coeff m = (w i).coeff m)
    {S : Subalgebra R R⸨X⸩}
    (hS : ∀ N : ℤ, ∃ F : Submodule R R⸨X⸩, F.FG ∧ (∀ s ∈ F, s ∈ S) ∧
      ∀ s ∈ S, (∀ m < N, s.coeff m = 0) → s ∈ F)
    (hS' : ∀ m ≤ -M, ∃ s ∈ S, s.coeff m = 1 ∧ ∀ i < m, s.coeff i = 0)
    (hdet : ∀ v : n → n → R⸨X⸩, (∀ i, v i ∈ Λ) → (Matrix.of v).det ∈ S)
    {D : ι → Derivation R R⸨X⸩ R⸨X⸩} (hDS : ∀ i, ∀ s ∈ S, D i s ∈ S)
    (hDΛ : ∀ i, ∀ v ∈ Λ, (fun j => D i (v j)) ∈ Λ) {f : ι → S}
    (hf : Ideal.span (Set.range fun i => (⟨D i (f i), hDS i _ (f i).2⟩ : S)) = ⊤) :
    Ideal.span {s : S | ∃ v : n → n → R⸨X⸩, (∀ i, v i ∈ Λ) ∧ (s : R⸨X⸩) = (Matrix.of v).det} =
      ⊤ := by
  set I := Ideal.span {s : S | ∃ v : n → n → R⸨X⸩, (∀ i, v i ∈ Λ) ∧
    (s : R⸨X⸩) = (Matrix.of v).det}
  let : Algebra ℚ S := ((algebraMap R S).comp (algebraMap ℚ R)).toAlgebra
  let d (i : ι) : Derivation R S S := Derivation.mk'
    { toFun := fun s => ⟨D i s, hDS i _ s.2⟩
      map_add' := fun s t => Subtype.ext (map_add (D i) _ _)
      map_smul' := fun r s => Subtype.ext ((D i).map_smul r (s : R⸨X⸩)) }
    fun s t => Subtype.ext ((D i).leibniz _ _)
  have hd : ∀ i, ∀ s ∈ I, d i s ∈ I := fun i s hs => by
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨v, hv, hs⟩ := hs
      have hu : ∀ k l, Function.update v k (fun j => D i (v k j)) l ∈ Λ := fun k l => by
        obtain rfl | hl := eq_or_ne l k
        · rw [Function.update_self]
          exact hDΛ i _ (hv l)
        · rw [Function.update_of_ne hl]
          exact hv l
      have : d i s = ∑ k, ⟨_, hdet _ (hu k)⟩ := Subtype.ext (by
        rw [AddSubmonoidClass.coe_finsetSum]
        exact (congrArg (D i) hs).trans
          (derivation_det (D := (D i).toLinearMap.toAddMonoidHom) (D i).leibniz v))
      rw [this]
      exact sum_mem fun k _ => Ideal.subset_span ⟨_, hu k, rfl⟩
    | zero => rw [map_zero]; exact I.zero_mem
    | add s t _ _ hs ht => rw [map_add]; exact I.add_mem hs ht
    | smul a s hs' hs =>
      rw [smul_eq_mul, (d i).leibniz]
      exact I.add_mem (I.mul_mem_left _ hs) (I.mul_mem_right _ hs')
  -- a determinant with a simple leading term
  obtain ⟨N, hN⟩ : ∃ N : ℤ, M < N := ⟨M + 1, lt_add_one M⟩
  obtain ⟨s₀, hs₀, h₀, h₁⟩ : ∃ s₀ ∈ I, (∀ m < -(Fintype.card n * N), (s₀ : R⸨X⸩).coeff m = 0) ∧
      (s₀ : R⸨X⸩).coeff (-(Fintype.card n * N)) = 1 := by
    choose v hv hv' using fun i : n => hΛ fun j => if i = j then HahnSeries.single (-N) 1 else 0
    have hJ' : ∀ j, ∀ m < -M, m ∉ J j := fun j m hm hj => (hJ j m hj).not_gt hm
    have := coeff_det (v := v) (N := -N) (fun i j m hm => ?_) fun i j => ?_
    · rw [mul_neg] at this
      exact ⟨⟨_, hdet v hv⟩, Ideal.subset_span ⟨v, hv, rfl⟩, this⟩
    · rw [hv' i j m (hJ' j m (by omega))]
      split_ifs
      · exact HahnSeries.coeff_single_of_ne hm.ne
      · rfl
    · rw [hv' i j _ (hJ' j _ (by omega))]
      split_ifs
      · exact HahnSeries.coeff_single_same _ _
      · rfl
  -- every function has bounded poles modulo the determinants
  have hrep : ∀ (p : ℕ) (x : S), (∀ m < -(Fintype.card n * N) - M - p, (x : R⸨X⸩).coeff m = 0) →
      ∃ y : S, (∀ m < -(Fintype.card n * N) - M, (y : R⸨X⸩).coeff m = 0) ∧ x - y ∈ I := by
    intro p
    induction p with
    | zero => exact fun x hx => ⟨x, fun m hm => hx m (by simpa using hm), by simp⟩
    | succ p ih =>
      intro x hx
      obtain ⟨u, hu, hu₁, hu₀⟩ := hS' (-M - (p + 1)) (by omega)
      have h := coeff_mul_of_lt hu₀ h₀
      rw [hu₁, h₁, one_mul] at h
      let c := (x : R⸨X⸩).coeff (-M - (p + 1) + -(Fintype.card n * N))
      have hc : ∀ m < -(Fintype.card n * N) - M - p,
          ((x - c • (⟨u, hu⟩ * s₀) : S) : R⸨X⸩).coeff m = 0 := fun m hm => by
        rw [AddSubgroupClass.coe_sub, HahnSeries.coeff_sub]
        change (x : R⸨X⸩).coeff m - c * (u * (s₀ : R⸨X⸩)).coeff m = 0
        obtain hm | rfl := (show m ≤ -M - (p + 1) + -(Fintype.card n * N) by omega).lt_or_eq
        · rw [hx m (by push_cast; omega), h.1 m hm, mul_zero, sub_zero]
        · rw [h.2, mul_one, sub_self]
      obtain ⟨y, hy, hxy⟩ := ih _ hc
      have := I.add_mem hxy (Submodule.smul_of_tower_mem I c (I.mul_mem_left ⟨u, hu⟩ hs₀))
      exact ⟨y, hy, by rwa [sub_right_comm, sub_add_cancel] at this⟩
  have : Module.Finite R (S ⧸ I) := by
    obtain ⟨F, hF, hFS, hF'⟩ := hS (-(Fintype.card n * N) - M)
    let l : S →ₗ[R] R⸨X⸩ := S.val.toLinearMap
    have hfg : (F.comap l).FG := by
      refine Submodule.fg_of_fg_map_injective l Subtype.val_injective ?_
      rwa [Submodule.map_comap_eq_of_le fun s hs => ⟨⟨s, hFS s hs⟩, rfl⟩]
    suffices h : (F.comap l).map (Ideal.Quotient.mkₐ R I).toLinearMap = ⊤ from ⟨h ▸ hfg.map _⟩
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy, hxy⟩ := hrep (-(Fintype.card n * N) - M - (x : R⸨X⸩).order).toNat x fun m hm =>
      HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    exact ⟨y, hF' y y.2 hy, (Ideal.Quotient.eq.2 hxy).symm⟩
  exact eq_top_of_isIntegral_quotient hd (fun i => Algebra.IsIntegral.isIntegral _) hf

end SatakeTheory.CoarseFunctor
