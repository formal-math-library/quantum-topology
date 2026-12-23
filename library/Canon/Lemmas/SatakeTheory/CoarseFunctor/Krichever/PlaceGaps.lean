/-
Gaps at a place of a curve field.
-/
import Canon.Lemmas.ClassicalLanglands.CurveBridge.AffineOpen
import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Scalar
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ExpansionResidue

/-!
# Gaps at a place

Let `P` be a place of a curve field and `e` the expansion of its elements in powers of a uniformiser
`π` at `P`.  The expansions of the functions regular at all other places have a complement in the
Laurent series which is spanned by powers of the variable, and for them Serre duality takes the
following form: a Laurent series orthogonal to all of them for the residue is the expansion of the
coefficient at `dπ` of a form regular at all other places.

## Main results

* `SatakeTheory.CoarseFunctor.finite_gaps`: almost every pole order occurs.
* `SatakeTheory.CoarseFunctor.exists_smul_D_mem_regularForms`: Serre duality for formal forms.
* `SatakeTheory.CoarseFunctor.exists_gaps_expansion`: the complement and its duality.
-/

open AlgebraicSet CurveField KaehlerDifferential LaurentSeries Module

namespace SatakeTheory.CoarseFunctor

/-- A functional on a subspace that kills its part in another subspace extends to one that kills
the other subspace. -/
theorem exists_extend_of_forall_mem {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {B D : Submodule k V} (φ : B →ₗ[k] k) (h : ∀ a : B, (a : V) ∈ D → φ a = 0) :
    ∃ μ : V →ₗ[k] k, (∀ a : B, μ a = φ a) ∧ ∀ a ∈ D, μ a = 0 := by
  obtain ⟨ψ, hψ⟩ : φ ∈ (D.mkQ ∘ₗ B.subtype).dualMap.range := by
    refine (LinearMap.range_dualMap_eq_dualAnnihilator_ker _).ge
      ((Submodule.mem_dualAnnihilator _).2 fun a ha => h a ?_)
    exact (Submodule.Quotient.mk_eq_zero D).1 ha
  exact ⟨ψ ∘ₗ D.mkQ, fun a => LinearMap.congr_fun hψ a, fun a ha => by
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero D).2 ha,
      map_zero]⟩

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {P : Place k K} {π : K} (hπ : ord P π = 1) {e : K →+* k⸨X⸩}
  (he : ∀ c, e (algebraMap k K c) = HahnSeries.C c)
  (hreg : ∀ f ∈ P.ring, ∀ n : ℤ, n < 0 → (e f).coeff n = 0) (heπ : e π = HahnSeries.single 1 1)

omit [Algebra k K] in
include heπ in
/-- The expansion of a power of the uniformiser. -/
theorem expansion_zpow (n : ℤ) : e (π ^ n) = HahnSeries.single n 1 := by
  rw [map_zpow₀, heπ]
  exact (RatFunc.single_zpow n).symm

include hπ hreg heπ

/-- The order of an expansion is the order at the place. -/
theorem order_expansion {f : K} (hf : f ≠ 0) : (e f).order = ord P f := by
  have hπ0 : π ≠ 0 := fun h => by simp [h] at hπ
  have hnonneg {g : K} (hg : g ≠ 0) (h : 0 ≤ ord P g) : 0 ≤ (e g).order := by
    by_contra hlt
    exact HahnSeries.coeff_order_eq_zero.not.2 ((map_ne_zero e).2 hg)
      (hreg g (mem_ring_of_ord_nonneg P h) _ (not_le.1 hlt))
  have hu : f * π ^ (-ord P f) ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ hπ0)
  have h0 := ord_mul_zpow_neg P hf hπ0 hπ
  have h1 := HahnSeries.order_mul ((map_ne_zero e).2 hu) ((map_ne_zero e).2 (inv_ne_zero hu))
  rw [← map_mul, mul_inv_cancel₀ hu, map_one, HahnSeries.order_one] at h1
  have h2 := hnonneg hu h0.ge
  have h3 := hnonneg (inv_ne_zero hu) (by rw [ord_inv, h0, neg_zero])
  rw [map_mul, expansion_zpow heπ, HahnSeries.order_mul ((map_ne_zero e).2 hf)
    (HahnSeries.single_ne_zero one_ne_zero), HahnSeries.order_single one_ne_zero] at h1 h2
  omega

variable [IsAlgClosed k] [IsCurveField k K]

include he in
/-- **Finitely many gaps**: almost every negative number is the order at the place of a function
regular elsewhere. -/
theorem finite_gaps : {m : ℤ | m < 0 ∧ ∀ f : K, (∀ Q : Place k K, Q ≠ P → f ∈ Q.ring) → f ≠ 0 →
    ord P f ≠ m}.Finite := by
  classical
  set G := {m : ℤ | m < 0 ∧ ∀ f : K, (∀ Q : Place k K, Q ≠ P → f ∈ Q.ring) → f ≠ 0 → ord P f ≠ m}
  have := finiteDimensional_H1_regular (k := k) (K := K)
  let ι : K →ₗ[k] H1 (regular : Place k K → Submodule k K) := Submodule.mkQ _ ∘ₗ
    (LinearMap.single k (fun _ : Place k K => K) P).codRestrict _ (single_mem_adeles_regular P)
  have hι (h : K) (h0 : ι h = 0) : ∃ f : K, (∀ Q : Place k K, Q ≠ P → f ∈ Q.ring) ∧
      h - f ∈ P.ring := by
    obtain ⟨b, hb, _, ⟨f, rfl⟩, hab⟩ := Submodule.mem_sup.1
      (Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 h0))
    have hb' (Q : Place k K) : (Pi.single P h : Place k K → K) Q - f ∈ Q.ring := by
      have h1 := congrFun hab Q
      rw [Pi.add_apply, diag_apply] at h1
      have h2 : (Pi.single P h : Place k K → K) Q - f = b Q := by
        rw [sub_eq_iff_eq_add]
        exact h1.symm
      rw [h2]
      exact mem_boundedAdeles.1 hb Q
    refine ⟨f, fun Q hQ => ?_, ?_⟩
    · have := hb' Q
      rw [Pi.single_eq_of_ne hQ, zero_sub] at this
      exact neg_mem_iff.1 this
    · simpa using hb' P
  have hlin : LinearIndependent k fun m : G => ι (π ^ (m : ℤ)) := by
    refine linearIndependent_iff'.2 fun s g hg => by_contra fun hne => ?_
    have hne' : (s.filter (g · ≠ 0)).Nonempty := by
      push Not at hne
      obtain ⟨i, hi, h0⟩ := hne
      exact ⟨i, Finset.mem_filter.2 ⟨hi, h0⟩⟩
    set m := (s.filter (g · ≠ 0)).min' hne'
    have hm := Finset.mem_filter.1 ((s.filter (g · ≠ 0)).min'_mem hne')
    obtain ⟨f, hf, hfP⟩ := hι (∑ i ∈ s, g i • π ^ (i : ℤ)) (by
      rw [map_sum, ← hg]
      exact Finset.sum_congr rfl fun i _ => map_smul ι _ _)
    have hcoeff (n : ℤ) (hn : n < 0) :
        (e f).coeff n = ∑ i ∈ s, if n = (i : ℤ) then g i else 0 := by
      have h1 := hreg _ hfP n hn
      rw [map_sub, HahnSeries.coeff_sub, sub_eq_zero] at h1
      rw [← h1, map_sum, HahnSeries.coeff_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul, he, expansion_zpow heπ, HahnSeries.C_mul_eq_smul,
        HahnSeries.coeff_smul, HahnSeries.coeff_single]
      simp
    have h1 : (e f).coeff (m : ℤ) ≠ 0 := by
      rw [hcoeff _ m.2.1, Finset.sum_eq_single m, if_pos rfl]
      · exact hm.2
      · exact fun i _ hi => if_neg fun h => hi (Subtype.ext h.symm)
      · exact fun h => absurd hm.1 h
    have hf0 : f ≠ 0 := by
      rintro rfl
      simp at h1
    refine m.2.2 f hf hf0 ?_
    rw [← order_expansion hπ hreg heπ hf0]
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h1) (not_lt.1 fun hlt => ?_)
    refine HahnSeries.coeff_order_eq_zero.not.2 ((map_ne_zero e).2 hf0) ?_
    rw [hcoeff _ (hlt.trans m.2.1)]
    refine Finset.sum_eq_zero fun i hi => ite_eq_right_iff.2 fun h => by_contra fun h0 => ?_
    have := (s.filter (g · ≠ 0)).min'_le i (Finset.mem_filter.2 ⟨hi, h0⟩)
    exact absurd (Subtype.coe_le_coe.2 this) (not_le.2 (h ▸ hlt))
  have := hlin.finite
  exact Set.toFinite _

variable [CharZero k]

include he in
/-- **Serre duality for formal forms**: a Laurent series `η` for which `η f dπ` has residue zero for
all functions `f` regular away from the place is the expansion of a function `h`, and `h dπ` is
regular away from the place. -/
theorem exists_smul_D_mem_regularForms {η : k⸨X⸩}
    (hη : ∀ f : K, (∀ Q : Place k K, Q ≠ P → f ∈ Q.ring) → (η * e f).coeff (-1) = 0) :
    ∃ h : K, e h = η ∧ ∀ Q : Place k K, Q ≠ P → h • D k K π ∈ regularForms Q := by
  classical
  let V := adeles (regular : Place k K → Submodule k K)
  let B : Submodule k V :=
    { carrier := {a | ∀ Q, Q ≠ P → a.1 Q ∈ Q.ring}
      add_mem' := fun ha hb Q hQ => add_mem (ha Q hQ) (hb Q hQ)
      zero_mem' := fun Q _ => zero_mem _
      smul_mem' := fun c a ha Q hQ => (regular Q).smul_mem c (ha Q hQ) }
  let φ : B →ₗ[k] k :=
    { toFun := fun a => (η * e (a.1.1 P)).coeff (-1)
      map_add' := fun a b => by
        change (η * e (a.1.1 P + b.1.1 P)).coeff (-1) = _
        rw [map_add, mul_add, HahnSeries.coeff_add]
      map_smul' := fun c a => by
        change (η * e (c • a.1.1 P)).coeff (-1) = _
        rw [Algebra.smul_def, map_mul, he, mul_left_comm, HahnSeries.C_mul_eq_smul,
          HahnSeries.coeff_smul]
        rfl }
  let δ : K →ₗ[k] V := (diag k K K).codRestrict _ (diag_mem_adeles isLatticeFamily_regular)
  obtain ⟨μ, hμ, hδ⟩ := exists_extend_of_forall_mem (D := δ.range) φ fun a ⟨f, hf⟩ => by
    have hf' (Q : Place k K) : f = a.1.1 Q := congrFun (congrArg Subtype.val hf) Q
    change (η * e (a.1.1 P)).coeff (-1) = 0
    rw [← hf' P]
    exact hη f fun Q hQ => hf' Q ▸ a.2 Q hQ
  have hμ' (a : V) (ha : ∀ Q, Q ≠ P → a.1 Q ∈ Q.ring) : μ a = (η * e (a.1 P)).coeff (-1) :=
    hμ ⟨a, ha⟩
  obtain ⟨ω, rfl⟩ := exists_residuePairing_eq (D := Finsupp.single P η.order) (μ := μ)
    ((Submodule.mem_dualAnnihilator _).2 fun a ha => by
      obtain ⟨b, hb, _, ⟨f, rfl⟩, hab⟩ := Submodule.mem_sup.1 (Submodule.mem_comap.1 ha)
      have hb' (Q : Place k K) : (a - δ f).1 Q = b Q :=
        sub_eq_of_eq_add (congrFun hab Q).symm
      have h1 := mem_boundedAdeles.1 hb
      have h2 : μ a = (η * e (b P)).coeff (-1) := by
        rw [← hb' P, ← hμ' _ fun Q hQ => ?_, map_sub, hδ _ ⟨f, rfl⟩, sub_zero]
        have hQ' := h1 Q
        rwa [divisorLattice, Finsupp.single_eq_of_ne hQ, neg_zero, ordGE_zero, ← hb'] at hQ'
      have hP := h1 P
      rw [divisorLattice, Finsupp.single_eq_same] at hP
      rw [h2]
      rcases eq_or_ne η 0 with h0 | hη0
      · rw [h0, zero_mul, HahnSeries.coeff_zero]
      rcases eq_or_ne (b P) 0 with h0 | h0
      · rw [h0, map_zero, mul_zero, HahnSeries.coeff_zero]
      refine HahnSeries.coeff_eq_zero_of_lt_order ?_
      have := hP.resolve_left h0
      rw [HahnSeries.order_mul hη0 ((map_ne_zero e).2 h0), order_expansion hπ hreg heπ h0]
      omega)
  have hω' (Q : Place k K) (g : K) (hg : Q ≠ P → g ∈ Q.ring) :
      placeResidue Q (g • ω) = (η * e ((Pi.single Q g : Place k K → K) P)).coeff (-1) := by
    rw [← residuePairing_single, hμ' _ fun Q' hQ => ?_]
    rcases eq_or_ne Q' Q with rfl | hne
    · simpa using hg hQ
    · change (Pi.single Q g : Place k K → K) Q' ∈ Q'.ring
      rw [Pi.single_eq_of_ne hne]
      exact zero_mem _
  obtain ⟨h, rfl⟩ := exists_smul_eq_of_ne_zero (D_ne_zero_of_ord_eq_one P hπ) ω
  refine ⟨h, HahnSeries.ext (funext fun m => ?_), fun Q hQ g hg => ?_⟩
  · have h1 := hω' P (π ^ (-1 - m)) fun h => absurd rfl h
    have h2 (x : k⸨X⸩) : (HahnSeries.single (-1 - m) 1 * x).coeff (-1) = x.coeff m := by
      have h3 := HahnSeries.coeff_single_mul_add (r := (1 : k)) (x := x) (a := m) (b := -1 - m)
      rw [one_mul] at h3
      rw [← h3]
      congr 1
      omega
    have hd : derivative k (e π) = 1 := by
      rw [heπ, derivative_apply, hasseDeriv_single]
      simp
    rw [smul_smul, placeResidue_smul_D_eq_coeff P hπ e he hreg heπ, hd, mul_one, Pi.single_eq_same,
      map_mul, expansion_zpow heπ, mul_comm η, h2, h2] at h1
    exact h1
  · rw [hω' Q g fun _ => hg, Pi.single_eq_of_ne hQ.symm, map_zero, mul_zero, HahnSeries.coeff_zero]

omit [CharZero k] in
include he in
/-- There is a function that is not constant and regular away from the place. -/
theorem exists_transcendental_of_forall_mem :
    ∃ f : K, (∀ Q : Place k K, Q ≠ P → f ∈ Q.ring) ∧ Transcendental k f := by
  by_contra! h
  refine Set.Iio_infinite (0 : ℤ) ((finite_gaps hπ he hreg heπ).subset fun m hm =>
    ⟨hm, fun f hf _ h0 => h f hf ?_⟩)
  refine exists_eq_algebraMap_of_forall_mem.transcendental_of_forall_ne ?_
  rintro c rfl
  rw [ord_algebraMap] at h0
  exact hm.ne h0.symm

omit [CharZero k] in
include he in
/-- At every other place there is a uniformiser regular away from the given one. -/
theorem exists_ord_eq_one_of_ne {Q : Place k K} (hQ : Q ≠ P) :
    ∃ b : K, (∀ R : Place k K, R ≠ P → b ∈ R.ring) ∧ ord Q b = 1 := by
  obtain ⟨b, hb, htb⟩ := exists_transcendental_of_forall_mem hπ he hreg heπ
  obtain ⟨ϖ, hϖ0, hϖ⟩ := exists_ord_eq_one Q
  obtain ⟨f, hfQ, hf⟩ := exists_strong_approximation_ord htb {Q}
    (fun R hR => Finset.mem_singleton.1 hR ▸ hb Q hQ) (fun _ => ϖ) 2
  have hord : ord Q f = 1 := by
    rcases eq_or_ne (f - ϖ) 0 with h0 | h0
    · rw [sub_eq_zero.1 h0, hϖ]
    · have h1 := (hfQ Q (Finset.mem_singleton_self Q)).resolve_left h0
      push_cast at h1
      rw [← add_sub_cancel ϖ f, (ord_add_eq_of_lt Q hϖ0 h0 (by omega)).2, hϖ]
  refine ⟨f, fun R hR => ?_, hord⟩
  rcases eq_or_ne R Q with rfl | hne
  · exact mem_ring_of_ord_nonneg R (by omega)
  · exact hf R (hb R hR) (by simpa using hne)

include he in
/-- **Gaps at a place.**  The expansions of the functions regular elsewhere have a complement
spanned by powers of the variable, and only zero in this complement is orthogonal to all `a db`. -/
theorem exists_gaps_expansion : ∃ (J : Set ℤ) (M : ℤ),
    (∀ m, M ≤ m → m ∈ J) ∧ (∀ m ∈ J, -M ≤ m) ∧
      (∀ w : k⸨X⸩, ∃ a : K, (∀ Q : Place k K, Q ≠ P → a ∈ Q.ring) ∧
        ∀ m ∉ J, (e a).coeff m = w.coeff m) ∧
      (∀ a : K, (∀ Q : Place k K, Q ≠ P → a ∈ Q.ring) → (∀ m ∉ J, (e a).coeff m = 0) → a = 0) ∧
      ∀ l : k⸨X⸩, (∀ m ∉ J, l.coeff m = 0) →
        (∀ a b : K, (∀ Q : Place k K, Q ≠ P → a ∈ Q.ring) →
          (∀ Q : Place k K, Q ≠ P → b ∈ Q.ring) →
            (l * (e a * derivative k (e b))).coeff (-1) = 0) → l = 0 := by
  set J := {m : ℤ | ∀ f : K, (∀ Q : Place k K, Q ≠ P → f ∈ Q.ring) → f ≠ 0 → ord P f ≠ m}
  have hpos (m : ℤ) (hm : 0 < m) : m ∈ J := fun f hf hf0 h => by
    have hf' (Q : Place k K) : f ∈ Q.ring := by
      rcases eq_or_ne Q P with rfl | hQ
      · exact mem_ring_of_ord_nonneg Q (by omega)
      · exact hf Q hQ
    obtain ⟨c, rfl⟩ := exists_eq_algebraMap_of_forall_mem hf'
    rw [ord_algebraMap] at h
    omega
  obtain ⟨N, hN⟩ := (finite_gaps hπ he hreg heπ).bddBelow
  have huniq (a : K) (ha : ∀ Q : Place k K, Q ≠ P → a ∈ Q.ring)
      (h : ∀ m ∉ J, (e a).coeff m = 0) : a = 0 := by
    by_contra h0
    refine HahnSeries.coeff_order_eq_zero.not.2 ((map_ne_zero e).2 h0) (h _ fun hJ => ?_)
    exact hJ a ha h0 (order_expansion hπ hreg heπ h0).symm
  refine ⟨J, max 1 (-N), fun m hm => hpos m (by omega), fun m hm => ?_, fun w => ?_, huniq,
    fun l hl hab => ?_⟩
  · by_contra hlt
    have := hN ⟨show m < 0 by omega, hm⟩
    omega
  · have key (n : ℕ) : ∃ a : K, (∀ Q : Place k K, Q ≠ P → a ∈ Q.ring) ∧
        ∀ m ∉ J, m < w.order + n → (e a).coeff m = w.coeff m := by
      induction n with
      | zero =>
        refine ⟨0, fun Q _ => zero_mem _, fun m _ hm => ?_⟩
        rw [map_zero, HahnSeries.coeff_zero,
          HahnSeries.coeff_eq_zero_of_lt_order (by simpa using hm)]
      | succ n ih =>
        obtain ⟨a, ha, h⟩ := ih
        by_cases hJ : w.order + n ∈ J
        · refine ⟨a, ha, fun m hm hlt => h m hm (lt_of_le_of_ne (by push_cast at hlt; omega) ?_)⟩
          rintro rfl
          exact hm hJ
        · have : ∃ f : K, (∀ Q : Place k K, Q ≠ P → f ∈ Q.ring) ∧ f ≠ 0 ∧
              ord P f = w.order + n := by
            by_contra! hno
            exact hJ hno
          obtain ⟨f, hf, hf0, hord⟩ := this
          have hc := HahnSeries.coeff_order_eq_zero.not.2 ((map_ne_zero e).2 hf0)
          rw [order_expansion hπ hreg heπ hf0, hord] at hc
          set c := (w.coeff (w.order + n) - (e a).coeff (w.order + n)) /
            (e f).coeff (w.order + n)
          refine ⟨a + algebraMap k K c * f, fun Q hQ => add_mem (ha Q hQ)
            (mul_mem (Q.algebraMap_mem c) (hf Q hQ)), fun m hm hlt => ?_⟩
          rw [map_add, map_mul, he, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_add,
            HahnSeries.coeff_smul, smul_eq_mul]
          rcases eq_or_ne m (w.order + n) with rfl | hne
          · rw [div_mul_cancel₀ _ hc, add_sub_cancel]
          · have hm' : m < w.order + n := lt_of_le_of_ne (by push_cast at hlt; omega) hne
            rw [h m hm hm', HahnSeries.coeff_eq_zero_of_lt_order (x := e f)
              (by rwa [order_expansion hπ hreg heπ hf0, hord]), mul_zero, add_zero]
    obtain ⟨a, ha, h⟩ := key (1 - w.order).toNat
    exact ⟨a, ha, fun m hm => h m hm (by have := mt (hpos m) hm; omega)⟩
  · obtain ⟨L, hL, hD⟩ := exists_formExpansion e he
    have hLπ : L (D k K π) = 1 := by
      rw [hD, heπ, derivative_apply, hasseDeriv_single]
      simp
    have hform (b : K) : ∃ c : K, c • D k K π = D k K b ∧ derivative k (e b) = e c := by
      obtain ⟨c, hc⟩ := exists_smul_eq_of_ne_zero (D_ne_zero_of_ord_eq_one P hπ) (D k K b)
      exact ⟨c, hc, by rw [← hD, ← hc, hL, hLπ, mul_one]⟩
    have hdual (b : K) (hb : ∀ Q : Place k K, Q ≠ P → b ∈ Q.ring) : ∃ h : K,
        e h = l * derivative k (e b) ∧ ∀ Q : Place k K, Q ≠ P → h • D k K π ∈ regularForms Q :=
      exists_smul_D_mem_regularForms hπ he hreg heπ fun f hf => by
        rw [mul_assoc, mul_comm (derivative k (e b))]
        exact hab f b hf hb
    obtain ⟨f, hf⟩ : ∃ f : K, e f = l := by
      obtain ⟨b, hb, htr⟩ := exists_transcendental_of_forall_mem hπ he hreg heπ
      obtain ⟨c, hc, hc'⟩ := hform b
      obtain ⟨h, hh, -⟩ := hdual b hb
      have hc0 : c ≠ 0 := by
        rintro rfl
        have h1 : D k K π ∈ Submodule.span K {D k K b} := by rw [span_D_eq_top htr]; trivial
        rw [← hc, zero_smul, Submodule.span_zero_singleton] at h1
        exact D_ne_zero_of_ord_eq_one P hπ h1
      refine ⟨h / c, ?_⟩
      rw [map_div₀, hh, hc', mul_div_cancel_right₀ _ ((map_ne_zero e).2 hc0)]
    have hreg' (Q : Place k K) (hQ : Q ≠ P) : f ∈ Q.ring := by
      obtain ⟨b, hb, hord⟩ := exists_ord_eq_one_of_ne hπ he hreg heπ hQ
      obtain ⟨c, hc, hc'⟩ := hform b
      obtain ⟨h, hh, hh'⟩ := hdual b hb
      rw [hc', ← hf, ← map_mul] at hh
      rw [← smul_D_mem_regularForms_iff Q hord, ← hc, smul_smul, ← e.injective hh]
      exact hh' Q hQ
    rw [← hf, huniq f hreg' fun m hm => by rw [hf, hl m hm], map_zero]

end SatakeTheory.CoarseFunctor
