/-
Residually p groups with the pro-p completion of a group with torsion-free Magnus quotients.
-/
import Canon.GroupTheory.GroupAlgebraCompletion
import Canon.Lemmas.GroupTheory.BiOrder.CentralSeries
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Bi-orderability from a pro-p isomorphism

Let `f : A → B` induce bijections on homomorphisms to finite `p`-groups, let `B` be residually
`p` and suppose that the quotients of `ℤ[A]` by the powers of the augmentation ideal `I` are
torsion-free, as they are for free and surface groups.  The images of `A` in the units of the
rings `(ℤ/p^k)[A] ⧸ I^n` are finite `p`-groups, so receive `B`; the common kernels over `k` form a
central series of `B` with torsion-free steps, and it is separated because the augmentation ideal
of a finite `p`-group in characteristic `p` is nilpotent.  So `B` is bi-orderable.

## Main results

* `TwistedAlexanderB.Detection.exists_augIdeal_pow_eq_bot`
* `TwistedAlexanderB.Detection.biOrderable_of_bijective_comp`
-/

open MonoidAlgebra Group.GroupAlgebraCompletion

namespace TwistedAlexanderB.Detection

/-- A unipotent element has order a power of `p` in a ring where a power of `p` vanishes. -/
theorem exists_pow_prime_pow_eq_one {R : Type*} [Ring R] {p k : ℕ} (hp : p.Prime)
    (hk : (p : R) ^ k = 0) {x : R} (hx : IsNilpotent x) : ∃ m, (1 + x) ^ p ^ m = 1 := by
  obtain ⟨N, hN⟩ := hx
  obtain ⟨r, hr⟩ := (Commute.one_left x).exists_add_pow_prime_pow_eq hp N
  rw [one_pow, pow_eq_zero_of_le (Nat.lt_pow_self hp.one_lt).le hN, add_zero, mul_one,
    mul_assoc] at hr
  have key : ∀ j, ∃ z : R, (1 + (p : R) * (x * r)) ^ p ^ j = 1 + (p : R) ^ (j + 1) * z := by
    intro j
    induction j with
    | zero => exact ⟨x * r, by simp⟩
    | succ j ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨s, hs⟩ := (Commute.one_left ((p : R) ^ (j + 1) * z)).exists_add_pow_prime_eq hp
      obtain ⟨t, ht⟩ : ∃ t, (j + 1) * p = j + 2 + t :=
        ⟨(j + 1) * p - (j + 2), by
          have := Nat.mul_le_mul_left (j + 1) hp.two_le
          omega⟩
      refine ⟨(p : R) ^ t * z ^ p + z * s, ?_⟩
      rw [pow_succ p j, pow_mul, hz, hs, one_pow, mul_one,
        (((Nat.cast_commute p z).pow_left (j + 1))).mul_pow, ← pow_mul, ht, pow_add]
      rw [show j + 2 = j + 1 + 1 from rfl, pow_succ' (p : R) (j + 1)]
      simp only [mul_assoc, mul_add, add_assoc]
  obtain ⟨z, hz⟩ := key k
  exact ⟨N + k, by rw [pow_add, pow_mul, hr, hz, pow_succ, hk, zero_mul, zero_mul, add_zero]⟩

/-- **The augmentation ideal of a finite `p`-group in characteristic `p` is nilpotent.** -/
theorem exists_augIdeal_pow_eq_bot {p : ℕ} [Fact p.Prime] {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) : ∃ N, augIdeal (ZMod p) P ^ N = ⊥ := by
  classical
  let J := augIdeal (ZMod p) P
  have : Finite (MonoidAlgebra (ZMod p) P) := Finite.of_injective (fun x g => x.coeff g)
    fun x y h => coeff_inj.1 (Finsupp.ext (congrFun h))
  obtain ⟨N, hN⟩ : ∃ N, J ^ N = J ^ (N + 1) := by
    by_contra! hne
    refine not_injective_infinite_finite (fun N => SetLike.coe (J ^ N)) ?_
    intro i j hij
    by_contra hne'
    have hij' : J ^ i = J ^ j := SetLike.coe_injective hij
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact hne i (le_antisymm (hij'.le.trans (Ideal.pow_le_pow_right h))
        (Ideal.pow_le_pow_right i.le_succ))
    · exact hne j (le_antisymm (hij'.ge.trans (Ideal.pow_le_pow_right h))
        (Ideal.pow_le_pow_right j.le_succ))
  refine ⟨N, by_contra fun hbot => ?_⟩
  let M : Submodule (ZMod p) (MonoidAlgebra (ZMod p) P) :=
    Submodule.restrictScalars (ZMod p) (J ^ N)
  let act : P → M →ₗ[ZMod p] M := fun g =>
    (LinearMap.mulLeft (ZMod p) (single g⁻¹ (1 : ZMod p))).restrict fun x hx =>
      Ideal.mul_mem_left _ _ hx
  let : MulAction P (Module.Dual (ZMod p) M) :=
    { smul := fun g φ => φ.comp (act g)
      one_smul := fun φ => LinearMap.ext fun x => congrArg φ (Subtype.ext (by
        show single (1 : P)⁻¹ (1 : ZMod p) * (x : MonoidAlgebra (ZMod p) P) = x
        rw [inv_one, ← one_def, one_mul]))
      mul_smul := fun g h φ => LinearMap.ext fun x => congrArg φ (Subtype.ext (by
        show single (g * h)⁻¹ (1 : ZMod p) * (x : MonoidAlgebra (ZMod p) P) =
          single h⁻¹ 1 * (single g⁻¹ 1 * (x : MonoidAlgebra (ZMod p) P))
        rw [← mul_assoc, single_mul_single, one_mul, mul_inv_rev])) }
  have hne : M ≠ ⊥ := fun h => hbot ((Submodule.restrictScalars_eq_bot_iff _ _ _).1 h)
  have : Nontrivial M := Submodule.nontrivial_iff_ne_bot.2 hne
  have : Finite (Module.Dual (ZMod p) M) := Module.finite_of_finite (ZMod p)
  have hdvd : p ∣ Nat.card (Module.Dual (ZMod p) M) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    exact dvd_pow_self p (Module.finrank_pos (R := ZMod p)).ne'
  obtain ⟨φ, hφ, hφ0⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point
    (Module.Dual (ZMod p) M) hdvd (a := 0) fun g => LinearMap.zero_comp _
  refine hφ0 (LinearMap.ext fun x => ?_).symm
  rw [LinearMap.zero_apply]
  have hx : (x : MonoidAlgebra (ZMod p) P) ∈ J * J ^ N := by
    have h : (x : MonoidAlgebra (ZMod p) P) ∈ J ^ N := x.2
    rwa [hN, add_comm, Ideal.IsTwoSided.pow_add, Submodule.pow_one] at h
  suffices ∀ z ∈ J * J ^ N, ∃ hz : z ∈ M, φ ⟨z, hz⟩ = 0 from (this _ hx).elim fun _ h => h
  intro z hz
  refine Submodule.mul_induction_on (C := fun z => ∃ hz : z ∈ M, φ ⟨z, hz⟩ = 0) hz
    (fun j hj y hy => ⟨Ideal.mul_mem_left _ _ hy, ?_⟩) fun u v ⟨hu, hu0⟩ ⟨hv, hv0⟩ =>
      ⟨add_mem hu hv, ?_⟩
  · let L : MonoidAlgebra (ZMod p) P →ₗ[ZMod p] ZMod p :=
      φ.comp ((LinearMap.mulRight (ZMod p) y).codRestrict M fun w => Ideal.mul_mem_left _ _ hy)
    have hL : L = φ ⟨y, hy⟩ • (MonoidAlgebra.lift (ZMod p) (ZMod p) P 1).toLinearMap := by
      refine MonoidAlgebra.lhom_ext' fun g => LinearMap.ext_ring ?_
      have h1 : φ ⟨single g 1 * y, Ideal.mul_mem_left _ _ hy⟩ = φ ⟨y, hy⟩ := by
        have := LinearMap.congr_fun (hφ g) ⟨single g 1 * y, Ideal.mul_mem_left _ _ hy⟩
        refine this.symm.trans (congrArg φ (Subtype.ext ?_))
        show single g⁻¹ (1 : ZMod p) * (single g 1 * y) = y
        rw [← mul_assoc, single_mul_single, inv_mul_cancel, one_mul, ← one_def, one_mul]
      refine (show L (single g 1) = φ ⟨y, hy⟩ from h1).trans ?_
      simp
    refine (LinearMap.congr_fun hL j).trans ?_
    simp only [LinearMap.smul_apply, AlgHom.toLinearMap_apply]
    rw [show MonoidAlgebra.lift (ZMod p) (ZMod p) P 1 j = 0 from hj, smul_zero]
  · rw [show (⟨u + v, _⟩ : M) = ⟨u, hu⟩ + ⟨v, hv⟩ from rfl, map_add, hu0, hv0, add_zero]

variable {A : Type} [Group A]

/-- The reduction of `ℤ[A]` to `(ℤ/q)[A]` modulo a power of the augmentation ideal. -/
noncomputable def toLevel (A : Type) [Group A] (q n : ℕ) :
    MonoidAlgebra ℤ A →+* Level (ZMod q) A n :=
  (Ideal.Quotient.mk _).comp (mapRingHom A (Int.castRingHom (ZMod q)))

theorem toLevel_eq_zero_iff {q n : ℕ} {x : MonoidAlgebra ℤ A} :
    toLevel A q n x = 0 ↔
      ∃ y ∈ augIdeal ℤ A ^ n, ∃ c : MonoidAlgebra ℤ A, x = y + (q : ℤ) • c := by
  classical
  set m := mapRingHom A (Int.castRingHom (ZMod q))
  have hε : ∀ y, MonoidAlgebra.lift (ZMod q) (ZMod q) A 1 (m y) =
      (MonoidAlgebra.lift ℤ ℤ A 1 y : ZMod q) := fun y => by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single g r => simp [m, mapRingHom_single]
  have hmap : ∀ j, ∀ y ∈ augIdeal ℤ A ^ j, m y ∈ augIdeal (ZMod q) A ^ j := by
    intro j
    induction j with
    | zero => intro y _; rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ j ih =>
      intro y hy
      rw [Submodule.pow_succ] at hy ⊢
      refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) (fun a b ha hb => ?_)
      · rw [map_mul]
        refine Ideal.mul_mem_mul (ih a ha) ?_
        rw [RingHom.mem_ker] at hb ⊢
        rw [hε, hb, Int.cast_zero]
      · rw [map_add]; exact Ideal.add_mem _ ha hb
  have hlift : ∀ j, ∀ z ∈ augIdeal (ZMod q) A ^ j, ∃ y ∈ augIdeal ℤ A ^ j, m y = z := by
    intro j
    have hsurj : Function.Surjective m := fun z => by
      induction z using MonoidAlgebra.induction_linear with
      | zero => exact ⟨0, map_zero _⟩
      | add a b ha hb =>
        obtain ⟨a, rfl⟩ := ha
        obtain ⟨b, rfl⟩ := hb
        exact ⟨a + b, map_add _ _ _⟩
      | single g r =>
        obtain ⟨s, rfl⟩ := ZMod.intCast_surjective r
        exact ⟨single g s, by simp [m, mapRingHom_single]⟩
    induction j with
    | zero =>
      intro z _
      obtain ⟨y, rfl⟩ := hsurj z
      exact ⟨y, by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top, rfl⟩
    | succ j ih =>
      intro z hz
      rw [Submodule.pow_succ] at hz ⊢
      refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) (fun a b ha hb => ?_)
      · obtain ⟨a, ha', rfl⟩ := ih a ha
        obtain ⟨b, rfl⟩ := hsurj b
        rw [RingHom.mem_ker, hε] at hb
        refine ⟨a * (b - single 1 (MonoidAlgebra.lift ℤ ℤ A 1 b)), Ideal.mul_mem_mul ha' ?_, ?_⟩
        · rw [RingHom.mem_ker]; simp
        · simp [m, mapRingHom_single, hb]
      · obtain ⟨a, ha, rfl⟩ := ha
        obtain ⟨b, hb, rfl⟩ := hb
        exact ⟨a + b, Ideal.add_mem _ ha hb, map_add _ _ _⟩
  rw [toLevel, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨fun h => ?_, fun ⟨y, hy, c, hc⟩ => ?_⟩
  · obtain ⟨y, hy, hyx⟩ := hlift n _ h
    refine ⟨y, hy, ofCoeff ((x - y).coeff.mapRange (· / (q : ℤ)) (Int.zero_ediv _)), ?_⟩
    have h0 : m (x - y) = 0 := by rw [map_sub, hyx, sub_self]
    rw [← sub_eq_iff_eq_add']
    ext g
    have hg : ((x - y).coeff g : ZMod q) = 0 := by
      have := DFunLike.congr_fun (congrArg MonoidAlgebra.coeff h0) g
      simpa [m] using this
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hg
    rw [coeff_smul, Finsupp.smul_apply, coeff_ofCoeff, Finsupp.mapRange_apply, smul_eq_mul,
      Int.mul_ediv_cancel' hg]
  · rw [hc, map_add, map_zsmul, show (q : ℤ) • m c = 0 by
      rw [← Int.cast_smul_eq_zsmul (ZMod q), Int.cast_natCast, ZMod.natCast_self, zero_smul],
      add_zero]
    exact hmap n y hy

/-- The ring `(ℤ/q)[A]` modulo a power of the augmentation ideal is finite. -/
theorem finite_level [Group.FG A] (q n : ℕ) [NeZero q] : Finite (Level (ZMod q) A n) := by
  classical
  obtain ⟨S, hS⟩ := Monoid.FG.fg_top (M := A)
  let c : A →* Level (ZMod q) A n :=
    (Ideal.Quotient.mk (augIdeal (ZMod q) A ^ n)).toMonoidHom.comp (MonoidAlgebra.of (ZMod q) A)
  let w : List S → Level (ZMod q) A n := fun l => (l.map fun s : S => c s.1 - 1).prod
  have hbig : ∀ l : List S, l.length = n → w l = 0 := by
    intro l hl
    have h : ∀ l : List S, (l.map fun s : S => MonoidAlgebra.of (ZMod q) A s.1 - 1).prod ∈
        augIdeal (ZMod q) A ^ l.length := by
      intro l
      induction l with
      | nil => rw [List.length_nil, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      | cons s l ih =>
        rw [List.map_cons, List.prod_cons, List.length_cons, add_comm,
          Ideal.IsTwoSided.pow_add, Submodule.pow_one]
        exact Ideal.mul_mem_mul (by simp) ih
    have e : w l =
        Ideal.Quotient.mk _ (l.map fun s : S => MonoidAlgebra.of (ZMod q) A s.1 - 1).prod := by
      simp [w, c, map_list_prod, Function.comp_def]
    rw [e, Ideal.Quotient.eq_zero_iff_mem]
    exact hl ▸ h l
  let Y := Submodule.span ℤ (w '' {l : List S | l.length < n})
  have hmul : ∀ a : A, ∀ y ∈ Y, c a * y ∈ Y := by
    intro a
    have ha : a ∈ Submonoid.closure (S : Set A) := hS ▸ Submonoid.mem_top a
    induction ha using Submonoid.closure_induction with
    | mem s hs =>
      intro y hy
      have hle : Y ≤ Y.comap (LinearMap.mulLeft ℤ (c s - 1)) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨l, hl, rfl⟩
        have e : (c s - 1) * w l = w (⟨s, hs⟩ :: l) := by simp [w]
        show (c s - 1) * w l ∈ Y
        rw [e]
        rcases (Nat.succ_le_of_lt hl).lt_or_eq with h | h
        · exact Submodule.subset_span ⟨_, by simpa using h, rfl⟩
        · rw [hbig _ (by simpa using h)]; exact zero_mem _
      have h : (c s - 1) * y ∈ Y := hle hy
      have := add_mem h hy
      simpa [sub_mul] using this
    | one => intro y hy; simpa using hy
    | mul a b _ _ ha hb => intro y hy; rw [map_mul, mul_assoc]; exact ha _ (hb y hy)
  have hone : (1 : Level (ZMod q) A n) ∈ Y := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 : w ([] : List S) = 0 := hbig [] rfl
      simp only [w, List.map_nil, List.prod_nil] at h1
      rw [h1]
      exact zero_mem _
    · exact Submodule.subset_span ⟨[], hn, by simp [w]⟩
  have hY : Y = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun z => ?_
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | single g r =>
      have e : single g r = (r.val : ℕ) • MonoidAlgebra.of (ZMod q) A g := by simp [of_apply]
      rw [e, map_nsmul]
      have := hmul g 1 hone
      rw [mul_one] at this
      exact nsmul_mem this _
  have : Module.Finite ℤ (Level (ZMod q) A n) := by
    refine ⟨hY ▸ Submodule.fg_span ?_⟩
    exact ((List.finite_length_le (α := S) n).subset fun l (hl : l.length < n) => hl.le).image _
  refine Module.finite_of_fg_torsion _ fun z => ⟨⟨(q : ℤ), ?_⟩, ?_⟩
  · exact mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.2 (NeZero.ne q))
  · show (q : ℤ) • z = 0
    rw [← Int.cast_smul_eq_zsmul (ZMod q), Int.cast_natCast, ZMod.natCast_self, zero_smul]

/-- The image of `A` in the units of a level is a `p`-group. -/
theorem isPGroup_range_toLevel (p : ℕ) [hp : Fact p.Prime] (n k : ℕ) :
    IsPGroup p (((toLevel A (p ^ k) n).toMonoidHom.comp (MonoidAlgebra.of ℤ A)).toHomUnits).range := by
  rintro ⟨_, a, rfl⟩
  have hx : toLevel A (p ^ k) n (MonoidAlgebra.of ℤ A a - 1) =
      ((((toLevel A (p ^ k) n).toMonoidHom.comp (MonoidAlgebra.of ℤ A)).toHomUnits a :
        (Level (ZMod (p ^ k)) A n)ˣ) : Level (ZMod (p ^ k)) A n) - 1 :=
    (map_sub _ _ _).trans (congrArg _ (RingHom.map_one _))
  obtain ⟨m, hm⟩ := exists_pow_prime_pow_eq_one (R := Level (ZMod (p ^ k)) A n) (k := k) hp.out
    (by rw [← Nat.cast_pow, ← map_natCast (algebraMap (ZMod (p ^ k)) _), ZMod.natCast_self,
      map_zero])
    (x := toLevel A (p ^ k) n (MonoidAlgebra.of ℤ A a - 1)) ⟨n, by
      rw [← map_pow, toLevel_eq_zero_iff]
      exact ⟨_, Ideal.pow_mem_pow (x := MonoidAlgebra.of ℤ A a - 1) (by simp) n, 0, by simp⟩⟩
  refine ⟨m, Subtype.ext (Units.ext ?_)⟩
  rw [hx, add_sub_cancel] at hm
  rw [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val]
  exact hm

/-- With torsion-free quotients, multiples detect the vanishing modulo a smaller power of `p`. -/
theorem toLevel_eq_zero_of_nsmul {p e u k N : ℕ} (hp : p.Prime) (hu : ¬p ∣ u)
    (htf : ∀ (m : ℤ) (x : MonoidAlgebra ℤ A),
      m ≠ 0 → m • x ∈ augIdeal ℤ A ^ N → x ∈ augIdeal ℤ A ^ N)
    {x y : MonoidAlgebra ℤ A}
    (hxy : toLevel A (p ^ (k + e)) N x = toLevel A (p ^ (k + e)) N y)
    (h0 : toLevel A (p ^ (k + e)) N ((p ^ e * u) • y) = 0) : toLevel A (p ^ k) N x = 0 := by
  obtain ⟨w, hw, d, hd⟩ := toLevel_eq_zero_iff.1 h0
  rw [← natCast_zsmul] at hd
  push_cast at hd
  have hmem := htf ((p : ℤ) ^ e) ((u : ℤ) • y - ((p : ℤ) ^ k) • d)
    (pow_ne_zero _ (Int.natCast_ne_zero.2 hp.ne_zero)) (by
      rwa [smul_sub, smul_smul, smul_smul, ← pow_add, add_comm e k, hd, add_sub_cancel_right])
  obtain ⟨s, t, hst⟩ := (Nat.Coprime.pow_right k (Nat.coprime_comm.1
    ((Nat.Prime.coprime_iff_not_dvd hp).2 hu))).isCoprime
  have hy' : toLevel A (p ^ k) N y = 0 := by
    refine toLevel_eq_zero_iff.2
      ⟨s • ((u : ℤ) • y - ((p : ℤ) ^ k) • d), zsmul_mem hmem s, s • d + t • y, ?_⟩
    push_cast at hst ⊢
    calc y = (s * (u : ℤ) + t * (p : ℤ) ^ k) • y := by rw [hst, one_smul]
      _ = _ := by module
  obtain ⟨z, hz, d₂, hd₂⟩ := toLevel_eq_zero_iff.1
    (show toLevel A (p ^ (k + e)) N (x - y) = 0 by rw [map_sub, hxy, sub_self])
  have : toLevel A (p ^ k) N (x - y) = 0 := by
    refine toLevel_eq_zero_iff.2 ⟨z, hz, ((p : ℤ) ^ e) • d₂, ?_⟩
    rw [hd₂]
    push_cast
    rw [pow_add, mul_smul]
  rwa [map_sub, hy', sub_zero] at this

/-- **Bi-orderability from a pro-`p` isomorphism.**  Let `f : A → B` induce bijections on
homomorphisms to finite `p`-groups, with `A` finitely generated and every `ℤ[A]/Iⁿ` torsion-free,
and let `B` be residually `p`.  Then `B` is bi-orderable. -/
theorem biOrderable_of_bijective_comp [Group.FG A] {B : Type} [Group B] (f : A →* B) (p : ℕ)
    [hp : Fact p.Prime]
    (hbij : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P →
      Function.Bijective fun β : B →* P => β.comp f)
    (hres : ∀ b : B, b ≠ 1 → ∃ (P : Type) (_ : Group P) (_ : Finite P) (β : B →* P),
      IsPGroup p P ∧ β b ≠ 1)
    (htf : ∀ (n : ℕ) (m : ℤ) (x : MonoidAlgebra ℤ A),
      m ≠ 0 → m • x ∈ augIdeal ℤ A ^ n → x ∈ augIdeal ℤ A ^ n) :
    Group.BiOrderable B := by
  classical
  -- every value of a homomorphism to a `p`-group is taken on `A`
  have hsurj : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ (γ : B →* P) (b : B),
      ∃ a, γ b = γ (f a) := by
    intro P _ _ hP γ b
    obtain ⟨γ', hγ'⟩ := (hbij _ (hP.to_subgroup (γ.comp f).range)).2 (γ.comp f).rangeRestrict
    have : (γ.comp f).range.subtype.comp γ' = γ :=
      (hbij P hP).1 (MonoidHom.ext fun a => congrArg Subtype.val (DFunLike.congr_fun hγ' a))
    obtain ⟨a, ha⟩ := (γ' b).2
    exact ⟨a, (DFunLike.congr_fun this b).symm.trans ha.symm⟩
  have hprod : ∀ {P Q : Type} [Group P] [Group Q], IsPGroup p P → IsPGroup p Q →
      IsPGroup p (P × Q) := fun hP hQ x => by
    obtain ⟨i, hi⟩ := hP x.1
    obtain ⟨j, hj⟩ := hQ x.2
    exact ⟨i + j, Prod.ext (by rw [Prod.pow_fst, pow_add, pow_mul, hi, one_pow, Prod.fst_one])
      (by rw [Prod.pow_snd, pow_add, mul_comm, pow_mul, hj, one_pow, Prod.snd_one])⟩
  -- the images of `A` in the units of the levels receive `B`
  have : ∀ k, NeZero (p ^ k) := fun k => ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : ∀ n k, Finite (Level (ZMod (p ^ k)) A n) := fun n k => finite_level _ _
  let c : ∀ n k, A →* (Level (ZMod (p ^ k)) A n)ˣ := fun n k =>
    ((toLevel A (p ^ k) n).toMonoidHom.comp (MonoidAlgebra.of ℤ A)).toHomUnits
  let x : A → MonoidAlgebra ℤ A := fun a => MonoidAlgebra.of ℤ A a - 1
  have hx : ∀ n k a, toLevel A (p ^ k) n (x a) = (c n k a : Level (ZMod (p ^ k)) A n) - 1 :=
    fun n k a => (map_sub _ _ _).trans (congrArg _ (RingHom.map_one _))
  have hc : ∀ n k a, c n k a = 1 ↔ toLevel A (p ^ k) n (x a) = 0 := fun n k a => by
    rw [hx, sub_eq_zero, Units.val_eq_one]
  have hxI : ∀ a, x a ∈ augIdeal ℤ A := fun a => by simp [x]
  have hQ : ∀ n k, IsPGroup p (c n k).range := isPGroup_range_toLevel p
  choose β hβ using fun n k => (hbij (c n k).range (hQ n k)).2 (c n k).rangeRestrict
  have hβf : ∀ n k a, ((β n k (f a) : (c n k).range) : (Level (ZMod (p ^ k)) A n)ˣ) = c n k a :=
    fun n k a => congrArg Subtype.val (DFunLike.congr_fun (hβ n k) a)
  have hval : ∀ n k b a, β n k b = β n k (f a) → (β n k b = 1 ↔ toLevel A (p ^ k) n (x a) = 0) :=
    fun n k b a e => by rw [← hc, ← hβf, ← e, OneMemClass.coe_eq_one]
  let C : ℕ → Subgroup B := fun n => ⨅ k, (β (n + 1) k).ker
  have hC : ∀ {n b}, b ∈ C n ↔ ∀ k, β (n + 1) k b = 1 := fun {n b} => by
    simp [C, Subgroup.mem_iInf, MonoidHom.mem_ker]
  -- on the terms of the series the coefficient lies in the corresponding power
  have hstep : ∀ {n k a}, toLevel A (p ^ k) (n + 1) (x a) = 0 → ∃ y ∈ augIdeal ℤ A ^ (n + 1),
      toLevel A (p ^ k) (n + 2) (x a) = toLevel A (p ^ k) (n + 2) y ∧
        ∀ u ∈ augIdeal ℤ A, toLevel A (p ^ k) (n + 2) (u * x a) = 0 ∧
          toLevel A (p ^ k) (n + 2) (x a * u) = 0 := by
    intro n k a h
    obtain ⟨y, hy, d, hd⟩ := toLevel_eq_zero_iff.1 h
    have h0 : toLevel A (p ^ k) (n + 2) (((p ^ k : ℕ) : ℤ) • d) = 0 :=
      toLevel_eq_zero_iff.2 ⟨0, zero_mem _, d, by simp⟩
    have e : toLevel A (p ^ k) (n + 2) (x a) = toLevel A (p ^ k) (n + 2) y := by
      rw [hd, map_add, h0, add_zero]
    refine ⟨y, hy, e, fun u hu => ⟨?_, ?_⟩⟩
    · rw [map_mul, e, ← map_mul]
      refine toLevel_eq_zero_iff.2 ⟨u * y, ?_, 0, by simp⟩
      rw [show n + 2 = 1 + (n + 1) by omega, Ideal.IsTwoSided.pow_add, Submodule.pow_one]
      exact Ideal.mul_mem_mul hu hy
    · rw [map_mul, e, ← map_mul]
      refine toLevel_eq_zero_iff.2 ⟨y * u, ?_, 0, by simp⟩
      rw [show n + 2 = n + 1 + 1 from rfl, Ideal.IsTwoSided.pow_add, Submodule.pow_one]
      exact Ideal.mul_mem_mul hy hu
  refine Group.BiOrder.biOrderable_of_centralSeries C (eq_top_iff.2 fun b _ => hC.2 fun k => ?_)
    (antitone_nat_of_succ_le fun n b hb => hC.2 fun k => ?_) (fun b hb => ?_)
    (fun n g b hb => hC.2 fun k => ?_) fun n b hb m hm hbm => hC.2 fun k => ?_
  · obtain ⟨a, ha⟩ := hsurj _ (hQ 1 k) (β 1 k) b
    exact (hval 1 k b a ha).2 (toLevel_eq_zero_iff.2
      ⟨x a, by rw [Submodule.pow_one]; exact hxI a, 0, by simp⟩)
  · obtain ⟨a, ha⟩ := hsurj _ (hprod (hQ (n + 1) k) (hQ (n + 2) k))
      ((β (n + 1) k).prod (β (n + 2) k)) b
    obtain ⟨ha₁, ha₂⟩ := Prod.ext_iff.1 ha
    obtain ⟨y, hy, d, hd⟩ :=
      toLevel_eq_zero_iff.1 ((hval (n + 2) k b a ha₂).1 (hC.1 hb k))
    exact (hval (n + 1) k b a ha₁).2
      (toLevel_eq_zero_iff.2 ⟨y, Ideal.pow_le_pow_right (n + 1).le_succ hy, d, hd⟩)
  · by_contra hne
    obtain ⟨P, _, _, γ, hP, hγ⟩ := hres b hne
    obtain ⟨N, hN⟩ := exists_augIdeal_pow_eq_bot hP
    obtain ⟨a, ha⟩ := hsurj _ (hprod (hQ (N + 1) 1) hP) ((β (N + 1) 1).prod γ) b
    obtain ⟨ha₁, ha₂⟩ := Prod.ext_iff.1 ha
    obtain ⟨y, hy, d, hd⟩ := toLevel_eq_zero_iff.1 ((hval (N + 1) 1 b a ha₁).1 (hC.1 (hb N) 1))
    let L : MonoidAlgebra ℤ A →ₐ[ℤ] MonoidAlgebra (ZMod p) P :=
      MonoidAlgebra.lift ℤ _ A ((MonoidAlgebra.of (ZMod p) P).comp (γ.comp f))
    have hLI : ∀ j, ∀ z ∈ augIdeal ℤ A ^ j, L z ∈ augIdeal (ZMod p) P ^ j := by
      intro j
      induction j with
      | zero => intro z _; rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      | succ j ih =>
        intro z hz
        rw [Submodule.pow_succ] at hz ⊢
        refine Submodule.mul_induction_on hz (fun u hu v hv => ?_) (fun u v hu hv => ?_)
        · rw [map_mul]
          refine Ideal.mul_mem_mul (ih u hu) ?_
          have e : ∀ v, MonoidAlgebra.lift (ZMod p) (ZMod p) P 1 (L v) =
              (MonoidAlgebra.lift ℤ ℤ A 1 v : ZMod p) := fun v => by
            induction v using MonoidAlgebra.induction_linear with
            | zero => simp
            | add s t hs ht => simp [hs, ht]
            | single g r => simp [L]
          rw [RingHom.mem_ker] at hv ⊢
          rw [e, hv, Int.cast_zero]
        · rw [map_add]; exact Ideal.add_mem _ hu hv
    have hy0 : L y = 0 :=
      (Submodule.mem_bot _).1 (hN ▸ Ideal.pow_le_pow_right N.le_succ (hLI _ y hy))
    have h1 : L (x a) = 0 := by
      rw [hd, map_add, hy0, zero_add, map_zsmul, pow_one,
        ← Int.cast_smul_eq_zsmul (ZMod p), Int.cast_natCast, ZMod.natCast_self, zero_smul]
    simp only [x, map_sub, map_one, sub_eq_zero, L, lift_of, MonoidHom.comp_apply] at h1
    have h1' : MonoidAlgebra.of (ZMod p) P (γ (f a)) = MonoidAlgebra.of (ZMod p) P 1 := by
      rw [h1, map_one]
    exact hγ (ha₂.trans (MonoidAlgebra.of_injective h1'))
  · obtain ⟨a, ha⟩ := hsurj _ (hprod (hQ (n + 1) k) (hQ (n + 2) k))
      ((β (n + 1) k).prod (β (n + 2) k)) b
    obtain ⟨ha₁, ha₂⟩ := Prod.ext_iff.1 ha
    obtain ⟨a', ha'⟩ := hsurj _ (hQ (n + 2) k) (β (n + 2) k) g
    obtain ⟨y, -, -, hzero⟩ := hstep ((hval (n + 1) k b a ha₁).1 (hC.1 hb k))
    refine (hval (n + 2) k _ (a' * a * a'⁻¹ * a⁻¹) ?_).2 ?_
    · simp only [map_mul, map_inv, ha', show β (n + 2) k b = β (n + 2) k (f a) from ha₂]
    have e : x (a' * a * a'⁻¹ * a⁻¹) =
        (x a' * x a - x a * x a') * MonoidAlgebra.of ℤ A (a'⁻¹ * a⁻¹) := by
      have h1 : MonoidAlgebra.of ℤ A a * MonoidAlgebra.of ℤ A a' *
          MonoidAlgebra.of ℤ A (a'⁻¹ * a⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, show a * a' * (a'⁻¹ * a⁻¹) = 1 by group, map_one]
      rw [show x a' * x a - x a * x a' = MonoidAlgebra.of ℤ A a' * MonoidAlgebra.of ℤ A a -
          MonoidAlgebra.of ℤ A a * MonoidAlgebra.of ℤ A a' by simp only [x]; noncomm_ring,
        sub_mul, h1]
      simp only [x, map_mul, mul_assoc]
    rw [e, map_mul, map_sub, (hzero _ (hxI a')).1, (hzero _ (hxI a')).2, sub_zero, zero_mul]
  · obtain ⟨e, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.out.ne_one
    obtain ⟨a, ha⟩ := hsurj _ (hprod (hprod (hQ (n + 1) (k + e)) (hQ (n + 2) (k + e)))
      (hQ (n + 2) k)) (((β (n + 1) (k + e)).prod (β (n + 2) (k + e))).prod (β (n + 2) k)) b
    obtain ⟨ha₁₂, ha₃⟩ := Prod.ext_iff.1 ha
    obtain ⟨ha₁, ha₂⟩ := Prod.ext_iff.1 ha₁₂
    obtain ⟨y, hy, exy, hzero⟩ := hstep ((hval (n + 1) (k + e) b a ha₁).1 (hC.1 hb (k + e)))
    have hpow : ∀ j : ℕ, toLevel A (p ^ (k + e)) (n + 2) (x (a ^ j)) =
        j • toLevel A (p ^ (k + e)) (n + 2) (x a) := by
      intro j
      induction j with
      | zero =>
        rw [pow_zero, zero_smul, show x 1 = 0 from sub_eq_zero.2 (MonoidHom.map_one _),
          RingHom.map_zero]
      | succ j ih =>
        have e : x (a ^ (j + 1)) = x (a ^ j) + x a + x (a ^ j) * x a := by
          simp only [x, pow_succ, map_mul]
          noncomm_ring
        rw [e, map_add, map_add, (hzero _ (hxI _)).1, add_zero, ih, succ_nsmul]
    have h0 := (hval (n + 2) (k + e) _ (a ^ (p ^ e * u))
      (by simp [map_pow, show β (n + 2) (k + e) b = β (n + 2) (k + e) (f a) from ha₂])).1
      (hC.1 hbm (k + e))
    rw [hpow, exy, ← map_nsmul] at h0
    exact (hval (n + 2) k b a ha₃).2 (toLevel_eq_zero_of_nsmul hp.out hu (htf _) exy h0)

end TwistedAlexanderB.Detection
