/-
Integral closure of the functions on pairs of a point of a reductive group and an eigenvalue.
-/
import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.RingTheory.RegularLocal.UniqueFactorization
import Canon.Lemmas.StatementNotions.GenusOne.AlternatingForm
import Canon.Lemmas.StatementNotions.GenusOne.EtaleSquarefree
import Canon.Lemmas.StatementNotions.GenusOne.IntegralExtension
import Canon.Lemmas.StatementNotions.GenusOne.SquarefreeDiscriminant
import Canon.Lemmas.StatementNotions.GenusOne.TorusInvariants
import Canon.Lemmas.StatementNotions.GenusOne.TorusReflections

/-!
# Functions on pairs of a point and an eigenvalue

Near a point `t` of a maximal torus, the pairs of a point of a reductive group and an element `u` of
the torus near the unit, such that `t u ^ l` is the torus part of the point, form a finite cover of
the group. The group of the reflections in the roots with value `1` at `t` acts on the germs at the
unit, and its discriminant is a unit times the discriminant of the reductive group, which is
squarefree. Thus the functions on the pairs are integrally closed.

## Main results

* `StatementNotions.GenusOne.exists_alternatingForm`: alternating sums divided by an alternating
  element.
* `StatementNotions.GenusOne.squarefree_discriminant`: the discriminant is squarefree in étale
  neighbourhoods.
* `StatementNotions.GenusOne.exists_eq_sum_char_of_isIntegral`
-/

noncomputable section

open HopfAlgebra Multiplicative SatakeCategory

universe u

namespace StatementNotions.GenusOne

/-- **The alternating form**: the alternating sum divided by an alternating element. -/
theorem exists_alternatingForm {A K W : Type*} [CommRing A] [CommRing K] [IsDomain K] [Algebra A K]
    [FaithfulSMul A K] [Group W] [Fintype W] [MulSemiringAction W K] [SMulCommClass W A K]
    [Algebra.IsInvariant A K W] {J : K} (hJ : J ≠ 0) {ε : W →* ℤˣ}
    (hε : ∀ w : W, w • J = ((ε w : ℤ) : K) * J)
    (h : ∀ x : K, J ∣ ∑ w : W, ((ε w : ℤ) : K) * w • x) :
    ∃ φ : K →ₗ[A] A, ∀ x, J * algebraMap A K (φ x) = ∑ w : W, ((ε w : ℤ) : K) * w • x := by
  have hφ (x : K) : ∃ a : A, J * algebraMap A K a = ∑ w : W, ((ε w : ℤ) : K) * w • x := by
    obtain ⟨y, hy⟩ := h x
    obtain ⟨a, rfl⟩ := Algebra.IsInvariant.isInvariant (A := A) (G := W) y fun w => by
      have hw : ((ε w : ℤ) : K) ≠ 0 := by
        rcases Int.units_eq_one_or (ε w) with h | h <;> simp [h]
      refine mul_left_cancel₀ (mul_ne_zero hw hJ) ?_
      rw [← hε, ← smul_mul', ← hy, Finset.smul_sum, hε, mul_assoc, ← hy, Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft w) _ _ fun w' => ?_
      have hw' : w • ((ε w' : ℤ) : K) = ((ε w' : ℤ) : K) :=
        map_intCast (MulSemiringAction.toRingHom W K w) _
      rw [smul_mul', hw', Equiv.coe_mulLeft, map_mul, Units.val_mul, Int.cast_mul, mul_smul,
        ← mul_assoc, ← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]
    exact ⟨a, hy.symm⟩
  choose φ hφ using hφ
  have hi (a b : A) (hab : J * algebraMap A K a = J * algebraMap A K b) : a = b :=
    FaithfulSMul.algebraMap_injective A K (mul_left_cancel₀ hJ hab)
  refine ⟨⟨⟨φ, fun x y => hi _ _ ?_⟩, fun a x => hi _ _ ?_⟩, hφ⟩
  · rw [map_add, mul_add, hφ, hφ, hφ, ← Finset.sum_add_distrib]
    simp only [smul_add, mul_add]
  · rw [RingHom.id_apply, smul_eq_mul, map_mul, mul_left_comm, hφ, hφ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [smul_comm w a x, Algebra.smul_def, mul_left_comm]

namespace torusGerm

variable {k Λ : Type*} [Field k] [AddCommGroup Λ]

variable (t : Multiplicative Λ →* k) (l : ℕ) {T : Multiplicative Λ →* torusGerm k Λ}
  (hT : ∀ x, T x = algebraMap k _ (t x) * char k Λ x ^ l)

include hT

/-- The characters `t u ^ l` as functions. -/
theorem algebraMap_single (x : Λ) :
    algebraMap _ (torusGerm k Λ) (AddMonoidAlgebra.single (l • x) (t (ofAdd x))) = T (ofAdd x) := by
  rw [hT, IsScalarTower.algebraMap_apply k (AddMonoidAlgebra k Λ) (torusGerm k Λ), char_apply,
    ← map_pow, ← map_mul]
  congr 1
  simp [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]

/-- The difference of `1` and a character `t u ^ l`: a unit if the character `t` is not `1`. -/
theorem isUnit_one_sub {x : Λ} (hx : t (ofAdd x) ≠ 1) : IsUnit (1 - T (ofAdd x)) := by
  rw [← algebraMap_single t l hT, ← map_one (algebraMap (AddMonoidAlgebra k Λ) _), ← map_sub]
  exact isUnit_algebraMap (by simpa [sub_eq_zero, AddMonoidAlgebra.one_def] using hx.symm)

/-- The difference of `1` and a character `t u ^ l` for `t = 1`. -/
theorem associated_one_sub [CharZero k] (hl : l ≠ 0) {x : Λ} (hx : t (ofAdd x) = 1) :
    Associated (1 - char k Λ (ofAdd x)) (1 - T (ofAdd x)) := by
  have h : IsUnit (∑ i ∈ Finset.range l, char k Λ (ofAdd x) ^ i) := by
    have h1 : ∑ i ∈ Finset.range l, char k Λ (ofAdd x) ^ i = algebraMap (AddMonoidAlgebra k Λ)
        (torusGerm k Λ) (∑ i ∈ Finset.range l, AddMonoidAlgebra.single x 1 ^ i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_pow, char_apply]
    exact h1 ▸ isUnit_algebraMap (by simpa [AddMonoidAlgebra.single_pow] using hl)
  refine ⟨h.unit, ?_⟩
  rw [IsUnit.unit_spec, hT, hx, map_one, one_mul, mul_neg_geom_sum]

section Discriminant

variable {ι Y : Type*} [AddCommGroup Y] (P : RootPairing ι ℤ Λ Y)

omit hT in
/-- A reflection in a root on which `t` is `1` fixes `t`. -/
theorem apply_reflection {i : ι} (hi : t (ofAdd (P.root i)) = 1) (x : Λ) :
    t (ofAdd (P.reflection i x)) = t (ofAdd x) := by
  have h (n : ℤ) : t (ofAdd (n • P.root i)) = 1 := by
    have h1 : t.toHomUnits (ofAdd (P.root i)) = 1 := Units.ext hi
    have h2 := congrArg Units.val
      ((map_zpow t.toHomUnits (ofAdd (P.root i)) n).trans (by rw [h1, one_zpow]))
    rwa [← ofAdd_zsmul] at h2
  rw [P.reflection_apply, sub_eq_add_neg, ← neg_smul, ofAdd_add, map_mul, h, mul_one]

/-- A reflection in a root on which `t` is `1` acts on the characters `t u ^ l`. -/
theorem reflection_smul {i : ι} (hi : t (ofAdd (P.root i)) = 1) (x : Λ) :
    P.reflection i • T (ofAdd x) = T (ofAdd (P.reflection i x)) := by
  rw [hT, hT, smul_mul', smul_pow', smul_algebraMap_self, smul_char, apply_reflection t P hi]

/-- **The discriminant near a point of a torus.** The product of `1 - t u ^ (l α)` over the roots
`α` is invariant under the reflections in the roots with value `1` at `t`, and it is a unit times
the product over these roots. -/
theorem exists_discriminant [Fintype ι] [DecidableEq k] [CharZero k] [IsDomain (torusGerm k Λ)]
    (hl : l ≠ 0) {W : Subgroup (Λ ≃ₗ[ℤ] Λ)}
    (hW : W = Subgroup.closure {w | ∃ i, t (ofAdd (P.root i)) = 1 ∧ P.reflection i = w})
    {d : FixedPoints.subalgebra k (torusGerm k Λ) W} (hd0 : d ≠ 0)
    (hd : Associated (d : torusGerm k Λ)
      (∏ i with t (ofAdd (P.root i)) = 1, (1 - char k Λ (ofAdd (P.root i))))) :
    ∃ a : FixedPoints.subalgebra k (torusGerm k Λ) W, Associated d a ∧
      (a : torusGerm k Λ) = ∏ i, (1 - T (ofAdd (P.root i))) := by
  have ha (w : W) : w • ∏ i, (1 - T (ofAdd (P.root i))) = ∏ i, (1 - T (ofAdd (P.root i))) := by
    have h : W ≤ MulAction.stabilizer (Λ ≃ₗ[ℤ] Λ) (∏ i, (1 - T (ofAdd (P.root i)))) := by
      rw [hW, Subgroup.closure_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Finset.smul_prod']
      refine Fintype.prod_equiv (P.reflectionPerm i) _ _ fun j => ?_
      rw [smul_sub, smul_one, reflection_smul t l hT P hi, P.root_reflectionPerm]
    exact h w.2
  obtain ⟨v, hv⟩ : Associated (d : torusGerm k Λ) (∏ i, (1 - T (ofAdd (P.root i)))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ fun i => t (ofAdd (P.root i)) = 1,
      associated_mul_isUnit_right_iff (IsUnit.prod_iff.2 fun i hi =>
        isUnit_one_sub t l hT (Finset.mem_filter.1 hi).2)]
    exact hd.trans (Associated.prod _ _ _ fun i hi =>
      associated_one_sub t l hT hl (Finset.mem_filter.1 hi).2)
  have hv' (w : W) : w • (v : torusGerm k Λ) = v :=
    mul_left_cancel₀ (Subtype.coe_ne_coe.2 hd0) <| by
      conv_lhs => rw [← d.2 w]
      rw [← smul_mul', hv, ha]
  let a : FixedPoints.subalgebra k (torusGerm k Λ) W := ⟨_, ha⟩
  have h (w : W) : w • (↑v⁻¹ : torusGerm k Λ) = ↑v⁻¹ := v.isUnit.mul_left_cancel <| by
    conv_lhs => rw [← hv' w]
    rw [← smul_mul', v.mul_inv, smul_one]
  exact ⟨a, ⟨⟨⟨v, hv'⟩, ⟨_, h⟩, Subtype.ext v.mul_inv, Subtype.ext v.inv_mul⟩, Subtype.ext hv⟩, rfl⟩

end Discriminant

end torusGerm

/-- **The discriminant is squarefree** in étale neighbourhoods of a point of the torus. -/
theorem squarefree_discriminant {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {ι Λ Y : Type*} [Fintype ι]
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [AddCommGroup Y]
    (D : CellDatum k H ι Λ Y) [D.P.IsReduced] {δ : H} (hδ : δ ∈ classFunctions k H)
    (hδt : D.torus δ = ∏ i, (1 - AddMonoidAlgebra.single (D.P.root i) 1))
    (t : Multiplicative Λ →* k) {R : Type*} [CommRing R] [IsDomain R] [Algebra H R]
    [Module.Flat H R] [Algebra.EssFiniteType H R] [Algebra.FormallyUnramified H R]
    (hR : ∀ f : H, IsUnit (algebraMap H R f) ↔ (D.tor t).toAlgHom f ≠ 0)
    (h0 : algebraMap H R δ ≠ 0) : Squarefree (algebraMap H R δ) := by
  let p : Ideal H := RingHom.ker (D.tor t).toAlgHom
  have : p.IsPrime := RingHom.ker_isPrime _
  let S := Localization.AtPrime p
  have : Algebra.Smooth k H := smooth_of_finiteType_of_charZero k H
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  have : IsRegularLocalRing S := isRegularRing_iff.1 (Algebra.Smooth.isRegularRing k H) p
  have : IsDomain S := IsRegularLocalRing.isDomain S
  have : UniqueFactorizationMonoid S := Algebra.Smooth.uniqueFactorizationMonoid_atPrime k H p
  let φ : S →+* R := IsLocalization.lift (M := p.primeCompl) (g := algebraMap H R) fun s =>
    (hR s).2 s.2
  let _ : Algebra S R := φ.toAlgebra
  have : IsScalarTower H S R := .of_algebraMap_eq fun f => (IsLocalization.lift_eq _ f).symm
  have : Module.Flat S R := (Module.flat_iff_of_isLocalization S p.primeCompl R).2 inferInstance
  have : Algebra.EssFiniteType S R := .of_comp H S R
  have : Algebra.FormallyUnramified S R := .of_restrictScalars H S R
  rw [IsScalarTower.algebraMap_apply H S R] at h0 ⊢
  refine squarefree_algebraMap (fun x ⟨y, hy⟩ => ?_) h0
  obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.surj p.primeCompl x
  obtain ⟨⟨b, r⟩, hb⟩ := IsLocalization.surj p.primeCompl y
  dsimp only at ha hb
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists p.primeCompl S).1
    (show algebraMap H S (s * s * r * δ) = algebraMap H S (b * a ^ 2) by
      simp only [map_mul, map_pow, ← ha, ← hb, hy]
      ring)
  have h : (D.tor t).toAlgHom a ≠ 0 := apply_ne_zero_of_sq_dvd_discriminant D hδ hδt t
    (b := c * (s * s * r)) (a := c * b) (by linear_combination hc) (c * (s * s * r)).2
  exact isUnit_of_mul_isUnit_left
    (ha ▸ IsLocalization.map_units S (⟨a, h⟩ : p.primeCompl) : IsUnit (x * algebraMap H S s))

/-- **The functions on pairs of a point and an eigenvalue are integrally closed**, near a point `t`
of the torus.  Here `R` is étale over the functions `H` of the group at `t`; the class functions are
functions of the torus part `t u ^ l` of a point, `u` near the unit; `L` is an extension of the
fractions of `R` by the germs at the unit, with the group `W` of the reflections in the roots with
value `1` at `t`. -/
theorem exists_eq_sum_char_of_isIntegral {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {ι Λ Y : Type*} [Fintype ι]
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [AddCommGroup Y]
    (D : CellDatum k H ι Λ Y) [D.P.IsReduced] {δ : H} (hδ : δ ∈ classFunctions k H)
    (hδt : D.torus δ = ∏ i, (1 - AddMonoidAlgebra.single (D.P.root i) 1))
    (t : Multiplicative Λ →* k) {l : ℕ} (hl : l ≠ 0) {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} [Fintype W]
    (hW : W = Subgroup.closure {w | ∃ i, t (ofAdd (D.P.root i)) = 1 ∧ D.P.reflection i = w})
    {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Algebra H R]
    [Module.Flat H R] [Algebra.EssFiniteType H R] [Algebra.FormallyUnramified H R]
    (hR : ∀ f : H, IsUnit (algebraMap H R f) ↔ (D.tor t).toAlgHom f ≠ 0)
    [Algebra (FixedPoints.subalgebra k (torusGerm k Λ) W) R]
    (hclass : ∀ f ∈ classFunctions k H, ∀ a : FixedPoints.subalgebra k (torusGerm k Λ) W,
      (a : torusGerm k Λ) = AddMonoidAlgebra.lift k (torusGerm k Λ) Λ
        { toFun := fun x => algebraMap k _ (t x) * torusGerm.char k Λ x ^ l
          map_one' := by simp
          map_mul' := fun x y => by simp only [map_mul, mul_pow]; ring } (D.torus f) →
      algebraMap H R f = algebraMap _ R a)
    {L : Type*} [Field L] [Algebra R L] [FaithfulSMul R L] [Algebra (torusGerm k Λ) L]
    [FaithfulSMul (torusGerm k Λ) L] [MulSemiringAction W L]
    (hA : ∀ a : FixedPoints.subalgebra k (torusGerm k Λ) W, algebraMap R L (algebraMap _ R a) =
      algebraMap (torusGerm k Λ) L a)
    (hK : ∀ (w : W) (x : torusGerm k Λ), w • algebraMap _ L x = algebraMap _ L (w • x))
    (hRL : ∀ (w : W) (r : R), w • algebraMap R L r = algebraMap R L r)
    (hL : ∀ u : L, (∀ w : W, w • u = u) → ∃ r s : R, s ≠ 0 ∧
      algebraMap R L s * u = algebraMap R L r) {u : L} (hu : IsIntegral R u) :
    ∃ (n : ℕ) (c : Fin n → R) (e : Fin n → torusGerm k Λ),
      u = ∑ i, algebraMap R L (c i) * algebraMap _ L (e i) := by
  classical
  -- the values of `t` at the reflected roots
  have ht (i : ι) (hi : t (ofAdd (D.P.root i)) = 1) (j : ι) (hj : t (ofAdd (D.P.root j)) = 1) :
      t (ofAdd (D.P.root (D.P.reflectionPerm i j))) = 1 := by
    rw [D.P.root_reflectionPerm, torusGerm.apply_reflection t D.P hi, hj]
  obtain ⟨J, ε, hJ, hε, hrefl, hdvd, hJ2⟩ := torusGerm.exists_alternating (k := k) D.P
    {i | t (ofAdd (D.P.root i)) = 1} (by simpa using ht) (W := W) (by simpa using hW)
  have hn : IsUnit (Nat.card W : FixedPoints.subalgebra k (torusGerm k Λ) W) := by
    rw [← map_natCast (algebraMap k _)]
    exact (Nat.cast_ne_zero.2 Nat.card_pos.ne').isUnit.map _
  have hS : Subgroup.closure {w : W | ∃ i, t (ofAdd (D.P.root i)) = 1 ∧ D.P.reflection i = w} =
      ⊤ := by
    subst hW
    exact Subgroup.closure_closure_coe_preimage
  obtain ⟨φ, hφ⟩ := exists_alternatingForm (A := FixedPoints.subalgebra k (torusGerm k Λ) W)
    hJ hε hdvd
  obtain ⟨n, e, e', he⟩ := exists_dual_alternating hn hS hJ hε (fun s ⟨i, hi, hs⟩ =>
    hrefl s ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩, hs⟩) φ hφ
  -- the discriminant as an invariant
  let d : FixedPoints.subalgebra k (torusGerm k Λ) W := ⟨J ^ 2, fun w => by
    rcases Int.units_eq_one_or (ε w) with h | h <;> simp [smul_pow', hε, h]⟩
  have hd : d ≠ 0 := fun h => pow_ne_zero 2 hJ (congrArg Subtype.val h)
  obtain ⟨a, ha, ha'⟩ := torusGerm.exists_discriminant t l
    (T := ((algebraMap k (torusGerm k Λ) : k →* torusGerm k Λ).comp t) * torusGerm.char k Λ ^ l)
    (fun x => rfl) D.P hl hW hd hJ2
  have h1 : algebraMap H R δ = algebraMap _ R a := hclass δ hδ a (by
    rw [ha', hδt]
    simp)
  have h2 : algebraMap H R δ ≠ 0 := fun h => (ha.ne_zero_iff.1 hd) <| Subtype.ext <|
    FaithfulSMul.algebraMap_injective (torusGerm k Λ) L <| by
      rw [← hA, ← h1, h, map_zero, ZeroMemClass.coe_zero, map_zero]
  have h3 : Squarefree (algebraMap _ R d) := (ha.map (algebraMap _ R)).squarefree_iff.2 <|
    h1 ▸ squarefree_discriminant D hδ hδt t hR h2
  obtain ⟨c, hc⟩ := exists_eq_sum_of_isIntegral hA hK hRL hL hε hφ he (δ := d) rfl h3 hu
  exact ⟨n, c, e, hc⟩

end StatementNotions.GenusOne
