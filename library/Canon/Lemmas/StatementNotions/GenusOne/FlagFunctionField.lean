/-
The field of a point of a split reductive group with a flag and the roots of its eigenvalues.
-/
import Canon.Lemmas.RingTheory.EtaleFibreProduct
import Canon.Lemmas.StatementNotions.GenusOne.FlagClassFunctions
import Canon.Lemmas.StatementNotions.GenusOne.FlagPointDense
import Canon.Lemmas.StatementNotions.GenusOne.FlagReflections
import Canon.Lemmas.StatementNotions.GenusOne.FractionAction
import Mathlib.RingTheory.Etale.Field

/-!
# The field of flags

Lemmas only.  Near a point `t` of the torus of a split reductive group `G` let `R` be étale over the
functions on `G`, with the invariant functions of the `l`-th roots `u` of the eigenvalues `t u ^ l`
of a point.  There is a field `L` of functions on the triples of a point, a flag that it keeps, and
the roots `u`; the Weyl group of `t` acts on it, and its invariants are the fractions of `R`.

## Main results

* `StatementNotions.GenusOne.exists_flagField`: the field of flags.
* `StatementNotions.GenusOne.formallyEtale_of_isAlgebraic`: it is étale over `R`.
-/

noncomputable section

open HopfAlgebra SatakeCategory IsLocalRing
open Multiplicative (ofAdd)

universe u

namespace StatementNotions.GenusOne

/-- Two maps of local rings agree if they agree on constants and on generators of the maximal
ideal. -/
private theorem eq_of_forall_mem_span {A S : Type*} [CommRing A] [IsLocalRing A] [CommRing S]
    [IsLocalRing S] [IsNoetherianRing S] {φ ψ : A →+* S} {c s : Set A}
    (hc : ∀ a, ∃ b ∈ c, a - b ∈ maximalIdeal A) (hcφ : ∀ b ∈ c, φ b = ψ b)
    (hs : maximalIdeal A ≤ Ideal.span s) (h : ∀ a ∈ s, φ a = ψ a ∧ φ a ∈ maximalIdeal S) :
    φ = ψ := by
  have key (n : ℕ) : ∀ a, φ a - ψ a ∈ maximalIdeal S ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro a
      obtain ⟨b, hb, hab⟩ := hc a
      have h1 : ∀ x ∈ Ideal.span s,
          φ x - ψ x ∈ maximalIdeal S ^ (n + 1) ∧ ψ x ∈ maximalIdeal S := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨h1, h2⟩ := h x hx
          exact ⟨by rw [h1, sub_self]; exact zero_mem _, h1 ▸ h2⟩
        | zero => simp
        | add x y _ _ hx hy =>
          rw [map_add, map_add, add_sub_add_comm]
          exact ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
        | smul a x _ hx =>
          rw [smul_eq_mul, map_mul, map_mul]
          refine ⟨?_, Ideal.mul_mem_left _ _ hx.2⟩
          rw [show φ a * φ x - ψ a * ψ x = φ a * (φ x - ψ x) + (φ a - ψ a) * ψ x by ring, pow_succ]
          exact add_mem (Ideal.mul_mem_left _ _ (pow_succ (maximalIdeal S) n ▸ hx.1))
            (Ideal.mul_mem_mul (ih a) hx.2)
      have h2 := (h1 _ (hs hab)).1
      rwa [map_sub, map_sub, hcφ b hb, sub_sub_sub_cancel_right] at h2
  refine RingHom.ext fun a => sub_eq_zero.1 ?_
  have h3 := (Ideal.mem_iInf (I := fun n => maximalIdeal S ^ n)).2 fun n => key n a
  rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal S).ne_top] at h3

/-- Elements of an integral extension remain integral. -/
private theorem isIntegral_adjoin_range {A K R L : Type*} [CommRing A] [CommRing K] [Algebra A K]
    [Algebra.IsIntegral A K] [CommRing R] [Algebra A R] [CommRing L] [Algebra R L] [Algebra K L]
    (hA : ∀ a : A, algebraMap R L (algebraMap A R a) = algebraMap K L (algebraMap A K a)) :
    Algebra.IsIntegral R (Algebra.adjoin R (Set.range (algebraMap K L))) := by
  let _ : Algebra A L := ((algebraMap R L).comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R L := .of_algebraMap_eq' rfl
  have : IsScalarTower A K L := .of_algebraMap_eq hA
  refine Algebra.IsIntegral.adjoin ?_
  rintro _ ⟨x, rfl⟩
  exact ((Algebra.IsIntegral.isIntegral (R := A) x).algebraMap (B := L)).tower_top

/-- Fractions of integral elements have denominators in the base. -/
private theorem exists_smul_mem_adjoin {A K R L : Type*} [CommRing A] [CommRing K] [Algebra A K]
    [Algebra.IsIntegral A K] [CommRing R] [IsDomain R] [Algebra A R] [Field L] [Algebra R L]
    [FaithfulSMul R L] [Algebra K L]
    (hA : ∀ a : A, algebraMap R L (algebraMap A R a) = algebraMap K L (algebraMap A K a))
    {F : Subfield L} (hF : F = Subfield.closure (Set.range (algebraMap R L) ∪
      Set.range (algebraMap K L))) {u : L} (hu : u ∈ F) : ∃ s : R, s ≠ 0 ∧
      algebraMap R L s * u ∈ Algebra.adjoin R (Set.range (algebraMap K L)) := by
  let B := Algebra.adjoin R (Set.range (algebraMap K L))
  have hB : Algebra.IsIntegral R B := isIntegral_adjoin_range hA
  subst hF
  induction hu using Subfield.closure_induction with
  | mem u hu =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [map_one, one_mul]
    obtain ⟨r, rfl⟩ | hu := hu
    exacts [B.algebraMap_mem r, Algebra.subset_adjoin hu]
  | one => exact ⟨1, one_ne_zero, by rw [map_one, one_mul]; exact one_mem _⟩
  | add u v _ _ hu hv =>
    obtain ⟨s, hs, h⟩ := hu
    obtain ⟨s', hs', h'⟩ := hv
    refine ⟨s * s', mul_ne_zero hs hs', ?_⟩
    rw [map_mul, mul_add, mul_right_comm, mul_assoc _ _ v]
    exact add_mem (mul_mem h (B.algebraMap_mem s')) (mul_mem (B.algebraMap_mem s) h')
  | neg u _ hu =>
    obtain ⟨s, hs, h⟩ := hu
    exact ⟨s, hs, by rw [mul_neg]; exact neg_mem h⟩
  | mul u v _ _ hu hv =>
    obtain ⟨s, hs, h⟩ := hu
    obtain ⟨s', hs', h'⟩ := hv
    refine ⟨s * s', mul_ne_zero hs hs', ?_⟩
    rw [map_mul, mul_mul_mul_comm]
    exact mul_mem h h'
  | inv u _ hu =>
    obtain ⟨s, hs, h⟩ := hu
    rcases eq_or_ne u 0 with rfl | hu
    · exact ⟨1, one_ne_zero, by rw [inv_zero, mul_zero]; exact zero_mem _⟩
    let x : B := ⟨_, h⟩
    have hx : x ≠ 0 := fun h0 => mul_ne_zero ((map_ne_zero_iff _
      (FaithfulSMul.algebraMap_injective R L)).2 hs) hu (congrArg Subtype.val h0)
    obtain ⟨r, hr, y, hy⟩ := (hB.isIntegral x).isAlgebraic.exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero hx)
    refine ⟨r, hr, ?_⟩
    have h1 : algebraMap R L r = algebraMap R L s * u * y := congrArg Subtype.val hy
    rw [h1, mul_right_comm, mul_inv_cancel_right₀ hu]
    exact mul_mem (B.algebraMap_mem s) y.2

/-- In characteristic zero an algebraic extension of the fractions of a domain is étale. -/
theorem formallyEtale_of_isAlgebraic {R L : Type*} [CommRing R] [IsDomain R] [Field L] [CharZero L]
    [Algebra R L] [FaithfulSMul R L] [Algebra.IsAlgebraic R L] : Algebra.FormallyEtale R L := by
  let K := FractionRing R
  let _ : Algebra K L := FractionRing.liftAlgebra R L
  have : IsScalarTower R K L := FractionRing.isScalarTower_liftAlgebra R L
  have : CharZero K := (algebraMap K L).charZero
  have : Algebra.IsAlgebraic K L :=
    (IsFractionRing.comap_isAlgebraic_iff (A := R) (K := K) (C := L)).1 inferInstance
  have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  have : Algebra.FormallyEtale R K := .of_isLocalization (nonZeroDivisors R)
  exact .comp R K L

/-- The point with a flag at the origin of the coordinates. -/
theorem _root_.HopfAlgebra.CellDatum.flagPt_zero {k : Type u} [Field k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)
    {R : Type*} [CommRing R] [Algebra k R] (t : Multiplicative X →* R) :
    D.flagPt t (fun _ => 0) = D.tor t := by
  have h (L : List ι) : (L.map fun i => D.x i (0 : R)).prod = 1 :=
    List.prod_eq_one fun g hg => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
      exact D.x_zero i
  rw [CellDatum.flagPt, CellDatum.lowerPt, CellDatum.borelPt, h, h, mul_one, one_mul, inv_one,
    mul_one]

/-- The value of a function at a point of the torus. -/
theorem _root_.HopfAlgebra.CellDatum.toAlgHom_tor {k : Type u} [Field k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)
    {R : Type*} [CommRing R] [Algebra k R] (t : Multiplicative X →* R) (f : H) :
    (D.tor t).toAlgHom f = AddMonoidAlgebra.lift k R X t (D.torus f) :=
  AlgHom.congr_fun (Points.toAlgHom_ofAlgHom ..) f

/-- The value of a germ at the unit. -/
theorem torusGerm.exists_algHom (k Λ : Type*) [Field k] [AddCommGroup Λ] :
    ∃ e : torusGerm k Λ →ₐ[k] k, ∀ x, e (torusGerm.char k Λ x) = 1 := by
  let c : AddMonoidAlgebra k Λ →+* k := (Bialgebra.counitAlgHom k (AddMonoidAlgebra k Λ)).toRingHom
  have hc (y : (unitIdeal k Λ).primeCompl) : IsUnit (c y) := isUnit_iff_ne_zero.2 y.2
  let e := IsLocalization.lift (S := torusGerm k Λ) hc
  have he (x) : e (algebraMap (AddMonoidAlgebra k Λ) _ x) = c x := IsLocalization.lift_eq hc x
  refine ⟨⟨e, fun r => ?_⟩, fun x => ?_⟩
  · change e _ = r
    rw [IsScalarTower.algebraMap_apply k (AddMonoidAlgebra k Λ) (torusGerm k Λ), he]
    exact (Bialgebra.counitAlgHom k (AddMonoidAlgebra k Λ)).commutes r
  · refine (he _).trans ?_
    simp [c]

/-- The general point near `t` separates the characters. -/
theorem torusGerm.point_injective {k Λ : Type*} [Field k] [AddCommGroup Λ] [Module.Free ℤ Λ]
    (t : Multiplicative Λ →* kˣ) {l : ℕ} (hl : l ≠ 0) : Function.Injective (point t l) := by
  obtain ⟨e, he⟩ := exists_algHom k Λ
  have h (x) : point t l x = algebraMap k _ (t x) * char k Λ x ^ l :=
    (expand_single ..).trans (by rw [one_mul]; rfl)
  have he' (x) : e (point t l x) = t x := by
    rw [h, map_mul, map_pow, he, one_pow, mul_one, AlgHom.commutes]
    rfl
  intro x y hxy
  have h1 : (t x : k) = t y := by rw [← he', hxy, he']
  have h2 : IsUnit (algebraMap k (torusGerm k Λ) (t x)) := (t x).isUnit.map _
  rw [h, h, ← h1, h2.mul_right_inj, ← map_pow, ← map_pow] at hxy
  have : IsAddTorsionFree Λ := Module.isTorsionFree_int_iff_isAddTorsionFree.1 inferInstance
  exact pow_left_injective hl (char_injective hxy)

/-- **The field of flags.**  Let `G` be a split reductive group with functions `H`, and `W` the
group of the reflections in the roots with value `1` at a point `t` of the torus.  Let `R` be a
normal domain, étale over `H`, with a point over `t` and with the `W`-invariant functions of the
`l`-th roots `u` of the eigenvalues `t u ^ l` of a point.  Over a field `L` the general point of `G`
keeps a flag, and has all the roots `u` of its eigenvalues; `W` acts on `L`, its invariants are the
fractions of `R`, and `L` is generated by the `u` over them. -/
theorem exists_flagField {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] {ι Λ Y : Type u} [Finite ι] [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [AddCommGroup Y] (D : CellDatum k H ι Λ Y)
    {b : D.P.Base} (hb : ∀ i, i ∈ D.lpos ↔ b.IsPos i) {r : Y}
    (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r) (t : Multiplicative Λ →* kˣ) {l : ℕ} (hl : l ≠ 0)
    {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} [Finite W]
    (hW : W = Subgroup.closure {w | ∃ i, t (ofAdd (D.P.root i)) = 1 ∧ D.P.reflection i = w})
    {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra H R]
    [Algebra.EssFiniteType H R] [Algebra.FormallyEtale H R] (p : R →+* k)
    (hp : ∀ f : H, p (algebraMap H R f) = torusValue t (D.torus f))
    [Algebra (FixedPoints.subalgebra k (torusGerm k Λ) W) R]
    (hclass : ∀ f ∈ classFunctions k H, ∀ a : FixedPoints.subalgebra k (torusGerm k Λ) W,
      (a : torusGerm k Λ) = torusGerm.expand t l (D.torus f) → algebraMap H R f = algebraMap _ R a)
    (hunr : maximalIdeal (FixedPoints.subalgebra k (torusGerm k Λ) W) ≤
      Ideal.span {a : FixedPoints.subalgebra k (torusGerm k Λ) W |
        ∃ f ∈ classFunctions k H, torusValue t (D.torus f) = 0 ∧
          (a : torusGerm k Λ) = torusGerm.expand t l (D.torus f)}) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : Algebra H L) (_ : IsScalarTower k H L)
      (_ : Algebra R L) (_ : IsScalarTower H R L) (_ : FaithfulSMul R L)
      (_ : Algebra (torusGerm k Λ) L) (_ : IsScalarTower k (torusGerm k Λ) L)
      (_ : FaithfulSMul (torusGerm k Λ) L) (_ : Algebra.IsAlgebraic R L)
      (_ : MulSemiringAction W L) (a : ι → L),
      (∀ a : FixedPoints.subalgebra k (torusGerm k Λ) W,
        algebraMap R L (algebraMap _ R a) = algebraMap (torusGerm k Λ) L a) ∧
      (∀ (w : W) (x : torusGerm k Λ), w • algebraMap _ L x = algebraMap _ L (w • x)) ∧
      (∀ (w : W) (r : R), w • algebraMap R L r = algebraMap R L r) ∧
      (∀ u : L, (∀ w : W, w • u = u) → ∃ r s : R, s ≠ 0 ∧
        algebraMap R L s * u = algebraMap R L r) ∧
      (∀ u : L, ∃ s : R, s ≠ 0 ∧ algebraMap R L s * u ∈
        Algebra.adjoin R (Set.range (algebraMap (torusGerm k Λ) L))) ∧
      ∀ f : H, (D.flagPt ((algebraMap (torusGerm k Λ) L : _ →* L).comp (torusGerm.point t l))
        a).toAlgHom f = algebraMap H L f := by
  let K := torusGerm k Λ
  let A := FixedPoints.subalgebra k K W
  let C := MvPolynomial ι K
  let τ : Multiplicative Λ →* C := (algebraMap K C : _ →* _).comp (torusGerm.point t l)
  let u : H →ₐ[k] C := (D.flagPt τ MvPolynomial.X).toAlgHom
  obtain ⟨e, he⟩ := torusGerm.exists_algHom k Λ
  let q : C →ₐ[k] k := e.comp ((MvPolynomial.aeval (0 : ι → K)).restrictScalars k)
  have hq (i) : q (MvPolynomial.X i) = 0 :=
    (congrArg e (MvPolynomial.aeval_X _ i)).trans (map_zero e)
  have hqC (x : K) : q (MvPolynomial.C x) = e x := congrArg e (MvPolynomial.aeval_C _ x)
  have htor (f : H) : (D.tor τ).toAlgHom f = MvPolynomial.C (torusGerm.expand t l (D.torus f)) := by
    rw [D.toAlgHom_tor]
    exact AlgHom.congr_fun (φ₁ := AddMonoidAlgebra.lift k C Λ τ)
      (φ₂ := (IsScalarTower.toAlgHom k K C).comp (torusGerm.expand t l))
      (AddMonoidAlgebra.algHom_ext (fun x => (AddMonoidAlgebra.lift_single _ _ _).trans
        (one_smul ..)) (Subsingleton.elim _ _)) (D.torus f)
  have hpq : p.comp (algebraMap H R) = q.toRingHom.comp u.toRingHom := by
    refine RingHom.ext fun f => (hp f).trans ?_
    have h1 : q (u f) = (pointsMap k H q (D.flagPt τ MvPolynomial.X)).toAlgHom f := by
      rw [Points.toAlgHom_pointsMap]
      rfl
    refine Eq.trans ?_ h1.symm
    rw [D.map_flagPt, funext hq, D.flagPt_zero, D.toAlgHom_tor]
    refine AlgHom.congr_fun (AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _))
      (D.torus f)
    rw [torusValue_single, one_mul, AddMonoidAlgebra.lift_single, one_smul]
    refine Eq.trans ?_ (hqC _).symm
    change _ = e (torusGerm.expand t l (AddMonoidAlgebra.single _ 1))
    rw [torusGerm.expand_single, map_mul, map_pow, he, one_pow, mul_one, one_mul, AlgHom.commutes]
    rfl
  have : Algebra.FormallySmooth k K := by
    have h := Algebra.smooth_addMonoidAlgebra_finsupp k (Module.Free.ChooseBasisIndex ℤ Λ)
    have : Algebra.Smooth k (AddMonoidAlgebra k Λ) := .of_equiv
      (AddMonoidAlgebra.domCongr k k (Module.Free.chooseBasis ℤ Λ).repr.toAddEquiv.symm)
    have : Algebra.FormallySmooth (AddMonoidAlgebra k Λ) K :=
      .of_isLocalization (unitIdeal k Λ).primeCompl
    exact .comp k (AddMonoidAlgebra k Λ) K
  have : Algebra.FormallySmooth k C := .comp k K C
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  have : Algebra.EssFiniteType k C := .comp k K C
  obtain ⟨S, _, _, _, _, i, j, hi, hj, hij, hgen, huniv⟩ :=
    exists_isLocalRing_of_formallyEtale (k := k) (R := R) (u := u.toRingHom)
      (flagPt_injective D hb hr t hl) p q.toRingHom hpq
  let L := FractionRing S
  have hSL : Function.Injective (algebraMap S L) := IsFractionRing.injective S L
  let _ : Algebra K L := ((algebraMap S L).comp (j.comp MvPolynomial.C)).toAlgebra
  let _ : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K L := .of_algebraMap_eq' rfl
  let _ : Algebra R L := ((algebraMap S L).comp i).toAlgebra
  let _ : Algebra H L := ((algebraMap R L).comp (algebraMap H R)).toAlgebra
  have : IsScalarTower H R L := .of_algebraMap_eq' rfl
  have hHL (f : H) : algebraMap H L f = algebraMap S L (j (u f)) :=
    congrArg (algebraMap S L) (RingHom.congr_fun hij f)
  let φ : C →ₐ[k] L := ⟨(algebraMap S L).comp j, fun c => rfl⟩
  have : IsScalarTower k H L := .of_algebraMap_eq fun c => by
    rw [hHL, AlgHom.commutes]
    exact (φ.commutes c).symm
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).2 (hSL.comp hi)
  have : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).2
    (hSL.comp (hj.comp (MvPolynomial.C_injective ι K)))
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let a (m : ι) : L := φ (MvPolynomial.X m)
  have ha (f : H) : (D.flagPt ((algebraMap K L : _ →* L).comp (torusGerm.point t l)) a).toAlgHom f =
      algebraMap H L f := by
    rw [hHL]
    refine Eq.trans (congrArg (fun g => g.toAlgHom f) (D.map_flagPt φ τ MvPolynomial.X)).symm ?_
    rw [Points.toAlgHom_pointsMap]
    rfl
  -- the two maps of the invariants agree
  obtain ⟨ε, hεi, hεj⟩ := huniv k (RingHom.id k) p q.toRingHom hpq (RingHom.id_comp _)
    (RingHom.id_comp _)
  have hval (f : H) (hf : f ∈ classFunctions k H) (a : A)
      (h : (a : K) = torusGerm.expand t l (D.torus f)) :
      i (algebraMap A R a) = j (MvPolynomial.C (a : K)) := by
    rw [← hclass f hf a h, h, ← htor,
      ← apply_flagPt_of_mem_classFunctions D hb hr hf τ MvPolynomial.X]
    exact RingHom.congr_fun hij f
  have hagree : i.comp (algebraMap A R) = (j.comp MvPolynomial.C).comp (algebraMap A K) := by
    refine eq_of_forall_mem_span (c := Set.range (algebraMap k A)) (fun a => ?_) ?_ hunr ?_
    · obtain ⟨c, hc⟩ := torusGerm.exists_sub_algebraMap_mem_invariants W a
      exact ⟨_, ⟨c, rfl⟩, hc⟩
    · rintro _ ⟨c, rfl⟩
      exact hval (algebraMap k H c) (algebraMap_mem _ c) _ (by
        rw [AlgHomClass.commutes, AlgHom.commutes]
        rfl)
    · rintro a ⟨f, hf, h0, ha⟩
      refine ⟨hval f hf a ha, fun hu => ?_⟩
      have h1 : ε (i (algebraMap A R a)) = 0 := by
        rw [← hclass f hf a ha, ← RingHom.comp_apply, hεi, hp, h0]
      exact (hu.map ε).ne_zero h1
  have hA (a : A) : algebraMap R L (algebraMap A R a) = algebraMap K L a :=
    congrArg (algebraMap S L) (RingHom.congr_fun hagree a)
  -- the point and its eigenvalues generate the field
  have hL (x : L) : ∃ s : R, s ≠ 0 ∧
      algebraMap R L s * x ∈ Algebra.adjoin R (Set.range (algebraMap K L)) := by
    refine exists_smul_mem_adjoin (A := A) (K := K) hA rfl ?_
    let F := Subfield.closure (Set.range (algebraMap R L) ∪ Set.range (algebraMap K L))
    have hR (s : R) : algebraMap R L s ∈ F := Subfield.subset_closure (Or.inl ⟨s, rfl⟩)
    have hK (x : K) : algebraMap K L x ∈ F := Subfield.subset_closure (Or.inr ⟨x, rfl⟩)
    let F' : IntermediateField k L := F.toIntermediateField fun c => hK (algebraMap k K c)
    have hF (m : ι) : a m ∈ F' := coord_mem_of_flagPt D hb hr (F := F')
      (t := (algebraMap K L : _ →* L).comp (torusGerm.point t l)) ?_ (fun x => hK _)
      (fun f => ha f ▸ hR (algebraMap H R f)) m
    · have hC (c : C) : φ c ∈ F := by
        induction c using MvPolynomial.induction_on with
        | C x => exact hK x
        | add c d hc hd => rw [map_add]; exact add_mem hc hd
        | mul_X c m hc => rw [map_mul]; exact mul_mem hc (hF m)
      have hS : Subring.closure (Set.range i ∪ Set.range j) ≤
          F.toSubring.comap (algebraMap S L) := by
        refine Subring.closure_le.2 ?_
        rintro _ (⟨s, rfl⟩ | ⟨c, rfl⟩)
        exacts [hR s, hC c]
      have hS' (s : S) : algebraMap S L s ∈ F := by
        obtain ⟨d, hd, hd0, h⟩ := hgen s
        have h1 : algebraMap S L d ≠ 0 := (map_ne_zero_iff _ hSL).2 hd0
        have h2 := F.mul_mem (F.inv_mem (hS hd)) (hS h)
        rwa [map_mul, inv_mul_cancel_left₀ h1] at h2
      obtain ⟨s, d, -, rfl⟩ := IsFractionRing.div_surjective (A := S) x
      exact F.div_mem (hS' s) (hS' d)
    · exact (FaithfulSMul.algebraMap_injective K L).comp (torusGerm.point_injective t hl)
  -- the reflections
  have hinv (s : R) (x : K) (h : algebraMap R L s = algebraMap K L x) (w : W) : w • x = x := by
    obtain ⟨w, hw⟩ := w
    change w • x = x
    rw [hW] at hw
    induction hw using Subgroup.closure_induction with
    | mem w h' =>
      obtain ⟨m, hm, rfl⟩ := h'
      exact reflection_smul_eq_of_apply_eq D hb t l p hp q hq i j
        (fun B _ ε _ φ ψ h => huniv B ε φ ψ (RingHom.ext h)) hm (hSL h)
    | one => exact one_smul _ x
    | mul v w _ _ hv hw => rw [mul_smul, hw, hv]
    | inv w _ hw => rw [inv_smul_eq_iff, hw]
  have hB := isIntegral_adjoin_range hA
  have : Algebra.IsAlgebraic R L := ⟨fun x => by
    obtain ⟨s, hs, h⟩ := hL x
    refine IsAlgebraic.iff_exists_smul_integral.2 ⟨s, hs, ?_⟩
    rw [Algebra.smul_def]
    exact (hB.isIntegral ⟨_, h⟩).map (Subalgebra.val _)⟩
  obtain ⟨_, h1, h2, h3⟩ := exists_mulSemiringAction (A := A) (K := K) (W := W) hA hinv hL
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, a, hA, h1, h2, h3, hL, ha⟩

end StatementNotions.GenusOne
