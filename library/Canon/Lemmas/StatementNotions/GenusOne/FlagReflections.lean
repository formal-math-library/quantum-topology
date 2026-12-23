/-
Functions near a point of the torus that only depend on the eigenvalues.
-/
import Canon.Lemmas.StatementNotions.GenusOne.FlagPoint
import Canon.Lemmas.StatementNotions.GenusOne.TorusInvariants
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Functions of the eigenvalues are invariant under reflections

Lemmas only.  The reflection in a root `α` comes from the curve `x_α(c) x_{-α}(-c) x_α(c)` in the
group, which at `c = 1` is a Weyl representative.  Near a point `t` of the torus with `α(t) = 1`,
conjugation by this curve joins a point of the torus to its reflection and keeps the eigenvalues.
So a function on an étale neighbourhood of `t` in the group that only depends on the eigenvalues is
invariant under the reflection.

## Main definitions

* `HopfAlgebra.CellDatum.weylCurve`: the curve.

## Main results

* `StatementNotions.GenusOne.exists_lift_weylCurve`: the curve lifts to étale neighbourhoods.
* `StatementNotions.GenusOne.reflection_smul_eq_of_apply_eq`: the invariance.
-/

noncomputable section

open HopfAlgebra
open Multiplicative (ofAdd)

universe u

section Lifts

variable {A R B C : Type*} [CommRing A] [CommRing R] [CommRing B] [CommRing C] [Algebra A R]

/-- Maps out of a formally smooth algebra lift along surjections with nilpotent kernels. -/
theorem Algebra.FormallySmooth.exists_ringHom_comp_eq [Algebra.FormallySmooth A R] {α : A →+* B}
    {β : R →+* C} {π : B →+* C} (hπ : Function.Surjective π) (hn : IsNilpotent (RingHom.ker π))
    (h : β.comp (algebraMap A R) = π.comp α) :
    ∃ g : R →+* B, g.comp (algebraMap A R) = α ∧ π.comp g = β := by
  let := α.toAlgebra
  let := (π.comp α).toAlgebra
  let β' : R →ₐ[A] C := { β with commutes' := fun a => RingHom.congr_fun h a }
  let π' : B →ₐ[A] C := { π with commutes' := fun _ => rfl }
  have hn' : IsNilpotent (RingHom.ker (π' : B →+* C)) := hn
  refine ⟨(Algebra.FormallySmooth.liftOfSurjective β' π' hπ hn').toRingHom,
    AlgHom.comp_algebraMap _, RingHom.ext fun x => ?_⟩
  exact Algebra.FormallySmooth.liftOfSurjective_apply β' π' hπ hn' x

/-- Maps out of a formally unramified algebra are determined up to nilpotent ideals. -/
theorem Algebra.FormallyUnramified.ringHom_eq [Algebra.FormallyUnramified A R] {g g' : R →+* B}
    {π : B →+* C} (hn : IsNilpotent (RingHom.ker π))
    (h : g.comp (algebraMap A R) = g'.comp (algebraMap A R)) (h' : π.comp g = π.comp g') :
    g = g' := by
  let := (g.comp (algebraMap A R)).toAlgebra
  let f : R →ₐ[A] B := { g with commutes' := fun _ => rfl }
  let f' : R →ₐ[A] B := { g' with commutes' := fun a => (RingHom.congr_fun h a).symm }
  exact congrArg AlgHom.toRingHom (Algebra.FormallyUnramified.lift_unique_of_ringHom π hn f f' h')

end Lifts

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

/-- The curve from the unit to a Weyl representative. -/
def weylCurve (m : ι) {R : Type*} [CommRing R] [Algebra k R] (c : R) : Points k H R :=
  D.x m c * D.x (D.opp m) (-c) * D.x m c

theorem map_weylCurve (m : ι) {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (c : R) : pointsMap k H φ (D.weylCurve m c) = D.weylCurve m (φ c) := by
  simp only [weylCurve, map_mul, map_x, map_neg]

theorem map_weylCurve_conj_tor (m : ι) {R S : Type*} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] (φ : R →ₐ[k] S) (c : R) (t : Multiplicative X →* R) :
    pointsMap k H φ (D.weylCurve m c * D.tor t * (D.weylCurve m c)⁻¹) =
      D.weylCurve m (φ c) * D.tor ((φ : R →* S).comp t) * (D.weylCurve m (φ c))⁻¹ := by
  rw [map_mul, map_mul, map_inv, map_weylCurve, map_tor]

/-- The curve centralises the torus points where the root is 1. -/
theorem weylCurve_conj_tor {m : ι} {R : Type*} [CommRing R] [Algebra k R]
    {t : Multiplicative X →* R} (ht : t (ofAdd (D.P.root m)) = 1) (c : R) :
    D.weylCurve m c * D.tor t * (D.weylCurve m c)⁻¹ = D.tor t := by
  have ht' : t (ofAdd (D.P.root (D.opp m))) = 1 := by
    rw [← one_mul (t _), ← ht, ← map_mul, ← ofAdd_add, RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply_self, add_neg_cancel, ofAdd_zero, map_one, ht]
  have h {i : ι} (hi : t (ofAdd (D.P.root i)) = 1) (r : R) : Commute (D.x i r) (D.tor t) := by
    have h1 := D.tor_x t i r
    rw [hi, one_mul] at h1
    exact (mul_inv_eq_iff_eq_mul.1 h1).symm
  exact mul_inv_eq_of_eq_mul (((h ht c).mul_left (h ht' _)).mul_left (h ht c))

/-- The curve near the unit, in coordinates on the big cell. -/
theorem exists_weylCurve_eq (m : ι) : ∃ (s : Multiplicative X →* PowerSeries k)
    (e f : PowerSeries k), PowerSeries.constantCoeff e = 0 ∧ PowerSeries.constantCoeff f = 0 ∧
      D.weylCurve m PowerSeries.X = D.x (D.opp m) e * D.tor s * D.x m f := by
  let F := FractionRing (PowerSeries k)
  let φ : PowerSeries k →ₐ[k] F := IsScalarTower.toAlgHom k (PowerSeries k) F
  have hφ : Function.Injective φ := IsFractionRing.injective (PowerSeries k) F
  have hu : IsUnit (1 + PowerSeries.X * -PowerSeries.X : PowerSeries k) := by
    simp [PowerSeries.isUnit_iff_constantCoeff]
  let v := hu.unit
  have hv : (v : PowerSeries k) = 1 + PowerSeries.X * -PowerSeries.X := hu.unit_spec
  have hv' : φ v = 1 + φ PowerSeries.X * -φ PowerSeries.X := by
    rw [hv, map_add, map_one, map_mul, map_neg]
  have h0 : 1 + φ PowerSeries.X * -φ PowerSeries.X ≠ 0 := hv' ▸ (v.isUnit.map φ).ne_zero
  have hdiv (y : PowerSeries k) :
      φ y / (1 + φ PowerSeries.X * -φ PowerSeries.X) = φ (y * ↑v⁻¹) := by
    rw [div_eq_iff h0, ← hv', ← map_mul, mul_assoc, v.inv_mul, mul_one]
  let v' : PowerSeries k := ↑v⁻¹
  refine ⟨cocharacterPoint (D.P.coroot' m) v, -PowerSeries.X * v',
    PowerSeries.X * v' + PowerSeries.X, by simp, by simp, pointsMap_injective hφ ?_⟩
  have hdiv' : -φ PowerSeries.X / (1 + φ PowerSeries.X * -φ PowerSeries.X) =
      φ (-PowerSeries.X * v') := (congrArg (· / _) (map_neg φ _).symm).trans (hdiv _)
  have hs : D.cotor m (Units.mk0 _ h0) =
      D.tor ((φ : _ →* F).comp (cocharacterPoint (D.P.coroot' m) v)) := by
    refine congrArg D.tor (MonoidHom.ext fun y => ?_)
    have h : Units.map (φ : PowerSeries k →* F) v = Units.mk0 _ h0 := Units.ext hv'
    rw [← h]
    simp only [cocharacterPoint, MonoidHom.comp_apply, Units.coeHom_apply, zpowersHom_apply]
    exact congrArg Units.val (map_zpow (Units.map (φ : PowerSeries k →* F)) v _).symm
  rw [map_weylCurve, weylCurve, D.x_swap m _ _ h0, map_mul, map_mul, map_x, map_x, map_tor,
    map_add, x_add, hdiv, hdiv', hs, ← mul_assoc]

variable {D} in
/-- Conjugates of torus points near the unit, in coordinates of flags. -/
theorem conj_tor_eq {R : Type*} [CommRing R] [Algebra k R] (m : ι) (s t : Multiplicative X →* R)
    (e f : R) : D.x (D.opp m) e * D.tor s * D.x m f * D.tor t *
      (D.x (D.opp m) e * D.tor s * D.x m f)⁻¹ =
        D.x (D.opp m) e * (D.tor t * D.x m (s (ofAdd (D.P.root m)) *
          (t (ofAdd (-D.P.root m)) * f - f))) * (D.x (D.opp m) e)⁻¹ := by
  have h1 : D.x m f * D.tor t = D.tor t * D.x m (t (ofAdd (-D.P.root m)) * f) := by
    have h := D.tor_x t m (t (ofAdd (-D.P.root m)) * f)
    rw [← mul_assoc, ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one, one_mul] at h
    exact (mul_inv_eq_iff_eq_mul.1 h).symm
  rw [← D.tor_x, sub_eq_add_neg, x_add, ← x_inv]
  simp only [mul_inv_rev, mul_assoc]
  rw [← mul_assoc (D.x m f) (D.tor t), h1]
  simp only [← mul_assoc]
  rw [mul_assoc _ (D.tor s) (D.tor t), D.tor_comm]
  simp only [← mul_assoc]

/-- Products of root points with one nontrivial factor. -/
theorem prod_map_x_eq {R : Type*} [CommRing R] [Algebra k R] {L : List ι} (hL : L.Nodup) {m : ι}
    (hm : m ∈ L) {a : ι → R} (ha : ∀ i ∈ L, i ≠ m → a i = 0) :
    (L.map fun i => D.x i (a i)).prod = D.x m (a m) := by
  induction L with
  | nil => simp at hm
  | cons i L ih =>
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.prod_cons]
    obtain rfl | hm := List.mem_cons.1 hm
    · rw [List.prod_eq_one, mul_one]
      rintro _ h
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
      rw [ha j (List.mem_cons_of_mem _ hj) (fun h => hL.1 (h ▸ hj)), x_zero]
    · rw [ha i List.mem_cons_self (fun h => hL.1 (h ▸ hm)), x_zero, one_mul,
        ih hL.2 hm fun j hj => ha j (List.mem_cons_of_mem _ hj)]

/-- The points with a flag that lie over one root. -/
theorem flagPt_eq {R : Type*} [CommRing R] [Algebra k R] {m : ι} (hm : m ∈ D.lpos)
    (hm' : D.opp m ∈ D.lneg) (t : Multiplicative X →* R) {a : ι → R}
    (ha : ∀ i, i ≠ m → i ≠ D.opp m → a i = 0) : D.flagPt t a =
      D.x (D.opp m) (a (D.opp m)) * (D.tor t * D.x m (a m)) * (D.x (D.opp m) (a (D.opp m)))⁻¹ := by
  rw [flagPt, lowerPt, borelPt, D.prod_map_x_eq D.lneg_nodup hm' fun i hi =>
    ha i fun h => (D.mem_lneg_iff i).1 hi (h ▸ hm), D.prod_map_x_eq D.lpos_nodup hm fun i hi h =>
      ha i h fun h => (D.mem_lneg_iff _).1 hm' (h ▸ hi)]

open PowerSeries in
/-- Near the unit, the curve moves a torus point among the points with a flag near it. -/
theorem exists_flagPt_eq {m : ι} (hm : m ∈ D.lpos) (hm' : D.opp m ∈ D.lneg) {B : Type*}
    [CommRing B] [Algebra k B] (t : Multiplicative X →* PowerSeries B) :
    ∃ a : ι → PowerSeries B, (∀ i, constantCoeff (a i) = 0) ∧
      D.flagPt t a = D.weylCurve m PowerSeries.X * D.tor t * (D.weylCurve m PowerSeries.X)⁻¹ := by
  classical
  obtain ⟨s, e, f, he, hf, h⟩ := D.exists_weylCurve_eq m
  let φ : PowerSeries k →ₐ[k] PowerSeries B := mapAlgHom (Algebra.ofId k B)
  have hφ (y : PowerSeries k) : constantCoeff (φ y) = algebraMap k B (constantCoeff y) := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
    exact coeff_map _ 0 y
  have h1 := congrArg (pointsMap k H φ) h
  rw [map_weylCurve, map_mul, map_mul, map_x, map_x, map_tor,
    show φ PowerSeries.X = PowerSeries.X from map_X _] at h1
  let d : PowerSeries B := (φ : _ →* PowerSeries B).comp s (ofAdd (D.P.root m)) *
    (t (ofAdd (-D.P.root m)) * φ f - φ f)
  have hne : D.opp m ≠ m := fun h => (D.mem_lneg_iff _).1 hm' (by rwa [h])
  refine ⟨fun i => if i = m then d else if i = D.opp m then φ e else 0, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs
    · rw [map_mul, map_sub, map_mul, hφ, hf, map_zero, mul_zero, sub_zero, mul_zero]
    · rw [hφ, he, map_zero]
    · exact map_zero _
  · rw [h1, conj_tor_eq, D.flagPt_eq hm hm' t fun i hi hi' => by rw [if_neg hi, if_neg hi'],
      if_pos rfl, if_neg hne, if_pos rfl]

end HopfAlgebra.CellDatum

namespace StatementNotions.GenusOne

/-- **The curve to a reflection lifts to an étale neighbourhood** of the point `t`.  Conjugation by
the curve moves the point `τ` near `t` to its reflection `σ τ`, and the functions on the
neighbourhood change by `σ`. -/
theorem exists_lift_weylCurve {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    {ι Λ Y : Type*} [AddCommGroup Λ] [AddCommGroup Y] (D : CellDatum k H ι Λ Y)
    {t : Multiplicative Λ →* kˣ} {R : Type*} [CommRing R] [Algebra H R] [Algebra.FormallyEtale H R]
    {p : R →+* k} (hp : ∀ f : H, p (algebraMap H R f) = torusValue t (D.torus f)) {m : ι}
    (hm : t (ofAdd (D.P.root m)) = 1) {B : Type*} [CommRing B] [Algebra k B] {ρ : B →ₐ[k] k}
    (hρ : IsNilpotent (RingHom.ker ρ)) {τ : Multiplicative Λ →* B} (hτ : ∀ y, ρ (τ y) = t y)
    {σ : B →ₐ[k] B} (hσ : ∀ z, ρ (σ z) = ρ z) (hστ : (σ : B →* B).comp τ = D.reflect m τ) :
    ∃ g : R →+* Polynomial B, (∀ f : H, g (algebraMap H R f) =
        (D.weylCurve m Polynomial.X * D.tor ((algebraMap B (Polynomial B) : _ →* _).comp τ) *
          (D.weylCurve m Polynomial.X)⁻¹).toAlgHom f) ∧
      (∀ y b, ρ (Polynomial.eval b (g y)) = p y) ∧
        ∀ y, Polynomial.eval 1 (g y) = σ (Polynomial.eval 0 (g y)) := by
  let τC : Multiplicative Λ →* Polynomial B := (algebraMap B (Polynomial B) : _ →* _).comp τ
  let γ : Points k H (Polynomial B) :=
    D.weylCurve m Polynomial.X * D.tor τC * (D.weylCurve m Polynomial.X)⁻¹
  let π : Polynomial B →ₐ[k] Polynomial k := Polynomial.mapAlgHom ρ
  have hπ : Function.Surjective π :=
    Polynomial.map_surjective _ fun a => ⟨algebraMap k B a, ρ.commutes a⟩
  have hnπ : IsNilpotent (RingHom.ker π.toRingHom) := by
    obtain ⟨n, hn⟩ := hρ
    refine ⟨n, ?_⟩
    change RingHom.ker (Polynomial.mapRingHom (ρ : B →+* k)) ^ n = _
    rw [Polynomial.ker_mapRingHom, ← Ideal.map_pow]
    exact (congrArg (Ideal.map _) hn).trans Ideal.map_bot
  obtain ⟨g, hg, hg'⟩ := Algebra.FormallySmooth.exists_ringHom_comp_eq (A := H)
    (α := γ.toAlgHom.toRingHom) (β := Polynomial.C.comp p) (π := π.toRingHom) hπ hnπ (by
      have h1 (y : Multiplicative Λ) : π (τC y) = algebraMap k (Polynomial k) (t y) :=
        (Polynomial.map_C _).trans (congrArg Polynomial.C (hτ y))
      have h2 (a : AddMonoidAlgebra k Λ) : AddMonoidAlgebra.lift k (Polynomial k) Λ
          ((π : _ →* Polynomial k).comp τC) a = Polynomial.C (torusValue t a) := by
        induction a using AddMonoidAlgebra.induction_linear with
        | zero => simp only [map_zero]
        | add a b ha hb => simp only [map_add, ha, hb]
        | single y c =>
          rw [AddMonoidAlgebra.lift_single, torusValue_single, Algebra.smul_def, map_mul]
          exact congrArg _ (h1 _)
      refine RingHom.ext fun f => ?_
      have h3 := congrArg (fun z => Points.toAlgHom z f)
        ((D.map_weylCurve_conj_tor m π Polynomial.X τC).trans
          (D.weylCurve_conj_tor ((h1 _).trans (by rw [hm, Units.val_one, map_one])) _))
      rw [Points.toAlgHom_pointsMap] at h3
      exact (congrArg Polynomial.C (hp f)).trans ((h2 (D.torus f)).symm.trans h3.symm))
  have hgp (y : R) (b : B) : ρ (Polynomial.eval b (g y)) = p y := by
    have h1 := congrArg (Polynomial.eval (ρ b)) (RingHom.congr_fun hg' y)
    exact (Polynomial.eval_map_apply (f := (ρ : B →+* k)) b).symm.trans
      (h1.trans Polynomial.eval_C)
  refine ⟨g, fun f => RingHom.congr_fun hg f, hgp, ?_⟩
  let ev (b : B) : Polynomial B →ₐ[k] B :=
    (Polynomial.aeval b : Polynomial B →ₐ[B] B).restrictScalars k
  have hev (b : B) : pointsMap k H (ev b) γ =
      D.weylCurve m b * D.tor τ * (D.weylCurve m b)⁻¹ := by
    have h1 : ev b Polynomial.X = b := Polynomial.aeval_X b
    have h2 : (ev b : _ →* B).comp τC = τ := MonoidHom.ext fun y => Polynomial.aeval_C b (τ y)
    rw [D.map_weylCurve_conj_tor, h1, h2]
  have h0 : pointsMap k H (ev 0) γ = D.tor τ := by
    have h1 : D.weylCurve m (0 : B) = 1 := by
      rw [CellDatum.weylCurve, neg_zero, D.x_zero, D.x_zero, one_mul, one_mul]
    rw [hev, h1, one_mul, inv_one, mul_one]
  have h1 : pointsMap k H (ev 1) γ = D.tor (D.reflect m τ) :=
    (hev 1).trans (mul_inv_eq_of_eq_mul (D.w_tor m τ))
  refine RingHom.congr_fun (f := (Polynomial.evalRingHom 1).comp g)
    (g := σ.toRingHom.comp ((Polynomial.evalRingHom 0).comp g)) ?_
  refine Algebra.FormallyUnramified.ringHom_eq (A := H) (π := ρ.toRingHom) hρ
    (RingHom.ext fun f => ?_) (RingHom.ext fun y => ?_)
  · have h2 := congrArg (fun z => Points.toAlgHom z f) ((D.map_tor σ τ).trans
      ((congrArg D.tor hστ).trans h1.symm))
    rw [← h0, Points.toAlgHom_pointsMap, Points.toAlgHom_pointsMap, Points.toAlgHom_pointsMap] at h2
    exact ((congrArg (ev 1) (RingHom.congr_fun hg f)).trans h2.symm).trans
      (congrArg (fun z => σ (ev 0 z)) (RingHom.congr_fun hg f).symm)
  · exact (hgp y 1).trans ((hσ _).trans (hgp y 0)).symm

/-- **Functions on an étale neighbourhood of the point `t` that are functions of the eigenvalues are
invariant** under the reflections that fix `t`.  Here `S` is the local ring of the family of flags
over the neighbourhood. -/
theorem reflection_smul_eq_of_apply_eq {k : Type u} [Field k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {ι Λ Y : Type u} [AddCommGroup Λ] [Module.Finite ℤ Λ] [AddCommGroup Y]
    (D : CellDatum k H ι Λ Y) {b : D.P.Base} (hb : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
    (t : Multiplicative Λ →* kˣ) (l : ℕ) {R : Type u} [CommRing R] [Algebra H R]
    [Algebra.FormallyEtale H R] (p : R →+* k)
    (hp : ∀ f : H, p (algebraMap H R f) = torusValue t (D.torus f))
    (q : MvPolynomial ι (torusGerm k Λ) →ₐ[k] k) (hq : ∀ i, q (MvPolynomial.X i) = 0)
    {S : Type u} [CommRing S] (i : R →+* S) (j : MvPolynomial ι (torusGerm k Λ) →+* S)
    (hS : ∀ (B : Type u) [CommRing B] (ε : B →+* k) [IsLocalHom ε] (φ : R →+* B)
      (ψ : MvPolynomial ι (torusGerm k Λ) →+* B),
      (∀ f : H, φ (algebraMap H R f) =
        ψ ((D.flagPt ((algebraMap (torusGerm k Λ) (MvPolynomial ι (torusGerm k Λ)) : _ →* _).comp
          (torusGerm.point t l)) MvPolynomial.X).toAlgHom f)) →
      ε.comp φ = p → ε.comp ψ = q → ∃ Φ : S →+* B, Φ.comp i = φ ∧ Φ.comp j = ψ)
    {m : ι} (hm : t (ofAdd (D.P.root m)) = 1) {r : R} {x : torusGerm k Λ}
    (h : i r = j (MvPolynomial.C x)) : D.P.reflection m • x = x := by
  classical
  have : Finite ι := by
    refine Set.finite_univ_iff.1 ((D.lneg ++ D.lpos).finite_toSet.subset fun i _ => ?_)
    rw [Set.mem_ofPred_eq, List.mem_append, D.mem_lneg_iff]
    exact (em _).symm
  wlog hml : m ∈ D.lpos generalizing m
  · have h1 := this (m := D.opp m) (by
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, ofAdd_neg, map_inv,
        hm, inv_one]) ((hb _).2 ((RootPairing.Base.IsPos.neg_iff_not b m).2 (mt (hb m).2 hml)))
    rwa [RootPairing.reflection_reflectionPerm, ← sq, RootPairing.reflection_sq, one_mul] at h1
  have hml' : D.opp m ∈ D.lneg := (D.mem_lneg_iff _).2 fun h1 =>
    (RootPairing.Base.IsPos.neg_iff_not b m).1 ((hb _).1 h1) ((hb m).1 hml)
  let K := torusGerm k Λ
  let 𝔪 : Ideal K := IsLocalRing.maximalIdeal K
  let res : K →ₐ[k] k := q.comp (IsScalarTower.toAlgHom k K (MvPolynomial ι K))
  have hres : RingHom.ker res = 𝔪 :=
    IsLocalRing.ker_eq_maximalIdeal res.toRingHom fun a => ⟨algebraMap k K a, res.commutes a⟩
  let s : K →ₐ[k] K := MulSemiringAction.toAlgHom k K (D.P.reflection m)
  have hs (y : K) : res (s y) = res y := by
    have h1 : RingHom.ker (res.comp s) = 𝔪 := IsLocalRing.ker_eq_maximalIdeal
      (res.comp s).toRingHom fun a => ⟨algebraMap k K a, (res.comp s).commutes a⟩
    have h2 : y - algebraMap k K (res y) ∈ RingHom.ker (res.comp s) := by
      rw [h1, ← hres, RingHom.mem_ker, map_sub, res.commutes]
      exact sub_self _
    rw [RingHom.mem_ker, map_sub, (res.comp s).commutes] at h2
    exact sub_eq_zero.1 h2
  suffices key : ∀ N : ℕ, s x - x ∈ 𝔪 ^ (N + 1) by
    have h1 : s x - x ∈ ⨅ N : ℕ, 𝔪 ^ N := by
      refine Ideal.mem_iInf.2 fun N => Ideal.pow_le_pow_right N.le_succ (key N)
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing 𝔪 (Ideal.IsPrime.ne_top inferInstance)] at h1
    exact sub_eq_zero.1 h1
  intro N
  let B := K ⧸ 𝔪 ^ (N + 1)
  let κ : K →ₐ[k] B := Ideal.Quotient.mkₐ k (𝔪 ^ (N + 1))
  let resB : B →ₐ[k] k := Ideal.Quotient.liftₐ (𝔪 ^ (N + 1)) res fun y hy =>
    RingHom.mem_ker.1 (hres.ge (Ideal.pow_le_self N.succ_ne_zero hy))
  have hnB : IsNilpotent (RingHom.ker resB) := by
    refine ⟨N + 1, le_bot_iff.1 ((Ideal.pow_right_mono (J := 𝔪.map κ) ?_ _).trans ?_)⟩
    · intro z hz
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact Ideal.mem_map_of_mem κ (hres.le hz)
    · rw [← Ideal.map_pow]
      exact (Ideal.map_quotient_self _).le
  have h𝔪 : 𝔪 ≤ 𝔪.comap s := fun y hy => by
    rw [Ideal.mem_comap, ← hres, RingHom.mem_ker, hs]
    exact hres.ge hy
  let σ : B →ₐ[k] B := Ideal.quotientMapₐ (𝔪 ^ (N + 1)) s
    ((Ideal.pow_right_mono h𝔪 _).trans (Ideal.le_comap_pow s _))
  have hσ (y : K) : σ (κ y) = κ (s y) := rfl
  have hresσ (z : B) : resB (σ z) = resB z := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact hs y
  let τ : Multiplicative Λ →* B := (κ : K →* B).comp (torusGerm.point t l)
  have hpoint (y : Λ) : torusGerm.point t l (ofAdd y) =
      algebraMap k K (t (ofAdd y)) * torusGerm.char k Λ (ofAdd y) ^ l :=
    (torusGerm.expand_single t l y 1).trans (by rw [one_mul])
  have hchar (y : Λ) : res (torusGerm.char k Λ (ofAdd y)) = 1 := by
    have h1 : torusGerm.char k Λ (ofAdd y) - 1 ∈ RingHom.ker res := by
      rw [hres, torusGerm.char_apply, ← map_one (algebraMap (AddMonoidAlgebra k Λ) K), ← map_sub,
        IsLocalization.AtPrime.to_map_mem_maximal_iff K (unitIdeal k Λ), RingHom.mem_ker]
      simp
    rw [RingHom.mem_ker, map_sub, map_one] at h1
    exact sub_eq_zero.1 h1
  have hτ (y : Multiplicative Λ) : resB (τ y) = t y := by
    change res (torusGerm.point t l (ofAdd y.toAdd)) = _
    rw [hpoint, map_mul, map_pow, hchar, one_pow, mul_one, res.commutes]
    rfl
  have hστ : (σ : B →* B).comp τ = D.reflect m τ := by
    refine MonoidHom.ext fun y => ?_
    have h1 : t (ofAdd (D.P.reflection m y.toAdd)) = t y := by
      rw [RootPairing.reflection_apply, sub_eq_add_neg, ofAdd_add, ofAdd_neg, ofAdd_zsmul, map_mul,
        map_inv, map_zpow, hm, one_zpow, inv_one, mul_one]
      rfl
    change κ (D.P.reflection m • torusGerm.point t l (ofAdd y.toAdd)) =
      κ (torusGerm.point t l (ofAdd (D.P.reflection m y.toAdd)))
    rw [hpoint, hpoint, h1, smul_mul', smul_pow', torusGerm.smul_algebraMap_self,
      torusGerm.smul_char]
    rfl
  obtain ⟨g, hg, hgp, hgσ⟩ := exists_lift_weylCurve D hp hm hnB hτ hresσ hστ
  have hgr : g r = Polynomial.C (κ x) := by
    let c : Polynomial B →ₐ[k] PowerSeries B :=
      { (Polynomial.coeToPowerSeries.ringHom : Polynomial B →+* PowerSeries B) with
        commutes' := fun y => (Polynomial.coe_C _).trans (PowerSeries.algebraMap_apply ..).symm }
    obtain ⟨a, ha, h1⟩ := D.exists_flagPt_eq hml hml'
      ((c : Polynomial B →* PowerSeries B).comp ((algebraMap B (Polynomial B) : _ →* _).comp τ))
    let ε : PowerSeries B →+* k := resB.toRingHom.comp PowerSeries.constantCoeff
    have hε : IsLocalHom ε := ⟨fun z hz => by
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (PowerSeries.constantCoeff z)
      have h3 : IsUnit (res y) := by
        change IsUnit (resB (PowerSeries.constantCoeff z)) at hz
        rwa [← hy] at hz
      rw [PowerSeries.isUnit_iff_constantCoeff, ← hy]
      exact (IsLocalRing.notMem_maximalIdeal.1 fun h4 => h3.ne_zero (hres.ge h4)).map κ⟩
    let ψ : MvPolynomial ι K →ₐ[k] PowerSeries B :=
      (MvPolynomial.aeval a : MvPolynomial ι K →ₐ[K] PowerSeries B).restrictScalars k
    have hψ (y : K) : ψ (MvPolynomial.C y) = c (Polynomial.C (κ y)) :=
      ((MvPolynomial.aeval_C a y).trans (PowerSeries.algebraMap_apply ..)).trans
        (Polynomial.coe_C (κ y)).symm
    obtain ⟨Φ, hΦ, hΦ'⟩ := hS (PowerSeries B) ε (c.toRingHom.comp g) ψ.toRingHom (fun f => by
      have h2 := congrArg (fun z => Points.toAlgHom z f) ((D.map_weylCurve_conj_tor m c
        Polynomial.X ((algebraMap B (Polynomial B) : _ →* _).comp τ)).trans
          ((congrArg (fun z => D.weylCurve m z * _ * (D.weylCurve m z)⁻¹)
            (Polynomial.coe_X : c Polynomial.X = PowerSeries.X)).trans h1.symm))
      have h3 := congrArg (fun z => Points.toAlgHom z f) (D.map_flagPt ψ
        ((algebraMap K (MvPolynomial ι K) : K →* MvPolynomial ι K).comp (torusGerm.point t l))
        MvPolynomial.X)
      rw [Points.toAlgHom_pointsMap] at h2 h3
      refine ((congrArg c (hg f)).trans h2).trans (Eq.trans ?_ h3.symm)
      refine congrArg (fun z => Points.toAlgHom z f) (congrArg₂ D.flagPt ?_ ?_)
      · exact MonoidHom.ext fun y => (hψ _).symm
      · exact funext fun i => (MvPolynomial.aeval_X a i).symm) (RingHom.ext fun y => by
      refine Eq.trans (congrArg resB ?_) (hgp y 0)
      exact (Polynomial.constantCoeff_coe (g y)).trans (Polynomial.coeff_zero_eq_eval_zero _))
      (MvPolynomial.ringHom_ext (fun y => by
        refine (congrArg ε (hψ y)).trans (congrArg resB (?_ : _ = κ y))
        exact (Polynomial.constantCoeff_coe _).trans Polynomial.coeff_C_zero) fun i => by
        refine Eq.trans (congrArg resB ?_) ((map_zero resB).trans (hq i).symm)
        exact (congrArg _ (MvPolynomial.aeval_X a i)).trans (ha i))
    refine Polynomial.coe_injective B ?_
    exact ((RingHom.congr_fun hΦ r).symm.trans (congrArg Φ h)).trans
      ((RingHom.congr_fun hΦ' _).trans (hψ x))
  have h1 := hgσ r
  rw [hgr, Polynomial.eval_C, Polynomial.eval_C, hσ] at h1
  exact Ideal.Quotient.eq.1 h1.symm

end StatementNotions.GenusOne

end
