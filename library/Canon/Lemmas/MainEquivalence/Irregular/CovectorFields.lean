/-
Fields whose product vanishes on the covectors of a module.
-/
import Canon.Lemmas.CategoryTheory.Triangulated.LinearTruncations
import Canon.Lemmas.MainEquivalence.Covectors.ModuleRules
import Canon.Lemmas.MainEquivalence.Crystals.InverseImageLocal
import Canon.Lemmas.MainEquivalence.Frame.CyclicModules
import Canon.Lemmas.MainEquivalence.Frame.VanishingSymbols
import Canon.Lemmas.MainEquivalence.Irregular.ActionFields
import Canon.Lemmas.MainEquivalence.Scaling.InverseImageElements

/-!
# Fields whose product vanishes on the covectors of a module

Let the product of the values of some fields vanish on all covectors of a module over the operators
on a smooth affine scheme. A power of the product of the fields then acts on each element like an
operator of smaller order, up to denominators. So over every ring of operators to which all fields
lift the product of the symbols of the lifts vanishes on the covectors of the pullback.

## Main results

* `Derivation.exists_algebraMap_mul_eq`: fields on a principal open set, up to denominators.
* `DerivedGeometry.SmoothCrystals.exists_pow_smul_mem`: the relation.
* `DerivedGeometry.SmoothCrystals.prod_mem_of_mem_characteristicPrimes`: covectors of pullbacks.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct DerivedGeometry DerivedGeometry.SmoothCrystals MvPolynomial

/-- A derivation of a localisation is one of the algebra, up to a denominator. -/
theorem Derivation.exists_algebraMap_mul_eq {k R B : Type*} [CommRing k] [CommRing R] [CommRing B]
    [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
    [Algebra.FinitePresentation k R] (M : Submonoid R) [IsLocalization M B] (D : Derivation k B B) :
    ∃ s ∈ M, ∃ E : Derivation k R R, ∀ r, algebraMap R B s * D (algebraMap R B r) =
      algebraMap R B (E r) := by
  let d : Derivation k R B := D.compAlgebraMap R
  obtain ⟨E, s, h⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule M
    (Algebra.linearMap R B) d.liftKaehlerDifferential
  refine ⟨s, s.2, E.compDer (KaehlerDifferential.D k R), fun r => ?_⟩
  have h1 := LinearMap.congr_fun h (KaehlerDifferential.D k R r)
  rw [LinearMap.comp_apply, LinearMap.smul_apply, d.liftKaehlerDifferential_comp_D] at h1
  exact (Algebra.smul_def _ _).symm.trans h1.symm

namespace DerivedGeometry.CoordinateSystem

variable {k A B : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B] {n : ℕ} (c : CoordinateSystem k B (Fin n))

/-- A field as an operator with coefficients. -/
theorem nf_withCoefficients_eq (v : Derivation k B B) :
    (c.differentialFrame.withCoefficients (mulOperator (k := k)).commutes A).nf
      (∑ j, C (1 ⊗ₜ v (c.coord j)) * X j) = 1 ⊗ₜ v.toOperator := by
  rw [map_sum]
  have h : v.toOperator = ∑ j, mulOperator (v (c.coord j)) * c.derivOperator j := by
    refine Subtype.ext (LinearMap.ext fun b => ?_)
    refine (Derivation.congr_fun (c.derivation_eq_sum v) b).trans ?_
    rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    exact (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := k) (A := B) (M := B)) _ _)
      b).trans (Finset.sum_apply _ _ _)
  rw [h, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [DifferentialFrame.nf_C_mul, DifferentialFrame.nf_X]
  exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [mul_one]; rfl)

end DerivedGeometry.CoordinateSystem

namespace DerivedGeometry.SmoothCrystals

attribute [local instance] functionsModule

section Chart

variable {k R B A : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B] [CommRing A] [Algebra k A]
  [IsNoetherianRing (A ⊗[k] B)] {L : ModuleCat.{u} (differentialOperators k R)} (β : A →ₐ[k] End L)
  (g : R) [IsLocalization.Away g B] {n : ℕ} (c : CoordinateSystem k B (Fin n))

/-- **Fields whose product vanishes on the covectors** of a module. -/
theorem exists_pow_smul_mem {I : Type*} {w : I → Derivation k R R} {v : I → Derivation k B B}
    (hw : ∀ i r, v i (algebraMap R B r) = algebraMap R B (w i r)) (l : List I)
    (hβ : ∀ (K : Type u) [Field K] (q : A ⊗[k] B →+* K) (η : Fin n → K),
      c.IsCharacteristic (((inverseImage k R B).mapEndAlgHom L).comp β) q η →
        (l.map fun i => ∑ j, q (1 ⊗ₜ v i (c.coord j)) * η j).prod = 0)
    {T : ℕ → Submodule R L} (hT : Monotone T) (hA : ∀ a m, ∀ x ∈ T m, (β a).hom x ∈ T m)
    (hD : ∀ (D : Derivation k R R) m, ∀ x ∈ T m, D.toOperator • x ∈ T (m + 1)) {x : L}
    (hx : x ∈ T 1) :
    ∃ e q : ℕ, (g ^ e) • ((l.map fun i => (w i).toOperator).prod ^ q • x) ∈ T (l.length * q) := by
  let β' := ((inverseImage k R B).mapEndAlgHom L).comp β
  let L' := (inverseImage k R B).obj L
  let _ : Module (A ⊗[k] differentialOperators k B) L' := coefficientModule β'
  let Ψ := c.differentialFrame.withCoefficients (mulOperator (k := k)).commutes A
  let u : L →+ L' := inverseImageUnit B L
  have hsmul (a : A) (P : differentialOperators k B) (x : L') :
      (a ⊗ₜ[k] P : A ⊗[k] differentialOperators k B) • x = (β' a).hom (P • x) :=
    tmul_smul_coefficientModule β' a P x
  have hop {P : differentialOperators k B} {Q : differentialOperators k R}
      (h : ∀ r, (P : Module.End k B) (algebraMap R B r) =
        algebraMap R B ((Q : Module.End k R) r)) (x : L) :
      ((1 : A) ⊗ₜ[k] P : A ⊗[k] differentialOperators k B) • u x = u (Q • x) := by
    rw [hsmul, map_one]
    exact smul_inverseImageUnit L h x
  let P (i : I) : A ⊗[k] differentialOperators k B := 1 ⊗ₜ (v i).toOperator
  let σ (i : I) : MvPolynomial (Fin n) (A ⊗[k] B) := ∑ j, C (1 ⊗ₜ v i (c.coord j)) * X j
  have hσ (i) : (σ i).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun j _ =>
    (isHomogeneous_C_mul_X _ _)
  have hP (i) : Ψ.nf (σ i) = P i := c.nf_withCoefficients_eq (v i)
  have h1 := DifferentialFrame.prod_mem_orderLT (Φ := Ψ) (P := P) (fun i => hP i ▸
    Ψ.nf_mem_orderLT (DifferentialFrame.isHomogeneous_mem_polyLT (hσ i))) l
  have h2 (i) : Ψ.symbol 1 (P i) = σ i := hP i ▸ Ψ.symbol_nf (hσ i)
  simp only [h2] at h1
  obtain ⟨q, Q, hQ, h3⟩ := DifferentialFrame.exists_pow_smul_eq (x := u x) h1.1 fun θ hθ => by
    rw [h1.2]
    let π := algebraMap (MvPolynomial (Fin n) (A ⊗[k] B)) θ.asIdeal.ResidueField
    have h4 : eval₂Hom (π.comp C) (fun i => π (X i)) = π := by ext <;> simp
    have h5 : PrimeSpectrum.comap π ⊥ = θ :=
      PrimeSpectrum.ext (θ.asIdeal.ker_algebraMap_residueField)
    have h6 : c.IsCharacteristic β' (π.comp C) fun i => π (X i) := by
      change PrimeSpectrum.comap (eval₂Hom (π.comp C) (fun i => π (X i))) ⊥ ∈ _
      rw [h4, h5]
      exact DifferentialFrame.characteristicPrimes_subset_of_injective _
        (Submodule.injective_subtype _) hθ
    have h7 := hβ _ _ _ h6
    rw [← θ.asIdeal.ker_algebraMap_residueField, RingHom.mem_ker, map_list_prod, List.map_map,
      ← h7]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    exact (map_sum π _ _).trans (Finset.sum_congr rfl fun j _ => map_mul π _ _)
  have hcoeff (r : R) (x : L) : Ψ.coeff (1 ⊗ₜ algebraMap R B r) • u x = u (r • x) :=
    hop (P := mulOperator (algebraMap R B r)) (Q := mulOperator r)
      (fun r' => (map_mul (algebraMap R B) r r').symm) x
  have h4 : ∃ s ∈ Submonoid.powers g, ∃ y ∈ T (l.length * q),
      Ψ.coeff (1 ⊗ₜ algebraMap R B s) • Q • u x = u y := by
    refine DifferentialFrame.exists_coeff_smul_eq (Φ := Ψ) (Submonoid.powers g)
      (i := (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toRingHom.comp
        (algebraMap R B)) hcoeff hT ?_ ?_ hx hQ
    · intro f m x hx
      change ∃ s ∈ Submonoid.powers g, ∃ y ∈ T m,
        Ψ.coeff ((1 ⊗ₜ algebraMap R B s) * f) • u x = u y
      induction f using TensorProduct.induction_on with
      | zero => exact ⟨1, one_mem _, 0, zero_mem _, by simp⟩
      | add f f' hf hf' =>
        obtain ⟨s, hs, y, hy, h⟩ := hf
        obtain ⟨s', hs', y', hy', h'⟩ := hf'
        refine ⟨s' * s, mul_mem hs' hs, s' • y + s • y', add_mem ((T m).smul_mem _ hy)
          ((T m).smul_mem _ hy'), ?_⟩
        have h5 : (1 ⊗ₜ algebraMap R B (s' * s) : A ⊗[k] B) * (f + f') =
            1 ⊗ₜ algebraMap R B s' * (1 ⊗ₜ algebraMap R B s * f) +
              1 ⊗ₜ algebraMap R B s * (1 ⊗ₜ algebraMap R B s' * f') := by
          have h6 : (1 ⊗ₜ algebraMap R B (s' * s) : A ⊗[k] B) =
              1 ⊗ₜ algebraMap R B s' * 1 ⊗ₜ algebraMap R B s := by simp
          rw [h6]
          ring
        rw [h5, map_add, map_mul Ψ.coeff (1 ⊗ₜ algebraMap R B s'),
          map_mul Ψ.coeff (1 ⊗ₜ algebraMap R B s) (_ * f'), add_smul, mul_smul, mul_smul, h, h',
          hcoeff, hcoeff, map_add]
      | tmul a b =>
        obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.surj (Submonoid.powers g) b
        refine ⟨s, s.2, (β a).hom (r • x), hA a m _ ((T m).smul_mem r hx), ?_⟩
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm, h]
        refine (hsmul a (mulOperator (algebraMap R B r)) (u x)).trans ?_
        refine congrArg (β' a).hom (smul_inverseImageUnit L (Q := mulOperator r)
          (fun r' => (map_mul (algebraMap R B) r r').symm) x)
    · intro i
      obtain ⟨s, hs, E, hE⟩ := Derivation.exists_algebraMap_mul_eq (Submonoid.powers g) (c.deriv i)
      refine ⟨s, hs, E, fun x => E.toOperator • x, fun r => ?_, fun x => ?_, hD E⟩
      · exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans
          (congrArg₂ (· ⊗ₜ[k] ·) (one_mul (1 : A)) (hE r))
      · rw [smul_smul]
        refine (congrArg (· • u x) ?_).trans (hop (P := mulOperator (algebraMap R B s) *
          c.derivOperator i) (Q := E.toOperator) hE x)
        exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans
          (congrArg (· ⊗ₜ[k] _) (one_mul (1 : A)))
  obtain ⟨s, hs, y, hy, h5⟩ := h4
  have h6 (l : List I) (x : L) : (l.map P).prod • u x =
      u ((l.map fun i => (w i).toOperator).prod • x) := by
    induction l with
    | nil => rw [List.map_nil, List.prod_nil, one_smul, List.map_nil, List.prod_nil, one_smul]
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, mul_smul, ih, List.map_cons, List.prod_cons, mul_smul]
      exact hop (hw i) _
  have h7 (q : ℕ) : (l.map P).prod ^ q • u x =
      u ((l.map fun i => (w i).toOperator).prod ^ q • x) := by
    induction q with
    | zero => rw [pow_zero, one_smul, pow_zero, one_smul]
    | succ q ih => rw [pow_succ', mul_smul, ih, h6, pow_succ', mul_smul]
  rw [← h3, h7, hcoeff] at h5
  obtain ⟨⟨t, ht⟩, h8⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers g)
    (f := TensorProduct.mk R B L 1) h5
  obtain ⟨e, he⟩ := mul_mem ht hs
  refine ⟨e, q, ?_⟩
  have h9 : g ^ e = t * s := he
  rw [h9, mul_smul]
  exact h8 ▸ (T _).smul_mem t hy

end Chart

variable {k R A : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  [CommRing A] [Algebra k A] [IsNoetherianRing A] {L : ModuleCat.{u} (differentialOperators k R)}
  (β : A →ₐ[k] End L) {R' D' M : Type*} [CommRing R'] [IsNoetherianRing R'] [Ring D']
  [AddCommGroup M] [Module D' M] {m : ℕ} {Ψ : DifferentialFrame R' D' m} {j : R →+* R'} {u : L →+ M}

/-- **Fields whose product vanishes on the covectors** of a module: so do their symbols on the
covectors of a module over operators to which all fields lift. -/
theorem prod_mem_of_mem_characteristicPrimes (hj : ∀ r y, Ψ.coeff (j r) • u y = u (r • y))
    (hA : ∀ a, ∃ f, ∀ y, Ψ.coeff f • u y = u ((β a).hom y))
    (hD : ∀ D : Derivation k R R, ∃ P ∈ Ψ.orderLT 2, ∀ y, P • u y = u (D.toOperator • y))
    {I : Type*} {w : I → Derivation k R R} {σ : I → MvPolynomial (Fin m) R'}
    (hσ : ∀ i, (σ i).IsHomogeneous 1) (hw : ∀ i y, Ψ.nf (σ i) • u y = u ((w i).toOperator • y))
    (l : List I)
    (hβ : ∀ (g : R) (B : Type u) [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
      [IsLocalization.Away g B] (n : ℕ) (c : CoordinateSystem k B (Fin n))
      (v : I → Derivation k B B) (K : Type u) [Field K] (q : A ⊗[k] B →+* K) (η : Fin n → K),
      (∀ i r, v i (algebraMap R B r) = algebraMap R B (w i r)) →
        c.IsCharacteristic (((inverseImage k R B).mapEndAlgHom L).comp β) q η →
          (l.map fun i => ∑ j, q (1 ⊗ₜ v i (c.coord j)) * η j).prod = 0)
    {x : L} {θ : PrimeSpectrum (MvPolynomial (Fin m) R')}
    (hθ : θ ∈ Ψ.characteristicPrimes (Submodule.span D' {u x})) : (l.map σ).prod ∈ θ.asIdeal := by
  by_contra hl
  let T (m : ℕ) : Submodule R L :=
    { carrier := {y | ∃ Q ∈ Ψ.orderLT m, u y = Q • u x}
      zero_mem' := ⟨0, zero_mem _, by rw [map_zero, zero_smul]⟩
      add_mem' := by
        rintro y z ⟨Q, hQ, hy⟩ ⟨Q', hQ', hz⟩
        exact ⟨Q + Q', add_mem hQ hQ', by rw [map_add, add_smul, hy, hz]⟩
      smul_mem' := by
        rintro r y ⟨Q, hQ, hy⟩
        exact ⟨Ψ.coeff (j r) * Q, Ψ.coeff_mul_mem_orderLT hQ _, by rw [mul_smul, ← hy, hj]⟩ }
  let q : Ideal R := θ.asIdeal.comap (C.comp j)
  have hq : q.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨g, hg, hc⟩ := exists_coordinateSystem_away (k := k) q
  obtain ⟨n, ⟨c⟩⟩ := hc (Localization.Away g)
  have : Algebra.FormallySmooth R (Localization.Away g) :=
    Algebra.FormallySmooth.of_isLocalization (Submonoid.powers g)
  have : Algebra.FiniteType R (Localization.Away g) :=
    IsLocalization.finiteType_of_monoid_fg (Submonoid.powers g) _
  have : Algebra.FiniteType k (Localization.Away g) := .trans (S := R) inferInstance inferInstance
  have : IsNoetherianRing (A ⊗[k] Localization.Away g) := Algebra.FiniteType.isNoetherianRing A _
  choose v hv using fun i =>
    SatakeTheory.exists_derivation_algebraMap (B := Localization.Away g) (w i)
  obtain ⟨e, q', Q, hQ, he⟩ := exists_pow_smul_mem β g c hv l
    (fun K _ q η => hβ g _ n c v K q η hv) (T := T) (x := x)
    (fun a b hab y ⟨Q, hQ, hy⟩ => ⟨Q, Ψ.orderLT_mono hab hQ, hy⟩)
    (fun a m y ⟨Q, hQ, hy⟩ => by
      obtain ⟨f, hf⟩ := hA a
      exact ⟨Ψ.coeff f * Q, Ψ.coeff_mul_mem_orderLT hQ _, by rw [mul_smul, ← hy, hf]⟩)
    (fun D m y ⟨Q, hQ, hy⟩ => by
      obtain ⟨P, hP, hf⟩ := hD D
      exact ⟨P * Q, add_comm m 1 ▸ Ψ.mul_mem_orderLT (a := 1) hP hQ, by rw [mul_smul, ← hy, hf]⟩)
    ⟨1, Ψ.one_mem_orderLT, (one_smul D' _).symm⟩
  -- the operator that kills the generator
  have h1 := DifferentialFrame.prod_mem_orderLT (Φ := Ψ) (P := fun i => Ψ.nf (σ i)) (fun i =>
    Ψ.nf_mem_orderLT (DifferentialFrame.isHomogeneous_mem_polyLT (hσ i))) l
  simp only [Ψ.symbol_nf (hσ _)] at h1
  have h2 := DifferentialFrame.pow_mem_orderLT h1.1 q'
  rw [h1.2] at h2
  have h3 (y : L) : (l.map fun i => Ψ.nf (σ i)).prod • u y =
      u ((l.map fun i => (w i).toOperator).prod • y) := by
    clear h1 h2 he hQ hβ hl
    induction l with
    | nil => rw [List.map_nil, List.prod_nil, one_smul, List.map_nil, List.prod_nil, one_smul]
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, mul_smul, ih, List.map_cons, List.prod_cons, mul_smul, hw]
  have h4 (q : ℕ) (y : L) : (l.map fun i => Ψ.nf (σ i)).prod ^ q • u y =
      u ((l.map fun i => (w i).toOperator).prod ^ q • y) := by
    induction q with
    | zero => rw [pow_zero, one_smul, pow_zero, one_smul]
    | succ q ih => rw [pow_succ', mul_smul, ih, h3, pow_succ', mul_smul]
  refine DifferentialFrame.notMem_characteristicPrimes_span_iff.2 ⟨l.length * q',
    Ψ.coeff (j (g ^ e)) * (l.map fun i => Ψ.nf (σ i)).prod ^ q' - Q,
    sub_mem (Ψ.coeff_mul_mem_orderLT h2.1 _) (Ψ.orderLT_mono (Nat.le_succ _) hQ), ?_, ?_⟩ hθ
  · have h5 := Ψ.symbol_mul (a := 0) (Ψ.coeff_mem_orderLT (j (g ^ e))) h2.1
    rw [zero_add, h2.2, ← Ψ.nf_C, Ψ.symbol_nf (isHomogeneous_C _ _), Ψ.nf_C] at h5
    rw [map_sub, Ψ.symbol_eq_zero hQ, sub_zero, h5]
    refine fun h => (θ.isPrime.mem_or_mem h).elim (fun h => hg ?_) fun h =>
      hl (θ.isPrime.mem_of_pow_mem _ h)
    rw [map_pow, map_pow] at h
    exact θ.isPrime.mem_of_pow_mem _ h
  · rw [sub_smul, mul_smul, h4, hj, he, sub_self]

end DerivedGeometry.SmoothCrystals
