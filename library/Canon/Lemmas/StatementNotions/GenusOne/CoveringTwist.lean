/-
The twist by a commuting pair on the class functions of a covering group.
-/
import Canon.Lemmas.RingTheory.EtaleComplete
import Canon.Lemmas.StatementNotions.CommutingPairs.FiniteOrderDensity
import Canon.Lemmas.StatementNotions.CommutingPairs.TorusExponential
import Canon.Lemmas.StatementNotions.GenusOne.SquarefreeDiscriminant
import Canon.Lemmas.StatementNotions.GenusOne.TorusEigenvalues
import Canon.Lemmas.StatementNotions.HopfHomomorphism
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Unramified.Finite

/-!
# The twist on a covering group

A point `t` of a group that maps a torus to itself lifts to an étale covering, up to a central point
of the covering over the unit.  So the commutator of `t` with a point `s` of the torus of the
covering is central when it is trivial in the group.  The same holds for points near `s` and `t`
with values in a complete ring, on which `t` acts by an automorphism `ψ`: on the class functions of
the covering, `ψ` is the translation by the commutator.

## Main results

* `StatementNotions.GenusOne.ringHom_ext_of_formallyUnramified`: maps from an unramified algebra.
* `StatementNotions.GenusOne.commute_map_of_imagePoints_eq_one`: the points over the unit are central.
* `StatementNotions.GenusOne.apply_hom_eq_of_etale`: **the twist on a covering group**.
-/

open AddMonoidAlgebra AffineGroup SatakeCategory StatementNotions.CommutingPairs TensorProduct
open HopfAlgebra hiding Points

noncomputable section

namespace StatementNotions.GenusOne

/-- **Maps from an unramified algebra** that agree on the base and modulo an ideal `J` are equal, if
the elements of `1 + J` are not zero divisors. -/
theorem ringHom_ext_of_formallyUnramified {A B D : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [hB : Algebra.FormallyUnramified A B] [Algebra.EssFiniteType A B] [CommRing D] {J : Ideal D}
    (hJ : ∀ y ∈ J, 1 + y ∈ nonZeroDivisors D) {σ σ' : B →+* D}
    (h : ∀ a, σ (algebraMap A B a) = σ' (algebraMap A B a)) (hσ : ∀ b, σ b - σ' b ∈ J) :
    σ = σ' := by
  obtain ⟨t, ht, ht1⟩ := Algebra.FormallyUnramified.iff_exists_tensorProduct.1 hB
  let _ : Algebra A D := (σ.comp (algebraMap A B)).toAlgebra
  let s : B →ₐ[A] D := { σ with commutes' := fun _ => rfl }
  let s' : B →ₐ[A] D := { σ' with commutes' := fun a => (h a).symm }
  let L := Algebra.TensorProduct.lift s s' fun _ _ => .all _ _
  have hL (a b : B) : L (a ⊗ₜ b) = σ a * σ' b := Algebra.TensorProduct.lift_tmul _ _ _ _ _
  have h1 (z : B ⊗[A] B) : L z - σ (Algebra.TensorProduct.lmul' A z) ∈ J := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simpa only [map_add, add_sub_add_comm] using add_mem hx hy
    | tmul a b =>
      have h2 : L (a ⊗ₜ b) - σ (a * b) = -(σ a * (σ b - σ' b)) := by
        rw [hL, map_mul]
        ring
      rw [Algebra.TensorProduct.lmul'_apply_tmul, h2]
      exact neg_mem (J.mul_mem_left _ (hσ b))
  have h2 : L t ∈ nonZeroDivisors D := by
    have h3 := hJ _ (h1 t)
    rwa [ht1, map_one, add_sub_cancel] at h3
  refine RingHom.ext fun b =>
    (sub_eq_zero.1 ((mul_right_mem_nonZeroDivisors_eq_zero_iff h2).1 ?_)).symm
  have h3 := congrArg L (ht b)
  rwa [map_mul, map_sub, hL, hL, map_one, map_one, one_mul, mul_one, map_zero] at h3

section Covering

variable {H H' : Type} [CommRing H] [HopfAlgebra ℂ H] [CommRing H'] [HopfAlgebra ℂ H']
  {ι : H →ₐc[ℂ] H'} [Algebra H H'] (hιH : ∀ a, ι a = algebraMap H H' a)
  [Algebra.FormallyUnramified H H'] [Algebra.EssFiniteType H H']

/-- The image of the points under a homomorphism of groups. -/
def imagePoints (ι : H →ₐc[ℂ] H') {R : Type*} [CommRing R] [Algebra ℂ R] :
    Points ℂ H' R →* Points ℂ H R where
  toFun p := .of (p.hom.comp (ι : H →ₐ[ℂ] H'))
  map_one' := Points.ext fun f ↦ by simp
  map_mul' p q := WithConv.ofConv_injective (AlgHom.convMul_comp_bialgHom_distrib p q ι)

omit [Algebra.EssFiniteType H H'] in
include hιH in
/-- A tangent vector of an unramified covering group is determined by its image. -/
theorem pointDerivation_ext_of_formallyUnramified {ξ η : PointDerivation ℂ H'}
    (h : PointDerivation.map ι ξ = PointDerivation.map ι η) : ξ = η := by
  let ε : H' →+* ℂ := Bialgebra.counitAlgHom ℂ H'
  let _ : Module H' ℂ := .compHom ℂ ε
  let _ : Module H ℂ := .compHom ℂ (ε.comp (algebraMap H H'))
  have : IsScalarTower H H' ℂ := ⟨fun a b c => by
    change ε (a • b) * c = ε (algebraMap H H' a) * (ε b * c)
    rw [Algebra.smul_def, map_mul, mul_assoc]⟩
  have hz (a : H) : PointDerivation.toForm ℂ H' (ξ - η) (algebraMap H H' a) = 0 := by
    rw [← hιH, map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact congrArg (PointDerivation.toForm ℂ H · a) h
  have hm (a b : H') := PointDerivation.toForm_mul (ξ - η) a b
  let D : Derivation H H' ℂ := .mk'
    { toFun := PointDerivation.toForm ℂ H' (ξ - η)
      map_add' := map_add _
      map_smul' := fun a b => by
        rw [Algebra.smul_def, hm, hz, zero_mul, add_zero]
        rfl } fun a b => (hm a b).trans (congrArg _ (mul_comm _ _))
  refine sub_eq_zero.1 (PointDerivation.ext fun b => ?_)
  have h1 : D b = 0 := by
    rw [← D.liftKaehlerDifferential_comp_D, Subsingleton.elim (KaehlerDifferential.D H H' b) 0,
      map_zero]
  exact h1.trans (by rw [map_zero, LinearMap.zero_apply])

include hιH in
/-- The points of an unramified covering over the unit are central. -/
theorem commute_map_of_imagePoints_eq_one [IsDomain H'] {ε : Points ℂ H' ℂ}
    (hε : imagePoints ι ε = 1) {R : Type*} [CommRing R] [Algebra ℂ R] (g : Points ℂ H' R) :
    Commute g (Points.map (Algebra.ofId ℂ R) ε) := by
  let u : Points ℂ H' H' := .of (AlgHom.id ℂ H')
  let e : Points ℂ H' H' := Points.map (Algebra.ofId ℂ H') ε
  let c : H' →ₐ[ℂ] ℂ := Bialgebra.counitAlgHom ℂ H'
  have he : imagePoints ι e = 1 := (congrArg (Points.map (Algebra.ofId ℂ H')) hε).trans (map_one _)
  have hu : Points.map c u = 1 := Points.ext fun _ => rfl
  have h1 : imagePoints ι (u * e * u⁻¹) = imagePoints ι e := by
    rw [map_mul, map_mul, map_inv, he, mul_one, mul_inv_cancel]
  have h2 : Points.map c (u * e * u⁻¹) = Points.map c e := by
    rw [map_mul, map_mul, map_inv, hu, one_mul, inv_one, mul_one]
  have h3 : ((u * e * u⁻¹).hom : H' →+* H') = e.hom := by
    refine ringHom_ext_of_formallyUnramified (A := H) (J := RingHom.ker c) (fun y hy => ?_)
      (fun a => ?_) fun b => ?_
    · refine mem_nonZeroDivisors_of_ne_zero fun h => one_ne_zero (α := ℂ) ?_
      have h3 := congrArg c h
      rwa [map_add, map_one, RingHom.mem_ker.1 hy, add_zero, map_zero] at h3
    · rw [← hιH]
      exact DFunLike.congr_fun (congrArg Points.hom h1) a
    · exact (map_sub c _ _).trans (sub_eq_zero.2 (DFunLike.congr_fun (congrArg Points.hom h2) b))
  have h4 : u * e * u⁻¹ = e := Points.ext fun b => DFunLike.congr_fun h3 b
  have h5 : Points.map g.hom e = Points.map (Algebra.ofId ℂ R) ε :=
    Points.ext fun _ => g.hom.commutes _
  have h6 := congrArg (Points.map g.hom) h4
  rw [map_mul, map_mul, map_inv, h5, mul_inv_eq_iff_eq_mul] at h6
  exact h6

/-- The value of a point at a function translated on the left. -/
theorem hom_leftShift (c : Points ℂ H ℂ) {R : Type*} [CommRing R] [Algebra ℂ R] (p : Points ℂ H R)
    (f : H) : p.hom (leftShift c.hom f) = (Points.map (Algebra.ofId ℂ R) c * p).hom f := by
  rw [Points.mul_hom]
  simp only [leftShift, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Bialgebra.comulAlgHom_apply]
  induction Coalgebra.comul (R := ℂ) f using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [Algebra.smul_def, Algebra.ofId_apply]

/-- Translations by points of a torus rescale the characters. -/
theorem coeff_leftShift_torusPoints {M : Type} [AddCommGroup M]
    (φ : H →ₐc[ℂ] AddMonoidAlgebra ℂ M) (e : Points ℂ (AddMonoidAlgebra ℂ M) ℂ) (a : H) (y : M) :
    (φ (leftShift (torusPoints φ e).hom a)).coeff y = e.hom (single y 1) * (φ a).coeff y := by
  have h1 : φ (leftShift (torusPoints φ e).hom a) = leftShift e.hom (φ a) := by
    simp only [leftShift, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      AlgEquiv.coe_toAlgHom, ← CoalgHomClass.map_comp_comul_apply φ a]
    induction Coalgebra.comul (R := ℂ) a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      have h2 : (torusPoints φ e).hom a = e.hom (φ a) := rfl
      simp [h2]
  rw [h1]
  induction φ a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq, mul_add]
  | single x c =>
    have h2 : leftShift e.hom (single x c) = e.hom (single x 1) • single x c := by
      simp [leftShift, AddMonoidAlgebra.comul_single]
    rw [h2]
    by_cases h : x = y
    · subst h
      simp
    · simp [h]

/-- A class function has the same value at conjugate points over every algebra. -/
theorem hom_conj [Algebra.FiniteType ℂ H] {a : H} (ha : a ∈ classFunctions ℂ H) {R : Type*}
    [CommRing R] [Algebra ℂ R] (p y : Points ℂ H R) : (p * y * p⁻¹).hom a = y.hom a := by
  let U (p : Points ℂ H R) : HopfAlgebra.Points ℂ H R :=
    ⟨p, (p⁻¹ : Points ℂ H R), mul_inv_cancel p, inv_mul_cancel p⟩
  have h1 : U (p * y * p⁻¹) = U p * U y * (U p)⁻¹ := Units.ext rfl
  have h2 := toAlgHom_conj ha (U p) (U y)
  rw [← h1] at h2
  exact h2

/-- Translates of class functions by central points take the same value at conjugate points. -/
theorem hom_conj_leftShift [Algebra.FiniteType ℂ H] {a : H} (ha : a ∈ classFunctions ℂ H)
    {c : Points ℂ H ℂ} {R : Type*} [CommRing R] [Algebra ℂ R] {p : Points ℂ H R}
    (hc : Commute p (Points.map (Algebra.ofId ℂ R) c)) (y : Points ℂ H R) :
    (p * y * p⁻¹).hom (leftShift c.hom a) = y.hom (leftShift c.hom a) := by
  rw [hom_leftShift, hom_leftShift, ← mul_assoc, ← mul_assoc, ← hc.eq, mul_assoc p]
  exact hom_conj ha p _

/-- Translates of class functions by central points are class functions. -/
theorem leftShift_mem_classFunctions [Algebra.FiniteType ℂ H] [IsReduced H] {a : H}
    (ha : a ∈ classFunctions ℂ H) {c : Points ℂ H ℂ} (hc : ∀ p, Commute p c) :
    leftShift c.hom a ∈ classFunctions ℂ H := by
  refine mem_classFunctions.2 fun z => sub_eq_zero.1
    (OpenOrbit.eq_zero_of_forall_point (k := ℂ) _ fun y => ?_)
  have h1 := hom_conj_leftShift ha (p := .of z) (hc _) (.of y)
  rw [map_sub, sub_eq_zero]
  exact (apply_conj (WithConv.toConv z) (WithConv.toConv y) _).symm.trans h1

omit [Algebra.FormallyUnramified H H'] [Algebra.EssFiniteType H H'] in
include hιH in
/-- Points lift to integral coverings. -/
theorem exists_imagePoints_eq [IsDomain H'] [Algebra.IsIntegral H H'] (hι : Function.Injective ι)
    (t : Points ℂ H ℂ) : ∃ t' : Points ℂ H' ℂ, imagePoints ι t' = t := by
  have hint : (ι : H →+* H').IsIntegral := fun y => by
    have h := Algebra.IsIntegral.isIntegral (R := H) y
    rwa [IsIntegral, show algebraMap H H' = (ι : H →+* H') from RingHom.ext fun a => (hιH a).symm]
      at h
  obtain ⟨y, hy⟩ := exists_ringHom_comp_eq hint (t.hom : H →+* ℂ)
    (((RingHom.injective_iff_ker_eq_bot _).1 hι).trans_le bot_le)
  refine ⟨.of { y with commutes' := fun z => ?_ }, Points.ext fun a => DFunLike.congr_fun hy a⟩
  refine (congrArg y ((ι : H →ₐ[ℂ] H').commutes z).symm).trans ?_
  exact (DFunLike.congr_fun hy (algebraMap ℂ H z)).trans (t.hom.commutes z)

omit [Algebra.FormallyUnramified H H'] [Algebra.EssFiniteType H H'] in
include hιH in
/-- Points lift to étale coverings, from a quotient of a complete ring. -/
theorem exists_imagePoints_eq_of_isAdicComplete [IsScalarTower ℂ H H'] [Algebra.Etale H H']
    {S : Type*} [CommRing S] [Algebra ℂ S] {J : Ideal S} [IsAdicComplete J S] {g : Points ℂ H S}
    {t : Points ℂ H' ℂ} (hg : ∀ a, g.hom a - algebraMap ℂ S ((imagePoints ι t).hom a) ∈ J) :
    ∃ g' : Points ℂ H' S, imagePoints ι g' = g ∧
      ∀ b, g'.hom b - algebraMap ℂ S (t.hom b) ∈ J := by
  let _ : Algebra H S := g.hom.toRingHom.toAlgebra
  have : IsScalarTower ℂ H S := .of_algebraMap_eq' g.hom.comp_algebraMap.symm
  let q : H' →ₐ[H] S ⧸ J :=
    { (Ideal.Quotient.mk J).comp ((algebraMap ℂ S).comp (t.hom : H' →+* ℂ)) with
      commutes' := fun a => by
        rw [← hιH]
        exact (Ideal.Quotient.eq.2 (hg a)).symm }
  obtain ⟨G, hG, -⟩ := Algebra.FormallyEtale.existsUnique_algHom J q
  refine ⟨.of (G.restrictScalars ℂ), Points.ext fun a => ?_, fun b => ?_⟩
  · exact (congrArg G (hιH a)).trans (G.commutes a)
  · exact Ideal.Quotient.eq.1 (DFunLike.congr_fun hG b)

include hιH in
/-- Points of an unramified covering with values in a complete ring are determined by their images
and modulo the ideal. -/
theorem points_ext_of_isAdicComplete {S : Type*} [CommRing S] [Algebra ℂ S] {J : Ideal S}
    [IsAdicComplete J S] {p q : Points ℂ H' S} (h : imagePoints ι p = imagePoints ι q)
    (hJ : Points.map (Ideal.Quotient.mkₐ ℂ J) p = Points.map (Ideal.Quotient.mkₐ ℂ J) q) :
    p = q := by
  have h3 : (p.hom : H' →+* S) = q.hom := by
    refine ringHom_ext_of_formallyUnramified (A := H) (J := J) (fun y hy => ?_) (fun a => ?_)
      fun b => Ideal.Quotient.eq.1 (DFunLike.congr_fun (congrArg Points.hom hJ) b)
    · have h4 := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot J hy) 1
      rw [mul_one, add_comm] at h4
      exact h4.mem_nonZeroDivisors
    · rw [← hιH]
      exact DFunLike.congr_fun (congrArg Points.hom h) a
  exact Points.ext fun b => DFunLike.congr_fun h3 b

omit [Algebra.EssFiniteType H H'] in
include hιH in
/-- Conjugation by a point over an element of the normaliser of the torus. -/
theorem exists_conj_torusPoints_eq_of_imagePoints {Λ M : Type} [AddCommGroup Λ] [AddCommGroup M]
    [Module.Free ℤ M] {φ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} {φ' : H' →ₐc[ℂ] AddMonoidAlgebra ℂ M}
    {f : Λ →+ M} (hf : ∀ a, φ' (ι a) = mapDomain f (φ a)) {v : M ≃ₗ[ℤ] M} {v₀ : Λ ≃ₗ[ℤ] Λ}
    (hv : ∀ x, v (f x) = f (v₀ x)) {t : Points ℂ H' ℂ}
    (ht : ∀ l : Λ →+ ℂ, PointDerivation.adjoint (imagePoints ι t).hom (torusLie φ l) =
      torusLie φ (l.comp (v₀ : Λ →+ Λ))) (s : Points ℂ (AddMonoidAlgebra ℂ M) ℂ) :
    ∃ s' : Points ℂ (AddMonoidAlgebra ℂ M) ℂ, t * torusPoints φ' s * t⁻¹ = torusPoints φ' s' ∧
      ∀ y, s'.hom (single y 1) = s.hom (single (v y) 1) := by
  have hm (m : M →+ ℂ) (p : AddMonoidAlgebra ℂ Λ) :
      characterForm m (mapDomain f p) = characterForm (m.comp f) p := by
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, mapDomain_add, hp, hq]
    | single y c => simp [characterForm_single]
  have hAd (l : M →+ ℂ) : PointDerivation.adjoint t.hom (torusLie φ' l) =
      torusLie φ' (l.comp (v : M →+ M)) := by
    have h1 : (l.comp f).comp (v₀ : Λ →+ Λ) = (l.comp (v : M →+ M)).comp f :=
      AddMonoidHom.ext fun y => congrArg l (hv y).symm
    refine pointDerivation_ext_of_formallyUnramified hιH (PointDerivation.ext fun a => ?_)
    have h2 := congrArg (PointDerivation.toForm ℂ H · a) (ht (l.comp f))
    rw [h1] at h2
    change characterForm l (φ' (pointConjugation t.hom (ι a))) =
      characterForm (l.comp (v : M →+ M)) (φ' (ι a))
    rw [← StatementNotions.apply_pointConjugation ι t.hom a, hf, hf, hm, hm]
    exact h2
  obtain ⟨l, hl⟩ := exists_exp_eq_characterValue s
  obtain ⟨s', hs'⟩ := exists_characterValue_eq_exp (l.comp (v : M →+ M))
  exact ⟨s', conj_torusPoints_eq (hAd l) hl hs', fun y => (hs' y).trans (hl (v y)).symm⟩

end Covering

/-- **The twist on a covering group.** Let `ψ` be an automorphism of a complete ring that conjugates
a point of a group near the torus by a point near an element of the normaliser. On the class
functions of a covering group it is the translation by the commutator. -/
theorem apply_hom_eq_of_etale {H H' : Type} [CommRing H] [HopfAlgebra ℂ H] [CommRing H']
    [HopfAlgebra ℂ H'] [Algebra.FiniteType ℂ H'] [IsDomain H'] {ι : H →ₐc[ℂ] H'}
    (hι : Function.Injective ι) [Algebra H H'] (hιH : ∀ a, ι a = algebraMap H H' a)
    [IsScalarTower ℂ H H'] [Module.Finite H H'] [Algebra.Etale H H']
    -- the tori
    {Λ M : Type} [AddCommGroup Λ] [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {φ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} {φ' : H' →ₐc[ℂ] AddMonoidAlgebra ℂ M} {f : Λ →+ M}
    (hf : ∀ a, φ' (ι a) = mapDomain f (φ a))
    (hcl : ∀ a ∈ classFunctions ℂ H', φ' a = 0 → a = 0)
    -- the element of the normaliser
    {v : M ≃ₗ[ℤ] M} {v₀ : Λ ≃ₗ[ℤ] Λ} (hv : ∀ x, v (f x) = f (v₀ x)) {t : Points ℂ H ℂ}
    (ht : ∀ l : Λ →+ ℂ, PointDerivation.adjoint t.hom (torusLie φ l) =
      torusLie φ (l.comp (v₀ : Λ →+ Λ)))
    {s : Points ℂ (AddMonoidAlgebra ℂ M) ℂ}
    (hs : ∀ x, s.hom (single (f (v₀ x)) 1) = s.hom (single (f x) 1))
    -- the points near `s` and `t`
    {S : Type*} [CommRing S] [Algebra ℂ S] {J : Ideal S} [IsAdicComplete J S] {x : Points ℂ H' S}
    (hx : ∀ a, x.hom a - algebraMap ℂ S ((torusPoints φ' s).hom a) ∈ J) {g : Points ℂ H S}
    (hg : ∀ a, g.hom a - algebraMap ℂ S (t.hom a) ∈ J) {ψ : S →ₐ[ℂ] S} (hψJ : ∀ a ∈ J, ψ a ∈ J)
    (hψ : ∀ a, ψ (x.hom (ι a)) = (g * .of (x.hom.comp (ι : H →ₐ[ℂ] H')) * g⁻¹).hom a)
    {a b : H'} (ha : a ∈ classFunctions ℂ H') (hb : b ∈ classFunctions ℂ H')
    (hab : ∀ y, (φ' b).coeff y * s.hom (single (v y) 1) = (φ' a).coeff y * s.hom (single y 1)) :
    ψ (x.hom a) = x.hom b := by
  obtain ⟨t, rfl⟩ := exists_imagePoints_eq hιH hι t
  obtain ⟨g, rfl, hg'⟩ := exists_imagePoints_eq_of_isAdicComplete hιH hg
  obtain ⟨s', hts, hs'⟩ := exists_conj_torusPoints_eq_of_imagePoints hιH hf hv ht s
  -- the commutator is a central point
  let e := s' * s⁻¹
  have h0 (z : Points ℂ (AddMonoidAlgebra ℂ M) ℂ) (y : M) :
      z⁻¹.hom (single y 1) * z.hom (single y 1) = 1 :=
    (map_mul (characterValue y) z⁻¹ z).symm.trans (by rw [inv_mul_cancel, map_one])
  have he (y : M) : e.hom (single y 1) * s.hom (single y 1) = s.hom (single (v y) 1) :=
    ((map_mul (characterValue y) e s).symm.trans
      (congrArg (characterValue y) (inv_mul_cancel_right s' s))).trans (hs' y)
  have hε : imagePoints ι (torusPoints φ' e) = 1 := Points.ext fun a => by
    have h1 (p : AddMonoidAlgebra ℂ Λ) : e.hom (mapDomain f p) = Coalgebra.counit (R := ℂ) p := by
      induction p using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [map_add, mapDomain_add, hp, hq]
      | single y c =>
        have h2 : e.hom (single (f y) 1) = 1 :=
          mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (h0 s (f y))) (by rw [he, hv, hs, one_mul])
        have h3 : (single (f y) c : AddMonoidAlgebra ℂ M) = c • single (f y) 1 := by simp
        rw [mapDomain_single, h3, map_smul, h2]
        simp
    change e.hom (φ' (ι a)) = _
    rw [hf, h1]
    simp
  have hc : imagePoints ι (torusPoints φ' e⁻¹) = 1 := by rw [map_inv, map_inv, hε, inv_one]
  let c := torusPoints φ' e⁻¹
  have hcb : leftShift c.hom a = b := by
    refine sub_eq_zero.1 (hcl _ (sub_mem (leftShift_mem_classFunctions ha fun p =>
      commute_map_of_imagePoints_eq_one hιH hc p) hb) ?_)
    rw [map_sub, sub_eq_zero]
    ext y
    refine (coeff_leftShift_torusPoints φ' e⁻¹ a y).trans ?_
    have h1 := hab y
    rw [← he, ← mul_assoc] at h1
    rw [← mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (h0 s y)) h1, mul_left_comm, h0, mul_one]
  -- the conjugate point
  have key : Points.map ψ x = Points.map (Algebra.ofId ℂ S) c * (g * x * g⁻¹) := by
    refine points_ext_of_isAdicComplete hιH (J := J) ?_ ?_
    · have h1 : imagePoints ι (Points.map (Algebra.ofId ℂ S) c) = 1 :=
        (congrArg (Points.map (Algebra.ofId ℂ S)) hc).trans (map_one _)
      rw [map_mul, map_mul, map_mul, map_inv, h1, one_mul]
      exact Points.ext hψ
    · let B : Points ℂ H' ℂ →* Points ℂ H' (S ⧸ J) := Points.map (Algebra.ofId ℂ (S ⧸ J))
      have h3 : Points.map (Ideal.Quotient.mkₐ ℂ J) x = B (torusPoints φ' s) :=
        Points.ext fun b => Ideal.Quotient.eq.2 (hx b)
      have h4 : Points.map (Ideal.Quotient.mkₐ ℂ J) g = B t :=
        Points.ext fun b => Ideal.Quotient.eq.2 (hg' b)
      have h5 : Points.map (Ideal.Quotient.mkₐ ℂ J) (Points.map (Algebra.ofId ℂ S) c) = B c := rfl
      have h6 : Points.map (Ideal.Quotient.mkₐ ℂ J) (Points.map ψ x) = B (torusPoints φ' s) :=
        Points.ext fun b => Ideal.Quotient.eq.2 (by
          have h7 := hψJ _ (hx b)
          rwa [map_sub, AlgHom.commutes] at h7)
      have h7 : c * (t * torusPoints φ' s * t⁻¹) = torusPoints φ' s := by
        rw [hts]
        exact (map_mul (torusPoints φ') e⁻¹ s').symm.trans
          (congrArg (torusPoints φ') (by rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]))
      rw [h6, ← h7]
      simp only [map_mul, map_inv, h3, h4, h5]
  have h1 := DFunLike.congr_fun (congrArg Points.hom key) a
  rw [← hom_leftShift, hom_conj_leftShift ha (commute_map_of_imagePoints_eq_one hιH hc g),
    hcb] at h1
  exact h1

end StatementNotions.GenusOne
