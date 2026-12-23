/-
Direct images along the fibres of a locally nilpotent field with a slice.
-/
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.Coefficient
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.LineDirectImage
import Canon.Lemmas.MainEquivalence.Irregular.InjectiveFields
import Canon.Lemmas.MainEquivalence.Irregular.NilpotentPart
import Canon.Lemmas.MainEquivalence.Irregular.NilpotentSlices

/-!
# Direct images that vanish

Let a map of smooth affine varieties factor through the quotient by a locally nilpotent field that
has a slice. The direct image of a complex on which the field is bijective is zero. This applies to
a module on which another field is locally nilpotent, pulled back and twisted by an exponential that
is not invariant.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isZero_directImage_of_slice`: bijective fields.
* `SatakeTheory.CoarseFunctor.Joint.isZero_directImage_exponentialTwist`: twisted inverse images.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated DerivedGeometry DerivedGeometry.SmoothCrystals
open SatakeTheory.CoarseFunctor.Joint
open SatakeTheory.CoarseFunctor.Spencer (relativeOperator)

/-- **A locally nilpotent operator and a nonzero scalar** have an invertible sum. -/
theorem bijective_add_algebraMap_smul {k D M : Type*} [Field k] [Ring D] [Algebra k D]
    [AddCommGroup M] [Module D M] {d : D} (h : ∀ x : M, ∃ n : ℕ, d ^ n • x = 0) {c : k}
    (hc : c ≠ 0) : Function.Bijective fun x : M => (d + algebraMap k D c) • x := by
  have hcc (x : M) : algebraMap k D c⁻¹ • algebraMap k D c • x = x := by
    rw [smul_smul, ← map_mul, inv_mul_cancel₀ hc, map_one, one_smul]
  constructor
  · refine (injective_iff_map_eq_zero (DistribSMul.toAddMonoidHom M (d + algebraMap k D c))).2
      fun x hx => ?_
    obtain ⟨n, hn⟩ := h x
    induction n generalizing x with
    | zero => rwa [pow_zero, one_smul] at hn
    | succ n ih =>
      have hx : (d + algebraMap k D c) • x = 0 := hx
      have h1 : d • x = 0 := ih (d • x)
        (by
          change (d + algebraMap k D c) • d • x = 0
          rw [smul_smul, add_mul, Algebra.commutes, ← mul_add, mul_smul, hx, smul_zero])
        (by rw [smul_smul, ← pow_succ, hn])
      rw [add_smul, h1, zero_add] at hx
      rw [← hcc x, hx, smul_zero]
  · intro y
    obtain ⟨n, hn⟩ := h y
    induction n generalizing y with
    | zero => exact ⟨0, by rw [pow_zero, one_smul] at hn; rw [hn]; exact smul_zero _⟩
    | succ n ih =>
      obtain ⟨x, hx⟩ := ih (d • y) (by rw [smul_smul, ← pow_succ, hn])
      refine ⟨algebraMap k D c⁻¹ • (y - x), ?_⟩
      have hx : (d + algebraMap k D c) • x = d • y := hx
      change (d + algebraMap k D c) • algebraMap k D c⁻¹ • (y - x) = y
      rw [smul_smul, ← Algebra.commutes, mul_smul, smul_sub, hx, add_smul, add_sub_cancel_left, hcc]

namespace DerivedGeometry.SmoothCrystals

attribute [local instance] functionsModule

/-- A field that extends one of the source is locally nilpotent on inverse images if both are. -/
theorem exists_pow_toOperator_smul_eq_zero {k R S : Type u} [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S] [Algebra.Smooth k R]
    {L : ModuleCat.{u} (differentialOperators k R)} {v : Derivation k S S} {w : Derivation k R R}
    (h : ∀ r, v (algebraMap R S r) = algebraMap R S (w r)) (hv : ∀ s, ∃ n, v^[n] s = 0)
    (hw : ∀ x : L, ∃ n : ℕ, w.toOperator ^ n • x = 0) (y : (inverseImage k R S).obj L) :
    ∃ n : ℕ, v.toOperator ^ n • y = 0 := by
  let g := DistribSMul.toAddMonoidHom ((inverseImage k R S).obj L) v.toOperator
  let t (s : S) (x : L) : (inverseImage k R S).obj L := s ⊗ₜ[R] x
  suffices h : y ∈ g.nilpotentPart by
    obtain ⟨n, hn⟩ := h
    exact ⟨n, (congrFun (smul_iterate v.toOperator n) y).symm.trans hn⟩
  refine TensorProduct.induction_on (motive := fun y =>
    (show (inverseImage k R S).obj L from y) ∈ g.nilpotentPart) (toTensor L y)
    (zero_mem g.nilpotentPart) (fun s x => ?_) fun x y hx hy => add_mem (S := AddSubgroup _) hx hy
  obtain ⟨n, hn⟩ := hw x
  exact AddMonoidHom.mem_nilpotentPart_of_leibniz (t := t) (TensorProduct.zero_tmul _)
    (TensorProduct.tmul_zero _) (toOperator_smul_tmul L h) (hv s)
    ⟨n, (congrFun (smul_iterate w.toOperator n) x).trans hn⟩

end DerivedGeometry.SmoothCrystals

namespace DerivedGeometry.IsMonomialBasis

variable {k : Type u} [Field k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {S B : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S] [CommRing B] [Algebra k B]
  [CharZero k] [Algebra S B] [IsScalarTower k S B] {b : Module.Basis ℕ S B}
  (hb : IsMonomialBasis b) {D : Derivation S B B} (hD : D (b 1) = 1)

include hb hD

/-- **Direct images along an affine line vanish** if the derivative along the variable is
bijective. -/
theorem isZero_directImage_Q {f : S →ₐ[k] B} (hf : ∀ s, algebraMap S B s = f s)
    (K : CochainComplex (ModuleCat.{u} (differentialOperators k B)) ℤ)
    (hK : ∀ n, Function.Bijective fun x : K.X n => relativeOperator k S B D • x) :
    IsZero ((directImage f).obj (DerivedCategory.Q.obj K)) := by
  obtain ⟨i⟩ := hb.nonempty_directImage_shift_iso hD hf
  let u := hb.derivativeMap k hD
  let φ := (NatTrans.mapHomologicalComplex u (ComplexShape.up ℤ)).app K
  have h1 (n : ℤ) : IsIso (φ.f n) := (ConcreteCategory.isIso_iff_bijective _).2 (hK n)
  have h2 : IsIso φ := HomologicalComplex.Hom.isIso_of_components φ
  have h3 : IsZero (DerivedCategory.Q.obj (CochainComplex.mappingCone φ)) :=
    (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.mappingCone_triangle_distinguished φ)).2
      (inferInstanceAs (IsIso (DerivedCategory.Q.map φ)))
  have h4 := (h3.of_iso ((DerivedCategory.coneDerivedFactors u).app K)).of_iso (i.app _)
  exact ((shiftFunctor _ (-1 : ℤ)).map_isZero h4).of_iso (shiftShiftNeg _ (1 : ℤ)).symm

end DerivedGeometry.IsMonomialBasis

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

variable {R B : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] [CommRing B] [Algebra k B]
  [Algebra.Smooth k B]

/-- **Direct images vanish** if a locally nilpotent field along the fibres that has a slice is
bijective. -/
theorem isZero_directImage_of_slice (p : R →ₐ[k] B) {D : Derivation k B B}
    (hD : ∀ x, ∃ n, D^[n] x = 0) {s : B} (hs : D s = 1) (hp : ∀ r, D (p r) = 0)
    (K : CochainComplex (ModuleCat.{u} (differentialOperators k B)) ℤ)
    (hK : ∀ n, Function.Bijective fun x : K.X n => D.toOperator • x) :
    IsZero ((directImage p).obj (DerivedCategory.Q.obj K)) := by
  obtain ⟨b, hb, h1⟩ := Derivation.exists_isMonomialBasis_constants hD hs
  have := Derivation.smooth_constants hD hs
  let p' : R →ₐ[k] D.constants := p.codRestrict D.constants hp
  have h2 : IsZero ((directImage D.constants.val).obj (DerivedCategory.Q.obj K)) :=
    hb.isZero_directImage_Q (D := D.overConstants) (h1 ▸ hs) (fun _ => rfl) K hK
  exact ((directImage p').map_isZero h2).of_iso ((directImageComp p' D.constants.val).app _)

variable {R₀ : Type u} [CommRing R₀] [Algebra k R₀] [Algebra.Smooth k R₀]

/-- **Twisted direct images vanish** on modules on which a field is locally nilpotent, if it lifts
to a locally nilpotent field along the fibres that takes the function of the twist to a nonzero
constant. -/
theorem isZero_directImage_exponentialTwist (p : R₀ →ₐ[k] B) {a : R →ₐ[k] B}
    (ha : a.toRingHom.Flat) {D : Derivation k B B} (hD : ∀ x, ∃ n, D^[n] x = 0)
    (hp : ∀ r, D (p r) = 0) {w : Derivation k R R} (hw : ∀ r, D (a r) = a (w r)) {ψ : B} {c : k}
    (hc : c ≠ 0) (hψ : D ψ = algebraMap k B c) {L : ModuleCat.{u} (differentialOperators k R)}
    (hL : ∀ x : L, ∃ n : ℕ, w.toOperator ^ n • x = 0) :
    IsZero ((directImage p).obj ((exponentialTwist ψ).obj ((derivedPullback a).obj
      ((DerivedCategory.singleFunctor _ 0).obj L)))) := by
  let _ : Algebra R B := a.toRingHom.toAlgebra
  have : IsScalarTower k R B := .of_algebraMap_eq fun c => (a.commutes c).symm
  have : Module.Flat R B := ha
  obtain ⟨_, _⟩ := preservesFiniteLimits_colimits_inverseImage (k := k) (R := R) (S := B)
  obtain ⟨e⟩ := IsDerivedInverseImage.nonempty_iso_mapDerivedCategory
    (isInverseImageAlong_derivedPullback a)
  let I := inverseImage k R B
  let T : ModuleCat.{u} (differentialOperators k B) ⥤ ModuleCat.{u} (differentialOperators k B) :=
    ModuleCat.restrictScalars (expTwist (k := k) ψ).toRingEquiv.toRingHom
  let K₀ : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ :=
    (HomologicalComplex.single _ _ 0).obj L
  let K := (T.mapHomologicalComplex _).obj ((I.mapHomologicalComplex _).obj K₀)
  have hs : D (c⁻¹ • ψ) = 1 := by
    rw [D.map_smul, hψ, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hc, map_one]
  refine (isZero_directImage_of_slice p hD hs hp K fun n => ?_).of_iso ((directImage p).mapIso
    (T.mapDerivedCategory.mapIso (e.app _ ≪≫ I.mapDerivedCategoryFactors.app K₀) ≪≫
      T.mapDerivedCategoryFactors.app _))
  have h0 (x : K₀.X n) : ∃ m : ℕ, w.toOperator ^ m • x = 0 := by
    obtain rfl | hn := eq_or_ne n 0
    · let i : K₀.X 0 ≅ L := HomologicalComplex.singleObjXSelf _ _ L
      obtain ⟨m, hm⟩ := hL (i.hom x)
      refine ⟨m, i.toLinearEquiv.injective (Eq.trans ?_ (map_zero _).symm)⟩
      exact (map_smul i.hom.hom _ x).trans hm
    · have := ModuleCat.subsingleton_of_isZero (HomologicalComplex.isZero_single_obj_X
        (ComplexShape.up ℤ) 0 L n hn)
      exact ⟨0, Subsingleton.elim _ _⟩
  have h1 := bijective_add_algebraMap_smul (D := differentialOperators k B)
    (M := I.obj (K₀.X n)) (d := D.toOperator)
    (exists_pow_toOperator_smul_eq_zero (L := K₀.X n) (v := D) hw hD h0) hc
  have h2 : expTwist ψ D.toOperator =
      D.toOperator + algebraMap k (differentialOperators k B) c := by
    rw [expTwist_derivation ψ (D := D) fun _ => rfl, hψ]
    exact congrArg (_ + ·) (mulOperator.commutes c)
  refine (congrArg Function.Bijective (funext fun x => ?_)).mp h1
  exact congrArg (fun P : differentialOperators k B => P • (show I.obj (K₀.X n) from x)) h2.symm

end SatakeTheory.CoarseFunctor.Joint
