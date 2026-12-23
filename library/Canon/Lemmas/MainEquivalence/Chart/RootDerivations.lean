import Canon.Lemmas.MainEquivalence.Chart.Exponential
import Canon.Lemmas.MainEquivalence.Chart.LeftDerivations
import Canon.Lemmas.MainEquivalence.Nilpotency.TangentSpan
import Canon.Lemmas.MainEquivalence.Nilpotency.TorusPart

/-!
# Root derivations of a trivial torsor

The tangent vectors at the unit of a group with a big cell have coordinates: an additive map on the
characters of the torus and one coordinate for each root. So the derivations over the base of a
torsor with a trivialisation have such coordinates. Those of a root are locally nilpotent, and their
exponentials translate the trivialisation by root elements.

## Main definitions

* `HopfAlgebra.CellDatum.tangent`: the coordinates of tangent vectors.
* `SatakeTheory.CoarseFunctor.cellDerivation`: the coordinates of derivations.

## Main results

* `SatakeTheory.CoarseFunctor.cellDerivation_translateLeft`: trivialisations that differ by the torus.
* `SatakeTheory.CoarseFunctor.cellDerivation_commutator`: the roots as weights.
* `SatakeTheory.CoarseFunctor.expHom_mapTrivialisation`: exponentials are translations.
-/

noncomputable section

open TensorProduct WithConv TrivSqZeroExt
open HopfAlgebra
open HopfAlgebra.AffineTorsor (unit translateLeft homPoint homPoint_translateLeft)

universe u

namespace HopfAlgebra

variable {k H R X : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [AddCommGroup X]

/-- The adjoint action of the point of a tangent vector gives commutators in the convolution
algebra. -/
theorem toConv_mul_sub_eq_of_tangentAdjoint {t v u : tangentSpace k H R}
    (h : tangentAdjoint (tangentPoint t) (tangentBaseChange (inlAlgHom k R) v) =
      tangentBaseChange (inlAlgHom k R) v +
        (DualNumber.eps : DualNumber R) • tangentBaseChange (inlAlgHom k R) u) :
    toConv t.1 * toConv v.1 - toConv v.1 * toConv t.1 = toConv u.1 := by
  have h' := toConv_tangentAdjoint_mul (tangentPoint t) (tangentBaseChange (inlAlgHom k R) v)
  rw [h] at h'
  rw [sub_eq_iff_eq_add, ← mul_one (toConv u.1)]
  refine WithConv.ext (LinearMap.ext fun a ↦ ?_)
  have h' := congrArg (fun f ↦ (f.ofConv a).snd) h'.symm
  simp only [LinearMap.convMul_apply, ofConv_add, LinearMap.add_apply] at h' ⊢
  refine Eq.trans ?_ (h'.trans ?_)
  · induction Coalgebra.comul (R := k) a with
    | zero => simp
    | add x y hx hy => simp only [map_add, TrivSqZeroExt.snd_add, hx, hy]
    | tmul x y => simp [Points.toConvForm, toAlgHom_tangentPoint, tangentBaseChange, mul_comm]
  · induction Coalgebra.comul (R := k) a with
    | zero => simp
    | add x y hx hy => simp only [map_add, TrivSqZeroExt.snd_add, hx, hy, add_add_add_comm]
    | tmul x y =>
      simp [Points.toConvForm, toAlgHom_tangentPoint, tangentBaseChange, mul_comm, add_comm]

end HopfAlgebra

namespace HopfAlgebra.CellDatum

open Multiplicative (ofAdd)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) {R S : Type*} [CommRing R]
  [Algebra k R] [CommRing S] [Algebra k S]

variable (R) in
/-- **The coordinates of tangent vectors** of a group with a big cell. -/
def tangent : ((X →+ R) × (ι → R)) ≃ₗ[R] tangentSpace k H R :=
  .ofBijective (bigCellTangent D.isRootHom)
    (bigCellTangent_bijective D.isRootHom D.lneg_nodup D.lpos_nodup D.mem_lneg_iff D.cell)

/-- The tangent vector with given coordinates. -/
theorem tangent_apply (c : X →+ R) (a : ι → R) : D.tangent R (c, a) =
    torusTangent D.torus c + ∑ i, a i • (D.isRootHom i).rootTangent R :=
  bigCellTangent_apply D.isRootHom c a

/-- Coordinates of tangent vectors are natural. -/
theorem tangentBaseChange_tangent (φ : R →ₐ[k] S) (c : X →+ R) (a : ι → R) :
    tangentBaseChange φ (D.tangent R (c, a)) = D.tangent S ((φ : R →+ S).comp c, φ ∘ a) := by
  refine tangentPoint_injective ?_
  rw [tangentPoint_tangentBaseChange]
  refine (congrArg _ (tangentPoint_bigCellTangent D.isRootHom D.lneg_nodup D.lpos_nodup
    D.mem_lneg_iff c a)).trans (.trans ?_ (tangentPoint_bigCellTangent D.isRootHom D.lneg_nodup
      D.lpos_nodup D.mem_lneg_iff _ _).symm)
  rw [Points.pointsMap_ofAlgHom, ← AlgHom.comp_assoc]
  congr 2
  refine MvPolynomial.algHom_ext' (algHom_ext_single fun x ↦ ?_) fun i ↦ ?_
  · ext <;> simp [dualNumberMap_apply]
  · ext <;> simp [dualNumberMap_apply]

/-- A torus point multiplies the coordinates of a tangent vector by the roots. -/
theorem tangentAdjoint_tor_tangent (t : Multiplicative X →* R) (c : X →+ R) (a : ι → R) :
    tangentAdjoint (D.tor t) (D.tangent R (c, a)) =
      D.tangent R (c, fun i ↦ t (ofAdd (D.P.root i)) * a i) := by
  rw [tangent_apply, tangent_apply, map_add, map_sum]
  refine congrArg₂ (· + ·) (tangentAdjoint_torusPoint_torusTangent _ _ _)
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [map_smul, mul_comm, mul_smul]
  exact congrArg _ ((D.isRootHom i).tangentAdjoint_torusPoint_rootTangent t)

/-- The commutator of a tangent vector with one of the torus. -/
theorem toConv_tangent_mul_sub (c₀ c : X →+ R) (a : ι → R) :
    toConv (D.tangent R (c₀, 0)).1 * toConv (D.tangent R (c, a)).1 -
      toConv (D.tangent R (c, a)).1 * toConv (D.tangent R (c₀, 0)).1 =
        toConv (D.tangent R (0, fun i ↦ c₀ (D.P.root i) * a i)).1 := by
  refine toConv_mul_sub_eq_of_tangentAdjoint ?_
  have h : tangentPoint (D.tangent R (c₀, 0)) = D.tor (dualCharacter c₀) := by
    rw [tangent_apply]
    simp [tangentPoint_torusTangent, tor]
  rw [h, tangentBaseChange_tangent, tangentBaseChange_tangent, tangentAdjoint_tor_tangent,
    ← map_smul, ← map_add]
  refine congrArg _ (Prod.ext ?_ (funext fun i ↦ ?_))
  · ext <;> simp
  · ext <;> simp

end HopfAlgebra.CellDatum

/-- The convolution powers of the tangent vector of a root homomorphism are its coefficients. -/
theorem HopfAlgebra.IsRootHom.toConv_pow_apply {k H X : Type u} [Field k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup X] {T : H →ₐc[k] AddMonoidAlgebra k X} {α : X}
    {u : H →ₐ[k] Polynomial k} (hu : IsRootHom (T : H →ₐ[k] AddMonoidAlgebra k X) α u) {R : Type*}
    [CommRing R] [Algebra k R] (n : ℕ) (a : H) :
    (toConv (hu.rootTangent R).1 ^ n).ofConv a = n.factorial • algebraMap k R ((u a).coeff n) := by
  let ξ : PointDerivation k H := PointDerivation.mk (hu.rootTangent k).1 (hu.rootTangent k).2
  have hξ (a) : PointDerivation.toForm k H ξ a = (u a).coeff 1 := hu.coe_rootTangent a
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  have h₁ (n : ℕ) : u ((invariantDerivation k H ξ)^[n] a) = Polynomial.derivative^[n] (u a) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        hu.apply_invariantDerivation hξ, ih]
  have h₂ := congrArg (fun p ↦ Polynomial.coeff p 0) (h₁ n)
  simp only [hu.coeff_zero, iterate_invariantDerivation, counit_formTranslate,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self] at h₂
  have h₃ : toConv (hu.rootTangent R).1 =
      convMap (Algebra.ofId k R) (toConv (hu.rootTangent k).1) :=
    congrArg (fun v : tangentSpace k H R ↦ toConv v.1)
      (IsRootHom.tangentBaseChange_rootTangent hu (Algebra.ofId k R)).symm
  rw [h₃, ← map_pow]
  exact (congrArg (algebraMap k R) h₂).trans (map_nsmul (algebraMap k R) _ _)

namespace SatakeTheory.CoarseFunctor

open Multiplicative (ofAdd)

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}
  {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)
  (σ : AffineTorsor.Hom (Algebra.ofId k B) (unit k H) P)

/-- **The coordinates of the derivations over the base** of a torsor with a trivialisation. -/
def cellDerivation : ((X →+ B) × (ι → B)) ≃ₗ[k] verticalDerivations P :=
  ((D.tangent B).restrictScalars k).trans (leftDerivation σ)

/-- The coordinates of derivations are natural. -/
theorem apply_cellDerivation {ψ : B →ₐ[k] B'} (f : AffineTorsor.Hom ψ P P') (c : X →+ B) (a : ι → B)
    (x : P) : f.toAlgHom ((cellDerivation D σ (c, a)).1 x) =
      (cellDerivation D (f.mapTrivialisation σ) ((ψ : B →+ B').comp c, ψ ∘ a)).1 (f.toAlgHom x) :=
  (apply_leftDerivation σ f _ x).trans <| congrArg
    (fun v ↦ (leftDerivation (f.mapTrivialisation σ) v).1 _) (D.tangentBaseChange_tangent ψ c a)

/-- The coordinates of derivations for a trivialisation that differs by a point of the torus. -/
theorem cellDerivation_translateLeft (t : Multiplicative X →* B) (c : X →+ B) (a : ι → B) :
    cellDerivation D (translateLeft (D.tor t) σ) (c, fun i ↦ t (ofAdd (D.P.root i)) * a i) =
      cellDerivation D σ (c, a) :=
  (congrArg _ (D.tangentAdjoint_tor_tangent t c a).symm).trans (leftDerivation_translateLeft σ _ _)

/-- The commutator with a derivation of the torus. -/
theorem cellDerivation_commutator (c₀ c : X →+ B) (a : ι → B) :
    (cellDerivation D σ (c₀, 0)).1 ∘ₗ (cellDerivation D σ (c, a)).1 -
      (cellDerivation D σ (c, a)).1 ∘ₗ (cellDerivation D σ (c₀, 0)).1 =
        -(cellDerivation D σ (0, fun i ↦ c₀ (D.P.root i) * a i)).1 :=
  neg_eq_iff_eq_neg.1 ((neg_sub _ _).trans
    (leftDerivation_commutator σ (D.toConv_tangent_mul_sub c₀ c a)))

/-- The powers of a derivation over the base. -/
theorem toConv_pow_comp {η : Module.End k P} (h : η ∈ verticalDerivations P)
    {v : WithConv (H →ₗ[k] B)} (hv : toConv (η ∘ₗ σ.toAlgHom.toLinearMap) =
      convMap P.baseMap v * toConv σ.toAlgHom.toLinearMap) (n : ℕ) :
    toConv ((η ^ n) ∘ₗ σ.toAlgHom.toLinearMap) =
      convMap P.baseMap (v ^ n) * toConv σ.toAlgHom.toLinearMap := by
  induction n with
  | zero => rw [pow_zero, pow_zero, map_one, one_mul]; rfl
  | succ n ih =>
    rw [pow_succ v, map_mul, mul_assoc, ← hv, pow_succ' η]
    refine .trans ?_ (comp_convMap_mul h (v ^ n) (toConv σ.toAlgHom.toLinearMap))
    rw [← ih]
    rfl

end SatakeTheory.CoarseFunctor

namespace SatakeTheory.CoarseFunctor

open Multiplicative (ofAdd)

variable {k H B X : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [CommRing B]
  [Algebra k B] {P : AffineTorsor k H B} {ι Y : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X]
  [AddCommGroup Y] (D : CellDatum k H ι X Y)
  (σ : AffineTorsor.Hom (Algebra.ofId k B) (unit k H) P)

/-- The convolution powers of a multiple of a root vector. -/
theorem toConv_tangent_single_pow_apply (i : ι) (b : B) (n : ℕ) (a : H) :
    (toConv (D.tangent B (0, Pi.single i b)).1 ^ n).ofConv a =
      n.factorial • (algebraMap k B ((D.root i a).coeff n) * b ^ n) := by
  have h : toConv (D.tangent B (0, Pi.single i b)).1 =
      b • toConv ((D.isRootHom i).rootTangent B).1 := by
    rw [D.tangent_apply]
    simp [Pi.single_apply, ite_smul]
  rw [h, smul_pow]
  refine (congrArg (b ^ n * ·) ((D.isRootHom i).toConv_pow_apply n a)).trans ?_
  rw [mul_smul_comm, mul_comm]

/-- The derivation of a multiple of a root vector is locally nilpotent. -/
theorem cellDerivation_single_mem (i : ι) (b : B) :
    (cellDerivation D σ (0, Pi.single i b)).1 ∈ nilpotentDerivations P := by
  set η := (cellDerivation D σ (0, Pi.single i b)).1 with hη
  have h : η ∈ verticalDerivations P := Subtype.property _
  have hpow (n : ℕ) (x : B) (a : P) : (η ^ n) (algebraMap B P x * a) =
      algebraMap B P x * (η ^ n) a := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, h.leibniz, h.apply_algebraMap, ← ih]
      simp
  refine ⟨h, fun a ↦ ?_⟩
  induction a using σ.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    exact ⟨max N M, by rw [map_add, Module.End.pow_map_zero_of_le (le_max_left _ _) hN,
      Module.End.pow_map_zero_of_le (le_max_right _ _) hM, add_zero]⟩
  | mul x a =>
    have hz (z : H ⊗[k] H) : ∃ N, ∀ n ≥ N, LinearMap.mul' k P (TensorProduct.map
        (convMap P.baseMap (toConv (D.tangent B (0, Pi.single i b)).1 ^ n)).ofConv
        σ.toAlgHom.toLinearMap z) = 0 := by
      induction z with
      | zero => exact ⟨0, by simp⟩
      | add x y hx hy =>
        obtain ⟨N, hN⟩ := hx
        obtain ⟨M, hM⟩ := hy
        exact ⟨max N M, fun n hn ↦ by rw [map_add, map_add, hN n (le_trans (le_max_left _ _) hn),
          hM n (le_trans (le_max_right _ _) hn), add_zero]⟩
      | tmul x y =>
        refine ⟨(D.root i x).natDegree + 1, fun n hn ↦ ?_⟩
        rw [TensorProduct.map_tmul, LinearMap.mul'_apply, convMap_apply,
          toConv_tangent_single_pow_apply, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    obtain ⟨N, hN⟩ := hz (Coalgebra.comul a)
    refine ⟨N, ?_⟩
    rw [hpow]
    refine (congrArg (_ * ·) ((LinearMap.congr_fun (congrArg ofConv
      (toConv_pow_comp σ h (toConv_leftDerivation_comp σ _) N)) a).trans (hN N le_rfl))).trans ?_
    exact mul_zero _

/-- **The exponential of a multiple of a root vector** is the translation by the root element. -/
theorem expHom_mapTrivialisation {η : nilpotentDerivations P} {i : ι} {b : B}
    (h : η.1 = (cellDerivation D σ (0, Pi.single i b)).1) :
    (expHom η).mapTrivialisation σ = translateLeft (D.x i b) σ := by
  refine AffineTorsor.Hom.ext (AlgHom.ext fun a ↦ ?_)
  have hz (z : H ⊗[k] H) : ∃ N, ∀ M ≥ N, LinearMap.mul' k P (TensorProduct.map
      (convMap P.baseMap (D.x i b).toConvForm).ofConv σ.toAlgHom.toLinearMap z) =
      ∑ n ∈ Finset.range M, (n.factorial : k)⁻¹ • LinearMap.mul' k P (TensorProduct.map
        (convMap P.baseMap (toConv (D.tangent B (0, Pi.single i b)).1 ^ n)).ofConv
        σ.toAlgHom.toLinearMap z) := by
    induction z with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨N, hN⟩ := hx
      obtain ⟨M, hM⟩ := hy
      exact ⟨max N M, fun n hn ↦ by
        simp only [map_add, smul_add, Finset.sum_add_distrib,
          hN n (le_trans (le_max_left _ _) hn), hM n (le_trans (le_max_right _ _) hn)]⟩
    | tmul x y =>
      refine ⟨(D.root i x).natDegree + 1, fun M hM ↦ ?_⟩
      have h₁ : (D.x i b).toConvForm.ofConv x =
          ∑ n ∈ Finset.range M, algebraMap k B ((D.root i x).coeff n) * b ^ n := by
        refine Eq.trans (b := Polynomial.aeval b (D.root i x)) rfl ?_
        rw [Polynomial.aeval_eq_sum_range' (show _ < M by omega)]
        simp [Algebra.smul_def]
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, convMap_apply,
        toConv_tangent_single_pow_apply, h₁, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_nsmul, smul_mul_assoc, ← Nat.cast_smul_eq_nsmul k, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero), one_smul]
  obtain ⟨N, hN⟩ := hz (Coalgebra.comul a)
  obtain ⟨M, hM⟩ := η.2.2 (σ.toAlgHom a)
  refine (Module.End.locExp_apply_eq_truncExp η.2.2 hM (le_max_right N M)).trans ?_
  rw [Module.End.truncExp_apply]
  refine .trans (Finset.sum_congr rfl fun n _ ↦ congrArg _ ?_) (hN _ (le_max_left N M)).symm
  exact LinearMap.congr_fun (congrArg ofConv (toConv_pow_comp σ η.2.1
    (h ▸ toConv_leftDerivation_comp σ _) n)) a

end SatakeTheory.CoarseFunctor
