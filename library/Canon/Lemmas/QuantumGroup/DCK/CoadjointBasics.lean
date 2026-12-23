/-
The `l`-centre inside the centre: coordinates, bracket, finiteness, smoothness.
-/
import Canon.Lemmas.QuantumGroup.DCK.CentralLCenter
import Canon.Lemmas.QuantumGroup.DCK.FormFree
import Canon.Lemmas.QuantumGroup.DCK.LCenterCoordinates
import Canon.Lemmas.QuantumGroup.DCK.RankOneFactor
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationComul
import Canon.Lemmas.RingTheory.LaurentSmooth
import Canon.Lemmas.RootSystem.LongestLength
import Canon.AlgebraicGeometry.Analytic.HolomorphicExtension
import Canon.QuantumGroup.DeConciniKacDividedPower

/-!
# The `l`-centre inside the centre

For a root of unity of odd order `l` prime to the `d i`, the `l`-centre is central, so it is the
algebra `centralLCenter`.  It is polynomial in the `E_β ^ l`, `F_β ^ l` tensor Laurent in the
`K_i ^ l`, so smooth; the bracket of the quantisation makes it a Poisson algebra; and `U_ζ` is
free of finite rank over it, with `1` in a basis.

## Main definitions

* `Uq.centralLCenterEquiv`: `Z₀` as a subalgebra of `U_ζ` and inside the centre.
* `Uq.centralLCenterPoisson`: its Poisson algebra.

## Main results

* `Uq.dividedPowerParameter_facts`: the values of `v_i - v_i⁻¹`, `[m]_i`, `[l]_i!` at `ζ`.
* `Uq.exists_algEquiv_centralLCenter`, `Uq.smooth_centralLCenter`.
* `Uq.isBracket_iff_centralLCenterPoisson`.
* `Uq.exists_basis_centralLCenter`, `Uq.injective_tmul_one_centralLCenter`.
-/

noncomputable section

open AddMonoidAlgebra TensorProduct

namespace QuantumGroup

namespace Uq

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {k : Type v} [Field k] [CharZero k]
  {C : CartanDatum I} {ζ : kˣ} {l : ℕ} (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
  (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l) {w : List I}

include hC hl hodd hd hζ

/-- **The parameter at a root of unity**: `v_i - v_i⁻¹` and `[m]_i`, `0 < m < l`, do not vanish
at `ζ`, and `[l]_i!` has a simple zero there. -/
theorem dividedPowerParameter_facts (i : I) :
    ((ζ ^ C.d i : kˣ) : k) - ((ζ ^ C.d i)⁻¹ : kˣ) ≠ 0 ∧
      (∀ m : ℕ, 0 < m → m < l → qInt (ζ ^ C.d i) (m : ℤ) ≠ 0) ∧
      RatFunc.eval (RingHom.id k) (ζ : k)
          (qFactorial (genericParameter k ^ C.d i) l) = 0 ∧
      RatFunc.eval (RingHom.id k) (ζ : k)
          (qFactorial (genericParameter k ^ C.d i) l / (RatFunc.X - RatFunc.C (ζ : k))) ≠ 0 := by
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  obtain ⟨s, hs, hs'⟩ := exists_qFactorial_eq_paramSub_mul hl hd hodd hζ hgood i
  refine ⟨hgood.sub_inv_ne_zero i, fun m h0 hm => ?_, ?_, ?_⟩
  · exact qInt_ne_zero_of_isPrimitiveRoot _ hodd
      (IsPrimitiveRoot.coe_units_iff.1 (isPrimitiveRoot_val_pow_d hd hζ i)) h0 hm
  · rw [hs]
    show evalAt k (ζ : k) (⟨paramSub ζ, paramSub_mem_regularAt⟩ * s) = 0
    rw [map_mul, evalAt_paramSub, zero_mul]
  · rw [hs, mul_div_cancel_left₀ _ paramSub_ne_zero]
    exact hs'

variable (hw : C.IsLongestWord w)

/-- **`Z₀` as a subalgebra of `U_ζ` and inside the centre.** -/
def centralLCenterEquiv :
    deConciniKacSpecialization.lCenter k C ζ w l ≃ₐ[k]
      deConciniKacSpecialization.centralLCenter k C ζ w l hC hl hodd hζ (Or.inl hd)
          where
  toFun x := ⟨⟨x.1, lCenter_le_center hC hl hodd hd hζ w x.2⟩, mem_centralLCenter.2 x.2⟩
  invFun z := ⟨z.1.1, mem_centralLCenter.1 z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

omit hC hl hodd hd hζ in
include hw in
omit [DecidableEq I] [Field k] [CharZero k] in
/-- A longest word has as many letters as there are positive roots. -/
theorem length_eq_ncard_positiveRoots : w.length = C.positiveRoots.ncard := by
  rw [Set.ncard_def, ← CartanDatum.IsLongestWord.length_eq_encard_positiveRoots C hw,
    ENat.toNat_natCast]

include hw in
omit [CharZero k] in
/-- **`Z₀` is polynomial in the `E_β ^ l`, `F_β ^ l` tensor Laurent in the `K_i ^ l`.** -/
theorem exists_algEquiv_centralLCenter :
    ∃ e : (MvPolynomial (Fin w.length ⊕ Fin w.length) k ⊗[k] AddMonoidAlgebra k (I →₀ ℤ))
        ≃ₐ[k] deConciniKacSpecialization.centralLCenter k C ζ w l hC hl hodd hζ (Or.inl hd),
      (∀ r, algebraMap (deConciniKacSpecialization.centralLCenter k C ζ w l hC hl hodd hζ (Or.inl hd))
            (deConciniKacSpecialization k C ζ)
            (e (MvPolynomial.X (Sum.inl r) ⊗ₜ 1)) =
          deConciniKacSpecialization.posRootVector k C ζ w r ^ l ∧
        algebraMap (deConciniKacSpecialization.centralLCenter k C ζ w l hC hl hodd hζ (Or.inl hd))
            (deConciniKacSpecialization k C ζ)
            (e (MvPolynomial.X (Sum.inr r) ⊗ₜ 1)) =
          deConciniKacSpecialization.negRootVector k C ζ w r ^ l) ∧
      ∀ μ, algebraMap (deConciniKacSpecialization.centralLCenter k C ζ w l hC hl hodd hζ (Or.inl hd))
          (deConciniKacSpecialization k C ζ)
          (e (1 ⊗ₜ AddMonoidAlgebra.single μ 1)) =
        deConciniKacSpecialization.K k C ζ ((l : ℤ) • μ) := by
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  choose c hc0 hc using fun r => exists_negRootVector_eq_smul hC hgood w r
  obtain ⟨e, he₁, he₂, he₃⟩ := Algebra.exists_algEquiv_tmul_addMonoidAlgebra
    (R := k) (α := Fin w.length) (β := Fin w.length) (L := I →₀ ℤ)
    fun r => Units.mk0 (c r ^ l) (pow_ne_zero l (hc0 r))
  refine ⟨(e.trans (lCenterEquiv hC hl hodd hd hζ hw)).trans
    (centralLCenterEquiv hC hl hodd hd hζ), fun r => ⟨?_, ?_⟩, fun μ => ?_⟩
  · show (lCenterEquiv hC hl hodd hd hζ hw (e _) :
      deConciniKacSpecialization k C ζ) = _
    rw [he₁, coe_lCenterEquiv_pos]
  · show (lCenterEquiv hC hl hodd hd hζ hw (e _) :
      deConciniKacSpecialization k C ζ) = _
    rw [he₂, Units.val_mk0, ← mul_one (c r ^ l), ← smul_eq_mul, ← AddMonoidAlgebra.smul_single,
      map_smul, SetLike.val_smul, coe_lCenterEquiv_neg, hc r, smul_pow]
  · show (lCenterEquiv hC hl hodd hd hζ hw (e _) :
      deConciniKacSpecialization k C ζ) = _
    rw [he₃, coe_lCenterEquiv_torus]

include hw in
omit [CharZero k] in
/-- **`Z₀` is smooth.** -/
theorem smooth_centralLCenter :
    Algebra.Smooth k (deConciniKacSpecialization.centralLCenter k C ζ w l hC hl hodd hζ (Or.inl hd)) := by
  obtain ⟨e, -⟩ := exists_algEquiv_centralLCenter hC hl hodd hd hζ hw
  have := Algebra.smooth_addMonoidAlgebra_finsupp k I
  have : Algebra.Smooth k (MvPolynomial (Fin w.length ⊕ Fin w.length) k) := {}
  have : Algebra.Smooth k
      (MvPolynomial (Fin w.length ⊕ Fin w.length) k ⊗[k] AddMonoidAlgebra k (I →₀ ℤ)) :=
    Algebra.Smooth.comp k (MvPolynomial (Fin w.length ⊕ Fin w.length) k) _
  exact Algebra.Smooth.of_equiv e

/-- **The Poisson algebra of `Z₀`.** -/
def centralLCenterPoisson (hw : C.IsLongestWord w) :
    PoissonAlgebra k (deConciniKacSpecialization.centralLCenter k C ζ w l hC hl hodd hζ (Or.inl hd)) where
  bracket := LinearMap.mk₂ k
    (fun a b => ⟨(centrePoisson k C ζ).bracket a.1 b.1,
      mem_centralLCenter.2 (centreBracket_mem_lCenter hC hl hodd hd hζ hw
        (mem_centralLCenter.1 a.2) (mem_centralLCenter.1 b.2))⟩)
    (fun a a' b => Subtype.ext (by simp only [Subalgebra.coe_add, map_add, LinearMap.add_apply]))
    (fun c a b => Subtype.ext (by simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply]))
    (fun a b b' => Subtype.ext (by simp only [Subalgebra.coe_add, map_add]))
    (fun c a b => Subtype.ext (by simp only [SetLike.val_smul, map_smul]))
  bracket_self a := Subtype.ext ((centrePoisson k C ζ).bracket_self a.1)
  jacobi a b c := Subtype.ext ((centrePoisson k C ζ).jacobi a.1 b.1 c.1)
  leibniz a b c := Subtype.ext ((centrePoisson k C ζ).leibniz a.1 b.1 c.1)

/-- The bracket of `Z₀` in `U_ζ`. -/
theorem algebraMap_centralLCenterPoisson_bracket
    (a b : deConciniKacSpecialization.centralLCenter k C ζ w l hC hl hodd hζ (Or.inl hd)) :
    algebraMap (deConciniKacSpecialization.centralLCenter k C ζ w l hC hl hodd hζ (Or.inl hd))
        (deConciniKacSpecialization k C ζ)
        ((centralLCenterPoisson hC hl hodd hd hζ hw).bracket a b) =
      centreBracket (a.1 : deConciniKacSpecialization k C ζ) b.1 :=
  rfl

/-- **The graph of the bracket of `Z₀` is `IsBracket`.** -/
theorem isBracket_iff_centralLCenterPoisson
    (a b : deConciniKacSpecialization.centralLCenter k C ζ w l hC hl hodd hζ (Or.inl hd))
    (c : deConciniKacSpecialization k C ζ) :
    deConciniKacSpecialization.IsBracket k (RootDatum.rootLattice C) ζ
        (algebraMap (deConciniKacSpecialization.centralLCenter k C ζ w l hC hl hodd hζ (Or.inl hd))
          (deConciniKacSpecialization k C ζ) a)
        (algebraMap (deConciniKacSpecialization.centralLCenter k C ζ w l hC hl hodd hζ (Or.inl hd))
          (deConciniKacSpecialization k C ζ) b) c ↔
      c = algebraMap (deConciniKacSpecialization.centralLCenter k C ζ w l hC hl hodd hζ (Or.inl hd))
        (deConciniKacSpecialization k C ζ)
        ((centralLCenterPoisson hC hl hodd hd hζ hw).bracket a b) :=
  isBracket_iff_centrePoisson a.1 b.1 c

include hw in
omit [CharZero k] in
/-- **`U_ζ` is free of finite rank over `Z₀`, with `1` in a basis.** -/
theorem exists_basis_centralLCenter :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) (deConciniKacSpecialization.centralLCenter k C ζ w l
        hC hl hodd hζ (Or.inl hd))
        (deConciniKacSpecialization k C ζ)) (i₀ : Fin n), b i₀ = 1 := by
  have : NeZero l := ⟨by omega⟩
  obtain ⟨b, hb⟩ := exists_basis_over_lCenter hC hl hodd hd hζ hw
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  let b' := b.mapCoeffs (centralLCenterEquiv hC hl hodd hd hζ).toRingEquiv fun c x => rfl
  let ι := Fintype.equivFin
    ((Fin w.length → ZMod l) × (I → ZMod l) × (Fin w.length → ZMod l))
  refine ⟨_, b'.reindex ι, ι 0, ?_⟩
  have h0 : dckRep l w (0 : (Fin w.length → ZMod l) × (I → ZMod l) × (Fin w.length → ZMod l)) =
      (0, 0, 0) := by
    ext <;> simp [dckRep]
  rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, show b' 0 =
      b 0 from b.mapCoeffs_apply _ _ 0, hb]
  show specMonomial hC hgood hw (dckRep l w 0) = 1
  rw [h0, specMonomial_torus hC hgood hw]
  rw [← specHom_K hgood, K_zero, map_one]

include hw in
omit [CharZero k] in
/-- `U_ζ` is a finite module over `Z₀`. -/
theorem moduleFinite_centralLCenter :
    Module.Finite (deConciniKacSpecialization.centralLCenter k C ζ w l hC hl hodd hζ (Or.inl hd))
      (deConciniKacSpecialization k C ζ) :=
  let ⟨_, b, _⟩ := exists_basis_centralLCenter hC hl hodd hd hζ hw
  Module.Finite.of_basis b

omit hC hl hodd hd hζ

/-- **A function of the points is recovered from its extension.** -/
theorem injective_tmul_one_of_basis {A U : Type*} [CommRing A] [Algebra ℂ A] [Ring U]
    [Algebra A U] {ι : Type*} (b : Module.Basis ι A U) (i₀ : ι) (hb : b i₀ = 1) :
    Function.Injective fun f : Algebra.holomorphicFunctions A => f ⊗ₜ[A] (1 : U) := by
  intro f g h
  have key : ∀ f : Algebra.holomorphicFunctions A,
      TensorProduct.rid A _ ((b.coord i₀).lTensor (Algebra.holomorphicFunctions A)
        (f ⊗ₜ[A] (1 : U))) = f := fun f => by
    rw [LinearMap.lTensor_tmul, ← hb, b.coord_apply, b.repr_self, Finsupp.single_eq_same,
      TensorProduct.rid_tmul, one_smul]
  rw [← key f, ← key g]
  exact congrArg (fun x => TensorProduct.rid A _ ((b.coord i₀).lTensor _ x)) h

/-- **Holomorphic functions on the points of `Z₀` lie in the extension of `U_ε`.** -/
theorem injective_tmul_one_centralLCenter {C : CartanDatum I} {ε : ℂˣ} {l : ℕ}
    (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
    (hε : IsPrimitiveRoot (ε : ℂ) l) {w : List I} (hw : C.IsLongestWord w) :
    Function.Injective fun f : Algebra.holomorphicFunctions
        (deConciniKacSpecialization.centralLCenter ℂ C ε w l hC hl hodd hε (Or.inl hd))
            =>
      f ⊗ₜ[deConciniKacSpecialization.centralLCenter ℂ C ε w l hC hl hodd hε (Or.inl hd)]
        (1 : deConciniKacSpecialization ℂ C ε) :=
  let ⟨_, b, i₀, hb⟩ := exists_basis_centralLCenter hC hl hodd hd hε hw
  injective_tmul_one_of_basis b i₀ hb

end Uq

end QuantumGroup

end
