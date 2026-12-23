import Canon.Bridge.Proofs.QuantumGroup.Generic
import Canon.Lemmas.KLR.CategorificationHom
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.GenericImage

/-!
# The divided powers in the quantum group over formal power series

`Canon.FormalQuantumGroup.dividedF` is the divided power of a generator in the quantum group `U_ℏ`
over `k⟦ℏ⟧`.  The official restricted quantum group `QuantumGroup.RestrictedUq` at the unit
`v = exp (ℏ / 2)` of `k⟦ℏ⟧` maps to `U_ℏ`, its divided powers going to these divided powers.

For every Cartan datum the map goes to the extension of `U_ℏ` to Laurent series in `ℏ`; for the data
of a simple Lie algebra, where `U_ℏ` embeds in this extension, it goes to `U_ℏ`.

## Main results

* `Published3.Links.FormalDividedPower.restrictedHom`, with `restrictedHom_F`: the map to the
  extension to Laurent series.
* `Published3.Links.FormalDividedPower.existsUnique_restrictedHom`: the map to `U_ℏ`.
-/

noncomputable section

open PowerSeries TensorProduct Canon.FormalQuantumGroup

namespace Published3.Links.FormalDividedPower

open QuantumGroup

section Lift

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {R : LatticeDatum C Λ} {B : Type*}
  [CommRing B] {ζ : Bˣ} {D : Type*} [Ring D] [Algebra B D] (f : Uq.lusztigForm ℤ ℚ R →+* D)
  (hf : ∀ a x, f (a • x) = RestrictedUq.specializationHom B ζ a • f x)

/-- A ring homomorphism from the integral form that is semilinear along `q ↦ ζ` extends to the
restricted quantum group at `ζ`. -/
def liftForm : RestrictedUq R B ζ →ₐ[B] D :=
  letI := specializationAlgebra B ζ
  letI : Algebra (laurentSubalgebra ℤ ℚ) D :=
    Algebra.compHom D (RestrictedUq.specializationHom B ζ)
  haveI : IsScalarTower (laurentSubalgebra ℤ ℚ) B D := .of_algebraMap_eq fun _ => rfl
  Algebra.TensorProduct.lift (Algebra.ofId B D)
    { f with
      commutes' := fun a => by
        have h := hf a 1
        rw [map_one, ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one] at h
        exact h }
    fun _ _ => Algebra.commutes _ _

/-- The value of the extension on the integral form. -/
theorem liftForm_ofLusztigForm (x : Uq.lusztigForm ℤ ℚ R) :
    liftForm f hf (RestrictedUq.ofLusztigForm R B ζ x) = f x := by
  let := specializationAlgebra B ζ
  let : Algebra (laurentSubalgebra ℤ ℚ) D :=
    Algebra.compHom D (RestrictedUq.specializationHom B ζ)
  have : IsScalarTower (laurentSubalgebra ℤ ℚ) B D := .of_algebraMap_eq fun _ => rfl
  refine (Algebra.TensorProduct.lift_tmul _ _ _ (1 : B) x).trans ?_
  rw [map_one, one_mul]
  rfl

end Lift

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]

omit [Fintype I] [DecidableEq I] in
/-- On the ring `ℤ[q, q⁻¹]` the map `q ↦ v` to Laurent series has values in the power series. -/
theorem genericScalar_coe (a : laurentSubalgebra ℤ ℚ) :
    genericScalar k (a : RatFunc ℚ) = algebraMap k⟦X⟧ (LaurentSeries k)
      (RestrictedUq.specializationHom k⟦X⟧ (vParam k) a) := by
  have h : (genericScalar k).comp (laurentSubalgebra ℤ ℚ).toSubring.subtype =
      (algebraMap k⟦X⟧ (LaurentSeries k)).comp
        (RestrictedUq.specializationHom k⟦X⟧ (vParam k)) := by
    refine ringHom_laurentSubalgebra_ext ?_
    have h1 := congrArg Units.val (RestrictedUq.map_parameterUnit k⟦X⟧ (vParam k))
    refine genericScalar_qVar.trans
      (Eq.trans ?_ (congrArg (algebraMap k⟦X⟧ (LaurentSeries k)) h1.symm))
    rw [genericParam, laurentParam, mul_one]
    rfl
  exact DFunLike.congr_fun h a

variable {C : CartanDatum I} {d : I → kˣ} (hd : ∀ i, (d i : k) = C.d i)

/-- The map from the official integral form to the extension of `U_ℏ` to Laurent series. -/
def formHom : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) →+* LaurentExtension C.toOther.a d :=
  ((genericHom (D := C.toOther) hd).comp (Uq.genericEquiv C : _ →+* _)).comp
    (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)).toSubring.subtype

/-- The map is semilinear along `q ↦ v`. -/
theorem formHom_smul (a : laurentSubalgebra ℤ ℚ)
    (x : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :
    formHom hd (a • x) = RestrictedUq.specializationHom k⟦X⟧ (vParam k) a • formHom hd x := by
  have h : formHom hd (a • x) = genericScalar k (a : RatFunc ℚ) • formHom hd x := by
    refine Eq.trans ?_ (genericHom_smul hd (a : RatFunc ℚ) (Uq.genericEquiv C x.1))
    exact congrArg (genericHom hd) (map_smul (Uq.genericEquiv C) (a : RatFunc ℚ) x.1)
  rw [h, genericScalar_coe, algebraMap_smul]

/-- **The map to the extension to Laurent series** from the official restricted quantum group of the
root lattice at the unit `v = exp (ℏ / 2)` of `k⟦ℏ⟧`. -/
def restrictedHom : RestrictedUq (RootDatum.rootLattice C) k⟦X⟧ (vParam k) →ₐ[k⟦X⟧]
    LaurentExtension C.toOther.a d :=
  liftForm (formHom hd) (formHom_smul hd)

/-- The value on an element of the integral form. -/
theorem restrictedHom_ofLusztigForm (x : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :
    restrictedHom hd (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) k⟦X⟧ (vParam k) x) =
      formHom hd x :=
  liftForm_ofLusztigForm _ _ x

/-- **The divided powers of the generators `F_i`.** -/
theorem restrictedHom_F (i : I) (n : ℕ) :
    restrictedHom hd (RestrictedUq.F (RootDatum.rootLattice C) k⟦X⟧ (vParam k) i n) =
      toLaurent C.toOther.a d (dividedF C.toOther.a d i n) :=
  (restrictedHom_ofLusztigForm hd ⟨_, Uq.dividedPower_F_mem_lusztigForm i n⟩).trans
    ((congrArg (genericHom hd) (Uq.genericEquiv_dividedPower_F C i n)).trans
      (genericHom_dividedF hd i n))

/-- **The divided powers of the generators `E_i`.** -/
theorem restrictedHom_E (i : I) (n : ℕ) :
    restrictedHom hd (RestrictedUq.E (RootDatum.rootLattice C) k⟦X⟧ (vParam k) i n) =
      toLaurent C.toOther.a d (dividedE C.toOther.a d i n) :=
  (restrictedHom_ofLusztigForm hd ⟨_, Uq.dividedPower_E_mem_lusztigForm i n⟩).trans
    ((congrArg (genericHom hd) (Uq.genericEquiv_dividedPower_E C i n)).trans
      (genericHom_dividedE hd i n))

/-- The elements `K_μ`. -/
theorem restrictedHom_K (μ : I →₀ ℤ) :
    restrictedHom hd (RestrictedUq.K (RootDatum.rootLattice C) k⟦X⟧ (vParam k) μ) =
      toLaurent C.toOther.a d (K C.toOther.a d μ) :=
  (restrictedHom_ofLusztigForm hd ⟨_, Uq.K_mem_lusztigForm μ⟩).trans
    ((congrArg (genericHom hd) (Uq.genericEquiv_K C μ)).trans (genericHom_K hd μ))

/-- **The map to `U_ℏ`.**  For the data of a simple Lie algebra there is exactly one homomorphism of
algebras over `k⟦ℏ⟧` from the official restricted quantum group at `v = exp (ℏ / 2)` to `U_ℏ` that
takes the divided powers of the generators `E_i`, `F_i` to their divided powers in `U_ℏ` and each
`K_μ` to `K_μ`. -/
theorem existsUnique_restrictedHom {w : List I} (h : IsStandardData C.toOther d w) :
    ∃! f : RestrictedUq (RootDatum.rootLattice C) k⟦X⟧ (vParam k) →ₐ[k⟦X⟧]
        Canon.FormalQuantumGroup C.toOther.a d,
      (∀ i n, f (RestrictedUq.E _ _ _ i n) = dividedE C.toOther.a d i n) ∧
        (∀ i n, f (RestrictedUq.F _ _ _ i n) = dividedF C.toOther.a d i n) ∧
          ∀ μ, f (RestrictedUq.K _ _ _ μ) = K C.toOther.a d μ := by
  have hinj := h.toLaurent_injective
  have hd : ∀ i, (d i : k) = C.d i := h.coe_scaling
  have hmem (x) : restrictedHom hd x ∈ (toLaurent C.toOther.a d).range := by
    have hx : x ∈ (⊤ : Subalgebra k⟦X⟧
        (RestrictedUq (RootDatum.rootLattice C) k⟦X⟧ (vParam k))) := trivial
    rw [← RestrictedUq.adjoin_generators] at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with (⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨μ, rfl⟩
      · exact ⟨_, (restrictedHom_E hd p.1 p.2).symm⟩
      · exact ⟨_, (restrictedHom_F hd p.1 p.2).symm⟩
      · exact ⟨_, (restrictedHom_K hd μ).symm⟩
    | algebraMap r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let f := (AlgEquiv.ofInjective _ hinj).symm.toAlgHom.comp
    ((restrictedHom hd).codRestrict _ hmem)
  have hf (x) : toLaurent C.toOther.a d (f x) = restrictedHom hd x :=
    congrArg Subtype.val ((AlgEquiv.ofInjective _ hinj).apply_symm_apply ⟨_, hmem x⟩)
  refine ⟨f, ⟨fun i n => hinj ?_, fun i n => hinj ?_, fun μ => hinj ?_⟩, fun g hg => ?_⟩
  · exact (hf _).trans (restrictedHom_E hd i n)
  · exact (hf _).trans (restrictedHom_F hd i n)
  · exact (hf _).trans (restrictedHom_K hd μ)
  · refine RestrictedUq.algHom_ext _ _ _ (fun i n => hinj ?_) (fun i n => hinj ?_)
      fun μ => hinj ?_
    · exact (congrArg _ (hg.1 i n)).trans ((hf _).trans (restrictedHom_E hd i n)).symm
    · exact (congrArg _ (hg.2.1 i n)).trans ((hf _).trans (restrictedHom_F hd i n)).symm
    · exact (congrArg _ (hg.2.2 μ)).trans ((hf _).trans (restrictedHom_K hd μ)).symm

end Published3.Links.FormalDividedPower
