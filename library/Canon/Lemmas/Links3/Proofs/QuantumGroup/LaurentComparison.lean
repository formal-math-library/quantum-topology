/-
The two homomorphisms from a quantum group over the Laurent series to the h-adic quantum group.
-/
import Canon.Bridge.Proofs.QuantumGroup.Generic
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalQuantumGroup
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.GenericImage
import Canon.Published3.QuantumGroup.ComparisonMaps

/-!
# The comparison of a quantum group over the Laurent series with the `h`-adic one

A proof in the library maps the quantum group over the field of Laurent series, at
`v = e^{ℏ / 2}`, to the `ℏ`-adic quantum group with `ℏ` inverted. The official comparison map does
the same over the field of fractions of the power series. Both quantum groups and both fields agree,
and the two homomorphisms correspond to each other.

## Main definitions and results

* `Published3.Links.LaurentComparison.fieldEquiv`: Laurent series are fractions of power series.
* `Published3.Links.LaurentComparison.extensionEquiv`: the two versions of the `ℏ`-adic quantum
  group with `ℏ` inverted.
* `Published3.Links.LaurentComparison.extensionEquiv_laurentHom`: the two homomorphisms agree.
-/

noncomputable section

open PowerSeries QuantumGroup TensorProduct

namespace Published3.Links.LaurentComparison

open Canon.FormalQuantumGroup (LaurentExtension genericParam laurentHom toLaurent)
open QuantumGroup.UhB (halfParameter)

variable (k : Type*) [Field k]

/-- The Laurent series are the fractions of power series. -/
def fieldEquiv : LaurentSeries k ≃ₐ[k⟦X⟧] FractionRing k⟦X⟧ :=
  (FractionRing.algEquiv k⟦X⟧ (LaurentSeries k)).symm

variable [Algebra ℚ k]

/-- The parameter `e^{ℏ / 2}` is the same in both fields. -/
theorem map_genericParam :
    Units.map ((fieldEquiv k : LaurentSeries k →+* FractionRing k⟦X⟧) :
      LaurentSeries k →* FractionRing k⟦X⟧) (genericParam k) = UhB.qFrac k (halfParameter k) := by
  have h : Canon.QuantumGroup.formalExp (algebraMap ℚ k (1 / 2) * 1) =
      UhB.q k (halfParameter k) := by
    refine Units.ext ?_
    rw [UhB.q_val, halfParameter, mul_one, mul_comm, ← smul_eq_C_mul, ← rescale_eq_subst]
    rfl
  refine Units.ext ?_
  rw [UhB.qFrac, ← h]
  exact (fieldEquiv k).commutes _

/-- The parameter of the official comparison map is not zero. -/
theorem constantCoeff_halfParameter : constantCoeff (halfParameter k) ≠ 0 := by
  have := algebraRat.charZero k
  simp [halfParameter]

variable {k} {I : Type*}

/-- Two homomorphisms from a quantum group that agree at the `K_α` of the simple roots agree at all
`K_γ`. -/
theorem apply_K_eq {D : Canon.CartanDatum I} {F : Type*} [Field F] {q : Fˣ} {A : Type*} [Ring A]
    [Algebra F A] {φ ψ : Canon.QuantumGroup D.rootLattice q →ₐ[F] A}
    (h : ∀ i, φ (Canon.QuantumGroup.K (Finsupp.single i 1)) =
      ψ (Canon.QuantumGroup.K (Finsupp.single i 1))) (γ : I →₀ ℤ) :
    φ (Canon.QuantumGroup.K γ) = ψ (Canon.QuantumGroup.K γ) := by
  let f (φ : Canon.QuantumGroup D.rootLattice q →ₐ[F] A) : (I →₀ ℤ) →+ Additive A :=
    { toFun := fun γ => Additive.ofMul (φ (Canon.QuantumGroup.K γ))
      map_zero' := by simp
      map_add' := fun γ δ => by
        rw [← Canon.QuantumGroup.K_mul_K, map_mul]
        rfl }
  have e : f φ = f ψ := Finsupp.addHom_ext' fun i => AddMonoidHom.ext_int (h i)
  exact DFunLike.congr_fun e γ

variable {C : CartanDatum I} {d : I → kˣ} (hd : ∀ i, (d i : k) = C.d i)

/-- The two versions of the `ℏ`-adic quantum group with `ℏ` inverted agree. -/
def extensionEquiv : LaurentExtension C.toOther.a d ≃ₐ[k⟦X⟧]
    FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C (halfParameter k) :=
  Algebra.TensorProduct.congr (fieldEquiv k) (FormalQuantumGroup.equiv C d hd)

/-- The isomorphism restricts to that of the `ℏ`-adic quantum groups. -/
theorem extensionEquiv_toLaurent (x : Canon.FormalQuantumGroup C.toOther.a d) :
    extensionEquiv hd (toLaurent C.toOther.a d x) =
      Hadic.fracMk k (UhB k C (halfParameter k)) (FormalQuantumGroup.equiv C d hd x) := by
  change fieldEquiv k 1 ⊗ₜ[k⟦X⟧] FormalQuantumGroup.equiv C d hd x = _
  rw [map_one]
  rfl

/-- The isomorphism is semilinear. -/
theorem extensionEquiv_algebraMap (r : LaurentSeries k) :
    extensionEquiv hd (algebraMap _ (LaurentExtension C.toOther.a d) r) =
      algebraMap (FractionRing k⟦X⟧) _ (fieldEquiv k r) := by
  change fieldEquiv k r ⊗ₜ[k⟦X⟧] FormalQuantumGroup.equiv C d hd 1 = _
  rw [map_one]
  rfl

variable (C k) in
/-- The official comparison map, on the quantum group of the proof. -/
def official : Canon.QuantumGroup C.toOther.rootLattice (genericParam k) →+*
    FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C (halfParameter k) :=
  (laurentComparison k C (halfParameter k) (constantCoeff_halfParameter k)).toRingHom.comp
    ((changeGroundField (fieldEquiv k : LaurentSeries k →+* FractionRing k⟦X⟧)
      (map_genericParam k) (RootDatum.rootLattice C)).comp
        (Uq.otherEquiv C (genericParam k)).symm.toRingEquiv.toRingHom)

/-- The official comparison map of the official quantum group. -/
theorem official_otherEquiv (x : Uq (LaurentSeries k) (genericParam k) (RootDatum.rootLattice C)) :
    official k C (Uq.otherEquiv C (genericParam k) x) =
      laurentComparison k C (halfParameter k) (constantCoeff_halfParameter k)
        (changeGroundField (fieldEquiv k : LaurentSeries k →+* FractionRing k⟦X⟧)
          (map_genericParam k) (RootDatum.rootLattice C) x) := by
  change laurentComparison k C _ _ (changeGroundField _ _ _
    ((Uq.otherEquiv C (genericParam k)).symm (Uq.otherEquiv C (genericParam k) x))) = _
  rw [AlgEquiv.symm_apply_apply]

/-- The official comparison map takes `E_i` to `E_i`. -/
theorem official_E (i : I) : official k C (Canon.QuantumGroup.E i) =
    Hadic.fracMk k (UhB k C (halfParameter k)) (UhB.E k C (halfParameter k) i) := by
  rw [← Uq.otherEquiv_E, official_otherEquiv, changeGroundField, Uq.fieldChange_E]
  exact UhB.ofUq_E _ i

/-- The official comparison map takes `F_i` to `F_i`. -/
theorem official_F (i : I) : official k C (Canon.QuantumGroup.F i) =
    Hadic.fracMk k (UhB k C (halfParameter k)) (UhB.F k C (halfParameter k) i) := by
  rw [← Uq.otherEquiv_F, official_otherEquiv, changeGroundField, Uq.fieldChange_F]
  exact UhB.ofUq_F _ i

/-- The official comparison map takes `K_i` to `K_i`. -/
theorem official_K (i : I) : official k C (Canon.QuantumGroup.K (Finsupp.single i 1)) =
    Hadic.fracMk k (UhB k C (halfParameter k)) (UhB.K k C (halfParameter k) i) := by
  rw [← Uq.otherEquiv_K, official_otherEquiv, changeGroundField, Uq.fieldChange_K]
  exact UhB.ofUq_K_single _ i

/-- The official comparison map is semilinear. -/
theorem official_algebraMap (r : LaurentSeries k) :
    official k C (algebraMap _ _ r) = algebraMap (FractionRing k⟦X⟧) _ (fieldEquiv k r) := by
  rw [← (Uq.otherEquiv C (genericParam k)).commutes r, official_otherEquiv, changeGroundField,
    Algebra.algebraMap_eq_smul_one, Uq.fieldChange_smul, map_one, map_smul, map_one,
    Algebra.algebraMap_eq_smul_one]
  rfl

variable [Fintype I] [DecidableEq I] [CharZero k]

/-- **The comparison maps agree.** The isomorphisms of the quantum groups and of their extensions
take the homomorphism of the proof to the official one. -/
theorem extensionEquiv_laurentHom
    (x : Canon.QuantumGroup C.toOther.rootLattice (genericParam k)) :
    extensionEquiv hd (laurentHom hd x) =
      laurentComparison k C (halfParameter k) (constantCoeff_halfParameter k)
        (changeGroundField (fieldEquiv k : LaurentSeries k →+* FractionRing k⟦X⟧)
          (map_genericParam k) (RootDatum.rootLattice C)
          ((Uq.otherEquiv C (genericParam k)).symm x)) := by
  let ψ : Canon.QuantumGroup C.toOther.rootLattice (genericParam k) →ₐ[LaurentSeries k]
      LaurentExtension C.toOther.a d :=
    { (extensionEquiv hd).symm.toRingEquiv.toRingHom.comp (official k C) with
      commutes' := fun r => (AlgEquiv.symm_apply_eq _).2
        ((official_algebraMap r).trans (extensionEquiv_algebraMap hd r).symm) }
  have hψ : ∀ y z, extensionEquiv hd y = official k C z → y = ψ z := fun _ _ h =>
    (extensionEquiv hd).eq_symm_apply.2 h
  have h : laurentHom hd = ψ := by
    refine Canon.QuantumGroup.algHom_ext (fun i => hψ _ _ ?_) (fun i => hψ _ _ ?_)
      (apply_K_eq fun i => hψ _ _ ?_)
    · refine (congrArg _ (Canon.QuantumGroup.lift_E _ _ _ _ i)).trans ?_
      rw [extensionEquiv_toLaurent, official_E, FormalQuantumGroup.equiv_E]
    · refine (congrArg _ (Canon.QuantumGroup.lift_F _ _ _ _ i)).trans ?_
      rw [extensionEquiv_toLaurent, official_F, FormalQuantumGroup.equiv_F]
    · refine (congrArg _ (Canon.QuantumGroup.lift_K _ _ _ _ _)).trans ?_
      rw [extensionEquiv_toLaurent, official_K, Canon.FormalQuantumGroup.K_single_one,
        FormalQuantumGroup.equiv_kSeries]
  rw [h]
  exact (extensionEquiv hd).apply_symm_apply _

end Published3.Links.LaurentComparison
