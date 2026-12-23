/-
The comparison map from the generic quantum group to the h-adic quantum group.
-/
import Canon.Lemmas.QuantumGroup.OfUq.FieldChange
import Canon.Lemmas.QuantumGroup.OfUq.Injective
import Canon.Lemmas.QuantumGroup.UhBraid.Rational
import Canon.Lemmas.QuantumGroup.UhIntegral.DividedMonomial
import Canon.QuantumGroup.BraidAutomorphism

/-!
# From the generic quantum group to the `h`-adic one

Let `k` be a field of characteristic zero, `C` a Cartan datum of finite type and `t` a power series
with nonzero constant coefficient.  The generic quantum group is the one over the field `ℚ(X)` at
the parameter `v = X⁻¹`.  The homomorphism of fields from `ℚ(X)` to the field of fractions of
`k⟦X⟧` with `v ↦ e^{t h}` gives an injective ring homomorphism from it to the extension of scalars
of `U_h(𝔤)`, which sends generators to generators and is compatible with the braid operators.

## Main definitions

* `Published3.UhB.ofGeneric k C t ht`: the ring homomorphism.
-/

noncomputable section

namespace Published3.UhB

open PowerSeries TensorProduct _root_.QuantumGroup

section Map

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}
  (ht : constantCoeff t ≠ 0)

variable (k C t) in
/-- The ring homomorphism from the generic quantum group, at the parameter `v = X⁻¹` over `ℚ(X)`,
to the extension of scalars of `U_h(𝔤)` that sends `v` to `e^{t h}` and the generators to the
generators. -/
def ofGeneric : Uq (RatFunc ℚ) LusztigFree.vParameter (RootDatum.rootLattice C) →+*
    FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t :=
  (UhB.ofUq k C t ht).toRingHom.comp
    (Uq.fieldChange (UhB.genericHom k t ht) LusztigFree.vParameter (UhB.qFrac k t)
      (RootDatum.rootLattice C) (UhB.map_genericHom_vParameter ht))

/-- The comparison map is semilinear. -/
theorem ofGeneric_smul (c : RatFunc ℚ)
    (x : Uq (RatFunc ℚ) LusztigFree.vParameter (RootDatum.rootLattice C)) :
    ofGeneric k C t ht (c • x) = UhB.genericHom k t ht c • ofGeneric k C t ht x :=
  UhB.ofUq_comp_fieldChange_smul _ ht c x

/-- The comparison map sends `E_i` to `1 ⊗ E_i`. -/
theorem ofGeneric_E (i : I) :
    ofGeneric k C t ht (Uq.E _ _ _ i) = Hadic.fracMk k (UhB k C t) (UhB.E k C t i) :=
  UhB.ofUq_comp_fieldChange_E _ ht i

/-- The comparison map sends `F_i` to `1 ⊗ F_i`. -/
theorem ofGeneric_F (i : I) :
    ofGeneric k C t ht (Uq.F _ _ _ i) = Hadic.fracMk k (UhB k C t) (UhB.F k C t i) :=
  UhB.ofUq_comp_fieldChange_F _ ht i

/-- The comparison map from the quantum group over the field of fractions sends `K_γ` to
`1 ⊗ K_γ`. -/
theorem ofUq_K (γ : I →₀ ℤ) :
    UhB.ofUq k C t ht (Uq.K _ _ _ γ) =
      Hadic.fracMk k (UhB k C t) (UhB.rootK k C t γ : UhB k C t) := by
  let f : (I →₀ ℤ) →+ Additive (FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t) :=
    { toFun := fun μ => Additive.ofMul (UhB.ofUq k C t ht (Uq.K _ _ _ μ))
      map_zero' := by rw [Uq.K_zero, map_one]; rfl
      map_add' := fun μ ν => by rw [← Uq.K_mul_K, map_mul]; rfl }
  let g : (I →₀ ℤ) →+ Additive (FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t) :=
    { toFun := fun μ => Additive.ofMul
        (Hadic.fracMk k (UhB k C t) (UhB.rootK k C t μ : UhB k C t))
      map_zero' := by rw [UhB.rootK_lattice_zero, Units.val_one, map_one]; rfl
      map_add' := fun μ ν => by rw [UhB.rootK_lattice_add, Units.val_mul, map_mul]; rfl }
  have h : f = g := by
    refine Finsupp.addHom_ext' fun i => AddMonoidHom.ext_int ?_
    refine congrArg Additive.ofMul ?_
    rw [Finsupp.singleAddHom_apply, UhB.rootK_lattice_single, zpow_one]
    exact UhB.ofUq_K_single ht i
  exact congrArg Additive.toMul (DFunLike.congr_fun h γ)

/-- The comparison map sends `K_γ` to `1 ⊗ K_γ`. -/
theorem ofGeneric_K (γ : I →₀ ℤ) :
    ofGeneric k C t ht (Uq.K _ _ _ γ) =
      Hadic.fracMk k (UhB k C t) (UhB.rootK k C t γ : UhB k C t) := by
  rw [ofGeneric, RingHom.comp_apply, Uq.fieldChange_K]
  exact ofUq_K ht γ

end Map

section Monomial

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] [Algebra ℚ k] {C : CartanDatum I}
  {t : k⟦X⟧} (ht : constantCoeff t ≠ 0) (w : List I) (n : Fin w.length → ℕ)

/-- The comparison map from the quantum group over the field of fractions carries the monomials
`E^(n)` of a word to the monomials `E^(n)`. -/
theorem ofUq_posDividedMonomial :
    UhB.ofUq k C t ht (Uq.posDividedMonomial _ _ C w n) =
      Hadic.fracMk k (UhB k C t) (UhB.posDividedMonomial k C t w n) :=
  (UhB.map_pbwDividedE_eq k C t (Hadic.fracMk k (UhB k C t)) (UhB.ofUq k C t ht) _ _ _ _ _ _ _ _
    (fun i => (UhB.ofUq_E ht i).symm) (fun i => (UhB.ofUq_F ht i).symm)
    (fun i => (UhB.ofUq_K_single ht i).symm) (fun i => (UhB.ofUq_K_single_neg ht i).symm) w n).symm

/-- The comparison map from the quantum group over the field of fractions carries the monomials
`F^(n)` of a word to the monomials `F^(n)`. -/
theorem ofUq_negDividedMonomial :
    UhB.ofUq k C t ht (Uq.negDividedMonomial _ _ C w n) =
      Hadic.fracMk k (UhB k C t) (UhB.negDividedMonomial k C t w n) :=
  (UhB.map_pbwDividedF_eq k C t (Hadic.fracMk k (UhB k C t)) (UhB.ofUq k C t ht) _ _ _ _ _ _ _ _
    (fun i => (UhB.ofUq_E ht i).symm) (fun i => (UhB.ofUq_F ht i).symm)
    (fun i => (UhB.ofUq_K_single ht i).symm) (fun i => (UhB.ofUq_K_single_neg ht i).symm) w n).symm

/-- The comparison map carries the monomials `E^(n)` of a word to the monomials `E^(n)`. -/
theorem ofGeneric_posDividedMonomial :
    ofGeneric k C t ht (Uq.posDividedMonomial _ _ C w n) =
      Hadic.fracMk k (UhB k C t) (UhB.posDividedMonomial k C t w n) :=
  UhB.ofUq_fieldChange_posDividedMonomial ht w n

/-- The comparison map carries the monomials `F^(n)` of a word to the monomials `F^(n)`. -/
theorem ofGeneric_negDividedMonomial :
    ofGeneric k C t ht (Uq.negDividedMonomial _ _ C w n) =
      Hadic.fracMk k (UhB k C t) (UhB.negDividedMonomial k C t w n) :=
  UhB.ofUq_fieldChange_negDividedMonomial ht w n

end Monomial

section Braid

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [Algebra ℚ k]
  {C : CartanDatum I} {t : k⟦X⟧} (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)

include hC in
/-- The comparison map is injective. -/
theorem ofGeneric_injective : Function.Injective (ofGeneric k C t ht) :=
  UhB.ofUq_comp_fieldChange_injective _ hC ht

/-- The change of the ground field of a quantum group is compatible with the braid operators. -/
theorem fieldChange_braid {K₀ K : Type*} [Field K₀] [Field K] {σ : K₀ →+* K} {q₀ : K₀ˣ} {q : Kˣ}
    (hσ : Units.map (σ : K₀ →* K) q₀ = q) (hq₀ : ∀ n : ℕ, n ≠ 0 → q₀ ^ n ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) (x : Uq K₀ q₀ (RootDatum.rootLattice C)) :
    Uq.fieldChange σ q₀ q (RootDatum.rootLattice C) hσ (Uq.braid K₀ q₀ hC hq₀ i x) =
      Uq.braid K q hC hq i (Uq.fieldChange σ q₀ q (RootDatum.rootLattice C) hσ x) := by
  have key : (Uq.fieldChange σ q₀ q (RootDatum.rootLattice C) hσ).comp
        (Uq.braid K₀ q₀ hC hq₀ i : _ →+* _) =
      (Uq.braid K q hC hq i : _ →+* _).comp
        (Uq.fieldChange σ q₀ q (RootDatum.rootLattice C) hσ) := by
    refine Uq.ringHom_ext_rootLattice_of_semilinear σ (fun c y => ?_) (fun c y => ?_)
      (fun j => ?_) (fun j => ?_) fun j => ?_
    · simp only [RingHom.comp_apply, RingHom.coe_coe, map_smul, Uq.fieldChange_smul]
    · simp only [RingHom.comp_apply, RingHom.coe_coe, map_smul, Uq.fieldChange_smul]
    · have h := Uq.rootVectorE_eq_braidWord hC hq₀ [i, j] 1
      have h' := Uq.rootVectorE_eq_braidWord hC hq [i, j] 1
      have h2 := Uq.fieldChange_rootVectorE (R := RootDatum.rootLattice C) hσ hq₀
        (fun l => Finsupp.single l 1) (fun l => Finsupp.single l (-1)) [i, j] 1
      rw [h, h'] at h2
      simpa using h2
    · have h := Uq.rootVectorF_eq_braidWord hC hq₀ [i, j] 1
      have h' := Uq.rootVectorF_eq_braidWord hC hq [i, j] 1
      have h2 := Uq.fieldChange_rootVectorF (R := RootDatum.rootLattice C) hσ hq₀
        (fun l => Finsupp.single l 1) (fun l => Finsupp.single l (-1)) [i, j] 1
      rw [h, h'] at h2
      simpa using h2
    · simp
  exact DFunLike.congr_fun key x

/-- The comparison map is compatible with the braid operators. -/
theorem ofGeneric_braid (i : I)
    (x : Uq (RatFunc ℚ) LusztigFree.vParameter (RootDatum.rootLattice C)) :
    ofGeneric k C t ht (Uq.braid _ _ hC LusztigAlgebraB.inv_mk0_X_pow_ne_one i x) =
      Hadic.fracMap k (UhB.braidHom k C t hC ht i) (ofGeneric k C t ht x) := by
  refine Eq.trans (congrArg (UhB.ofUq k C t ht) (fieldChange_braid hC _ _
    (UhB.qFrac_pow_ne_one k t ht) i x)) ?_
  rw [Uq.braid_apply]
  exact (UhB.fracMap_braidHom_ofUq hC ht i _).symm

/-- The braid automorphism `T_i` of `U_h(𝔤)` carries the image of an element `x` of the generic
quantum group to that of `T_i x`. -/
theorem ofGeneric_braid_eq_iff (i : I)
    (x : Uq (RatFunc ℚ) LusztigFree.vParameter (RootDatum.rootLattice C)) (y : UhB k C t) :
    ofGeneric k C t ht (Uq.braid _ _ hC LusztigAlgebraB.inv_mk0_X_pow_ne_one i x) =
        Hadic.fracMk k (UhB k C t) (UhB.braidAut k C t hC ht i y) ↔
      ofGeneric k C t ht x = Hadic.fracMk k (UhB k C t) y := by
  have h : UhB.braidAut k C t hC ht i = UhB.braidEquiv k C t hC ht i :=
    (UhB.existsUnique_isBraidAut k C t hC ht i).unique
      (UhB.existsUnique_isBraidAut k C t hC ht i).choose_spec.1
      ⟨fun j => UhB.braidHom_H hC ht i j, UhB.braidHom_E_self hC ht i,
        UhB.braidHom_F_self hC ht i, fun j hj => UhB.braidHom_E_of_ne hC ht hj,
        fun j hj => UhB.braidHom_F_of_ne hC ht hj⟩
  have hinj : Function.Injective (Hadic.fracMap k (UhB.braidHom k C t hC ht i)) := by
    refine Function.LeftInverse.injective (g := Hadic.fracMap k (UhB.braidHomInv k C t hC ht i))
      fun z => ?_
    rw [← UhB.fracMap_comp_apply, UhB.braidHomInv_comp_braidHom, Hadic.fracMap,
      Algebra.TensorProduct.map_id, AlgHom.id_apply]
  rw [ofGeneric_braid, h, UhB.braidEquiv_apply, ← Hadic.fracMap_fracMk]
  exact hinj.eq_iff

end Braid

end Published3.UhB

end
