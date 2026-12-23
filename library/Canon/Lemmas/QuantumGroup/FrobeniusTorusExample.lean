/-
The quantum Frobenius functors of a torus: the hypotheses are satisfied.
-/
import Canon.QuantumGroup.LusztigRepBraiding
import Canon.QuantumGroup.LusztigRepLocallyFinite
import Canon.Lemmas.QuantumGroup.FrobeniusInvariants
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorWeight
import Canon.Lemmas.QuantumGroup.LusztigRep.Examples
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The case of a torus

For a torus the quantum Frobenius homomorphism is the composite of the counit and the unit, and
`v ⊗ w ↦ χ (x, y) • w ⊗ v`, for a bicharacter `χ` of the degrees, is a braiding of `Rep_q(T)`.

* `FrobeniusExample.torusBraided`: this braiding.
* `FrobeniusExample.zeta`, `FrobeniusExample.datum`: a cube root of unity and the form
  `B (x, y) = x y` on the weight lattice `ℤ` of `GL₁`.
* `FrobeniusExample.line x`: the one-dimensional object of degree `x`.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

namespace QuantumGroup.FrobeniusExample

open ReductiveDatum LusztigRep

variable {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {q : ℂˣ}
  (χ : Λ →+ Λ →+ Additive ℂˣ)

/-- The value of the bicharacter as a complex number. -/
def coeff (x y : Λ) : ℂ :=
  ((χ x y).toMul : ℂˣ)

omit [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
theorem coeff_ne_zero (x y : Λ) : coeff χ x y ≠ 0 :=
  Units.ne_zero _

omit [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
theorem coeff_add_left (x x' y : Λ) : coeff χ (x + x') y = coeff χ x y * coeff χ x' y := by
  rw [coeff, map_add, AddMonoidHom.add_apply, toMul_add, Units.val_mul]
  rfl

omit [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
theorem coeff_add_right (x y y' : Λ) : coeff χ x (y + y') = coeff χ x y * coeff χ x y' := by
  rw [coeff, map_add, toMul_add, Units.val_mul]
  rfl

/-- The scaled exchange `v ⊗ w ↦ χ (x, y) • w ⊗ v`. -/
def swapScale (X Y : LusztigRep (torus Λ) ℂ q) (c : Λ → Λ → ℂ) :
    X.V ⊗[ℂ] Y.V →ₗ[ℂ] Y.V ⊗[ℂ] X.V :=
  (bidegreeScale Y X fun y x => c x y) ∘ₗ (TensorProduct.comm ℂ X.V Y.V).toLinearMap

theorem swapScale_tmul (X Y : LusztigRep (torus Λ) ℂ q) (c : Λ → Λ → ℂ) {x y : Λ} {v : X.V}
    {w : Y.V} (hv : v ∈ X.weight x) (hw : w ∈ Y.weight y) :
    swapScale X Y c (v ⊗ₜ[ℂ] w) = c x y • w ⊗ₜ[ℂ] v := by
  rw [swapScale, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    bidegreeScale_tmul _ hw hv]

theorem swapScale_mem (X Y : LusztigRep (torus Λ) ℂ q) (c : Λ → Λ → ℂ) (z : Λ)
    (t : (LusztigRep.tensorObj X Y).V) (ht : t ∈ (LusztigRep.tensorObj X Y).weight z) :
    swapScale X Y c t ∈ (LusztigRep.tensorObj Y X).weight z := by
  refine Submodule.tensorGrading_induction
    (p := fun t => swapScale X Y c t ∈ (LusztigRep.tensorObj Y X).weight z)
    (by rw [map_zero]; exact Submodule.zero_mem _) ?_
    (fun _ _ hs ht => by rw [map_add]; exact Submodule.add_mem _ hs ht)
    (fun a _ ht => by rw [map_smul]; exact Submodule.smul_mem _ a ht) ht
  rintro x y rfl v hv w hw
  rw [swapScale_tmul X Y c hv hw, add_comm]
  exact Submodule.smul_mem _ _ (Submodule.tmul_mem_tensorGrading hw hv)

theorem isRepHom_swapScale (X Y : LusztigRep (torus Λ) ℂ q) (c : Λ → Λ → ℂ) :
    Hopf.IsRepHom (LusztigRep.tensorObj X Y).ρ (LusztigRep.tensorObj Y X).ρ (swapScale X Y c) := by
  refine Hopf.isRepHom_of_adjoin_eq_top (RestrictedUq.adjoin_generators (torus Λ).latticeDatum ℂ q)
    fun a ha => ?_
  rcases ha with (⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩
  · exact i.elim0
  · exact i.elim0
  · refine tensor_linearMap_ext fun x y v hv w hw => ?_
    have h1 : v ⊗ₜ[ℂ] w ∈ (LusztigRep.tensorObj X Y).weight (x + y) :=
      Submodule.tmul_mem_tensorGrading hv hw
    have h2 : swapScale X Y c (v ⊗ₜ[ℂ] w) ∈ (LusztigRep.tensorObj Y X).weight (x + y) :=
      swapScale_mem X Y c _ _ h1
    exact (congrArg (swapScale X Y c) ((LusztigRep.tensorObj X Y).K_apply μ _ _ h1)).trans
      ((map_smul _ _ _).trans ((LusztigRep.tensorObj Y X).K_apply μ _ _ h2).symm)

/-- The braiding isomorphism of two objects. -/
def torusBraiding (X Y : LocallyFiniteLusztigRep (torus Λ) ℂ q) : X ⊗ Y ≅ Y ⊗ X :=
  ObjectProperty.isoMk _
    (LusztigRep.isoOfLinearEquiv (X := LusztigRep.tensorObj X.obj Y.obj) (Y := LusztigRep.tensorObj Y.obj X.obj)
      (LinearEquiv.ofLinearMap (swapScale X.obj Y.obj (coeff χ))
        (swapScale Y.obj X.obj fun y x => (coeff χ x y)⁻¹)
        (tensor_linearMap_ext fun y x w hw v hv => by
          change swapScale X.obj Y.obj _ (swapScale Y.obj X.obj _ (w ⊗ₜ[ℂ] v)) = w ⊗ₜ[ℂ] v
          rw [swapScale_tmul _ _ _ hw hv, map_smul,
            swapScale_tmul _ _ _ hv hw, smul_smul, inv_mul_cancel₀ (coeff_ne_zero χ x y), one_smul])
        (tensor_linearMap_ext fun x y v hv w hw => by
          change swapScale Y.obj X.obj _ (swapScale X.obj Y.obj _ (v ⊗ₜ[ℂ] w)) = v ⊗ₜ[ℂ] w
          rw [swapScale_tmul _ _ _ hv hw, map_smul,
            swapScale_tmul _ _ _ hw hv, smul_smul, mul_inv_cancel₀ (coeff_ne_zero χ x y), one_smul]))
      (isRepHom_swapScale _ _ _) (fun z t ht => swapScale_mem _ _ _ z t ht)
      (fun z t ht => swapScale_mem _ _ _ z t ht))

/-- The braiding of `Rep_q(T)` by a bicharacter. -/
@[instance_reducible]
def torusBraided : BraidedCategory (LocallyFiniteLusztigRep (torus Λ) ℂ q) where
  braiding := torusBraiding χ
  braiding_naturality_right X Y Z f := ObjectProperty.hom_ext _ (LusztigRep.hom_ext
    (tensor_linearMap_ext fun x y v hv w hw => by
      change swapScale X.obj Z.obj (coeff χ) (v ⊗ₜ[ℂ] f.hom.1 w) =
        TensorProduct.map f.hom.1 LinearMap.id (swapScale X.obj Y.obj (coeff χ) (v ⊗ₜ[ℂ] w))
      rw [swapScale_tmul _ _ _ hv hw, swapScale_tmul _ _ _ hv (f.hom.2.2 y w hw), map_smul]
      rfl))
  braiding_naturality_left {X Y} f Z := ObjectProperty.hom_ext _ (LusztigRep.hom_ext
    (tensor_linearMap_ext fun x y v hv w hw => by
      change swapScale Y.obj Z.obj (coeff χ) (f.hom.1 v ⊗ₜ[ℂ] w) =
        TensorProduct.map LinearMap.id f.hom.1 (swapScale X.obj Z.obj (coeff χ) (v ⊗ₜ[ℂ] w))
      rw [swapScale_tmul _ _ _ hv hw, swapScale_tmul _ _ _ (f.hom.2.2 x v hv) hw, map_smul]
      rfl))
  hexagon_forward X Y Z := ObjectProperty.hom_ext _ (LusztigRep.hom_ext
    (TensorProduct.ext (tensor_linearMap_ext fun x y v hv w hw =>
      Z.obj.linearMap_ext fun z u hu => by
        change TensorProduct.assoc ℂ Y.obj.V Z.obj.V X.obj.V
            (swapScale X.obj (LusztigRep.tensorObj Y.obj Z.obj) (coeff χ)
              (v ⊗ₜ[ℂ] (w ⊗ₜ[ℂ] u))) =
          TensorProduct.map LinearMap.id (swapScale X.obj Z.obj (coeff χ))
            (TensorProduct.assoc ℂ Y.obj.V X.obj.V Z.obj.V
              (swapScale X.obj Y.obj (coeff χ) (v ⊗ₜ[ℂ] w) ⊗ₜ[ℂ] u))
        rw [swapScale_tmul X.obj (LusztigRep.tensorObj Y.obj Z.obj) _ hv
          (Submodule.tmul_mem_tensorGrading hw hu), swapScale_tmul _ _ _ hv hw,
          coeff_add_right]
        refine ((TensorProduct.assoc ℂ Y.obj.V Z.obj.V X.obj.V).map_smul _ _).trans ?_
        change (coeff χ x y * coeff χ x z) • (w ⊗ₜ[ℂ] (u ⊗ₜ[ℂ] v)) = _
        rw [← TensorProduct.smul_tmul']
        change _ = ((TensorProduct.map LinearMap.id (swapScale X.obj Z.obj (coeff χ))).comp
          (TensorProduct.assoc ℂ Y.obj.V X.obj.V Z.obj.V).toLinearMap)
            (coeff χ x y • ((w ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] u))
        rw [LinearMap.map_smul, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
          TensorProduct.map_tmul, LinearMap.id_apply, swapScale_tmul _ _ _ hv hu,
          TensorProduct.tmul_smul, smul_smul])))
  hexagon_reverse X Y Z := ObjectProperty.hom_ext _ (LusztigRep.hom_ext
    (TensorProduct.ext (X.obj.linearMap_ext fun x v hv =>
      tensor_linearMap_ext fun y z w hw u hu => by
        change (TensorProduct.assoc ℂ Z.obj.V X.obj.V Y.obj.V).symm
            (swapScale (LusztigRep.tensorObj X.obj Y.obj) Z.obj (coeff χ)
              ((v ⊗ₜ[ℂ] w) ⊗ₜ[ℂ] u)) =
          TensorProduct.map (swapScale X.obj Z.obj (coeff χ)) LinearMap.id
            ((TensorProduct.assoc ℂ X.obj.V Z.obj.V Y.obj.V).symm
              (v ⊗ₜ[ℂ] swapScale Y.obj Z.obj (coeff χ) (w ⊗ₜ[ℂ] u)))
        rw [swapScale_tmul (LusztigRep.tensorObj X.obj Y.obj) Z.obj _
          (Submodule.tmul_mem_tensorGrading hv hw) hu, swapScale_tmul _ _ _ hw hu,
          coeff_add_left]
        refine ((TensorProduct.assoc ℂ Z.obj.V X.obj.V Y.obj.V).symm.map_smul _ _).trans ?_
        change (coeff χ x z * coeff χ y z) • ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w) = _
        rw [TensorProduct.tmul_smul]
        change _ = ((TensorProduct.map (swapScale X.obj Z.obj (coeff χ)) LinearMap.id).comp
          (TensorProduct.assoc ℂ X.obj.V Z.obj.V Y.obj.V).symm.toLinearMap)
            (coeff χ y z • (v ⊗ₜ[ℂ] (u ⊗ₜ[ℂ] w)))
        rw [LinearMap.map_smul, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
          TensorProduct.map_tmul, LinearMap.id_apply, swapScale_tmul _ _ _ hv hu,
          ← TensorProduct.smul_tmul', smul_smul, mul_comm])))

theorem torusBraided_braiding_apply (X Y : LocallyFiniteLusztigRep (torus Λ) ℂ q) :
    (torusBraided (q := q) χ).braiding X Y = torusBraiding χ X Y :=
  rfl

/-- The cube root of unity `exp (2πi/3)`. -/
def zeta : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 3)) (Complex.exp_ne_zero _)

theorem orderOf_zeta : orderOf zeta = 3 := by
  rw [← orderOf_units, zeta, Units.val_mk0]
  have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  rw [Nat.cast_ofNat] at h
  exact h.eq_orderOf.symm

theorem isFrobeniusOrder_zeta : (torus ℤ).IsFrobeniusOrder zeta :=
  ⟨by rw [orderOf_zeta]; norm_num, by rw [orderOf_zeta]; decide, fun i => i.elim0⟩

theorem isQuantumFrobenius_torus :
    (torus Λ).IsQuantumFrobenius q ((torus Λ).quantumFrobenius q) :=
  ⟨fun i => i.elim0, fun i => i.elim0⟩

/-- The form `B (x, y) = x y` on the weights of `GL₁`, with `q^(1/1) = q`. -/
def datum : RibbonDatum (torus ℤ) ℂ zeta where
  denom := 1
  denom_ne_zero := one_ne_zero
  form := AddMonoidHom.mul
  form_symm x y := mul_comm x y
  form_root _ i := i.elim0
  qRoot := zeta
  qRoot_zpow := zpow_one _
  parity := 0
  parity_root i := i.elim0

theorem datum_qRoot_pow : datum.qRoot ^ orderOf zeta = 1 :=
  pow_orderOf_eq_one _

/-- The one-dimensional object of degree `x` of `Rep_q(GL₁)`. -/
def line (x : ℤ) : LocallyFiniteLusztigRep (torus ℤ) ℂ zeta :=
  ⟨LusztigRep.ofCharacter (torus ℤ) ℂ zeta (x := x) (fun i => i.elim0) ℂ,
    fun _ => ⟨⊤, Submodule.mem_top, inferInstanceAs (Module.Finite ℂ (⊤ : Submodule ℂ ℂ)),
      fun _ _ _ => Submodule.mem_top,
      by simp only [top_inf_eq]; exact (LusztigRep.iSup_weight _).ge⟩⟩

theorem line_mem_weight (x : ℤ) (c : (line x).obj.V) : c ∈ (line x).obj.weight x := by
  have h : singleDegree ℂ ℂ x x = ⊤ := singleDegree_self ℂ ℂ x
  exact (SetLike.ext_iff.1 h c).2 trivial

/-- The invariants of the small quantum group in the object of degree `x` are zero when `3` does
not divide `x`. -/
theorem eq_zero_of_mem_smallInvariants_line {x : ℤ} (hx : ¬ (3 : ℤ) ∣ x) {c : (line x).obj.V}
    (hc : c ∈ (line x).obj.smallInvariants) : c = 0 := by
  by_contra h0
  obtain ⟨y, hy⟩ := LusztigRep.exists_eq_nsmul_of_mem_smallInvariants hc (line_mem_weight x c) h0
  rw [orderOf_zeta, nsmul_eq_mul] at hy
  exact hx ⟨y, hy⟩

end QuantumGroup.FrobeniusExample

end
