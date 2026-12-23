import Canon.Lemmas.Supplements.Mellit.Koszul
import Canon.Lemmas.Soergel.Hochschild
import Canon.Lemmas.Soergel.MellitExtGroups

/-!
# Mellit's Hochschild cohomology by alternating maps

A bimodule map from `Λ^p V ⊗ R ⊗_{R^S} R` to a complex `M` of bimodules only takes values on which
the symmetric polynomials act alike from both sides, so it is an alternating `p`-linear map from `V`
to these elements. So Mellit's Hochschild cohomology is the cohomology of the complex of these
alternating maps.

## Main definitions

* `Supplements.Mellit.cohomologyEquiv M a j b`: the isomorphism of the cohomology of the complex
  of alternating maps with Mellit's Hochschild cohomology.

## Main results

* `Supplements.Mellit.hochschildMap_cohomologyEquiv`: it is compatible with the maps that the
  differential of `M` induces.
-/

open TensorProduct Soergel Soergel.BimoduleComplex

noncomputable section

namespace Supplements.Mellit

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-- The left multiplication by a polynomial preserves the balanced part. -/
theorem lact_mem_balancedPart (f : MvPolynomial (Fin n) k) {m : M.carrier}
    (hm : m ∈ M.balancedPart) : lact M f m ∈ M.balancedPart :=
  M.map_mem_balancedPart (lact M f)
    (fun i m => (comp_lact M M (M.xl i) (fun j => M.xl_comm_apply i j) f m).symm)
    (fun i m => (comp_lact M M (M.xr i) (fun j m => (M.xl_xr_comm_apply j i m).symm) f m).symm) hm

/-- The right multiplication by a polynomial preserves the balanced part. -/
theorem ract_mem_balancedPart (f : MvPolynomial (Fin n) k) {m : M.carrier}
    (hm : m ∈ M.balancedPart) : ract M f m ∈ M.balancedPart :=
  M.map_mem_balancedPart (ract M f)
    (fun i m => (comp_ract M M (M.xl i) (fun j => M.xl_xr_comm_apply i j) f m).symm)
    (fun i m => (comp_ract M M (M.xr i) (fun j => M.xr_comm_apply i j) f m).symm) hm

/-- The action of `R ⊗_{R^S} R` on the balanced part: the tensor `f ⊗ g` acts by `m ↦ f m g`. -/
def balancedPartAction : BimoduleRing k n →+* Module.End k M.balancedPart :=
  Subalgebra.tensorLift _
    { toFun f := (lact M f).restrict fun _ => lact_mem_balancedPart M f
      map_one' := by ext; simp
      map_mul' f g := by ext; simp
      map_zero' := by ext; simp
      map_add' f g := by ext; simp }
    { toFun f := (ract M f).restrict fun _ => ract_mem_balancedPart M f
      map_one' := by ext; simp
      map_mul' f g := by ext; simp
      map_zero' := by ext; simp
      map_add' f g := by ext; simp }
    (fun f g => LinearMap.ext fun m => Subtype.ext (comp_lact M M (ract M g)
      (fun i m => (comp_ract M M (M.xl i) (M.xl_xr_comm_apply i) g m).symm) f m).symm)
    fun _ hf => LinearMap.ext fun m => Subtype.ext (m.2 _ hf)

/-- The balanced part is a module over `R ⊗_{R^S} R`. -/
abbrev bimoduleRingModule : Module (BimoduleRing k n) M.balancedPart :=
  Module.compHom _ (balancedPartAction M)

attribute [local instance] bimoduleRingModule

/-- The balanced part is a module over `A`. -/
abbrev balancedModule : Module (MellitRing k n) M.balancedPart :=
  Module.compHom _ (toBimoduleRing k n).toRingHom

attribute [local instance] balancedModule

/-- The action of a tensor. -/
theorem coe_tmul_smul (f g : MvPolynomial (Fin n) k) (m : M.balancedPart) :
    (((.tmul f g : MellitRing k n) • m : M.balancedPart) : M.carrier) = lact M f (ract M g m) :=
  rfl

/-- The action of `R ⊗_{R^S} R` on the balanced part extends that of `k`. -/
theorem isScalarTower_bimoduleRing : IsScalarTower k (BimoduleRing k n) M.balancedPart where
  smul_assoc c s m := by
    rw [show c • s = toBimoduleRing k n (.tmul (.C c) 1) * s from Algebra.smul_def c s, mul_smul]
    refine Subtype.ext ?_
    change lact M (MvPolynomial.C c) (ract M 1 (s • m : M.balancedPart)) = _
    rw [map_one, Module.End.one_apply, lact_C]
    rfl

attribute [local instance] isScalarTower_bimoduleRing

/-- The action of `A` on the balanced part extends that of `k`. -/
theorem isScalarTower_balancedPart : IsScalarTower k (MellitRing k n) M.balancedPart where
  smul_assoc c a m := (congrArg (· • m) (map_smul (toBimoduleRing k n) c a)).trans
    (smul_assoc c (toBimoduleRing k n a) m)

/-- The action of `R ⊗_{R^S} R` on the balanced part extends that of `A`. -/
theorem isScalarTower_mellitRing :
    IsScalarTower (MellitRing k n) (BimoduleRing k n) M.balancedPart where
  smul_assoc a s m := mul_smul (toBimoduleRing k n a) s m

attribute [local instance] isScalarTower_balancedPart isScalarTower_mellitRing

/-- The element `v` of `V` acts on the balanced part by its image in `A`. -/
theorem difference_smul (v : mellitSpace k n) (m : M.balancedPart) :
    difference k n v • m = M.mellitTheta v m := by
  induction v using Submodule.Quotient.induction_on with
  | _ c =>
    rw [difference_mk, Finset.sum_smul]
    refine Subtype.ext ?_
    rw [coe_mellitTheta_mk, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_assoc, sub_smul, Submodule.coe_smul, Submodule.coe_sub, coe_tmul_smul, coe_tmul_smul]
    simp [theta, lact, ract]

/-- The module map from `Λ^p V ⊗ R ⊗_{R^S} R` that an alternating map from `V` to the balanced part
defines. -/
def liftAlternating {p : ℕ} (φ : mellitSpace k n [⋀^Fin p]→ₗ[k] M.balancedPart) :
    BimoduleKoszul k n p →ₗ[BimoduleRing k n] M.balancedPart :=
  LinearMap.liftBaseChange _ <|
    LinearMap.liftBaseChange (MellitRing k n) (exteriorPower.alternatingMapLinearEquiv φ)

/-- The value of this map at the multiple of an exterior product. -/
theorem liftAlternating_tmul_ιMulti {p : ℕ} (φ : mellitSpace k n [⋀^Fin p]→ₗ[k] M.balancedPart)
    (a : MellitRing k n) (v : Fin p → mellitSpace k n) :
    liftAlternating M φ (1 ⊗ₜ (a ⊗ₜ exteriorPower.ιMulti k p v)) = a • φ v := by
  rw [liftAlternating, LinearMap.liftBaseChange_tmul, one_smul, LinearMap.liftBaseChange_tmul,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

/-- The linear maps from `Λ^p V ⊗ R ⊗_{R^S} R` that alternating maps from `V` to the balanced part
define. -/
def ofAlternating : M.MellitCochains →ₗ[k] Cochains M where
  toFun φ p := M.balancedPart.subtype ∘ₗ (liftAlternating M (φ p)).restrictScalars k
  map_add' φ ψ := funext fun p => bimoduleKoszul_ext fun a v => by
    change ((liftAlternating M (φ p + ψ p) _ : M.balancedPart) : M.carrier) =
      (liftAlternating M (φ p) _ : M.balancedPart) + (liftAlternating M (ψ p) _ : M.balancedPart)
    rw [liftAlternating_tmul_ιMulti, liftAlternating_tmul_ιMulti, liftAlternating_tmul_ιMulti,
      AlternatingMap.add_apply, smul_add, Submodule.coe_add]
  map_smul' c φ := funext fun p => bimoduleKoszul_ext fun a v => by
    change ((liftAlternating M (c • φ p) _ : M.balancedPart) : M.carrier) =
      c • ((liftAlternating M (φ p) _ : M.balancedPart) : M.carrier)
    rw [liftAlternating_tmul_ιMulti, liftAlternating_tmul_ιMulti, AlternatingMap.smul_apply,
      smul_comm, Submodule.coe_smul_of_tower]

/-- The value of such a map at the multiple of an exterior product. -/
theorem ofAlternating_tmul_ιMulti (φ : M.MellitCochains) {p : ℕ} (a : MellitRing k n)
    (v : Fin p → mellitSpace k n) :
    ofAlternating M φ p (1 ⊗ₜ (a ⊗ₜ exteriorPower.ιMulti k p v)) = (a • φ p v : M.balancedPart) :=
  congrArg Subtype.val (liftAlternating_tmul_ιMulti M (φ p) a v)

/-- Composition with the differential of the complex with terms `Λ^p V ⊗ R ⊗_{R^S} R` becomes the
differential of the alternating maps. -/
theorem cochainsD_ofAlternating (φ : M.MellitCochains) :
    cochainsD M (ofAlternating M φ) = ofAlternating M (M.mellitD φ) := by
  funext p
  cases p with
  | zero => exact congrFun (map_zero (ofAlternating M)).symm 0
  | succ p =>
    refine bimoduleKoszul_ext fun a v => ?_
    change ofAlternating M φ p ((koszulD k n p).baseChange (BimoduleRing k n) _) = _
    rw [LinearMap.baseChange_tmul, koszulD_tmul_ιMulti, TensorProduct.tmul_sum, map_sum,
      ofAlternating_tmul_ιMulti]
    change _ = ((a • ∑ i : Fin (p + 1), (-1) ^ (i : ℕ) • M.mellitTheta (v i)
      (φ p (i.removeNth v)) : M.balancedPart) : M.carrier)
    rw [Finset.smul_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.tmul_smul, map_zsmul, ofAlternating_tmul_ιMulti, mul_smul, difference_smul,
      smul_comm a, Submodule.coe_smul_of_tower]

/-- The values of the linear map at the exterior products are those of the alternating map. -/
theorem ofAlternating_one_tmul_ιMulti (φ : M.MellitCochains) {p : ℕ}
    (v : Fin p → mellitSpace k n) :
    ofAlternating M φ p (1 ⊗ₜ (1 ⊗ₜ exteriorPower.ιMulti k p v)) = φ p v := by
  rw [ofAlternating_tmul_ιMulti, one_smul]

/-- An alternating map is determined by the linear map that it defines. -/
theorem ofAlternating_injective : Function.Injective (ofAlternating M) := fun φ ψ h =>
  funext fun p => AlternatingMap.ext fun v => Subtype.ext <| by
    rw [← ofAlternating_one_tmul_ιMulti, h, ofAlternating_one_tmul_ιMulti]

variable {M} in
/-- A bimodule map from `Λ^p V ⊗ R ⊗_{R^S} R` commutes with the left actions of polynomials. -/
theorem apply_tmul_one_smul {a j b : ℤ} {φ : Cochains M} (hφ : φ ∈ cochain M a j b) {p : ℕ}
    (f : MvPolynomial (Fin n) k) (t : BimoduleKoszul k n p) :
    φ p ((.tmul f 1 : MellitRing k n) • t) = lact M f (φ p t) := by
  induction f using MvPolynomial.induction_on generalizing t with
  | C c =>
    rw [lact_C, ← map_smul]
    exact congrArg (φ p) (algebraMap_smul (MellitRing k n) c t)
  | add f g hf hg => rw [add_tmul, add_smul, map_add, map_add, LinearMap.add_apply, hf, hg]
  | mul_X f i hf =>
    rw [lact_mul_X, ← ((hφ p).1 i t).1, ← hf, ← mul_smul, tmul_mul_tmul, mul_one]

variable {M} in
/-- A bimodule map from `Λ^p V ⊗ R ⊗_{R^S} R` commutes with the right actions of polynomials. -/
theorem apply_one_tmul_smul {a j b : ℤ} {φ : Cochains M} (hφ : φ ∈ cochain M a j b) {p : ℕ}
    (f : MvPolynomial (Fin n) k) (t : BimoduleKoszul k n p) :
    φ p ((.tmul 1 f : MellitRing k n) • t) = ract M f (φ p t) := by
  induction f using MvPolynomial.induction_on generalizing t with
  | C c =>
    have h : (.tmul (.C c) 1 : MellitRing k n) = .tmul 1 (.C c) :=
      tmul_one_eq (Subalgebra.algebraMap_mem _ c)
    rw [ract_C, ← map_smul, ← h]
    exact congrArg (φ p) (algebraMap_smul (MellitRing k n) c t)
  | add f g hf hg => rw [tmul_add, add_smul, map_add, map_add, LinearMap.add_apply, hf, hg]
  | mul_X f i hf =>
    rw [ract_mul_X, ← ((hφ p).1 i t).2, ← hf, ← mul_smul, tmul_mul_tmul, mul_one]

/-- Alternating maps of given degrees define bimodule maps of these degrees. -/
theorem ofAlternating_mem_cochain {a j b : ℤ} {φ : M.MellitCochains}
    (hφ : φ ∈ M.mellitCochain a j b) : ofAlternating M φ ∈ cochain M a j b := by
  intro p
  have h (a : MellitRing k n) (t : BimoduleKoszul k n p) :
      ofAlternating M φ p (a • t) = (a • liftAlternating M (φ p) t : M.balancedPart) :=
    congrArg Subtype.val (map_smul ((liftAlternating M (φ p)).restrictScalars (MellitRing k n)) a t)
  refine ⟨fun i t => ⟨(h _ t).trans ?_, (h _ t).trans ?_⟩, fun ω => ?_, fun hp => ?_⟩
  · rw [coe_tmul_smul, map_one, lact, polyAct_X]
    rfl
  · rw [coe_tmul_smul, map_one, ract, polyAct_X]
    rfl
  · induction exteriorPower.ιMulti_span k p (M := mellitSpace k n) ▸ Submodule.mem_top (x := ω)
      using Submodule.span_induction with
    | mem ω hω =>
      obtain ⟨v, rfl⟩ := hω
      exact ofAlternating_one_tmul_ιMulti M φ v ▸ (hφ p).1 v
    | zero =>
      rw [TensorProduct.tmul_zero, TensorProduct.tmul_zero, map_zero]
      exact zero_mem _
    | add ω ω' _ _ h h' =>
      rw [TensorProduct.tmul_add, TensorProduct.tmul_add, map_add]
      exact add_mem h h'
    | smul c ω _ h =>
      rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul, map_smul]
      exact Submodule.smul_mem _ c h
  · refine bimoduleKoszul_ext fun a v => ?_
    rw [ofAlternating_tmul_ιMulti, (hφ p).2 hp, AlternatingMap.zero_apply, smul_zero]
    rfl

variable {M} in
/-- The values of a bimodule map from `Λ^p V ⊗ R ⊗_{R^S} R` are balanced. -/
theorem apply_mem_balancedPart {a j b : ℤ} {φ : Cochains M} (hφ : φ ∈ cochain M a j b) {p : ℕ}
    (t : BimoduleKoszul k n p) : φ p t ∈ M.balancedPart := fun f hf => by
  rw [← apply_tmul_one_smul hφ, ← apply_one_tmul_smul hφ, ← algebraMap_smul (BimoduleRing k n),
    ← algebraMap_smul (BimoduleRing k n)]
  exact congrArg (fun s => φ p (s • t)) (toBimoduleRing_tmul_one hf)

/-- The alternating maps of given degrees define the bimodule maps of these degrees. -/
theorem map_mellitCochain (a j b : ℤ) :
    (M.mellitCochain a j b).map (ofAlternating M) = cochain M a j b := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun φ => ofAlternating_mem_cochain M)
    fun φ hφ => ?_
  let f (p : ℕ) : ⋀[k]^p (mellitSpace k n) →ₗ[k] BimoduleKoszul k n p :=
    (TensorProduct.mk (MellitRing k n) (BimoduleRing k n) (Koszul k n p) 1).restrictScalars k ∘ₗ
      TensorProduct.mk k (MellitRing k n) _ 1
  let ψ : M.MellitCochains := fun p =>
    ((φ p ∘ₗ f p).compAlternatingMap (exteriorPower.ιMulti k p)).codRestrict M.balancedPart
      fun v => apply_mem_balancedPart hφ _
  refine ⟨ψ, fun p => ⟨fun v => (hφ p).2.1 _, fun hp => ?_⟩, funext fun p =>
    bimoduleKoszul_ext fun x v => ?_⟩
  · ext v
    change φ p (1 ⊗ₜ (1 ⊗ₜ exteriorPower.ιMulti k p v)) = 0
    rw [(hφ p).2.2 hp]
    rfl
  · rw [ofAlternating_tmul_ιMulti]
    induction x using MellitRing.induction_on with
    | add x y hx hy =>
      rw [add_smul, Submodule.coe_add, hx, hy, TensorProduct.add_tmul, TensorProduct.tmul_add,
        map_add]
    | tmul f g =>
      rw [coe_tmul_smul]
      change lact M f (ract M g (φ p (1 ⊗ₜ (1 ⊗ₜ exteriorPower.ιMulti k p v)))) = _
      rw [← apply_one_tmul_smul hφ, ← apply_tmul_one_smul hφ, ← TensorProduct.tmul_smul,
        ← TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul,
        smul_eq_mul, mul_one, tmul_mul_tmul, mul_one, one_mul]

/-- The cocycles among the alternating maps define the cocycles. -/
theorem map_mellitCocycle (a j b : ℤ) :
    (M.mellitCocycle a j b).map (ofAlternating M) = cocycle M a j b := by
  ext φ
  constructor
  · rintro ⟨ψ, ⟨hψ, h0⟩, rfl⟩
    refine ⟨ofAlternating_mem_cochain M hψ, ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, cochainsD_ofAlternating, LinearMap.mem_ker.1 h0,
      map_zero]
  · rintro ⟨hφ, h0⟩
    obtain ⟨ψ, hψ, rfl⟩ := (map_mellitCochain M a j b).ge hφ
    rw [SetLike.mem_coe, LinearMap.mem_ker, cochainsD_ofAlternating] at h0
    exact ⟨ψ, ⟨hψ, ofAlternating_injective M (h0.trans (map_zero _).symm)⟩, rfl⟩

/-- The coboundaries among the alternating maps define the coboundaries. -/
theorem map_mellitCoboundary (a j b : ℤ) :
    (M.mellitCoboundary a j b).map (ofAlternating M) = coboundary M a j b := by
  rw [mellitCoboundary, coboundary, ← map_mellitCochain, ← Submodule.map_comp,
    ← Submodule.map_comp]
  exact congrArg (Submodule.map · _) (LinearMap.ext fun φ => (cochainsD_ofAlternating M φ).symm)

/-- The cohomology of the complex of alternating maps is Mellit's Hochschild cohomology. -/
def cohomologyEquiv (a j b : ℤ) :
    M.mellitHochschildCohomology a j b ≃ₗ[k] hochschildCohomology M a j b :=
  Submodule.Quotient.equiv _ _
    ((Submodule.equivMapOfInjective _ (ofAlternating_injective M) _).trans
      (LinearEquiv.ofEq _ _ (map_mellitCocycle M a j b))) <| by
    ext ⟨w, hw⟩
    constructor
    · rintro ⟨φ, hφ, e⟩
      exact (map_mellitCoboundary M a j b).le ⟨φ, hφ, congrArg Subtype.val e⟩
    · intro h
      obtain ⟨φ, hφ, rfl⟩ := (map_mellitCocycle M a j b).ge hw
      obtain ⟨ψ, hψ, e⟩ := (map_mellitCoboundary M a j b).ge h
      exact ⟨⟨φ, hφ⟩, ofAlternating_injective M e ▸ hψ, rfl⟩

/-- The differential of `M` commutes with the action of `A` on the balanced part. -/
theorem balancedD_smul (a : MellitRing k n) (m : M.balancedPart) :
    M.balancedD (a • m) = a • M.balancedD m := by
  induction a using MellitRing.induction_on with
  | add a b ha hb => rw [add_smul, map_add, ha, hb, add_smul]
  | tmul f g =>
    refine Subtype.ext ((comp_lact M M M.d M.d_xl_apply f _).trans ?_)
    exact congrArg (lact M f) (comp_ract M M M.d M.d_xr_apply g _)

/-- The isomorphism is compatible with the maps that the differential of `M` induces. -/
theorem hochschildMap_cohomologyEquiv (a j b b' : ℤ) (h : b + 1 = b')
    (x : M.mellitHochschildCohomology a j b) :
    hochschildMap M a j b b' h (cohomologyEquiv M a j b x) =
      cohomologyEquiv M a j b' (M.mellitHochschildMap a j b b' h x) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun p =>
    bimoduleKoszul_ext fun x v => ?_))
  change M.d (ofAlternating M φ p _) = ofAlternating M (M.mellitCompD φ) p _
  rw [ofAlternating_tmul_ιMulti, ofAlternating_tmul_ιMulti]
  exact congrArg Subtype.val (balancedD_smul M x (φ.1 p v))

end Supplements.Mellit

end
