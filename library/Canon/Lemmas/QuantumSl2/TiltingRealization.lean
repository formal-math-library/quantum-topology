/-
Weight modules of quantum `sl₂` with divided powers as representations of the restricted quantum
group.
-/
import Canon.QuantumSl2.Lusztig
import Canon.Hopf.FDRep.Tensor
import Canon.Lemmas.QuantumGroup.IdempotentedCommutation
import Canon.Lemmas.QuantumGroup.RestrictedAntipode
import Canon.Lemmas.QuantumGroup.RestrictedCrossRelations
import Canon.Lemmas.QuantumGroup.RestrictedTensor
import Canon.Lemmas.QuantumSl2.TiltingGenuine
import Canon.Lemmas.Tilting.RankOneDual
import Canon.Lemmas.Tilting.WeightSeparation
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# Weight modules with divided powers as representations of Lusztig's form

A weight module of quantum `sl₂` with divided powers is a weight module over `E`, `F`, `K` with two
families of matrices for the divided powers `E^(r)`, `F^(r)`, on which no relation is imposed.  A
representation of Lusztig's form, the restricted quantum group of type `A₁`, realises it when the
divided powers have these matrices in a basis of vectors of the given weights.

## Main definitions

* `QuantumSl2.LusztigForm q`: Lusztig's form of quantum `sl₂` at `q`.
* `QuantumSl2.LusztigModule.IsRealization X M b`: the representation `M` realises `X` in the
  basis `b`.
* `QuantumSl2.LusztigModule.IsRealization.homEquiv`: the morphisms between two weight modules with
  divided powers are the homomorphisms between the representations that realise them.
* `QuantumSl2.LusztigModule.ofBasis`: the weight module with divided powers of a representation with
  a basis of weight vectors.

## Main results

* `QuantumSl2.LusztigModule.IsRealization.unit`, `QuantumSl2.LusztigModule.isRealization_std`,
  `QuantumSl2.LusztigModule.IsRealization.tensor`,
  `QuantumSl2.LusztigModule.isRealization_retractRep`: the unit and the fundamental module are
  realised by the trivial representation and the Weyl module of highest weight `1`, tensor products
  by tensor products, and a direct summand of a direct sum of realised modules is realised on its
  coordinate space.
-/

namespace QuantumSl2

open QuantumGroup CategoryTheory MonoidalCategory

open scoped Kronecker

universe u

variable {k : Type u} [Field k] {q : kˣ}

/-- Lusztig's form of quantum `sl₂` at `q`: the restricted quantum group of type `A₁`. -/
abbrev LusztigForm (q : kˣ) : Type _ :=
  RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k q

namespace LusztigForm

/-- The divided power `E^(r)`. -/
noncomputable abbrev E (q : kˣ) (r : ℕ) : LusztigForm q :=
  RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) k q 0 r

/-- The divided power `F^(r)`. -/
noncomputable abbrev F (q : kˣ) (r : ℕ) : LusztigForm q :=
  RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) k q 0 r

/-- In a basis of weight vectors, a basis vector that occurs in a vector of weight `m` has
weight `m`. -/
theorem wt_eq_of_repr_ne_zero {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : LusztigForm q →ₐ[k] Module.End k V} {ι : Type*} [Finite ι] {b : Module.Basis ι k V}
    {wt : ι → ℤ} (hb : ∀ i, b i ∈ RestrictedUq.weightSpace ρ fun _ => wt i) {m : ℤ} {v : V}
    (hv : v ∈ RestrictedUq.weightSpace ρ fun _ => m) {i : ι} (hi : b.repr v i ≠ 0) : wt i = m := by
  classical
  have := Fintype.ofFinite ι
  by_contra hne
  obtain ⟨j, hj⟩ := RestrictedUq.cartanCharacter_separated (CartanDatum.typeA 1) q
    (x := fun _ => wt i) (y := fun _ => m) fun hxy => hne (congrFun hxy 0)
  have h1 := (RestrictedUq.mem_weightSpace_iff_cartanOperator ρ _ v).1 hv j
  have h2 : b.repr (RestrictedUq.cartanOperator ρ j v) i =
      RestrictedUq.cartanCharacter (CartanDatum.typeA 1) q (fun _ => wt i) j * b.repr v i := by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · rw [map_smul, (RestrictedUq.mem_weightSpace_iff_cartanOperator ρ _ _).1 (hb i) j, map_smul,
        map_smul, b.repr_self]
      simp [mul_comm]
    · intro l _ hl
      rw [map_smul, (RestrictedUq.mem_weightSpace_iff_cartanOperator ρ _ _).1 (hb l) j, map_smul,
        map_smul, b.repr_self]
      simp [hl]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
  exact hj (mul_right_cancel₀ hi h2).symm

/-- The divided power `E^(r)` raises the weight by `2 r`. -/
theorem E_apply_mem_weightSpace {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : LusztigForm q →ₐ[k] Module.End k V} {m : ℤ} {v : V}
    (hv : v ∈ RestrictedUq.weightSpace ρ fun _ => m) (r : ℕ) :
    ρ (E q r) v ∈ RestrictedUq.weightSpace ρ fun _ => m + 2 * (r : ℤ) := by
  have e : (fun _ => m + 2 * (r : ℤ) : Fin 1 → ℤ) =
      fun l => m + (CartanDatum.typeA 1).cartan l 0 * (r : ℤ) := funext fun l => by
    rw [Subsingleton.elim l 0, CartanDatum.cartan_diag]
  rw [e]
  exact RestrictedUq.E_apply_mem_weightSpace_add hv 0 r

/-- The divided power `F^(r)` lowers the weight by `2 r`. -/
theorem F_apply_mem_weightSpace {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : LusztigForm q →ₐ[k] Module.End k V} {m : ℤ} {v : V}
    (hv : v ∈ RestrictedUq.weightSpace ρ fun _ => m) (r : ℕ) :
    ρ (F q r) v ∈ RestrictedUq.weightSpace ρ fun _ => m - 2 * (r : ℤ) := by
  have e : (fun _ => m - 2 * (r : ℤ) : Fin 1 → ℤ) =
      fun l => m - (CartanDatum.typeA 1).cartan l 0 * (r : ℤ) := funext fun l => by
    rw [Subsingleton.elim l 0, CartanDatum.cartan_diag]
  rw [e]
  exact RestrictedUq.F_apply_mem_weightSpace_sub hv 0 r

end LusztigForm

namespace LusztigModule

/-- In the basis `b` of the representation `M` of Lusztig's form the divided powers have the
matrices of the weight module `X` with divided powers, and the basis vectors have the weights of
`X`. -/
structure IsRealization (X : LusztigModule q) (M : Hopf.FDRep k (LusztigForm q))
    (b : Module.Basis X.obj.ι k M.V) : Prop where
  toMatrix_E : ∀ r, LinearMap.toMatrix b b (M.ρ (LusztigForm.E q r)) = X.divE r
  toMatrix_F : ∀ r, LinearMap.toMatrix b b (M.ρ (LusztigForm.F q r)) = X.divF r
  divE_one : X.divE 1 = X.obj.E
  divF_one : X.divF 1 = X.obj.F
  mem_weightSpace : ∀ i, b i ∈ RestrictedUq.weightSpace M.ρ fun _ => X.obj.wt i

namespace IsRealization

variable {X Y : LusztigModule q} {M N : Hopf.FDRep k (LusztigForm q)}
  {b : Module.Basis X.obj.ι k M.V} {c : Module.Basis Y.obj.ι k N.V}

/-- A representation of Lusztig's form that realises a weight module with divided powers is of
type 1. -/
theorem isTypeOne (hX : IsRealization X M b) : RestrictedUq.IsTypeOne M.ρ := by
  refine top_unique (b.span_eq.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨i, rfl⟩
  exact Submodule.mem_iSup_of_mem _ (hX.mem_weightSpace i)

/-- The linear map of a matrix that preserves the weights sends a basis vector to a vector of its
weight. -/
theorem toLin_apply_mem_weightSpace (hY : IsRealization Y N c) {V : Type*} [AddCommGroup V]
    [Module k V] (b : Module.Basis X.obj.ι k V) {f : Matrix Y.obj.ι X.obj.ι k}
    (hf : ∀ i j, f i j ≠ 0 → Y.obj.wt i = X.obj.wt j) (j : X.obj.ι) :
    Matrix.toLin b c f (b j) ∈ RestrictedUq.weightSpace N.ρ fun _ => X.obj.wt j := by
  rw [Matrix.toLin_self]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hij : f i j = 0
  · rw [hij, zero_smul]
    exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ ?_
    rw [← hf i j hij]
    exact hY.mem_weightSpace i

/-- The linear map of the matrix of a morphism of weight modules with divided powers is a
homomorphism of representations. -/
theorem isRepHom_toLin (hX : IsRealization X M b) (hY : IsRealization Y N c) (f : X ⟶ Y) :
    Hopf.IsRepHom M.ρ N.ρ (Matrix.toLin b c f.1.1) := by
  refine Hopf.isRepHom_of_adjoin_eq_top
    (RestrictedUq.adjoin_generators_of_unique (CartanDatum.typeA 1) k q) ?_
  have key : ∀ (g : LusztigForm q) (A : Matrix X.obj.ι X.obj.ι k) (B : Matrix Y.obj.ι Y.obj.ι k),
      LinearMap.toMatrix b b (M.ρ g) = A → LinearMap.toMatrix c c (N.ρ g) = B →
      f.1.1 * A = B * f.1.1 →
      Matrix.toLin b c f.1.1 ∘ₗ M.ρ g = N.ρ g ∘ₗ Matrix.toLin b c f.1.1 := by
    rintro g A B rfl rfl h
    apply (LinearMap.toMatrix b c).injective
    rw [LinearMap.toMatrix_comp b b c, LinearMap.toMatrix_comp b c c, LinearMap.toMatrix_toLin, h]
  rintro a ((⟨⟨i, r⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) | h)
  · obtain rfl := Subsingleton.elim i 0
    exact key _ _ _ (hX.toMatrix_E r) (hY.toMatrix_E r) (hom_mul_divE f r)
  · obtain rfl := Subsingleton.elim i 0
    exact key _ _ _ (hX.toMatrix_F r) (hY.toMatrix_F r) (hom_mul_divF f r)
  · refine b.ext fun j => ?_
    have hj := toLin_apply_mem_weightSpace hY b (fun i j => WeightModuleB.hom_wt f.1) j
    rcases h with rfl | rfl
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, (hX.mem_weightSpace j default).1,
        (hj default).1, map_smul]
    · rw [LinearMap.comp_apply, LinearMap.comp_apply,
        RestrictedUq.K_neg_root_apply_of_mem_weightSpace (hX.mem_weightSpace j) default,
        RestrictedUq.K_neg_root_apply_of_mem_weightSpace hj default, map_smul]

/-- The homomorphism of representations given by a morphism of weight modules with divided
powers. -/
noncomputable def hom (hX : IsRealization X M b) (hY : IsRealization Y N c) (f : X ⟶ Y) : M ⟶ N :=
  ⟨Matrix.toLin b c f.1.1, isRepHom_toLin hX hY f⟩

/-- The matrix of a homomorphism of representations is a morphism of weight modules. -/
theorem toMatrix_mem_homSubmodule (hX : IsRealization X M b) (hY : IsRealization Y N c)
    (f : M ⟶ N) : LinearMap.toMatrix b c f.1 ∈ WeightModuleB.homSubmodule X.obj Y.obj := by
  have key : ∀ g : LusztigForm q, LinearMap.toMatrix b c f.1 * LinearMap.toMatrix b b (M.ρ g) =
      LinearMap.toMatrix c c (N.ρ g) * LinearMap.toMatrix b c f.1 := fun g => by
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    exact congrArg _ (f.2 g)
  refine ⟨?_, ?_, fun i j hij => ?_⟩
  · rw [← hX.divE_one, ← hY.divE_one, ← hX.toMatrix_E, ← hY.toMatrix_E]
    exact key _
  · rw [← hX.divF_one, ← hY.divF_one, ← hX.toMatrix_F, ← hY.toMatrix_F]
    exact key _
  · rw [LinearMap.toMatrix_apply] at hij
    exact LusztigForm.wt_eq_of_repr_ne_zero hY.mem_weightSpace
      (RestrictedUq.map_weightSpace_le f.2 _ ⟨b j, hX.mem_weightSpace j, rfl⟩) hij

/-- The morphism of weight modules with divided powers given by a homomorphism of
representations. -/
noncomputable def ofHom (hX : IsRealization X M b) (hY : IsRealization Y N c) (f : M ⟶ N) :
    X ⟶ Y :=
  ⟨⟨LinearMap.toMatrix b c f.1, toMatrix_mem_homSubmodule hX hY f⟩, fun r => by
    constructor
    · rw [← hX.toMatrix_E, ← hY.toMatrix_E]
      change LinearMap.toMatrix b c f.1 * _ = _ * LinearMap.toMatrix b c f.1
      rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
      exact congrArg _ (f.2 _)
    · rw [← hX.toMatrix_F, ← hY.toMatrix_F]
      change LinearMap.toMatrix b c f.1 * _ = _ * LinearMap.toMatrix b c f.1
      rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
      exact congrArg _ (f.2 _)⟩

variable {Z : LusztigModule q} {P : Hopf.FDRep k (LusztigForm q)}
  {d : Module.Basis Z.obj.ι k P.V}

/-- Composites of morphisms of weight modules go to composites of homomorphisms. -/
theorem hom_comp (hX : IsRealization X M b) (hY : IsRealization Y N c) (hZ : IsRealization Z P d)
    (f : X ⟶ Y) (g : Y ⟶ Z) : hom hX hZ (f ≫ g) = hom hX hY f ≫ hom hY hZ g :=
  Hopf.FDRep.hom_ext (Matrix.toLin_mul b c d g.1.1 f.1.1)

/-- Composites of homomorphisms go to composites of morphisms of weight modules. -/
theorem ofHom_comp (hX : IsRealization X M b) (hY : IsRealization Y N c)
    (hZ : IsRealization Z P d) (f : M ⟶ N) (g : N ⟶ P) :
    ofHom hX hZ (f ≫ g) = ofHom hX hY f ≫ ofHom hY hZ g :=
  LusztigModule.hom_ext (WeightModuleB.hom_ext (LinearMap.toMatrix_comp b c d g.1 f.1))

/-- The identity goes to the identity. -/
theorem hom_id (hX : IsRealization X M b) : hom hX hX (𝟙 X) = 𝟙 M :=
  Hopf.FDRep.hom_ext (Matrix.toLin_one b)

/-- The morphisms between two weight modules with divided powers are the homomorphisms between the
representations that realise them. -/
noncomputable def homEquiv (hX : IsRealization X M b) (hY : IsRealization Y N c) :
    (X ⟶ Y) ≃ₗ[k] (M ⟶ N) where
  toFun := hom hX hY
  map_add' f g := Hopf.FDRep.hom_ext (map_add (Matrix.toLin b c) f.1.1 g.1.1)
  map_smul' a f := Hopf.FDRep.hom_ext (map_smul (Matrix.toLin b c) a f.1.1)
  invFun := ofHom hX hY
  left_inv f := LusztigModule.hom_ext (WeightModuleB.hom_ext (LinearMap.toMatrix_toLin b c f.1.1))
  right_inv f := Hopf.FDRep.hom_ext (Matrix.toLin_toMatrix b c f.1)

/-- The trivial representation realises the unit. -/
theorem unit [Algebra ℚ k] : IsRealization (𝟙_ (LusztigModule q))
    (𝟙_ (Hopf.FDRep k (LusztigForm q))) (Module.Basis.singleton Unit k) where
  toMatrix_E r := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (Module.Basis.singleton Unit k).repr (Hopf.trivialRep k (LusztigForm q)
      (LusztigForm.E q r) (Module.Basis.singleton Unit k ())) () =
        (if r = 0 then (1 : Matrix Unit Unit k) else 0) () ()
    rw [Module.Basis.singleton_repr, Module.Basis.singleton_apply, Hopf.trivialRep_apply,
      RestrictedUq.counit_E, mul_one]
    split_ifs <;> simp
  toMatrix_F r := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (Module.Basis.singleton Unit k).repr (Hopf.trivialRep k (LusztigForm q)
      (LusztigForm.F q r) (Module.Basis.singleton Unit k ())) () =
        (if r = 0 then (1 : Matrix Unit Unit k) else 0) () ()
    rw [Module.Basis.singleton_repr, Module.Basis.singleton_apply, Hopf.trivialRep_apply,
      RestrictedUq.counit_F, mul_one]
    split_ifs <;> simp
  divE_one := rfl
  divF_one := rfl
  mem_weightSpace i :=
    (Tilting.weightSpace_trivialRep_zero (CartanDatum.typeA 1) k q).ge Submodule.mem_top

/-- The matrix of `K`. -/
theorem toMatrix_K (h : IsRealization X M b) :
    LinearMap.toMatrix b b (M.ρ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k q
      ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0))) = X.obj.K := by
  ext i j
  rw [LinearMap.toMatrix_apply, (h.mem_weightSpace j 0).1, map_smul, b.repr_self,
    Finsupp.smul_apply, WeightModuleB.K_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  by_cases hij : i = j
  · rw [if_pos hij.symm, if_pos hij, hij]
    exact congrArg (fun v : kˣ => ((v ^ X.obj.wt j : kˣ) : k)) (pow_one q)
  · rw [if_neg (Ne.symm hij), if_neg hij]

/-- The divided power `E^(r)` raises the weight by `2 r`. -/
theorem divE_wt (h : IsRealization X M b) {r : ℕ} {i j : X.obj.ι} (hij : X.divE r i j ≠ 0) :
    X.obj.wt i = X.obj.wt j + 2 * r := by
  rw [← h.toMatrix_E, LinearMap.toMatrix_apply] at hij
  exact LusztigForm.wt_eq_of_repr_ne_zero h.mem_weightSpace
    (LusztigForm.E_apply_mem_weightSpace (h.mem_weightSpace j) r) hij

/-- The matrix of `K⁻¹`. -/
theorem toMatrix_Kinv (h : IsRealization X M b) :
    LinearMap.toMatrix b b (M.ρ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k q
      (-(RootDatum.rootLattice (CartanDatum.typeA 1)).root 0))) = X.obj.Kinv := by
  ext i j
  rw [LinearMap.toMatrix_apply,
    RestrictedUq.K_neg_root_apply_of_mem_weightSpace (h.mem_weightSpace j) 0, map_smul,
    b.repr_self, Finsupp.smul_apply, WeightModuleB.Kinv_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  by_cases hij : i = j
  · rw [if_pos hij.symm, if_pos hij, hij, zpow_neg]
    exact congrArg (fun v : kˣ => (((v ^ X.obj.wt j)⁻¹ : kˣ) : k)) (pow_one q)
  · rw [if_neg (Ne.symm hij), if_neg hij]

/-- The commutation rule of `K` and the divided powers of `E`. -/
theorem K_pow_mul_divE (h : IsRealization X M b) (s r : ℕ) :
    X.obj.K ^ s * X.divE r = (q : k) ^ (2 * (s * r)) • (X.divE r * X.obj.K ^ s) := by
  ext i j
  rw [WeightModuleB.K, Matrix.diagonal_pow, Matrix.diagonal_mul, Matrix.smul_apply,
    Matrix.mul_diagonal, smul_eq_mul, Pi.pow_apply, Pi.pow_apply]
  by_cases hij : X.divE r i j = 0
  · rw [hij, mul_zero, zero_mul, mul_zero]
  · have e : (q ^ (X.obj.wt j + 2 * (r : ℤ))) ^ s = q ^ (2 * (s * r)) * (q ^ X.obj.wt j) ^ s := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      ring
    have e' := congrArg (Units.val : kˣ → k) e
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val] at e'
    rw [h.divE_wt hij, e']
    ring

/-- `E^(0) = 1`. -/
theorem divE_zero (h : IsRealization X M b) : X.divE 0 = 1 := by
  rw [← h.toMatrix_E, LusztigForm.E, RestrictedUq.E_zero_eq_one, map_one, LinearMap.toMatrix_one]

/-- `F^(0) = 1`. -/
theorem divF_zero (h : IsRealization X M b) : X.divF 0 = 1 := by
  rw [← h.toMatrix_F, LusztigForm.F, RestrictedUq.F_zero_eq_one, map_one, LinearMap.toMatrix_one]

/-- The tensor product of two realisations is a realisation of the tensor product. -/
theorem tensor [Algebra ℚ k] (hX : IsRealization X M b) (hY : IsRealization Y N c) :
    IsRealization (X ⊗ Y) (M ⊗ N) (b.tensorProduct c) where
  toMatrix_E r := by
    have h : Hopf.tensorRep M.ρ N.ρ (LusztigForm.E q r) = ∑ s ∈ Finset.range (r + 1),
        (((q ^ (CartanDatum.typeA 1).d 0)⁻¹ : kˣ) : k) ^ (s * (r - s)) •
          TensorProduct.map (M.ρ (LusztigForm.E q s))
            (N.ρ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k q
              ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) ^ s *
              N.ρ (LusztigForm.E q (r - s))) := by
      refine TensorProduct.ext' fun v w => ?_
      rw [RestrictedUq.tensorRep_E_tmul, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [LinearMap.smul_apply, TensorProduct.map_tmul, map_pow]
      rfl
    change LinearMap.toMatrix (b.tensorProduct c) (b.tensorProduct c)
      (Hopf.tensorRep M.ρ N.ρ (LusztigForm.E q r)) = tensorDivE X Y r
    rw [h, map_sum, tensorDivE, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, TensorProduct.toMatrix_map, hX.toMatrix_E, LinearMap.toMatrix_mul,
      ← LinearMap.toMatrix_pow, hY.toMatrix_E, hY.toMatrix_K, hY.K_pow_mul_divE,
      Matrix.kronecker_smul, smul_smul]
    congr 1
    have e : ((q ^ (CartanDatum.typeA 1).d 0)⁻¹ : kˣ) = q⁻¹ := congrArg (·⁻¹) (pow_one q)
    rw [e, two_mul, pow_add, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  toMatrix_F r := by
    have h : Hopf.tensorRep M.ρ N.ρ (LusztigForm.F q r) = ∑ s ∈ Finset.range (r + 1),
        ((q ^ (CartanDatum.typeA 1).d 0 : kˣ) : k) ^ (s * (r - s)) •
          TensorProduct.map (M.ρ (LusztigForm.F q s) *
            M.ρ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k q
              (-(RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) ^ (r - s))
            (N.ρ (LusztigForm.F q (r - s))) := by
      refine TensorProduct.ext' fun v w => ?_
      rw [RestrictedUq.tensorRep_F_tmul, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [LinearMap.smul_apply, TensorProduct.map_tmul, map_pow]
      rfl
    change LinearMap.toMatrix (b.tensorProduct c) (b.tensorProduct c)
      (Hopf.tensorRep M.ρ N.ρ (LusztigForm.F q r)) = tensorDivF X Y r
    rw [h, map_sum, tensorDivF, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, TensorProduct.toMatrix_map, LinearMap.toMatrix_mul,
      ← LinearMap.toMatrix_pow, hX.toMatrix_F, hX.toMatrix_Kinv, hY.toMatrix_F]
    congr 1
    exact congrArg (fun v : kˣ => (v : k) ^ (s * (r - s))) (pow_one q)
  divE_one := by
    change tensorDivE X Y 1 = X.obj.E ⊗ₖ Y.obj.K + (1 : Matrix X.obj.ι X.obj.ι k) ⊗ₖ Y.obj.E
    rw [tensorDivE, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_one, hX.divE_zero, hX.divE_one, add_comm]
    simp [hY.divE_zero, hY.divE_one]
  divF_one := by
    change tensorDivF X Y 1 = X.obj.F ⊗ₖ (1 : Matrix Y.obj.ι Y.obj.ι k) + X.obj.Kinv ⊗ₖ Y.obj.F
    rw [tensorDivF, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_one, hX.divF_zero, hX.divF_one, add_comm]
    simp [hY.divF_zero, hY.divF_one]
  mem_weightSpace i := by
    rw [Module.Basis.tensorProduct_apply']
    exact RestrictedUq.tmul_mem_weightSpace (hX.mem_weightSpace i.1) (hY.mem_weightSpace i.2)

end IsRealization

section Weyl

variable (q : kˣ) (n : ℕ)

/-- The weight basis of the Weyl module of highest weight `n` of Lusztig's form. -/
noncomputable def weylBasis :
    Module.Basis (Fin (n + 1)) k (Tilting.rankOneWeyl (CartanDatum.typeA 1) q n).V :=
  Module.Basis.ofEquivFun
    (Tilting.WeylModule.rankOneCoord (CartanDatum.typeA 1) k q (fun _ => (n : ℤ)) n rfl)

/-- The members of the weight basis in coordinates. -/
theorem weylBasis_apply (j : Fin (n + 1)) :
    weylBasis q n j = (Tilting.WeylModule.rankOneCoord (CartanDatum.typeA 1) k q
      (fun _ => (n : ℤ)) n rfl).symm (Pi.single j 1) :=
  congrFun (Module.Basis.coe_ofEquivFun _) j

/-- The member `j` of the weight basis has weight `n - 2 j`. -/
theorem weylBasis_mem_weightSpace (j : Fin (n + 1)) :
    weylBasis q n j ∈ RestrictedUq.weightSpace (Tilting.rankOneWeyl (CartanDatum.typeA 1) q n).ρ
      fun _ => (n : ℤ) - 2 * ((j : ℕ) : ℤ) := by
  rw [weylBasis_apply]
  exact Tilting.rankOneCoord_symm_single_mem_weightSpace (CartanDatum.typeA 1) k q _ n rfl j

/-- On the Weyl module of highest weight `n` the divided power `E^(r)` sends the member `j` of the
weight basis to `[n - j + r choose r]` times the member `j - r`. -/
theorem toMatrix_weylBasis_E (r : ℕ) (i j : Fin (n + 1)) :
    LinearMap.toMatrix (weylBasis q n) (weylBasis q n)
      ((Tilting.rankOneWeyl (CartanDatum.typeA 1) q n).ρ (LusztigForm.E q r)) i j =
      if (i : ℕ) + r = j then qBinomial q (n - (i : ℕ)) r else 0 := by
  rw [LinearMap.toMatrix_apply, weylBasis_apply]
  have e : q ^ (CartanDatum.typeA 1).d default = q := pow_one q
  refine (Tilting.rankOneCoord_E_smul_symm_single (CartanDatum.typeA 1) k q (fun _ => (n : ℤ)) n
    rfl 0 r j i).trans ?_
  rw [e]

/-- On the Weyl module of highest weight `n` the divided power `F^(r)` sends the member `j` of the
weight basis to `[j + r choose r]` times the member `j + r`. -/
theorem toMatrix_weylBasis_F (r : ℕ) (i j : Fin (n + 1)) :
    LinearMap.toMatrix (weylBasis q n) (weylBasis q n)
      ((Tilting.rankOneWeyl (CartanDatum.typeA 1) q n).ρ (LusztigForm.F q r)) i j =
      if (i : ℕ) = j + r then qBinomial q (i : ℕ) r else 0 := by
  rw [LinearMap.toMatrix_apply, weylBasis_apply]
  have e : q ^ (CartanDatum.typeA 1).d default = q := pow_one q
  refine (Tilting.rankOneCoord_F_smul_symm_single (CartanDatum.typeA 1) k q (fun _ => (n : ℤ)) n
    rfl 0 r j i).trans ?_
  rw [e]

end Weyl

/-- The Weyl module of highest weight `1` realises the fundamental module. -/
theorem isRealization_std : IsRealization (std q)
    (Tilting.rankOneWeyl (CartanDatum.typeA 1) q 1) (weylBasis q 1) where
  toMatrix_E r := by
    refine Matrix.ext fun (i j : Fin 2) => (toMatrix_weylBasis_E q 1 r i j).trans ?_
    change _ = (if r = 0 then (1 : Matrix (Fin 2) (Fin 2) k) else
      if r = 1 then !![0, 1; 0, 0] else 0) i j
    rcases r with _ | _ | r
    · fin_cases i <;> fin_cases j <;> simp
    · fin_cases i <;> fin_cases j <;> simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rfl
  toMatrix_F r := by
    refine Matrix.ext fun (i j : Fin 2) => (toMatrix_weylBasis_F q 1 r i j).trans ?_
    change _ = (if r = 0 then (1 : Matrix (Fin 2) (Fin 2) k) else
      if r = 1 then !![0, 0; 1, 0] else 0) i j
    rcases r with _ | _ | r
    · fin_cases i <;> fin_cases j <;> simp
    · fin_cases i <;> fin_cases j <;> simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rfl
  divE_one := rfl
  divF_one := rfl
  mem_weightSpace (i : Fin 2) := by
    have e : (![1, -1] : Fin 2 → ℤ) i = ((1 : ℕ) : ℤ) - 2 * ((i : ℕ) : ℤ) := by
      fin_cases i <;> rfl
    change weylBasis q 1 i ∈ RestrictedUq.weightSpace _ fun _ => (![1, -1] : Fin 2 → ℤ) i
    rw [e]
    exact weylBasis_mem_weightSpace q 1 i

/-- Tensor powers of a realisation are realisations of the tensor powers. -/
theorem IsRealization.exists_tensorPow [Algebra ℚ k] {X : LusztigModule q}
    {M : Hopf.FDRep k (LusztigForm q)} {b : Module.Basis X.obj.ι k M.V} (h : IsRealization X M b)
    (n : ℕ) : ∃ c, IsRealization (BraidRep.tensorPow X n) (BraidRep.tensorPow M n) c := by
  induction n with
  | zero => exact ⟨_, IsRealization.unit⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨_, h.tensor hc⟩

section Retract

variable {X : LusztigModule q} {J : Type} [Fintype J] {Y : J → LusztigModule q}
  {N : J → Hopf.FDRep k (LusztigForm q)} (c : ∀ j, Module.Basis (Y j).obj.ι k (N j).V)
  (i : ∀ j, X ⟶ Y j) (p : ∀ j, Y j ⟶ X)

/-- The action of `u` on the coordinate space of `X`, carried over from the `N j` by the maps
`i j` and `p j`. -/
noncomputable def retractAction (u : LusztigForm q) : Module.End k (X.obj.ι → k) :=
  ∑ j, Matrix.toLin (c j) (Pi.basisFun k X.obj.ι) (p j).1.1 ∘ₗ (N j).ρ u ∘ₗ
    Matrix.toLin (Pi.basisFun k X.obj.ι) (c j) (i j).1.1

/-- The action on a vector. -/
theorem retractAction_apply (u : LusztigForm q) (x : X.obj.ι → k) :
    retractAction c i p u x = ∑ j, Matrix.toLin (c j) (Pi.basisFun k X.obj.ι) (p j).1.1
      ((N j).ρ u (Matrix.toLin (Pi.basisFun k X.obj.ι) (c j) (i j).1.1 x)) := by
  rw [retractAction, LinearMap.sum_apply]
  rfl

/-- The maps `i j` and `p j` decompose every vector. -/
theorem sum_toLin_toLin_apply (h : ∑ j, i j ≫ p j = 𝟙 X) (x : X.obj.ι → k) :
    ∑ j, Matrix.toLin (c j) (Pi.basisFun k X.obj.ι) (p j).1.1
      (Matrix.toLin (Pi.basisFun k X.obj.ι) (c j) (i j).1.1 x) = x := by
  have h1 : ∑ j, Matrix.toLin (c j) (Pi.basisFun k X.obj.ι) (p j).1.1 ∘ₗ
      Matrix.toLin (Pi.basisFun k X.obj.ι) (c j) (i j).1.1 = LinearMap.id := by
    simp only [← Matrix.toLin_mul]
    rw [← map_sum, sum_mul_eq_one_of_retract Y i p h, Matrix.toLin_one]
  have h2 := LinearMap.congr_fun h1 x
  rw [LinearMap.sum_apply] at h2
  exact h2

variable {c}

/-- The action is multiplicative. -/
theorem retractAction_mul (hY : ∀ j, IsRealization (Y j) (N j) (c j))
    (h : ∑ j, i j ≫ p j = 𝟙 X) (u v : LusztigForm q) :
    retractAction c i p (u * v) = retractAction c i p u * retractAction c i p v := by
  have h2 : ∀ j l (w : (N l).V), (N j).ρ u (Matrix.toLin (Pi.basisFun k X.obj.ι) (c j) (i j).1.1
      (Matrix.toLin (c l) (Pi.basisFun k X.obj.ι) (p l).1.1 w)) =
      Matrix.toLin (Pi.basisFun k X.obj.ι) (c j) (i j).1.1
        (Matrix.toLin (c l) (Pi.basisFun k X.obj.ι) (p l).1.1 ((N l).ρ u w)) := fun j l w => by
    have e := (IsRealization.isRepHom_toLin (hY l) (hY j) (p l ≫ i j)).apply u w
    have e' : (p l ≫ i j).1.1 = (i j).1.1 * (p l).1.1 := rfl
    rw [e', Matrix.toLin_mul (c l) (Pi.basisFun k X.obj.ι) (c j)] at e
    exact e.symm
  refine LinearMap.ext fun x => ?_
  rw [Module.End.mul_apply, retractAction_apply, retractAction_apply, retractAction_apply]
  simp only [map_sum, h2, map_mul, Module.End.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => (sum_toLin_toLin_apply c i p h _).symm

/-- The representation on the coordinate space of a direct summand `X` of a direct sum of the
weight modules `Y j` that are realised by the representations `N j`. -/
noncomputable def retractRep (hY : ∀ j, IsRealization (Y j) (N j) (c j))
    (h : ∑ j, i j ≫ p j = 𝟙 X) : Hopf.FDRep k (LusztigForm q) where
  V := X.obj.ι → k
  ρ := AlgHom.ofLinearMap
    { toFun := retractAction c i p
      map_add' := fun u v => LinearMap.ext fun x => by
        simp only [retractAction_apply, LinearMap.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun a u => LinearMap.ext fun x => by
        simp only [retractAction_apply, LinearMap.smul_apply, map_smul, Finset.smul_sum,
          RingHom.id_apply] }
    (LinearMap.ext fun x => by
      change retractAction c i p 1 x = x
      rw [retractAction_apply]
      simp only [map_one, Module.End.one_apply]
      exact sum_toLin_toLin_apply c i p h x)
    (retractAction_mul i p hY h)

/-- The matrix of the action on the coordinate space. -/
theorem toMatrix_retractAction (u : LusztigForm q) :
    LinearMap.toMatrix (Pi.basisFun k X.obj.ι) (Pi.basisFun k X.obj.ι) (retractAction c i p u) =
      ∑ j, (p j).1.1 * LinearMap.toMatrix (c j) (c j) ((N j).ρ u) * (i j).1.1 := by
  rw [retractAction, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.toMatrix_comp _ (c j), LinearMap.toMatrix_comp _ (c j), LinearMap.toMatrix_toLin,
    LinearMap.toMatrix_toLin, Matrix.mul_assoc]

/-- The coordinate space of a direct summand realises it. -/
theorem isRealization_retractRep (hY : ∀ j, IsRealization (Y j) (N j) (c j))
    (h : ∑ j, i j ≫ p j = 𝟙 X) :
    IsRealization X (retractRep i p hY h) (Pi.basisFun k X.obj.ι) where
  toMatrix_E r := by
    refine (toMatrix_retractAction i p _).trans ?_
    rw [divE_eq_sum_of_retract Y i p h]
    exact Finset.sum_congr rfl fun j _ => by rw [(hY j).toMatrix_E]
  toMatrix_F r := by
    refine (toMatrix_retractAction i p _).trans ?_
    rw [divF_eq_sum_of_retract Y i p h]
    exact Finset.sum_congr rfl fun j _ => by rw [(hY j).toMatrix_F]
  divE_one := by
    rw [divE_eq_sum_of_retract Y i p h]
    calc ∑ j, (p j).1.1 * (Y j).divE 1 * (i j).1.1 = ∑ j, (p j).1.1 * (i j).1.1 * X.obj.E :=
          Finset.sum_congr rfl fun j _ => by
            rw [(hY j).divE_one, Matrix.mul_assoc, ← WeightModuleB.hom_mul_E, Matrix.mul_assoc]
      _ = X.obj.E := by
          rw [← Matrix.sum_mul, sum_mul_eq_one_of_retract Y i p h, Matrix.one_mul]
  divF_one := by
    rw [divF_eq_sum_of_retract Y i p h]
    calc ∑ j, (p j).1.1 * (Y j).divF 1 * (i j).1.1 = ∑ j, (p j).1.1 * (i j).1.1 * X.obj.F :=
          Finset.sum_congr rfl fun j _ => by
            rw [(hY j).divF_one, Matrix.mul_assoc, ← WeightModuleB.hom_mul_F, Matrix.mul_assoc]
      _ = X.obj.F := by
          rw [← Matrix.sum_mul, sum_mul_eq_one_of_retract Y i p h, Matrix.one_mul]
  mem_weightSpace l := by
    have key : ∀ (u : LusztigForm q) (a : k), (∀ j, (N j).ρ u
        (Matrix.toLin (Pi.basisFun k X.obj.ι) (c j) (i j).1.1 (Pi.basisFun k X.obj.ι l)) =
        a • Matrix.toLin (Pi.basisFun k X.obj.ι) (c j) (i j).1.1 (Pi.basisFun k X.obj.ι l)) →
        retractAction c i p u (Pi.basisFun k X.obj.ι l) = a • Pi.basisFun k X.obj.ι l := by
      intro u a hu
      rw [retractAction_apply]
      simp only [hu, map_smul]
      rw [← Finset.smul_sum, sum_toLin_toLin_apply c i p h]
    have hl := fun j => (hY j).toLin_apply_mem_weightSpace (Pi.basisFun k X.obj.ι)
      (fun i' j' => WeightModuleB.hom_wt (i j).1) l
    exact fun m => ⟨key _ _ fun j => (hl j m).1, fun t => key _ _ fun j => (hl j m).2 t⟩

end Retract

section OfBasis

variable {ι : Type} [Fintype ι] [DecidableEq ι] (M : Hopf.FDRep k (LusztigForm q))
  (b : Module.Basis ι k M.V) (wt : ι → ℤ)
  (hb : ∀ i, b i ∈ RestrictedUq.weightSpace M.ρ fun _ => wt i)

/-- The weight module with divided powers of a representation of Lusztig's form with a basis of
weight vectors. -/
noncomputable def ofBasis : LusztigModule q :=
  mk
    { ι := ι
      wt := wt
      E := LinearMap.toMatrix b b (M.ρ (LusztigForm.E q 1))
      F := LinearMap.toMatrix b b (M.ρ (LusztigForm.F q 1))
      E_wt := fun i j hij => by
        rw [LinearMap.toMatrix_apply] at hij
        have h := LusztigForm.wt_eq_of_repr_ne_zero hb
          (LusztigForm.E_apply_mem_weightSpace (hb j) 1) hij
        simpa using h
      F_wt := fun i j hij => by
        rw [LinearMap.toMatrix_apply] at hij
        have h := LusztigForm.wt_eq_of_repr_ne_zero hb
          (LusztigForm.F_apply_mem_weightSpace (hb j) 1) hij
        simpa using h
      comm := by
        rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul, ← map_sub, ← map_mul, ← map_mul,
          ← map_sub, RestrictedUq.E_mul_F_sub]
        ext i j
        rw [LinearMap.toMatrix_apply, (hb j 0).2 1, map_smul, b.repr_self, Finsupp.smul_apply,
          Finsupp.single_apply, Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          (qBinomialInt_zero_and_one _ _).2]
        by_cases hij : i = j
        · rw [if_pos hij.symm, if_pos hij, hij]
          exact congrArg (fun v : kˣ => qInt v (wt j)) (pow_one q)
        · rw [if_neg (Ne.symm hij), if_neg hij] }
    (fun r => LinearMap.toMatrix b b (M.ρ (LusztigForm.E q r)))
    (fun r => LinearMap.toMatrix b b (M.ρ (LusztigForm.F q r)))

/-- The representation realises the weight module with divided powers that it gives. -/
theorem isRealization_ofBasis : IsRealization (ofBasis M b wt hb) M b where
  toMatrix_E _ := rfl
  toMatrix_F _ := rfl
  divE_one := rfl
  divF_one := rfl
  mem_weightSpace := hb

end OfBasis

end LusztigModule

end QuantumSl2
