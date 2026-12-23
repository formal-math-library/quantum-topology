import Canon.Lemmas.Soergel.BlockBimodule.Extend
import Canon.Lemmas.Soergel.SymmetricBalanced
import Canon.Lemmas.Soergel.Singular.Hochschild.Models

/-!
# `M ⊗ R ⊗_{R^P} R` as a base change along `R ⊗ R^P → R ⊗ R`

A complex of bimodules over `R` is a module over `R ⊗ R`, and over `R ⊗ k[u]` through the
generators of the polynomials symmetric in blocks on the right. Its tensor product with
`R ⊗_{R^P} R` is the base change along `R ⊗ k[u] → R ⊗ R`, pieces and differential included.

## Main results

* `Soergel.blockBaseChange`: the comparison map, bijective by
  `Soergel.blockBaseChange_bijective`.
-/

open TensorProduct

noncomputable section

namespace Soergel

open BimoduleComplex Singular MvPolynomial

variable {k : Type} [CommRing k] {N n : ℕ}

/-- The action of `R ⊗ R` on a complex of bimodules, one factor on each side. -/
def biAct (M : BimoduleComplex k N) :
    MvPolynomial (Fin N ⊕ Fin N) k →ₐ[k] Module.End k M.carrier :=
  (Algebra.TensorProduct.lift (lact M) (ract M) fun f g => LinearMap.ext fun m =>
    M.lact_ract_comm f g m).comp
      (aeval (R := k) (Sum.elim (fun i => (X i : MvPolynomial (Fin N) k) ⊗ₜ[k] (1 : MvPolynomial
        (Fin N) k)) fun i => 1 ⊗ₜ[k] (X i)))

variable (M : BimoduleComplex k N)

@[simp]
theorem biAct_rename_inl (f : MvPolynomial (Fin N) k) : biAct M (rename Sum.inl f) = lact M f := by
  have h : (biAct M).comp (rename Sum.inl) = lact M := algHom_ext fun i => by
    simp only [biAct, AlgHom.comp_apply, rename_X, aeval_X, Sum.elim_inl]
    erw [Algebra.TensorProduct.lift_tmul]
    simp
  exact AlgHom.congr_fun h f

@[simp]
theorem biAct_rename_inr (f : MvPolynomial (Fin N) k) : biAct M (rename Sum.inr f) = ract M f := by
  have h : (biAct M).comp (rename Sum.inr) = ract M := algHom_ext fun i => by
    simp only [biAct, AlgHom.comp_apply, rename_X, aeval_X, Sum.elim_inr]
    erw [Algebra.TensorProduct.lift_tmul]
    simp
  exact AlgHom.congr_fun h f

theorem biAct_X_inl (i : Fin N) : biAct M (X (Sum.inl i)) = M.xl i := by
  rw [← rename_X (R := k) Sum.inl i, biAct_rename_inl]
  exact polyAct_X M.xl M.xl_comm i

theorem biAct_X_inr (i : Fin N) : biAct M (X (Sum.inr i)) = M.xr i := by
  rw [← rename_X (R := k) Sum.inr i, biAct_rename_inr]
  exact polyAct_X M.xr M.xr_comm i

/-- Every element of `R ⊗ R` is a sum of products of the two factors. -/
theorem double_induction {motive : MvPolynomial (Fin N ⊕ Fin N) k → Prop}
    (mul : ∀ f g : MvPolynomial (Fin N) k, motive (rename Sum.inl f * rename Sum.inr g))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (p : MvPolynomial (Fin N ⊕ Fin N) k) :
    motive p := by
  let φ : MvPolynomial (Fin N) k ⊗[k] MvPolynomial (Fin N) k →ₐ[k]
      MvPolynomial (Fin N ⊕ Fin N) k :=
    Algebra.TensorProduct.lift (rename Sum.inl) (rename Sum.inr) fun _ _ => Commute.all _ _
  have hφ : φ.comp (aeval (R := k) (Sum.elim (fun i => (X i : MvPolynomial (Fin N) k) ⊗ₜ[k]
      (1 : MvPolynomial (Fin N) k)) fun i => 1 ⊗ₜ[k] (X i))) = AlgHom.id k _ :=
    algHom_ext fun s => by rcases s with i | i <;> simp [φ]
  obtain ⟨t, rfl⟩ : ∃ t, φ t = p := ⟨_, AlgHom.congr_fun hφ p⟩
  induction t using TensorProduct.induction_on with
  | zero => simpa using mul 0 0
  | tmul f g => simpa [φ] using mul f g
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

/-- A map that commutes with the variables commutes with `R ⊗ R`. -/
theorem biAct_comm {M M' : BimoduleComplex k N} (g : M.carrier →ₗ[k] M'.carrier)
    (hl : ∀ i m, g (M.xl i m) = M'.xl i (g m)) (hr : ∀ i m, g (M.xr i m) = M'.xr i (g m))
    (p : MvPolynomial (Fin N ⊕ Fin N) k) (m : M.carrier) :
    g (biAct M p m) = biAct M' p (g m) := by
  induction p using MvPolynomial.induction_on generalizing m with
  | C r => simp [show ∀ M : BimoduleComplex k N, biAct M (C r) = algebraMap k _ r from
      fun M => (biAct M).commutes r]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | mul_X p s hp =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hp]
    rcases s with i | i
    · rw [biAct_X_inl, biAct_X_inl, hl]
    · rw [biAct_X_inr, biAct_X_inr, hr]

theorem biAct_mem_piece {d p q : ℤ} {f : MvPolynomial (Fin N ⊕ Fin N) k}
    (hf : f ∈ weightedHomogeneousSubmodule k (fun _ : Fin N ⊕ Fin N => (2 : ℤ)) d)
    {m : M.carrier} (hm : m ∈ M.piece p q) : biAct M f m ∈ M.piece (p + d) q := by
  have key : ∀ (e : Fin N ⊕ Fin N →₀ ℕ) (r : k),
      biAct M (monomial e r) m ∈ M.piece (p + Finsupp.weight (fun _ => (2 : ℤ)) e) q := by
    intro e
    induction e using Finsupp.induction with
    | zero =>
      intro r
      rw [monomial_zero', show biAct M (C r) = algebraMap k _ r from (biAct M).commutes r]
      simpa using Submodule.smul_mem _ r hm
    | single_add s b e hs hb ih =>
      intro r
      clear hb
      rw [monomial_single_add, map_add]
      induction b with
      | zero => simpa using ih r
      | succ b ihb =>
        rw [pow_succ', mul_assoc, map_mul, Module.End.mul_apply]
        have hw : Finsupp.weight (fun _ : Fin N ⊕ Fin N => (2 : ℤ)) (Finsupp.single s (b + 1)) =
            Finsupp.weight (fun _ : Fin N ⊕ Fin N => (2 : ℤ)) (Finsupp.single s b) + 2 := by
          simp only [Finsupp.weight_apply, zero_smul, Finsupp.sum_single_index]
          simp [add_mul]
        rcases s with i | i
        · rw [biAct_X_inl, hw]
          convert M.xl_mem i _ _ _ ihb using 2
          ring
        · rw [biAct_X_inr, hw]
          convert M.xr_mem i _ _ _ ihb using 2
          ring
  rw [f.as_sum, map_sum, LinearMap.sum_apply]
  refine sum_mem fun e he => ?_
  rw [← hf (MvPolynomial.mem_support_iff.mp he)]
  exact key e _

variable (c : Fin N → Fin n) (μ : Fin n → ℕ)

/-- An element of `R ⊗ R` in the algebra over `R ⊗ k[u]`. -/
def toDouble : MvPolynomial (Fin N ⊕ Fin N) k ≃ₐ[k] DoubleRing k c μ := AlgEquiv.refl

theorem smul_toDouble (a : MixedRing k N μ) (p : MvPolynomial (Fin N ⊕ Fin N) k) :
    a • toDouble c μ p = toDouble c μ (mixedToDouble k c μ a * p) :=
  rfl

/-- A complex of bimodules as a module over `R ⊗ k[u]`. -/
@[nolint unusedArguments]
def MixedModule (M : BimoduleComplex k N) (_ : Fin N → Fin n) (_ : Fin n → ℕ) : Type := M.carrier

instance : AddCommGroup (MixedModule M c μ) := M.addCommGroup

instance : Module k (MixedModule M c μ) :=
  inferInstanceAs (Module k M.carrier)

instance : Module (MixedRing k N μ) (MixedModule M c μ) :=
  Module.compHom M.carrier ((biAct M).comp (mixedToDouble k c μ)).toRingHom

instance : IsScalarTower k (MixedRing k N μ) (MixedModule M c μ) :=
  IsScalarTower.of_algebraMap_smul fun r m => by
    change biAct M (mixedToDouble k c μ (algebraMap k _ r)) m = r • m
    rw [AlgHom.commutes, AlgHom.commutes]
    rfl

/-- An element of a complex, in the module over `R ⊗ k[u]`. -/
def toMixed : M.carrier ≃ₗ[k] MixedModule M c μ where
  toFun m := m
  invFun m := m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem smul_toMixed (a : MixedRing k N μ) (m : M.carrier) :
    a • toMixed M c μ m = toMixed M c μ (biAct M (mixedToDouble k c μ a) m) :=
  rfl

theorem mixedToDouble_rename_inl (f : MvPolynomial (Fin N) k) :
    mixedToDouble k c μ (rename Sum.inl f) = rename Sum.inl f :=
  AlgHom.congr_fun (algHom_ext fun i => by simp [mixedToDouble] :
    (mixedToDouble k c μ).comp (rename Sum.inl) = rename Sum.inl) f

theorem mixedToDouble_rename_inr (g : MvPolynomial (ColourVar μ) k) :
    mixedToDouble k c μ (rename Sum.inr g) = rename Sum.inr (aeval (blockVar k c μ) g) :=
  AlgHom.congr_fun (algHom_ext fun x => by simp [mixedToDouble] :
    (mixedToDouble k c μ).comp (rename Sum.inr) = (rename Sum.inr).comp (aeval (blockVar k c μ))) g

/-- The action of a right polynomial moves to the second factor. -/
theorem tmul_ract (A B : BimoduleComplex k N) (f : MvPolynomial (Fin N) k) (a : A.carrier)
    (b : B.carrier) : tmul A B (ract A f a) b = tmul A B a (lact B f b) := by
  induction f using MvPolynomial.induction_on generalizing a b with
  | C r => rw [ract_C, lact_C, BimoduleComplex.smul_tmul, BimoduleComplex.tmul_smul]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, BimoduleComplex.add_tmul,
      BimoduleComplex.tmul_add, hp, hq]
  | mul_X p i hp => rw [ract_mul_X, hp, lact_mul_X, xr_tmul,
      comp_lact B B (B.xl i) (fun j y => B.xl_comm_apply i j y)]

/-- An element of `R ⊗_{R^P} R` in the block bimodule. -/
def ofBlockTensor :
    MvPolynomial (Fin N) k ⊗[blockInvariants k c] MvPolynomial (Fin N) k ≃ₗ[k]
      (blockBimodule k c).carrier :=
  ofSubalgebraTensor (isGradedSubalgebra_blockInvariants k c)

/-- A pure tensor is a translate of the generator. -/
theorem ofBlockTensor_tmul (f g : MvPolynomial (Fin N) k) :
    ofBlockTensor c (f ⊗ₜ[blockInvariants k c] g) =
      ract (blockBimodule k c) g (lact (blockBimodule k c) f (blockOne k c)) :=
  ofSubalgebraTensor_tmul _ f g

variable {c μ} in
/-- `m ⊗ 1` in `M ⊗ R ⊗_{R^P} R`. -/
def tensorBlockOne : M.carrier →ₗ[k] (M.tensor (blockBimodule k c)).carrier :=
  (tmulₗ M (blockBimodule k c)).flip (blockOne k c)

variable {c μ} in
theorem tensorBlockOne_apply (m : M.carrier) :
    tensorBlockOne (c := c) M m = tmul M (blockBimodule k c) m (blockOne k c) :=
  rfl

/-- The action of `R ⊗ k[u]` on `m ⊗ 1` is that on `m`. -/
theorem biAct_tensorBlockOne (a : MixedRing k N μ) (m : M.carrier) :
    biAct (M.tensor (blockBimodule k c)) (mixedToDouble k c μ a) (tensorBlockOne M m) =
      tensorBlockOne M (biAct M (mixedToDouble k c μ a) m) := by
  induction a using MvPolynomial.induction_on generalizing m with
  | C r =>
    have h : ∀ (A : BimoduleComplex k N) (x : A.carrier),
        biAct A (mixedToDouble k c μ (C r)) x = r • x := fun A x => by
      rw [show mixedToDouble k c μ (C r) = algebraMap k _ r from (mixedToDouble k c μ).commutes r,
        AlgHom.commutes]
      rfl
    rw [h, h, map_smul]
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X p s hp =>
    rw [map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    have hs : biAct (M.tensor (blockBimodule k c)) (mixedToDouble k c μ (X s))
        (tensorBlockOne M m) = tensorBlockOne M (biAct M (mixedToDouble k c μ (X s)) m) := by
      rcases s with i | x
      · simp only [mixedToDouble, aeval_X, Sum.elim_inl, biAct_X_inl, tensorBlockOne_apply,
          tensor_xl_tmul]
      · simp only [mixedToDouble, aeval_X, Sum.elim_inr, biAct_rename_inr, tensorBlockOne_apply,
          ract_tensor_tmul, tmul_ract]
        exact congrArg _ (lact_blockOne (blockVar_mem_blockInvariants c x)).symm
    rw [hs, hp]

/-- The bilinear map behind the comparison. -/
def blockBaseChangeBilinear : MixedModule M c μ →ₗ[k] DoubleRing k c μ →ₗ[k]
    (M.tensor (blockBimodule k c)).carrier :=
  LinearMap.mk₂ k (fun m p => biAct (M.tensor (blockBimodule k c))
      ((toDouble c μ).symm p) (tensorBlockOne M ((toMixed M c μ).symm m)))
    (fun m m' p => by simp only [map_add])
    (fun r m p => by simp only [map_smul])
    (fun m p p' => LinearMap.congr_fun (map_add (biAct (M.tensor (blockBimodule k c))) _ _) _)
    (fun r m p => LinearMap.congr_fun (map_smul (biAct (M.tensor (blockBimodule k c))) r _) _)

theorem blockBaseChangeBilinear_balanced (a : MixedRing k N μ) (m : MixedModule M c μ)
    (p : DoubleRing k c μ) :
    blockBaseChangeBilinear M c μ (a • m) p = blockBaseChangeBilinear M c μ m (a • p) := by
  obtain ⟨m, rfl⟩ := (toMixed M c μ).surjective m
  let p' : MvPolynomial (Fin N ⊕ Fin N) k := p
  change biAct (M.tensor (blockBimodule k c)) p'
      (tensorBlockOne M (biAct M (mixedToDouble k c μ a) m)) =
    biAct (M.tensor (blockBimodule k c)) (mixedToDouble k c μ a * p') (tensorBlockOne M m)
  rw [← biAct_tensorBlockOne, ← Module.End.mul_apply, ← map_mul, mul_comm]

/-- The comparison map from the base change to `M ⊗ R ⊗_{R^P} R`. -/
def blockBaseChange : MixedModule M c μ ⊗[MixedRing k N μ] DoubleRing k c μ →ₗ[k]
    (M.tensor (blockBimodule k c)).carrier where
  toFun := TensorProduct.liftAddHom
    { toFun := fun m => (blockBaseChangeBilinear M c μ m).toAddMonoidHom
      map_zero' := by ext p; simp
      map_add' := fun m m' => by ext p; simp }
    (blockBaseChangeBilinear_balanced M c μ)
  map_add' := map_add _
  map_smul' r t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m p =>
      rw [TensorProduct.smul_tmul']
      exact LinearMap.congr_fun (map_smul (blockBaseChangeBilinear M c μ) r m) p
    | add x y hx hy =>
      simp only [RingHom.id_apply] at hx hy ⊢
      rw [smul_add, map_add, map_add, smul_add, hx, hy]

theorem blockBaseChange_tmul (m : M.carrier) (p : MvPolynomial (Fin N ⊕ Fin N) k) :
    blockBaseChange M c μ (toMixed M c μ m ⊗ₜ[MixedRing k N μ] toDouble c μ p) =
      biAct (M.tensor (blockBimodule k c)) p (tensorBlockOne M m) :=
  rfl

variable (hμ : ∀ s, (Finset.univ.filter fun p => c p = s).card = μ s)

variable [IsDomain k]

include hμ in
/-- The comparison map is bijective, with inverse `m ⊗ (f ⊗ g) ↦ m f ⊗ g`. -/
theorem exists_blockBaseChange_inverse :
    ∃ G : (M.tensor (blockBimodule k c)).carrier →ₗ[k]
        MixedModule M c μ ⊗[MixedRing k N μ] DoubleRing k c μ,
      (∀ x, blockBaseChange M c μ (G x) = x) ∧ (∀ t, G (blockBaseChange M c μ t) = t) ∧
        ∀ (m : M.carrier) (f g : MvPolynomial (Fin N) k),
          G (tmul M (blockBimodule k c) m
              (ofBlockTensor c (f ⊗ₜ[blockInvariants k c] g))) =
            toMixed M c μ (ract M f m) ⊗ₜ[MixedRing k N μ]
              toDouble c μ (rename Sum.inr g) := by
  classical
    let G₀ : M.carrier → MvPolynomial (Fin N) k → MvPolynomial (Fin N) k →
      MixedModule M c μ ⊗[MixedRing k N μ] DoubleRing k c μ := fun m f g =>
    toMixed M c μ (ract M f m) ⊗ₜ[MixedRing k N μ]
      toDouble c μ (rename Sum.inr g)
  have hbal : ∀ (m : M.carrier) (s : blockInvariants k c) (f g : MvPolynomial (Fin N) k),
      G₀ m (s.1 * f) g = G₀ m f (s.1 * g) := by
    intro m s f g
    obtain ⟨s₀, hs₀⟩ := exists_aeval_blockVar_eq c hμ s.2
    simp only [G₀]
    rw [map_mul, Module.End.mul_apply, map_mul, ← hs₀]
    have h1 : toMixed M c μ (ract M (aeval (blockVar k c μ) s₀) (ract M f m)) =
        (rename Sum.inr s₀ : MixedRing k N μ) • toMixed M c μ (ract M f m) := by
      rw [smul_toMixed, mixedToDouble_rename_inr, biAct_rename_inr]
    rw [h1, TensorProduct.smul_tmul, smul_toDouble, mixedToDouble_rename_inr, ← map_mul]
  let inner : M.carrier → (MvPolynomial (Fin N) k ⊗[blockInvariants k c] MvPolynomial (Fin N) k →+
      MixedModule M c μ ⊗[MixedRing k N μ] DoubleRing k c μ) := fun m =>
    TensorProduct.liftAddHom
      { toFun := fun f =>
          { toFun := fun g => G₀ m f g
            map_zero' := by
              simp only [G₀, map_zero]
              exact TensorProduct.tmul_zero _ _
            map_add' := fun g g' => by
              simp only [G₀, map_add]
              exact TensorProduct.tmul_add _ _ _ }
        map_zero' := by ext g; simp [G₀]
        map_add' := fun f f' => by ext g; simp [G₀, TensorProduct.add_tmul] }
      (fun s f g => hbal m s f g)
  have inner_tmul : ∀ m f g, inner m (f ⊗ₜ g) = G₀ m f g := fun _ _ _ => rfl
  have inner_add : ∀ m m' y, inner (m + m') y = inner m y + inner m' y := by
    intro m m' y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul f g => simp [inner_tmul, G₀, TensorProduct.add_tmul]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; abel
  have inner_smul : ∀ (r : k) m y, inner (r • m) y = r • inner m y := by
    intro r m y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      simp only [inner_tmul, G₀, map_smul]
      exact (TensorProduct.smul_tmul' r _ _).symm
    | add x y hx hy => rw [map_add, map_add, smul_add, hx, hy]
  have smul_inner : ∀ (r : k) m y, inner m (r • y) = r • inner m y := by
    intro r m y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      rw [TensorProduct.smul_tmul', inner_tmul, inner_tmul]
      simp only [G₀, map_smul, LinearMap.smul_apply]
      exact (TensorProduct.smul_tmul' r _ _).symm
    | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  let L : M.carrier →ₗ[k] (blockBimodule k c).carrier →ₗ[k]
      MixedModule M c μ ⊗[MixedRing k N μ] DoubleRing k c μ :=
    LinearMap.mk₂ k (fun m y => inner m ((ofBlockTensor c).symm y))
      (fun m m' y => inner_add m m' _) (fun r m y => inner_smul r m _)
      (fun m y y' => by rw [map_add, map_add]) (fun r m y => by rw [map_smul]; exact smul_inner _ _ _)
  have hL : ∀ i m y, L (M.xr i m) y = L m ((blockBimodule k c).xl i y) := by
    intro i m y
    obtain ⟨y, rfl⟩ := (ofBlockTensor c).surjective y
    simp only [L, LinearMap.mk₂_apply]
    rw [show (blockBimodule k c).xl i (ofBlockTensor c y) =
      ofBlockTensor c ((X i ⊗ₜ[blockInvariants k c] (1 : MvPolynomial (Fin N) k)) * y) from
      rfl, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, inner_tmul, inner_tmul, one_mul]
      simp only [G₀]
      congr 2
      rw [mul_comm, ract_mul_X]
    | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy]
  let G := tensorLift M (blockBimodule k c) L hL
  have hG : ∀ m f g, G (tmul M (blockBimodule k c) m (ofBlockTensor c (f ⊗ₜ g))) =
      G₀ m f g := fun m f g => by
    simp only [G, tensorLift_tmul, L, LinearMap.mk₂_apply, LinearEquiv.symm_apply_apply, inner_tmul]
  have hone : ∀ m, G (tensorBlockOne M m) = toMixed M c μ m ⊗ₜ[MixedRing k N μ] toDouble c μ 1 := fun m => by
    rw [tensorBlockOne_apply, show blockOne k c =
      ofBlockTensor c (1 ⊗ₜ[blockInvariants k c] (1 : MvPolynomial (Fin N) k)) from rfl, hG]
    simp only [G₀, map_one]
    rfl
  have hprod : ∀ (m : M.carrier) (f g : MvPolynomial (Fin N) k),
      biAct (M.tensor (blockBimodule k c)) (rename Sum.inl f * rename Sum.inr g)
        (tensorBlockOne M m) =
      tmul M (blockBimodule k c) (lact M f m)
        (ofBlockTensor c (1 ⊗ₜ[blockInvariants k c] g)) := by
    intro m f g
    rw [map_mul, Module.End.mul_apply, biAct_rename_inr, biAct_rename_inl, tensorBlockOne_apply,
      ract_tensor_tmul, lact_tensor_tmul, ofBlockTensor_tmul, map_one]
    rfl
  refine ⟨G, fun x => ?_, fun t => ?_, hG⟩
  · induction x using BimoduleComplex.tensor_induction with
    | tmul m y =>
      obtain ⟨y, rfl⟩ := (ofBlockTensor c).surjective y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul f g =>
        rw [hG]
        simp only [G₀]
        rw [blockBaseChange_tmul]
        rw [biAct_rename_inr, tensorBlockOne_apply, ract_tensor_tmul, tmul_ract,
          lact_ract_comm, ← ofBlockTensor_tmul]
      | add x y hx hy => rw [map_add, BimoduleComplex.tmul_add, map_add, map_add, hx, hy]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  · induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m p =>
      obtain ⟨m, rfl⟩ := (toMixed M c μ).surjective m
      obtain ⟨q, rfl⟩ := (toDouble (k := k) c μ).surjective p
      rw [blockBaseChange_tmul]
      induction q using double_induction with
      | mul f g =>
        rw [hprod, hG]
        simp only [G₀, map_one, Module.End.one_apply]
        have h1 : toMixed M c μ (lact M f m) =
            (rename Sum.inl f : MixedRing k N μ) • toMixed M c μ m := by
          rw [smul_toMixed, mixedToDouble_rename_inl, biAct_rename_inl]
        rw [h1, TensorProduct.smul_tmul, smul_toDouble, mixedToDouble_rename_inl]
      | add x y hx hy =>
        rw [map_add, LinearMap.add_apply, map_add, hx, hy, map_add, TensorProduct.tmul_add]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

include hμ in
theorem blockBaseChange_bijective : Function.Bijective (blockBaseChange M c μ) := by
  obtain ⟨G, h1, h2, -⟩ := exists_blockBaseChange_inverse M c μ hμ
  exact Function.bijective_iff_has_inverse.2 ⟨G, h2, h1⟩

omit [IsDomain k] in
/-- The comparison commutes with the differentials. -/
theorem d_blockBaseChange_tmul (m : M.carrier) (p : DoubleRing k c μ) :
    (M.tensor (blockBimodule k c)).d
        (blockBaseChange M c μ (toMixed M c μ m ⊗ₜ[MixedRing k N μ] p)) =
      blockBaseChange M c μ (toMixed M c μ (M.d m) ⊗ₜ[MixedRing k N μ] p) := by
  obtain ⟨p, rfl⟩ := (toDouble (k := k) c μ).surjective p
  rw [blockBaseChange_tmul, blockBaseChange_tmul,
    biAct_comm _ (fun i x => (M.tensor (blockBimodule k c)).d_xl_apply i x)
      (fun i x => (M.tensor (blockBimodule k c)).d_xr_apply i x)]
  congr 1
  rw [tensorBlockOne_apply, tensor_d_tmul, tensorBlockOne_apply]
  exact add_eq_left.2 (tmul_zero M (blockBimodule k c) (M.sign m))

include hμ in
/-- The comparison respects the pieces. -/
theorem map_blockBaseChange_piece (a b : ℤ) :
    (Submodule.span k {t | ∃ (p : ℤ) (m : M.carrier) (v : DoubleRing k c μ),
      m ∈ M.piece p b ∧ v ∈ doublePiece k c μ (a - p) ∧
        toMixed M c μ m ⊗ₜ[MixedRing k N μ] v = t}).map (blockBaseChange M c μ) =
      (M.tensor (blockBimodule k c)).piece a b := by
  obtain ⟨G, h1, -, hG⟩ := exists_blockBaseChange_inverse M c μ hμ
  apply le_antisymm
  · rw [Submodule.map_span_le]
    rintro _ ⟨p, m, v, hm, hv, rfl⟩
    obtain ⟨v, rfl⟩ := (toDouble (k := k) c μ).surjective v
    rw [blockBaseChange_tmul]
    have h := biAct_mem_piece (M.tensor (blockBimodule k c)) (f := v) hv
      (tmul_mem_piece M (blockBimodule k c) hm
        (blockOne_mem_piece c))
    simpa only [add_zero, add_sub_cancel, tensorBlockOne_apply] using h
  · intro x hx
    refine tensor_piece_induction M (blockBimodule k c)
      (motive := fun x => x ∈ _) (fun p q m y hm hy => ?_) (zero_mem _)
      (fun _ _ => add_mem) (fun r _ => Submodule.smul_mem _ r) x hx
    obtain ⟨y, rfl⟩ := (ofBlockTensor c).surjective y
    change y ∈ (if b - q = 0 then subalgebraTensorPiece (blockInvariants k c) (a - p) else ⊥) at hy
    by_cases hq : b - q = 0
    · obtain rfl : q = b := by omega
      rw [if_pos hq] at hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨r, f, g, hf, hg, rfl⟩ := hy
        refine ⟨G (tmul M (blockBimodule k c) m (ofBlockTensor c
          (f ⊗ₜ[blockInvariants k c] g))), ?_, h1 _⟩
        rw [hG]
        exact Submodule.subset_span ⟨p + r, ract M f m, _, ract_mem_piece M hf hm,
          rename_inr_mem_doublePiece c (by rwa [show a - (p + r) = a - p - r by ring]), rfl⟩
      | zero =>
        rw [map_zero, BimoduleComplex.tmul_zero]
        exact zero_mem _
      | add y y' _ _ hy hy' =>
        rw [map_add, BimoduleComplex.tmul_add]
        exact add_mem hy hy'
      | smul r y _ hy =>
        rw [map_smul, BimoduleComplex.tmul_smul]
        exact Submodule.smul_mem _ r hy
    · rw [if_neg hq, Submodule.mem_bot] at hy
      rw [hy, map_zero, BimoduleComplex.tmul_zero]
      exact zero_mem _

end Soergel
