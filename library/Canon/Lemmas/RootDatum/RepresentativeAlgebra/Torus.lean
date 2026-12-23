import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.TorusWeights
import Canon.Lemmas.RootDatum.RepresentativeAlgebra.Group
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# The torus of a based root datum

The restriction of a function to the monomials in the cocharacters is a combination of the
characters in the lattice: this is a surjective map of Hopf algebras onto the group algebra of
the lattice, a torus, and its Lie algebra is spanned by the derivations of the cocharacters.

## Main definitions and results

* `RootPairing.Base.FunctionRing.torus`: the map to the group algebra.
* `RootPairing.Base.FunctionRing.torus_surjective`: it is a closed immersion of a torus.
* `RootPairing.Base.FunctionRing.lieMap_genY`: the derivation of a cocharacter.
* `RootPairing.Base.FunctionRing.mem_weightSpace_toComod`: the weights of a representation.
-/

noncomputable section

open Function HopfAlgebra
open scoped TensorProduct

attribute [local instance] UniversalEnvelopingAlgebra.hopfAlgebra

namespace RootPairing.Base.FunctionRing

universe u

variable {ι X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {k : Type u} [Field k] {b : P.Base}

/-- The element of the generating algebra of a monomial in the cocharacters. -/
def word : FreeMonoid Y →* b.genAlgebra k :=
  FreeMonoid.lift (b.genY k)

variable (k P) in
/-- The value of a character on the monomials in the cocharacters. -/
def weightChar (μ : X) : FreeMonoid Y →* k :=
  FreeMonoid.lift fun y => ((P.toLinearMap μ y : ℤ) : k)

variable (k P) in
/-- The values of a combination of characters on the monomials in the cocharacters. -/
def charEval : AddMonoidAlgebra k X →ₗ[k] FreeMonoid Y → k :=
  Finsupp.linearCombination k (fun μ => ⇑(weightChar P k μ)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

/-- The value of `charEval` at a character. -/
theorem charEval_single (μ : X) (c : k) :
    charEval P k (AddMonoidAlgebra.single μ c) = c • ⇑(weightChar P k μ) := by
  simp [charEval]

/-- A weight vector is an eigenvector of the monomials. -/
theorem ρ_word_apply {M : Hopf.FDRep k (b.genAlgebra k)} {μ : X} {v : M.V}
    (hv : v ∈ weightVectors M μ) (w : FreeMonoid Y) :
    M.ρ (word w) v = weightChar P k μ w • v := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul y w ih =>
    rw [map_mul, map_mul, map_mul, Module.End.mul_apply, ih, map_smul, word, weightChar,
      FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of, mem_weightVectors.1 hv y, smul_smul,
      mul_comm]

variable [CharZero k]

/-- Combinations of characters are determined by their values. -/
theorem charEval_injective : Injective (charEval P k) := by
  have hinj : Injective (weightChar P k) := fun μ ν h => by
    refine P.toPerfPair.injective (LinearMap.ext fun y => ?_)
    have hy := DFunLike.congr_fun h (FreeMonoid.of y)
    rw [weightChar, weightChar, FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of] at hy
    exact Int.cast_injective hy
  exact ((linearIndependent_monoidHom (FreeMonoid Y) k).comp _ hinj).finsuppLinearCombination_injective.comp
    (AddMonoidAlgebra.coeffLinearEquiv k).injective

/-- The values of a function on the monomials in the cocharacters. -/
def restriction : b.FunctionRing k →ₗ[k] FreeMonoid Y → k where
  toFun f w := toForm k b f (word w)
  map_add' f g := funext fun w => by simp only [map_add, LinearMap.add_apply, Pi.add_apply]
  map_smul' c f := funext fun w => by
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, RingHom.id_apply]

omit [CharZero k] in
/-- The restriction of the coefficient at a weight vector. -/
theorem restriction_coefficient {M : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M) {μ : X}
    {v : M.V} (hv : v ∈ weightVectors M μ) (φ : Module.Dual k M.V) :
    restriction (coefficient hM v φ) = charEval P k (AddMonoidAlgebra.single μ (φ v)) := by
  funext w
  rw [charEval_single, Pi.smul_apply, smul_eq_mul]
  show toForm k b (coefficient hM v φ) (word w) = _
  rw [toForm_coefficient, ρ_word_apply hv, map_smul, smul_eq_mul, mul_comm]

omit [CharZero k] in
/-- A property linear in the function holds if it holds for the coefficients at weight
vectors. -/
theorem weight_induction {p : b.FunctionRing k → Prop}
    (coeff : ∀ (M : Hopf.FDRep k (b.genAlgebra k)) (hM : b.IsWeighted M) μ v φ,
      v ∈ weightVectors M μ → p (coefficient hM v φ))
    (zero : p 0) (add : ∀ f g, p f → p g → p (f + g)) (smul : ∀ (c : k) f, p f → p (c • f))
    (f : b.FunctionRing k) : p f := by
  induction f using FunctionRing.induction with
  | coeff M hM v φ =>
    have hv : v ∈ ⨆ μ, weightVectors M μ := hM.iSup_weightVectors ▸ Submodule.mem_top
    show p (coefficientMap hM φ v)
    induction hv using Submodule.iSup_induction' with
    | mem μ x hx => exact coeff M hM μ x φ hx
    | zero => rw [map_zero]; exact zero
    | add x y _ _ hx hy => rw [map_add]; exact add _ _ hx hy
  | zero => exact zero
  | add f g hf hg => exact add f g hf hg
  | smul c f hf => exact smul c f hf

/-- The restriction of every function is a combination of characters. -/
theorem restriction_mem_range (f : b.FunctionRing k) :
    restriction f ∈ LinearMap.range (charEval P k) := by
  induction f using weight_induction with
  | coeff M hM μ v φ hv =>
    rw [restriction_coefficient hM hv]
    exact LinearMap.mem_range_self _ _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | smul c f hf => rw [map_smul]; exact Submodule.smul_mem _ c hf

/-- The combination of characters of a function, linearly. -/
def torusLinear : b.FunctionRing k →ₗ[k] AddMonoidAlgebra k X :=
  (LinearEquiv.ofInjective (charEval P k) charEval_injective).symm.toLinearMap ∘ₗ
    restriction.codRestrict _ restriction_mem_range

/-- The value on the coefficient at a weight vector. -/
theorem torusLinear_coefficient {M : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M) {μ : X}
    {v : M.V} (hv : v ∈ weightVectors M μ) (φ : Module.Dual k M.V) :
    torusLinear (coefficient hM v φ) = AddMonoidAlgebra.single μ (φ v) := by
  refine (LinearEquiv.symm_apply_eq _).2 (Subtype.ext ?_)
  exact restriction_coefficient hM hv φ

/-- The value at one. -/
theorem torusLinear_one : torusLinear (1 : b.FunctionRing k) = 1 := by
  have h1 : (1 : b.FunctionRing k) =
      coefficient (IsWeighted.unit (b := b) (k := k)) (1 : k) (LinearMap.id : k →ₗ[k] k) :=
    Subtype.ext Hopf.FDRep.one_eq_toConv_coeff
  have h0 : (1 : k) ∈ weightVectors
      (CategoryTheory.MonoidalCategoryStruct.tensorUnit (Hopf.FDRep k (b.genAlgebra k))) 0 :=
    mem_weightVectors.2 fun y => by
      show Coalgebra.counit (R := k) (b.genY k y) * (1 : k) = _
      rw [genY, show Coalgebra.counit (R := k)
          (UniversalEnvelopingAlgebra.ι k (FreeLieAlgebra.of k (Sum.inr (Sum.inr y)) :
            FreeLieAlgebra k (b.support ⊕ b.support ⊕ Y))) = 0 from
        UniversalEnvelopingAlgebra.hopfAlgebra.counit_ι k _ _, zero_mul, map_zero,
        LinearMap.zero_apply, Int.cast_zero, zero_smul]
  rw [h1, torusLinear_coefficient _ h0]
  rfl

open CategoryTheory MonoidalCategory in
/-- It is multiplicative. -/
theorem torusLinear_mul (f g : b.FunctionRing k) :
    torusLinear (f * g) = torusLinear f * torusLinear g := by
  induction f using weight_induction with
  | coeff M hM μ v φ hv =>
    induction g using weight_induction with
    | coeff N hN ν w ψ hw =>
      have hvw : v ⊗ₜ[k] w ∈ weightVectors (M ⊗ N) (μ + ν) := mem_weightVectors.2 fun y => by
        rw [genY, tensor_ρ_ι, ← genY, mem_weightVectors.1 hv y, mem_weightVectors.1 hw y,
          TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', ← add_smul, map_add,
          LinearMap.add_apply, Int.cast_add]
      have key : coefficient hM v φ * coefficient hN w ψ = coefficient (hM.tensor hN) (v ⊗ₜ[k] w)
          (TensorProduct.dualDistrib k M.V N.V (φ ⊗ₜ[k] ψ)) :=
        Subtype.ext (Hopf.FDRep.toConv_coeff_mul_toConv_coeff _ _ v φ w ψ)
      rw [key, torusLinear_coefficient _ hvw, torusLinear_coefficient hM hv,
        torusLinear_coefficient hN hw, AddMonoidAlgebra.single_mul_single,
        TensorProduct.dualDistrib_apply]
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add f g hf hg => rw [mul_add, map_add, map_add, hf, hg, mul_add]
    | smul c f hf => rw [Algebra.mul_smul_comm, map_smul, map_smul, hf, Algebra.mul_smul_comm]
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add f g hf hg => rw [add_mul, map_add, map_add, hf, hg, add_mul]
  | smul c f hf => rw [Algebra.smul_mul_assoc, map_smul, map_smul, hf, Algebra.smul_mul_assoc]

/-- It respects the coproducts. -/
theorem torusLinear_comul (f : b.FunctionRing k) :
    TensorProduct.map torusLinear torusLinear (Coalgebra.comul (R := k) f) =
      Coalgebra.comul (R := k) (torusLinear f) := by
  induction f using weight_induction with
  | coeff M hM μ v φ hv =>
    set e := Module.finBasis k M.V
    rw [comul_coefficient, map_sum, torusLinear_coefficient hM hv,
      AddMonoidAlgebra.comul_single]
    simp only [TensorProduct.map_tmul, torusLinear_coefficient hM hv, CommSemiring.comul_apply,
      AddMonoidAlgebra.lsingle_apply, Module.Basis.coord_apply]
    have h1 : ∀ i, torusLinear (coefficient hM (e i) φ) ⊗ₜ[k]
        AddMonoidAlgebra.single μ (e.repr v i) =
          torusLinear (coefficientMap hM φ (e.repr v i • e i)) ⊗ₜ[k]
            AddMonoidAlgebra.single μ (1 : k) := fun i => by
      rw [map_smul, map_smul, TensorProduct.smul_tmul, AddMonoidAlgebra.smul_single, smul_eq_mul,
        mul_one]
      rfl
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← TensorProduct.sum_tmul, ← map_sum, ← map_sum,
      e.sum_repr]
    show torusLinear (coefficient hM v φ) ⊗ₜ[k] _ = _
    rw [torusLinear_coefficient hM hv]
    rw [show AddMonoidAlgebra.single μ (φ v) = φ v • AddMonoidAlgebra.single μ (1 : k) by
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]]
    exact TensorProduct.smul_tmul _ _ _
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | smul c f hf => simp only [map_smul, hf]

/-- It respects the counits. -/
theorem counit_torusLinear (f : b.FunctionRing k) :
    Coalgebra.counit (R := k) (torusLinear f) = Coalgebra.counit (R := k) f := by
  induction f using weight_induction with
  | coeff M hM μ v φ hv =>
    rw [torusLinear_coefficient hM hv, counit_apply, toForm_coefficient, map_one]
    simp
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | smul c f hf => simp only [map_smul, hf]

variable (k b) in
/-- **The torus of the group of a based root datum.** -/
def torus : b.FunctionRing k →ₐc[k] AddMonoidAlgebra k X :=
  BialgHom.ofAlgHom (AlgHom.ofLinearMap torusLinear torusLinear_one torusLinear_mul)
    (AlgHom.ext counit_torusLinear) (AlgHom.ext torusLinear_comul)

/-- The torus on the coefficient at a weight vector. -/
theorem torus_coefficient {M : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M) {μ : X}
    {v : M.V} (hv : v ∈ weightVectors M μ) (φ : Module.Dual k M.V) :
    torus k b (coefficient hM v φ) = AddMonoidAlgebra.single μ (φ v) :=
  torusLinear_coefficient hM hv φ

/-- The weight vectors are weight vectors of the torus. -/
theorem mem_weightSpace_toComod {M : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M)
    {μ : X} {v : M.V} (hv : v ∈ weightVectors M μ) :
    v ∈ FDComod.weightSpace (torus k b) (toComod hM) μ := by
  rw [FDComod.mem_weightSpace]
  show (torus k b).toCoalgHom.toLinearMap.lTensor M.V (coaction hM v) = _
  rw [coaction_apply, map_sum]
  set e := Module.finBasis k M.V
  conv_rhs => rw [← e.sum_repr v, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.lTensor_tmul, TensorProduct.smul_tmul, AddMonoidAlgebra.smul_single, smul_eq_mul,
    mul_one]
  exact congrArg (e i ⊗ₜ[k] ·) (torus_coefficient hM hv (e.coord i))

/-- The derivation of a cocharacter is the tangent vector of the torus along it. -/
theorem lieMap_genY (y : Y) :
    lieMap k b (FreeLieAlgebra.of k (Sum.inr (Sum.inr y))) =
      torusLie (torus k b) ((Int.castAddHom k).comp (P.toLinearMap.flip y).toAddMonoidHom) := by
  refine PointDerivation.ext fun f => ?_
  induction f using weight_induction with
  | coeff M hM μ v φ hv =>
    rw [toForm_torusLie, torus_coefficient hM hv, characterForm_single, toForm_lieMap,
      toForm_coefficient]
    show φ (M.ρ (b.genY k y) v) = _
    rw [mem_weightVectors.1 hv y, map_smul, smul_eq_mul, mul_comm]
    rfl
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | smul c f hf => simp only [map_smul, hf]

/-- A weight with a form that sees it occurs in the image of the torus, and so does its
negative. -/
theorem single_mem_range_torus_of_form {M : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M)
    {l : X} {v : M.V} {c : Module.Dual k M.V}
    (hcy : ∀ y z, c (M.ρ (b.genY k y) z) = ((P.toLinearMap l y : ℤ) : k) * c z) (hcv : c v = 1) :
    AddMonoidAlgebra.single l (1 : k) ∈ (torus k b : b.FunctionRing k →ₐ[k] _).range ∧
      AddMonoidAlgebra.single (-l) (1 : k) ∈ (torus k b : b.FunctionRing k →ₐ[k] _).range := by
  classical
  set ρ := hM.toWeightRep
  have hc : ∀ μ, μ ≠ l → ∀ z ∈ weightVectors M μ, c z = 0 := fun μ hμ z hz => by
    obtain ⟨y, hy'⟩ : ∃ y, P.toLinearMap μ y ≠ P.toLinearMap l y := by
      by_contra! h
      exact hμ (P.toPerfPair.injective (LinearMap.ext h))
    have h := hcy y z
    rw [mem_weightVectors.1 hz y, map_smul, smul_eq_mul, ← sub_eq_zero, ← sub_mul,
      mul_eq_zero, sub_eq_zero] at h
    exact h.resolve_left fun h => hy' (Int.cast_injective (α := k) h)
  have hv' : c (ρ.component l v) = 1 := by
    have h : c ∘ₗ ρ.component l = c := ρ.hom_ext fun μ z hz => by
      rw [LinearMap.comp_apply, ρ.component_apply_of_mem l hz]
      split_ifs with h
      · rfl
      · rw [map_zero, hc μ h z hz]
    exact (LinearMap.congr_fun h v).trans hcv
  refine ⟨⟨coefficient hM (ρ.component l v) c, ?_⟩, ?_⟩
  · show torus k b (coefficient hM (ρ.component l v) c) = _
    rw [torus_coefficient hM (ρ.component_mem l v), hv']
  · have hd : b.IsWeighted (k := k) { V := Module.Dual k M.V, ρ := Hopf.dualRep M.ρ } := hM.dual
    have hcd : c ∈ weightVectors
        ({ V := Module.Dual k M.V, ρ := Hopf.dualRep M.ρ } : Hopf.FDRep k (b.genAlgebra k))
          (-l) := mem_weightVectors.2 fun y => LinearMap.ext fun z => by
      refine (dual_ρ_ι M _ c z).trans ((congrArg Neg.neg (hcy y z)).trans ?_)
      rw [map_neg, LinearMap.neg_apply, Int.cast_neg, LinearMap.smul_apply, smul_eq_mul, neg_mul]
    refine ⟨coefficient hd c (Module.Dual.eval k M.V (ρ.component l v)), ?_⟩
    show torus k b (coefficient hd c _) = _
    rw [torus_coefficient hd hcd, Module.Dual.eval_apply, hv']

variable [Fintype ι] [P.IsReduced]

/-- A dominant weight occurs in the image of the torus, and so does its negative. -/
theorem single_mem_range_torus {l : X} (hl : l ∈ dominant b) :
    AddMonoidAlgebra.single l (1 : k) ∈ (torus k b : b.FunctionRing k →ₐ[k] _).range ∧
      AddMonoidAlgebra.single (-l) (1 : k) ∈ (torus k b : b.FunctionRing k →ₐ[k] _).range := by
  obtain ⟨v, c, -, hcy, -, hcv, -⟩ := exists_topForm_simpleModule k hl
  exact single_mem_range_torus_of_form (isWeighted_simpleModule hl) hcy hcv

/-- The torus is a closed subgroup. -/
theorem torus_surjective : Surjective (torus k b) := by
  have hρ : b.twoRho ∈ dominant b := fun i hi => by rw [b.coroot'_twoRho hi]; norm_num
  set R := (torus k b : b.FunctionRing k →ₐ[k] AddMonoidAlgebra k X).range
  have hsingle : ∀ x : X, AddMonoidAlgebra.single x (1 : k) ∈ R := fun x => by
    classical
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i ∈ b.support, -P.coroot' i x ≤ N :=
      ⟨(Finset.univ.sum fun i : ι => (P.coroot' i x).natAbs), fun i _ => by
        have h := Finset.single_le_sum (f := fun i : ι => (P.coroot' i x).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have h' := neg_le_abs (P.coroot' i x)
        rw [Int.abs_eq_natAbs] at h'
        exact h'.trans (by exact_mod_cast h)⟩
    have hx : x + N • b.twoRho ∈ dominant b := fun i hi => by
      rw [map_add, map_nsmul, b.coroot'_twoRho hi, nsmul_eq_mul]
      have := hN i hi
      omega
    have h := mul_mem (single_mem_range_torus (k := k) hx).1
      (single_mem_range_torus (k := k) ((dominant b).nsmul_mem hρ N)).2
    rwa [AddMonoidAlgebra.single_mul_single, mul_one, add_neg_cancel_right] at h
  intro a
  suffices a ∈ R from this
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => exact R.zero_mem
  | add f g hf hg => exact R.add_mem hf hg
  | single x c =>
    rw [show AddMonoidAlgebra.single x c = c • AddMonoidAlgebra.single x (1 : k) by
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]]
    exact R.smul_mem (hsingle x) c

end RootPairing.Base.FunctionRing
