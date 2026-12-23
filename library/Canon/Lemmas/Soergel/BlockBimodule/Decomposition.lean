import Canon.Lemmas.Soergel.BlockBimodule.FreeBasis
import Canon.Lemmas.Soergel.ChainSummands

/-!
# Tensor products of two nested block bimodules

If the colouring `c₀` refines `c` and has intervals as colours, `R ⊗_{R^{P₀}} R ⊗_R R ⊗_{R^P} R`
is the sum of the shifts of `R ⊗_{R^P} R` by twice the exponent sums of the monomial basis of `R`
over `R^{P₀}`: the middle factor is expanded in that basis.  So tensoring with the first bimodule
multiplies the triply graded homology by the Poincaré polynomial of the Young subgroup of `c₀`.

## Main results

* `Soergel.blockSplit`, `Soergel.blockJoin`: the maps of the summands.
* `Soergel.HHH.nonempty_linearEquiv_tensor_blockBimodule_tensor`: the decomposition of homology.
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {ι κ : Type*} {c₀ : Fin n → κ} {c : Fin n → ι}

/-- A colouring refines another when equal colours in the first are equal in the second. -/
def Refines (c₀ : Fin n → κ) (c : Fin n → ι) : Prop := ∀ a b, c₀ a = c₀ b → c a = c b

/-- Polynomials symmetric in coarse blocks are symmetric in the finer ones. -/
theorem blockInvariants_le (h : Refines c₀ c) : blockInvariants k c ≤ blockInvariants k c₀ :=
  fun _ hf a b hab => hf a b (h a b hab)

/-- The piece of a block bimodule in homological degree zero. -/
theorem blockBimodule_piece_zero (c : Fin n → ι) (a : ℤ) :
    (blockBimodule k c).piece a 0 = subalgebraTensorPiece (blockInvariants k c) a := by
  show (if (0 : ℤ) = 0 then _ else ⊥) = _
  exact if_pos rfl

/-- A block bimodule lives in homological degree zero. -/
theorem eq_zero_of_mem_blockBimodule_piece (c : Fin n → ι) {a b : ℤ} (hb : b ≠ 0)
    {t : BlockRing k c} (ht : t ∈ (blockBimodule k c).piece a b) : t = 0 := by
  change t ∈ (if b = 0 then subalgebraTensorPiece _ a else ⊥) at ht
  rwa [if_neg hb, Submodule.mem_bot] at ht

/-- A pure tensor of homogeneous polynomials is homogeneous in a block bimodule. -/
theorem tmul_mem_blockBimodule_piece (c : Fin n → ι) {p q : ℤ} {f g : MvPolynomial (Fin n) k}
    (hf : f ∈ polyPiece k n p) (hg : g ∈ polyPiece k n q) :
    (f ⊗ₜ[blockInvariants k c] g) ∈ subalgebraTensorPiece (blockInvariants k c) (p + q) :=
  Submodule.subset_span ⟨p, f, g, hf, by rwa [add_sub_cancel_left], rfl⟩

variable (k) in
/-- The pure tensors of two block bimodules, as a bilinear map of the underlying rings. -/
def blockTmul (c₀ : Fin n → κ) (c : Fin n → ι) :
    BlockRing k c₀ →ₗ[k] BlockRing k c →ₗ[k]
      ((blockBimodule k c₀).tensor (blockBimodule k c)).carrier :=
  tmulₗ (blockBimodule k c₀) (blockBimodule k c)

/-- Right multiplication by a polynomial on a block bimodule passes a tensor product as left
multiplication on the second factor. -/
theorem blockTmul_mul_right (c₀ : Fin n → κ) (c : Fin n → ι) (f : MvPolynomial (Fin n) k)
    (u : BlockRing k c₀) (v : BlockRing k c) :
    blockTmul k c₀ c (u * ((1 : MvPolynomial (Fin n) k) ⊗ₜ[blockInvariants k c₀] f)) v =
      blockTmul k c₀ c u
        ((f ⊗ₜ[blockInvariants k c] (1 : MvPolynomial (Fin n) k)) * v) := by
  induction f using MvPolynomial.induction_on generalizing u v with
  | C r =>
    have hC : (C r : MvPolynomial (Fin n) k) = r • 1 := by rw [smul_eq_C_mul, mul_one]
    rw [hC, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', mul_smul_comm, smul_mul_assoc,
      ← Algebra.TensorProduct.one_def, ← Algebra.TensorProduct.one_def, mul_one, one_mul,
      LinearMap.map_smul₂, map_smul]
  | add p q hp hq =>
    rw [TensorProduct.tmul_add, TensorProduct.add_tmul, mul_add, add_mul, LinearMap.map_add₂,
      map_add, hp, hq]
  | mul_X p x hp =>
    have h1 : u * ((1 : MvPolynomial (Fin n) k) ⊗ₜ[blockInvariants k c₀] (p * X x)) =
        (1 ⊗ₜ[blockInvariants k c₀] X x) * (u * (1 ⊗ₜ[blockInvariants k c₀] p)) := by
      rw [mul_left_comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm p]
    have h2 : ((p * X x) ⊗ₜ[blockInvariants k c] (1 : MvPolynomial (Fin n) k)) * v =
        (p ⊗ₜ[blockInvariants k c] (1 : MvPolynomial (Fin n) k)) *
          ((X x ⊗ₜ[blockInvariants k c] (1 : MvPolynomial (Fin n) k)) * v) := by
      rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [h1, h2, ← hp]
    exact xr_tmul (blockBimodule k c₀) (blockBimodule k c) x _ _

section Join

variable (h : Refines c₀ c)

include h in
/-- The pure tensor `(p ⊗ x^e) ⊗ (1 ⊗ q)` is balanced in `p` and `q`. -/
theorem blockTmul_join_balanced (e : blockExponents c₀) (s : blockInvariants k c)
    (p q : MvPolynomial (Fin n) k) :
    blockTmul k c₀ c ((s • p) ⊗ₜ[blockInvariants k c₀] monomialOf e.1)
        (1 ⊗ₜ[blockInvariants k c] q) =
      blockTmul k c₀ c (p ⊗ₜ[blockInvariants k c₀] monomialOf e.1)
        (1 ⊗ₜ[blockInvariants k c] (s • q)) := by
  have h1 : (s • p) ⊗ₜ[blockInvariants k c₀] monomialOf e.1 =
      (p ⊗ₜ[blockInvariants k c₀] monomialOf e.1) *
        ((1 : MvPolynomial (Fin n) k) ⊗ₜ[blockInvariants k c₀] s.1) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm (monomialOf e.1)]
    exact TensorProduct.smul_tmul (⟨s.1, blockInvariants_le h s.2⟩ : blockInvariants k c₀) p _
  rw [h1, blockTmul_mul_right]
  refine congrArg _ ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← TensorProduct.smul_tmul]
  exact congrArg (· ⊗ₜ[blockInvariants k c] q) (mul_one s.1).symm

/-- **The map from a summand.** -/
def blockJoin (e : blockExponents c₀) :
    BlockRing k c →ₗ[k] ((blockBimodule k c₀).tensor (blockBimodule k c)).carrier :=
  let β : MvPolynomial (Fin n) k →+ MvPolynomial (Fin n) k →+
      ((blockBimodule k c₀).tensor (blockBimodule k c)).carrier :=
    { toFun := fun p =>
        { toFun := fun q => blockTmul k c₀ c
            (p ⊗ₜ[blockInvariants k c₀] monomialOf e.1)
            ((1 : MvPolynomial (Fin n) k) ⊗ₜ[blockInvariants k c] q)
          map_zero' := by simp
          map_add' := fun q q' => by simp [TensorProduct.tmul_add] }
      map_zero' := by ext q; simp
      map_add' := fun p p' => by ext q; simp [TensorProduct.add_tmul] }
  have hβ : ∀ (s : blockInvariants k c) (p q : MvPolynomial (Fin n) k),
      β (s • p) q = β p (s • q) := blockTmul_join_balanced h e
  { toFun := TensorProduct.liftAddHom β hβ
    map_add' := map_add _
    map_smul' := fun r t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul p q =>
        rw [TensorProduct.smul_tmul']
        show blockTmul k c₀ c ((r • p) ⊗ₜ[blockInvariants k c₀] monomialOf e.1) _ = r • _
        rw [← TensorProduct.smul_tmul', LinearMap.map_smul₂]
        rfl
      | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add] }

/-- The value of `blockJoin` on a pure tensor. -/
theorem blockJoin_tmul (e : blockExponents c₀) (p q : MvPolynomial (Fin n) k) :
    blockJoin h e (p ⊗ₜ[blockInvariants k c] q) =
      blockTmul k c₀ c (p ⊗ₜ[blockInvariants k c₀] monomialOf e.1)
        (1 ⊗ₜ[blockInvariants k c] q) :=
  rfl

end Join

variable [IsDomain k] (hc₀ : HasIntervalFibres c₀) (h : Refines c₀ c)

/-- The coordinate at a monomial of the basis over `R^{P₀}`, linear over the smaller ring of
symmetric polynomials. -/
def blockCoord (e : blockExponents c₀) :
    MvPolynomial (Fin n) k →ₗ[blockInvariants k c] MvPolynomial (Fin n) k where
  toFun f := ((blockBasis hc₀).repr f e).1
  map_add' f g := by simp
  map_smul' s f := by
    have hs : s • f = (⟨s.1, blockInvariants_le h s.2⟩ : blockInvariants k c₀) • f := rfl
    simp only [hs, map_smul, RingHom.id_apply, Finsupp.smul_apply]
    rfl

/-- The coordinate commutes with multiplication by polynomials symmetric in the finer blocks. -/
theorem blockCoord_mul {s : MvPolynomial (Fin n) k} (hs : s ∈ blockInvariants k c₀)
    (e : blockExponents c₀) (f : MvPolynomial (Fin n) k) :
    blockCoord hc₀ h e (s * f) = s * blockCoord hc₀ h e f := by
  show ((blockBasis hc₀).repr ((⟨s, hs⟩ : blockInvariants k c₀) • f) e).1 = _
  rw [map_smul]
  rfl

/-- The coordinates of the monomials of the basis. -/
theorem blockCoord_monomialOf (e e' : blockExponents c₀) :
    blockCoord hc₀ h e (monomialOf e'.1) =
      if e = e' then (1 : MvPolynomial (Fin n) k) else 0 := by
  show ((blockBasis hc₀).repr (monomialOf e'.1) e).1 = _
  rw [← blockBasis_apply hc₀ e', Module.Basis.repr_self]
  by_cases he : e = e'
  · subst he
    rw [Finsupp.single_eq_same, if_pos rfl]
    rfl
  · rw [Finsupp.single_eq_of_ne he, if_neg he]
    rfl

/-- For `f ⊗ g`, the map `p ↦ f a_e(g p)`, linear over the smaller symmetric polynomials. -/
def splitCoeff (e : blockExponents c₀) : BlockRing k c₀ →ₗ[k]
    (MvPolynomial (Fin n) k →ₗ[blockInvariants k c] MvPolynomial (Fin n) k) :=
  let β : MvPolynomial (Fin n) k →+ MvPolynomial (Fin n) k →+
      (MvPolynomial (Fin n) k →ₗ[blockInvariants k c] MvPolynomial (Fin n) k) :=
    { toFun := fun f =>
        { toFun := fun g => LinearMap.mulLeft (blockInvariants k c) f ∘ₗ blockCoord hc₀ h e ∘ₗ
            LinearMap.mulLeft (blockInvariants k c) g
          map_zero' := by ext p; simp
          map_add' := fun g g' => by
            refine LinearMap.ext fun p => ?_
            simp [add_mul, map_add] }
      map_zero' := by ext g p; simp
      map_add' := fun f f' => by
        refine AddMonoidHom.ext fun g => LinearMap.ext fun p => ?_
        simp [add_mul] }
  have hβ : ∀ (s : blockInvariants k c₀) (f g : MvPolynomial (Fin n) k),
      β (s • f) g = β f (s • g) := fun s f g => LinearMap.ext fun p => by
    show (s.1 * f) * blockCoord hc₀ h e (g * p) = f * blockCoord hc₀ h e ((s.1 * g) * p)
    rw [mul_assoc s.1 g, blockCoord_mul hc₀ h s.2, mul_comm s.1 f, mul_assoc]
  { toFun := TensorProduct.liftAddHom β hβ
    map_add' := map_add _
    map_smul' := fun r t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul f g =>
        refine LinearMap.ext fun p => ?_
        rw [TensorProduct.smul_tmul']
        show (r • f) * blockCoord hc₀ h e (g * p) = r • (f * blockCoord hc₀ h e (g * p))
        rw [smul_mul_assoc]
      | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add] }

/-- The value of `splitCoeff` on a pure tensor. -/
theorem splitCoeff_tmul (e : blockExponents c₀) (f g p : MvPolynomial (Fin n) k) :
    splitCoeff hc₀ h e (f ⊗ₜ[blockInvariants k c₀] g) p = f * blockCoord hc₀ h e (g * p) :=
  rfl

/-- The map onto a summand on pure tensors: `splitCoeff` applied to the left factor. -/
def splitAction (e : blockExponents c₀) :
    BlockRing k c₀ →ₗ[k] BlockRing k c →ₗ[k] BlockRing k c where
  toFun u := (LinearMap.rTensor (MvPolynomial (Fin n) k) (splitCoeff hc₀ h e u)).restrictScalars k
  map_add' u u' := by
    refine LinearMap.ext fun v => ?_
    rw [map_add, LinearMap.rTensor_add]
    rfl
  map_smul' r u := by
    refine LinearMap.ext fun v => ?_
    induction v using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul p q =>
      show (splitCoeff hc₀ h e (r • u) p) ⊗ₜ[blockInvariants k c] q =
        r • ((splitCoeff hc₀ h e u p) ⊗ₜ[blockInvariants k c] q)
      rw [map_smul, LinearMap.smul_apply, TensorProduct.smul_tmul']
    | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The value of `splitAction` on pure tensors. -/
theorem splitAction_tmul (e : blockExponents c₀) (f g p q : MvPolynomial (Fin n) k) :
    splitAction hc₀ h e (f ⊗ₜ[blockInvariants k c₀] g) (p ⊗ₜ[blockInvariants k c] q) =
      (f * blockCoord hc₀ h e (g * p)) ⊗ₜ[blockInvariants k c] q :=
  rfl

/-- `splitAction` is balanced over the polynomial ring. -/
theorem splitAction_balanced (e : blockExponents c₀) (i : Fin n) (u : BlockRing k c₀)
    (v : BlockRing k c) :
    splitAction hc₀ h e (((1 : MvPolynomial (Fin n) k) ⊗ₜ[blockInvariants k c₀] X i) * u) v =
      splitAction hc₀ h e u
        ((X i ⊗ₜ[blockInvariants k c] (1 : MvPolynomial (Fin n) k)) * v) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [mul_add, LinearMap.map_add₂, LinearMap.map_add₂, hx, hy]
  | tmul f g =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy]
    | tmul p q =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        one_mul, splitAction_tmul, splitAction_tmul, mul_assoc, mul_left_comm (X i) g]

/-- **The map onto a summand.** -/
def blockSplit (e : blockExponents c₀) :
    ((blockBimodule k c₀).tensor (blockBimodule k c)).carrier →ₗ[k] BlockRing k c :=
  tensorLift (blockBimodule k c₀) (blockBimodule k c) (splitAction hc₀ h e)
    fun i u v => splitAction_balanced hc₀ h e i u v

/-- The value of `blockSplit` on pure tensors. -/
theorem blockSplit_tmul (e : blockExponents c₀) (f g p q : MvPolynomial (Fin n) k) :
    blockSplit hc₀ h e (blockTmul k c₀ c
        (f ⊗ₜ[blockInvariants k c₀] g) (p ⊗ₜ[blockInvariants k c] q)) =
      (f * blockCoord hc₀ h e (g * p)) ⊗ₜ[blockInvariants k c] q :=
  rfl

/-- The maps of different summands are orthogonal, those of one compose to the identity. -/
theorem blockSplit_blockJoin (e e' : blockExponents c₀) (x : BlockRing k c) :
    blockSplit hc₀ h e (blockJoin h e' x) = if e = e' then x else 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    rw [blockJoin_tmul, blockSplit_tmul, mul_one, blockCoord_monomialOf]
    split_ifs
    · rw [mul_one]
    · rw [mul_zero, TensorProduct.zero_tmul]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    split_ifs <;> simp

/-- The summands exhaust the tensor product. -/
theorem sum_blockJoin_blockSplit
    (x : ((blockBimodule k c₀).tensor (blockBimodule k c)).carrier) :
    ∑ e, blockJoin h e (blockSplit hc₀ h e x) = x := by
  induction x using tensor_induction with
  | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
  | tmul u v =>
    change BlockRing k c₀ at u
    change BlockRing k c at v
    show ∑ e, blockJoin h e (blockSplit hc₀ h e (blockTmul k c₀ c u v)) = blockTmul k c₀ c u v
    induction u using TensorProduct.induction_on with
    | zero =>
      rw [LinearMap.map_zero₂]
      simp
    | add a b ha hb =>
      rw [LinearMap.map_add₂]
      simp only [map_add, Finset.sum_add_distrib, ha, hb]
    | tmul f g =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, Finset.sum_add_distrib, ha, hb]
      | tmul p q =>
        simp only [blockSplit_tmul, blockJoin_tmul]
        have hsum : ∑ e : blockExponents c₀,
            ((f * blockCoord hc₀ h e (g * p)) ⊗ₜ[blockInvariants k c₀] monomialOf e.1 :
              BlockRing k c₀) = f ⊗ₜ[blockInvariants k c₀] (g * p) := by
          conv_rhs => rw [← (blockBasis hc₀).sum_repr (g * p), TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [blockBasis_apply, ← TensorProduct.smul_tmul]
          exact congrArg (· ⊗ₜ[blockInvariants k c₀] monomialOf e.1) (mul_comm _ _)
        have hm := blockTmul_mul_right c₀ c p
          (f ⊗ₜ[blockInvariants k c₀] g : BlockRing k c₀)
          (1 ⊗ₜ[blockInvariants k c] q : BlockRing k c)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul] at hm
        rw [← hm, ← hsum, LinearMap.map_sum₂]

omit [IsDomain k] in
/-- A bimodule map out of a tensor product of two block bimodules commutes with differentials,
as these are zero. -/
theorem tensor_blockBimodule_d (c₀ : Fin n → κ) (c : Fin n → ι)
    (x : ((blockBimodule k c₀).tensor (blockBimodule k c)).carrier) :
    ((blockBimodule k c₀).tensor (blockBimodule k c)).d x = 0 := by
  induction x using tensor_induction with
  | tmul u v =>
    rw [tensor_d_tmul]
    have h1 : (blockBimodule k c₀).d u = 0 := rfl
    have h2 : (blockBimodule k c).d v = 0 := rfl
    rw [h1, h2]
    exact (congrArg₂ (· + ·)
      (LinearMap.congr_fun (tmulₗ (blockBimodule k c₀) (blockBimodule k c)).map_zero v)
      ((tmulₗ (blockBimodule k c₀) (blockBimodule k c) _).map_zero)).trans (add_zero 0)
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

/-- `splitAction` commutes with multiplication on the left of the first factor. -/
theorem splitAction_mul_left (e : blockExponents c₀) (f : MvPolynomial (Fin n) k)
    (u : BlockRing k c₀) (v : BlockRing k c) :
    splitAction hc₀ h e ((f ⊗ₜ[blockInvariants k c₀] (1 : MvPolynomial (Fin n) k)) * u) v =
      (f ⊗ₜ[blockInvariants k c] (1 : MvPolynomial (Fin n) k)) * splitAction hc₀ h e u v := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [mul_add, LinearMap.map_add₂, LinearMap.map_add₂, mul_add, hx, hy]
  | tmul f' g =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, mul_add, hx, hy]
    | tmul p q =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, splitAction_tmul, splitAction_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_assoc]

/-- `splitAction` commutes with multiplication on the right of the second factor. -/
theorem splitAction_mul_right (e : blockExponents c₀) (g : MvPolynomial (Fin n) k)
    (u : BlockRing k c₀) (v : BlockRing k c) :
    splitAction hc₀ h e u (((1 : MvPolynomial (Fin n) k) ⊗ₜ[blockInvariants k c] g) * v) =
      ((1 : MvPolynomial (Fin n) k) ⊗ₜ[blockInvariants k c] g) * splitAction hc₀ h e u v := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [LinearMap.map_add₂, LinearMap.map_add₂, mul_add, hx, hy]
  | tmul f' g' =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [mul_add, map_add, map_add, mul_add, hx, hy]
    | tmul p q =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, splitAction_tmul, splitAction_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- `splitAction` lowers the degree by that of the monomial. -/
theorem splitAction_mem (e : blockExponents c₀) {p q r : ℤ} (hr : r = p + q - 2 * ∑ b, (e.1 b : ℤ))
    {u : BlockRing k c₀} {v : BlockRing k c}
    (hu : u ∈ subalgebraTensorPiece (blockInvariants k c₀) p)
    (hv : v ∈ subalgebraTensorPiece (blockInvariants k c) q) :
    splitAction hc₀ h e u v ∈ subalgebraTensorPiece (blockInvariants k c) r := by
  subst hr
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨p₁, f, g, hf, hg, rfl⟩ := hu
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨p₂, f', g', hf', hg', rfl⟩ := hv
      have hco := blockBasis_repr_mem hc₀ (mul_mem_polyPiece k n _ _ g f' hg hf') e
      refine Submodule.subset_span ⟨p₁ + (p - p₁ + p₂ - 2 * ∑ x, (e.1 x : ℤ)), _, g',
        mul_mem_polyPiece k n _ _ f _ hf hco, ?_, rfl⟩
      rwa [show p + q - 2 * ∑ x, (e.1 x : ℤ) - (p₁ + (p - p₁ + p₂ - 2 * ∑ x, (e.1 x : ℤ))) =
        q - p₂ by ring]
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
  | zero => rw [LinearMap.map_zero₂]; exact zero_mem _
  | add x y _ _ hx hy => rw [LinearMap.map_add₂]; exact add_mem hx hy
  | smul r x _ hx => rw [LinearMap.map_smul₂]; exact Submodule.smul_mem _ r hx

omit [IsDomain k] in
/-- `blockJoin` commutes with multiplication on the left. -/
theorem blockJoin_mul_left (e : blockExponents c₀) (i : Fin n) (t : BlockRing k c) :
    blockJoin h e ((X i ⊗ₜ[blockInvariants k c] (1 : MvPolynomial (Fin n) k)) * t) =
      ((blockBimodule k c₀).tensor (blockBimodule k c)).xl i (blockJoin h e t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [mul_zero, map_zero, map_zero]
  | add x y hx hy => rw [mul_add, map_add, map_add, map_add, hx, hy]
  | tmul p q =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, blockJoin_tmul, blockJoin_tmul]
    refine Eq.trans ?_ (tensor_xl_tmul (blockBimodule k c₀) (blockBimodule k c) i _ _).symm
    refine congrArg (blockTmul k c₀ c · _) ?_
    change _ = (X i ⊗ₜ[blockInvariants k c₀] (1 : MvPolynomial (Fin n) k)) *
      (p ⊗ₜ[blockInvariants k c₀] monomialOf e.1)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

omit [IsDomain k] in
/-- `blockJoin` commutes with multiplication on the right. -/
theorem blockJoin_mul_right (e : blockExponents c₀) (i : Fin n) (t : BlockRing k c) :
    blockJoin h e (((1 : MvPolynomial (Fin n) k) ⊗ₜ[blockInvariants k c] X i) * t) =
      ((blockBimodule k c₀).tensor (blockBimodule k c)).xr i (blockJoin h e t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [mul_zero, map_zero, map_zero]
  | add x y hx hy => rw [mul_add, map_add, map_add, map_add, hx, hy]
  | tmul p q =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, blockJoin_tmul, blockJoin_tmul]
    refine Eq.trans ?_ (tensor_xr_tmul (blockBimodule k c₀) (blockBimodule k c) i _ _).symm
    refine congrArg (blockTmul k c₀ c _) ?_
    change _ = ((1 : MvPolynomial (Fin n) k) ⊗ₜ[blockInvariants k c] X i) *
      ((1 : MvPolynomial (Fin n) k) ⊗ₜ[blockInvariants k c] q)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

omit [IsDomain k] in
/-- `blockJoin` raises the degree by that of the monomial. -/
theorem blockJoin_mem (e : blockExponents c₀) {a : ℤ} {t : BlockRing k c}
    (ht : t ∈ subalgebraTensorPiece (blockInvariants k c) a) :
    blockJoin h e t ∈
      ((blockBimodule k c₀).tensor (blockBimodule k c)).piece (a + 2 * ∑ b, (e.1 b : ℤ)) 0 := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨p, f, g, hf, hg, rfl⟩ := ht
    rw [blockJoin_tmul]
    have h₁ := tmul_mem_blockBimodule_piece c₀ hf (monomialOf_mem_polyPiece e.1)
    have h₂ := tmul_mem_blockBimodule_piece c (one_mem_polyPiece k n) hg
    have h := tmul_mem_piece (blockBimodule k c₀) (blockBimodule k c)
      ((blockBimodule_piece_zero c₀ _).ge h₁) ((blockBimodule_piece_zero c _).ge h₂)
    rwa [show p + 2 * ∑ x, (e.1 x : ℤ) + (0 + (a - p)) = a + 2 * ∑ x, (e.1 x : ℤ) by ring,
      add_zero] at h
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The map onto a summand is a bimodule map of internal degree minus that of its monomial. -/
theorem blockSplit_isChainMap (e : blockExponents c₀) :
    IsChainMap ((blockBimodule k c₀).tensor (blockBimodule k c)) (blockBimodule k c)
      (-(2 * ∑ b, (e.1 b : ℤ))) 0 (blockSplit hc₀ h e) := by
  refine IsChainMap.of_comm ⟨fun i t => ?_, fun i t => ?_, fun a b t ht => ?_⟩ fun t => ?_
  · induction t using tensor_induction with
    | add x y hx hy => erw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul u v =>
      rw [tensor_xl_tmul]
      exact splitAction_mul_left hc₀ h e (X i) u v
  · induction t using tensor_induction with
    | add x y hx hy => erw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul u v =>
      rw [tensor_xr_tmul]
      exact splitAction_mul_right hc₀ h e (X i) u v
  · rw [add_zero]
    by_cases hb : b = 0
    · subst hb
      rw [blockBimodule_piece_zero]
      refine tensor_piece_induction _ _ (motive := fun t => blockSplit hc₀ h e t ∈
        subalgebraTensorPiece (blockInvariants k c) (a + -(2 * ∑ x, (e.1 x : ℤ)))) ?_ ?_ ?_ ?_ t ht
      · intro p q u v hu hv
        by_cases hq : q = 0
        · subst hq
          rw [sub_zero, blockBimodule_piece_zero] at hv
          rw [blockBimodule_piece_zero] at hu
          exact splitAction_mem hc₀ h e (by ring) hu hv
        · obtain rfl := eq_zero_of_mem_blockBimodule_piece c₀ hq hu
          exact (congrArg (· ∈ _) ((congrArg _ (LinearMap.map_zero₂ _ v)).trans
            (map_zero _))).mpr (zero_mem _)
      · exact (congrArg (· ∈ _) (map_zero _)).mpr (zero_mem _)
      · exact fun x y hx hy => (congrArg (· ∈ _) (map_add _ x y)).mpr (add_mem hx hy)
      · exact fun r x hx => (congrArg (· ∈ _) (map_smul _ r x)).mpr (Submodule.smul_mem _ r hx)
    · refine tensor_piece_induction _ _ (motive := fun t => blockSplit hc₀ h e t ∈
        (blockBimodule k c).piece (a + -(2 * ∑ x, (e.1 x : ℤ))) b) ?_ ?_ ?_ ?_ t ht
      · intro p q u v hu hv
        refine (congrArg (· ∈ _) ?_).mpr (zero_mem _)
        by_cases hq : q = 0
        · obtain rfl := eq_zero_of_mem_blockBimodule_piece c (by omega) hv
          exact (congrArg _ (map_zero _)).trans (map_zero _)
        · obtain rfl := eq_zero_of_mem_blockBimodule_piece c₀ hq hu
          exact (congrArg _ (LinearMap.map_zero₂ _ v)).trans (map_zero _)
      · exact (congrArg (· ∈ _) (map_zero _)).mpr (zero_mem _)
      · exact fun x y hx hy => (congrArg (· ∈ _) (map_add _ x y)).mpr (add_mem hx hy)
      · exact fun r x hx => (congrArg (· ∈ _) (map_smul _ r x)).mpr (Submodule.smul_mem _ r hx)
  · exact ((congrArg _ (tensor_blockBimodule_d c₀ c t)).trans (map_zero _)).trans rfl

omit [IsDomain k] in
/-- The map from a summand is a bimodule map of internal degree that of its monomial. -/
theorem blockJoin_isChainMap (e : blockExponents c₀) :
    IsChainMap (blockBimodule k c) ((blockBimodule k c₀).tensor (blockBimodule k c))
      (2 * ∑ b, (e.1 b : ℤ)) 0 (blockJoin h e) := by
  refine IsChainMap.of_comm ⟨fun i t => blockJoin_mul_left h e i t,
    fun i t => blockJoin_mul_right h e i t, fun a b t ht => ?_⟩ fun t => ?_
  · rw [add_zero]
    by_cases hb : b = 0
    · subst hb
      rw [blockBimodule_piece_zero] at ht
      exact blockJoin_mem h e ht
    · obtain rfl := eq_zero_of_mem_blockBimodule_piece c hb ht
      exact (congrArg (· ∈ _) (map_zero (blockJoin (k := k) h e))).mpr (zero_mem _)
  · exact (map_zero (blockJoin (k := k) h e)).trans (tensor_blockBimodule_d c₀ c _).symm

include hc₀ h in
/-- **Nested block bimodules in homology.** The triply graded homology of
`U ⊗ (B_{P₀} ⊗ B_P)` is the product over the monomials `x^e` of the basis of `R` over `R^{P₀}` of
that of `U ⊗ B_P` with the internal degree lowered by twice the exponent sum. -/
theorem HHH.nonempty_linearEquiv_tensor_blockBimodule_tensor (U : BimoduleComplex k n)
    (a j b : ℤ) :
    Nonempty (HHH (U.tensor ((blockBimodule k c₀).tensor (blockBimodule k c))) a j b ≃ₗ[k]
      ((e : blockExponents c₀) →
        HHH (U.tensor (blockBimodule k c)) (a - 2 * ∑ x, (e.1 x : ℤ)) j b)) := by
  classical
  exact HHH.nonempty_linearEquiv_pi_tensorLeft U (fun e : blockExponents c₀ => 2 * ∑ x, (e.1 x : ℤ))
    (fun e => blockSplit hc₀ h e) (fun e => blockJoin h e) (blockSplit_isChainMap hc₀ h)
    (blockJoin_isChainMap h) (blockSplit_blockJoin hc₀ h) (sum_blockJoin_blockSplit hc₀ h) a j b

end Soergel
