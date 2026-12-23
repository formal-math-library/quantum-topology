import Canon.Lemmas.Soergel.Singular.Homotopy
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Adjoin.Basic

/-!
# The actions of the two polynomial rings on a complex of bimodules

A complex of bimodules over two weighted polynomial rings is acted on by both rings.  Homogeneous
polynomials act homogeneously, bimodule maps commute with both actions, and the rings themselves
are units for the tensor product.

## Main results

* `Soergel.GradedBimoduleComplex.leftAct`, `rightAct`.
* `Soergel.GradedBimoduleComplex.HtpyEquiv.leftUnit`, `HtpyEquiv.rightUnit`.
-/

open MvPolynomial

noncomputable section

namespace Soergel

namespace GradedBimoduleComplex

variable {k : Type} [CommRing k] {ι κ μ : Type} {wl : ι → ℤ} {wm : κ → ℤ} {wr : μ → ℤ}

section Family

variable {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

open scoped IsMulCommutative in
/-- The polynomial ring acting through a commuting family of endomorphisms. -/
def varAct (x : ι → V →ₗ[k] V) (hx : ∀ i j, x i ∘ₗ x j = x j ∘ₗ x i) :
    MvPolynomial ι k →ₐ[k] Module.End k V :=
  haveI := Algebra.isMulCommutative_adjoin k (s := Set.range x) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hx i j)
  (Algebra.adjoin k (Set.range x)).val.comp
    (MvPolynomial.aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)

/-- A variable acts by its endomorphism. -/
@[simp] theorem varAct_X (x : ι → V →ₗ[k] V) (hx : ∀ i j, x i ∘ₗ x j = x j ∘ₗ x i) (i : ι) :
    varAct x hx (X i) = x i := by
  simp [varAct]

/-- A constant acts as a scalar. -/
theorem varAct_C (x : ι → V →ₗ[k] V) (hx : ∀ i j, x i ∘ₗ x j = x j ∘ₗ x i) (c : k) (v : V) :
    varAct x hx (C c) v = c • v := by
  rw [show (C c : MvPolynomial ι k) = algebraMap k _ c from rfl, AlgHom.commutes]
  rfl

/-- The action of a product with a variable. -/
theorem varAct_mul_X (x : ι → V →ₗ[k] V) (hx : ∀ i j, x i ∘ₗ x j = x j ∘ₗ x i)
    (p : MvPolynomial ι k) (i : ι) (v : V) :
    varAct x hx (p * X i) v = varAct x hx p (x i v) := by
  rw [map_mul, varAct_X]
  rfl

/-- A map that intertwines two families intertwines the actions. -/
theorem map_varAct (x : ι → V →ₗ[k] V) (hx : ∀ i j, x i ∘ₗ x j = x j ∘ₗ x i)
    (y : ι → W →ₗ[k] W) (hy : ∀ i j, y i ∘ₗ y j = y j ∘ₗ y i) (f : V →ₗ[k] W)
    (hf : ∀ i v, f (x i v) = y i (f v)) (p : MvPolynomial ι k) (v : V) :
    f (varAct x hx p v) = varAct y hy p (f v) := by
  induction p using MvPolynomial.induction_on generalizing v with
  | C c => rw [varAct_C, varAct_C, map_smul]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X p i hp => rw [varAct_mul_X, varAct_mul_X, hp, hf]

/-- Homogeneous polynomials act homogeneously. -/
theorem varAct_mem (x : ι → V →ₗ[k] V) (hx : ∀ i j, x i ∘ₗ x j = x j ∘ₗ x i)
    {P : ℤ → Submodule k V} {w : ι → ℤ} (hP : ∀ i a v, v ∈ P a → x i v ∈ P (a + w i))
    {p : MvPolynomial ι k} {d : ℤ} (hp : IsWeightedHomogeneous w p d) {a : ℤ} {v : V}
    (hv : v ∈ P a) : varAct x hx p v ∈ P (a + d) := by
  have key : ∀ (e : ι →₀ ℕ) (c : k) (b : ℤ) (u : V), u ∈ P b →
      varAct x hx (monomial e c) u ∈ P (b + Finsupp.weight w e) := by
    intro e
    induction e using Finsupp.induction with
    | zero =>
      intro c b u hu
      rw [monomial_zero', varAct_C, map_zero, add_zero]
      exact Submodule.smul_mem _ c hu
    | single_add i m e hie hm0 ih =>
      intro c b u hu
      rw [monomial_single_add, map_mul, map_pow, varAct_X, Module.End.mul_apply]
      have h := ih c b u hu
      generalize varAct x hx (monomial e c) u = t at h ⊢
      rw [map_add, Finsupp.weight_apply w (Finsupp.single i m),
        Finsupp.sum_single_index (by simp)]
      clear hu hm0 hie
      induction m with
      | zero => simpa using h
      | succ m hm =>
        rw [pow_succ', Module.End.mul_apply]
        have := hP i _ _ hm
        rwa [show b + (m • w i + Finsupp.weight w e) + w i =
          b + ((m + 1) • w i + Finsupp.weight w e) by rw [succ_nsmul]; ring] at this
  rw [p.as_sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun e he => ?_
  have := key e (coeff e p) a v hv
  rwa [hp (mem_support_iff.mp he)] at this

end Family

variable (M : GradedBimoduleComplex k wl wm) (N : GradedBimoduleComplex k wm wr)

/-- The action of the left ring. -/
def leftAct : MvPolynomial ι k →ₐ[k] Module.End k M.carrier := varAct M.xl M.xl_comm

/-- The action of the right ring. -/
def rightAct : MvPolynomial κ k →ₐ[k] Module.End k M.carrier := varAct M.xr M.xr_comm

/-- A left variable acts by its operator. -/
@[simp] theorem leftAct_X (i : ι) : M.leftAct (X i) = M.xl i := varAct_X _ _ i

/-- A right variable acts by its operator. -/
@[simp] theorem rightAct_X (j : κ) : M.rightAct (X j) = M.xr j := varAct_X _ _ j

/-- Homogeneous left polynomials act homogeneously. -/
theorem leftAct_mem {p : MvPolynomial ι k} {d : ℤ} (hp : IsWeightedHomogeneous wl p d) {a b : ℤ}
    {m : M.carrier} (hm : m ∈ M.piece a b) : M.leftAct p m ∈ M.piece (a + d) b :=
  varAct_mem (P := fun c => M.piece c b) _ _ (fun i c v hv => M.xl_mem i c b v hv) hp hm

/-- Homogeneous right polynomials act homogeneously. -/
theorem rightAct_mem {p : MvPolynomial κ k} {d : ℤ} (hp : IsWeightedHomogeneous wm p d) {a b : ℤ}
    {m : M.carrier} (hm : m ∈ M.piece a b) : M.rightAct p m ∈ M.piece (a + d) b :=
  varAct_mem (P := fun c => M.piece c b) _ _ (fun i c v hv => M.xr_mem i c b v hv) hp hm

/-- The left action commutes with a right variable. -/
theorem leftAct_xr (p : MvPolynomial ι k) (j : κ) (m : M.carrier) :
    M.leftAct p (M.xr j m) = M.xr j (M.leftAct p m) :=
  (map_varAct _ _ _ _ (M.xr j) (fun i v => (LinearMap.congr_fun (M.xl_xr_comm i j) v).symm)
    p m).symm

/-- The right action commutes with a left variable. -/
theorem rightAct_xl (p : MvPolynomial κ k) (i : ι) (m : M.carrier) :
    M.rightAct p (M.xl i m) = M.xl i (M.rightAct p m) :=
  (map_varAct _ _ _ _ (M.xl i) (fun j v => LinearMap.congr_fun (M.xl_xr_comm i j) v) p m).symm

/-- The two actions commute. -/
theorem leftAct_rightAct (p : MvPolynomial ι k) (q : MvPolynomial κ k) (m : M.carrier) :
    M.leftAct p (M.rightAct q m) = M.rightAct q (M.leftAct p m) :=
  (map_varAct _ _ _ _ (M.rightAct q) (fun i v => M.rightAct_xl q i v) p m).symm

/-- The differential commutes with the left action. -/
theorem d_leftAct (p : MvPolynomial ι k) (m : M.carrier) :
    M.d (M.leftAct p m) = M.leftAct p (M.d m) :=
  map_varAct _ _ _ _ M.d M.d_xl_apply p m

/-- The differential commutes with the right action. -/
theorem d_rightAct (p : MvPolynomial κ k) (m : M.carrier) :
    M.d (M.rightAct p m) = M.rightAct p (M.d m) :=
  map_varAct _ _ _ _ M.d M.d_xr_apply p m

variable {M} in
/-- A bimodule map commutes with the left action. -/
theorem IsBimodHom.leftAct {M' : GradedBimoduleComplex k wl wm} {a b : ℤ}
    {f : M.carrier →ₗ[k] M'.carrier} (hf : IsBimodHom M M' a b f) (p : MvPolynomial ι k)
    (m : M.carrier) : f (M.leftAct p m) = M'.leftAct p (f m) :=
  map_varAct _ _ _ _ f hf.xl p m

variable {M} in
/-- A bimodule map commutes with the right action. -/
theorem IsBimodHom.rightAct {M' : GradedBimoduleComplex k wl wm} {a b : ℤ}
    {f : M.carrier →ₗ[k] M'.carrier} (hf : IsBimodHom M M' a b f) (p : MvPolynomial κ k)
    (m : M.carrier) : f (M.rightAct p m) = M'.rightAct p (f m) :=
  map_varAct _ _ _ _ f hf.xr p m

/-- The left action on a pure tensor. -/
theorem leftAct_tmul (p : MvPolynomial ι k) (m : M.carrier) (m' : N.carrier) :
    (M.tensor N).leftAct p (tmul M N m m') = tmul M N (M.leftAct p m) m' :=
  (map_varAct _ _ _ _ ((tmulₗ M N).flip m') (fun i v => (tensor_xl_tmul M N i v m').symm) p m).symm

/-- The right action on a pure tensor. -/
theorem rightAct_tmul (p : MvPolynomial μ k) (m : M.carrier) (m' : N.carrier) :
    (M.tensor N).rightAct p (tmul M N m m') = tmul M N m (N.rightAct p m') :=
  (map_varAct _ _ _ _ (tmulₗ M N m) (fun i v => (tensor_xr_tmul M N i m v).symm) p m').symm

/-- A middle polynomial passes from one factor to the other. -/
theorem tmul_rightAct (p : MvPolynomial κ k) (m : M.carrier) (m' : N.carrier) :
    tmul M N (M.rightAct p m) m' = tmul M N m (N.leftAct p m') := by
  induction p using MvPolynomial.induction_on generalizing m m' with
  | C c => rw [rightAct, leftAct, varAct_C, varAct_C, smul_tmul, tmul_smul]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, add_tmul, tmul_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, rightAct_X, Module.End.mul_apply, hp, xr_tmul, mul_comm p, map_mul, leftAct_X,
      Module.End.mul_apply]

section Regular

variable (k wl)

/-- A polynomial as an element of the regular bimodule. -/
def ofPoly : MvPolynomial ι k ≃ₗ[k] (regularGraded k wl).carrier := LinearEquiv.refl _ _

variable {k wl}

/-- A left variable multiplies. -/
theorem regular_xl (i : ι) (f : MvPolynomial ι k) :
    (regularGraded k wl).xl i (ofPoly k wl f) = ofPoly k wl (X i * f) := rfl

/-- A right variable multiplies. -/
theorem regular_xr (i : ι) (f : MvPolynomial ι k) :
    (regularGraded k wl).xr i (ofPoly k wl f) = ofPoly k wl (X i * f) := rfl

/-- The left action is multiplication. -/
theorem regular_leftAct (p f : MvPolynomial ι k) :
    (regularGraded k wl).leftAct p (ofPoly k wl f) = ofPoly k wl (p * f) := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C c => rw [leftAct, varAct_C, C_mul', map_smul]
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, add_mul, map_add]
  | mul_X p i hp => rw [map_mul, leftAct_X, Module.End.mul_apply, regular_xl, hp, mul_assoc]

/-- The right action is multiplication. -/
theorem regular_rightAct (p f : MvPolynomial ι k) :
    (regularGraded k wl).rightAct p (ofPoly k wl f) = ofPoly k wl (p * f) := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C c => rw [rightAct, varAct_C, C_mul', map_smul]
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, add_mul, map_add]
  | mul_X p i hp => rw [map_mul, rightAct_X, Module.End.mul_apply, regular_xr, hp, mul_assoc]

/-- The differential of the regular bimodule vanishes. -/
theorem regular_d (f : (regularGraded k wl).carrier) : (regularGraded k wl).d f = 0 := rfl

/-- `1` is of bidegree zero. -/
theorem ofPoly_one_mem : ofPoly k wl 1 ∈ (regularGraded k wl).piece 0 0 := by
  show (1 : MvPolynomial ι k) ∈ (if (0 : ℤ) = 0 then
    weightedHomogeneousSubmodule k wl 0 else ⊥)
  rw [if_pos rfl, mem_weightedHomogeneousSubmodule]
  exact isWeightedHomogeneous_one k wl

/-- The sign fixes `1`. -/
theorem sign_ofPoly_one : (regularGraded k wl).sign (ofPoly k wl 1) = ofPoly k wl 1 := by
  rw [sign_of_mem _ ofPoly_one_mem]
  simp

end Regular

/-- The left unit isomorphism `m ↦ 1 ⊗ m`. -/
def leftUnitEquiv : M.carrier ≃ₗ[k] ((regularGraded k wl).tensor M).carrier :=
  LinearEquiv.ofLinearMap (tmulₗ (regularGraded k wl) M (ofPoly k wl 1))
    (tensorLift _ M (M.leftAct.toLinearMap ∘ₗ (ofPoly k wl).symm.toLinearMap) (fun i f m => by
      obtain ⟨f, rfl⟩ := (ofPoly k wl).surjective f
      show M.leftAct ((ofPoly k wl).symm ((regularGraded k wl).xr i (ofPoly k wl f))) m =
        M.leftAct ((ofPoly k wl).symm (ofPoly k wl f)) (M.xl i m)
      rw [regular_xr, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, mul_comm,
        map_mul, leftAct_X]
      rfl))
    (tensor_ext _ M fun f m => by
      obtain ⟨f, rfl⟩ := (ofPoly k wl).surjective f
      show tmul _ M (ofPoly k wl 1) (M.leftAct f m) = tmul _ M (ofPoly k wl f) m
      rw [← tmul_rightAct, regular_rightAct, mul_one])
    (LinearMap.ext fun m => by
      show M.leftAct 1 m = m
      rw [map_one]
      rfl)

/-- The ring is a left unit. -/
theorem HtpyEquiv.leftUnit : HtpyEquiv ((regularGraded k wl).tensor M) M :=
  HtpyEquiv.symm <| HtpyEquiv.ofEquiv (leftUnitEquiv M)
    { xl := fun i m => by
        show tmul _ M (ofPoly k wl 1) (M.xl i m) = tmul _ M ((regularGraded k wl).xl i _) m
        rw [← xr_tmul]
        rfl
      xr := fun _ _ => rfl
      mem := fun p q m hm => by
        rw [add_zero, add_zero]
        have := tmul_mem_piece (regularGraded k wl) M ofPoly_one_mem hm
        rwa [zero_add, zero_add] at this }
    fun m => by
      show tmul _ M (ofPoly k wl 1) (M.d m) =
        ((regularGraded k wl).tensor M).d (tmul _ M (ofPoly k wl 1) m)
      rw [tensor_d_tmul, sign_ofPoly_one, regular_d, zero_tmul, zero_add]

/-- The right unit isomorphism `m ↦ m ⊗ 1`. -/
def rightUnitEquiv : M.carrier ≃ₗ[k] (M.tensor (regularGraded k wm)).carrier :=
  LinearEquiv.ofLinearMap ((tmulₗ M (regularGraded k wm)).flip (ofPoly k wm 1))
    (tensorLift M _ (M.rightAct.toLinearMap ∘ₗ (ofPoly k wm).symm.toLinearMap).flip
      (fun j m f => by
        obtain ⟨f, rfl⟩ := (ofPoly k wm).surjective f
        show M.rightAct ((ofPoly k wm).symm (ofPoly k wm f)) (M.xr j m) =
          M.rightAct ((ofPoly k wm).symm ((regularGraded k wm).xl j (ofPoly k wm f))) m
        rw [regular_xl, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, mul_comm,
          map_mul, rightAct_X]
        rfl))
    (tensor_ext M _ fun m f => by
      obtain ⟨f, rfl⟩ := (ofPoly k wm).surjective f
      show tmul M _ (M.rightAct f m) (ofPoly k wm 1) = tmul M _ m (ofPoly k wm f)
      rw [tmul_rightAct, regular_leftAct, mul_one])
    (LinearMap.ext fun m => by
      show M.rightAct 1 m = m
      rw [map_one]
      rfl)

/-- The ring is a right unit. -/
theorem HtpyEquiv.rightUnit : HtpyEquiv (M.tensor (regularGraded k wm)) M :=
  HtpyEquiv.symm <| HtpyEquiv.ofEquiv (rightUnitEquiv M)
    { xl := fun _ _ => rfl
      xr := fun j m => by
        show tmul M _ (M.xr j m) (ofPoly k wm 1) = tmul M _ m ((regularGraded k wm).xr j _)
        rw [xr_tmul]
        rfl
      mem := fun p q m hm => by
        rw [add_zero, add_zero]
        have := tmul_mem_piece M (regularGraded k wm) hm ofPoly_one_mem
        rwa [add_zero, add_zero] at this }
    fun m => by
      show tmul M _ (M.d m) (ofPoly k wm 1) = (M.tensor _).d (tmul M _ m (ofPoly k wm 1))
      rw [tensor_d_tmul, regular_d, tmul_zero, add_zero]

end GradedBimoduleComplex

end Soergel
