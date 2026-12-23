import Canon.Lemmas.Soergel.PartialTrace
import Canon.Lemmas.Soergel.RightFree

/-!
# Adding a variable: right freeness and tensor products

Two properties of the functor `M ↦ M[y]` that adds a variable to a complex of graded bimodules
over the polynomial ring (`Soergel.BimoduleComplex.extend`), as needed for the trace property of
triply graded homology:

* `RightFree.extend`: if `M` is free as a right module, so is `M[y]`;
* `HtpyEquiv.extend_tensor`: the functor is monoidal, `(M ⊗ N)[y] ≅ M[y] ⊗ N[y]`, where the
  second tensor product is over the polynomial ring in one more variable; the isomorphism sends
  `(m ⊗ m') y ^ j` to `m y ^ j ⊗ m'` (`extendTensorEquiv`).
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

section Exponents

/-- The exponent vectors in `n + 1` variables are the pairs of an exponent of the last variable
and an exponent vector in the first `n` variables. -/
def snocExp (n : ℕ) : ℕ × (Fin n →₀ ℕ) ≃ (Fin (n + 1) →₀ ℕ) where
  toFun p := p.2.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) p.1
  invFun β := (β (Fin.last n), β.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn)
  left_inv p := by
    refine Prod.ext ?_ (Finsupp.ext fun i => ?_)
    · simp [Finsupp.mapDomain_of_notMem_range]
    · simp [Finsupp.mapDomain_apply (Fin.castSucc_injective n)]
  right_inv β := by
    ext i
    induction i using Fin.lastCases with
    | last => simp [Finsupp.mapDomain_of_notMem_range]
    | cast i => simp [Finsupp.mapDomain_apply (Fin.castSucc_injective n)]

/-- Raising the exponent of the last variable by one adds the unit vector of the last
variable. -/
theorem snocExp_succ (j : ℕ) (α : Fin n →₀ ℕ) :
    snocExp n (j + 1, α) = snocExp n (j, α) + Finsupp.single (Fin.last n) 1 := by
  simp [snocExp, add_assoc]

/-- Raising the exponent of one of the first variables by one adds the unit vector of that
variable. -/
theorem snocExp_add_single (j : ℕ) (α : Fin n →₀ ℕ) (q : Fin n) :
    snocExp n (j, α + Finsupp.single q 1) = snocExp n (j, α) + Finsupp.single q.castSucc 1 := by
  simp [snocExp, Finsupp.mapDomain_add, add_right_comm]

end Exponents


/-- Adding a variable to a complex of graded bimodules that is free as a right module gives a
complex that is free as a right module. -/
theorem RightFree.extend {M : BimoduleComplex k n} (h : M.RightFree) : M.extend.RightFree := by
  classical
  obtain ⟨W, _, _, e, he⟩ := h
  let E : M.extend.carrier ≃ₗ[k] ((Fin (n + 1) →₀ ℕ) →₀ W) :=
    (Finsupp.mapRange.linearEquiv e).trans
      ((Finsupp.curryLinearEquiv k).symm.trans (Finsupp.domLCongr (snocExp n)))
  have hE : ∀ (j : ℕ) (α : Fin n →₀ ℕ) (w : W),
      E (M.extendSingle j (e.symm (Finsupp.single α w))) =
        Finsupp.single (snocExp n (j, α)) w := by
    intro j α w
    show ((Finsupp.mapRange.linearEquiv e).trans ((Finsupp.curryLinearEquiv k).symm.trans
      (Finsupp.domLCongr (snocExp n)))) (Finsupp.single j (e.symm (Finsupp.single α w))) = _
    simp
  refine ⟨W, inferInstance, inferInstance, E, fun q x => ?_⟩
  have key : E.toLinearMap ∘ₗ M.extend.xr q =
      Finsupp.lmapDomain W k (fun α => α + Finsupp.single q 1) ∘ₗ E.toLinearMap := by
    refine extend_hom_ext fun j m => ?_
    have h2 : ((E.toLinearMap ∘ₗ M.extend.xr q) ∘ₗ M.extendSingle j) ∘ₗ e.symm.toLinearMap =
        ((Finsupp.lmapDomain W k (fun α => α + Finsupp.single q 1) ∘ₗ E.toLinearMap) ∘ₗ
          M.extendSingle j) ∘ₗ e.symm.toLinearMap := by
      refine Finsupp.lhom_ext fun α w => ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      induction q using Fin.lastCases with
      | last =>
        rw [extend_xr_last_single, hE, hE, snocExp_succ]
        simp
      | cast q =>
        rw [extend_xr_castSucc_single]
        have h1 : M.xr q (e.symm (Finsupp.single α w)) =
            e.symm (Finsupp.single (α + Finsupp.single q 1) w) := by
          apply e.injective
          rw [he]
          simp
        rw [h1, hE, hE, snocExp_add_single]
        simp
    obtain ⟨f, rfl⟩ := e.symm.surjective m
    exact LinearMap.congr_fun h2 f
  exact LinearMap.congr_fun key x

section ExtendLift

variable (M : BimoduleComplex k n) {V : Type*} [AddCommGroup V] [Module k V]

/-- The linear map out of `M[y]` with prescribed values on the monomials: the monomial
`m y ^ j` goes to `f j m`. -/
def extendLift (f : ℕ → M.carrier →ₗ[k] V) : M.extend.carrier →ₗ[k] V :=
  Finsupp.lsum ℕ f

/-- The value of the map out of `M[y]` with prescribed values on a monomial. -/
@[simp]
theorem extendLift_single (f : ℕ → M.carrier →ₗ[k] V) (j : ℕ) (m : M.carrier) :
    M.extendLift f (M.extendSingle j m) = f j m :=
  Finsupp.lsum_single ℕ f j m

end ExtendLift

section ExtendTensor

variable (M N : BimoduleComplex k n)

/-- The sign operator of `M[y]` acts on a monomial through its coefficient. -/
theorem extend_sign_single (j : ℕ) (m : M.carrier) :
    M.extend.sign (M.extendSingle j m) = M.extendSingle j (M.sign m) := by
  have key : M.extend.sign ∘ₗ M.extendSingle j = M.extendSingle j ∘ₗ M.sign := by
    refine Internal.ext_of_isInternal (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal ?_
    rintro ⟨p, q⟩ v hv
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [M.extend.sign_of_mem (extendSingle_mem j hv), M.sign_of_mem hv, map_smul]
  exact LinearMap.congr_fun key m

variable {M N}

/-- Two linear maps out of `M[y] ⊗ N[y]` that agree on the pure tensors of monomials are
equal. -/
theorem extend_tensor_hom_ext {V : Type*} [AddCommGroup V] [Module k V]
    {f g : (M.extend.tensor N.extend).carrier →ₗ[k] V}
    (h : ∀ (i : ℕ) (m : M.carrier) (j : ℕ) (m' : N.carrier),
      f (tmul M.extend N.extend (M.extendSingle i m) (N.extendSingle j m')) =
        g (tmul M.extend N.extend (M.extendSingle i m) (N.extendSingle j m'))) : f = g := by
  refine tensor_ext _ _ fun u v => ?_
  have key : (tmulₗ M.extend N.extend).compr₂ f = (tmulₗ M.extend N.extend).compr₂ g := by
    refine extend_hom_ext fun i m => ?_
    refine extend_hom_ext fun j m' => ?_
    exact h i m j m'
  exact LinearMap.congr_fun (LinearMap.congr_fun key u) v

/-- In `M[y] ⊗ N[y]` the new variable can be moved from one factor to the other. -/
theorem tmul_extendSingle_add (i j : ℕ) (m : M.carrier) (m' : N.carrier) :
    tmul M.extend N.extend (M.extendSingle (i + j) m) (N.extendSingle 0 m') =
      tmul M.extend N.extend (M.extendSingle i m) (N.extendSingle j m') := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [show i + (j + 1) = (i + 1) + j by ring, ih, ← extend_xr_last_single, xr_tmul,
      extend_xl_last_single]

variable (M N)

/-- The comparison map `(M ⊗ N)[y] → M[y] ⊗ N[y]` on the monomials of degree `j`. -/
def extendTensorHomAux (j : ℕ) : (M.tensor N).carrier →ₗ[k] (M.extend.tensor N.extend).carrier :=
  tensorLift M N ((tmulₗ M.extend N.extend).compl₁₂ (M.extendSingle j) (N.extendSingle 0))
    fun i m m' => by
      show tmul M.extend N.extend (M.extendSingle j (M.xr i m)) (N.extendSingle 0 m') =
        tmul M.extend N.extend (M.extendSingle j m) (N.extendSingle 0 (N.xl i m'))
      rw [← extend_xr_castSucc_single, xr_tmul, extend_xl_castSucc_single]

/-- The comparison map `(M ⊗ N)[y] → M[y] ⊗ N[y]`: the monomial `(m ⊗ m') y ^ j` goes to
`m y ^ j ⊗ m'`. -/
def extendTensorHom : (M.tensor N).extend.carrier →ₗ[k] (M.extend.tensor N.extend).carrier :=
  (M.tensor N).extendLift (extendTensorHomAux M N)

/-- The comparison map sends `(m ⊗ m') y ^ j` to `m y ^ j ⊗ m'`. -/
@[simp]
theorem extendTensorHom_single (j : ℕ) (m : M.carrier) (m' : N.carrier) :
    extendTensorHom M N ((M.tensor N).extendSingle j (tmul M N m m')) =
      tmul M.extend N.extend (M.extendSingle j m) (N.extendSingle 0 m') :=
  extendLift_single _ _ j _

/-- The bilinear map `M[y] × N[y] → (M ⊗ N)[y]`, `(m y ^ i, m' y ^ j) ↦ (m ⊗ m') y ^ (i + j)`. -/
def extendTensorBilin :
    M.extend.carrier →ₗ[k] N.extend.carrier →ₗ[k] (M.tensor N).extend.carrier :=
  M.extendLift fun i : ℕ => LinearMap.flip (N.extendLift fun j : ℕ =>
    LinearMap.flip ((tmulₗ M N).compr₂ ((M.tensor N).extendSingle (i + j))))

/-- The bilinear map sends `(m y ^ i, m' y ^ j)` to `(m ⊗ m') y ^ (i + j)`. -/
@[simp]
theorem extendTensorBilin_single (i j : ℕ) (m : M.carrier) (m' : N.carrier) :
    extendTensorBilin M N (M.extendSingle i m) (N.extendSingle j m') =
      (M.tensor N).extendSingle (i + j) (tmul M N m m') := by
  rw [extendTensorBilin, extendLift_single, LinearMap.flip_apply, extendLift_single]
  rfl

/-- The bilinear map `M[y] × N[y] → (M ⊗ N)[y]` is balanced for all the variables. -/
theorem extendTensorBilin_xr (p : Fin (n + 1)) (u : M.extend.carrier) (v : N.extend.carrier) :
    extendTensorBilin M N (M.extend.xr p u) v = extendTensorBilin M N u (N.extend.xl p v) := by
  have key : extendTensorBilin M N ∘ₗ M.extend.xr p =
      (LinearMap.flip (extendTensorBilin M N) ∘ₗ N.extend.xl p).flip := by
    refine extend_hom_ext fun i m => ?_
    refine extend_hom_ext fun j m' => ?_
    simp only [LinearMap.comp_apply, LinearMap.flip_apply]
    induction p using Fin.lastCases with
    | last =>
      rw [extend_xr_last_single, extend_xl_last_single, extendTensorBilin_single,
        extendTensorBilin_single, add_right_comm, add_assoc]
    | cast p =>
      rw [extend_xr_castSucc_single, extend_xl_castSucc_single, extendTensorBilin_single,
        extendTensorBilin_single, xr_tmul]
  exact LinearMap.congr_fun (LinearMap.congr_fun key u) v

/-- The inverse comparison map `M[y] ⊗ N[y] → (M ⊗ N)[y]`: the pure tensor `m y ^ i ⊗ m' y ^ j`
goes to `(m ⊗ m') y ^ (i + j)`. -/
def extendTensorInv : (M.extend.tensor N.extend).carrier →ₗ[k] (M.tensor N).extend.carrier :=
  tensorLift M.extend N.extend (extendTensorBilin M N) (extendTensorBilin_xr M N)

/-- The inverse comparison map sends `m y ^ i ⊗ m' y ^ j` to `(m ⊗ m') y ^ (i + j)`. -/
@[simp]
theorem extendTensorInv_tmul_single (i j : ℕ) (m : M.carrier) (m' : N.carrier) :
    extendTensorInv M N (tmul M.extend N.extend (M.extendSingle i m) (N.extendSingle j m')) =
      (M.tensor N).extendSingle (i + j) (tmul M N m m') := by
  rw [extendTensorInv, tensorLift_tmul, extendTensorBilin_single]

/-- Adding a variable commutes with the tensor product over the polynomial ring, as an
isomorphism of modules: `(M ⊗ N)[y] ≅ M[y] ⊗ N[y]`. -/
def extendTensorEquiv :
    (M.tensor N).extend.carrier ≃ₗ[k] (M.extend.tensor N.extend).carrier :=
  LinearEquiv.ofLinearMap (extendTensorHom M N) (extendTensorInv M N)
    (extend_tensor_hom_ext fun i m j m' => by
      rw [LinearMap.comp_apply, extendTensorInv_tmul_single, extendTensorHom_single,
        tmul_extendSingle_add, LinearMap.id_apply])
    (extend_hom_ext fun j t => by
      have key : (extendTensorInv M N ∘ₗ extendTensorHom M N) ∘ₗ (M.tensor N).extendSingle j =
          (M.tensor N).extendSingle j := by
        refine tensor_ext M N fun m m' => ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply, extendTensorHom_single,
          extendTensorInv_tmul_single, add_zero]
      exact LinearMap.congr_fun key t)

/-- The comparison isomorphism `(M ⊗ N)[y] ≅ M[y] ⊗ N[y]` on a monomial. -/
@[simp]
theorem extendTensorEquiv_single (j : ℕ) (m : M.carrier) (m' : N.carrier) :
    extendTensorEquiv M N ((M.tensor N).extendSingle j (tmul M N m m')) =
      tmul M.extend N.extend (M.extendSingle j m) (N.extendSingle 0 m') :=
  extendTensorHom_single M N j m m'

/-- Two linear maps out of `(M ⊗ N)[y]` that agree on the monomials with pure tensors as
coefficients are equal. -/
theorem tensor_extend_hom_ext {V : Type*} [AddCommGroup V] [Module k V]
    {f g : (M.tensor N).extend.carrier →ₗ[k] V}
    (h : ∀ (j : ℕ) (m : M.carrier) (m' : N.carrier),
      f ((M.tensor N).extendSingle j (tmul M N m m')) =
        g ((M.tensor N).extendSingle j (tmul M N m m'))) : f = g := by
  refine extend_hom_ext fun j t => ?_
  have key : f ∘ₗ (M.tensor N).extendSingle j = g ∘ₗ (M.tensor N).extendSingle j :=
    tensor_ext M N fun m m' => h j m m'
  exact LinearMap.congr_fun key t

/-- The comparison isomorphism `(M ⊗ N)[y] ≅ M[y] ⊗ N[y]` is a degree-preserving bimodule
map. -/
theorem extendTensorEquiv_isBimodHom :
    IsBimodHom (M.tensor N).extend (M.extend.tensor N.extend) 0 0
      (extendTensorEquiv M N).toLinearMap where
  xl p t := by
    have key : (extendTensorEquiv M N).toLinearMap ∘ₗ (M.tensor N).extend.xl p =
        (M.extend.tensor N.extend).xl p ∘ₗ (extendTensorEquiv M N).toLinearMap := by
      refine tensor_extend_hom_ext M N fun j m m' => ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      induction p using Fin.lastCases with
      | last =>
        rw [extend_xl_last_single, extendTensorEquiv_single, extendTensorEquiv_single,
          tensor_xl_tmul, extend_xl_last_single]
      | cast p =>
        rw [extend_xl_castSucc_single, tensor_xl_tmul, extendTensorEquiv_single,
          extendTensorEquiv_single, tensor_xl_tmul, extend_xl_castSucc_single]
    exact LinearMap.congr_fun key t
  xr p t := by
    have key : (extendTensorEquiv M N).toLinearMap ∘ₗ (M.tensor N).extend.xr p =
        (M.extend.tensor N.extend).xr p ∘ₗ (extendTensorEquiv M N).toLinearMap := by
      refine tensor_extend_hom_ext M N fun j m m' => ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      induction p using Fin.lastCases with
      | last =>
        rw [extend_xr_last_single, extendTensorEquiv_single, extendTensorEquiv_single,
          tensor_xr_tmul, extend_xr_last_single]
        exact tmul_extendSingle_add j 1 m m'
      | cast p =>
        rw [extend_xr_castSucc_single, tensor_xr_tmul, extendTensorEquiv_single,
          extendTensorEquiv_single, tensor_xr_tmul, extend_xr_castSucc_single]
    exact LinearMap.congr_fun key t
  mem a b t ht := by
    rw [add_zero, add_zero]
    refine extend_piece_induction
      (motive := fun t => (extendTensorEquiv M N).toLinearMap t ∈
        (M.extend.tensor N.extend).piece a b)
      (fun j t ht => ?_) ?_ (fun x y hx hy => ?_) t ht
    · refine tensor_piece_induction M N
        (motive := fun t => (extendTensorEquiv M N).toLinearMap ((M.tensor N).extendSingle j t) ∈
          (M.extend.tensor N.extend).piece a b)
        (fun p q m m' hm hm' => ?_) ?_ (fun x y hx hy => ?_) (fun c x hx => ?_) t ht
      · rw [LinearEquiv.coe_coe, extendTensorEquiv_single]
        have h := tmul_mem_piece M.extend N.extend (extendSingle_mem j hm) (extendSingle_mem 0 hm')
        have e1 : p + 2 * (j : ℤ) + (a - 2 * (j : ℤ) - p + 2 * ((0 : ℕ) : ℤ)) = a := by
          push_cast
          ring
        have e2 : q + (b - q) = b := by ring
        rw [e1, e2] at h
        exact h
      · rw [map_zero, map_zero]
        exact zero_mem _
      · rw [map_add, map_add]
        exact add_mem hx hy
      · rw [map_smul, map_smul]
        exact Submodule.smul_mem _ c hx
    · rw [map_zero]
      exact zero_mem _
    · rw [map_add]
      exact add_mem hx hy

/-- The comparison isomorphism `(M ⊗ N)[y] ≅ M[y] ⊗ N[y]` commutes with the differentials. -/
theorem extendTensorEquiv_d (t : (M.tensor N).extend.carrier) :
    extendTensorEquiv M N ((M.tensor N).extend.d t) =
      (M.extend.tensor N.extend).d (extendTensorEquiv M N t) := by
  have key : (extendTensorEquiv M N).toLinearMap ∘ₗ (M.tensor N).extend.d =
      (M.extend.tensor N.extend).d ∘ₗ (extendTensorEquiv M N).toLinearMap := by
    refine tensor_extend_hom_ext M N fun j m m' => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [extend_d_single, tensor_d_tmul, map_add, map_add, extendTensorEquiv_single,
      extendTensorEquiv_single, extendTensorEquiv_single, tensor_d_tmul, extend_d_single,
      extend_d_single, extend_sign_single]
  exact LinearMap.congr_fun key t

/-- **Adding a variable is monoidal.** For complexes `M`, `N` of graded bimodules over the
polynomial ring in `n` variables, `(M ⊗ N)[y]` is isomorphic to `M[y] ⊗ N[y]`, the tensor product
over the polynomial ring in `n + 1` variables. -/
theorem HtpyEquiv.extend_tensor : HtpyEquiv (M.tensor N).extend (M.extend.tensor N.extend) :=
  ⟨HtpyData.ofEquiv' (extendTensorEquiv M N) (extendTensorEquiv_isBimodHom M N)
    (extendTensorEquiv_d M N)⟩

end ExtendTensor

end BimoduleComplex

end Soergel
