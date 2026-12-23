import Canon.Lemmas.Subfactor.BimoduleTensor

/-!
# Conjugates of bimodules over algebras with a star operation

Let `A` and `B` be algebras with a star operation. A conjugate of an `A`-`B`-bimodule `V` is a
`B`-`A`-bimodule `V'` with an additive bijection `j : V ≃+ V'` such that
`j (a v b) = (star b) (j v) (star a)`. This file proves that conjugation reverses tensor
products: if `V'` is a conjugate of `V` and `X'` a conjugate of `X`, then `X' ⊗_B V'` is a
conjugate of `V ⊗_B X`, by `[v ⊗ x] ↦ [j x ⊗ j v]`. An algebra `R` with maps `f : A → R` and
`g : B → R` that preserve the star operation, as an `A`-`B`-bimodule, has the conjugate `R` as a
`B`-`A`-bimodule, by `m ↦ star m`.

## Main definitions

* `Subfactor.bimodTensor.conjEquiv`: the bijection `V ⊗_B X ≃+ X' ⊗_B V'`.
* `Subfactor.algBimod.starEquiv`: the bijection `m ↦ star m` of an algebra as a bimodule.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra

universe w u

namespace Subfactor

variable {k : Type w} [CommRing k]

namespace bimodTensor

variable {A B C : Type u} [Ring A] [Ring B] [Ring C] [Algebra k A] [Algebra k B] [Algebra k C]
  [StarRing A] [StarRing B] [StarRing C]

section Conj

variable {V : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)} {V' : ModuleCat.{u} (B ⊗[k] Aᵐᵒᵖ)}
  {X : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)} {X' : ModuleCat.{u} (C ⊗[k] Bᵐᵒᵖ)}

/-- The inverse of a conjugation of bimodules is a conjugation. -/
theorem conj_symm_smul (jV : V ≃+ V')
    (hV : ∀ (a : A) (b : B) (v : V),
      jV ((a ⊗ₜ[k] op b) • v) = (star b ⊗ₜ[k] op (star a)) • jV v)
    (b : B) (a : A) (v : V') :
    jV.symm ((b ⊗ₜ[k] op a) • v) = (star a ⊗ₜ[k] op (star b)) • jV.symm v := by
  apply jV.injective
  rw [hV, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, star_star, star_star]

/-- A conjugation of bimodules turns the right action of `b` into the left action of `star b`. -/
theorem conj_right_smul (jV : V ≃+ V')
    (hV : ∀ (a : A) (b : B) (v : V),
      jV ((a ⊗ₜ[k] op b) • v) = (star b ⊗ₜ[k] op (star a)) • jV v) (b : B) (v : V) :
    jV (((1 : A) ⊗ₜ[k] op b) • v) = (star b ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • jV v := by
  rw [hV, star_one, MulOpposite.op_one]

/-- A conjugation of bimodules turns the left action of `a` into the right action of `star a`. -/
theorem conj_left_smul (jV : V ≃+ V')
    (hV : ∀ (a : A) (b : B) (v : V),
      jV ((a ⊗ₜ[k] op b) • v) = (star b ⊗ₜ[k] op (star a)) • jV v) (a : A) (v : V) :
    jV ((a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • v) = ((1 : B) ⊗ₜ[k] op (star a)) • jV v := by
  rw [← MulOpposite.op_one, hV, star_one]

omit [StarRing A] [StarRing B] [StarRing C] in
/-- The biadditive map `(v, x) ↦ [j x ⊗ j v]`. -/
def conjAux (jV : V ≃+ V') (jX : X ≃+ X') : V →+ X →+ bimodTensor X' V' :=
  AddMonoidHom.mk' (fun v => AddMonoidHom.mk' (fun x => tmul (jX x) (jV v))
      (fun x x' => by rw [map_add, add_tmul]))
    (fun v v' => by
      ext x
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      rw [map_add, tmul_add])

omit [StarRing A] [StarRing B] [StarRing C] in
/-- The biadditive map `conjAux` sends `(v, x)` to the class of `j x ⊗ j v`. -/
@[simp] theorem conjAux_apply (jV : V ≃+ V') (jX : X ≃+ X') (v : V) (x : X) :
    conjAux jV jX v x = tmul (jX x) (jV v) := rfl

/-- The additive map `V ⊗_B X → X' ⊗_B V'`, `[v ⊗ x] ↦ [j x ⊗ j v]`, for conjugations `j` of
`V` and of `X`. -/
def conjHom (jV : V ≃+ V') (jX : X ≃+ X')
    (hV : ∀ (a : A) (b : B) (v : V),
      jV ((a ⊗ₜ[k] op b) • v) = (star b ⊗ₜ[k] op (star a)) • jV v)
    (hX : ∀ (b : B) (c : C) (x : X),
      jX ((b ⊗ₜ[k] op c) • x) = (star c ⊗ₜ[k] op (star b)) • jX x) :
    bimodTensor V X →+ bimodTensor X' V' :=
  liftAddHom (conjAux jV jX)
    (fun c v x => by
      have h1 : c • v = ((1 : A) ⊗ₜ[k] op (algebraMap k B c)) • v := by
        rw [base_smul_def, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, MulOpposite.op_smul,
          MulOpposite.op_one]
      have h2 : c • x = (algebraMap k B c ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • x := by
        rw [base_smul_def, Algebra.TensorProduct.algebraMap_apply]
      rw [conjAux_apply, conjAux_apply, h1, h2, conj_right_smul jV hV, conj_left_smul jX hX,
        tmul_balanced])
    (fun v b x => by
      rw [conjAux_apply, conjAux_apply, conj_right_smul jV hV, conj_left_smul jX hX,
        tmul_balanced])

/-- The map `conjHom` sends the class of `v ⊗ x` to the class of `j x ⊗ j v`. -/
@[simp] theorem conjHom_tmul (jV : V ≃+ V') (jX : X ≃+ X')
    (hV : ∀ (a : A) (b : B) (v : V),
      jV ((a ⊗ₜ[k] op b) • v) = (star b ⊗ₜ[k] op (star a)) • jV v)
    (hX : ∀ (b : B) (c : C) (x : X),
      jX ((b ⊗ₜ[k] op c) • x) = (star c ⊗ₜ[k] op (star b)) • jX x) (v : V) (x : X) :
    conjHom jV jX hV hX (tmul v x) = tmul (jX x) (jV v) := by
  rw [conjHom, liftAddHom_tmul, conjAux_apply]

/-- The map `conjHom` is a conjugation of bimodules: it turns the action of `a ⊗ c` into the action
of `star c ⊗ star a`. -/
theorem conjHom_smul (jV : V ≃+ V') (jX : X ≃+ X')
    (hV : ∀ (a : A) (b : B) (v : V),
      jV ((a ⊗ₜ[k] op b) • v) = (star b ⊗ₜ[k] op (star a)) • jV v)
    (hX : ∀ (b : B) (c : C) (x : X),
      jX ((b ⊗ₜ[k] op c) • x) = (star c ⊗ₜ[k] op (star b)) • jX x) (a : A) (c : C)
    (t : bimodTensor V X) :
    conjHom jV jX hV hX ((a ⊗ₜ[k] op c) • t) =
      (star c ⊗ₜ[k] op (star a)) • conjHom jV jX hV hX t := by
  induction t using induction with
  | h v x =>
    rw [smul_tmul, conjHom_tmul, conjHom_tmul, smul_tmul, conj_left_smul jV hV,
      ← MulOpposite.op_one, hX, star_one, MulOpposite.op_one]
  | hadd s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add]

/-- Conjugation reverses tensor products: if `V'` is a conjugate of `V` and `X'` a conjugate of
`X`, then `[v ⊗ x] ↦ [j x ⊗ j v]` is an additive bijection `V ⊗_B X ≃+ X' ⊗_B V'`. -/
def conjEquiv (jV : V ≃+ V') (jX : X ≃+ X')
    (hV : ∀ (a : A) (b : B) (v : V),
      jV ((a ⊗ₜ[k] op b) • v) = (star b ⊗ₜ[k] op (star a)) • jV v)
    (hX : ∀ (b : B) (c : C) (x : X),
      jX ((b ⊗ₜ[k] op c) • x) = (star c ⊗ₜ[k] op (star b)) • jX x) :
    bimodTensor V X ≃+ bimodTensor X' V' where
  toFun := conjHom jV jX hV hX
  invFun := conjHom jX.symm jV.symm (conj_symm_smul jX hX) (conj_symm_smul jV hV)
  left_inv t := by
    induction t using induction with
    | h v x => rw [conjHom_tmul, conjHom_tmul, AddEquiv.symm_apply_apply,
        AddEquiv.symm_apply_apply]
    | hadd s t hs ht => rw [map_add, map_add, hs, ht]
  right_inv t := by
    induction t using induction with
    | h x v => rw [conjHom_tmul, conjHom_tmul, AddEquiv.apply_symm_apply,
        AddEquiv.apply_symm_apply]
    | hadd s t hs ht => rw [map_add, map_add, hs, ht]
  map_add' := map_add _

/-- The bijection `conjEquiv` sends the class of `v ⊗ x` to the class of `j x ⊗ j v`. -/
@[simp] theorem conjEquiv_tmul (jV : V ≃+ V') (jX : X ≃+ X')
    (hV : ∀ (a : A) (b : B) (v : V),
      jV ((a ⊗ₜ[k] op b) • v) = (star b ⊗ₜ[k] op (star a)) • jV v)
    (hX : ∀ (b : B) (c : C) (x : X),
      jX ((b ⊗ₜ[k] op c) • x) = (star c ⊗ₜ[k] op (star b)) • jX x) (v : V) (x : X) :
    conjEquiv jV jX hV hX (tmul v x) = tmul (jX x) (jV v) :=
  conjHom_tmul jV jX hV hX v x

/-- The bijection `V ⊗_B X ≃+ X' ⊗_B V'` is a conjugation of bimodules. -/
theorem conjEquiv_smul (jV : V ≃+ V') (jX : X ≃+ X')
    (hV : ∀ (a : A) (b : B) (v : V),
      jV ((a ⊗ₜ[k] op b) • v) = (star b ⊗ₜ[k] op (star a)) • jV v)
    (hX : ∀ (b : B) (c : C) (x : X),
      jX ((b ⊗ₜ[k] op c) • x) = (star c ⊗ₜ[k] op (star b)) • jX x) (a : A) (c : C)
    (t : bimodTensor V X) :
    conjEquiv jV jX hV hX ((a ⊗ₜ[k] op c) • t) =
      (star c ⊗ₜ[k] op (star a)) • conjEquiv jV jX hV hX t :=
  conjHom_smul jV jX hV hX a c t

end Conj

end bimodTensor

section AlgBimod

variable {A B R : Type u} [Ring A] [Ring B] [Ring R] [Algebra k A] [Algebra k B] [Algebra k R]
  [StarRing A] [StarRing B] [StarRing R]

omit [StarRing A] [StarRing B] in
/-- The star operation of an algebra `R`, as an additive bijection from `R` as an
`A`-`B`-bimodule to `R` as a `B`-`A`-bimodule. -/
noncomputable def algBimod.starEquiv (f : A →ₐ[k] R) (g : B →ₐ[k] R) :
    algBimod f g ≃+ algBimod g f :=
  ((algBimod.equiv f g).symm.trans (starAddEquiv : R ≃+ R)).trans (algBimod.equiv g f)

omit [StarRing A] [StarRing B] in
/-- The bijection `algBimod.starEquiv` is the star of `R` on the underlying elements. -/
@[simp] theorem algBimod.starEquiv_equiv (f : A →ₐ[k] R) (g : B →ₐ[k] R) (m : R) :
    algBimod.starEquiv f g (algBimod.equiv f g m) = algBimod.equiv g f (star m) := by
  simp [algBimod.starEquiv]

/-- For maps `f` and `g` that preserve the star operation, the star operation of `R` is a
conjugation of bimodules: `star (a m b) = (star b) (star m) (star a)`. -/
theorem algBimod.starEquiv_smul (f : A →ₐ[k] R) (g : B →ₐ[k] R)
    (hf : ∀ a, f (star a) = star (f a)) (hg : ∀ b, g (star b) = star (g b)) (a : A) (b : B)
    (t : algBimod f g) :
    algBimod.starEquiv f g ((a ⊗ₜ[k] op b) • t) =
      (star b ⊗ₜ[k] op (star a)) • algBimod.starEquiv f g t := by
  obtain ⟨m, rfl⟩ := (algBimod.equiv f g).surjective t
  rw [algBimod.smul_equiv, algBimod.starEquiv_equiv, algBimod.starEquiv_equiv,
    algBimod.smul_equiv, MulOpposite.unop_op, MulOpposite.unop_op, star_mul, star_mul, hf, hg,
    mul_assoc]

end AlgBimod

end Subfactor
