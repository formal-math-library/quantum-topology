import Canon.MatrixFactorization.Koszul
import Canon.MatrixFactorization.Operations
import Canon.Lemmas.MatrixFactorization.OfMatrixKoszul

/-!
# Tensor products of Koszul factorizations in Koszul form

A factorization `F` is *in Koszul form over* a factorization `F₀` with zero differential when its
module, with its differential, is isomorphic to the Koszul factorization `MatrixFactorization.Kos`
of a list of pairs on the module of `F₀`, in such a way that the component at the summand `e_T`
is, up to a sign, the family of coefficients at a family of generators of `F`.

The tensor product of a factorization of rank `1 + 1` or `2 + 2` of Koszul type with a
factorization in Koszul form is again in Koszul form, with one or two more pairs, for every choice
of the flags of the new pairs.

## Main definitions and results

* `GradedFactorization.IsOneStep`, `GradedFactorization.IsTwoStep`: factorizations of Koszul type
  of rank `1 + 1` and `2 + 2`.
* `GradedFactorization.IsKoszulOver`: a factorization in Koszul form over another one.
* `GradedFactorization.IsOneStep.isKoszulOver_tensor`,
  `GradedFactorization.IsTwoStep.isKoszulOver_tensor`: the tensor product with a factorization of
  Koszul type.
-/

open TensorProduct

namespace MatrixFactorization

namespace GradedFactorization

variable {ι : Type} {n : ℕ} {w w₀ w₁ w₂ : MvPolynomial ι ℚ}

/-- The basis element of a factorization of rank `2 + 2` of Koszul type that is selected by the
flags of its two pairs: `1` if no flag is set, `e₂` and `e₁` if only the second, respectively
only the first flag is set, and `e₁ ∧ e₂` if both are set. -/
def twoStepSel (f₁ f₂ : Bool) : Fin 2 ⊕ Fin 2 :=
  bif f₁ then (bif f₂ then Sum.inl 1 else Sum.inr 0) else (bif f₂ then Sum.inr 1 else Sum.inl 0)

/-- The factorization `K` is the Koszul factorization of the pair `(a, b)` in the basis `gen 0`,
`gen 1`: in the coordinates `e` at these basis elements, the differential is
`(v₀, v₁) ↦ (b v₁, a v₀)` and the parity operator is `(v₀, v₁) ↦ (v₀, -v₁)`. -/
def IsOneStep (K : GradedFactorization ι n w) (a b : MvPolynomial ι ℚ) (gen : Fin 2 → K.Gen) :
    Prop :=
  ∃ e : K.carrier ≃ₗ[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ),
    (∀ v, e (K.d v) = ![b * e v 1, a * e v 0]) ∧
    (∀ v, e (K.sign v) = ![e v 0, -e v 1]) ∧
    ∀ v s, e v s = K.basis.repr v (gen s)

/-- The factorization `K` is the Koszul factorization of the pairs `(a₁, b₁)` and `(a₂, b₂)` in
the basis `gen`: in the coordinates `e` at these basis elements, the differential is given by the
matrices `!![a₁, b₂; a₂, -b₁]` from the even to the odd part and `!![b₁, b₂; a₂, -a₁]` back, and
the parity operator fixes even elements and negates odd ones. -/
def IsTwoStep (K : GradedFactorization ι n w) (a₁ b₁ a₂ b₂ : MvPolynomial ι ℚ)
    (gen : Fin 2 ⊕ Fin 2 → K.Gen) : Prop :=
  ∃ e : K.carrier ≃ₗ[MvPolynomial ι ℚ] (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ),
    (∀ v, e (K.d v) = Sum.elim
      (fun g => ∑ g', (!![b₁, b₂; a₂, -a₁] : Matrix (Fin 2) (Fin 2) _) g g' * e v (Sum.inr g'))
      (fun g => ∑ g', (!![a₁, b₂; a₂, -b₁] : Matrix (Fin 2) (Fin 2) _) g g' * e v (Sum.inl g')))
    ∧ (∀ v, e (K.sign v) = Sum.elim (fun g => e v (Sum.inl g)) (fun g => -e v (Sum.inr g))) ∧
    ∀ v s, e v s = K.basis.repr v (gen s)

/-- The factorization `F` is in Koszul form over the factorization `F₀`, for the list `l` of
pairs with flags: there is an isomorphism `ψ` of the module of `F` with the Koszul factorization
of `l` on the module of `F₀` that carries the differential of `F` to the Koszul endomorphism, and
the component of `ψ z` at the summand `e_T` selected by the flags has, up to a sign, the
coefficients of `z` at the generators `emb g₀` as its coefficients. -/
def IsKoszulOver (F : GradedFactorization ι n w) (F₀ : GradedFactorization ι n w₀)
    (l : List (MvPolynomial ι ℚ × MvPolynomial ι ℚ × Bool)) (emb : F₀.Gen → F.Gen) : Prop :=
  ∃ ψ : F.carrier ≃ₗ[MvPolynomial ι ℚ] Kos.Carrier F₀.carrier l,
    (∀ z, ψ (F.d z) = Kos.diff F₀.carrier l (ψ z)) ∧
    ∃ σ : MvPolynomial ι ℚ, (σ = 1 ∨ σ = -1) ∧
      ∀ z g₀, F₀.basis.repr (Kos.proj F₀.carrier l (ψ z)) g₀ = σ * F.basis.repr z (emb g₀)

/-- A factorization with zero differential is in Koszul form over itself, for the empty list. -/
theorem isKoszulOver_self (F₀ : GradedFactorization ι n w₀) (h : ∀ z, F₀.d z = 0) :
    IsKoszulOver F₀ F₀ [] id :=
  ⟨LinearEquiv.refl _ _, fun z => by
    rw [h]
    rfl, 1, Or.inl rfl, fun z g₀ => by
    rw [one_mul]
    rfl⟩

section bridge

variable {KC P M : Type} [AddCommGroup KC] [Module (MvPolynomial ι ℚ) KC] [AddCommGroup P]
  [Module (MvPolynomial ι ℚ) P] [AddCommGroup M] [Module (MvPolynomial ι ℚ) M]

/-- The component of `(M × M) × (M × M)` selected by two flags: a set flag selects the second
component. -/
noncomputable def twoStepComponent (M : Type) [AddCommGroup M] [Module (MvPolynomial ι ℚ) M]
    (f₁ f₂ : Bool) :
    ((M × M) × (M × M)) →ₗ[MvPolynomial ι ℚ] M :=
  (bif f₂ then LinearMap.snd (MvPolynomial ι ℚ) M M else LinearMap.fst (MvPolynomial ι ℚ) M M).comp
    (bif f₁ then LinearMap.snd (MvPolynomial ι ℚ) (M × M) (M × M)
      else LinearMap.fst (MvPolynomial ι ℚ) (M × M) (M × M))

/-- The tensor product of a module with an endomorphism of Koszul type of rank `2 + 2` and a
module with an endomorphism, isomorphic to `(M, δ)`, is two Koszul steps over `(M, δ)`; every
component of the result is, up to a sign, one coordinate of the first factor times the second
factor. -/
theorem exists_linearEquiv_twoStep (a₁ b₁ a₂ b₂ : MvPolynomial ι ℚ)
    (e : KC ≃ₗ[MvPolynomial ι ℚ] (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ))
    (dK sK : KC →ₗ[MvPolynomial ι ℚ] KC)
    (hd : ∀ v, e (dK v) = Sum.elim
      (fun g => ∑ g', (!![b₁, b₂; a₂, -a₁] : Matrix (Fin 2) (Fin 2) _) g g' * e v (Sum.inr g'))
      (fun g => ∑ g', (!![a₁, b₂; a₂, -b₁] : Matrix (Fin 2) (Fin 2) _) g g' * e v (Sum.inl g')))
    (hs : ∀ v, e (sK v) = Sum.elim (fun g => e v (Sum.inl g)) (fun g => -e v (Sum.inr g)))
    (φ : P ≃ₗ[MvPolynomial ι ℚ] M) (dP : P →ₗ[MvPolynomial ι ℚ] P)
    (δ : M →ₗ[MvPolynomial ι ℚ] M) (hφ : ∀ x, φ (dP x) = δ (φ x)) :
    ∃ Ψ : (KC ⊗[MvPolynomial ι ℚ] P) ≃ₗ[MvPolynomial ι ℚ] ((M × M) × (M × M)),
      (∀ z, Ψ ((TensorProduct.map dK (LinearMap.id : P →ₗ[MvPolynomial ι ℚ] P)
          + TensorProduct.map sK dP) z) = Kos.step (Kos.step δ a₂ b₂) a₁ b₁ (Ψ z)) ∧
      ∀ f₁ f₂ : Bool, ∃ τ : MvPolynomial ι ℚ, (τ = 1 ∨ τ = -1) ∧
        ∀ (x : KC) (f : P), twoStepComponent (ι := ι) M f₁ f₂ (Ψ (x ⊗ₜ[MvPolynomial ι ℚ] f))
          = (τ * e x (twoStepSel f₁ f₂)) • φ f := by
  have hdK : ∀ v, (e.toLinearMap ∘ₗ dK ∘ₗ e.symm.toLinearMap) v = Sum.elim
      (fun g => ∑ g', (!![b₁, b₂; a₂, -a₁] : Matrix (Fin 2) (Fin 2) _) g g' * v (Sum.inr g'))
      (fun g => ∑ g', (!![a₁, b₂; a₂, -b₁] : Matrix (Fin 2) (Fin 2) _) g g' * v (Sum.inl g')) := by
    intro v
    have h := hd (e.symm v)
    rw [e.apply_symm_apply] at h
    exact h
  have hsK : ∀ v, (e.toLinearMap ∘ₗ sK ∘ₗ e.symm.toLinearMap) v
      = Sum.elim (fun g => v (Sum.inl g)) (fun g => -v (Sum.inr g)) := by
    intro v
    have h := hs (e.symm v)
    rw [e.apply_symm_apply] at h
    exact h
  have hΨ : ∀ (x : KC) (f : P),
      ((TensorProduct.congr e (LinearEquiv.refl (MvPolynomial ι ℚ) P)).trans
        (koszulPlaceEquiv φ)) (x ⊗ₜ[MvPolynomial ι ℚ] f)
        = koszulPlaceEquiv φ (e x ⊗ₜ[MvPolynomial ι ℚ] f) := fun x f => rfl
  refine ⟨(TensorProduct.congr e (LinearEquiv.refl (MvPolynomial ι ℚ) P)).trans
    (koszulPlaceEquiv φ), fun z => ?_, fun f₁ f₂ => ?_⟩
  · induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul x f =>
      have h := koszulPlaceEquiv_d a₁ b₁ a₂ b₂ φ dP δ hφ _ _ hdK hsK
        (e x ⊗ₜ[MvPolynomial ι ℚ] f)
      rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
        LinearMap.id_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, e.symm_apply_apply,
        map_add] at h
      rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
        LinearMap.id_apply, map_add, hΨ, hΨ, hΨ, h]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  · cases f₁ <;> cases f₂
    · exact ⟨1, Or.inl rfl, fun x f => by
        rw [hΨ, koszulPlaceEquiv_tmul, one_mul]
        rfl⟩
    · exact ⟨1, Or.inl rfl, fun x f => by
        rw [hΨ, koszulPlaceEquiv_tmul, one_mul]
        rfl⟩
    · exact ⟨1, Or.inl rfl, fun x f => by
        rw [hΨ, koszulPlaceEquiv_tmul, one_mul]
        rfl⟩
    · exact ⟨-1, Or.inr rfl, fun x f => by
        rw [hΨ, koszulPlaceEquiv_tmul, neg_one_mul, neg_smul]
        rfl⟩

/-- A linear functional on a tensor product of modules with bases that is, on pure tensors, the
product of a coordinate of the first factor and a multiple of a coordinate of the second factor
is that multiple of a coordinate for the tensor product of the bases. -/
theorem eq_mul_repr_tensorProduct {GK GP : Type} (bK : Module.Basis GK (MvPolynomial ι ℚ) KC)
    (bP : Module.Basis GP (MvPolynomial ι ℚ) P)
    (c : (KC ⊗[MvPolynomial ι ℚ] P) →ₗ[MvPolynomial ι ℚ] MvPolynomial ι ℚ) (g : GK) (g' : GP)
    (σ : MvPolynomial ι ℚ)
    (hc : ∀ x f, c (x ⊗ₜ[MvPolynomial ι ℚ] f) = σ * (bK.repr x g * bP.repr f g'))
    (z : KC ⊗[MvPolynomial ι ℚ] P) : c z = σ * (bK.tensorProduct bP).repr z (g, g') := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, Finsupp.zero_apply, mul_zero]
  | tmul x f => rw [hc, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm
      (bP.repr f g')]
  | add x y hx hy => rw [map_add, map_add, Finsupp.add_apply, hx, hy, mul_add]

/-- The bilinear map that places `v ⊗ f` in the two components of one Koszul step. -/
noncomputable def koszulPlaceOne (φ : P →ₗ[MvPolynomial ι ℚ] M) :
    (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] P →ₗ[MvPolynomial ι ℚ] (M × M) :=
  LinearMap.mk₂ (MvPolynomial ι ℚ) (fun v f => (v 0 • φ f, v 1 • φ f))
    (fun v v' f => by simp [add_smul])
    (fun c v f => by simp [mul_smul])
    (fun v f f' => by simp)
    (fun c v f => by simp [smul_comm c])

/-- The placement of tensors in the two components of one Koszul step, as an equivalence. -/
noncomputable def koszulPlaceOneEquiv (φ : P ≃ₗ[MvPolynomial ι ℚ] M) :
    ((Fin 2 → MvPolynomial ι ℚ) ⊗[MvPolynomial ι ℚ] P) ≃ₗ[MvPolynomial ι ℚ] (M × M) :=
  LinearEquiv.ofLinearMap (TensorProduct.lift (koszulPlaceOne φ.toLinearMap))
    ((TensorProduct.mk _ _ _ (Pi.single 0 1)).comp
        (φ.symm.toLinearMap.comp (LinearMap.fst _ M M))
      + (TensorProduct.mk _ _ _ (Pi.single 1 1)).comp
        (φ.symm.toLinearMap.comp (LinearMap.snd _ M M)))
    (by
      refine LinearMap.ext fun z => ?_
      obtain ⟨p, q⟩ := z
      simp [koszulPlaceOne])
    (by
      refine TensorProduct.ext' fun v f => ?_
      have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
        funext g
        fin_cases g <;> simp
      simp only [LinearMap.comp_apply, TensorProduct.lift.tmul, koszulPlaceOne,
        LinearMap.mk₂_apply, LinearEquiv.coe_coe, LinearMap.add_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, map_smul, LinearEquiv.symm_apply_apply, TensorProduct.mk_apply,
        LinearMap.id_apply]
      conv_rhs => rw [hv]
      simp only [TensorProduct.add_tmul, TensorProduct.smul_tmul'])

/-- The tensor product of a module with an endomorphism of Koszul type of rank `1 + 1` and a
module with an endomorphism, isomorphic to `(M, δ)`, is one Koszul step over `(M, δ)`; the
components of the result are the coordinates of the first factor times the second factor. -/
theorem exists_linearEquiv_oneStep (a b : MvPolynomial ι ℚ)
    (e : KC ≃ₗ[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ))
    (dK sK : KC →ₗ[MvPolynomial ι ℚ] KC) (hd : ∀ v, e (dK v) = ![b * e v 1, a * e v 0])
    (hs : ∀ v, e (sK v) = ![e v 0, -e v 1])
    (φ : P ≃ₗ[MvPolynomial ι ℚ] M) (dP : P →ₗ[MvPolynomial ι ℚ] P)
    (δ : M →ₗ[MvPolynomial ι ℚ] M) (hφ : ∀ x, φ (dP x) = δ (φ x)) :
    ∃ Ψ : (KC ⊗[MvPolynomial ι ℚ] P) ≃ₗ[MvPolynomial ι ℚ] (M × M),
      (∀ z, Ψ ((TensorProduct.map dK (LinearMap.id : P →ₗ[MvPolynomial ι ℚ] P)
          + TensorProduct.map sK dP) z) = Kos.step δ a b (Ψ z)) ∧
      ∀ (x : KC) (f : P), Ψ (x ⊗ₜ[MvPolynomial ι ℚ] f) = (e x 0 • φ f, e x 1 • φ f) := by
  have hΨ : ∀ (x : KC) (f : P),
      ((TensorProduct.congr e (LinearEquiv.refl (MvPolynomial ι ℚ) P)).trans
        (koszulPlaceOneEquiv φ)) (x ⊗ₜ[MvPolynomial ι ℚ] f) = (e x 0 • φ f, e x 1 • φ f) :=
    fun x f => rfl
  refine ⟨(TensorProduct.congr e (LinearEquiv.refl (MvPolynomial ι ℚ) P)).trans
    (koszulPlaceOneEquiv φ), fun z => ?_, hΨ⟩
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul x f =>
    rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, map_add, hΨ, hΨ, hΨ, hd, hs, Kos.step_apply, hφ]
    refine Prod.ext ?_ ?_
    · simp [mul_smul]
      abel
    · simp [mul_smul]
      abel
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- A module with an endomorphism of Koszul type of rank `2 + 2` is two Koszul steps over a free
module of rank one with the zero endomorphism; every component of the result is, up to a sign,
one coordinate times the generator. -/
theorem exists_linearEquiv_twoStep_self (a₁ b₁ a₂ b₂ : MvPolynomial ι ℚ)
    (e : KC ≃ₗ[MvPolynomial ι ℚ] (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ))
    (dK sK : KC →ₗ[MvPolynomial ι ℚ] KC)
    (hd : ∀ v, e (dK v) = Sum.elim
      (fun g => ∑ g', (!![b₁, b₂; a₂, -a₁] : Matrix (Fin 2) (Fin 2) _) g g' * e v (Sum.inr g'))
      (fun g => ∑ g', (!![a₁, b₂; a₂, -b₁] : Matrix (Fin 2) (Fin 2) _) g g' * e v (Sum.inl g')))
    (hs : ∀ v, e (sK v) = Sum.elim (fun g => e v (Sum.inl g)) (fun g => -e v (Sum.inr g)))
    (φ : MvPolynomial ι ℚ ≃ₗ[MvPolynomial ι ℚ] M) :
    ∃ Ψ : KC ≃ₗ[MvPolynomial ι ℚ] ((M × M) × (M × M)),
      (∀ x, Ψ (dK x) = Kos.step (Kos.step 0 a₂ b₂) a₁ b₁ (Ψ x)) ∧
      ∀ f₁ f₂ : Bool, ∃ τ : MvPolynomial ι ℚ, (τ = 1 ∨ τ = -1) ∧
        ∀ x : KC, twoStepComponent (ι := ι) M f₁ f₂ (Ψ x) = (τ * e x (twoStepSel f₁ f₂)) • φ 1 := by
  obtain ⟨Ψ₀, hΨ₀, hc⟩ := exists_linearEquiv_twoStep a₁ b₁ a₂ b₂ e dK sK hd hs φ 0 0
    (fun x => by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero])
  have hΨ : ∀ x : KC, ((TensorProduct.rid (MvPolynomial ι ℚ) KC).symm.trans Ψ₀) x
      = Ψ₀ (x ⊗ₜ[MvPolynomial ι ℚ] (1 : MvPolynomial ι ℚ)) := fun x => rfl
  refine ⟨(TensorProduct.rid (MvPolynomial ι ℚ) KC).symm.trans Ψ₀, fun x => ?_, fun f₁ f₂ => ?_⟩
  · have h := hΨ₀ (x ⊗ₜ[MvPolynomial ι ℚ] (1 : MvPolynomial ι ℚ))
    rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero, LinearMap.id_apply] at h
    rw [hΨ, hΨ, h]
  · obtain ⟨τ, hτ, hτc⟩ := hc f₁ f₂
    exact ⟨τ, hτ, fun x => by rw [hΨ, hτc]⟩

end bridge

/-- The component selected by the flags of two Koszul steps. -/
theorem proj_cons_cons_apply {N : Type} [AddCommGroup N] [Module (MvPolynomial ι ℚ) N]
    (a₁ b₁ a₂ b₂ : MvPolynomial ι ℚ) (f₁ f₂ : Bool)
    (l : List (MvPolynomial ι ℚ × MvPolynomial ι ℚ × Bool))
    (z : (Kos.Carrier N l × Kos.Carrier N l) × (Kos.Carrier N l × Kos.Carrier N l)) :
    Kos.proj N ((a₁, b₁, f₁) :: (a₂, b₂, f₂) :: l) z
      = Kos.proj N l (twoStepComponent (ι := ι) (Kos.Carrier N l) f₁ f₂ z) := by
  cases f₁ <;> cases f₂ <;> rfl

/-- The tensor product of a factorization of rank `2 + 2` of Koszul type and a factorization in
Koszul form is in Koszul form, with the two pairs of the first factor in front, whatever their
flags are; the generators are the pairs of the basis element selected by the flags and the old
generators. -/
theorem IsTwoStep.isKoszulOver_tensor {K : GradedFactorization ι n w₁}
    {a₁ b₁ a₂ b₂ : MvPolynomial ι ℚ} {gen : Fin 2 ⊕ Fin 2 → K.Gen}
    (hK : IsTwoStep K a₁ b₁ a₂ b₂ gen) {F : GradedFactorization ι n w₂}
    {F₀ : GradedFactorization ι n w₀} {l : List (MvPolynomial ι ℚ × MvPolynomial ι ℚ × Bool)}
    {emb : F₀.Gen → F.Gen} (hF : IsKoszulOver F F₀ l emb) (f₁ f₂ : Bool) :
    IsKoszulOver (K.tensor F) F₀ ((a₁, b₁, f₁) :: (a₂, b₂, f₂) :: l)
      (fun g₀ => ((gen (twoStepSel f₁ f₂), emb g₀) : K.Gen × F.Gen)) := by
  obtain ⟨e, hd, hs, hrepr⟩ := hK
  obtain ⟨ψ', hψ', σ', hσ', hcoef⟩ := hF
  obtain ⟨Ψ, hΨd, hΨc⟩ := exists_linearEquiv_twoStep a₁ b₁ a₂ b₂ e K.d K.sign hd hs ψ' F.d
    (Kos.diff F₀.carrier l) hψ'
  obtain ⟨τ, hτ, hτc⟩ := hΨc f₁ f₂
  refine ⟨Ψ, hΨd, τ * σ', ?_, fun z g₀ => ?_⟩
  · rcases hτ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> simp
  · refine (congrArg (fun y => F₀.basis.repr y g₀)
      (proj_cons_cons_apply a₁ b₁ a₂ b₂ f₁ f₂ l (Ψ z))).trans ?_
    refine eq_mul_repr_tensorProduct K.basis F.basis
      ((Finsupp.lapply g₀ ∘ₗ F₀.basis.repr.toLinearMap ∘ₗ Kos.proj F₀.carrier l
        ∘ₗ twoStepComponent (ι := ι) (Kos.Carrier F₀.carrier l) f₁ f₂) ∘ₗ Ψ.toLinearMap)
      (gen (twoStepSel f₁ f₂)) (emb g₀) (τ * σ') (fun x f => ?_) z
    show F₀.basis.repr (Kos.proj F₀.carrier l
      (twoStepComponent (ι := ι) (Kos.Carrier F₀.carrier l) f₁ f₂
        (Ψ (x ⊗ₜ[MvPolynomial ι ℚ] f)))) g₀ = _
    rw [hτc, map_smul, map_smul, Finsupp.smul_apply, hcoef, hrepr, smul_eq_mul]
    ring

/-- The tensor product of a factorization of rank `1 + 1` of Koszul type and a factorization in
Koszul form is in Koszul form, with the pair of the first factor in front, whatever its flag is;
the generators are the pairs of the basis element selected by the flag and the old generators. -/
theorem IsOneStep.isKoszulOver_tensor {K : GradedFactorization ι n w₁}
    {a b : MvPolynomial ι ℚ} {gen : Fin 2 → K.Gen} (hK : IsOneStep K a b gen)
    {F : GradedFactorization ι n w₂} {F₀ : GradedFactorization ι n w₀}
    {l : List (MvPolynomial ι ℚ × MvPolynomial ι ℚ × Bool)} {emb : F₀.Gen → F.Gen}
    (hF : IsKoszulOver F F₀ l emb) (f₁ : Bool) :
    IsKoszulOver (K.tensor F) F₀ ((a, b, f₁) :: l)
      (fun g₀ => ((gen (bif f₁ then 1 else 0), emb g₀) : K.Gen × F.Gen)) := by
  obtain ⟨e, hd, hs, hrepr⟩ := hK
  obtain ⟨ψ', hψ', σ', hσ', hcoef⟩ := hF
  obtain ⟨Ψ, hΨd, hΨc⟩ := exists_linearEquiv_oneStep a b e K.d K.sign hd hs ψ' F.d
    (Kos.diff F₀.carrier l) hψ'
  refine ⟨Ψ, hΨd, σ', hσ', fun z g₀ => ?_⟩
  refine eq_mul_repr_tensorProduct K.basis F.basis
    ((Finsupp.lapply g₀ ∘ₗ F₀.basis.repr.toLinearMap ∘ₗ Kos.proj F₀.carrier ((a, b, f₁) :: l))
      ∘ₗ Ψ.toLinearMap)
    (gen (bif f₁ then 1 else 0)) (emb g₀) σ' (fun x f => ?_) z
  show F₀.basis.repr (Kos.proj F₀.carrier ((a, b, f₁) :: l) (Ψ (x ⊗ₜ[MvPolynomial ι ℚ] f))) g₀ = _
  rw [hΨc, Kos.proj_cons]
  cases f₁
  · show F₀.basis.repr (Kos.proj F₀.carrier l (e x 0 • ψ' f)) g₀ = _
    rw [map_smul, map_smul, Finsupp.smul_apply, hcoef, hrepr, smul_eq_mul]
    show _ = σ' * (K.basis.repr x (gen 0) * F.basis.repr f (emb g₀))
    ring
  · show F₀.basis.repr (Kos.proj F₀.carrier l (e x 1 • ψ' f)) g₀ = _
    rw [map_smul, map_smul, Finsupp.smul_apply, hcoef, hrepr, smul_eq_mul]
    show _ = σ' * (K.basis.repr x (gen 1) * F.basis.repr f (emb g₀))
    ring

/-- The coefficient of a multiple of the generator of the free module on one element. -/
theorem smul_uniqueLinearEquiv_symm_apply (r : MvPolynomial ι ℚ) (u : Unit) :
    (r • (Finsupp.uniqueLinearEquiv (MvPolynomial ι ℚ) (α := Unit) (MvPolynomial ι ℚ) ()).symm 1 :
      Unit →₀ MvPolynomial ι ℚ) u = r := by
  simp

/-- A factorization of rank `2 + 2` of Koszul type is in Koszul form over a factorization of
rank one with zero differential, whatever the flags of its two pairs are; the generator is the
basis element selected by the flags. -/
theorem IsTwoStep.isKoszulOver_unit {K : GradedFactorization ι n w₁}
    {a₁ b₁ a₂ b₂ : MvPolynomial ι ℚ} {gen : Fin 2 ⊕ Fin 2 → K.Gen}
    (hK : IsTwoStep K a₁ b₁ a₂ b₂ gen) (p : Unit → ZMod 2) (dg : Unit → ℤ) (f₁ f₂ : Bool) :
    IsKoszulOver K (zeroDifferential ι n Unit p dg) [(a₁, b₁, f₁), (a₂, b₂, f₂)]
      (fun _ => gen (twoStepSel f₁ f₂)) := by
  obtain ⟨e, hd, hs, hrepr⟩ := hK
  obtain ⟨Ψ, hΨd, hΨc⟩ := exists_linearEquiv_twoStep_self a₁ b₁ a₂ b₂ e K.d K.sign hd hs
    (Finsupp.uniqueLinearEquiv (MvPolynomial ι ℚ) (α := Unit) (MvPolynomial ι ℚ) ()).symm
  obtain ⟨τ, hτ, hτc⟩ := hΨc f₁ f₂
  refine ⟨Ψ, hΨd, τ, hτ, fun z g₀ => ?_⟩
  refine (congrArg (fun y : Unit →₀ MvPolynomial ι ℚ => y g₀)
    ((proj_cons_cons_apply a₁ b₁ a₂ b₂ f₁ f₂ [] (Ψ z)).trans (hτc z))).trans ?_
  exact (smul_uniqueLinearEquiv_symm_apply _ g₀).trans (congrArg (τ * ·) (hrepr z _))

/-- A factorization given by the matrices `!![a₁, b₂; a₂, -b₁]` and `!![b₁, b₂; a₂, -a₁]` is of
Koszul type of rank `2 + 2`, in its standard basis. -/
theorem isTwoStep_ofMatrix (deg₀ deg₁ : Fin 2 → ℤ)
    (D₀ D₁ : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ))
    (h₀ : ∀ i j, HasDegree (D₀ i j) (deg₀ j + (n + 1) - deg₁ i))
    (h₁ : ∀ i j, HasDegree (D₁ i j) (deg₁ j + (n + 1) - deg₀ i))
    (h₁₀ : D₁ * D₀ = w • (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)))
    (h₀₁ : D₀ * D₁ = w • (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)))
    (a₁ b₁ a₂ b₂ : MvPolynomial ι ℚ) (hD₀ : D₀ = !![a₁, b₂; a₂, -b₁])
    (hD₁ : D₁ = !![b₁, b₂; a₂, -a₁]) :
    IsTwoStep (ofMatrix (n := n) (w := w) deg₀ deg₁ D₀ D₁ h₀ h₁ h₁₀ h₀₁) a₁ b₁ a₂ b₂ id := by
  subst hD₀ hD₁
  exact ⟨LinearEquiv.refl _ _, ofMatrix_d_apply deg₀ deg₁ _ _ h₀ h₁ h₁₀ h₀₁,
    ofMatrix_sign_apply deg₀ deg₁ _ _ h₀ h₁ h₁₀ h₀₁, fun v s => rfl⟩

/-- A grading shift of a factorization of Koszul type of rank `2 + 2` is of the same type. -/
theorem IsTwoStep.gradingShift {K : GradedFactorization ι n w} {a₁ b₁ a₂ b₂ : MvPolynomial ι ℚ}
    {gen : Fin 2 ⊕ Fin 2 → K.Gen} (hK : IsTwoStep K a₁ b₁ a₂ b₂ gen) (k : ℤ) :
    IsTwoStep (K.gradingShift k) a₁ b₁ a₂ b₂ gen :=
  hK

/-- The Koszul factorization of a pair is of Koszul type of rank `1 + 1`, in its standard
basis. -/
theorem isOneStep_koszul (a b : MvPolynomial ι ℚ) (k : ℤ) (ha : HasDegree a k)
    (hb : HasDegree b (2 * (n + 1) - k)) : IsOneStep (koszul n a b k ha hb) a b id := by
  refine ⟨LinearEquiv.refl (MvPolynomial ι ℚ) (Fin 2 → MvPolynomial ι ℚ), fun v => ?_,
    fun v => ?_, fun v s => rfl⟩
  · have key : ∀ u : Fin 2 → MvPolynomial ι ℚ,
        Matrix.toLin' !![0, b; a, 0] u = ![b * u 1, a * u 0] := by
      intro u
      funext i
      fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact key v
  · show (koszul n a b k ha hb).sign v = ![v 0, -v 1]
    funext i
    have h : (koszul n a b k ha hb).sign v i
        = (paritySign (if i = 0 then 0 else 1) : MvPolynomial ι ℚ) * v i :=
      repr_sign (koszul n a b k ha hb) v i
    rw [h]
    fin_cases i <;> simp [paritySign]

/-- A factorization of Koszul type of rank `1 + 1` stays of this type when its potential is
rewritten. -/
theorem IsOneStep.ofEq {K : GradedFactorization ι n w} {a b : MvPolynomial ι ℚ}
    {gen : Fin 2 → K.Gen} (hK : IsOneStep K a b gen) {w' : MvPolynomial ι ℚ} (h : w = w') :
    IsOneStep (K.ofEq h) a b gen :=
  hK

end GradedFactorization

end MatrixFactorization
