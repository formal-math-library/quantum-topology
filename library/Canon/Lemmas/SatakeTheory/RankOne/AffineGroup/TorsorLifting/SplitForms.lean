import Canon.Lemmas.SatakeTheory.RankOne.AffineGroup.TorsorLifting.Thickening

/-!
# Adjoint forms on a split extension

Let `B'` be a split extension of `B` by `M`, with `c : T → E` the base change of a torsor and
`q : E → T` its retraction.  An adjoint form on `E` with values in the kernel of `q` is uniquely
`∑ mᵢ c δᵢ` for adjoint forms `δᵢ` on `T`.

## Main definitions

* `HopfAlgebra.AffineTorsor.Hom.splitForms`: the map `m ⊗ δ ↦ m c δ`.

## Main results

* `HopfAlgebra.AffineTorsor.Hom.bijective_splitForms`.
-/

noncomputable section

open TensorProduct RightComodule

universe u

namespace SatakeTheory.RankOne.HopfAlgebra.AffineTorsor.Hom

open SatakeTheory.RankOne _root_.HopfAlgebra _root_.HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'} {χ : B' →ₐ[k] B}
  {T : AffineTorsor k H B} {E : AffineTorsor k H B'}

/-- The target of a map of torsors is the tensor product of its base with the source. -/
theorem exists_equiv_tmul (c : Hom ψ T E) :
    letI : Algebra B B' := ψ.toAlgebra
    ∃ e : B' ⊗[B] T.A ≃+ E.A, ∀ x a, e (x ⊗ₜ a) = algebraMap B' E.A x * c.toAlgHom a := by
  let _ : Algebra B B' := ψ.toAlgebra
  let d := T.baseChangeHom ψ
  let e := d.extend (χ := AlgHom.id k B') (χ' := ψ) (fun _ ↦ rfl) c
  refine ⟨AddEquiv.ofBijective e.toAlgHom.toAddMonoidHom (e.bijective fun _ ↦ rfl),
    fun x a ↦ ?_⟩
  have hxa : (x ⊗ₜ[B] a : B' ⊗[B] T.A) =
      algebraMap B' (T.baseChange ψ).A x * d.toAlgHom a := by
    show x ⊗ₜ[B] a = (x ⊗ₜ[B] (1 : T.A)) * ((1 : B') ⊗ₜ[B] a)
    exact ((Algebra.TensorProduct.tmul_mul_tmul x 1 1 a).trans (by rw [mul_one, one_mul])).symm
  exact (congrArg e.toAlgHom hxa).trans ((map_mul e.toAlgHom _ _).trans
    (congrArg₂ (· * ·) (e.map_algebraMap x) (extend_apply d (fun _ ↦ rfl) c a)))

/-- The target of a map of torsors is spanned over its base by the image of the source. -/
theorem induction_on (c : Hom ψ T E) {motive : E.A → Prop} (z : E.A) (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (mul : ∀ x a, motive (algebraMap B' E.A x * c.toAlgHom a)) : motive z := by
  let _ : Algebra B B' := ψ.toAlgebra
  obtain ⟨e, he⟩ := c.exists_equiv_tmul
  obtain ⟨w, rfl⟩ := e.surjective z
  induction w using TensorProduct.induction_on with
  | zero => exact (map_zero e).symm ▸ zero
  | add x y hx hy => exact (map_add e x y).symm ▸ add _ _ hx hy
  | tmul x a => exact (he x a).symm ▸ mul x a

/-- A map of the bases linear over the source gives an equivariant map back from the target. -/
theorem exists_component (c : Hom ψ T E) (p : B' →ₗ[k] B) (hp : ∀ y x, p (ψ y * x) = y * p x) :
    ∃ π : E.A →ₗ[k] T.A,
      (∀ x a, π (algebraMap B' E.A x * c.toAlgHom a) = algebraMap B T.A (p x) * a) ∧
        ∀ z, T.coaction.coact (π z) = π.rTensor H (E.coaction.coact z) := by
  let _ : Algebra B B' := ψ.toAlgebra
  obtain ⟨e, he⟩ := c.exists_equiv_tmul
  let pB : B' →ₗ[B] B :=
    { toFun := p
      map_add' := map_add p
      map_smul' := fun y x ↦ hp y x }
  let L : B' ⊗[B] T.A →ₗ[B] T.A :=
    (TensorProduct.lid B T.A).toLinearMap ∘ₗ pB.rTensor T.A
  let π₀ : E.A →+ T.A := L.toAddMonoidHom.comp e.symm.toAddMonoidHom
  have hπ : ∀ x a, π₀ (algebraMap B' E.A x * c.toAlgHom a) = algebraMap B T.A (p x) * a :=
    fun x a ↦ by
    rw [← he]
    exact (congrArg L (e.symm_apply_apply _)).trans (Algebra.smul_def (p x) a)
  let π : E.A →ₗ[k] T.A :=
    { toFun := π₀
      map_add' := map_add π₀
      map_smul' := fun r z ↦ by
        induction z using c.induction_on with
        | zero => simp
        | add x y hx hy =>
          rw [smul_add, map_add, map_add, smul_add, hx, hy]
        | mul x a =>
          rw [← mul_smul_comm, ← _root_.map_smul c.toAlgHom, hπ, hπ, RingHom.id_apply,
            mul_smul_comm] }
  refine ⟨π, hπ, fun z ↦ ?_⟩
  induction z using c.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x a =>
    have hl := (E.isAlgebraCoaction.isEquivariant_mulLeft (E.isTorsor.isInvariantOver x)).apply
      (c.toAlgHom a)
    have hr :=
      (T.isAlgebraCoaction.isEquivariant_mulLeft (T.isTorsor.isInvariantOver (p x))).apply a
    rw [show π (algebraMap B' E.A x * c.toAlgHom a) = _ from hπ x a]
    refine hr.symm.trans ?_
    rw [show E.coaction.coact (algebraMap B' E.A x * c.toAlgHom a) = _ from hl.symm,
      show E.coaction.coact (c.toAlgHom a) = _ from (c.isEquivariant.apply a).symm,
      ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply]
    exact congrArg (fun l : T.A →ₗ[k] T.A ↦ l.rTensor H (T.coaction.coact a))
      (LinearMap.ext fun u ↦ (hπ x u).symm)

/-- A form on the source times an element of the base of the target, as a form on the target. -/
def scaledForms (c : Hom ψ T E) (x : B') {K : Ideal E.A} (hx : algebraMap B' E.A x ∈ K) :
    adjointForms T.coaction ⊤ →ₗ[k] adjointForms E.coaction K where
  toFun δ := ⟨LinearMap.mulLeft k (algebraMap B' E.A x) ∘ₗ c.toAlgHom.toLinearMap ∘ₗ δ.1,
    fun y z ↦ by simp [δ.2.1 y z, mul_add], fun h ↦ K.mul_mem_right _ hx,
    fun f ↦ by
      simp only [LinearMap.comp_apply]
      rw [← (E.isAlgebraCoaction.isEquivariant_mulLeft (E.isTorsor.isInvariantOver x)).apply,
        ← c.isEquivariant.apply, δ.2.2.2 f, ← LinearMap.rTensor_comp_apply,
        ← LinearMap.rTensor_comp_apply]
      rfl⟩
  map_add' δ δ' := Subtype.ext (LinearMap.ext fun h ↦ by simp [mul_add])
  map_smul' r δ := Subtype.ext (LinearMap.ext fun h ↦ by simp)

variable {M : Type u} [AddCommGroup M] [Module k M]

/-- The value of `ν` lies in the kernel of a retraction. -/
theorem algebraMap_mem_ker (q : Hom χ E T) {ν : M →ₗ[k] B'} (hν : ∀ m, χ (ν m) = 0) (m : M) :
    algebraMap B' E.A (ν m) ∈ q.ker := by
  show q.toAlgHom (algebraMap B' E.A (ν m)) = 0
  rw [q.map_algebraMap, hν, map_zero]

/-- The forms `m ⊗ δ ↦ ν(m) c δ` on a split extension. -/
def splitForms (c : Hom ψ T E) (q : Hom χ E T) (ν : M →ₗ[k] B') (hν : ∀ m, χ (ν m) = 0) :
    M ⊗[k] adjointForms T.coaction ⊤ →ₗ[k] adjointForms E.coaction q.ker :=
  TensorProduct.lift <| LinearMap.mk₂ k
    (fun m δ ↦ c.scaledForms (ν m) (algebraMap_mem_ker q hν m) δ)
    (fun m m' δ ↦ Subtype.ext (LinearMap.ext fun h ↦ by simp [scaledForms, add_mul]))
    (fun r m δ ↦ Subtype.ext (LinearMap.ext fun h ↦ by
      simp [scaledForms, Algebra.algebraMap_eq_smul_one]))
    (fun m δ δ' ↦ map_add _ δ δ') fun r m δ ↦ _root_.map_smul _ r δ

variable {q : Hom χ E T} {ν : M →ₗ[k] B'} {hν : ∀ m, χ (ν m) = 0}

/-- The values of a split form. -/
@[simp]
theorem splitForms_tmul (c : Hom ψ T E) (m : M) (δ : adjointForms T.coaction ⊤) (h : H) :
    (c.splitForms q ν hν (m ⊗ₜ δ)).1 h = algebraMap B' E.A (ν m) * c.toAlgHom (δ.1 h) :=
  rfl

/-- For a split extension the forms in the kernel of the retraction are the split forms. -/
theorem bijective_splitForms (c : Hom ψ T E) (hqc : ∀ a, q.toAlgHom (c.toAlgHom a) = a)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k M) (p : ι → B' →ₗ[k] B)
    (hp : ∀ i y x, p i (ψ y * x) = y * p i x)
    (hdual : ∀ i j, p i (ν (b j)) = if i = j then 1 else 0)
    (hdec : ∀ x, x = ψ (χ x) + ∑ i, ν (b i) * ψ (p i x)) :
    Function.Bijective (c.splitForms q ν hν) := by
  choose π hπ hπc using fun i ↦ c.exists_component (p i) (hp i)
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht ↦ ?_, fun δ ↦ ?_⟩
  · obtain ⟨s, rfl⟩ : ∃ s : ι → adjointForms T.coaction ⊤, ∑ i, b i ⊗ₜ[k] s i = t := by
      clear ht
      induction t with
      | zero => exact ⟨0, by simp⟩
      | tmul m δ =>
        exact ⟨fun i ↦ b.repr m i • δ, by simp only [← smul_tmul, ← sum_tmul, b.sum_repr]⟩
      | add x y hx hy =>
        obtain ⟨⟨s, rfl⟩, s', rfl⟩ := hx, hy
        exact ⟨s + s', by simp [tmul_add, Finset.sum_add_distrib]⟩
    suffices s = 0 by simp [this]
    funext j
    refine Subtype.ext (LinearMap.ext fun h ↦ ?_)
    have := congrArg (fun e ↦ π j (e.1 h)) ht
    simp only [map_sum, Submodule.coe_sum, LinearMap.sum_apply, splitForms_tmul, hπ, hdual] at this
    simpa [apply_ite (algebraMap B T.A), ite_mul] using this
  · have key : ∀ z, z = c.toAlgHom (q.toAlgHom z) +
        ∑ i, algebraMap B' E.A (ν (b i)) * c.toAlgHom (π i z) := fun z ↦ by
      induction z using c.induction_on with
      | zero => simp
      | add x y hx hy =>
        simp only [map_add, mul_add, Finset.sum_add_distrib]
        rw [add_add_add_comm, ← hx, ← hy]
      | mul x a =>
        have h₁ : q.toAlgHom (algebraMap B' E.A x * c.toAlgHom a) = algebraMap B T.A (χ x) * a :=
          (map_mul q.toAlgHom _ _).trans (congrArg₂ (· * ·) (q.map_algebraMap x) (hqc a))
        have h₂ : ∀ y, c.toAlgHom (algebraMap B T.A y * a) =
            algebraMap B' E.A (ψ y) * c.toAlgHom a := fun y ↦
          (map_mul c.toAlgHom _ _).trans (congrArg (· * _) (c.map_algebraMap y))
        simp only [h₁, hπ, h₂, ← mul_assoc, ← Finset.sum_mul, ← add_mul]
        refine congrArg (· * c.toAlgHom a) ((congrArg (algebraMap B' E.A) (hdec x)).trans ?_)
        simp only [map_add, map_sum, map_mul]
    let s : ι → adjointForms T.coaction ⊤ := fun i ↦ ⟨π i ∘ₗ δ.1,
      fun y z ↦ by simp [δ.2.1 y z], fun _ ↦ trivial,
      fun f ↦ by rw [LinearMap.comp_apply, hπc, δ.2.2.2 f, LinearMap.rTensor_comp_apply]⟩
    refine ⟨∑ i, b i ⊗ₜ s i, Subtype.ext (LinearMap.ext fun h ↦ ?_)⟩
    conv_rhs => rw [key (δ.1 h), show q.toAlgHom (δ.1 h) = 0 from δ.2.2.1 h, map_zero, zero_add]
    simp [s]

end SatakeTheory.RankOne.HopfAlgebra.AffineTorsor.Hom
