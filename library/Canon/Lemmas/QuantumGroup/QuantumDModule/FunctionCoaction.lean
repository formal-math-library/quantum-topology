/-
The coaction of the functions on the locally finite part of a ribbon Hopf algebra.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.AdjointImage
import Canon.Lemmas.QuantumGroup.QuantumDModule.FunctionMatrixLaws

/-!
# The functions coact on `U'`

For every `y` in the locally finite part `U'` of `U` there is exactly one `t` in `U ⊗ D_U` with
`t F_Z = F_Z y` on every module `Z` of the class: if `y = f(w)` for a map of modules `f : W → U'`,
then `t = (f ⊗ 1)(F_W w)`, since `F` is natural for `W ⊗ Z → Z`, `w ⊗ z ↦ f(w) z`.  So `y ↦ t` is an
algebra map `U' → U ⊗ D_U` (`DiffOp.exists_functionCoaction`): the coaction of the restricted dual
that belongs to the adjoint action.
-/

open TensorProduct

namespace Hopf.RibbonCompletion.DiffOp

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  [𝓡.LOperators]

/-- An element of `U ⊗ Y` is determined by its actions on the modules. -/
theorem ext_of_map {Y : Type*} [Ring Y] [Algebra k Y] {s t : U ⊗[k] Y}
    (h : ∀ Z, 𝓡.category Z → Algebra.TensorProduct.map Z.ρ (AlgHom.id k Y) s =
      Algebra.TensorProduct.map Z.ρ (AlgHom.id k Y) t) : s = t := by
  refine (TensorProduct.comm k U Y).injective
    ((LOperators.hasEnoughModules (𝓡 := 𝓡)).ext_of_lTensor fun Z hZ => ?_)
  have e : ∀ s : U ⊗[k] Y, Z.ρ.toLinearMap.lTensor Y (TensorProduct.comm k U Y s) =
      TensorProduct.comm k _ Y (Algebra.TensorProduct.map Z.ρ (AlgHom.id k Y) s) := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul u y => rfl
    | add p q hp hq => simp only [map_add, hp, hq]
  rw [e, e, h Z hZ]

/-- The matrix of the function `y` conjugated by `F`. -/
theorem map_mul_functionMatrix (W : FDRep k U) (hW : 𝓡.category W)
    (f : W.V →ₗ[k] (locallyFinitePart k U).1)
    (hf : IsRepHom W.ρ (locallyFinitePart k U).2.2.act f) (w : W.V) (Z : FDRep k U)
    (hZ : 𝓡.category Z) :
    Algebra.TensorProduct.map Z.ρ (AlgHom.id k _)
        (((locallyFinitePart k U).1.val.toLinearMap ∘ₗ f).rTensor 𝓡.DiffOp
          ((LinearMap.applyₗ w).rTensor 𝓡.DiffOp (functionMatrix 𝓡 W hW))) *
        functionMatrix 𝓡 Z hZ =
      functionMatrix 𝓡 Z hZ * Z.ρ (f w : U) ⊗ₜ[k] 1 := by
  let g : W.V ⊗[k] Z.V →ₗ[k] Z.V := TensorProduct.lift
    (Z.ρ.toLinearMap ∘ₗ (locallyFinitePart k U).1.val.toLinearMap ∘ₗ f)
  have hg : IsRepHom (W.tensor Z).ρ Z.ρ g := fun x => TensorProduct.ext' fun w z => by
    have e : ∀ t : U ⊗[k] U, g (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map W.ρ Z.ρ t) (w ⊗ₜ[k] z)) = Z.ρ (LinearMap.mul' k U
          (TensorProduct.map ((Hopf.adjoint k).flip (f w : U)) LinearMap.id t)) z := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
      | tmul a b =>
        have h : (f (W.ρ a w) : U) = Hopf.adjoint k a (f w : U) :=
          (congrArg Subtype.val (hf.apply a w)).trans
            (HopfAlgebra.adjointAction_eq_hopfAdjoint a (f w : U))
        simp [g, Module.endTensorEndAlgHom_apply, h]
    exact (e _).trans ((congrArg (fun u => Z.ρ u z) (mul_map_adjoint_comul x (f w : U))).trans
      (by rw [map_mul]; rfl))
  have h := congrArg ((LinearMap.lcomp k Z.V (TensorProduct.mk k W.V Z.V w)).rTensor 𝓡.DiffOp)
    (functionMatrix_natural 𝓡 _ _ (𝓡.tensor_mem W Z hW hZ) hZ g hg)
  rw [functionMatrix_tensor 𝓡 W Z hW hZ] at h
  refine Eq.trans ?_ (h.trans ?_)
  · generalize functionMatrix 𝓡 W hW = s
    generalize functionMatrix 𝓡 Z hZ = t
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, add_mul, hp, hq]
    | tmul φ d =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, mul_add, hp, hq]
      | tmul ψ e =>
        simp only [firstLeg_tmul, secondLeg_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          LinearMap.rTensor_tmul, Algebra.TensorProduct.map_tmul]
        exact congrArg (· ⊗ₜ[k] (d * e)) (LinearMap.ext fun z => rfl)
  · generalize functionMatrix 𝓡 Z hZ = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, add_mul, hp, hq]
    | tmul ψ e =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul, mul_one]
      exact congrArg (· ⊗ₜ[k] e) (LinearMap.ext fun z => rfl)

/-- **The coaction of the functions on `U'`**. -/
theorem exists_functionCoaction :
    ∃ δ : (locallyFinitePart k U).1 →ₐ[k] U ⊗[k] 𝓡.DiffOp,
      (∀ y Z hZ, Algebra.TensorProduct.map Z.ρ (AlgHom.id k _) (δ y) * functionMatrix 𝓡 Z hZ =
        functionMatrix 𝓡 Z hZ * Z.ρ (y : U) ⊗ₜ[k] 1) ∧
      ∀ (W : FDRep k U) (hW : 𝓡.category W) (f : W.V →ₗ[k] (locallyFinitePart k U).1),
        IsRepHom W.ρ (locallyFinitePart k U).2.2.act f → ∀ w : W.V,
          δ (f w) = ((locallyFinitePart k U).1.val.toLinearMap ∘ₗ f).rTensor 𝓡.DiffOp
            ((LinearMap.applyₗ w).rTensor 𝓡.DiffOp (functionMatrix 𝓡 W hW)) := by
  have h : ∀ y : (locallyFinitePart k U).1, ∃ t : U ⊗[k] 𝓡.DiffOp, ∀ Z hZ,
      Algebra.TensorProduct.map Z.ρ (AlgHom.id k _) t * functionMatrix 𝓡 Z hZ =
        functionMatrix 𝓡 Z hZ * Z.ρ (y : U) ⊗ₜ[k] 1 := fun y => by
    obtain ⟨W, f, hW, hf, w, rfl⟩ :=
      (LOperators.hasEnoughModules (𝓡 := 𝓡)).exists_image_locallyFinitePart y
    exact ⟨_, map_mul_functionMatrix 𝓡 W hW f hf w⟩
  choose δ hδ using h
  have ext : ∀ {s t : U ⊗[k] 𝓡.DiffOp}, (∀ Z hZ,
      Algebra.TensorProduct.map Z.ρ (AlgHom.id k _) s * functionMatrix 𝓡 Z hZ =
        Algebra.TensorProduct.map Z.ρ (AlgHom.id k _) t * functionMatrix 𝓡 Z hZ) → s = t :=
    fun h => ext_of_map 𝓡 fun Z hZ => (functionUnit 𝓡 Z hZ).isUnit.mul_right_cancel (h Z hZ)
  refine ⟨AlgHom.ofLinearMap
    { toFun := δ
      map_add' := fun x y => ext fun Z hZ => by
        rw [hδ, map_add, add_mul, hδ, hδ, ← mul_add, ← add_tmul, ← map_add]
        rfl
      map_smul' := fun c y => ext fun Z hZ => by
        rw [hδ, RingHom.id_apply, map_smul, smul_mul_assoc, hδ, ← mul_smul_comm, smul_tmul',
          ← map_smul]
        rfl }
    (ext fun Z hZ => by
      change Algebra.TensorProduct.map Z.ρ (AlgHom.id k _) (δ 1) * _ = _
      rw [hδ, map_one, one_mul, OneMemClass.coe_one, map_one, ← Algebra.TensorProduct.one_def,
        mul_one])
    (fun x y => ext fun Z hZ => by
      change Algebra.TensorProduct.map Z.ρ (AlgHom.id k _) (δ (x * y)) * _ =
        Algebra.TensorProduct.map Z.ρ (AlgHom.id k _) (δ x * δ y) * _
      rw [hδ, map_mul, mul_assoc, hδ, ← mul_assoc, hδ, mul_assoc,
        Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, mul_one]
      rfl), hδ, fun W hW f hf w => ext fun Z hZ =>
        (hδ _ Z hZ).trans (map_mul_functionMatrix 𝓡 W hW f hf w Z hZ).symm⟩

end Hopf.RibbonCompletion.DiffOp
