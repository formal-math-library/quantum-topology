/-
The coadjoint map of the locally finite part of a ribbon Hopf algebra.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.NaturalFamily
import Canon.Lemmas.QuantumGroup.QuantumDModule.RightTranslation

/-!
# The coadjoint map

Let `F` be the space of matrix coefficients of the modules of a ribbon completion that separate the
elements of `U`.  The adjoint action `U ⊗ U' → U'` on the locally finite part dualises to a linear
map `U' → F ⊗ U'`, `y ↦ ∑ fᵢ ⊗ yᵢ` with `x₍₁₎ y S(x₍₂₎) = ∑ fᵢ(x) yᵢ`.  Jordan's algebra `D_U`
contains `F` with the product of the dual of `U`, and there `∂(y) = ∑ fᵢ S(yᵢ)` is the right
translation by `y`.

## Main results

* `existsUnique_coadjoint`: the coadjoint map.
* `existsUnique_functions`, `functions_counit`, `functions_convolution`: the functions `F` in `D_U`.
* `exists_algHom_coadjoint`: `∂` is an algebra map, and its values commute with `U`.
-/

open TensorProduct Hopf Hopf.RibbonCompletion Hopf.RibbonCompletion.DiffOp

namespace Supplements.QuantumDModule

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U]

/-- An element of `F ⊗ N`, for a space `F` of linear forms on `U`, is determined by its values at
the elements of `U`. -/
theorem ext_of_eval (F : Submodule k (Module.Dual k U)) {N : Type*} [AddCommGroup N] [Module k N]
    {s t : F ⊗[k] N}
    (h : ∀ x : U, TensorProduct.lid k N ((Module.Dual.eval k U x ∘ₗ F.subtype).rTensor N s) =
      TensorProduct.lid k N ((Module.Dual.eval k U x ∘ₗ F.subtype).rTensor N t)) : s = t := by
  classical
  let b := Module.Basis.ofVectorSpace k N
  have e : ∀ (s : F ⊗[k] N) i (x : U),
      (TensorProduct.rid k F ((b.coord i).lTensor F s) : Module.Dual k U) x =
        b.coord i (TensorProduct.lid k N
          ((Module.Dual.eval k U x ∘ₗ F.subtype).rTensor N s)) := fun s i x => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, Submodule.coe_add, LinearMap.add_apply, hp, hq]
    | tmul f n => simp [mul_comm]
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective
    (Finsupp.ext fun i => Subtype.ext (LinearMap.ext fun x => ?_))
  rw [TensorProduct.equivFinsuppOfBasisRight_apply, TensorProduct.equivFinsuppOfBasisRight_apply,
    e, e, h]

variable {𝓡 : RibbonCompletion k U}

/-- The value at `x` of the canonical element of a module is the action of `x`. -/
theorem eval_canonicalElement (W : Hopf.FDRep k U) (hW : 𝓡.category W) (x : U) :
    TensorProduct.rid k _ ((Module.Dual.eval k U x ∘ₗ 𝓡.coefficientSpace.subtype).lTensor _
      (𝓡.canonicalElement W hW)) = W.ρ x := by
  refine (TensorProduct.rid k (Module.End k W.V)).symm.injective (lid_rTensor_ext fun ω => ?_)
  rw [LinearEquiv.symm_apply_apply, lid_rTensor_canonicalElement, TensorProduct.rid_symm_apply,
    LinearMap.rTensor_tmul, TensorProduct.lid_tmul, smul_eq_mul, mul_one]
  rfl

/-- The canonical element of a module is the only element whose value at every `x` is the action of
`x`. -/
theorem eq_canonicalElement_iff (W : Hopf.FDRep k U) (hW : 𝓡.category W)
    (t : Module.End k W.V ⊗[k] 𝓡.coefficientSpace) : t = 𝓡.canonicalElement W hW ↔
      ∀ x : U, TensorProduct.rid k _
        ((Module.Dual.eval k U x ∘ₗ 𝓡.coefficientSpace.subtype).lTensor _ t) = W.ρ x := by
  refine ⟨fun h => h ▸ eval_canonicalElement W hW, fun h => ?_⟩
  have e (s : Module.End k W.V ⊗[k] 𝓡.coefficientSpace) (x : U) : TensorProduct.lid k _
      ((Module.Dual.eval k U x ∘ₗ 𝓡.coefficientSpace.subtype).rTensor _
        (TensorProduct.comm k _ _ s)) = TensorProduct.rid k _
          ((Module.Dual.eval k U x ∘ₗ 𝓡.coefficientSpace.subtype).lTensor _ s) := by
    rw [← LinearMap.comm_comp_lTensor_comp_comm_eq]
    simp
  exact (TensorProduct.comm k _ _).injective
    (ext_of_eval _ fun x => by rw [e, e, h, eval_canonicalElement])

/-- For a map of modules `f : W → U'` and `w` in `W`, the canonical element of `W` at `w` gives an
element of `F ⊗ U'` with the value `f (x w) = ad(x) f(w)` at `x`. -/
theorem eval_comm_rTensor_canonicalElement (W : Hopf.FDRep k U) (hW : 𝓡.category W)
    (f : W.V →ₗ[k] (locallyFinitePart k U).1)
    (hf : IsRepHom W.ρ (locallyFinitePart k U).2.2.act f) (w : W.V) (x : U) :
    TensorProduct.lid k _ ((Module.Dual.eval k U x ∘ₗ 𝓡.coefficientSpace.subtype).rTensor _
        (TensorProduct.comm k _ _ ((f ∘ₗ LinearMap.applyₗ w).rTensor _
          (𝓡.canonicalElement W hW)))) =
      (locallyFinitePart k U).2.2.act x (f w) := by
  have e : ∀ t : Module.End k W.V ⊗[k] 𝓡.coefficientSpace, TensorProduct.lid k _
      ((Module.Dual.eval k U x ∘ₗ 𝓡.coefficientSpace.subtype).rTensor _ (TensorProduct.comm k _ _
        ((f ∘ₗ LinearMap.applyₗ w).rTensor _ t))) = f (TensorProduct.rid k _
          ((Module.Dual.eval k U x ∘ₗ 𝓡.coefficientSpace.subtype).lTensor _ t) w) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | tmul g c => simp
  rw [e, eval_canonicalElement]
  exact hf.apply x w

/-- **The coadjoint map.** If the modules of the class separate the elements of `U`, there is
exactly one linear map `U' → F ⊗ U'`, `y ↦ ∑ fᵢ ⊗ yᵢ`, with `x₍₁₎ y S(x₍₂₎) = ∑ fᵢ(x) yᵢ` for all
`x` in `U`, where `F` is the space of matrix coefficients. -/
theorem existsUnique_coadjoint (h : 𝓡.HasEnoughModules) :
    ∃! δ : (locallyFinitePart k U).1 →ₗ[k] 𝓡.coefficientSpace ⊗[k] (locallyFinitePart k U).1,
      ∀ (x : U) (y : (locallyFinitePart k U).1), (TensorProduct.lid k (locallyFinitePart k U).1
        ((Module.Dual.eval k U x ∘ₗ 𝓡.coefficientSpace.subtype).rTensor _ (δ y)) : U) =
          Hopf.adjoint k x (y : U) := by
  have hex : ∀ y, ∃ t : 𝓡.coefficientSpace ⊗[k] (locallyFinitePart k U).1, ∀ x : U,
      TensorProduct.lid k _
        ((Module.Dual.eval k U x ∘ₗ 𝓡.coefficientSpace.subtype).rTensor _ t) =
          (locallyFinitePart k U).2.2.act x y := fun y => by
    obtain ⟨W, f, hW, hf, w, rfl⟩ := h.exists_image_locallyFinitePart y
    exact ⟨_, eval_comm_rTensor_canonicalElement W hW f hf w⟩
  choose δ hδ using hex
  refine ⟨⟨⟨δ, fun y z => ext_of_eval _ fun x => ?_⟩, fun c y => ext_of_eval _ fun x => ?_⟩,
    fun x y => (congrArg Subtype.val (hδ y x)).trans
      (HopfAlgebra.adjointAction_eq_hopfAdjoint x (y : U)),
    fun δ' h' => LinearMap.ext fun y => ext_of_eval _ fun x => Subtype.ext ?_⟩
  · simp only [map_add, hδ]
  · simp only [map_smul, hδ, RingHom.id_apply]
  · exact (h' x y).trans ((congrArg Subtype.val (hδ y x)).trans
      (HopfAlgebra.adjointAction_eq_hopfAdjoint x (y : U))).symm

/-- The coadjoint map takes a central element `z` of `U` to `ε ⊗ z`, for the counit `ε`. -/
theorem coadjoint_of_central
    {δ : (locallyFinitePart k U).1 →ₗ[k] 𝓡.coefficientSpace ⊗[k] (locallyFinitePart k U).1}
    (hδ : ∀ (x : U) (y : (locallyFinitePart k U).1),
      (TensorProduct.lid k (locallyFinitePart k U).1
        ((Module.Dual.eval k U x ∘ₗ 𝓡.coefficientSpace.subtype).rTensor _ (δ y)) : U) =
          Hopf.adjoint k x (y : U))
    {e : 𝓡.coefficientSpace} (he : ∀ x : U, (e : Module.Dual k U) x = Coalgebra.counit x)
    {z : (locallyFinitePart k U).1} (hz : ∀ x : U, x * (z : U) = z * x) : δ z = e ⊗ₜ[k] z :=
  ext_of_eval _ fun x => Subtype.ext <| by
    rw [hδ, (adjoint_eq_counit_smul_iff_central (z : U)).2 hz x, LinearMap.rTensor_tmul,
      TensorProduct.lid_tmul]
    exact congrArg (· • (z : U)) (he x).symm

variable (𝓡) [𝓡.LOperators]

/-- **The functions in `D_U`.** There is exactly one linear map from the space `F` of matrix
coefficients to `D_U` that takes the canonical element of every module `W` to the matrix `F_W`. -/
theorem existsUnique_functions : ∃! φ : 𝓡.coefficientSpace →ₗ[k] 𝓡.DiffOp,
    ∀ W hW, φ.lTensor _ (𝓡.canonicalElement W hW) = functionMatrix 𝓡 W hW := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_of_natural (functionMatrix 𝓡) (functionMatrix_natural 𝓡)
  refine ⟨φ, fun W hW => lid_rTensor_ext fun ω => by rw [lid_rTensor_canonicalElement, hφ],
    fun ψ hψ => LinearMap.ext fun c => ?_⟩
  obtain ⟨W, hW, ω, rfl⟩ := exists_coefficient c
  rw [hφ, ← lid_rTensor_canonicalElement, hψ]

variable {𝓡} {φ : 𝓡.coefficientSpace →ₗ[k] 𝓡.DiffOp}
  (hφ : ∀ W hW, φ.lTensor _ (𝓡.canonicalElement W hW) = functionMatrix 𝓡 W hW)

include hφ

/-- The function of the counit is `1`. -/
theorem functions_counit {e : 𝓡.coefficientSpace}
    (he : ∀ x : U, (e : Module.Dual k U) x = Coalgebra.counit x) : φ e = 1 := by
  have h : e = 𝓡.coefficient (Hopf.FDRep.trivial k U) 𝓡.trivial_mem (LinearMap.applyₗ 1) :=
    Subtype.ext (LinearMap.ext fun x => (he x).trans (mul_one (Coalgebra.counit (R := k) x)).symm)
  rw [h, ← lid_rTensor_canonicalElement, hφ, functionMatrix_trivial]
  simp [Algebra.TensorProduct.one_def]

/-- The function of the convolution `(c ⊗ d) ∘ Δ` is the product of the functions of `c` and `d`:
`D_U` contains the restricted dual of `U` with its usual product. -/
theorem functions_convolution {c d e : 𝓡.coefficientSpace}
    (he : ∀ x : U, (e : Module.Dual k U) x = LinearMap.mul' k k
      (TensorProduct.map (c : Module.Dual k U) (d : Module.Dual k U) (Coalgebra.comul x))) :
    φ e = φ c * φ d := by
  obtain ⟨V, hV, ω, rfl⟩ := exists_coefficient c
  obtain ⟨W, hW, ψ, rfl⟩ := exists_coefficient d
  let χ : Module.Dual k (Module.End k (V.V ⊗[k] W.V)) :=
    LinearMap.mul' k k ∘ₗ TensorProduct.map ω ψ ∘ₗ
      (homTensorHomEquiv k V.V W.V V.V W.V).symm.toLinearMap
  have hχ : ∀ f g, χ (TensorProduct.map f g) = ω f * ψ g := fun f g => by
    have e : TensorProduct.map f g = homTensorHomEquiv k V.V W.V V.V W.V (f ⊗ₜ[k] g) := by
      rw [homTensorHomEquiv_apply, homTensorHomMap_apply]
    rw [e]
    exact congrArg (fun t => LinearMap.mul' k k (TensorProduct.map ω ψ t))
      ((homTensorHomEquiv k V.V W.V V.V W.V).symm_apply_apply (f ⊗ₜ[k] g))
  have h : e = 𝓡.coefficient (V.tensor W) (𝓡.tensor_mem V W hV hW) χ :=
    Subtype.ext (LinearMap.ext fun x => by
      refine (he x).trans ?_
      change _ = χ (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map V.ρ W.ρ (Coalgebra.comul x)))
      generalize Coalgebra.comul (R := k) x = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul a b => exact (hχ (V.ρ a) (W.ρ b)).symm)
  rw [h, ← lid_rTensor_canonicalElement, hφ, functionMatrix_tensor 𝓡 V W hV hW,
    ← lid_rTensor_canonicalElement, ← lid_rTensor_canonicalElement, hφ, hφ]
  generalize functionMatrix 𝓡 V hV = s
  generalize functionMatrix 𝓡 W hW = t
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]
  | tmul f a =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, mul_add, hp, hq]
    | tmul g b =>
      rw [firstLeg_tmul, secondLeg_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
        smul_mul_smul_comm]
      refine congrArg (· • (a * b)) (Eq.trans (congrArg χ ?_) (hχ f g))
      exact TensorProduct.ext' fun v w => rfl

/-- **The Heisenberg double.** A function `c` passes an element `x` of `U` in `D_U` by the rule
`c x = ∑ x₍₁₎ c(x₍₂₎ -)`. -/
theorem functions_mul_ofU (c : 𝓡.coefficientSpace) {x : U} {ι : Type*} {s : Finset ι} {a b : ι → U}
    (hx : ∑ i ∈ s, a i ⊗ₜ[k] b i = Coalgebra.comul x) {d : ι → 𝓡.coefficientSpace}
    (hd : ∀ i ∈ s, ∀ y, (d i : Module.Dual k U) y = (c : Module.Dual k U) (b i * y)) :
    φ c * ofU 𝓡 x = ∑ i ∈ s, ofU 𝓡 (a i) * φ (d i) := by
  obtain ⟨W, hW, ω, rfl⟩ := exists_coefficient c
  have h : ∀ i ∈ s, d i = 𝓡.coefficient W hW (ω ∘ₗ LinearMap.mulLeft k (W.ρ (b i))) := fun i hi =>
    Subtype.ext (LinearMap.ext fun y => (hd i hi y).trans (congrArg ω (map_mul W.ρ _ y)))
  have e₁ : ∀ t : Module.End k W.V ⊗[k] 𝓡.DiffOp,
      TensorProduct.lid k _ (ω.rTensor _ (t * 1 ⊗ₜ[k] ofU 𝓡 x)) =
        TensorProduct.lid k _ (ω.rTensor _ t) * ofU 𝓡 x := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [add_mul, map_add, hp, hq]
    | tmul f a => simp
  have e₂ : ∀ (g : Module.End k W.V) (u : U) (t : Module.End k W.V ⊗[k] 𝓡.DiffOp),
      TensorProduct.lid k _ (ω.rTensor _ (g ⊗ₜ[k] ofU 𝓡 u * t)) =
        ofU 𝓡 u * TensorProduct.lid k _ ((ω ∘ₗ LinearMap.mulLeft k g).rTensor _ t) :=
    fun g u t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [mul_add, map_add, hp, hq]
      | tmul f a => simp
  rw [← lid_rTensor_canonicalElement, hφ, ← e₁, functionMatrix_mul, ← hx]
  simp only [map_sum, Finset.sum_mul, TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul]
  refine Finset.sum_congr rfl fun i hi => (e₂ _ _ _).trans ?_
  rw [h i hi, ← lid_rTensor_canonicalElement, hφ]

variable {δ : (locallyFinitePart k U).1 →ₗ[k] 𝓡.coefficientSpace ⊗[k] (locallyFinitePart k U).1}
  (hδ : ∀ (x : U) (y : (locallyFinitePart k U).1), (TensorProduct.lid k (locallyFinitePart k U).1
    ((Module.Dual.eval k U x ∘ₗ 𝓡.coefficientSpace.subtype).rTensor _ (δ y)) : U) =
      Hopf.adjoint k x (y : U))

include hδ

/-- For a map of modules `f : W → U'` and `F_W w = ∑ wᵢ ⊗ dᵢ`, the value of `y ↦ ∑ fᵢ S(yᵢ)` at
`f(w)` is `∑ dᵢ S(f(wᵢ))`, for the coadjoint map `y ↦ ∑ fᵢ ⊗ yᵢ`. -/
theorem mul_map_coadjoint_apply (W : Hopf.FDRep k U) (hW : 𝓡.category W)
    (f : W.V →ₗ[k] (locallyFinitePart k U).1)
    (hf : IsRepHom W.ρ (locallyFinitePart k U).2.2.act f) (w : W.V) :
    LinearMap.mul' k 𝓡.DiffOp (TensorProduct.map φ ((ofU 𝓡).toLinearMap ∘ₗ
      HopfAlgebra.antipode k ∘ₗ (locallyFinitePart k U).1.val.toLinearMap) (δ (f w))) =
    contract 𝓡 ((locallyFinitePart k U).1.val.toLinearMap ∘ₗ f)
      ((LinearMap.applyₗ w).rTensor 𝓡.DiffOp (functionMatrix 𝓡 W hW)) := by
  have h : δ (f w) = TensorProduct.comm k _ _ ((f ∘ₗ LinearMap.applyₗ w).rTensor _
      (𝓡.canonicalElement W hW)) := ext_of_eval _ fun x => Subtype.ext <| by
    rw [hδ, eval_comm_rTensor_canonicalElement W hW f hf]
    exact (HopfAlgebra.adjointAction_eq_hopfAdjoint x (f w : U)).symm
  rw [h, ← hφ]
  generalize 𝓡.canonicalElement W hW = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul g c => rfl

/-- A map `E : U' → D_U` with the value `∑ dᵢ S(f(wᵢ))` at `f(w)`, for maps of modules `f : W → U'`
and `F_W w = ∑ wᵢ ⊗ dᵢ`, is `y ↦ ∑ fᵢ S(yᵢ)`, for the coadjoint map `y ↦ ∑ fᵢ ⊗ yᵢ`. -/
theorem eq_mul_map_coadjoint {E : (locallyFinitePart k U).1 →ₐ[k] 𝓡.DiffOp}
    (hE : ∀ (W) (hW : 𝓡.category W) (f : W.V →ₗ[k] (locallyFinitePart k U).1),
      IsRepHom W.ρ (locallyFinitePart k U).2.2.act f → ∀ w : W.V,
        E (f w) = contract 𝓡 ((locallyFinitePart k U).1.val.toLinearMap ∘ₗ f)
          ((LinearMap.applyₗ w).rTensor 𝓡.DiffOp (functionMatrix 𝓡 W hW)))
    (y : (locallyFinitePart k U).1) :
    E y = LinearMap.mul' k 𝓡.DiffOp (TensorProduct.map φ ((ofU 𝓡).toLinearMap ∘ₗ
      HopfAlgebra.antipode k ∘ₗ (locallyFinitePart k U).1.val.toLinearMap) (δ y)) := by
  obtain ⟨W, f, hW, hf, w, rfl⟩ :=
    (LOperators.hasEnoughModules (𝓡 := 𝓡)).exists_image_locallyFinitePart y
  exact (hE W hW f hf w).trans (mul_map_coadjoint_apply hφ hδ W hW f hf w).symm

/-- **The right translations.** For the coadjoint map `y ↦ ∑ fᵢ ⊗ yᵢ` the map `y ↦ ∑ fᵢ S(yᵢ)` is an
algebra map `U' → D_U`, and its values commute with `U`. -/
theorem exists_algHom_coadjoint : ∃ E : (locallyFinitePart k U).1 →ₐ[k] 𝓡.DiffOp,
    (∀ y, E y = LinearMap.mul' k 𝓡.DiffOp (TensorProduct.map φ ((ofU 𝓡).toLinearMap ∘ₗ
      HopfAlgebra.antipode k ∘ₗ (locallyFinitePart k U).1.val.toLinearMap) (δ y))) ∧
    ∀ x y, Commute (ofU 𝓡 x) (E y) := by
  obtain ⟨E, ⟨hE, hc⟩, -⟩ := existsUnique_rightTranslation 𝓡
  exact ⟨E, eq_mul_map_coadjoint hφ hδ hE, hc⟩

/-- The map `y ↦ ∑ fᵢ S(yᵢ)` takes `1` to `1`. -/
theorem mul_map_coadjoint_one :
    LinearMap.mul' k 𝓡.DiffOp (TensorProduct.map φ ((ofU 𝓡).toLinearMap ∘ₗ
      HopfAlgebra.antipode k ∘ₗ (locallyFinitePart k U).1.val.toLinearMap) (δ 1)) = 1 := by
  obtain ⟨E, hE, -⟩ := exists_algHom_coadjoint hφ hδ
  rw [← hE, map_one]

/-- The map `y ↦ ∑ fᵢ S(yᵢ)` preserves products. -/
theorem mul_map_coadjoint_mul (y z : (locallyFinitePart k U).1) :
    LinearMap.mul' k 𝓡.DiffOp (TensorProduct.map φ ((ofU 𝓡).toLinearMap ∘ₗ
      HopfAlgebra.antipode k ∘ₗ (locallyFinitePart k U).1.val.toLinearMap) (δ (y * z))) =
    LinearMap.mul' k 𝓡.DiffOp (TensorProduct.map φ ((ofU 𝓡).toLinearMap ∘ₗ
      HopfAlgebra.antipode k ∘ₗ (locallyFinitePart k U).1.val.toLinearMap) (δ y)) *
    LinearMap.mul' k 𝓡.DiffOp (TensorProduct.map φ ((ofU 𝓡).toLinearMap ∘ₗ
      HopfAlgebra.antipode k ∘ₗ (locallyFinitePart k U).1.val.toLinearMap) (δ z)) := by
  obtain ⟨E, hE, -⟩ := exists_algHom_coadjoint hφ hδ
  rw [← hE, ← hE, ← hE, map_mul]

/-- The values of the map `y ↦ ∑ fᵢ S(yᵢ)` commute with `U`. -/
theorem commute_mul_map_coadjoint (x : U) (y : (locallyFinitePart k U).1) :
    Commute (ofU 𝓡 x) (LinearMap.mul' k 𝓡.DiffOp (TensorProduct.map φ ((ofU 𝓡).toLinearMap ∘ₗ
      HopfAlgebra.antipode k ∘ₗ (locallyFinitePart k U).1.val.toLinearMap) (δ y))) := by
  obtain ⟨E, hE, hc⟩ := exists_algHom_coadjoint hφ hδ
  exact hE y ▸ hc x y

end Supplements.QuantumDModule
