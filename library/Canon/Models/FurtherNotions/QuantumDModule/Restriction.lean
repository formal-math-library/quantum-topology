/-
Ribbon structures in a completion carried over to a Hopf algebra with the same modules.
-/
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.Lemmas.QuantumGroup.QuantumDModule.RibbonBasics

/-!
# Ribbon structures along a map of Hopf algebras

Let `φ : H → U` be a map of Hopf algebras, and let `U` have a ribbon structure on a class of
modules.  If on every module of the class `H` acts by the same operators as `U`, then `H` has a
ribbon structure on the restrictions of these modules, with the same operators `R` and `ν`
(`FurtherNotions.QuantumDModule.restriction`).
-/

universe u v w

open TensorProduct Hopf

noncomputable section

namespace FurtherNotions.QuantumDModule

variable {k : Type u} {H : Type w} {U : Type v} [Field k] [Ring H] [HopfAlgebra k H] [Ring U]
  [HopfAlgebra k U] (φ : H →ₐc[k] U) (𝓡 : RibbonCompletion k U)

/-- On every module of the class `H` acts by the same operators as `U`. -/
def ActsFully : Prop :=
  ∀ V : FDRep k U, 𝓡.category V → ∀ x : U, ∃ y : H, V.ρ x = V.ρ (φ y)

/-- The modules over `H` that are restrictions of modules of the class. -/
def IsRestricted (V : FDRep k H) : Prop :=
  ∃ ρ : U →ₐ[k] Module.End k V.V, 𝓡.category ⟨V.V, ρ⟩ ∧ ∀ y, ρ (φ y) = V.ρ y

variable {φ 𝓡}

/-- The action of `U` that restricts to that of `H`. -/
def extension {V : FDRep k H} (hV : IsRestricted φ 𝓡 V) : U →ₐ[k] Module.End k V.V :=
  hV.choose

theorem extension_mem {V : FDRep k H} (hV : IsRestricted φ 𝓡 V) : 𝓡.category ⟨V.V, extension hV⟩ :=
  hV.choose_spec.1

theorem extension_apply {V : FDRep k H} (hV : IsRestricted φ 𝓡 V) (y : H) :
    extension hV (φ y) = V.ρ y :=
  hV.choose_spec.2 y

/-- A map of modules over `H` is one of modules over `U`. -/
theorem isRepHom_of_actsFully (h : ActsFully φ 𝓡) {V W : FDRep k U} (hV : 𝓡.category V)
    (hW : 𝓡.category W) {f : V.V →ₗ[k] W.V} (hf : ∀ y, f ∘ₗ V.ρ (φ y) = W.ρ (φ y) ∘ₗ f) :
    IsRepHom V.ρ W.ρ f := fun x => by
  obtain ⟨y, hy⟩ := h _ (𝓡.prod_mem V W hV hW) x
  have h₁ : V.ρ x = V.ρ (φ y) :=
    LinearMap.ext fun v => congrArg Prod.fst (LinearMap.congr_fun hy (v, 0))
  have h₂ : W.ρ x = W.ρ (φ y) :=
    LinearMap.ext fun v => congrArg Prod.snd (LinearMap.congr_fun hy (0, v))
  rw [h₁, h₂, hf]

/-- A map of modules over `H` is one of the modules over `U` that they come from. -/
theorem isRepHom_extension (h : ActsFully φ 𝓡) {V W : FDRep k H} (hV : IsRestricted φ 𝓡 V)
    (hW : IsRestricted φ 𝓡 W) {f : V.V →ₗ[k] W.V} (hf : IsRepHom V.ρ W.ρ f) :
    IsRepHom (extension hV) (extension hW) f :=
  isRepHom_of_actsFully h (V := ⟨V.V, extension hV⟩) (W := ⟨W.V, extension hW⟩) (extension_mem hV)
    (extension_mem hW) fun y => by
      change f ∘ₗ extension hV (φ y) = extension hW (φ y) ∘ₗ f
      rw [extension_apply, extension_apply, hf]

/-- The action of `U` is determined by that of `H`. -/
theorem extension_eq (h : ActsFully φ 𝓡) {V : FDRep k H} (hV : IsRestricted φ 𝓡 V)
    {ρ : U →ₐ[k] Module.End k V.V} (hρ : 𝓡.category ⟨V.V, ρ⟩) (e : ∀ y, ρ (φ y) = V.ρ y) :
    extension hV = ρ :=
  AlgHom.ext fun x => isRepHom_of_actsFully h (V := ⟨V.V, extension hV⟩) (W := ⟨V.V, ρ⟩)
    (extension_mem hV) hρ (f := LinearMap.id) (fun y => by
      change extension hV (φ y) = ρ (φ y)
      rw [extension_apply, e]) x

/-- On a tensor product `H` acts through `U`. -/
theorem tensorRep_map {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : U →ₐ[k] Module.End k V} {σ : U →ₐ[k] Module.End k W} {ρ' : H →ₐ[k] Module.End k V}
    {σ' : H →ₐ[k] Module.End k W} (hρ : ∀ y, ρ (φ y) = ρ' y) (hσ : ∀ y, σ (φ y) = σ' y) (y : H) :
    tensorRep ρ σ (φ y) = tensorRep ρ' σ' y ∧
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map ρ σ (TensorProduct.comm k U U (Coalgebra.comul (φ y)))) =
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map ρ' σ' (TensorProduct.comm k H H (Coalgebra.comul y))) := by
  have e : ∀ t : H ⊗[k] H,
      Algebra.TensorProduct.map ρ σ (TensorProduct.map (φ : H →ₗ[k] U) (φ : H →ₗ[k] U) t) =
          Algebra.TensorProduct.map ρ' σ' t ∧
        Algebra.TensorProduct.map ρ σ (TensorProduct.comm k U U
            (TensorProduct.map (φ : H →ₗ[k] U) (φ : H →ₗ[k] U) t)) =
          Algebra.TensorProduct.map ρ' σ' (TensorProduct.comm k H H t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha.1, hb.1, ha.2, hb.2, and_self]
    | tmul a b => simp [hρ, hσ]
  have h : Coalgebra.comul (R := k) (φ y) =
      TensorProduct.map (φ : H →ₗ[k] U) (φ : H →ₗ[k] U) (Coalgebra.comul y) :=
    (CoalgHomClass.map_comp_comul_apply φ y).symm
  rw [h]
  exact ⟨congrArg _ ((congrArg _ h).trans (e _).1), congrArg _ (e _).2⟩

/-- A dual module over `U` restricts to the dual module over `H`. -/
theorem dualRep_map {V : Type*} [AddCommGroup V] [Module k V] {ρ : U →ₐ[k] Module.End k V}
    {ρ' : H →ₐ[k] Module.End k V} (hρ : ∀ y, ρ (φ y) = ρ' y) (y : H) :
    dualRep ρ (φ y) = dualRep ρ' y := by
  change Module.Dual.transpose (ρ (HopfAlgebra.antipode k (φ y))) =
    Module.Dual.transpose (ρ' (HopfAlgebra.antipode k y))
  rw [← bialgHom_antipode, hρ]

/-- A submodule over `H` of a module over `U` is one over `U`. -/
theorem isRestricted_of_injective (h : ActsFully φ 𝓡) (V W : FDRep k H) (f : V.V →ₗ[k] W.V)
    (hf : IsRepHom V.ρ W.ρ f) (hinj : Function.Injective f) (hW : IsRestricted φ 𝓡 W) :
    IsRestricted φ 𝓡 V := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.2 hinj)
  have hgf : ∀ v, g (f v) = v := LinearMap.congr_fun hg
  have key : ∀ x v, f (g (extension hW x (f v))) = extension hW x (f v) := fun x v => by
    obtain ⟨y, hy⟩ := h _ (extension_mem hW) x
    have e : extension hW x (f v) = f (V.ρ y v) :=
      (LinearMap.congr_fun (hy.trans (extension_apply hW y)) (f v)).trans (hf.apply y v).symm
    rw [e, hgf]
  let ρ : U →ₐ[k] Module.End k V.V := AlgHom.ofLinearMap
    { toFun := fun x => g ∘ₗ extension hW x ∘ₗ f
      map_add' := fun x y => by
        rw [map_add, LinearMap.add_comp, LinearMap.comp_add]
      map_smul' := fun c x => by
        rw [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply] }
    (LinearMap.ext fun v => by simp [hgf])
    (fun x y => LinearMap.ext fun v => by
      change g (extension hW (x * y) (f v)) = g (extension hW x (f (g (extension hW y (f v)))))
      rw [key, map_mul, Module.End.mul_apply])
  have hρ : IsRepHom ρ (extension hW) f := fun x => LinearMap.ext fun v => key x v
  exact ⟨ρ, 𝓡.sub_mem ⟨V.V, ρ⟩ ⟨W.V, extension hW⟩ f hρ hinj (extension_mem hW), fun y =>
    LinearMap.ext fun v => hinj ((hρ.apply (φ y) v).trans
      ((LinearMap.congr_fun (extension_apply hW y) (f v)).trans (hf.apply y v).symm))⟩

/-- The action of `U` on a tensor product is that on the tensor product of the two modules. -/
theorem extension_tensor (h : ActsFully φ 𝓡) {V W : FDRep k H} (hV : IsRestricted φ 𝓡 V)
    (hW : IsRestricted φ 𝓡 W) (hVW : IsRestricted φ 𝓡 (V.tensor W)) :
    extension hVW = tensorRep (extension hV) (extension hW) :=
  extension_eq h hVW (𝓡.tensor_mem ⟨V.V, extension hV⟩ ⟨W.V, extension hW⟩ (extension_mem hV)
    (extension_mem hW)) fun y => (tensorRep_map (extension_apply hV) (extension_apply hW) y).1

/-- The action of `U` on a dual module is the dual one. -/
theorem extension_dual (h : ActsFully φ 𝓡) {V : FDRep k H} (hV : IsRestricted φ 𝓡 V)
    (hV' : IsRestricted φ 𝓡 V.dual) : extension hV' = dualRep (extension hV) :=
  extension_eq h hV' (𝓡.dual_mem ⟨V.V, extension hV⟩ (extension_mem hV))
    (dualRep_map (extension_apply hV))

/-- The operator `R` depends on the two actions alone. -/
theorem rMatrix_congr {V W : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] {ρ ρ' : U →ₐ[k] Module.End k V}
    {σ σ' : U →ₐ[k] Module.End k W} (e : ρ = ρ') (e' : σ = σ') (h₁ : 𝓡.category ⟨V, ρ⟩)
    (h₂ : 𝓡.category ⟨W, σ⟩) (h₃ : 𝓡.category ⟨V, ρ'⟩) (h₄ : 𝓡.category ⟨W, σ'⟩) :
    (𝓡.rMatrix ⟨V, ρ⟩ ⟨W, σ⟩ h₁ h₂ : Module.End k (V ⊗[k] W)) =
      𝓡.rMatrix ⟨V, ρ'⟩ ⟨W, σ'⟩ h₃ h₄ := by
  subst e e'
  rfl

/-- The operator `ν` depends on the action alone. -/
theorem ribbon_congr {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {ρ ρ' : U →ₐ[k] Module.End k V} (e : ρ = ρ') (h₁ : 𝓡.category ⟨V, ρ⟩)
    (h₂ : 𝓡.category ⟨V, ρ'⟩) :
    (𝓡.ribbon ⟨V, ρ⟩ h₁ : Module.End k V) = 𝓡.ribbon ⟨V, ρ'⟩ h₂ := by
  subst e
  rfl

/-- The restriction of a ribbon structure along `φ : H → U`, if `H` acts on every module of the
class by the same operators as `U`. -/
def restriction (h : ActsFully φ 𝓡) : RibbonCompletion k H where
  category := IsRestricted φ 𝓡
  trivial_mem := ⟨trivialRep k U, 𝓡.trivial_mem, fun y => LinearMap.ext fun c => by
    change Coalgebra.counit (R := k) (φ y) * c = Coalgebra.counit (R := k) y * c
    rw [CoalgHomClass.counit_comp_apply]⟩
  tensor_mem V W hV hW := ⟨tensorRep (extension hV) (extension hW),
    𝓡.tensor_mem _ _ (extension_mem hV) (extension_mem hW), fun y =>
      (tensorRep_map (extension_apply hV) (extension_apply hW) y).1⟩
  dual_mem V hV := ⟨dualRep (extension hV), 𝓡.dual_mem _ (extension_mem hV),
    dualRep_map (extension_apply hV)⟩
  prod_mem V W hV hW := ⟨prodRep (extension hV) (extension hW),
    𝓡.prod_mem _ _ (extension_mem hV) (extension_mem hW), fun y => by
      rw [prodRep_apply, prodRep_apply, extension_apply, extension_apply]⟩
  sub_mem := isRestricted_of_injective h
  rMatrix V W hV hW := 𝓡.rMatrix ⟨V.V, extension hV⟩ ⟨W.V, extension hW⟩ (extension_mem hV)
    (extension_mem hW)
  ribbon V hV := 𝓡.ribbon ⟨V.V, extension hV⟩ (extension_mem hV)
  rMatrix_natural V W V' W' hV hW hV' hW' f g hf hg :=
    𝓡.rMatrix_natural ⟨V.V, extension hV⟩ ⟨W.V, extension hW⟩ ⟨V'.V, extension hV'⟩
      ⟨W'.V, extension hW'⟩ (extension_mem hV) (extension_mem hW) (extension_mem hV')
      (extension_mem hW') f g (isRepHom_extension h hV hV' hf) (isRepHom_extension h hW hW' hg)
  rMatrix_comul V W hV hW x := by
    have e := tensorRep_map (extension_apply hV) (extension_apply hW) x
    rw [actOn_map, ← e.1, ← e.2]
    exact 𝓡.rMatrix_mul_tensorRep ⟨V.V, extension hV⟩ ⟨W.V, extension hW⟩ _ _ (φ x)
  rMatrix_tensor_left V V' W hV hV' hW := by
    have hVV' : IsRestricted φ 𝓡 (V.tensor V') := ⟨tensorRep (extension hV) (extension hV'),
      𝓡.tensor_mem _ _ (extension_mem hV) (extension_mem hV'), fun y =>
        (tensorRep_map (extension_apply hV) (extension_apply hV') y).1⟩
    exact (rMatrix_congr (extension_tensor h hV hV' hVV') rfl (extension_mem hVV')
      (extension_mem hW) (𝓡.tensor_mem ⟨V.V, extension hV⟩ ⟨V'.V, extension hV'⟩ (extension_mem hV)
        (extension_mem hV')) (extension_mem hW)).trans
      (𝓡.rMatrix_tensor_left ⟨V.V, extension hV⟩ ⟨V'.V, extension hV'⟩ ⟨W.V, extension hW⟩
        (extension_mem hV) (extension_mem hV') (extension_mem hW))
  rMatrix_tensor_right V W W' hV hW hW' := by
    have hWW' : IsRestricted φ 𝓡 (W.tensor W') := ⟨tensorRep (extension hW) (extension hW'),
      𝓡.tensor_mem _ _ (extension_mem hW) (extension_mem hW'), fun y =>
        (tensorRep_map (extension_apply hW) (extension_apply hW') y).1⟩
    exact (rMatrix_congr rfl (extension_tensor h hW hW' hWW') (extension_mem hV)
      (extension_mem hWW') (extension_mem hV)
      (𝓡.tensor_mem ⟨W.V, extension hW⟩ ⟨W'.V, extension hW'⟩ (extension_mem hW)
        (extension_mem hW'))).trans
      (𝓡.rMatrix_tensor_right ⟨V.V, extension hV⟩ ⟨W.V, extension hW⟩ ⟨W'.V, extension hW'⟩
        (extension_mem hV) (extension_mem hW) (extension_mem hW'))
  ribbon_isRepHom V hV x := by
    rw [← extension_apply hV]
    exact 𝓡.ribbon_isRepHom ⟨V.V, extension hV⟩ (extension_mem hV) (φ x)
  ribbon_natural V W hV hW f hf :=
    𝓡.ribbon_natural ⟨V.V, extension hV⟩ ⟨W.V, extension hW⟩ (extension_mem hV) (extension_mem hW) f
      (isRepHom_extension h hV hW hf)
  ribbon_tensor V W hV hW := by
    have hVW : IsRestricted φ 𝓡 (V.tensor W) := ⟨tensorRep (extension hV) (extension hW),
      𝓡.tensor_mem _ _ (extension_mem hV) (extension_mem hW), fun y =>
        (tensorRep_map (extension_apply hV) (extension_apply hW) y).1⟩
    exact (congrArg (· * _) (ribbon_congr (extension_tensor h hV hW hVW) (extension_mem hVW)
      (𝓡.tensor_mem ⟨V.V, extension hV⟩ ⟨W.V, extension hW⟩ (extension_mem hV)
        (extension_mem hW)))).trans
      (𝓡.ribbon_tensor ⟨V.V, extension hV⟩ ⟨W.V, extension hW⟩ (extension_mem hV)
        (extension_mem hW))
  ribbon_dual V hV := by
    have hV' : IsRestricted φ 𝓡 V.dual := ⟨dualRep (extension hV), 𝓡.dual_mem _ (extension_mem hV),
      dualRep_map (extension_apply hV)⟩
    exact (ribbon_congr (extension_dual h hV hV') (extension_mem hV')
      (𝓡.dual_mem ⟨V.V, extension hV⟩ (extension_mem hV))).trans
      (𝓡.ribbon_dual ⟨V.V, extension hV⟩ (extension_mem hV))

end FurtherNotions.QuantumDModule

end
