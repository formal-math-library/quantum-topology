/-
Two tensor products over the ground field as tensor products of bimodules.
-/
import Canon.Lemmas.Links5.Proofs.PDG.DerivedTensor
import Canon.Lemmas.PDG.Box.Cone
import Canon.Lemmas.PDG.Morita.TwistedRestriction
import Canon.Published5.PDGDerivedTensorComp

/-!
# Tensoring twice

Let `P` be a p-DG module over `A` and `W` one over `B`. The proofs identify the functors
`(P ⊗ W) ⊗ -` and `P ⊗ (W ⊗ -)` on derived categories. This is the isomorphism between the derived
tensor functor of a tensor product of bimodules and the composite of the two derived tensor
functors, for the bimodules `P ⊗ B` and `W ⊗ B`.

## Main definitions

* `Links5.extendRightTensorIso P W C`: the bimodules `(P ⊗ B) ⊗_B (W ⊗ C)` and `(P ⊗ W) ⊗ C` are
  isomorphic.

## Main results

* `Links5.derivedTensorTensorIso_comm`: the two isomorphisms of derived functors agree.
-/

noncomputable section

open CategoryTheory MulOpposite TensorProduct

namespace Links5

open PDG
open Published5.PDG (Bimodule inl inr opposite tensor tmul tensorBimodule tmulBimodule)

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}

/-- A linear map between bimodules that commutes with both actions is linear over `A ⊗ Bᵒᵖ`. -/
def bimoduleLinear {X Y : Bimodule A B} (φ : X.carrier →ₗ[k] Y.carrier)
    (hl : ∀ a x, φ (inl A (opposite B) a • x) = inl A (opposite B) a • φ x)
    (hr : ∀ b x, φ (inr A (opposite B) (op b) • x) = inr A (opposite B) (op b) • φ x) :
    X.carrier →ₗ[(Alg.tensor A (opposite B)).carrier] Y.carrier where
  toFun := φ
  map_add' := φ.map_add
  map_smul' z x := by
    let T := (Alg.tensor A (opposite B)).carrier
    let f : T →ₗ[k] Y.carrier := φ ∘ₗ (Algebra.lsmul k k X.carrier).toLinearMap.flip x
    let g : T →ₗ[k] Y.carrier := (Algebra.lsmul k k Y.carrier).toLinearMap.flip (φ x)
    have h : f = g := TensorProduct.ext' fun a b => by
      have hab : (a ⊗ₜ[k] b : A.carrier ⊗[k] (opposite B).carrier) =
          a ⊗ₜ[k] 1 * 1 ⊗ₜ[k] b := by simp
      have h : f (inl A (opposite B) a * inr A (opposite B) b) =
          g (inl A (opposite B) a * inr A (opposite B) b) :=
        (congrArg φ (mul_smul _ _ x)).trans ((hl a _).trans ((congrArg (_ • ·) (hr b.unop x)).trans
          (mul_smul _ _ (φ x)).symm))
      exact (congrArg f hab).trans (h.trans (congrArg g hab).symm)
    exact LinearMap.congr_fun h z

variable (P : PDG.Mod A) (W : PDG.Mod B) (C : Alg k p δ)

/-- The map `(m ⊗ b, w ⊗ c) ↦ (m ⊗ b w) ⊗ c`. -/
def contractRight : (extendRight P B).carrier →ₗ[k] (extendRight W C).carrier →ₗ[k]
    (extendRight (P.tensorMod W) C).carrier :=
  LinearMap.rTensorHom (opposite C).carrier ∘ₗ contract P W

/-- Its value. -/
theorem contractRight_extendRightMk (m : P.carrier) (b : B.carrier) (w : W.carrier)
    (c : C.carrier) : contractRight P W C (extendRightMk m b) (extendRightMk w c) =
      extendRightMk (tensorModMk P W m (b • w)) c :=
  rfl

variable {P W C} in
/-- Bilinear maps on `P ⊗ B` and `W ⊗ C` that agree on the vectors `m ⊗ b` and `w ⊗ c` agree. -/
theorem extendRight_ext₂ {V : Type*} [AddCommGroup V] [Module k V]
    {f g : (extendRight P B).carrier →ₗ[k] (extendRight W C).carrier →ₗ[k] V}
    (h : ∀ m b w c, f (extendRightMk m b) (extendRightMk w c) =
      g (extendRightMk m b) (extendRightMk w c)) : f = g :=
  extendRight_ext fun m b => extendRight_ext (h m b)

variable {P W C} in
/-- Linear maps out of `(P ⊗ B) ⊗_B (W ⊗ C)` that agree on the vectors `(m ⊗ b) ⊗ (w ⊗ c)` agree. -/
theorem tensorExtendRight_ext {V : Type*} [AddCommGroup V] [Module k V]
    {f g : (tensorBimodule (extendRight P B) (extendRight W C)).carrier →ₗ[k] V}
    (h : ∀ m b w c, f (tmulBimodule _ _ (extendRightMk m b) (extendRightMk w c)) =
      g (tmulBimodule _ _ (extendRightMk m b) (extendRightMk w c))) : f = g :=
  Published5.PDG.tensorBimodule_ext <| LinearMap.congr_fun₂ <| extendRight_ext₂
    (f := (tmulBimodule _ _).compr₂ f) (g := (tmulBimodule _ _).compr₂ g) h

/-- The map `(m ⊗ b) ⊗ (w ⊗ c) ↦ (m ⊗ b w) ⊗ c`. -/
def contractRightLinear : (tensorBimodule (extendRight P B) (extendRight W C)).carrier →ₗ[k]
    (extendRight (P.tensorMod W) C).carrier :=
  Published5.PDG.tensorLift (X := extendRight P B) (N := Published5.PDG.left (extendRight W C))
    (contractRight P W C) fun b => LinearMap.congr_fun₂ <| extendRight_ext₂
      (f := contractRight P W C ∘ₗ Algebra.lsmul k k (extendRight P B).carrier
        (inr A (opposite B) (op b)))
      (g := (contractRight P W C).compl₂ (Algebra.lsmul k k (extendRight W C).carrier
        (inl B (opposite C) b))) fun m b' w c => by
          simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, Algebra.lsmul_coe,
            inr_smul_extendRightMk, inl_smul_extendRightMk, contractRight_extendRightMk, mul_smul]

/-- Its value. -/
theorem contractRightLinear_tmul (m : P.carrier) (b : B.carrier) (w : W.carrier) (c : C.carrier) :
    contractRightLinear P W C (tmulBimodule _ _ (extendRightMk m b) (extendRightMk w c)) =
      extendRightMk (tensorModMk P W m (b • w)) c :=
  rfl

/-- The morphism `(m ⊗ b) ⊗ (w ⊗ c) ↦ (m ⊗ b w) ⊗ c` of bimodules. -/
def contractRightHom :
    tensorBimodule (extendRight P B) (extendRight W C) ⟶ extendRight (P.tensorMod W) C where
  toLinearMap := bimoduleLinear (contractRightLinear P W C)
    (fun a => LinearMap.congr_fun <| tensorExtendRight_ext
      (f := contractRightLinear P W C ∘ₗ Algebra.lsmul k k _ (inl A (opposite C) a))
      (g := Algebra.lsmul k k _ (inl A (opposite C) a) ∘ₗ contractRightLinear P W C)
      fun m b w c => by
        simp only [LinearMap.comp_apply, Algebra.lsmul_coe,
          Published5.PDG.inl_smul_tmulBimodule, inl_smul_extendRightMk, contractRightLinear_tmul]
        rfl)
    (fun c => LinearMap.congr_fun <| tensorExtendRight_ext
      (f := contractRightLinear P W C ∘ₗ Algebra.lsmul k k _ (inr A (opposite C) (op c)))
      (g := Algebra.lsmul k k _ (inr A (opposite C) (op c)) ∘ₗ contractRightLinear P W C)
      fun m b w c' => by
        simp only [LinearMap.comp_apply, Algebra.lsmul_coe,
          Published5.PDG.inr_smul_tmulBimodule, inr_smul_extendRightMk, contractRightLinear_tmul])
  map_mem i x hx := Published5.PDG.tensorBimodule_map_mem (contractRightLinear P W C)
    (fun s t hst _ hx y hy => extendRight_map_mem ((contractRight P W C).flip y)
      (fun s₁ s₂ hs m hm b hb => extendRight_map_mem (contractRight P W C (extendRightMk m b))
        (fun t₁ t₂ ht w hw c hc => by
          rw [← hst, ← hs, ← ht, add_assoc s₁, ← add_assoc s₂, ← add_assoc s₁]
          exact extendRightMk_mem (P := P.tensorMod W)
            (Submodule.tmul_mem_tensorGrading hm (W.smul_mem hb hw)) hc) hy) hx) hx
  map_d := LinearMap.congr_fun <| tensorExtendRight_ext
    (f := contractRightLinear P W C ∘ₗ (tensorBimodule (extendRight P B) (extendRight W C)).d)
    (g := (extendRight (P.tensorMod W) C).d ∘ₗ contractRightLinear P W C) fun m b w c => by
      simp only [LinearMap.comp_apply, Published5.PDG.d_tmulBimodule, d_extendRightMk, map_add,
        contractRightLinear_tmul, LinearMap.add_apply, d_tensorModMk, W.leibniz, add_assoc]

/-- The map `(m ⊗ w) ⊗ c ↦ (m ⊗ 1) ⊗ (w ⊗ c)`. -/
def expandRight : (extendRight (P.tensorMod W) C).carrier →ₗ[k]
    (tensorBimodule (extendRight P B) (extendRight W C)).carrier :=
  TensorProduct.lift (tmulBimodule (extendRight P B) (extendRight W C) ∘ₗ extendRightMk.flip 1) ∘ₗ
    (TensorProduct.assoc k P.carrier W.carrier (opposite C).carrier).toLinearMap

/-- Its value. -/
theorem expandRight_extendRightMk (m : P.carrier) (w : W.carrier) (c : C.carrier) :
    expandRight P W C (extendRightMk (tensorModMk P W m w) c) =
      tmulBimodule _ _ (extendRightMk m 1) (extendRightMk w c) :=
  rfl

/-- A vector `(m ⊗ b) ⊗ (w ⊗ c)` is `(m ⊗ 1) ⊗ (b w ⊗ c)`. -/
theorem tmulBimodule_extendRightMk (m : P.carrier) (b : B.carrier) (w : W.carrier)
    (c : C.carrier) :
    tmulBimodule (extendRight P B) (extendRight W C) (extendRightMk m 1) (extendRightMk (b • w) c) =
      tmulBimodule _ _ (extendRightMk m b) (extendRightMk w c) := by
  rw [← inl_smul_extendRightMk]
  refine (Published5.PDG.tmul_smul (X := extendRight P B)
    (N := Published5.PDG.left (extendRight W C)) b (extendRightMk m 1) (extendRightMk w c)).trans ?_
  rw [inr_smul_extendRightMk, one_mul]
  rfl

instance : IsIso (contractRightHom P W C) := by
  have h₁ : expandRight P W C ∘ₗ contractRightLinear P W C = LinearMap.id :=
    tensorExtendRight_ext fun m b w c => tmulBimodule_extendRightMk P W C m b w c
  have h₂ : contractRightLinear P W C ∘ₗ expandRight P W C = LinearMap.id :=
    extendRight_ext fun t c => LinearMap.congr_fun (tensorMod_ext
      (f := contractRightLinear P W C ∘ₗ expandRight P W C ∘ₗ extendRightMk.flip c)
      (g := extendRightMk.flip c) fun m w =>
        congrArg (fun w => extendRightMk (tensorModMk P W m w) c) (one_smul B.carrier w)) t
  exact PDG.Mod.isIso_of_bijective _ (Function.bijective_iff_has_inverse.2
    ⟨expandRight P W C, fun x => LinearMap.congr_fun h₁ x, fun x => LinearMap.congr_fun h₂ x⟩)

/-- The bimodules `(P ⊗ B) ⊗_B (W ⊗ C)` and `(P ⊗ W) ⊗ C` are isomorphic, with
`(m ⊗ b) ⊗ (w ⊗ c)` going to `(m ⊗ b w) ⊗ c`. -/
def extendRightTensorIso :
    tensorBimodule (extendRight P B) (extendRight W C) ≅ extendRight (P.tensorMod W) C :=
  asIso (contractRightHom P W C)

/-- The tensor functor of `P ⊗ B` preserves quasi-isomorphisms. -/
theorem quasiIso_le_homotopyTensor_extendRight :
    quasiIso B ≤ (quasiIso A).inverseImage (Published5.PDG.homotopyTensor (extendRight P B)) := by
  rintro M N _ ⟨f, hf, rfl⟩
  refine ⟨(Published5.PDG.tensorFunctor.obj (extendRight P B)).map f, ?_, rfl⟩
  rw [← NatIso.naturality_1 (tensorFunctorIso P B).symm f]
  exact (PDG.Mod.isQuasiIso_hom (tensorIso P M.as)).comp ((P.isQuasiIso_tensorFunctor hf).comp
    (PDG.Mod.isQuasiIso_hom (tensorIso P N.as).symm))

variable {P W C} in
/-- Morphisms out of `((P ⊗ B) ⊗_B (W ⊗ C)) ⊗_C V` that agree on the vectors
`((m ⊗ b) ⊗ (w ⊗ c)) ⊗ v` agree. -/
theorem tensorExtendRight_hom_ext {V : PDG.Mod C} {M : PDG.Mod A}
    {f g : tensor (tensorBimodule (extendRight P B) (extendRight W C)) V ⟶ M}
    (h : ∀ m b w c v, f.toLinearMap
        (tmul _ V (tmulBimodule _ _ (extendRightMk m b) (extendRightMk w c)) v) =
      g.toLinearMap (tmul _ V (tmulBimodule _ _ (extendRightMk m b) (extendRightMk w c)) v)) :
    f = g :=
  Published5.PDG.tensor_hom_ext fun x v => LinearMap.congr_fun (tensorExtendRight_ext
    (f := f.toLinearMap.restrictScalars k ∘ₗ (tmul _ V).flip v)
    (g := g.toLinearMap.restrictScalars k ∘ₗ (tmul _ V).flip v) fun m b w c => h m b w c v) x

variable (V : PDG.Mod B)

/-- On modules the two ways from `((P ⊗ B) ⊗_B (W ⊗ B)) ⊗_B V` to `P ⊗ (W ⊗ V)` agree. -/
theorem tensorTensorIso_comm :
    (Published5.PDG.tensorFunctor.map (contractRightHom P W B)).app V ≫
        (tensorIso (P.tensorMod W) V).hom ≫ (P.tensorTensorIso V W).hom =
      (Published5.PDG.tensorTensorIso (extendRight P B) (extendRight W B)).hom.app V ≫
        (Published5.PDG.tensorFunctor.obj (extendRight P B)).map (tensorIso W V).hom ≫
          (tensorIso P (W.tensorMod V)).hom :=
  tensorExtendRight_hom_ext fun _ _ _ _ _ => rfl

/-- The comparison of the proofs between `(P ⊗ W) ⊗ -` and `P ⊗ (W ⊗ -)` on a module of the derived
category is that of the tensor products. -/
theorem derivedTensorTensorIso_hom_app (V : HomotopyCategory B) :
    (P.derivedTensorTensorIso W).hom.app ((derivedQ B).obj V) ≫
        P.derivedTensor.map ((derivedTensorFac W B).hom.app V) ≫
          (derivedTensorFac P B).hom.app (W.homotopyTensor.obj V) =
      (derivedTensorFac (P.tensorMod W) B).hom.app V ≫
        (derivedQ A).map ((toHomotopy A).map (P.tensorTensorIso V.as W).hom) := by
  have h (Q : PDG.Mod A) : Localization.Lifting.iso (derivedQ B) (quasiIso B)
      (Q.homotopyTensor ⋙ derivedQ A) Q.derivedTensor = derivedTensorFac Q B := rfl
  have h' : Localization.Lifting.iso (derivedQ B) (quasiIso B) (W.homotopyTensor ⋙ derivedQ B)
      W.derivedTensor = derivedTensorFac W B := rfl
  unfold PDG.Mod.derivedTensorTensorIso
  simp only [Localization.liftNatIso_hom, Localization.liftNatTrans_app, h, h']
  have h₃ : (derivedTensorFac P B).inv.app (W.homotopyTensor.obj V) ≫
      P.derivedTensor.map ((derivedTensorFac W B).inv.app V) ≫
        P.derivedTensor.map ((derivedTensorFac W B).hom.app V) ≫
          (derivedTensorFac P B).hom.app (W.homotopyTensor.obj V) = 𝟙 _ :=
    (Category.assoc _ _ _).symm.trans (P.derivedTensor.mapIso ((derivedTensorFac W B).app V) ≪≫
      (derivedTensorFac P B).app (W.homotopyTensor.obj V)).inv_hom_id
  dsimp
  simp only [Category.assoc, Category.comp_id]
  exact congrArg ((derivedTensorFac (P.tensorMod W) B).hom.app V ≫ ·)
    ((congrArg (_ ≫ ·) ((Category.id_comp _).trans h₃)).trans (Category.comp_id _))

variable {C} in
/-- The comparison of `X ⊗_B Y` with `X` and `Y` on a module of the derived category is that of the
tensor products. -/
theorem flatTensorTensorIso_hom_app {X : Bimodule A B} (Y : Bimodule B C)
    (hX : quasiIso B ≤ (quasiIso A).inverseImage (Published5.PDG.homotopyTensor X))
    (V : HomotopyCategory C) :
    (Published5.PDG.flatTensorTensorIso hX Y).hom.app ((derivedQ C).obj V) ≫
        (Published5.PDG.derivedTensor X).map ((Published5.PDG.derivedTensorCounit Y).app V) ≫
          (Published5.PDG.derivedTensorCounit X).app ((Published5.PDG.homotopyTensor Y).obj V) =
      (Published5.PDG.derivedTensorCounit (tensorBimodule X Y)).app V ≫
        (derivedQ A).map ((Published5.PDG.homotopyTensorTensorIso X Y).hom.app V) := by
  have := Published5.PDG.isLeftDerivedFunctor_derivedTensor_comp hX Y
  have h : (Published5.PDG.flatTensorTensorIso hX Y).hom.app ((derivedQ C).obj V) ≫
      (Published5.PDG.derivedTensorCompCounit X Y).app V =
        (Published5.PDG.derivedTensorCounit (tensorBimodule X Y)).app V ≫ 𝟙 _ :=
    Functor.leftDerivedNatTrans_app _ _ _ _ (quasiIso C) _ V
  dsimp [Published5.PDG.derivedTensorCompCounit] at h
  simp only [Category.id_comp, Category.comp_id] at h
  rw [← h]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
  exact congrArg (_ ≫ _ ≫ ·) ((Category.comp_id _).symm.trans
    (congrArg (_ ≫ ·) ((derivedQ A).map_id _).symm))

section Natural

variable {C} {X X' : Bimodule A B} (μ : X ⟶ X') (Y : Bimodule B C)

/-- The linear map `μ ⊗ 1`. -/
def tensorBimoduleLinear : (tensorBimodule X Y).carrier →ₗ[k] (tensorBimodule X' Y).carrier :=
  (Published5.PDG.tensorHom μ (𝟙 (Published5.PDG.left Y))).toLinearMap.restrictScalars k

/-- Its value. -/
theorem tensorBimoduleLinear_tmul (x : X.carrier) (y : Y.carrier) :
    tensorBimoduleLinear μ Y (tmulBimodule X Y x y) = tmulBimodule X' Y (μ.toLinearMap x) y :=
  rfl

/-- The map `μ ⊗ 1` of tensor products of bimodules. -/
def tensorBimoduleMap : tensorBimodule X Y ⟶ tensorBimodule X' Y where
  toLinearMap := bimoduleLinear (tensorBimoduleLinear μ Y)
    (fun a => LinearMap.congr_fun <| Published5.PDG.tensorBimodule_ext
      (f := tensorBimoduleLinear μ Y ∘ₗ Algebra.lsmul k k _ (inl A (opposite C) a))
      (g := Algebra.lsmul k k _ (inl A (opposite C) a) ∘ₗ tensorBimoduleLinear μ Y)
      fun x y => by
        simp only [LinearMap.comp_apply, Algebra.lsmul_coe, tensorBimoduleLinear_tmul,
          Published5.PDG.inl_smul_tmulBimodule, map_smul])
    (fun c => LinearMap.congr_fun <| Published5.PDG.tensorBimodule_ext
      (f := tensorBimoduleLinear μ Y ∘ₗ Algebra.lsmul k k _ (inr A (opposite C) (op c)))
      (g := Algebra.lsmul k k _ (inr A (opposite C) (op c)) ∘ₗ tensorBimoduleLinear μ Y)
      fun x y => by
        simp only [LinearMap.comp_apply, Algebra.lsmul_coe, tensorBimoduleLinear_tmul,
          Published5.PDG.inr_smul_tmulBimodule])
  map_mem := (Published5.PDG.tensorHom μ (𝟙 (Published5.PDG.left Y))).map_mem
  map_d := (Published5.PDG.tensorHom μ (𝟙 (Published5.PDG.left Y))).map_d

/-- On homotopy categories the isomorphism `(X ⊗_B Y) ⊗_C V ≅ X ⊗_B (Y ⊗_C V)` is natural in `X`. -/
theorem homotopyTensorTensorIso_naturality (V : HomotopyCategory C) :
    (Published5.PDG.homotopyTensorMap (tensorBimoduleMap μ Y)).app V ≫
        (Published5.PDG.homotopyTensorTensorIso X' Y).hom.app V =
      (Published5.PDG.homotopyTensorTensorIso X Y).hom.app V ≫
        (Published5.PDG.homotopyTensorMap μ).app ((Published5.PDG.homotopyTensor Y).obj V) :=
  have h : (Published5.PDG.tensorFunctor.map (tensorBimoduleMap μ Y)).app V.as ≫
      (Published5.PDG.tensorTensorIso X' Y).hom.app V.as =
        (Published5.PDG.tensorTensorIso X Y).hom.app V.as ≫
          (Published5.PDG.tensorFunctor.map μ).app (tensor Y V.as) :=
    Published5.PDG.tensor_tensor_hom_ext _ _ fun _ _ _ => rfl
  ((toHomotopy A).map_comp _ _).symm.trans
    ((congrArg (toHomotopy A).map h).trans ((toHomotopy A).map_comp _ _))

/-- The comparison of `X ⊗_B Y` with `X` and `Y` is natural in `X`. -/
theorem flatTensorTensorIso_naturality
    (hX : quasiIso B ≤ (quasiIso A).inverseImage (Published5.PDG.homotopyTensor X))
    (hX' : quasiIso B ≤ (quasiIso A).inverseImage (Published5.PDG.homotopyTensor X')) :
    Published5.PDG.derivedTensorMap (tensorBimoduleMap μ Y) ≫
        (Published5.PDG.flatTensorTensorIso hX' Y).hom =
      (Published5.PDG.flatTensorTensorIso hX Y).hom ≫
        Functor.whiskerLeft (Published5.PDG.derivedTensor Y)
          (Published5.PDG.derivedTensorMap μ) := by
  have := Published5.PDG.isLeftDerivedFunctor_derivedTensor_comp hX' Y
  refine Functor.leftDerived_ext _ (Published5.PDG.derivedTensorCompCounit X' Y) (quasiIso C) _ _ _
    (NatTrans.ext (funext fun V => ?_))
  let T := Published5.PDG.derivedTensor X
  let T' := Published5.PDG.derivedTensor X'
  let η := Published5.PDG.derivedTensorMap μ
  let c := (Published5.PDG.derivedTensorCounit Y).app V
  let d := (Published5.PDG.derivedTensorCounit X).app ((Published5.PDG.homotopyTensor Y).obj V)
  let d' := (Published5.PDG.derivedTensorCounit X').app ((Published5.PDG.homotopyTensor Y).obj V)
  let f := (Published5.PDG.flatTensorTensorIso hX Y).hom.app ((derivedQ C).obj V)
  let f' := (Published5.PDG.flatTensorTensorIso hX' Y).hom.app ((derivedQ C).obj V)
  let ν := (Published5.PDG.derivedTensorMap (tensorBimoduleMap μ Y)).app ((derivedQ C).obj V)
  have h₁ := flatTensorTensorIso_hom_app Y hX' V
  have h₂ := flatTensorTensorIso_hom_app Y hX V
  have h₃ := Published5.PDG.derivedTensorMap_app (tensorBimoduleMap μ Y) V
  have h₄ := η.naturality c
  have h₅ := Published5.PDG.derivedTensorMap_app μ ((Published5.PDG.homotopyTensor Y).obj V)
  have h₆ := (derivedQ A).congr_map (homotopyTensorTensorIso_naturality μ Y V)
  rw [Functor.map_comp, Functor.map_comp] at h₆
  have key : ν ≫ f' ≫ T'.map c ≫ d' = f ≫ η.app _ ≫ T'.map c ≫ d' := by
    refine (congrArg (ν ≫ ·) h₁).trans ?_
    rw [reassoc_of% h₃, h₆, ← reassoc_of% h₂, ← reassoc_of% h₄]
    exact congrArg (fun g => f ≫ T.map c ≫ g) h₅.symm
  have hc : (Published5.PDG.derivedTensorCompCounit X' Y).app V = (T'.map c ≫ d') ≫
      (derivedQ A).map ((Published5.PDG.homotopyTensorTensorIso X' Y).inv.app V) := by
    dsimp [Published5.PDG.derivedTensorCompCounit]
    simp only [Category.id_comp, Category.assoc]
    rfl
  change (ν ≫ f') ≫ (Published5.PDG.derivedTensorCompCounit X' Y).app V =
    (f ≫ η.app _) ≫ (Published5.PDG.derivedTensorCompCounit X' Y).app V
  rw [hc, Category.assoc, Category.assoc]
  exact (by simpa only [Category.assoc] using congrArg (· ≫ (derivedQ A).map _) key)

end Natural

/-- On homotopy categories the two ways from `((P ⊗ B) ⊗_B (W ⊗ B)) ⊗_B V` to `P ⊗ (W ⊗ V)`
agree. -/
theorem homotopyTensorTensorIso_comm (V : PDG.Mod B) :
    (Published5.PDG.homotopyTensorMap (contractRightHom P W B)).app ((toHomotopy B).obj V) ≫
        (homotopyTensorIso (P.tensorMod W) B).hom.app ((toHomotopy B).obj V) ≫
          (toHomotopy A).map (P.tensorTensorIso V W).hom =
      (Published5.PDG.homotopyTensorTensorIso (extendRight P B) (extendRight W B)).hom.app
          ((toHomotopy B).obj V) ≫
        (Published5.PDG.homotopyTensor (extendRight P B)).map
            ((homotopyTensorIso W B).hom.app ((toHomotopy B).obj V)) ≫
          (homotopyTensorIso P B).hom.app (W.homotopyTensor.obj ((toHomotopy B).obj V)) :=
  have h {M N K L : PDG.Mod A} (f : M ⟶ N) (g : N ⟶ K) (l : K ⟶ L) :
      (toHomotopy A).map (f ≫ g ≫ l) =
        (toHomotopy A).map f ≫ (toHomotopy A).map g ≫ (toHomotopy A).map l := by
    rw [Functor.map_comp, Functor.map_comp]
  (h _ _ _).symm.trans ((congrArg (toHomotopy A).map (tensorTensorIso_comm P W V)).trans (h _ _ _))

/-- Three commuting squares in a row. -/
theorem comp_eq_of_squares {D : Type*} [Category* D] {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : D} {a : x₀ ⟶ x₁}
    {b : x₁ ⟶ x₂} {c : x₂ ⟶ x₃} {f₀ : x₀ ⟶ y₀} {f₁ : x₁ ⟶ y₁} {f₂ : x₂ ⟶ y₂} {f₃ : x₃ ⟶ y₃}
    {a' : y₀ ⟶ y₁} {b' : y₁ ⟶ y₂} {c' : y₂ ⟶ y₃} (h₁ : a ≫ f₁ = f₀ ≫ a') (h₂ : b ≫ f₂ = f₁ ≫ b')
    (h₃ : c ≫ f₃ = f₂ ≫ c') : (a ≫ b ≫ c) ≫ f₃ = f₀ ≫ a' ≫ b' ≫ c' := by
  rw [Category.assoc, Category.assoc, h₃, reassoc_of% h₂, reassoc_of% h₁]

/-- A commuting square in a category, followed by squares of two functors `S` and `T` with a map
from `T` to `S`. -/
theorem comp_eq_of_natTrans {D E : Type*} [Category* D] [Category* E] {T S : D ⥤ E} (β : T ⟶ S)
    {a b c d : D} {α : a ⟶ b} {f : b ⟶ c} {y : a ⟶ d} {i : d ⟶ c} (h₁ : α ≫ f = y ≫ i)
    {x z w w' x' : E} {t : x ⟶ T.obj a} {n : S.obj c ⟶ z} {u : T.obj c ⟶ w} {v : w ⟶ z}
    (h₂ : β.app c ≫ n = u ≫ v) {u' : T.obj d ⟶ w'} {i' : w' ⟶ w} (h₃ : T.map i ≫ u = u' ≫ i')
    {q : x ⟶ x'} {r : x' ⟶ w'} (h₄ : t ≫ T.map y ≫ u' = q ≫ r) :
    (t ≫ β.app a ≫ S.map α) ≫ S.map f ≫ n = q ≫ r ≫ i' ≫ v := by
  rw [Category.assoc, Category.assoc, ← S.map_comp_assoc, h₁, ← β.naturality_assoc, h₂,
    T.map_comp_assoc, reassoc_of% h₃, reassoc_of% h₄]

/-- The comparison of `(P ⊗ W) ⊗ -` with `P ⊗ (W ⊗ -)` on derived categories is the comparison of
the derived tensor functor of `(P ⊗ B) ⊗_B (W ⊗ B)` with those of `P ⊗ B` and `W ⊗ B`. -/
theorem flatTensorTensorIso_comm :
    Published5.PDG.derivedTensorMap (contractRightHom P W B) ≫
        (derivedTensorIso (P.tensorMod W) B).hom ≫ (P.derivedTensorTensorIso W).hom =
      (Published5.PDG.flatTensorTensorIso (quasiIso_le_homotopyTensor_extendRight P)
          (extendRight W B)).hom ≫
        ((derivedTensorIso W B).hom ◫ (derivedTensorIso P B).hom) := by
  refine Localization.natTrans_ext (derivedQ B) (quasiIso B) fun V => ?_
  refine (cancel_mono (P.derivedTensor.map ((derivedTensorFac W B).hom.app V) ≫
    (derivedTensorFac P B).hom.app (W.homotopyTensor.obj V))).1 ?_
  have hL := comp_eq_of_squares
    (Published5.PDG.derivedTensorMap_app (contractRightHom P W B) V)
    (derivedTensorIso_hom_app (P.tensorMod W) B V) (derivedTensorTensorIso_hom_app P W V)
  have hR := comp_eq_of_natTrans (derivedTensorIso P B).hom (derivedTensorIso_hom_app W B V)
    (derivedTensorIso_hom_app P B (W.homotopyTensor.obj V))
    ((Published5.PDG.derivedTensorCounit (extendRight P B)).naturality
      ((homotopyTensorIso W B).hom.app V))
    (flatTensorTensorIso_hom_app (extendRight W B) (quasiIso_le_homotopyTensor_extendRight P) V)
  have h {M N K L : HomotopyCategory A} (f : M ⟶ N) (g : N ⟶ K) (l : K ⟶ L) :
      (derivedQ A).map (f ≫ g ≫ l) =
        (derivedQ A).map f ≫ (derivedQ A).map g ≫ (derivedQ A).map l := by
    rw [Functor.map_comp, Functor.map_comp]
  exact hL.trans ((congrArg (_ ≫ ·) ((h _ _ _).symm.trans ((congrArg (derivedQ A).map
    (homotopyTensorTensorIso_comm P W V.as)).trans (h _ _ _)))).trans hR.symm)

open Published5.PDG (barModuleHom derivedTensorMap) in
/-- The same with the bar resolution of `P ⊗ B`. -/
theorem derivedTensorTensorIso_comm :
    derivedTensorMap (tensorBimoduleMap (barModuleHom (extendRight P B)) (extendRight W B)) ≫
        derivedTensorMap (contractRightHom P W B) ≫
          (derivedTensorIso (P.tensorMod W) B).hom ≫ (P.derivedTensorTensorIso W).hom =
      (Published5.PDG.derivedTensorTensorIso (extendRight P B) (extendRight W B)).hom ≫
        ((derivedTensorIso W B).hom ◫ (derivedTensorIso P B).hom) := by
  rw [flatTensorTensorIso_comm, ← Category.assoc, flatTensorTensorIso_naturality _ _
    (Published5.PDG.quasiIso_le_homotopyTensor_barModule _)]
  rfl

end Links5
