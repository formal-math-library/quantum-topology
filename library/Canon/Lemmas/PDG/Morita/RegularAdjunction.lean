import Canon.Algebra.PDG.Restrict
import Canon.Lemmas.CategoryTheory.QuotientAdjunction
import Canon.Lemmas.PDG.Morita.DualAdjunction
import Canon.Lemmas.PDG.RestrictUnital
import Canon.Lemmas.PDG.Derived.Regular

/-!
# Tensoring with a p-DG algebra over its ground field

For a unital morphism from the ground field `B` to `A`, tensoring with `A` is left adjoint to
restriction, on modules (`PDG.AlgHom.moduleAdjunction`) and on derived categories
(`PDG.AlgHom.regularAdjunction`).
-/

noncomputable section

open CategoryTheory TensorProduct

namespace PDG.AlgHom

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}

variable (φ : AlgHom B A) [h1 : Fact (φ.toNonUnitalAlgHom 1 = 1)]
  (hB : Function.Bijective (algebraMap k B.carrier))

/-- The unit as an element of the regular module. -/
def regularOne : (Mod.regular A).carrier :=
  (1 : A.carrier)

omit [Fact p.Prime] [CharP k p] in
/-- It has degree zero. -/
theorem regularOne_mem : (regularOne : (Mod.regular A).carrier) ∈ (Mod.regular A).grading 0 :=
  A.isPDGAlgebra.graded.one_mem

omit [Fact p.Prime] [CharP k p] in
/-- Its differential is zero. -/
theorem d_regularOne : (Mod.regular A).d regularOne = 0 := by
  have h : A.d 1 = 0 := by simpa using A.isPDGAlgebra.leibniz 1 1
  exact h

omit [Fact p.Prime] [CharP k p] in
/-- It generates. -/
theorem smul_regularOne (a : (Mod.regular A).carrier) : (show A.carrier from a) • regularOne = a :=
  mul_one (show A.carrier from a)

/-- The transpose `v ↦ f (1 ⊗ v)`. -/
def curryHom {V : Mod B} {M : Mod A} (f : (Mod.regular A).tensorMod V ⟶ M) :
    V ⟶ M.twistedRestrict φ 0 (IsTwist.zero φ) :=
  let f' : (Mod.regular A).carrier ⊗[k] V.carrier →ₗ[A.carrier] M.carrier := f.toLinearMap
  { toLinearMap := Ground.toLinear hB (M := V.carrier)
      (N := (M.twistedRestrict φ 0 (IsTwist.zero φ)).carrier)
      ((f'.restrictScalars k).comp (TensorProduct.mk k (Mod.regular A).carrier V.carrier regularOne))
    map_mem := fun i v hv => by
      have h := f.map_mem (0 + i) _ (Submodule.tmul_mem_tensorGrading regularOne_mem hv)
      rw [zero_add] at h
      exact h
    map_d := fun v => by
      have h : f' ((TensorProduct.map (Mod.regular A).d LinearMap.id + TensorProduct.map LinearMap.id V.d :
          Module.End k ((Mod.regular A).carrier ⊗[k] V.carrier)) (regularOne ⊗ₜ[k] v)) = M.d (f' (regularOne ⊗ₜ[k] v)) :=
        f.map_d _
      rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, d_regularOne,
        TensorProduct.zero_tmul, zero_add] at h
      exact h.trans (LinearMap.congr_fun (Mod.twistD_zero M) (f' (regularOne ⊗ₜ[k] v))).symm }

/-- The map `a ⊗ v ↦ a • g v`. -/
def extendMap {V : Mod B} {M : Mod A} (g : V.carrier →ₗ[k] M.carrier) :
    (Mod.regular A).carrier ⊗[k] V.carrier →ₗ[A.carrier] M.carrier :=
  AlgebraTensorModule.lift
    { toFun := fun a => (show A.carrier from a) • g
      map_add' := fun a b => add_smul (show A.carrier from a) (show A.carrier from b) g
      map_smul' := fun a b => mul_smul a (show A.carrier from b) g }

omit [Fact p.Prime] [CharP k p] in
/-- Its values. -/
theorem extendMap_tmul {V : Mod B} {M : Mod A} (g : V.carrier →ₗ[k] M.carrier)
    (a : (Mod.regular A).carrier) (v : V.carrier) :
    extendMap g (a ⊗ₜ[k] v) = (show A.carrier from a) • g v :=
  rfl

/-- The morphism out of `A ⊗ V` with a given transpose. -/
def uncurryHom {V : Mod B} {M : Mod A} (ψ : V ⟶ M.twistedRestrict φ 0 (IsTwist.zero φ)) :
    (Mod.regular A).tensorMod V ⟶ M :=
  let g : V.carrier →ₗ[k] M.carrier := Mod.Hom.base ψ
  { toLinearMap := extendMap (V := V) (M := M) g
    map_mem := fun n t ht => by
      change extendMap g t ∈ M.grading n
      refine Submodule.tensorGrading_induction (p := fun t => extendMap g t ∈ M.grading n)
        (by simp) (fun i j hij a ha v hv => ?_)
        (fun s t hs ht => by rw [map_add]; exact add_mem hs ht)
        (fun c t ht => by rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ c ht) ht
      rw [extendMap_tmul, ← hij]
      exact M.smul_mem ha (ψ.map_mem j v hv)
    map_d := fun t => by
      change extendMap g ((TensorProduct.map (Mod.regular A).d LinearMap.id +
        TensorProduct.map LinearMap.id V.d : Module.End k ((Mod.regular A).carrier ⊗[k] V.carrier)) t) =
        M.d (extendMap g t)
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a v =>
        have hg : g (V.d v) = M.d (g v) :=
          (ψ.map_d v).trans (LinearMap.congr_fun (Mod.twistD_zero M) _)
        rw [LinearMap.add_apply, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
          LinearMap.id_apply, LinearMap.id_apply, extendMap_tmul, extendMap_tmul, extendMap_tmul,
          hg]
        exact (M.leibniz _ _).symm
      | add x y hx hy => simp only [map_add, hx, hy] }

/-- Morphisms out of `A ⊗ V` are morphisms into the restriction. -/
def homEquiv (V : Mod B) (M : Mod A) :
    ((Mod.regular A).tensorMod V ⟶ M) ≃ (V ⟶ M.twistedRestrict φ 0 (IsTwist.zero φ)) where
  toFun := curryHom φ hB
  invFun := uncurryHom φ
  left_inv f := Mod.Hom.ext <| LinearMap.ext fun t => by
    let f' : (Mod.regular A).carrier ⊗[k] V.carrier →ₗ[A.carrier] M.carrier := f.toLinearMap
    let g : V.carrier →ₗ[k] M.carrier := Mod.Hom.base (curryHom φ hB f)
    change extendMap g t = f' t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a v =>
      rw [extendMap_tmul]
      change (show A.carrier from a) • f' (regularOne ⊗ₜ[k] v) = _
      rw [← map_smul, TensorProduct.smul_tmul', smul_regularOne]
    | add x y hx hy => simp only [map_add, hx, hy]
  right_inv ψ := Mod.Hom.ext <| LinearMap.ext fun v => by
    let m : M.carrier := ψ.toLinearMap v
    exact one_smul A.carrier m

/-- Tensoring with `A` is left adjoint to restriction, on modules. -/
def moduleAdjunction :
    (Mod.regular A).tensorFunctor ⊣ twistedBimoduleTensor φ (IsTwist.zero φ) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv φ hB
      homEquiv_naturality_left_symm := fun f g => Mod.Hom.ext <| LinearMap.ext fun t => by
        induction t using TensorProduct.induction_on with
        | zero => exact (map_zero _).trans (map_zero _).symm
        | tmul x v => rfl
        | add x y hx hy =>
          exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
      homEquiv_naturality_right := fun _ _ => rfl }

/-- Tensoring with `A` is left adjoint to restriction, on derived categories. -/
def regularAdjunction :
    (Mod.regular A).derivedTensor (B := B) ⊣ restrictDerived φ :=
  let adj : (Mod.regular A).homotopyTensor (B := B) ⊣ restrictHomotopy φ :=
    ((moduleAdjunction φ hB).quotient (homotopic B) (homotopic A)
      (fun _ _ _ _ h => (functor_map_eq_iff _ _).2 ((Mod.regular A).homotopic_tensorFunctor h))
      (fun _ _ _ _ h => CategoryTheory.Quotient.sound _
        ((IsTwist.zero φ).isNullHomotopic φ h))).ofNatIsoRight (restrictHomotopyIso φ).symm
  letI : CatCommSq ((Mod.regular A).homotopyTensor (B := B)) (derivedQ B) (derivedQ A)
      (Mod.regular A).derivedTensor :=
    ⟨(Localization.fac ((Mod.regular A).homotopyTensor ⋙ derivedQ A)
      (Mod.regular A).homotopyTensor_inverts (derivedQ B)).symm⟩
  letI : CatCommSq (restrictHomotopy φ) (derivedQ A) (derivedQ B) (restrictDerived φ) :=
    ⟨(eqToIso (Localization.Construction.fac _ _)).symm⟩
  adj.localization (derivedQ B) (quasiIso B) (derivedQ A) (quasiIso A)
    (Mod.regular A).derivedTensor (restrictDerived φ)

end PDG.AlgHom

end
