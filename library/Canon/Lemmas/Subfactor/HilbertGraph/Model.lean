import Canon.Lemmas.Subfactor.TopBimodule
import Canon.Lemmas.VonNeumann.ConnesFusion.Coherence

/-!
# The bounded vectors of a bimodule as an algebraic bimodule

Let `Y` be an `M`-`N`-bimodule of von Neumann algebras whose identity is a finite sum `∑ ξ ∘ η⋆` of
bounded vectors. Then `Y` is determined by the algebraic bimodule of its bounded vectors: the
bounded maps of bimodules `Y ⟶ Y'` are the maps of the algebraic bimodules.

## Main definitions

* `VonNeumannAlgebra.Bimodule.homs X Y`: the bounded maps of bimodules from `X` to `Y`.
* `VonNeumannAlgebra.Bimodule.Model`: an algebraic bimodule with an isomorphism to the bounded
  vectors of `Y`.

## Main results

* `VonNeumannAlgebra.Bimodule.Model.homEquiv`: the maps of the algebraic bimodules are the bounded
  maps of bimodules.
-/

universe u

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra.Bimodule

open StandardForm Subfactor

variable {H K : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

/-- The bounded maps from `X` to `Y` that commute with both actions. -/
def homs (X Y : Bimodule M N) : Submodule ℂ (X.space →L[ℂ] Y.space) where
  carrier := {T | (∀ x, T ∘L X.left x = Y.left x ∘L T) ∧
    ∀ y, T ∘L (X.right y).unop = (Y.right y).unop ∘L T}
  add_mem' {S T} hS hT := ⟨fun x => by
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hS.1, hT.1], fun y => by
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hS.2, hT.2]⟩
  zero_mem' := ⟨fun x => by rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero],
    fun y => by rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]⟩
  smul_mem' c T hT := ⟨fun x => by
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hT.1], fun y => by
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hT.2]⟩

variable {A B : Type u} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
  (f : A →ₐ[ℂ] M.toStarSubalgebra) (g : B →ₐ[ℂ] N.toStarSubalgebra) (S : StandardForm N)

/-- The algebraic bimodule `V` over `A` and `B` is that of the bounded vectors of `Y`, on which `A`
and `B` act through `f : A → M` and `g : B → N`, and the identity of `Y` is a finite sum `∑ ξ ∘ η⋆`
of bounded vectors. -/
structure Model (V : ModuleCat.{u} (A ⊗[ℂ] Bᵐᵒᵖ)) (Y : Bimodule M N) where
  /-- The bounded vector of an element. -/
  vec : V ≃+ S.boundedVectors Y
  vec_smul : ∀ (a : A) (b : B) (v : V),
    (vec ((a ⊗ₜ[ℂ] op b) • v)).1 = Y.left (f a) ∘L (vec v).1 ∘L S.rep (g b)
  exists_frame : ∃ (κ : Type) (_ : Fintype κ) (ξ η : κ → S.boundedVectors Y),
    ∑ k, (ξ k).1 ∘L ContinuousLinearMap.adjoint (η k).1 = 1

namespace Model

variable {f g S} {V V' : ModuleCat.{u} (A ⊗[ℂ] Bᵐᵒᵖ)} {Y Y' : Bimodule M N}

/-- The left action of `A`. -/
theorem vec_left (m : Model f g S V Y) (a : A) (v : V) :
    (m.vec ((a ⊗ₜ[ℂ] (1 : Bᵐᵒᵖ)) • v)).1 = Y.left (f a) ∘L (m.vec v).1 := by
  have h := m.vec_smul a 1 v
  rw [map_one, map_one] at h
  exact h

/-- The right action of `B`. -/
theorem vec_right (m : Model f g S V Y) (b : B) (v : V) :
    (m.vec (((1 : A) ⊗ₜ[ℂ] op b) • v)).1 = (m.vec v).1 ∘L S.rep (g b) := by
  have h := m.vec_smul 1 b v
  rw [map_one, map_one] at h
  exact h

/-- The identification with the bounded vectors is linear over the complex numbers. -/
theorem vec_base_smul (m : Model f g S V Y) (c : ℂ) (v : V) : m.vec (c • v) = c • m.vec v := by
  refine Subtype.ext ?_
  rw [bimodTensor.base_smul_def, Algebra.TensorProduct.algebraMap_apply, vec_left,
    AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_one]
  exact ContinuousLinearMap.ext fun w => rfl

/-- An operator on a bimodule with a frame is determined by its composites with bounded vectors. -/
theorem ext_vec (m : Model f g S V Y) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F G : Y.space →L[ℂ] E} (h : ∀ v, F ∘L (m.vec v).1 = G ∘L (m.vec v).1) : F = G := by
  obtain ⟨κ, _, ξ, η, h1⟩ := m.exists_frame
  have key : ∀ F : Y.space →L[ℂ] E,
      F = ∑ k, (F ∘L (ξ k).1) ∘L ContinuousLinearMap.adjoint (η k).1 := fun F => by
    conv_lhs => rw [← F.comp_id, ← ContinuousLinearMap.one_def, ← h1,
      ContinuousLinearMap.comp_finsetSum]
    rfl
  rw [key F, key G]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨v, hv⟩ := m.vec.surjective (ξ k)
  rw [← hv, h]

variable (m : Model f g S V Y) (m' : Model f g S V' Y')

/-- A bounded map of bimodules acts on the bounded vectors. -/
def onVec (F : homs Y Y') : V ⟶ V' :=
  bimodTensor.homOfPure
    ((m'.vec.symm.toAddMonoidHom.comp (S.boundedVectorsComp F.1 F.2.2).toAddMonoidHom).comp
      m.vec.toAddMonoidHom) fun a b v => m'.vec.injective <| Subtype.ext <| by
    obtain ⟨b, rfl⟩ := op_surjective b
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, LinearMap.toAddMonoidHom_coe,
      AddEquiv.apply_symm_apply, m'.vec_smul, coe_boundedVectorsComp, m.vec_smul]
    rw [← ContinuousLinearMap.comp_assoc, F.2.1 (f a)]
    rfl

/-- The action on the bounded vectors is composition. -/
theorem vec_onVec (F : homs Y Y') (v : V) :
    (m'.vec ((onVec m m' F).hom v)).1 = F.1 ∘L (m.vec v).1 :=
  congrArg Subtype.val (m'.vec.apply_symm_apply (S.boundedVectorsComp F.1 F.2.2 (m.vec v)))

/-- **Expansion.** If the identity of `Y` is `∑ ξ ∘ η⋆`, an element is the sum of the elements of
the vectors `ξ` times its coordinates `⟨η, v⟩`. -/
theorem eq_sum_smul {κ : Type*} [Fintype κ] {ξ η : κ → S.boundedVectors Y}
    (h1 : ∑ k, (ξ k).1 ∘L ContinuousLinearMap.adjoint (η k).1 = 1) {v : V} {b : κ → B}
    (hb : ∀ k, g (b k) = innerN (η k) (m.vec v)) :
    v = ∑ k, ((1 : A) ⊗ₜ[ℂ] op (b k)) • m.vec.symm (ξ k) := by
  refine m.vec.injective (Subtype.ext ?_)
  rw [map_sum, AddSubmonoidClass.coe_finsetSum]
  simp only [vec_right, AddEquiv.apply_symm_apply, hb, rep_innerN]
  conv_lhs => rw [← (m.vec v).1.id_comp, ← ContinuousLinearMap.one_def, ← h1,
    ContinuousLinearMap.finsetSum_comp]
  rfl

/-- A map of the algebraic bimodules is composition with an operator. -/
theorem exists_comp_vec_eq (hg : Function.Surjective g) (φ : V ⟶ V') :
    ∃ F : Y.space →L[ℂ] Y'.space, ∀ v, F ∘L (m.vec v).1 = (m'.vec (φ.hom v)).1 := by
  obtain ⟨κ, _, ξ, η, h1⟩ := m.exists_frame
  refine ⟨∑ k, (m'.vec (φ.hom (m.vec.symm (ξ k)))).1 ∘L ContinuousLinearMap.adjoint (η k).1,
    fun v => ?_⟩
  choose b hb using fun k => hg (innerN (η k) (m.vec v))
  conv_rhs => rw [m.eq_sum_smul h1 hb]
  rw [map_sum, map_sum, AddSubmonoidClass.coe_finsetSum, ContinuousLinearMap.finsetSum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, vec_right, ContinuousLinearMap.comp_assoc, hb, rep_innerN]

/-- **The maps of the algebraic bimodules are the bounded maps of bimodules.** -/
def homEquiv (hf : Function.Surjective f) (hg : Function.Surjective g) :
    homs Y Y' ≃ₗ[ℂ] (V ⟶ V') :=
  LinearEquiv.ofBijective
    { toFun := onVec m m'
      map_add' := fun F G => ModuleCat.hom_ext <| LinearMap.ext fun v => m'.vec.injective <| by
        rw [ModuleCat.hom_add, LinearMap.add_apply, map_add]
        refine Subtype.ext ?_
        rw [AddMemClass.coe_add, vec_onVec, vec_onVec, vec_onVec]
        rfl
      map_smul' := fun c F => ModuleCat.hom_ext <| LinearMap.ext fun v => m'.vec.injective <| by
        show _ = m'.vec (c • (onVec m m' F).hom v)
        refine Subtype.ext ?_
        rw [vec_base_smul, SetLike.val_smul, vec_onVec, vec_onVec]
        rfl }
    ⟨fun F G h => Subtype.ext <| m.ext_vec fun v => by
      rw [← vec_onVec m m', ← vec_onVec m m']
      exact congrArg (fun φ : V ⟶ V' => (m'.vec (φ.hom v)).1) h, fun φ => by
      obtain ⟨F, hF⟩ := exists_comp_vec_eq m m' hg φ
      refine ⟨⟨F, fun x => m.ext_vec fun v => ?_, fun y => m.ext_vec fun v => ?_⟩,
        ModuleCat.hom_ext <| LinearMap.ext fun v => m'.vec.injective <| Subtype.ext <|
          (vec_onVec m m' _ v).trans (hF v)⟩
      · obtain ⟨a, rfl⟩ := hf x
        rw [ContinuousLinearMap.comp_assoc, ← m.vec_left, hF, map_smul, m'.vec_left, ← hF,
          ContinuousLinearMap.comp_assoc]
      · rw [ContinuousLinearMap.comp_assoc, ← mem_boundedVectors.1 (m.vec v).2 y,
          ← ContinuousLinearMap.comp_assoc, hF, mem_boundedVectors.1 (m'.vec (φ.hom v)).2 y, ← hF,
          ContinuousLinearMap.comp_assoc]⟩

variable {m m'} in
/-- The equivalence is composition with bounded vectors. -/
theorem vec_homEquiv {hf : Function.Surjective f} {hg : Function.Surjective g} (F : homs Y Y')
    (v : V) : (m'.vec ((homEquiv m m' hf hg F).hom v)).1 = F.1 ∘L (m.vec v).1 :=
  vec_onVec m m' F v

/-- A splitting of an idempotent of `Y` and one of the map that it induces on the algebraic bimodule
give an algebraic bimodule of the summand. -/
def ofRetract {V₀ : ModuleCat.{u} (A ⊗[ℂ] Bᵐᵒᵖ)} {Y₀ : Bimodule M N} (i : Y₀ ⟶ Y) (r : Y ⟶ Y₀)
    (hir : i ≫ r = 𝟙 Y₀) (j : V₀ ⟶ V) (p : V ⟶ V₀) (hjp : j ≫ p = 𝟙 V₀)
    (h : ∀ v, (m.vec (j.hom (p.hom v))).1 = (r ≫ i).toCLM ∘L (m.vec v).1) :
    Model f g S V₀ Y₀ where
  vec :=
    { toFun := fun v => S.boundedVectorsComp r.toCLM r.comp_right (m.vec (j.hom v))
      invFun := fun ξ => p.hom (m.vec.symm (S.boundedVectorsComp i.toCLM i.comp_right ξ))
      left_inv := fun v => by
        have hv : p.hom (j.hom v) = v := congrArg (fun φ : V₀ ⟶ V₀ => φ.hom v) hjp
        have h1 : S.boundedVectorsComp i.toCLM i.comp_right
            (S.boundedVectorsComp r.toCLM r.comp_right (m.vec (j.hom v))) = m.vec (j.hom v) :=
          Subtype.ext ((h (j.hom v)).symm.trans (by rw [hv]))
        show p.hom (m.vec.symm _) = v
        rw [h1, AddEquiv.symm_apply_apply, hv]
      right_inv := fun ξ => Subtype.ext <| by
        have hri : r.toCLM ∘L i.toCLM = 1 := congrArg Bimodule.Hom.toCLM hir
        show r.toCLM ∘L (m.vec (j.hom (p.hom (m.vec.symm _)))).1 = ξ.1
        rw [h, AddEquiv.apply_symm_apply]
        show r.toCLM ∘L (i.toCLM ∘L r.toCLM) ∘L i.toCLM ∘L ξ.1 = ξ.1
        rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc r.toCLM i.toCLM ξ.1,
          hri, ← ContinuousLinearMap.comp_assoc, hri]
        rfl
      map_add' := fun v w => by rw [map_add, map_add, map_add] }
  vec_smul a b v := by
    show r.toCLM ∘L (m.vec (j.hom _)).1 = _ ∘L (r.toCLM ∘L (m.vec (j.hom v)).1) ∘L _
    rw [map_smul, m.vec_smul, ← ContinuousLinearMap.comp_assoc, r.comp_left]
    rfl
  exists_frame := by
    obtain ⟨κ, _, ξ, η, h1⟩ := m.exists_frame
    refine ⟨κ, inferInstance, fun k => S.boundedVectorsComp r.toCLM r.comp_right (ξ k), fun k =>
      S.boundedVectorsComp i.adjoint.toCLM i.adjoint.comp_right (η k), ?_⟩
    have hk : ∀ k, (r.toCLM ∘L (ξ k).1) ∘L
        ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint i.toCLM ∘L (η k).1) =
          r.toCLM ∘L ((ξ k).1 ∘L ContinuousLinearMap.adjoint (η k).1) ∘L i.toCLM := fun k => by
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
      rfl
    refine (Finset.sum_congr rfl fun k _ => hk k).trans ?_
    rw [← ContinuousLinearMap.comp_finsetSum, ← ContinuousLinearMap.finsetSum_comp, h1]
    exact congrArg Bimodule.Hom.toCLM hir

end Model

end VonNeumannAlgebra.Bimodule
