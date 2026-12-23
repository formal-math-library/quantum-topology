import Canon.Lemmas.Subfactor.HilbertGraph.Model

/-!
# The bounded vectors of a fusion

If the identity of `Y` is a finite sum `∑ ξ ∘ η⋆` of bounded vectors, then the bounded vectors of
the fusion `Y ⊠ Z` are the algebraic tensor product of the bounded vectors of `Y` and of `Z`.

## Main results

* `VonNeumannAlgebra.Bimodule.Model.fusion`: the model of the fusion.
-/

universe u

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra.Bimodule.Model

open StandardForm Subfactor

variable {H K L : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}
  {A B C : Type u} [Ring A] [Ring B] [Ring C] [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C]
  {f : A →ₐ[ℂ] M.toStarSubalgebra} {g : B →ₐ[ℂ] N.toStarSubalgebra}
  {h : C →ₐ[ℂ] P.toStarSubalgebra} {S : StandardForm N} {T : StandardForm P}
  {V : ModuleCat.{u} (A ⊗[ℂ] Bᵐᵒᵖ)} {W : ModuleCat.{u} (B ⊗[ℂ] Cᵐᵒᵖ)}
  {Y : Bimodule M N} {Z : Bimodule N P}
  (m : Model f g S V Y) (n : Model g h T W Z) (F : RelativeTensorProduct S Y Z)

/-- The bounded vector of the fusion given by elements `v` and `w` of the algebraic bimodules. -/
def pair (v : V) (w : W) : T.boundedVectors F.toBimodule :=
  T.boundedVectorsComp (F.creation (m.vec v)) (F.creation_comp_right _) (n.vec w)

/-- The values of the bounded vector of a pair. -/
theorem pair_apply (v : V) (w : W) (x : T.space) :
    (pair m n F v w).1 x = F.tmul (m.vec v) ((n.vec w).1 x) := rfl

/-- The map from the algebraic tensor product to the bounded vectors of the fusion. -/
def ofTensor : bimodTensor V W →+ T.boundedVectors F.toBimodule :=
  bimodTensor.liftAddHom
    (AddMonoidHom.mk' (fun v => AddMonoidHom.mk' (pair m n F v) fun w w' => Subtype.ext <|
        ContinuousLinearMap.ext fun x => by
          show F.tmul (m.vec v) ((n.vec (w + w')).1 x) = _
          rw [map_add]
          exact F.tmul_add _ _ _)
      fun v v' => AddMonoidHom.ext fun w => Subtype.ext <| ContinuousLinearMap.ext fun x => by
        show F.tmul (m.vec (v + v')) ((n.vec w).1 x) = _
        rw [map_add]
        exact F.add_tmul _ _ _)
    (fun c v w => Subtype.ext <| ContinuousLinearMap.ext fun x => by
      show F.tmul (m.vec (c • v)) ((n.vec w).1 x) = F.tmul (m.vec v) ((n.vec (c • w)).1 x)
      rw [vec_base_smul, vec_base_smul, F.smul_tmul]
      exact (F.tmul_smul c _ _).symm)
    (fun v b w => Subtype.ext <| ContinuousLinearMap.ext fun x => by
      show F.tmul (m.vec (((1 : A) ⊗ₜ[ℂ] op b) • v)) ((n.vec w).1 x) =
        F.tmul (m.vec v) ((n.vec ((b ⊗ₜ[ℂ] (1 : Cᵐᵒᵖ)) • w)).1 x)
      rw [vec_left]
      exact F.tmul_balanced _ _ (g b) _ (m.vec_right b v))

/-- The map on pure tensors. -/
theorem ofTensor_tmul (v : V) (w : W) : ofTensor m n F (bimodTensor.tmul v w) = pair m n F v w :=
  bimodTensor.liftAddHom_tmul _ _ _ _ _

/-- If the identity of `Y` is `∑ ξ ∘ η⋆`, that of the fusion is the sum of the products of a
creation operator and the adjoint of one. -/
theorem sum_creation {κ : Type*} [Fintype κ] {ξ η : κ → S.boundedVectors Y}
    (h1 : ∑ k, (ξ k).1 ∘L ContinuousLinearMap.adjoint (η k).1 = 1) :
    ∑ k, F.creation (ξ k) ∘L ContinuousLinearMap.adjoint (F.creation (η k)) = 1 := by
  have hc : ∀ y, (1 : Y.space →L[ℂ] Y.space) ∘L (Y.right y).unop = (Y.right y).unop ∘L 1 := fun y =>
    (one_mul (Y.right y).unop).trans (mul_one _).symm
  rw [← F.mapFirst_sum_comp_adjoint ξ η 1 h1.symm hc]
  refine F.ext_tmul fun ζ v => ?_
  rw [F.mapFirst_tmul]
  rfl

/-- **The bounded vectors of the fusion** are the algebraic tensor product. -/
theorem ofTensor_bijective (hg : Function.Surjective g) : Function.Bijective (ofTensor m n F) := by
  obtain ⟨κ, _, ξ, η, h1⟩ := m.exists_frame
  let c (k : κ) : T.boundedVectors F.toBimodule →ₗ[ℂ] T.boundedVectors Z :=
    T.boundedVectorsComp (ContinuousLinearMap.adjoint (F.creation (η k)))
      (F.adjoint_creation_comp_right _)
  let ι : T.boundedVectors F.toBimodule → bimodTensor V W := fun ζ =>
    ∑ k, bimodTensor.tmul (m.vec.symm (ξ k)) (n.vec.symm (c k ζ))
  have hadd : ∀ ζ ζ', ι (ζ + ζ') = ι ζ + ι ζ' := fun ζ ζ' => by
    simp only [ι, map_add, bimodTensor.tmul_add, Finset.sum_add_distrib]
  refine Function.bijective_iff_has_inverse.2 ⟨ι, fun t => ?_, fun ζ => ?_⟩
  · induction t using bimodTensor.induction with
    | h v w =>
      choose b hb using fun k => hg (innerN (η k) (m.vec v))
      have hw : ∀ k, n.vec.symm (c k (pair m n F v w)) = (b k ⊗ₜ[ℂ] (1 : Cᵐᵒᵖ)) • w := fun k => by
        refine n.vec.injective (Subtype.ext ?_)
        rw [AddEquiv.apply_symm_apply, vec_left, hb, ← F.adjoint_creation_comp]
        rfl
      rw [ofTensor_tmul]
      simp only [ι, hw, ← bimodTensor.tmul_balanced]
      conv_rhs => rw [m.eq_sum_smul h1 hb]
      exact (map_sum (bimodTensor.tmulₗ V W |>.flip w) _ _).symm
    | hadd s t hs ht => rw [map_add, hadd, hs, ht]
  · simp only [ι, map_sum, ofTensor_tmul]
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    have hk : ∀ k, (pair m n F (m.vec.symm (ξ k)) (n.vec.symm (c k ζ))).1 =
        (F.creation (ξ k) ∘L ContinuousLinearMap.adjoint (F.creation (η k))) ∘L ζ.1 := fun k =>
      ContinuousLinearMap.ext fun x => by
        rw [pair_apply, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
        rfl
    rw [Finset.sum_congr rfl fun k _ => hk k, ← ContinuousLinearMap.finsetSum_comp,
      sum_creation F h1]
    exact ζ.1.id_comp

/-- **The model of a fusion** is the algebraic tensor product of the models. -/
def fusion (hg : Function.Surjective g) : Model f h T (bimodTensor V W) F.toBimodule where
  vec := AddEquiv.ofBijective (ofTensor m n F) (ofTensor_bijective m n F hg)
  vec_smul a c t := by
    show (ofTensor m n F ((a ⊗ₜ[ℂ] op c) • t)).1 =
      F.toBimodule.left (f a) ∘L (ofTensor m n F t).1 ∘L _
    induction t using bimodTensor.induction with
    | h v w =>
      rw [bimodTensor.smul_tmul, ofTensor_tmul, ofTensor_tmul]
      refine ContinuousLinearMap.ext fun x => ?_
      rw [pair_apply, vec_right]
      exact (F.left_tmul (f a) _ _ _ (m.vec_left a v)).symm
    | hadd s t hs ht =>
      rw [smul_add, map_add, map_add, Submodule.coe_add, hs, ht, Submodule.coe_add,
        ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  exists_frame := by
    obtain ⟨κ, _, ξ, η, h1⟩ := m.exists_frame
    obtain ⟨κ', _, ξ', η', h2⟩ := n.exists_frame
    refine ⟨κ × κ', inferInstance, fun k => T.boundedVectorsComp (F.creation (ξ k.1))
      (F.creation_comp_right _) (ξ' k.2), fun k => T.boundedVectorsComp (F.creation (η k.1))
      (F.creation_comp_right _) (η' k.2), ?_⟩
    rw [Fintype.sum_prod_type, ← sum_creation F h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [coe_boundedVectorsComp, ContinuousLinearMap.adjoint_comp]
    have hk : ∀ k', (F.creation (ξ k) ∘L (ξ' k').1) ∘L ContinuousLinearMap.adjoint (η' k').1 ∘L
        ContinuousLinearMap.adjoint (F.creation (η k)) = F.creation (ξ k) ∘L
          ((ξ' k').1 ∘L ContinuousLinearMap.adjoint (η' k').1) ∘L
            ContinuousLinearMap.adjoint (F.creation (η k)) := fun k' => rfl
    rw [Finset.sum_congr rfl fun k' _ => hk k', ← ContinuousLinearMap.comp_finsetSum,
      ← ContinuousLinearMap.finsetSum_comp, h2]
    rfl

end VonNeumannAlgebra.Bimodule.Model
