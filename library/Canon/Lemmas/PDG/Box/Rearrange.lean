import Canon.Lemmas.PDG.Box.Cone
import Canon.Lemmas.PDG.Morita.TensorFunctor

/-!
# External products of tensor products

The external product of `P ⊗ V` and `Q ⊗ W` is `(P ⊠ Q) ⊗ (V ⊗ W)`
(`PDG.Mod.exists_boxTensor_iso`), by rearranging the four factors.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace PDG.Mod

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ}
  {A A' B B' : Alg k p δ}

omit [Fact p.Prime] [CharP k p] in
/-- Rearranging the four factors of a tensor product keeps the total degree. -/
theorem tensorTensorTensorComm_mem {P : Mod A} {Q : Mod A'} {V : Mod B} {W : Mod B'} {n : ℤ}
    {t : (P.carrier ⊗[k] V.carrier) ⊗[k] (Q.carrier ⊗[k] W.carrier)}
    (ht : t ∈ Submodule.tensorGrading (Submodule.tensorGrading P.grading V.grading)
      (Submodule.tensorGrading Q.grading W.grading) n) :
    TensorProduct.tensorTensorTensorComm k P.carrier V.carrier Q.carrier W.carrier t ∈
      Submodule.tensorGrading (Submodule.tensorGrading P.grading Q.grading)
        (Submodule.tensorGrading V.grading W.grading) n := by
  refine Submodule.tensorGrading_induction
    (p := fun t => TensorProduct.tensorTensorTensorComm k P.carrier V.carrier Q.carrier W.carrier
      t ∈ Submodule.tensorGrading (Submodule.tensorGrading P.grading Q.grading)
        (Submodule.tensorGrading V.grading W.grading) n)
    (by simp) (fun i j hij x hx y hy => ?_) (fun s t hs ht => by rw [map_add]; exact add_mem hs ht)
    (fun c t ht => by rw [map_smul]; exact Submodule.smul_mem _ c ht) ht
  refine Submodule.tensorGrading_induction
    (p := fun x => TensorProduct.tensorTensorTensorComm k P.carrier V.carrier Q.carrier W.carrier
      (x ⊗ₜ y) ∈ Submodule.tensorGrading (Submodule.tensorGrading P.grading Q.grading)
        (Submodule.tensorGrading V.grading W.grading) n)
    (by simp) (fun a b hab m hm v hv => ?_)
    (fun s t hs ht => by rw [TensorProduct.add_tmul, map_add]; exact add_mem hs ht)
    (fun c t ht => by
      rw [← TensorProduct.smul_tmul', map_smul]; exact Submodule.smul_mem _ c ht) hx
  refine Submodule.tensorGrading_induction
    (p := fun y => TensorProduct.tensorTensorTensorComm k P.carrier V.carrier Q.carrier W.carrier
      ((m ⊗ₜ v) ⊗ₜ y) ∈ Submodule.tensorGrading (Submodule.tensorGrading P.grading Q.grading)
        (Submodule.tensorGrading V.grading W.grading) n)
    (by simp) (fun c d hcd q hq w hw => ?_)
    (fun s t hs ht => by rw [TensorProduct.tmul_add, map_add]; exact add_mem hs ht)
    (fun c t ht => by rw [TensorProduct.tmul_smul, map_smul]; exact Submodule.smul_mem _ c ht) hy
  rw [TensorProduct.tensorTensorTensorComm_tmul, ← hij, ← hab, ← hcd, add_add_add_comm]
  exact Submodule.tmul_mem_tensorGrading (Submodule.tmul_mem_tensorGrading hm hq)
    (Submodule.tmul_mem_tensorGrading hv hw)

/-- The external product of tensor products is the tensor product of the external product, by
rearranging the factors. -/
theorem exists_boxTensor_iso (P : Mod A) (Q : Mod A') (V : Mod B) (W : Mod B') :
    ∃ φ : box (P.tensorMod V) (Q.tensorMod W) ≅ (box P Q).tensorMod (V.tensorMod W),
      ∀ t : (P.carrier ⊗[k] V.carrier) ⊗[k] (Q.carrier ⊗[k] W.carrier),
        φ.hom.toLinearMap t =
          TensorProduct.tensorTensorTensorComm k P.carrier V.carrier Q.carrier W.carrier t := by
  let e := TensorProduct.tensorTensorTensorComm k P.carrier V.carrier Q.carrier W.carrier
  have hsmul : ∀ (x : A.carrier ⊗[k] A'.carrier)
      (t : (P.carrier ⊗[k] V.carrier) ⊗[k] (Q.carrier ⊗[k] W.carrier)),
      e (boxAction (P.tensorMod V) (Q.tensorMod W) x t) =
        (boxAction P Q x).rTensor (V.carrier ⊗[k] W.carrier) (e t) := by
    intro x t
    induction x using TensorProduct.induction_on with
    | zero =>
      refine ((congrArg e (LinearMap.congr_fun (map_zero
        (boxAction (P.tensorMod V) (Q.tensorMod W))) t)).trans (map_zero e)).trans ?_
      rw [map_zero, LinearMap.rTensor_zero, LinearMap.zero_apply]
    | add x y hx hy =>
      refine ((congrArg e (LinearMap.congr_fun (map_add
        (boxAction (P.tensorMod V) (Q.tensorMod W)) x y) t)).trans (map_add e _ _)).trans ?_
      rw [map_add, LinearMap.rTensor_add, LinearMap.add_apply]
      exact congrArg₂ (· + ·) hx hy
    | tmul a b =>
      exact LinearMap.congr_fun
        (f := e.toLinearMap.comp (boxAction (P.tensorMod V) (Q.tensorMod W) (a ⊗ₜ b)))
        (g := ((boxAction P Q (a ⊗ₜ b)).rTensor (V.carrier ⊗[k] W.carrier)).comp e.toLinearMap)
        (TensorProduct.ext_fourfold' fun m v q w => rfl) t
  let f : box (P.tensorMod V) (Q.tensorMod W) ⟶ (box P Q).tensorMod (V.tensorMod W) :=
    { toLinearMap :=
        { toFun := e
          map_add' := map_add e
          map_smul' := fun x t => by
            refine (hsmul x t).trans ?_
            change (boxAction P Q x).rTensor (V.carrier ⊗[k] W.carrier) (e t) =
              @HSMul.hSMul _ ((box P Q).carrier ⊗[k] (V.carrier ⊗[k] W.carrier)) _ instHSMul x (e t)
            let g : Module.End k ((box P Q).carrier ⊗[k] (V.carrier ⊗[k] W.carrier)) :=
              DistribSMul.toLinearMap k _ (x : (Alg.tensor A A').carrier)
            have hg : (boxAction P Q x).rTensor (V.carrier ⊗[k] W.carrier) = g :=
              TensorProduct.ext' fun m v => rfl
            exact LinearMap.congr_fun hg (e t) }
      map_mem := fun n t ht => tensorTensorTensorComm_mem ht
      map_d := fun t => by
        refine LinearMap.congr_fun (f := e.toLinearMap.comp (TensorProduct.map
            (TensorProduct.map P.d LinearMap.id + TensorProduct.map LinearMap.id V.d) LinearMap.id +
          TensorProduct.map LinearMap.id
            (TensorProduct.map Q.d LinearMap.id + TensorProduct.map LinearMap.id W.d)))
          (g := (TensorProduct.map
            (TensorProduct.map P.d LinearMap.id + TensorProduct.map LinearMap.id Q.d) LinearMap.id +
          TensorProduct.map LinearMap.id
            (TensorProduct.map V.d LinearMap.id + TensorProduct.map LinearMap.id W.d)).comp
              e.toLinearMap) (TensorProduct.ext_fourfold' fun m v q w => ?_) t
        simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
          LinearMap.id_apply, LinearEquiv.coe_coe, e, TensorProduct.tensorTensorTensorComm_tmul,
          TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
        abel }
  have := isIso_of_bijective f e.bijective
  exact ⟨asIso f, fun _ => rfl⟩

end PDG.Mod
