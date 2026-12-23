/-
The locally finite part of a ribbon Hopf algebra is covered by modules of the class.
-/
import Canon.Lemmas.Hopf.FDRepSemisimple
import Canon.Lemmas.Hopf.RepCoevaluation
import Canon.QuantumGroup.QuantumDModule.LocallyFinitePart
import Canon.QuantumGroup.QuantumDModule.RibbonCompletion

/-!
# The locally finite part and the modules of the class

Let the modules of the class of a ribbon completion separate the elements of `U`.  Then one of them
separates the elements of a given finite-dimensional subspace (`HasEnoughModules.exists_injOn`), and
every element of the locally finite part `U'` lies in the image of a module of the class
(`HasEnoughModules.exists_image_locallyFinitePart`).
-/

open TensorProduct Coalgebra

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}

/-- One module of the class separates the elements of a finite-dimensional subspace. -/
theorem HasEnoughModules.exists_injOn (h : 𝓡.HasEnoughModules) (N : Submodule k U)
    [FiniteDimensional k N] : ∃ Z, 𝓡.category Z ∧ ∀ x ∈ N, Z.ρ x = 0 → x = 0 := by
  let K : {W // 𝓡.category W} → Submodule k U := fun W => N ⊓ LinearMap.ker W.1.ρ.toLinearMap
  have : Nonempty {W // 𝓡.category W} := ⟨⟨_, 𝓡.trivial_mem⟩⟩
  let Z := Function.argmin fun W => Module.finrank k (K W)
  refine ⟨Z.1, Z.2, fun x hx h0 => by_contra fun hne => ?_⟩
  obtain ⟨W, hW, hW0⟩ : ∃ W, 𝓡.category W ∧ W.ρ x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (h x hc)
  let Z' : {W // 𝓡.category W} := ⟨_, 𝓡.prod_mem Z.1 W Z.2 hW⟩
  have hlt : K Z' < K Z := by
    refine lt_of_le_of_ne (fun y hy => ⟨hy.1, ?_⟩) fun he => hW0 ?_
    · exact LinearMap.ext fun z => congrArg Prod.fst (LinearMap.congr_fun hy.2 (z, (0 : W.V)))
    · have hx' : x ∈ K Z' := he ▸ ⟨hx, h0⟩
      exact LinearMap.ext fun w => congrArg Prod.snd (LinearMap.congr_fun hx'.2 ((0 : Z.1.V), w))
  have := Submodule.finiteDimensional_inf_left N (LinearMap.ker Z.1.ρ.toLinearMap)
  exact Function.not_lt_argmin (fun W => Module.finrank k (K W)) Z'
    (Submodule.finrank_lt_finrank_of_lt hlt)

/-- **Every element of `U'` lies in the image of a module of the class.** -/
theorem HasEnoughModules.exists_image_locallyFinitePart (h : 𝓡.HasEnoughModules)
    (y : (locallyFinitePart k U).1) :
    ∃ (W : FDRep k U) (f : W.V →ₗ[k] (locallyFinitePart k U).1), 𝓡.category W ∧
      IsRepHom W.ρ (locallyFinitePart k U).2.2.act f ∧ y ∈ LinearMap.range f := by
  obtain ⟨N, hN, hy, hs⟩ := y.2
  obtain ⟨Z, hZ, hinj⟩ := h.exists_injOn N
  let j : N →ₗ[k] (Z.tensor Z.dual).V := LinearMap.applyₗ (coevaluation k Z.V 1) ∘ₗ
    LinearMap.rTensorHom (Module.Dual k Z.V) ∘ₗ Z.ρ.toLinearMap ∘ₗ N.subtype
  have hT : ∀ n, LinearMap.tensorDualToEnd k Z.V (j n) = Z.ρ n := fun n => by
    have e := LinearMap.tensorDualToEnd_map (Z.ρ (n : U)) LinearMap.id (coevaluation k Z.V 1)
    rw [LinearMap.tensorDualToEnd_coevaluation] at e
    exact e
  have hj : Function.Injective j := (injective_iff_map_eq_zero j).2 fun n hn =>
    Subtype.ext (hinj n n.2 (by rw [← hT, hn, map_zero]))
  have hρ : ∀ x (n : N), (Z.tensor Z.dual).ρ x (j n) =
      j ⟨HopfAlgebra.adjointAction (k := k) x (n : U), hs x n n.2⟩ := fun x n =>
    LinearMap.tensorDualToEnd_injective (by
      rw [hT]
      have e : ∀ t : U ⊗[k] U, LinearMap.tensorDualToEnd k Z.V
          (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
            (Algebra.TensorProduct.map Z.ρ Z.dual.ρ t) (j n)) = Z.ρ (LinearMap.mul' k U
              (TensorProduct.map (LinearMap.mulRight k (n : U)) (HopfAlgebra.antipode k) t)) :=
        fun t => by
          induction t using TensorProduct.induction_on with
          | zero => simp
          | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
          | tmul a b =>
            refine (LinearMap.tensorDualToEnd_map (Z.ρ a) (Z.ρ (HopfAlgebra.antipode k b))
              (j n)).trans ?_
            rw [hT]
            simp [Module.End.mul_eq_comp, LinearMap.comp_assoc]
      refine (e (comul x)).trans (congrArg Z.ρ ?_)
      exact (HopfAlgebra.adjointAction_eq_hopfAdjoint x (n : U)).symm)
  let e := LinearEquiv.ofInjective j hj
  have hst : (Z.tensor Z.dual).IsStable (LinearMap.range j) := by
    rintro x _ ⟨n, rfl⟩
    exact ⟨_, (hρ x n).symm⟩
  let i : N →ₗ[k] (locallyFinitePart k U).1 :=
    { toFun := fun n => ⟨n, N, hN, n.2, hs⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨(Z.tensor Z.dual).sub _ hst, i ∘ₗ e.symm.toLinearMap,
    𝓡.sub_mem _ _ (LinearMap.range j).subtype (fun _ => rfl) (Submodule.injective_subtype _)
      (𝓡.tensor_mem _ _ hZ (𝓡.dual_mem _ hZ)), fun x => LinearMap.ext fun p => ?_,
    ⟨e ⟨y, hy⟩, congrArg i (e.symm_apply_apply ⟨y, hy⟩)⟩⟩
  obtain ⟨n, rfl⟩ := e.surjective p
  have h₁ : ((Z.tensor Z.dual).sub _ hst).ρ x (e n) =
      e ⟨HopfAlgebra.adjointAction (k := k) x (n : U), hs x n n.2⟩ := Subtype.ext (hρ x n)
  exact (congrArg (i ∘ₗ e.symm.toLinearMap) h₁).trans ((congrArg i (e.symm_apply_apply _)).trans
    (congrArg (fun n => (locallyFinitePart k U).2.2.act x (i n)) (e.symm_apply_apply n).symm))

end Hopf.RibbonCompletion
