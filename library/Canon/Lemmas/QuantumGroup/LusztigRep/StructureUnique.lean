/-
The action of the quantum group on a tensor product, and its action on a dual, are determined by
the coproduct and by the usual pairing.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.Grading
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.QuantumGroup.LusztigRepDual
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# What determines the tensor products and the duals of `Rep_q(G)`

* `QuantumGroup.LusztigRep.eq_tensorObj_ρ_iff`: the action of the quantum group on the tensor
  product of two objects of `Rep_q(G)` is the only one through which an element `x` of the
  integral form acts as `∑ u_i ⊗ v_i` whenever `Δ(x) = ∑ u_i ⊗ v_i`.
* `QuantumGroup.LusztigRep.exists_iso_tensorObj_iff`: an object is the tensor product of two
  others exactly when the quantum group acts on it through the coproduct and the degrees add.
* `QuantumGroup.FreeLusztigRep.exists_iso_rightDual_iff`: an identification of the module of `W`
  with the linear forms on `V` is an isomorphism of `W` with the dual of `V` exactly when the
  evaluation `w ⊗ v ↦ w(v)` is a morphism from `W ⊗ V` to the unit object.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

open RestrictedUq in
/-- The quantum group acts on the tensor product of two objects of `Rep_q(G)` through its
coproduct, and no other action does. -/
theorem LusztigRep.eq_tensorObj_ρ_iff (X Y : LusztigRep G k q)
    (σ : RestrictedUq G.latticeDatum k q →ₐ[k] Module.End k (X.V ⊗[k] Y.V)) :
    σ = (monoidalCategory.tensorObj X Y).ρ ↔
      ∀ (x : Uq.lusztigForm ℤ ℚ G.latticeDatum) (n : ℕ)
        (u v : Fin n → Uq.lusztigForm ℤ ℚ G.latticeDatum),
        Uq.comul (RatFunc ℚ) (genericParameter ℚ) G.latticeDatum x =
          ∑ i, (u i).1 ⊗ₜ[RatFunc ℚ] (v i).1 →
        σ (ofLusztigForm _ k q x) = ∑ i, TensorProduct.map (X.ρ (ofLusztigForm _ k q (u i)))
          (Y.ρ (ofLusztigForm _ k q (v i))) := by
  have hf (x : Uq.lusztigForm ℤ ℚ G.latticeDatum) (n : ℕ)
      (u v : Fin n → Uq.lusztigForm ℤ ℚ G.latticeDatum) (h : Uq.comul (RatFunc ℚ)
        (genericParameter ℚ) G.latticeDatum x = ∑ i, (u i).1 ⊗ₜ[RatFunc ℚ] (v i).1) :
      (monoidalCategory.tensorObj X Y).ρ (ofLusztigForm _ k q x) = ∑ i, TensorProduct.map
        (X.ρ (ofLusztigForm _ k q (u i))) (Y.ρ (ofLusztigForm _ k q (v i))) :=
    tensorRep_ofLusztigForm G.isFiniteType X.ρ Y.ρ Finset.univ u v x h
  refine ⟨?_, fun h => ?_⟩
  · rintro rfl
    exact hf
  · have key (x : Uq.lusztigForm ℤ ℚ G.latticeDatum) : σ (ofLusztigForm _ k q x) =
        (monoidalCategory.tensorObj X Y).ρ (ofLusztigForm _ k q x) := by
      have := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) G.latticeDatum
      obtain ⟨y, hy⟩ := Uq.comul_mem_range_tensorVal G.latticeDatum x
      obtain ⟨n, u, v, rfl⟩ := exists_sum_tmul_eq y
      have hx : Uq.comul (RatFunc ℚ) (genericParameter ℚ) G.latticeDatum x =
          ∑ i, (u i).1 ⊗ₜ[RatFunc ℚ] (v i).1 :=
        hy.symm.trans (map_sum (Uq.lusztigForm ℤ ℚ G.latticeDatum).tensorVal _ _)
      exact (h x n u v hx).trans (hf x n u v hx).symm
    exact algHom_ext _ _ _ (fun i n => key _) (fun i n => key _) fun μ => key _

/-- An injective morphism of `Rep_q(G)` reflects the degree. -/
theorem LusztigRep.mem_weight_of_injective {X Y : LusztigRep G k q} (g : X ⟶ Y)
    (hg : Function.Injective g.1) {x : Λ} {v : X.V} (h : g.1 v ∈ Y.weight x) : v ∈ X.weight x := by
  have hp : g.1 ∘ₗ X.proj x = Y.proj x ∘ₗ g.1 := X.linearMap_ext fun y w hw => by
    rcases eq_or_ne y x with rfl | hy
    · simp [X.proj_of_mem hw, Y.proj_of_mem (g.2.2 _ _ hw)]
    · simp [X.proj_of_mem_of_ne hw hy, Y.proj_of_mem_of_ne (g.2.2 _ _ hw) hy]
  have hv : X.proj x v = v := hg ((LinearMap.congr_fun hp v).trans (Y.proj_of_mem h))
  exact hv ▸ X.proj_mem x v

/-- An object `W` of `Rep_q(G)` whose module is identified with the linear forms on `V` is the
dual of `V` exactly when the evaluation of linear forms is a morphism from `W ⊗ V` to the unit. -/
theorem FreeLusztigRep.exists_iso_rightDual_iff (V W : FreeLusztigRep G k q)
    (e : W.obj.V ≃ₗ[k] Module.Dual k V.obj.V) :
    (∃ f : W ≅ (rightRigidCategory.rightDual V).rightDual, f.hom.hom.1 = e.toLinearMap) ↔
      ∃ ε : W ⊗ V ⟶ 𝟙_ (FreeLusztigRep G k q), ∀ w v, ε.hom.1 (w ⊗ₜ[k] v) = e w v := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.hom ▷ V ≫ ε_ V Vᘁ, fun w v => ?_⟩
    exact LinearMap.congr_fun (LinearMap.congr_fun hf w) v
  · rintro ⟨ε, hε⟩
    let g := tensorRightHomEquiv W V Vᘁ (𝟙_ _) ε ≫ (λ_ _).hom
    have key (t : k ⊗[k] Module.Dual k V.obj.V) (v : V.obj.V) :
        TensorProduct.rid k k (TensorProduct.map LinearMap.id (contractLeft k V.obj.V)
          (TensorProduct.assoc k k (Module.Dual k V.obj.V) V.obj.V (t ⊗ₜ[k] v))) =
        (TensorProduct.lid k (Module.Dual k V.obj.V) t : Module.Dual k V.obj.V) v := by
      induction t with
      | zero => simp
      | add x y hx hy => simp [TensorProduct.add_tmul, hx, hy]
      | tmul c f => simp [mul_comm]
    have hg : g.hom.1 = e.toLinearMap := by
      refine LinearMap.ext fun w => LinearMap.ext fun v => ?_
      have h := congrArg (fun a => a.hom.1 (w ⊗ₜ[k] v))
        ((tensorRightHomEquiv W V Vᘁ (𝟙_ _)).symm_apply_apply ε)
      exact (key _ v).symm.trans (h.trans (hε w v))
    have hi (x : Λ) (w : W.obj.V) (hw : e w ∈ (Vᘁ).obj.weight x) : w ∈ W.obj.weight x :=
      LusztigRep.mem_weight_of_injective g.hom (hg ▸ e.injective) (hg ▸ hw)
    exact ⟨ObjectProperty.isoMk _ (LusztigRep.isoOfLinearEquiv (Y := (Vᘁ).obj) e
      (hg ▸ g.hom.2.1) (fun x v hv => LinearMap.congr_fun hg v ▸ g.hom.2.2 x v hv)
      fun x w hw => hi x _ ((e.apply_symm_apply w).symm ▸ hw)), rfl⟩

/-- An object `Z` of `Rep_q(G)` whose module is identified with `X ⊗ Y` is the tensor product of
`X` and `Y` exactly when the quantum group acts on it through its coproduct and the degrees add. -/
theorem LusztigRep.exists_iso_tensorObj_iff (X Y Z : LusztigRep G k q)
    (e : Z.V ≃ₗ[k] X.V ⊗[k] Y.V) :
    (∃ f : Z ≅ LusztigRep.tensorObj X Y, f.hom.1 = e.toLinearMap) ↔
      (∀ (x : Uq.lusztigForm ℤ ℚ G.latticeDatum) (n : ℕ)
        (u v : Fin n → Uq.lusztigForm ℤ ℚ G.latticeDatum),
        Uq.comul (RatFunc ℚ) (genericParameter ℚ) G.latticeDatum x =
          ∑ i, (u i).1 ⊗ₜ[RatFunc ℚ] (v i).1 →
        ∀ z, e (Z.ρ (RestrictedUq.ofLusztigForm _ k q x) z) =
          ∑ i, TensorProduct.map (X.ρ (RestrictedUq.ofLusztigForm _ k q (u i)))
            (Y.ρ (RestrictedUq.ofLusztigForm _ k q (v i))) (e z)) ∧
      ∀ a b, ∀ v ∈ X.weight a, ∀ w ∈ Y.weight b, e.symm (v ⊗ₜ w) ∈ Z.weight (a + b) := by
  have hρ := eq_tensorObj_ρ_iff X Y ((e.conjAlgEquiv k).toAlgHom.comp Z.ρ)
  constructor
  · rintro ⟨f, hf⟩
    have hs (t : X.V ⊗[k] Y.V) : e.symm t = f.inv.1 t := e.symm_apply_eq.2 <| by
      rw [← LinearEquiv.coe_toLinearMap, ← hf]
      exact (LinearMap.congr_fun (congrArg Subtype.val f.inv_hom_id) t).symm
    refine ⟨fun x n u v h z => ?_, fun a b v hv w hw =>
      hs _ ▸ f.inv.2.2 _ _ (Submodule.tmul_mem_tensorGrading hv hw)⟩
    have := hρ.1 (AlgHom.ext fun a => LinearMap.ext fun t => ?_) x n u v h
    · simpa using LinearMap.congr_fun this (e z)
    · have h1 := LinearMap.congr_fun (f.hom.2.1 a) (e.symm t)
      rw [hf] at h1
      exact h1.trans (congrArg _ (e.apply_symm_apply t))
  · rintro ⟨h, hw⟩
    have h1 := hρ.2 fun x n u v hx => LinearMap.ext fun t => by
      simpa using h x n u v hx (e.symm t)
    have h2 (a) (z) : e (Z.ρ a z) = (LusztigRep.tensorObj X Y).ρ a (e z) :=
      (congrArg (fun y => e (Z.ρ a y)) (e.symm_apply_apply z)).symm.trans
        (LinearMap.congr_fun (AlgHom.congr_fun h1 a) (e z))
    have h3 (x) : (LusztigRep.tensorObj X Y).weight x ≤ (Z.weight x).comap e.symm.toLinearMap :=
      Submodule.span_le.2 (by rintro _ ⟨a, b, rfl, v, hv, w, hw', rfl⟩; exact hw a b v hv w hw')
    let g : LusztigRep.tensorObj X Y ⟶ Z := ⟨e.symm.toLinearMap, fun a => LinearMap.ext fun t =>
      e.injective ((e.apply_symm_apply _).trans <| ((h2 a _).trans
        (congrArg _ (e.apply_symm_apply t))).symm), h3⟩
    exact ⟨LusztigRep.isoOfLinearEquiv e (fun a => LinearMap.ext (h2 a))
      (fun x v hv => LusztigRep.mem_weight_of_injective g e.symm.injective
        ((e.symm_apply_apply v).symm ▸ hv)) h3, rfl⟩

end QuantumGroup
