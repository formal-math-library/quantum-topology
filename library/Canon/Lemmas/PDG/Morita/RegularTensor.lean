import Canon.Lemmas.PDG.Morita.FreeK0
import Canon.Lemmas.PDG.Morita.TensorComm

/-!
# Tensoring the ground ring

The ground ring tensored with a complex is the complex
(`PDG.Ground.nonempty_regular_tensorFunctor_iso`), so the derived tensor functor of the ground
ring is isomorphic to the identity (`PDG.Ground.nonempty_derivedTensor_regular_iso`).
-/

noncomputable section

open CategoryTheory TensorProduct

namespace PDG.Ground

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {B : Alg k p δ}
  (hB : Function.Bijective (algebraMap k B.carrier))

include hB in
/-- The ground ring tensored with a complex is the complex, naturally. -/
theorem nonempty_regular_tensorFunctor_iso :
    Nonempty ((Mod.regular B).tensorFunctor (B := B) ≅ 𝟭 (Mod B)) := by
  let σ : (Mod.regular B).carrier ≃ₗ[k] k := scalars hB
  let e : ∀ V : Mod B, (Mod.regular B).carrier ⊗[k] V.carrier ≃ₗ[k] V.carrier := fun V =>
    (TensorProduct.congr σ (LinearEquiv.refl k V.carrier)).trans
      (TensorProduct.lid k V.carrier)
  have he : ∀ (V : Mod B) (b : (Mod.regular B).carrier) (v : V.carrier),
      e V (b ⊗ₜ[k] v) = σ b • v := fun V b v => by simp [e]
  have hone : σ (show B.carrier from 1) = 1 :=
    (LinearEquiv.symm_apply_eq _).2 (map_one (algebraMap k B.carrier)).symm
  have hsymm : ∀ (V : Mod B) (v : V.carrier), (e V).symm v = (show (Mod.regular B).carrier from (1 : B.carrier)) ⊗ₜ[k] v :=
    fun V v => (e V).symm_apply_eq.2 (by rw [he, hone, one_smul])
  let f : ∀ V : Mod B, (Mod.regular B).tensorMod V ⟶ V := fun V =>
    { toLinearMap := toLinear hB (M := ((Mod.regular B).tensorMod V).carrier) (N := V.carrier)
        (e V).toLinearMap
      map_mem := fun n x hx => by
        refine Submodule.tensorGrading_induction (p := fun x => e V x ∈ V.grading n)
          (by rw [map_zero]; exact zero_mem _) (fun i j hij b hb v hv => ?_)
          (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
          (fun c x hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hx
        rw [he V b v]
        rcases eq_or_ne i 0 with rfl | hi
        · rw [← hij, zero_add]
          exact Submodule.smul_mem _ _ hv
        · rw [show b = 0 from eq_zero_of_mem hB hi hb, map_zero, zero_smul]
          exact zero_mem _
      map_d := fun (x : (Mod.regular B).carrier ⊗[k] V.carrier) => by
        change e V ((TensorProduct.map (Mod.regular B).d (LinearMap.id : V.carrier →ₗ[k] V.carrier) +
          TensorProduct.map LinearMap.id V.d :
            Module.End k ((Mod.regular B).carrier ⊗[k] V.carrier)) x) = V.d (e V x)
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul b v =>
          change e V ((Mod.regular B).d b ⊗ₜ[k] v + b ⊗ₜ[k] V.d v) = _
          rw [show (Mod.regular B).d b = 0 from d_eq_zero hB b, TensorProduct.zero_tmul, zero_add, he, he, map_smul]
        | add x y hx hy => simp only [map_add, hx, hy] }
  refine ⟨NatIso.ofComponents (fun V =>
    { hom := f V
      inv :=
        { toLinearMap := toLinear hB (M := V.carrier)
            (N := ((Mod.regular B).tensorMod V).carrier) (e V).symm.toLinearMap
          map_mem := fun n v hv => ?_
          map_d := fun v => ?_ }
      hom_inv_id := Mod.hom_ext (e V).symm_apply_apply
      inv_hom_id := Mod.hom_ext (e V).apply_symm_apply }) fun {V W} g => Mod.hom_ext fun x => ?_⟩
  · change (e V).symm v ∈ Submodule.tensorGrading B.grading V.grading n
    rw [hsymm, ← zero_add n]
    exact Submodule.tmul_mem_tensorGrading B.isPDGAlgebra.graded.one_mem hv
  · refine (e V).symm_apply_eq.2 ?_
    exact (((f V).map_d _).trans (congrArg V.d ((e V).apply_symm_apply v))).symm
  · induction x using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul b v =>
      change e W (b ⊗ₜ[k] g.toLinearMap v) = g.toLinearMap (e V (b ⊗ₜ[k] v))
      rw [he, he]
      exact (LinearMap.map_smul_of_tower g.toLinearMap _ _).symm
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)

include hB in
/-- The derived tensor functor of the ground ring is the identity. -/
theorem nonempty_derivedTensor_regular_iso :
    Nonempty ((Mod.regular B).derivedTensor (B := B) ≅ 𝟭 (DerivedCategory B)) := by
  obtain ⟨l⟩ := nonempty_regular_tensorFunctor_iso hB
  let l₁ : (Mod.regular B).homotopyTensor (B := B) ≅ 𝟭 (HomotopyCategory B) :=
    CategoryTheory.Quotient.natIsoLift _ (Functor.isoWhiskerRight l (toHomotopy B))
  have : Localization.Lifting (derivedQ B) (quasiIso B) (derivedQ B) (𝟭 (DerivedCategory B)) :=
    ⟨Functor.rightUnitor _⟩
  exact ⟨Localization.liftNatIso (derivedQ B) (quasiIso B)
    ((Mod.regular B).homotopyTensor ⋙ derivedQ B) (derivedQ B) _ _
    (Functor.isoWhiskerRight l₁ (derivedQ B) ≪≫ Functor.leftUnitor _)⟩

end PDG.Ground
