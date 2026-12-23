import Canon.Hopf.Representation
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic

/-!
# Derivations from exact sequences of representations

Let `F → V' → V → F` be an exact sequence of representations on whose ends the algebra acts through
the counit, with a cocycle that measures how far a linear section is from being equivariant.
Operators on the tensor products with a representation `W` that commute with the action and with the
sequence then give derivations with values in the operators on `W`.

## Main results

* `StatementNotions.AzumayaFibre.exists_derivation`: the derivations.
-/

open TensorProduct LinearMap

noncomputable section

namespace StatementNotions.AzumayaFibre

variable {k U H W F V V' : Type*} [Field k] [Ring U] [Algebra k U] [Ring H] [HopfAlgebra k H]
  [AddCommGroup W] [Module k W] [AddCommGroup F] [Module k F] [AddCommGroup V] [Module k V]
  [AddCommGroup V'] [Module k V']

/-- The action on a tensor product, through a map that respects the coproducts. -/
theorem tensorRep_map (Δ : U →ₐ[k] U ⊗[k] U) (p : U →ₐ[k] H)
    (hp : ∀ y, Coalgebra.comul (R := k) (p y) = Algebra.TensorProduct.map p p (Δ y))
    (φ : H →ₐ[k] Module.End k W) (ρ : H →ₐ[k] Module.End k V) (y : U) :
    Hopf.tensorRep ρ φ (p y) =
      map₂ (ρ.comp p).toLinearMap (φ.comp p).toLinearMap (Δ y) := by
  rw [Hopf.tensorRep, AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, hp]
  induction Δ y using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [map_add, hx, hz]
  | tmul x z => rfl

/-- The action on a tensor product whose first factor is trivial. -/
theorem map₂_counit (Δ : U →ₐ[k] U ⊗[k] U) (ε : U →ₐ[k] k)
    (hΔ : ∀ y, Algebra.TensorProduct.map ε (AlgHom.id k U) (Δ y) = 1 ⊗ₜ y)
    (ψ : U →ₗ[k] Module.End k W) (y : U) :
    map₂ (ε.toLinearMap.smulRight (LinearMap.id : F →ₗ[k] F)) ψ (Δ y) = (ψ y).lTensor F := by
  have h (t : U ⊗[k] U) : map₂ (ε.toLinearMap.smulRight (LinearMap.id : F →ₗ[k] F)) ψ t =
      (ψ (TensorProduct.lid k U (Algebra.TensorProduct.map ε (AlgHom.id k U) t))).lTensor F := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz => simp only [map_add, hx, hz, lTensor_add]
    | tmul x z =>
      refine TensorProduct.ext' fun v w => ?_
      simp [smul_tmul']
  rw [h, hΔ, TensorProduct.lid_tmul, one_smul]

/-- **Derivations from an exact sequence**: an exact sequence `F → V' → V → F` with a cocycle gives
derivations, from operators that commute with the action. -/
theorem exists_derivation (Δ : U →ₐ[k] U ⊗[k] U) (ε : U →ₐ[k] k)
    (hΔ : ∀ y, Algebra.TensorProduct.map ε (AlgHom.id k U) (Δ y) = 1 ⊗ₜ y) (p : U →ₐ[k] H)
    (hp : ∀ y, Coalgebra.comul (R := k) (p y) = Algebra.TensorProduct.map p p (Δ y))
    (φ : H →ₐ[k] Module.End k W) (ρ : H →ₐ[k] Module.End k V) (ρ' : H →ₐ[k] Module.End k V')
    {β : F →ₗ[k] V'} {α : V' →ₗ[k] V} {γ : V →ₗ[k] F} {s : F →ₗ[k] V}
    (hβ : Function.Injective β) (hβα : Function.Exact β α) (hαγ : Function.Exact α γ)
    (hs : γ ∘ₗ s = LinearMap.id) (hρβ : ∀ y, ρ' (p y) ∘ₗ β = ε y • β)
    (hρα : ∀ h, α ∘ₗ ρ' h = ρ h ∘ₗ α)
    {d : U →ₗ[k] F →ₗ[k] V'} (hd : ∀ y z, d (y * z) = ρ' (p y) ∘ₗ d z + ε z • d y)
    (hdα : ∀ y, α ∘ₗ d y = ρ (p y) ∘ₗ s - ε y • s)
    {a : Module.End k F} {X : Module.End k (V ⊗[k] W)} {X' : Module.End k (V' ⊗[k] W)}
    (hXβ : X' ∘ₗ β.rTensor W = β.rTensor W ∘ₗ a.rTensor W)
    (hXα : α.rTensor W ∘ₗ X' = X ∘ₗ α.rTensor W)
    (hXγ : γ.rTensor W ∘ₗ X = a.rTensor W ∘ₗ γ.rTensor W)
    (hX : ∀ h, Commute X (Hopf.tensorRep ρ φ h)) (hX' : ∀ h, Commute X' (Hopf.tensorRep ρ' φ h))
    (v : F) (η : Module.Dual k F) :
    ∃ δ : U →ₗ[k] Module.End k W, (∀ y z, δ (y * z) = δ y * φ (p z) + φ (p y) * δ z) ∧
      ∀ f x, p.toLinearMap.lTensor U (Δ f) = f ⊗ₜ 1 → p f = 0 → d f = β ∘ₗ x →
        δ f = η (a (x v) - x (a v)) • 1 := by
  let ψ : U →ₗ[k] Module.End k W := (φ.comp p).toLinearMap
  let e : U →ₗ[k] F →ₗ[k] F := ε.toLinearMap.smulRight LinearMap.id
  let R (y : U) : Module.End k (V ⊗[k] W) := Hopf.tensorRep ρ φ (p y)
  let R' : U →ₗ[k] Module.End k (V' ⊗[k] W) :=
    (Hopf.tensorRep ρ' φ).toLinearMap ∘ₗ p.toLinearMap
  let E : U →ₗ[k] Module.End k (F ⊗[k] W) := lTensorHom F ∘ₗ ψ
  let D : U →ₗ[k] F ⊗[k] W →ₗ[k] V' ⊗[k] W := map₂ d ψ ∘ₗ Δ.toLinearMap
  have hE (y : U) : map₂ e ψ (Δ y) = E y := map₂_counit Δ ε hΔ ψ y
  have hR (y : U) : R y = map₂ (ρ.comp p).toLinearMap ψ (Δ y) := tensorRep_map Δ p hp φ ρ y
  have hR' (y : U) : R' y = map₂ (ρ'.comp p).toLinearMap ψ (Δ y) := tensorRep_map Δ p hp φ ρ' y
  have hRβ (y : U) : R' y ∘ₗ β.rTensor W = β.rTensor W ∘ₗ E y := by
    rw [hR', ← hE]
    induction Δ y using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz => simp only [map_add, add_comp, comp_add, hx, hz]
    | tmul x z =>
      refine TensorProduct.ext' fun u w => ?_
      have h := LinearMap.congr_fun (hρβ x) u
      simp_all [e]
  have hRα (y : U) : α.rTensor W ∘ₗ R' y = R y ∘ₗ α.rTensor W := by
    rw [hR', hR]
    induction Δ y using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz => simp only [map_add, add_comp, comp_add, hx, hz]
    | tmul x z =>
      refine TensorProduct.ext' fun u w => ?_
      have h := LinearMap.congr_fun (hρα (p x)) u
      simp_all
  have hDα (y : U) : α.rTensor W ∘ₗ D y = R y ∘ₗ s.rTensor W - s.rTensor W ∘ₗ E y := by
    rw [hR, ← hE]
    change α.rTensor W ∘ₗ map₂ d ψ (Δ y) = _
    induction Δ y using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz => simp only [map_add, add_comp, comp_add, hx, hz]; abel
    | tmul x z =>
      refine TensorProduct.ext' fun u w => ?_
      have h := LinearMap.congr_fun (hdα x) u
      simp_all [e, sub_tmul]
  have hD (y z : U) : D (y * z) = R' y ∘ₗ D z + D y ∘ₗ E z := by
    rw [hR', ← hE]
    change map₂ d ψ (Δ (y * z)) = _ ∘ₗ map₂ d ψ (Δ z) + map₂ d ψ (Δ y) ∘ₗ _
    rw [map_mul]
    generalize Δ y = x
    generalize Δ z = t
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, add_mul, add_comp, hx, hx']; abel
    | tmul x x' =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' => simp only [map_add, mul_add, comp_add, ht, ht']; abel
      | tmul t t' =>
        refine TensorProduct.ext' fun u w => ?_
        have h := LinearMap.congr_fun (hd x t) u
        simp_all [e, ψ, add_tmul]
  have h1 : Function.Injective (β.rTensor W) :=
    Module.Flat.rTensor_preserves_injective_linearMap β hβ
  have h2 : Function.Exact (β.rTensor W) (α.rTensor W) := Module.Flat.rTensor_exact W hβα
  obtain ⟨T, hT⟩ : ∃ T : F ⊗[k] W →ₗ[k] V' ⊗[k] W,
      α.rTensor W ∘ₗ T = X ∘ₗ s.rTensor W - s.rTensor W ∘ₗ a.rTensor W := by
    have h (x : F ⊗[k] W) : (X ∘ₗ s.rTensor W - s.rTensor W ∘ₗ a.rTensor W) x ∈
        (α.rTensor W).range := by
      have hγs : γ.rTensor W ∘ₗ s.rTensor W = LinearMap.id := by
        rw [← rTensor_comp, hs, rTensor_id]
      refine (Module.Flat.rTensor_exact W hαγ _).1 ?_
      rw [← comp_apply, comp_sub, ← comp_assoc, hXγ, comp_assoc, hγs, ← comp_assoc, hγs, comp_id,
        id_comp, sub_self, zero_apply]
    obtain ⟨T, hT⟩ := Module.projective_lifting_property (α.rTensor W).rangeRestrict
      (LinearMap.codRestrict _ _ h) (α.rTensor W).surjective_rangeRestrict
    exact ⟨T, LinearMap.ext fun x => congrArg Subtype.val (LinearMap.congr_fun hT x)⟩
  obtain ⟨r, hr⟩ := exists_leftInverse_of_injective (β.rTensor W) (ker_eq_bot.2 h1)
  let G : U →ₗ[k] F ⊗[k] W →ₗ[k] V' ⊗[k] W :=
    D.compr₂ X' + E.compr₂ T - R'.compl₂ T - D.compl₂ (a.rTensor W)
  have hG' (y : U) : G y = X' ∘ₗ D y + T ∘ₗ E y - R' y ∘ₗ T - D y ∘ₗ a.rTensor W := rfl
  have hEa (y : U) : E y ∘ₗ a.rTensor W = a.rTensor W ∘ₗ E y := by
    refine TensorProduct.ext' fun u w => ?_
    simp [E]
  have hG (y : U) : β.rTensor W ∘ₗ r ∘ₗ G y = G y := by
    refine LinearMap.ext fun x => ?_
    have h : α.rTensor W ∘ₗ G y = 0 := by
      have hXR : X ∘ₗ R y ∘ₗ s.rTensor W = R y ∘ₗ X ∘ₗ s.rTensor W := by
        rw [← comp_assoc, show X ∘ₗ R y = R y ∘ₗ X from hX (p y), comp_assoc]
      rw [hG', comp_sub, comp_sub, comp_add, ← comp_assoc, hXα, comp_assoc, hDα, ← comp_assoc, hT,
        ← comp_assoc, hRα, comp_assoc, hT, ← comp_assoc, hDα]
      simp only [comp_sub, sub_comp, comp_assoc, ← hEa, hXR]
      abel
    obtain ⟨z, hz⟩ := (h2 (G y x)).1 (LinearMap.congr_fun h x)
    rw [comp_apply, comp_apply, ← hz, ← comp_apply r, hr, id_apply]
  have hδ (y z : U) : r ∘ₗ G (y * z) = (r ∘ₗ G y) ∘ₗ E z + E y ∘ₗ r ∘ₗ G z := by
    have hXR : X' ∘ₗ R' y ∘ₗ D z = R' y ∘ₗ X' ∘ₗ D z := by
      rw [← comp_assoc, show X' ∘ₗ R' y = R' y ∘ₗ X' from hX' (p y), comp_assoc]
    have hEE : E (y * z) = E y ∘ₗ E z := by simp [E, ψ, Module.End.mul_eq_comp, lTensor_comp]
    have hRR : R' (y * z) = R' y ∘ₗ R' z := by simp [R', Module.End.mul_eq_comp]
    have h : β.rTensor W ∘ₗ r ∘ₗ G (y * z) =
        β.rTensor W ∘ₗ ((r ∘ₗ G y) ∘ₗ E z + E y ∘ₗ r ∘ₗ G z) := by
      rw [comp_add, ← comp_assoc (E z), hG, hG, ← comp_assoc _ (E y), ← hRβ, comp_assoc, hG]
      simp only [hG', hD, hEE, hRR, comp_add, comp_sub, add_comp, sub_comp, comp_assoc, hEa, hXR]
      abel
    exact LinearMap.ext fun x => h1 (LinearMap.congr_fun h x)
  refine ⟨(G.compl₂ (TensorProduct.mk k F W v)).compr₂
    (TensorProduct.lid k W ∘ₗ η.rTensor W ∘ₗ r), fun y z => ?_, fun f x hf hpf hdf => ?_⟩
  · have h (t : F ⊗[k] W) : TensorProduct.lid k W (η.rTensor W (E y t)) =
        φ (p y) (TensorProduct.lid k W (η.rTensor W t)) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' => simp only [map_add, ht, ht']
      | tmul u w => simp [E, ψ]
    refine LinearMap.ext fun w => ?_
    have h' := congrArg (fun t => TensorProduct.lid k W (η.rTensor W t))
      (LinearMap.congr_fun (hδ y z) (v ⊗ₜ w))
    simp only [add_apply, map_add, comp_apply, h] at h'
    exact h'
  · have hDf : D f = β.rTensor W ∘ₗ x.rTensor W := by
      have h : D f = map₂ d φ.toLinearMap (p.toLinearMap.lTensor U (Δ f)) := by
        change map₂ d ψ (Δ f) = _
        induction Δ f using TensorProduct.induction_on with
        | zero => simp
        | add t t' ht ht' => simp only [map_add, ht, ht']
        | tmul u w => rfl
      rw [h, hf, map₂_apply_tmul, AlgHom.toLinearMap_apply, map_one, hdf, ← rTensor_comp]
      rfl
    have hGf : r ∘ₗ G f = a.rTensor W ∘ₗ x.rTensor W - x.rTensor W ∘ₗ a.rTensor W := by
      have hEf : E f = 0 := by simp [E, ψ, hpf]
      have hRf : R' f = 0 := by simp [R', hpf]
      rw [hG', hDf, hEf, hRf, comp_zero, zero_comp, add_zero, sub_zero, ← comp_assoc, hXβ,
        comp_assoc, comp_assoc, ← comp_sub, ← comp_assoc, hr, id_comp]
    refine LinearMap.ext fun w => ?_
    have h := congrArg (fun t => TensorProduct.lid k W (η.rTensor W t))
      (LinearMap.congr_fun hGf (v ⊗ₜ w))
    refine Eq.trans h ?_
    simp [sub_smul]

end StatementNotions.AzumayaFibre

end
