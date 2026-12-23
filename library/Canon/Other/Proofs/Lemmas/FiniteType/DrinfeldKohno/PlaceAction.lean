import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.NestedTwist
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ChordAction

/-!
# Two legs and exchanged legs on tensor powers of a module

An element placed in two legs of `U(g)^{⊗n}` acts on `V^{⊗n}` through its action on the two
factors, and exchanging two neighbouring legs corresponds to conjugation by the exchange of
factors.

## Main definitions

* `Canon.FiniteType.KZ.twoPlaceAction`: the action of `U(g)^{⊗2}` on `V ⊗ V`.

## Main results

* `Canon.FiniteType.KZ.placeAction_legMap_pair`: elements in two legs.
* `Canon.FiniteType.KZ.exchange_mul_placeAction`: exchanged legs.
-/

open scoped TensorProduct
open Function

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.KZ

open EnvelopingPower

universe u

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type u} [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] {n : ℕ}

variable (g V) in
/-- The action of `U(g)^{⊗2}` on `V ⊗ V`, a leg on each factor. -/
def twoPlaceAction : EnvelopingPower ℂ g 2 →ₐ[ℂ] Module.End ℂ (V ⊗[ℂ] V) :=
  EnvelopingPower.lift
    ![(Module.End.rTensorAlgHom ℂ V V).toLieHom.comp (LieModule.toEnd ℂ g V),
      (Module.End.lTensorAlgHom ℂ V V).toLieHom.comp (LieModule.toEnd ℂ g V)]
    fun i j h x y => by
      have hc : ∀ f f' : Module.End ℂ V, Commute (Module.End.rTensorAlgHom ℂ V V f)
          (Module.End.lTensorAlgHom ℂ V V f') := fun f f' => TensorProduct.ext' fun v w => rfl
      fin_cases i <;> fin_cases j
      · exact absurd rfl h
      · exact hc _ _
      · exact (hc _ _).symm
      · exact absurd rfl h

/-- The legs of the action on `V ⊗ V`. -/
theorem twoPlaceAction_leg (x : g) :
    twoPlaceAction g V (leg 0 x) = Module.End.rTensorAlgHom ℂ V V (LieModule.toEnd ℂ g V x) ∧
      twoPlaceAction g V (leg 1 x) = Module.End.lTensorAlgHom ℂ V V (LieModule.toEnd ℂ g V x) :=
  ⟨lift_leg _ _ _ _, lift_leg _ _ _ _⟩

/-- An element placed in two legs acts through the action on two factors. -/
theorem placeAction_legMap_pair {f : Fin n → Option (Fin 2)} {p p' : Fin n} (h : p ≠ p')
    (hf : ∀ j, (f j = some 0 ↔ j = p) ∧ (f j = some 1 ↔ j = p')) (u : EnvelopingPower ℂ g 2) :
    placeAction g V (legMap f u) = pairMap (twoPlaceAction g V u) h := by
  let ψ : Module.End ℂ (V ⊗[ℂ] V) →ₐ[ℂ] Module.End ℂ (⨂[ℂ] _ : Fin n, V) :=
    AlgHom.ofLinearMap
      { toFun := fun T => pairMap T h
        map_add' := fun T T' => PiTensorProduct.ext <| MultilinearMap.ext fun v => by simp
        map_smul' := fun r T => PiTensorProduct.ext <| MultilinearMap.ext fun v => by simp }
      (pairMap_one h) (fun T T' => pairMap_mul T T' h)
  refine AlgHom.congr_fun (φ₁ := (placeAction g V).comp (legMap f))
    (φ₂ := ψ.comp (twoPlaceAction g V))
    (algHom_ext_leg (Fin.forall_fin_two.2 ⟨fun x => ?_, fun x => ?_⟩)) u
  · refine PiTensorProduct.ext <| MultilinearMap.ext fun v => ?_
    simp only [LinearMap.compMultilinearMap_apply, AlgHom.comp_apply, legMap_apply_leg,
      twoPlaceAction_leg, show (Finset.univ.filter fun j => f j = some (0 : Fin 2)) = {p} by
        ext j; simp [hf j],
      Finset.sum_singleton, placeAction, lift_leg, placeLie_apply, ψ, AlgHom.ofLinearMap_apply,
      LinearMap.coe_mk, AddHom.coe_mk, pairMap_tprod, placeEnd_tprod]
    change _ = insertPair h v (LieModule.toEnd ℂ g V x (v p) ⊗ₜ v p')
    rw [insertPair_tmul, update_comm h, update_eq_self]
  · refine PiTensorProduct.ext <| MultilinearMap.ext fun v => ?_
    simp only [LinearMap.compMultilinearMap_apply, AlgHom.comp_apply, legMap_apply_leg,
      twoPlaceAction_leg, show (Finset.univ.filter fun j => f j = some (1 : Fin 2)) = {p'} by
        ext j; simp [hf j],
      Finset.sum_singleton, placeAction, lift_leg, placeLie_apply, ψ, AlgHom.ofLinearMap_apply,
      LinearMap.coe_mk, AddHom.coe_mk, pairMap_tprod, placeEnd_tprod]
    change _ = insertPair h v (v p ⊗ₜ LieModule.toEnd ℂ g V x (v p'))
    rw [insertPair_tmul, update_eq_self]

/-- The exchange of two neighbours exchanges the legs. -/
theorem exchange_mul_placeAction (i : Fin (n - 1)) (h : (i : ℕ) + 1 < n)
    (u : EnvelopingPower ℂ g n) :
    exchange V i * placeAction g V u =
      placeAction g V (legMap (swapLeg n i h) u) * exchange V i := by
  have hu : u ∈ Algebra.adjoin ℂ (Set.range fun p : Fin n × g => leg (k := ℂ) p.1 p.2) := by
    rw [BraidedPair.adjoin_leg]; trivial
  induction hu using Algebra.adjoin_induction with
  | mem _ hp =>
    obtain ⟨⟨a, x⟩, rfl⟩ := hp
    have hσ : Equiv.swap (BraidGroup.left i) (BraidGroup.right i) =
        Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, h⟩ := rfl
    have hf : (Finset.univ.filter fun j => swapLeg n i h j = some a) =
        {Equiv.swap (BraidGroup.left i) (BraidGroup.right i) a} := by
      ext j
      simp [swapLeg, hσ, Equiv.swap_apply_eq_iff]
    rw [legMap_apply_leg, hf, Finset.sum_singleton, placeAction, lift_leg, lift_leg,
      placeLie_apply, placeLie_apply]
    exact exchange_mul_placeEnd i a _
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Algebra.commutes]
  | add a b _ _ ha hb => simp only [map_add, mul_add, add_mul, ha, hb]
  | mul a b _ _ ha hb => rw [map_mul, map_mul, map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]

end Canon.FiniteType.KZ

end
