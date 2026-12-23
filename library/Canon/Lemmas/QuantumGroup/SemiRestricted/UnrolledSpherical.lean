/-
The modified dimension on the generic simple weight modules of the unrolled quantum group.
-/
import Canon.RelativeModular.Spherical
import Canon.Lemmas.QuantumGroup.SemiRestricted.Simples
import Canon.Lemmas.QuantumGroup.SemiRestricted.UnrolledAmbidexterity
import Canon.Lemmas.QuantumGroup.UnrolledPairing
import Canon.Lemmas.QuantumGroup.UnrolledSigma
import Canon.Lemmas.QuantumGroup.UnrolledSemisimple

/-!
# The weight modules of `U_q^H sl(2)`: all of a relative spherical category but finiteness

## Main results

* `QuantumGroup.SemiRestricted.hasDegree_tensorUnit`: the unit has degree `0`.
* `QuantumGroup.SemiRestricted.exists_modifiedDim`: the modified dimension.
-/

open CategoryTheory MonoidalCategory RelativeModular

namespace QuantumGroup

namespace SemiRestricted

open UnrolledSl2 UnrolledSl2.WeightModuleB

variable {r : ℕ} [NeZero r]

/-- The trivial weight module has degree `0`. -/
theorem hasDegree_tensorUnit : hasDegree r 0 (𝟙_ (WeightModuleB r)) := by
  intro μ hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h := hv.apply_eq_smul
  change Hopf.trivialRep ℂ (UnrolledSl2 ℂ (rootQ r)) H (show ℂ from v) = μ • (show ℂ from v) at h
  simp at h
  rw [h.resolve_right hv.2]
  exact QuotientAddGroup.mk_zero _

/-- The dual of a module isomorphic to `V_α`, `α ∉ ℤ`, is isomorphic to `V_(-α)`. -/
theorem nonempty_rightDual_iso_typicalModule {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) {V : WeightModuleB r}
    (e : V ≅ typicalModule r α) :
    Nonempty ((Vᘁ : WeightModuleB r) ≅ typicalModule r (-α)) := by
  obtain ⟨i⟩ := nonempty_rightDual_typicalModule_iso (r := r) hα
  exact ⟨{ hom := rightAdjointMate e.inv
           inv := rightAdjointMate e.hom
           hom_inv_id := by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]
           inv_hom_id := by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id] } ≪≫
    i.symm⟩

/-- There is a modified dimension with `d (V_α) = (-1) ^ (r - 1) r {α} / {r α}` on the generic
simple weight modules of the unrolled quantum group, invariant under isomorphisms and duality and
ambidextrous. -/
theorem exists_modifiedDim :
    ∃ d : WeightModuleB r → ℂ,
      (∀ α : ℂ, (∀ n : ℤ, α ≠ n) →
        d (typicalModule r α) = (-1) ^ (r - 1) * r * CGP.qBrace r α / CGP.qBrace r (r * α)) ∧
      ∀ V, IsGenericSimple ℂ (hasDegree r)
          (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) V →
        d V ≠ 0 ∧ d (Vᘁ : WeightModuleB r) = d V ∧
          ∀ W, IsGenericSimple ℂ (hasDegree r)
              (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) W →
            (Nonempty (V ≅ W) → d V = d W) ∧
            ∀ (f : V ⊗ W ⟶ V ⊗ W) (a b : ℂ),
              ModifiedTrace.rightPartialTrace (twist r) W f = a • 𝟙 V →
              ModifiedTrace.leftPartialTrace (twist r) V f = b • 𝟙 W →
                d V * a = d W * b := by
  classical
  let d : WeightModuleB r → ℂ := fun V =>
    if h : ∃ α : ℂ, Nonempty (V ≅ typicalModule r α) then CGP.modifiedDim r h.choose else 0
  have hd : ∀ {V : WeightModuleB r} {α : ℂ}, (V ≅ typicalModule r α) →
      d V = CGP.modifiedDim r α := by
    intro V α e
    have h : ∃ α : ℂ, Nonempty (V ≅ typicalModule r α) := ⟨α, ⟨e⟩⟩
    simp only [d, dif_pos h]
    rw [eq_of_iso_typicalModule h.choose_spec.some e]
  have hclass : ∀ {V : WeightModuleB r}, IsGenericSimple ℂ (hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) V →
      ∃ α : ℂ, (∀ n : ℤ, α ≠ n) ∧ Nonempty (V ≅ typicalModule r α) := by
    rintro V ⟨hs, g, hg, hdeg⟩
    exact exists_iso_typicalModule_of_isSimple hg hdeg hs
  refine ⟨d, fun α hα => ?_, fun V hV => ?_⟩
  · rw [hd (Iso.refl _)]
    exact CGP.ModifiedDim.eq_of_not_int (NeZero.ne r) hα
  obtain ⟨α, hα, ⟨e⟩⟩ := hclass hV
  refine ⟨?_, ?_, fun W hW => ?_⟩
  · rw [hd e]
    exact CGP.ModifiedDim.ne_zero (NeZero.ne r) (Or.inl hα)
  · obtain ⟨e'⟩ := nonempty_rightDual_iso_typicalModule hα e
    rw [hd e, hd e']
    exact modifiedDim_neg (NeZero.ne r) hα
  · obtain ⟨β, hβ, ⟨e'⟩⟩ := hclass hW
    refine ⟨fun ⟨i⟩ => ?_, fun f a b ha hb => ?_⟩
    · rw [hd e, hd (i.symm ≪≫ e)]
    · rw [hd e, hd e']
      exact modifiedDim_mul_eq_of_iso hα hβ e e' f ha hb

end SemiRestricted

end QuantumGroup
