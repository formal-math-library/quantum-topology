/-
The modified dimension on the weight modules of the unrolled quantum group in generic degree.
-/
import Canon.Lemmas.QuantumGroup.SemiRestricted.Ambidexterity
import Canon.Lemmas.QuantumGroup.UnrolledRepresentatives

/-!
# The weight modules of `U_q^H sl(2)`: ambidexterity and infinitely many simple modules

The modified dimension of the simple weight modules of non-integral degree is constant on
isomorphism classes and ambidextrous, and every degree has infinitely many simple
weight modules that are pairwise not isomorphic.

## Main results

* `QuantumGroup.SemiRestricted.modifiedDim_mul_eq_of_iso`: ambidexterity.
* `QuantumGroup.SemiRestricted.eq_of_iso_typicalModule`: the parameter of a module is unique.
* `QuantumGroup.SemiRestricted.not_finite_simples`: finiteness fails in every degree.
-/

open CategoryTheory MonoidalCategory

namespace QuantumGroup

namespace SemiRestricted

open UnrolledSl2 UnrolledSl2.WeightModuleB

variable {r : ℕ} [NeZero r]

/-- For weight modules `V ≅ V_α`, `W ≅ V_β` with `α`, `β` not integers and an endomorphism `f` of
`V ⊗ W` with partial traces `a` over `W` and `c` over `V`: `d(α) a = d(β) c`. -/
theorem modifiedDim_mul_eq_of_iso {α β : ℂ} (hα : ∀ n : ℤ, α ≠ n) (hβ : ∀ n : ℤ, β ≠ n)
    {V W : WeightModuleB r} (eV : V ≅ typicalModule r α) (eW : W ≅ typicalModule r β)
    (f : V ⊗ W ⟶ V ⊗ W) {a c : ℂ}
    (ha : ModifiedTrace.rightPartialTrace (twist r) W f = a • 𝟙 V)
    (hc : ModifiedTrace.leftPartialTrace (twist r) V f = c • 𝟙 W) :
    CGP.modifiedDim r α * a = CGP.modifiedDim r β * c := by
  obtain ⟨t, ht, hval⟩ := CGP.exists_isRightTrace_modifiedDim r
  have hPα : isProjective (WeightModuleB r) (typicalModule r α) :=
    projective_typicalModule (Or.inl hα)
  have hPβ : isProjective (WeightModuleB r) (typicalModule r β) :=
    projective_typicalModule (Or.inl hβ)
  have hPV : isProjective (WeightModuleB r) V := Projective.of_iso eV.symm hPα
  have hPW : isProjective (WeightModuleB r) W := Projective.of_iso eW.symm hPβ
  have hid : ∀ {P Q : WeightModuleB r} (e : P ≅ Q) (hP : isProjective (WeightModuleB r) P)
      (hQ : isProjective (WeightModuleB r) Q), t ⟨P, hP⟩ (𝟙 P) = t ⟨Q, hQ⟩ (𝟙 Q) :=
    fun e hP hQ => by
      have h := ht.2.2.1 ⟨_, hP⟩ ⟨_, hQ⟩ e.hom e.inv
      simpa using h
  have hVW : isProjective (WeightModuleB r) (V ⊗ W) := (ht.2.1.2 V W hPV).1
  have h1 := ht.2.2.2 ⟨V, hPV⟩ W hVW f
  have h2 := ht.apply_leftPartialTrace ⟨W, hPW⟩ V hVW f
  rw [ha, map_smul, hid eV hPV hPα, hval α hPα (Or.inl hα), smul_eq_mul] at h1
  rw [hc, map_smul, hid eW hPW hPβ, hval β hPβ (Or.inl hβ), smul_eq_mul] at h2
  rw [mul_comm, ← h1, h2, mul_comm]

/-- A weight module is isomorphic to `V_α` for at most one `α`. -/
theorem eq_of_iso_typicalModule {α β : ℂ} {V : WeightModuleB r} (e : V ≅ typicalModule r α)
    (e' : V ≅ typicalModule r β) : α = β :=
  eq_of_typicalModule_iso (e.symm ≪≫ e')

/-- In no degree does a finite list of weight modules contain, up to isomorphism, all the weight
modules of that degree whose endomorphisms are the scalars. -/
theorem not_finite_simples (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (n : ℕ) (S : Fin n → WeightModuleB r) :
    ∃ V : WeightModuleB r, hasDegree r g V ∧ ModifiedTrace.IsSimple ℂ V ∧
      ∀ i, IsEmpty (V ≅ S i) := by
  classical
  by_contra! h
  have hV : ∀ k : ℕ, ∃ i, Nonempty (typicalModule r (degreeParameter r g + 2 * k) ≅ S i) :=
    fun k => h _ (hasDegree_typicalModule_degreeParameter g k) (isSimple_typicalModule _)
  choose i hi using hV
  obtain ⟨k, l, hkl, hil⟩ := Finite.exists_ne_map_eq_of_infinite i
  obtain ⟨e⟩ := hi k
  obtain ⟨e'⟩ := hi l
  have h2 := eq_of_typicalModule_iso (e ≪≫ eqToIso (congrArg S hil) ≪≫ e'.symm)
  exact hkl (by exact_mod_cast (mul_left_cancel₀ (two_ne_zero (α := ℂ)) (add_left_cancel h2)))

end SemiRestricted

end QuantumGroup
