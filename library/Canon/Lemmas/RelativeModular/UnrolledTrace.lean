/-
The trace on the projective weight modules of the unrolled quantum group of `sl(2)` with the
representatives of the simple modules of non-integral degree and the Kirby colour identities.
-/
import Canon.Lemmas.ModifiedTrace.Ambidextrous
import Canon.Lemmas.CGP.ModifiedDim
import Canon.Lemmas.QuantumGroup.UnrolledRepresentatives
import Canon.Lemmas.RelativeModular.UnrolledKirby
import Canon.QuantumGroup.UnrolledTwist

/-!
# The trace and the Kirby colours of the unrolled quantum group of `sl(2)`

`QuantumGroup.UnrolledSl2.WeightModuleB.exists_trace_typicalModule` assembles, for the weight
modules of `U_q^H sl(2)` at `q = exp (π i / r)`, the data of the last condition of relative
modularity: the trace on the projective modules that the ambidextrous module `V_0` generates,
with value `d(α)` on the typical module `V_α`; the typical modules `V_(α + 2 i)`, `i < r'`, that
represent the simple modules of a non-integral degree up to tensoring with the modules `σ ^ k`,
and whose evaluation is an epimorphism;
and the two Kirby colour identities with the constant `r² r'`.  A circle coloured `U` around a
strand coloured `W` is written out as the right partial trace with respect to `U` of the double
braiding of `W` and `U`.
-/

namespace QuantumGroup

namespace UnrolledSl2

open CategoryTheory MonoidalCategory

namespace WeightModuleB

variable {r : ℕ} [NeZero r]

/-- The evaluation `(V_α)^* ⊗ V_α ⟶ 𝟙` of a typical module is an epimorphism. -/
theorem epi_evaluation_typicalModule (α : ℂ) :
    Epi (ε_ (typicalModule r α) (typicalModule r α)ᘁ) := by
  refine epi_of_surjective _ fun c => ?_
  rw [evaluation_hom_val]
  refine ⟨(LinearMap.proj ⟨0, NeZero.pos r⟩ : Module.Dual ℂ (Fin r → ℂ)) ⊗ₜ[ℂ]
    (c • (Pi.single ⟨0, NeZero.pos r⟩ 1 : Fin r → ℂ)), ?_⟩
  rw [contractLeft_apply, map_smul, LinearMap.proj_apply, Pi.single_eq_same]
  exact mul_one (M := ℂ) c

/-- The trace on the projective weight modules, the typical modules `V_(α + 2 i)`, `i < r'`,
that represent the simple modules of each non-integral degree up to tensoring with the modules
`σ ^ k`, and the Kirby colour identities with `ζ = r² r'`: the last condition of relative
modularity for the weight modules. -/
theorem exists_trace_typicalModule (hr : 2 ≤ r) :
    ∃ (t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ)
      (n : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) → ℕ)
      (S : ∀ g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ), Fin (n g) → WeightModuleB r)
      (hS : ∀ g i, isProjective (WeightModuleB r) (S g i)) (ζ : ℂ),
    ModifiedTrace.IsRightTrace (twist r) (isProjective (WeightModuleB r)) t ∧ t ≠ 0 ∧ ζ ≠ 0 ∧
      (∀ g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
        g ∉ (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) →
        (∀ i, hasDegree r g (S g i) ∧ ModifiedTrace.IsSimple ℂ (S g i) ∧
          Epi (ε_ (S g i) (S g i)ᘁ) ∧ t ⟨S g i, hS g i⟩ (𝟙 (S g i)) ≠ 0) ∧
        ∀ V : WeightModuleB r, hasDegree r g V → ModifiedTrace.IsSimple ℂ V →
          ∃! i, ∃ z : ℤ, Nonempty (V ≅ sigmaModule r z ⊗ S g i)) ∧
      (∀ g h : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
        g ∉ (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) →
        h ∉ (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) →
        ∀ i : Fin (n g),
        ∑ l, t ⟨S h l, hS h l⟩ (𝟙 (S h l)) •
            ModifiedTrace.rightPartialTrace (twist r) (S h l)
              ((β_ (S g i ⊗ (S g i)ᘁ) (S h l)).hom ≫ (β_ (S h l) (S g i ⊗ (S g i)ᘁ)).hom) =
          (ζ / t ⟨S g i, hS g i⟩ (𝟙 (S g i))) •
            (ModifiedTrace.twistedEvaluation (twist r) (S g i) ≫ η_ (S g i) (S g i)ᘁ)) ∧
      ∀ g h : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
        g ∉ (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) →
        h ∉ (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) →
        ∀ i j : Fin (n g), i ≠ j →
        ∑ l, t ⟨S h l, hS h l⟩ (𝟙 (S h l)) •
            ModifiedTrace.rightPartialTrace (twist r) (S h l)
              ((β_ (S g i ⊗ (S g j)ᘁ) (S h l)).hom ≫ (β_ (S h l) (S g i ⊗ (S g j)ᘁ)).hom) = 0 := by
  classical
  have hθ : ∀ (W : WeightModuleB r) (w : W.obj.V),
      ribbonSum W (((twist r).hom.app W).hom.1 w) = w :=
    fun V v => (ribbonOperatorEquiv V).apply_symm_apply v
  have h0 : (∀ a : ℤ, (0 : ℂ) ≠ a) ∨ ∃ a : ℤ, (0 : ℂ) = a * r := Or.inr ⟨0, by simp⟩
  obtain ⟨t₀, ht₀, h1⟩ := ModifiedTrace.exists_isRightTrace_rightIdealOf
    (twist r) (isRibbon_of_ribbonSum _ hθ) (typicalModule r 0)
    (isAmbidextrous_typicalModule _ (isRibbon_of_ribbonSum _ hθ) h0)
  obtain ⟨t, ht, ht0, hval⟩ :=
    exists_isRightTrace_isProjective (twist r) hθ ht₀ (by simpa using h1 1)
  -- the parameters of the representatives; in integral degree the choice plays no role
  let X : Set (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :=
    Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  let γ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) → ℕ → ℂ := fun g i =>
    if g ∈ X then 0 else degreeParameter r g + 2 * i
  have hγ : ∀ g i, (∀ a : ℤ, γ g i ≠ a) ∨ ∃ a : ℤ, γ g i = a * r := by
    intro g i
    by_cases hg : g ∈ X
    · simpa only [γ, if_pos hg] using h0
    · simp only [γ, if_neg hg]
      exact Or.inl (degreeParameter_add_ne_intCast hg i)
  have hγ' : ∀ g, g ∉ X → ∀ i, γ g i = degreeParameter r g + 2 * i := fun g hg i => if_neg hg
  have hd : ∀ g i hP, t ⟨typicalModule r (γ g i), hP⟩ (𝟙 (typicalModule r (γ g i))) =
      CGP.modifiedDim r (γ g i) := fun g i hP => hval _ (hγ g i) hP
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  have hm : ((sigmaPeriod r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (sigmaPeriod_pos (r := r)).ne'
  refine ⟨t, fun _ => sigmaPeriod r, fun g i => typicalModule r (γ g i),
    fun g i => projective_typicalModule (hγ g i), (r : ℂ) ^ 2 * sigmaPeriod r, ht, ht0,
    mul_ne_zero (pow_ne_zero 2 hr0) hm, ?_, ?_, ?_⟩
  · intro g hg
    have key : ∀ c : ℕ → ℂ, (∀ i, c i = degreeParameter r g + 2 * i) →
        (∀ i : Fin (sigmaPeriod r), hasDegree r g (typicalModule r (c i)) ∧
          ModifiedTrace.IsSimple ℂ (typicalModule r (c i)) ∧
          Epi (ε_ (typicalModule r (c i)) (typicalModule r (c i))ᘁ) ∧
          CGP.modifiedDim r (c i) ≠ 0) ∧
        ∀ V : WeightModuleB r, hasDegree r g V → ModifiedTrace.IsSimple ℂ V →
          ∃! i : Fin (sigmaPeriod r), ∃ z : ℤ,
            Nonempty (V ≅ sigmaModule r z ⊗ typicalModule r (c i)) := by
      intro c hc
      obtain rfl : c = fun i : ℕ => degreeParameter r g + 2 * i := funext hc
      obtain ⟨h1, h2⟩ := representatives (r := r) hg rfl
      exact ⟨fun i => ⟨(h1 i).1, (h1 i).2, epi_evaluation_typicalModule _,
        CGP.ModifiedDim.ne_zero (NeZero.ne r) (Or.inl (degreeParameter_add_ne_intCast hg i))⟩, h2⟩
    simp only [hd]
    exact key (γ g) (hγ' g hg)
  · intro g h hg hh i
    have key : ∀ c d : ℕ → ℂ, (∀ i, c i = degreeParameter r g + 2 * i) →
        (∀ l, d l = degreeParameter r h + 2 * l) →
        ∑ l : Fin (sigmaPeriod r), CGP.modifiedDim r (d l) •
          ModifiedTrace.rightPartialTrace (twist r) (typicalModule r (d l))
            ((β_ (typicalModule r (c i) ⊗ (typicalModule r (c i))ᘁ) (typicalModule r (d l))).hom ≫
              (β_ (typicalModule r (d l))
                (typicalModule r (c i) ⊗ (typicalModule r (c i))ᘁ)).hom) =
        ((r : ℂ) ^ 2 * sigmaPeriod r / CGP.modifiedDim r (c i)) •
          (ModifiedTrace.twistedEvaluation (twist r) (typicalModule r (c i)) ≫
            η_ (typicalModule r (c i)) (typicalModule r (c i))ᘁ) := by
      intro c d hc hd'
      obtain rfl : c = fun i : ℕ => degreeParameter r g + 2 * i := funext hc
      obtain rfl : d = fun l : ℕ => degreeParameter r h + 2 * l := funext hd'
      beta_reduce
      exact sum_modifiedDim_smul_encircle (twist r) hθ hr rfl
        (degreeParameter_add_ne_intCast hg i)
        (fun a => by simpa using degreeParameter_add_ne_intCast hh 0 a)
    simp only [hd]
    exact key (γ g) (γ h) (hγ' g hg) (hγ' h hh)
  · intro g h hg hh i j hij
    have key : ∀ c d : ℕ → ℂ, (∀ i, c i = degreeParameter r g + 2 * i) →
        (∀ l, d l = degreeParameter r h + 2 * l) →
        ∑ l : Fin (sigmaPeriod r), CGP.modifiedDim r (d l) •
          ModifiedTrace.rightPartialTrace (twist r) (typicalModule r (d l))
            ((β_ (typicalModule r (c i) ⊗ (typicalModule r (c j))ᘁ) (typicalModule r (d l))).hom ≫
              (β_ (typicalModule r (d l))
                (typicalModule r (c i) ⊗ (typicalModule r (c j))ᘁ)).hom) = 0 := by
      intro c d hc hd'
      obtain rfl : c = fun i : ℕ => degreeParameter r g + 2 * i := funext hc
      obtain rfl : d = fun l : ℕ => degreeParameter r h + 2 * l := funext hd'
      beta_reduce
      exact sum_modifiedDim_smul_encircle_eq_zero (twist r) hθ hr rfl
        (fun a => by simpa using degreeParameter_add_ne_intCast hg 0 a)
        (fun a => by simpa using degreeParameter_add_ne_intCast hh 0 a) i.2 j.2
        (fun hij' => hij (Fin.ext hij'))
    simp only [hd]
    exact key (γ g) (γ h) (hγ' g hg) (hγ' h hh)

end WeightModuleB

end UnrolledSl2

end QuantumGroup
