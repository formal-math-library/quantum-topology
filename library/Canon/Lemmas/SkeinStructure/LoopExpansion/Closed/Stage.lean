/-
Contraction of legs in two stages.
-/
import Canon.Lemmas.Jacobi.GlueLegCount
import Canon.Lemmas.Jacobi.GlueReach
import Canon.Lemmas.Jacobi.Wheeling.StrutGlue

/-!
# Contraction in two stages

With circles counting zero, gluing some of the pairs of an involution of the legs and then the
others is gluing all of them at once, also for graphs with edges between two legs.

## Main results

* `SkeinStructure.LoopExpansion.contract_zero_eq_zero`: a circle kills the contraction.
* `SkeinStructure.LoopExpansion.contract_two_stage`: the two stages.
-/

noncomputable section

open Jacobi Jacobi.Diagram

namespace SkeinStructure.LoopExpansion

variable {R : Type*} [CommRing R] {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L]
  [DecidableEq L] (G : Diagram V L) {m : L → L}

/-- A circle makes the contraction with circles counting zero vanish. -/
theorem contract_zero_eq_zero (hm : ∀ l, m (m l) = l) (h : ¬ G.GlueProper m) :
    Space.contract R 0 m hm (G.cls R) = 0 := by
  have hpos : G.glueLoops m ≠ 0 := by
    obtain ⟨l, hl⟩ := not_forall.1 h
    exact Finset.card_ne_zero.2
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ l, hl⟩)⟩
  rw [Space.contract_cls, zero_pow hpos, zero_smul]

/-- Without a circle the contraction is the glued graph. -/
theorem contract_zero_of_glueProper (hm : ∀ l, m (m l) = l) (h : G.GlueProper m) :
    Space.contract R 0 m hm (G.cls R) = (G.glue m (G.glueValid_of_involutive hm)).cls R := by
  rw [Space.contract_cls, glueLoops_eq_zero_of_glueProper h, pow_zero, one_smul]

variable {m₂ : L → L} {m' : {l : L // m₂ l = l} → {l : L // m₂ l = l}}

/-- **Contraction in two stages.** The involution `m₂` glues some of the pairs of `m` and the
involution `m'` is the one induced by `m` on the legs left by `m₂`. -/
theorem contract_two_stage (hm : ∀ l, m (m l) = l) (hm₂ : ∀ l, m₂ (m₂ l) = l)
    (hm' : ∀ x, m' (m' x) = x) (hsub : ∀ l, m₂ l = l ∨ m₂ l = m l)
    (hind : ∀ x, (m' x).1 = m x.1) (e : {x // m' x = x} ≃ {l : L // m l = l})
    (he : ∀ x, (e x).1 = x.1.1) :
    Space.relabelLegs R e (Space.contract R 0 m' hm' (Space.contract R 0 m₂ hm₂ (G.cls R))) =
      Space.contract R 0 m hm (G.cls R) := by
  have hv₂ : G.GlueValid m₂ := G.glueValid_of_involutive hm₂
  set G' := G.glue m₂ hv₂ with hG'
  have hpair : ∀ a, glueIncl m₂ (G'.pair a) = G.glueEnd m₂ (glueIncl m₂ a) := fun a =>
    glueIncl_glue_pair _ _ _
  have hleg : ∀ a : HalfEdge V {l : L // m₂ l = l},
      glueIncl m₂ (legMap m' a) = legMap m (glueIncl m₂ a) := by
    rintro (a | x)
    · rfl
    · exact congrArg Sum.inr (hind x)
  have hproper := glueProper_two_stage G G' hm hm₂ hm' hsub (glueIncl m₂) (glueIncl_injective m₂)
    (legMap_glueIncl m₂) (fun z hz => ⟨glueRestrict m₂ z hz, glueIncl_glueRestrict m₂ z hz⟩)
    hpair hleg
  by_cases h : G.GlueProper m
  · obtain ⟨h₂, h'⟩ := hproper.1 h
    rw [contract_zero_of_glueProper G hm₂ h₂, ← hG', contract_zero_of_glueProper G' hm' h',
      contract_zero_of_glueProper G hm h, Space.relabelLegs_cls]
    refine congrArg (Diagram.cls R) ?_
    rw [Diagram.relabelLegs]
    refine (glue_eq_map_of_reach G hm _ _ _ fun a => ?_).symm
    have hincl : ∀ b : HalfEdge V {x // m' x = x},
        glueIncl m (legEquiv V e b) = glueIncl m₂ (glueIncl m' b) := by
      rintro (q | x)
      · rfl
      · exact congrArg Sum.inr (he x)
    rw [hincl, hincl, glueIncl_glue_pair]
    exact reach_two_stage G G' hsub (glueIncl m₂) hpair hleg (reach_glueEnd G' m' _)
  · rw [contract_zero_eq_zero G hm h]
    by_cases h₂ : G.GlueProper m₂
    · rw [contract_zero_of_glueProper G hm₂ h₂, ← hG',
        contract_zero_eq_zero G' hm' fun h' => h (hproper.2 ⟨h₂, h'⟩), map_zero]
    · rw [contract_zero_eq_zero G hm₂ h₂, map_zero, map_zero]

end SkeinStructure.LoopExpansion

end
