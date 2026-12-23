import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.MorseDiagram
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Knot.Height
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Knot.Middle
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleExistence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.TransverseCores

/-!
# Diagrams of knots carried by flows

The diagram of a flow with one source and one sink which carries a smoothly embedded knot, with
the feet of the upper and of the lower arc as its two base points, is compatible with the knot.
An isotopy of the middle surface fixing the two feet makes the cores transverse.

## Main results

* `HeegaardFlow.MiddleSurface.isCompatibleWithKnot_of_middleSurface`;
* `HeegaardFlow.exists_isTransverse_cores_carriesKnot`: transverse cores.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.HeegaardFlow

open Floer.Heegaard

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} {K : Circle → M.carrier}

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

namespace MiddleSurface

variable (m : H.MiddleSurface)

/-- A diagram with one base point whose surface is carried to the middle surface, preserving
orientation, with its circles to the cores, its base point to the foot of the upper arc and the
further base point to that of the lower arc, is compatible with the knot which the flow
carries. -/
theorem isCompatibleWithKnot_of_middleSurface (h : H.toLinearZeroFlow.CarriesKnot K)
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) (P : PointedHeegaardDiagram)
    (φ : P.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier)
    (hφ : IsOrientationPreserving P.orientation m.surface.orientation φ)
    (hn : P.numBasepoints = 1)
    (eα : Fin (P.genus + P.numBasepoints - 1) ≃ H.zeros 1)
    (hα : ∀ i, φ '' P.curves.alpha i = m.comingFrom (eα i).1)
    (eβ : Fin (P.genus + P.numBasepoints - 1) ≃ H.reverse.zeros 1)
    (hβ : ∀ i, φ '' P.curves.beta i = m.reverse.comingFrom (eβ i).1)
    (hw : ∀ i, φ (P.curves.base i) = m.upperFoot K) {z : Fin P.numBasepoints → P.surface}
    (hz : ∀ i, φ (z i) = m.lowerFoot K) : P.IsCompatibleWithKnot z M K := by
  have hsub : Subsingleton (Fin P.numBasepoints) := hn ▸ inferInstance
  have hsub := hsub.elim
  have i₀ : Fin P.numBasepoints := ⟨0, P.numBasepoints_pos⟩
  obtain ⟨f, hf, hg, hval, hcrit⟩ := m.exists_isSelfIndexing
  obtain ⟨τ, hτ, hlev⟩ := m.exists_levelTime hf hg hval
  have h0 : f (K 1) = 0 := by simpa using (hval 0 _ h.source_mem).2
  have h3 : f (K (-1)) = 3 := by simpa using (hval 3 _ h.sink_mem).2
  have him : ∀ {θ : ℝ} {y : m.surface.carrier}, K (Circle.exp θ) = m.collar (y, τ y) →
      (0 < (Circle.exp θ : ℂ).im ∧ y = m.upperFoot K) ∨
        (Circle.exp θ : ℂ).im < 0 ∧ y = m.lowerFoot K := fun {θ y} hy => by
    have hfoot : m.foot (K (Circle.exp θ)) = y := by rw [hy, foot, coords_collar]
    rcases lt_trichotomy (Circle.exp θ : ℂ).im 0 with hlt | heq | hgt
    · exact Or.inr ⟨hlt, hfoot ▸ m.foot_eq_lowerFoot h hlt⟩
    · exfalso
      have hx : m.collar (y, τ y) ∈ f ⁻¹' {3 / 2} := hlev.symm.le ⟨y, rfl⟩
      rw [← hy] at hx
      have hsq : (Circle.exp θ : ℂ).re * (Circle.exp θ : ℂ).re = 1 := by
        have := Circle.normSq_coe (Circle.exp θ)
        rw [Complex.normSq_apply, heq] at this
        simpa using this
      rcases mul_self_eq_one_iff.1 hsq with e | e
      · rw [show Circle.exp θ = 1 from Circle.ext (Complex.ext (by simpa using e)
          (by simpa using heq)),
          mem_preimage, h0, mem_singleton_iff] at hx
        norm_num at hx
      · rw [show Circle.exp θ = -1 from Circle.ext (Complex.ext (by simpa using e)
          (by simpa using heq)),
          mem_preimage, h3, mem_singleton_iff] at hx
        norm_num at hx
    · exact Or.inl ⟨hgt, hfoot ▸ m.foot_eq_upperFoot h hgt⟩
  refine ⟨hK, f, H.field, _,
    m.isMorseDiagram_of_middleSurface P φ hφ hn eα hα eβ hβ hf hg hval hcrit hτ hlev,
        fun p hp => ?_,
    fun x hx γ hγ hx0 => ?_, ?_, fun i j _ => hsub i j,
    fun i θ hθ => ?_, fun i θ hθ => ?_⟩
  · obtain ⟨i, hi⟩ := hcrit p hp
    constructor
    · rintro ⟨z, rfl⟩
      rcases h.eq_or_eq_of_mem_zeros hi with rfl | rfl
      exacts [Or.inl h0, Or.inr h3]
    · rintro (hp0 | hp3)
      · obtain rfl : i = 0 := by exact_mod_cast ((hval i p hi).2.symm.trans hp0 : (i : ℝ) = 0)
        exact ⟨1, Finset.card_le_one.1 H.card_zeros_zero.le _ h.source_mem _ hi⟩
      · obtain rfl : i = 3 := by exact_mod_cast ((hval i p hi).2.symm.trans hp3 : (i : ℝ) = 3)
        exact ⟨-1, Finset.card_le_one.1 H.card_zeros_three.le _ h.sink_mem _ hi⟩
  · obtain ⟨z, rfl⟩ := hx
    rw [eq_flow_of_isMIntegralCurve hγ hx0]
    exact range_subset_iff.2 fun t => h.flow_mem t z
  · refine Set.ext fun y => (m.collar_mem_range_iff h (φ y) (τ (φ y))).trans ?_
    refine or_congr ⟨fun e => ⟨i₀, φ.injective ((hw i₀).trans e.symm)⟩, ?_⟩
      ⟨fun e => ⟨i₀, φ.injective ((hz i₀).trans e.symm)⟩, ?_⟩
    exacts [fun ⟨i, e⟩ => e ▸ hw i, fun ⟨i, e⟩ => e ▸ hz i]
  · rcases him (y := φ (P.curves.base i)) hθ with ⟨hpos, -⟩ | ⟨-, hne⟩
    · exact h.deriv_height_pos hK hf.1.1 hg hcrit h0 h3 hpos
    · exact absurd ((hw i).symm.trans hne) (m.upperFoot_ne_lowerFoot h)
  · rcases him (y := φ (z i)) hθ with ⟨-, hne⟩ | ⟨hneg, -⟩
    · exact absurd (hne.symm.trans (hz i)) (m.upperFoot_ne_lowerFoot h)
    · exact h.deriv_height_neg hK hf.1.1 hg hcrit h0 h3 hneg

end MiddleSurface

/-- A flow carrying a curve can be changed in the collar of its middle surface so that it still
carries it and its lower cores are transverse to its upper cores. -/
theorem exists_isTransverse_cores_carriesKnot [ConnectedSpace M.carrier]
    (h : H.toLinearZeroFlow.CarriesKnot K) :
    ∃ (H' : HeegaardFlow M) (m : H'.MiddleSurface) (B : m.SaddleBands)
      (B' : m.reverse.SaddleBands), H'.toLinearZeroFlow.CarriesKnot K ∧
        ∀ q q', (B.core q).IsTransverse (B'.core q') := by
  obtain ⟨m⟩ := H.nonempty_middleSurface
  obtain ⟨Φ, hΦ, hΦ', h0, hfix, C, C', ht⟩ := m.exists_isotopy_isTransverse_cores
    (P := {m.upperFoot K, m.lowerFoot K}) (toFinite _) fun p hp q hq => by
      rcases hp with rfl | rfl
      exacts [m.notMem_reverse_comingFrom_of_eq_foot h (Or.inl rfl) hq,
        m.notMem_reverse_comingFrom_of_eq_foot h (Or.inr rfl) hq]
  exact ⟨_, _, C, C', m.carriesKnot_isotopyFlow h hΦ hΦ' h0 (hfix _ (Or.inl rfl))
    (hfix _ (Or.inr rfl)), ht⟩

end Canon.HeegaardFlow

end
