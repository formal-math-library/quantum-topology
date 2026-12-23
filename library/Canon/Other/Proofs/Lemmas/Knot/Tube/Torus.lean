import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Lemmas.Manifold.Disc
import Canon.Other.Proofs.Lemmas.Manifold.Torus.SelfMap
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Transition

/-!
# The boundary tori of two tubes about one core

In the complement of the core the boundary torus of the second tube is homotopic to that of the
first, precomposed with a map of the torus whose first coordinate follows the core.
-/

noncomputable section

open Topology

namespace Canon

/-- The identification of complements of equal cores. -/
def tubeComplCongr {X : Type*} [TopologicalSpace X] {τ τ' : SolidTorus → X}
    (hK : tubeCore τ' = tubeCore τ) : C(↥(tubeCore τ')ᶜ, ↥(tubeCore τ)ᶜ) :=
  ⟨fun x => ⟨x.1, hK ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- The map of tori read off a transition map between tubes at radius `ε`. -/
def transitionTorusMap (G : C(Circle × ℂ, Circle × ℂ)) {ε : ℝ} (hε : ε ≠ 0)
    (hG : ∀ z w, (G (z, w)).2 = 0 ↔ w = 0) : C(Torus, Torus) :=
  ⟨fun p => ((G (p.1, ε • (p.2 : ℂ))).1,
      Manifold.CollaredDisc.direction (G (p.1, ε • (p.2 : ℂ))).2), by
    refine Continuous.prodMk (by fun_prop) ?_
    exact Manifold.CollaredDisc.contMDiffOn_direction.continuousOn.comp_continuous (by fun_prop)
      fun p => by simp [hG, hε, Circle.coe_ne_zero]⟩

variable {X : Type*} [TopologicalSpace X] {τ τ' : SolidTorus → X} {f f' : Circle × ℂ → X}
  {G : C(Circle × ℂ, Circle × ℂ)} {ε : ℝ}

/-- The boundary torus of the second tube, in the complement of the first core, is homotopic to
the first boundary torus after the map of tori. -/
theorem homotopic_torusToCompl_comp (hτ : IsTube τ) (hτ' : IsTube τ')
    (hK : tubeCore τ' = tubeCore τ) (hf : IsOpenEmbedding f) (hf' : IsOpenEmbedding f')
    (hfτ : ∀ p, τ p = f (p.1, p.2)) (hfτ' : ∀ p, τ' p = f' (p.1, p.2)) (hε : 0 < ε)
    (hfG : ∀ z w, ‖w‖ ≤ ε → f (G (z, w)) = f' (z, w))
    (hG : ∀ z w, (G (z, w)).2 = 0 ↔ w = 0) :
    ((tubeComplCongr hK).comp hτ'.torusToCompl).Homotopic
      (hτ.torusToCompl.comp (transitionTorusMap G hε.ne' hG)) := by
  have hn : ∀ q : Circle × ℂ, q.2 ≠ 0 → f q ∈ (tubeCore τ)ᶜ := fun q hq ⟨z, hz⟩ =>
    hq (congrArg Prod.snd (hf.injective ((hfτ _).symm.trans hz))).symm
  have hn' : ∀ q : Circle × ℂ, q.2 ≠ 0 → f' q ∈ (tubeCore τ)ᶜ := fun q hq => hK ▸ fun ⟨z, hz⟩ =>
    hq (congrArg Prod.snd (hf'.injective ((hfτ' _).symm.trans hz))).symm
  let R : C(Torus, ↥(tubeCore τ)ᶜ) :=
    ⟨fun p => ⟨f' (p.1, ε • (p.2 : ℂ)), hn' _ (by simp [hε.ne', Circle.coe_ne_zero])⟩,
      (hf'.continuous.comp (by fun_prop)).subtype_mk _⟩
  refine ContinuousMap.Homotopic.trans (g := R) ?_ ?_
  · have hs : ∀ t : unitInterval, 0 < (1 - (t : ℝ)) + t * ε := fun t => by
      rcases t.2.2.lt_or_eq with h | h
      · nlinarith [t.2.1]
      · rw [h]; linarith
    exact ⟨⟨⟨fun x => ⟨f' (x.2.1, ((1 - (x.1 : ℝ)) + x.1 * ε) • (x.2.2 : ℂ)),
        hn' _ (smul_ne_zero (hs x.1).ne' (Circle.coe_ne_zero _))⟩,
      (hf'.continuous.comp (by fun_prop)).subtype_mk _⟩,
      fun p => Subtype.ext (by
        simp [tubeComplCongr, IsTube.torusToCompl, SolidTorus.boundaryMap, hfτ']),
      fun p => Subtype.ext (by simp [R])⟩⟩
  · let W : Torus → Circle × ℂ := fun p => G (p.1, ε • (p.2 : ℂ))
    have hW : ∀ p, (W p).2 ≠ 0 := fun p => by simp [W, hG, hε.ne', Circle.coe_ne_zero]
    have hWc : Continuous W := by fun_prop
    have hs : ∀ (t : unitInterval) p, 0 < (1 - (t : ℝ)) + t * ‖(W p).2‖⁻¹ := fun t p => by
      have := inv_pos.2 (norm_pos_iff.2 (hW p))
      rcases t.2.2.lt_or_eq with h | h
      · nlinarith [t.2.1]
      · rw [h]; linarith
    have hfW : ∀ p : Torus, f (W p) = f' (p.1, ε • (p.2 : ℂ)) := fun p =>
      hfG _ _ (by rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hε.le])
    exact ⟨⟨⟨fun x => ⟨f ((W x.2).1, ((1 - (x.1 : ℝ)) + x.1 * ‖(W x.2).2‖⁻¹) • (W x.2).2),
        hn _ (smul_ne_zero (hs x.1 x.2).ne' (hW x.2))⟩, by
      refine (hf.continuous.comp (Continuous.prodMk (by fun_prop) ?_)).subtype_mk _
      exact ((continuous_const.sub (by fun_prop)).add ((show Continuous fun x : unitInterval ×
        Torus => (x.1 : ℝ) by fun_prop).mul ((hWc.comp continuous_snd).snd.norm.inv₀
          fun x => norm_ne_zero_iff.2 (hW x.2)))).smul (hWc.comp continuous_snd).snd⟩,
      fun p => Subtype.ext (by simp [R, hfW]),
      fun p => Subtype.ext (by
        have hd := Manifold.CollaredDisc.coe_direction (hW p)
        show f ((W p).1, ((1 - 1 : ℝ) + 1 * ‖(W p).2‖⁻¹) • (W p).2) = τ _
        rw [sub_self, zero_add, one_mul, ← hd, hfτ]
        rfl)⟩⟩

/-- The first coordinate of the map of tori follows the core. -/
theorem homotopic_fst_transitionTorusMap (hε : ε ≠ 0) (hG : ∀ z w, (G (z, w)).2 = 0 ↔ w = 0) :
    (ContinuousMap.fst.comp (transitionTorusMap G hε hG)).Homotopic
      ((⟨fun z => (G (z, 0)).1, by fun_prop⟩ : C(Circle, Circle)).comp ContinuousMap.fst) :=
  ⟨⟨⟨fun x => (G (x.2.1, ((1 - (x.1 : ℝ)) * ε) • (x.2.2 : ℂ))).1, by fun_prop⟩,
    fun p => by simp [transitionTorusMap], fun p => by simp⟩⟩

end Canon
