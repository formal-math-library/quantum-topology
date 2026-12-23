/-
Signs of discs that are carried along two paths of structures, one after the other.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.FormTamed.CarriedOver
import Canon.Lemmas.StatementNotions.SignedPerturbation.CarriedSystems

/-!
# Signs carried along joined paths

Two paths of structures on manifolds that are identified by a diffeomorphism are joined to one path.
If the signs are carried along the joined path over some representative of a class of discs, and
along one of the two paths over every representative, then they are carried along the other one.

## Main results

* `RefinedNotions.SignedNaturality.CarriesSignOver.fst_of_joined`,
  `RefinedNotions.SignedNaturality.CarriesSignOver.snd_of_joined`: the first and the second path.
* `RefinedNotions.SignedNaturality.CarriesSignOver.of_joinedPath`,
  `RefinedNotions.SignedNaturality.CarriesSignOver.of_joinedPath_refl`: the other path lies in a system
  of orientations.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.ModuliTransport SingularInstanton FloerAnalysis.Orientation
open FarFloer.Sutured FurtherProofs.ContactClass

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ} {X X' X'' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] [TopologicalSpace X''] [ChartedSpace (Fin d → ℂ) X'']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X''] {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'}
  {Ψ : X' ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X''}
  {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {L' : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}

section Joined

variable (hi : Intertwines Φ (L 1) (L' 0))
include hi

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- Both paths have Fredholm operators when the joined one has. -/
theorem IsRealisedPath.of_joinedPath {r : StripRep d X}
    (h : IsRealisedPath fun τ => r.operator (joinedPath Φ L L' τ)) :
    IsRealisedPath (fun τ => r.operator (L τ)) ∧
      IsRealisedPath fun τ => (pushRep Φ r).operator (L' τ) := by
  obtain ⟨K, hc, hK⟩ := h.comp (e := fun τ => τ / 2) (by fun_prop) fun τ hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  obtain ⟨K', hc', hK'⟩ := h.comp (e := fun τ => (1 + τ) / 2) (by fun_prop) fun τ hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hback : ∀ τ, Intertwines Φ (carriedPath Φ.symm (L' τ)) (L' τ) := fun τ =>
    (intertwines_carriedPath Φ.symm (L' τ)).symm
  refine ⟨⟨K, hc, fun τ hτ => ?_⟩, K', hc', fun τ hτ => ?_⟩
  · have e : joinedPath Φ L L' (τ / 2) = L τ := by
      rw [joinedPath, if_pos (by linarith [hτ.2]), mul_div_cancel₀ _ two_ne_zero]
    have h' := hK τ hτ
    simp only [e] at h'
    exact h'
  · have e : r.operator (joinedPath Φ L L' ((1 + τ) / 2)) = (pushRep Φ r).operator (L' τ) := by
      by_cases h0 : τ = 0
      · rw [joinedPath, if_pos (by linarith), mul_div_cancel₀ _ two_ne_zero, h0, add_zero,
          operator_pushRep hi r]
      · have hpos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm h0)
        rw [joinedPath, if_neg (by intro hc; linarith), mul_div_cancel₀ _ two_ne_zero,
          add_sub_cancel_left, operator_pushRep (hback τ) r]
    have h' := hK' τ hτ
    simp only [e] at h'
    exact h'

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')}
  {𝒥'' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'')} {Tα Tβ : Set X} {Tα' Tβ' : Set X'}
  {Tα'' Tβ'' : Set X''} {o : CoherentOrientation 𝒥 Tα Tβ} {o' : CoherentOrientation 𝒥' Tα' Tβ'}
  {o'' : CoherentOrientation 𝒥'' Tα'' Tβ''} {J'' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X''}
  {x y : ↥(Tα ∩ Tβ)} {x' y' : ↥(Tα' ∩ Tβ')} {x'' y'' : ↥(Tα'' ∩ Tβ'')}
  {φ : WhitneyClass Tα Tβ (x : X) y} {φ' : WhitneyClass Tα' Tβ' (x' : X') y'}
  {φ'' : WhitneyClass Tα'' Tβ'' (x'' : X'') y''}
  (h : CarriesSignOver o o'' (joinedPath Φ L L') (Φ.trans Ψ) J'' φ φ'')
  (hφ : ∀ r : StripRep d X, r.IsOver φ → (pushRep Φ r).IsOver φ')
include h hφ

/-- **The first path** carries the signs over some representative when the joined path does and the
second one carries them over all. -/
theorem CarriesSignOver.fst_of_joined
    (h' : ∀ r : StripRep d X', r.IsOver φ' → ∀ (f g : StripBorder d) (σ : ℤ),
      f.IsFraming (r.operator (L' 0)) (stripSections d) (stripTargets d) (stripForms d) →
      g.IsFraming (r.operator (L' 1)) (stripSections d) (stripTargets d) (stripForms d) →
      TransportSign (fun τ => r.operator (L' τ)) (stripSections d) (stripTargets d) (stripForms d)
        f g σ → o''.sign φ'' J'' (pushRep Ψ r) g = σ * o'.sign φ' (L' 0) r f) :
    CarriesSignOver o o' L Φ (L' 0) φ φ' := by
  obtain ⟨r, hr, hD, hs⟩ := h
  obtain ⟨h₁, h₂⟩ := hD.of_joinedPath hi
  refine ⟨r, hr, h₁, fun f g σ hf hg hσ => ?_⟩
  obtain ⟨K, -, hK⟩ := id h₂
  obtain ⟨b, hb⟩ := (realisation d).exists_framing (hK 1 (right_mem_Icc.2 zero_le_one)).1
    (hK 1 (right_mem_Icc.2 zero_le_one)).2
  obtain ⟨σ', hσ'⟩ := h₂.exists_transportSign g b
  have hg' := hg
  rw [← operator_pushRep hi r] at hg'
  have hlin := fun t ht => (hσ'.1 t ht).isLinearMap (U0 := sectionSubmodule d)
  have hu := (TransportSign.isUnit (U0 := sectionSubmodule d) (T0 := targetSubmodule d) hlin hσ' hg'
    hb).ne_zero
  have e := hs f b _ (joinedPath_zero (Φ := Φ) (L := L) (L' := L') ▸ hf) ?_
    (transportSign_joinedPath hi hg hσ hσ')
  · rw [pushRep_trans, h' _ (hφ r hr) g b σ' hg' hb hσ', joinedPath_zero] at e
    exact mul_left_cancel₀ hu (e.trans (by ring))
  · have hback : Intertwines Φ (carriedPath Φ.symm (L' 1)) (L' 1) :=
      (intertwines_carriedPath Φ.symm (L' 1)).symm
    rwa [joinedPath_one, ← operator_pushRep hback r]

/-- **The second path** carries the signs over some representative when the joined path does and the
first one carries them over all. -/
theorem CarriesSignOver.snd_of_joined
    (h' : ∀ r : StripRep d X, r.IsOver φ → ∀ (f g : StripBorder d) (σ : ℤ),
      f.IsFraming (r.operator (L 0)) (stripSections d) (stripTargets d) (stripForms d) →
      g.IsFraming (r.operator (L 1)) (stripSections d) (stripTargets d) (stripForms d) →
      TransportSign (fun τ => r.operator (L τ)) (stripSections d) (stripTargets d) (stripForms d)
        f g σ → o'.sign φ' (L' 0) (pushRep Φ r) g = σ * o.sign φ (L 0) r f) :
    CarriesSignOver o' o'' L' Ψ J'' φ' φ'' := by
  obtain ⟨r, hr, hD, hs⟩ := h
  obtain ⟨h₁, h₂⟩ := hD.of_joinedPath hi
  refine ⟨pushRep Φ r, hφ r hr, h₂, fun g b σ hg hb hσ => ?_⟩
  obtain ⟨K, -, hK⟩ := id h₁
  obtain ⟨f, hf⟩ := (realisation d).exists_framing (hK 0 (left_mem_Icc.2 zero_le_one)).1
    (hK 0 (left_mem_Icc.2 zero_le_one)).2
  obtain ⟨σ', hσ'⟩ := h₁.exists_transportSign f g
  have hg' := hg
  rw [operator_pushRep hi r] at hg'
  have e := hs f b _ (joinedPath_zero (Φ := Φ) (L := L) (L' := L') ▸ hf) ?_
    (transportSign_joinedPath hi hg' hσ' hσ)
  · rw [pushRep_trans, joinedPath_zero] at e
    rw [e, h' r hr f g σ' hf hg' hσ']
    ring
  · have hback : Intertwines Φ (carriedPath Φ.symm (L' 1)) (L' 1) :=
      (intertwines_carriedPath Φ.symm (L' 1)).symm
    rwa [joinedPath_one, ← operator_pushRep hback r]

end Joined

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')} {Tα Tβ : Set X} {Tα' Tβ' : Set X'}
  {o : CoherentOrientation 𝒥 Tα Tβ} {o' : CoherentOrientation 𝒥' Tα' Tβ'} {x y : ↥(Tα ∩ Tβ)}
  {x' y' : ↥(Tα' ∩ Tβ')} {φ : WhitneyClass Tα Tβ (x : X) y}
  {φ' : WhitneyClass Tα' Tβ' (x' : X') y'}

/-- The first path carries the signs when the second one lies in the system on the other side. -/
theorem CarriesSignOver.of_joinedPath (h : CarriesSignOver o o' (joinedPath Φ L L') Φ (L' 1) φ φ')
    (hφ : ∀ r : StripRep d X, r.IsOver φ → (pushRep Φ r).IsOver φ')
    (hL : ∀ τ ∈ Icc (0 : ℝ) 1, L' τ ∈ 𝒥') (hc : ContinuousOn L' (Icc 0 1))
    (hi : Intertwines Φ (L 1) (L' 0)) : CarriesSignOver o o' L Φ (L' 0) φ φ' :=
  CarriesSignOver.fst_of_joined (Ψ := Diffeomorph.refl _ _ _) hi h hφ fun r hr f g σ hf hg hσ => by
    rw [StatementNotions.pushRep_refl]
    exact o'.sign_transport φ' L' (fun _ => r) f g σ (fun τ hτ => ⟨hL τ hτ, hr⟩) hc
      (isContinuousFamily_const hr) hf hg hσ

/-- The second path carries the signs when the first one lies in the system on the first side. -/
theorem CarriesSignOver.of_joinedPath_refl {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}
    (h : CarriesSignOver o o' (joinedPath (Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) X ∞) K L) Φ J' φ φ')
    (hK : ∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒥) (hc : ContinuousOn K (Icc 0 1)) (h1 : K 1 = L 0) :
    CarriesSignOver o o' L Φ J' φ φ' :=
  CarriesSignOver.snd_of_joined (h1 ▸ StatementNotions.intertwines_refl (K 1)) h
    (fun r hr => (StatementNotions.pushRep_refl r).symm ▸ hr) fun r hr f g σ hf hg hσ => by
    rw [StatementNotions.pushRep_refl, ← h1]
    exact o.sign_transport φ K (fun _ => r) f g σ (fun τ hτ => ⟨hK τ hτ, hr⟩) hc
      (isContinuousFamily_const hr) hf hg hσ

end RefinedNotions.SignedNaturality

end
