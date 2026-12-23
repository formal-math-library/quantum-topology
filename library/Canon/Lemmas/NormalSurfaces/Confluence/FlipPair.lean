/-
Two states related by a slide descend alike.
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Bigons
import Canon.Lemmas.NormalSurfaces.Confluence.EndFlip
import Canon.Lemmas.NormalSurfaces.Confluence.SingleLink
import Canon.Lemmas.NormalSurfaces.Confluence.Slide
import Canon.Lemmas.NormalSurfaces.Pattern.Coordinates

/-!
# The two sides of a slide

Without returning arcs the arcs of a state are determined by its coloured points, and a band
changes arcs.  So one of two states related by a flip has a bigon, and both reduce to the state
that its fill gives.  Together with moved ends: two states related by a slide descend to linked
states below them, or both are final with one label.

* `NormalSurfaces.State.endPermOf_eq_of_hasNoReturn`: the arcs are determined.
* `NormalSurfaces.State.Flip.exists_bigonFill`: a flip has a bigon at one of its ends.
* `NormalSurfaces.State.Slide.exists_descent`: both states descend alike.
-/

open Relation NormalSurface StateCircles

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q R : State g N}

/-- **Without returning arcs the arcs are determined by the coloured points.** -/
theorem endPermOf_eq_of_hasNoReturn (h : R.pts = Q.pts) (hQ : Q.HasNoReturn) (hR : R.HasNoReturn)
    (φ : Q.Crossing) : endPermOf h φ = Q.endPerm φ := by
  have hsw : R.switchesBefore = Q.switchesBefore := by
    have e : R.IsSwitch = Q.IsSwitch := by
      funext t p q j
      unfold IsSwitch
      rw [h]
    funext t p q j
    unfold switchesBefore
    congr 1
    rw [e]
  have hidx : ∀ (χ : Q.Crossing) (p q : Fin 4),
      (crossingCongr h χ).switchIndex p q = χ.switchIndex p q := fun χ p q => by
    unfold Crossing.switchIndex
    rw [hsw]
    rfl
  have harc : R.arcCount = Q.arcCount := by
    funext t a b
    simp only [arcCount, switchCount, hsw]
  obtain ⟨b, c, hb⟩ := φ.exists_isArcEnd hQ
  have hb' : (crossingCongr h φ).IsArcEnd b c := ⟨hb.1, by
    rw [hidx, harc]
    exact hb.2⟩
  obtain ⟨h₁, h₂, h₃⟩ := fourthCorner_ne φ.face b c hb.1.face_ne.1 hb.1.face_ne.2 hb.1.1
  obtain ⟨he, hi⟩ := hb.endFlip hQ h₁.symm h₂.symm h₃.symm
  obtain ⟨he', hi'⟩ := hb'.endFlip hR h₁.symm h₂.symm h₃.symm
  obtain ⟨-, ht, hf, -⟩ := φ.isOtherEnd_endFlip
  obtain ⟨-, ht', hf', -⟩ := (crossingCongr h φ).isOtherEnd_endFlip
  apply (crossingCongr h).injective
  rw [crossingCongr_endPermOf]
  have he'' : (crossingCongr h (Q.endPerm φ)).OnEdge b (fourthCorner φ.face b c) := he.1
  exact (he''.eq_of_switchIndex he'.1 (ht.trans ht'.symm) (hf.trans hf'.symm) (by
    rw [hidx, show Q.endPerm φ = φ.endFlip from rfl, hi, hi', hidx])).symm

/-- **A flip has a bigon at one of its ends.** -/
theorem Flip.exists_bigonFill (h : Flip Q R) : ∃ S, BigonFill Q S ∨ BigonFill R S := by
  by_contra hne
  simp only [not_exists, not_or] at hne
  obtain ⟨f, p, r, hband, -⟩ := h.exists_band
  obtain ⟨φ, -, hφ⟩ := exists_endPermOf_ne_of_band hband h.pts_eq
  refine hφ (endPermOf_eq_of_hasNoReturn h.pts_eq ?_ ?_ φ) <;> by_contra hret <;>
    obtain ⟨S, hS⟩ := exists_bigonFill_of_not_hasNoReturn hret
  exacts [(hne S).1 hS, (hne S).2 hS]

/-- **Two states related by a slide descend to linked states below them**, or both are final with
one label, for every label that moved ends keep. -/
theorem Slide.exists_descent [Finite τ] {C : Type*} {label : State g N → C}
    (hrev : g.HasNoReversedEdge) (hlabel : ∀ (A : State g N) (P : τ → Set (Point N))
      (hA : A.IsEndMove P), label (A.fill P hA.1) = label A)
    (hQ : Q.IsSpherical) (h : Slide Q R) :
    ∃ A B, ReflTransGen Reduction Q A ∧ ReflTransGen Reduction R B ∧
      ((A.weight < Q.weight ∧ B.weight < Q.weight ∧ LinkedBelow Q.weight A B) ∨
        (Confluence.IsFinal Reduction A ∧ Confluence.IsFinal Reduction B ∧
          label A = label B)) := by
  rcases h with h | ⟨P, hP, rfl⟩
  · obtain ⟨S, hS | hS⟩ := h.exists_bigonFill
    · have hQS : Reduction Q S := ⟨Q, Or.inl rfl, hS⟩
      exact ⟨S, S, .single hQS, .single ⟨Q, Or.inr h.symm, hS⟩,
        Or.inl ⟨hQS.weight_lt, hQS.weight_lt, EqvGen.refl S⟩⟩
    · have hQS : Reduction Q S := ⟨R, Or.inr h, hS⟩
      exact ⟨S, S, .single hQS, .single ⟨R, Or.inl rfl, hS⟩,
        Or.inl ⟨hQS.weight_lt, hQS.weight_lt, EqvGen.refl S⟩⟩
  · exact hP.exists_descent_reduction (fun A P' hA => Or.inr ⟨P', hA, rfl⟩) hrev hQ
      (hlabel Q P hP)

end NormalSurfaces.State
