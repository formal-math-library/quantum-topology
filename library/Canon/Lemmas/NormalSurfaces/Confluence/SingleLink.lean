/-
A single link admits no band that joins keeping spheres.
-/
import Canon.Lemmas.NormalSurfaces.Pattern.BandEnds
import Canon.Lemmas.NormalSurfaces.Pattern.BandMove
import Canon.Lemmas.NormalSurfaces.Pattern.Coordinates

/-!
# A single link

On one curve of a closed open state two crossings of one face are the two ends of one arc
(`NormalSurfaces.State.eq_or_eq_endFlip_of_sameCurve`).  So with a single component no two arcs of
a face are joinable (`NormalSurfaces.State.not_joinable_of_numComponents_eq_one`), while a band
in either direction pairs the crossings of some arc otherwise
(`NormalSurfaces.State.IsBandAt.exists_endPermOf_ne`).
-/

open NormalSurface StateCircles

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q R : State g N}

/-- **A curve of a closed open state has one arc in a face.** -/
theorem eq_or_eq_endFlip_of_sameCurve (hc : Q.IsClosed) (ho : Q.IsOpen) {φ ψ : Q.Crossing}
    (h : circleSetoid Q.endPerm Q.sidePerm φ ψ) (hf : ψ.face = φ.face) :
    ψ = φ ∨ ψ = φ.endFlip := by
  have hn := hasNoReturn_of_isClosed_of_isOpen hc ho
  have ht : ψ.tetrahedron = φ.tetrahedron := (conn_of_sameCurve h).1
  have key : ∀ {χ ω : Q.Crossing} {p q : Fin 4}, circleSetoid Q.endPerm Q.sidePerm χ ω →
      ω.face = χ.face → χ.OnEdge p q → ω.OnEdge p q → ω = χ := fun {χ ω p q} e hf hχ hω =>
    hω.eq_of_switchIndex hχ (conn_of_sameCurve e).1 hf
      (switchIndex_eq_of_sameCurve hc ho e hχ hω).symm
  obtain ⟨b, c, hb⟩ := φ.exists_isArcEnd hn
  obtain ⟨b', c', hb'⟩ := ψ.exists_isArcEnd hn
  obtain ⟨h₁, h₂, h₃⟩ := fourthCorner_ne φ.face b c hb.1.face_ne.1 hb.1.face_ne.2 hb.1.1
  obtain ⟨h₁', h₂', h₃'⟩ := fourthCorner_ne ψ.face b' c' hb'.1.face_ne.1 hb'.1.face_ne.2 hb'.1.1
  obtain ⟨he, -⟩ := hb.endFlip hn h₁.symm h₂.symm h₃.symm
  obtain ⟨he', -⟩ := hb'.endFlip hn h₁'.symm h₂'.symm h₃'.symm
  have e₁ := circleSetoid_apply_left Q.endPerm Q.sidePerm φ
  have e₂ := circleSetoid_apply_left Q.endPerm Q.sidePerm ψ
  have hfφ : φ.endFlip.face = φ.face := φ.isOtherEnd_endFlip.2.2.1
  have hfψ : ψ.endFlip.face = ψ.face := ψ.isOtherEnd_endFlip.2.2.1
  -- three corners lie in the face, so two edges at corners meet
  obtain hb₁ | hb₂ | hb₃ : b' = b ∨ b' = c ∨ b' = fourthCorner φ.face b c :=
    (by decide : ∀ a b c x : Fin 4, a ≠ b → a ≠ c → b ≠ c → x ≠ a →
      x = b ∨ x = c ∨ x = fourthCorner a b c) _ _ _ _ hb.1.face_ne.1 hb.1.face_ne.2 hb.1.1
      (hf ▸ hb'.1.face_ne.1.symm)
  · subst hb₁
    obtain rfl | rfl : c' = c ∨ c' = fourthCorner φ.face b' c := by
      have := (by decide : ∀ a b c x : Fin 4, a ≠ b → a ≠ c → b ≠ c → x ≠ a → x ≠ b →
        x = c ∨ x = fourthCorner a b c) _ _ _ c' hb.1.face_ne.1 hb.1.face_ne.2 hb.1.1
        (hf ▸ hb'.1.face_ne.2.symm) hb'.1.1.symm
      exact this
    · exact Or.inl (key h hf hb.1 hb'.1)
    · exact Or.inr (key (Setoid.trans' _ (Setoid.symm' _ e₁) h) (hf.trans hfφ.symm) he.1 hb'.1)
  · subst hb₂
    obtain rfl | rfl : c' = b ∨ c' = fourthCorner φ.face b b' := by
      have := (by decide : ∀ a b c x : Fin 4, a ≠ b → a ≠ c → b ≠ c → x ≠ a → x ≠ c →
        x = b ∨ x = fourthCorner a b c) _ _ _ c' hb.1.face_ne.1 hb.1.face_ne.2 hb.1.1
        (hf ▸ hb'.1.face_ne.2.symm) hb'.1.1.symm
      exact this
    · exact Or.inl (key h hf hb.1 hb'.1.symm)
    · have hfc : fourthCorner ψ.face b' (fourthCorner φ.face b b') = b := by
        rw [hf]
        exact (by decide : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
          fourthCorner a c (fourthCorner a b c) = b) _ _ _ hb.1.face_ne.1 hb.1.face_ne.2 hb.1.1
      rw [hfc] at he'
      have := key (Setoid.trans' _ h e₂) (hfψ.trans hf) hb.1 he'.1.symm
      refine Or.inr ?_
      rw [← this]
      exact ψ.endFlip_endFlip.symm
  · subst hb₃
    obtain rfl | rfl : c' = b ∨ c' = c := by
      have := (by decide : ∀ a b c x : Fin 4, a ≠ b → a ≠ c → b ≠ c → x ≠ a →
        x ≠ fourthCorner a b c → x = b ∨ x = c) _ _ _ c' hb.1.face_ne.1 hb.1.face_ne.2 hb.1.1
        (hf ▸ hb'.1.face_ne.2.symm) hb'.1.1.symm
      exact this
    · exact Or.inr
        (key (Setoid.trans' _ (Setoid.symm' _ e₁) h) (hf.trans hfφ.symm) he.1 hb'.1.symm)
    · have hfc : fourthCorner ψ.face (fourthCorner φ.face b c') c' = b := by
        rw [hf]
        exact (by decide : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
          fourthCorner a (fourthCorner a b c) c = b) _ _ _ hb.1.face_ne.1 hb.1.face_ne.2 hb.1.1
      rw [hfc] at he'
      have := key (Setoid.trans' _ (Setoid.trans' _ (Setoid.symm' _ e₁) h) e₂)
        (hfψ.trans (hf.trans hfφ.symm)) he.1 he'.1.symm
      exact Or.inl (Q.endPerm.injective this)

/-- **With one component, different arcs of a face of a closed open state are not joinable.** -/
theorem not_joinable_of_numComponents_eq_one [Finite τ] (hc : Q.IsClosed) (ho : Q.IsOpen)
    (h1 : Q.numComponents = 1) {φ ψ : Q.Crossing} (hf : ψ.face = φ.face) (hne : ψ ≠ φ)
    (hne' : ψ ≠ φ.endFlip) : ¬Joinable φ ψ := by
  rintro (h | h)
  · exact (eq_or_eq_endFlip_of_sameCurve hc ho h hf).elim hne hne'
  · have := (Nat.card_eq_one_iff_unique.1 h1).1
    exact h (Quotient.exact (Subsingleton.elim (Quotient.mk _ φ) (Quotient.mk _ ψ)))

/-- **A band changes the ends in its face.** -/
theorem IsBandAt.exists_endPermOf_ne {f : τ × Fin 4} {p r : Point N} (h : IsBandAt Q R f p r) :
    ∃ φ : Q.Crossing, φ.faceSlot = f ∧ endPermOf h.pts_eq φ ≠ Q.endPerm φ := by
  obtain ⟨φ, ψ, -, -, -, -, -, hb⟩ := h.exists_isBandBy
  have hψ : ψ.faceSlot = φ.faceSlot := Prod.ext hb.tetrahedron_eq hb.face_eq
  have hne : endPermOf h.pts_eq φ ≠ Q.endPerm φ := fun e => by
    have hn := φ.isOtherEnd_endFlip.2.2.2.1
    rcases hb.band.endPermOf_eq_of_facing (φ := φ) rfl hψ hb.band.rel_left hb.band.rel_right
      hb.facing with e' | e'
    · rw [show φ.endFlip = ψ from e.symm.trans e'] at hn
      exact hb.band.not_rel hn
    · rw [show φ.endFlip = ψ.endFlip from e.symm.trans e'] at hn
      have hψ' := ψ.isOtherEnd_endFlip.2.2.2.1
      rw [hb.tetrahedron_eq, hb.face_eq] at hψ'
      exact hb.band.not_rel (Q.rel_trans _ _ _ _ hn (Q.rel_symm _ _ _ hψ'))
  by_cases h₁ : φ.faceSlot = f
  · exact ⟨φ, h₁, hne⟩
  by_cases h₂ : φ.faceSlot = g.partner f
  · refine ⟨Q.sheetPerm φ, ?_, fun e => hne (Q.sheetPerm.injective ?_)⟩
    · show g.partner φ.faceSlot = f
      rw [h₂, g.partner_partner]
    · rw [← endPermOf_sheetPerm, e]
      exact Q.isFlagSurface.comm φ
  · refine absurd ?_ hb.band.not_rel
    show Q.rel φ.faceSlot φ.near ψ.near
    rw [← h.rel_eq φ.faceSlot h₁ h₂]
    exact (hb.band.rel_iff _ _).2 (Or.inr (Or.inl ⟨hb.band.rel_left, hb.band.rel_right⟩))

/-- A band in either direction changes the ends of the first state in its face. -/
theorem exists_endPermOf_ne_of_band {f : τ × Fin 4} {p r : Point N}
    (h : IsBandAt Q R f p r ∨ IsBandAt R Q f p r) (hpts : R.pts = Q.pts) :
    ∃ φ : Q.Crossing, φ.faceSlot = f ∧ endPermOf hpts φ ≠ Q.endPerm φ := by
  rcases h with h | h
  · exact h.exists_endPermOf_ne
  · obtain ⟨φ, hφ, hne⟩ := h.exists_endPermOf_ne
    refine ⟨(crossingCongr hpts).symm φ, hφ, fun e => hne ?_⟩
    exact (congrArg (crossingCongr hpts) e).symm

end NormalSurfaces.State
