/-
States without bigons have no returning arcs.
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Bands
import Canon.Lemmas.NormalSurfaces.Pattern.FaceArcs

/-!
# Innermost returning arcs

An arc that returns to its edge encloses, on that edge, the ends of arcs that return there as
well.  An innermost one runs between two neighbouring switches, so it closes a bigon of one of
the two sides: a state without bigons has no returning arcs
(`NormalSurfaces.State.hasNoReturn_of_forall_not_isBigon`).
-/

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q : State g N}

/-- Between neighbouring switches the colour is constant. -/
theorem mem_iff_of_forall_not_isSwitch {t : τ} {p q : Fin 4} (hpq : p ≠ q) {i k : ℕ} (hik : i ≤ k)
    (hk : k ≤ N + 1) (h : ∀ l, i ≤ l → l < k → ¬Q.IsSwitch t p q l) {x y : Point N}
    (hx : x.OnEdge p q) (hy : y.OnEdge p q) (hxi : x.1 q = i) (hyk : y.1 q = k) :
    x ∈ Q.pts t ↔ y ∈ Q.pts t := by
  induction k, hik using Nat.le_induction generalizing y with
  | base => rw [Point.eq_of_edge hpq hx hy (hxi.trans hyk.symm)]
  | succ k hik ih =>
    obtain ⟨z, hz, hzk⟩ := Point.exists_onEdge (N := N) hpq (show k ≤ N + 1 by omega)
    refine (ih (by omega) (fun l h₁ h₂ => h l h₁ (by omega)) hz hzk).trans ?_
    by_contra hne
    exact h k hik (Nat.lt_succ_self k) ⟨z, y, hz, hy, hzk, hyk, hne⟩

/-- An arc with both ends on one edge, lower end first, closes a bigon of one of the sides or
encloses an arc of the same kind with nearer ends. -/
theorem exists_bigon_of_return {φ : Q.Crossing} {s : Fin 3}
    (h₁ : φ.OnEdge (φ.face.succAbove s) (φ.face.succAbove (s + 1)))
    (h₂ : φ.endFlip.OnEdge (φ.face.succAbove s) (φ.face.succAbove (s + 1)))
    (hlt : φ.position (φ.face.succAbove (s + 1)) < φ.endFlip.position (φ.face.succAbove (s + 1))) :
    ∃ f x y, Q.IsBigon f x y ∨ Q.dual.IsBigon f x y := by
  induction hd : φ.endFlip.position (φ.face.succAbove (s + 1)) -
    φ.position (φ.face.succAbove (s + 1)) using Nat.strong_induction_on generalizing φ s with
  | _ d ih =>
    obtain ⟨-, hψt, hψa, hrel, hdual⟩ := φ.isOtherEnd_endFlip
    set a := φ.face with ha
    set p := a.succAbove s
    set q := a.succAbove (s + 1)
    by_cases hsw : ∃ l, φ.position q < l ∧ l < φ.endFlip.position q ∧
        Q.IsSwitch φ.tetrahedron p q l
    · -- an arc inside returns as well
      obtain ⟨l, hl₁, hl₂, hl⟩ := hsw
      obtain ⟨ω, hωt, hωa, hωe, hωi⟩ := Q.exists_crossing φ.tetrahedron h₁.1 h₁.face_ne.1
        h₁.face_ne.2 hl.switchesBefore_lt
      have hωl : ω.position q = l := by
        have h := hωt ▸ hωe.isSwitch
        unfold Crossing.switchIndex at hωi
        rw [hωt] at hωi
        exact h.eq_of_switchesBefore hl hωi
      obtain ⟨-, hωt', hωa', -, -⟩ := ω.isOtherEnd_endFlip
      obtain ⟨s', hs'⟩ := ω.endFlip.exists_side
      rw [hωa', hωa] at hs'
      have hne₁ : ω ≠ φ := fun e => by rw [e] at hωl; omega
      have hne₂ : ω ≠ φ.endFlip := fun e => by rw [e] at hωl; omega
      have hpos : ∀ {χ : Q.Crossing} {i : Fin 3},
          χ.OnEdge (a.succAbove i) (a.succAbove (i + 1)) →
            χ.position (a.succAbove (i + 1)) ≤ N := fun h => h.isSwitch.le
      have hinj : ∀ {χ χ' : Q.Crossing} {i i' : Fin 3}, χ.tetrahedron = χ'.tetrahedron →
          χ.face = χ'.face → χ.OnEdge (a.succAbove i) (a.succAbove (i + 1)) →
          χ'.OnEdge (a.succAbove i') (a.succAbove (i' + 1)) →
          (N + 1) * i.val + χ.position (a.succAbove (i + 1)) =
            (N + 1) * i'.val + χ'.position (a.succAbove (i' + 1)) → χ = χ' := by
        intro χ χ' i i' e e' hi hi' he
        have hb := hpos hi
        have hb' := hpos hi'
        obtain rfl : i = i' := by
          obtain rfl | rfl | rfl := fin3_cases i
          all_goals
            obtain rfl | rfl | rfl := fin3_cases i'
            all_goals first
              | rfl
              | (exfalso; simp at he hb hb'; omega)
        refine hi.eq_of_switchIndex hi' e e' ?_
        unfold Crossing.switchIndex
        rw [e, Nat.add_left_cancel he]
      have hωω : ω.endFlip ≠ φ := fun e => hne₂ (by rw [← e, Crossing.endFlip_endFlip])
      have hωω' : ω.endFlip ≠ φ.endFlip := fun e => hne₁ (by
        rw [← φ.endFlip_endFlip, ← e, Crossing.endFlip_endFlip])
      have e₂ := fun e => hωω (hinj (hωt'.trans hωt).symm (hωa'.trans hωa).symm h₁ hs' e).symm
      have e₄ := fun e => hωω' (hinj (hψt.trans (hωt'.trans hωt).symm)
        (hψa.trans (hωa'.trans hωa).symm) h₂ hs' e).symm
      have H := Crossing.sameSide_places (φ := φ) (a := a) rfl rfl hωt hωa hne₁ hne₂ (i := s)
        (i' := s) (j := s) (j' := s') h₁ h₂ hωe hs' rfl rfl rfl rfl
        (fun e => hne₁ (hinj hωt.symm hωa.symm h₁ hωe e).symm) e₂
        (fun e => hne₂ (hinj (hψt.trans hωt.symm) (hψa.trans hωa.symm) h₂ hωe e).symm) e₄
      have hp₁ := hpos h₂
      have hp₂ := hpos hs'
      obtain ⟨hs, hb₁, hb₂⟩ : s' = s ∧ φ.position q < ω.endFlip.position q ∧
          ω.endFlip.position q < φ.endFlip.position q := by
        simp only [show q = a.succAbove (s + 1) from rfl] at H hl₁ hl₂ hp₁ hp₂ hωl ⊢
        obtain rfl | rfl | rfl := fin3_cases s
        all_goals
          obtain rfl | rfl | rfl := fin3_cases s'
          all_goals (simp [SameSide] at H hl₁ hl₂ hp₁ hp₂ hωl e₂ e₄ ⊢; omega)
      subst s'
      have hne : l ≠ ω.endFlip.position q := fun e => ω.isOtherEnd_endFlip.1
        (hinj hωt' hωa' hs' hωe (by rw [hωl, e])).symm.symm
      rcases hne.lt_or_gt with e | e
      · refine ih (ω.endFlip.position q - l) (by omega) (φ := ω) (s := s) (by rw [hωa]; exact hωe)
          (by rw [hωa]; exact hs') (by rw [hωa, hωl]; exact e) ?_
        rw [hωa, hωl]
      · have hf : ω.endFlip.face = a := hωa'.trans hωa
        refine ih (l - ω.endFlip.position q) (by omega) (φ := ω.endFlip) (s := s)
          (by rw [hf]; exact hs') (by rw [hf, Crossing.endFlip_endFlip]; exact hωe)
          (by rw [hf, Crossing.endFlip_endFlip, hωl]; exact e) ?_
        rw [hf, Crossing.endFlip_endFlip, hωl]
    · -- the switches are neighbours
      push Not at hsw
      have hj := h₁.step
      have hk := h₂.step
      have hb := h₂.isSwitch.le
      unfold Crossing.position at hlt hsw hb
      have colour : ∀ {x y : Point N}, x.OnEdge p q → y.OnEdge p q →
          min (φ.near.1 q) (φ.far.1 q) < x.1 q → x.1 q ≤ y.1 q →
            y.1 q ≤ min (φ.endFlip.near.1 q) (φ.endFlip.far.1 q) →
              (x ∈ Q.pts φ.tetrahedron ↔ y ∈ Q.pts φ.tetrahedron) := fun {x y} hx hy h h' h'' =>
        mem_iff_of_forall_not_isSwitch h₁.1 h' (by omega)
          (fun l l₁ l₂ => hsw l (by omega) (by omega)) hx hy rfl rfl
      have hnY : φ.endFlip.near ∈ Q.pts φ.tetrahedron := hψt ▸ φ.endFlip.near_mem
      have hfX : φ.endFlip.far ∉ Q.pts φ.tetrahedron := hψt ▸ φ.endFlip.far_notMem
      obtain ⟨m, hm, hmq⟩ := Point.exists_onEdge (N := N) h₁.1
        (show min (φ.near.1 q) (φ.far.1 q) + 1 ≤ N + 1 by omega)
      have btw : ∀ {x y z : Point N}, Point.StrictBetween x z y → x.OnEdge p q → y.OnEdge p q →
          x.1 q < y.1 q → z.OnEdge p q ∧ x.1 q < z.1 q ∧ z.1 q < y.1 q := by
        rintro x y z ⟨u, v, huv, h0, hxz, hzy⟩ hx hy hxy
        have hz : z.OnEdge p q := fun c hcp hcq => by
          by_contra hc
          have hcu : c = u ∨ c = v := by
            by_contra hc'
            push Not at hc'
            exact hc (h0 c hc'.1 hc'.2).2.1
          rcases hcu with rfl | rfl
          · have := Point.weight_add huv fun d hd hd' => (h0 d hd hd').1
            have := Point.weight_add huv fun d hd hd' => (h0 d hd hd').2.2
            have := hx c hcp hcq
            have := hy c hcp hcq
            omega
          · have := hx c hcp hcq
            have := hy c hcp hcq
            omega
        refine ⟨hz, ?_⟩
        have := hz.add_eq h₁.1
        have := hx.add_eq h₁.1
        have := hy.add_eq h₁.1
        rcases (show v = p ∨ v = q by
          by_contra hv
          push Not at hv
          have := hy v hv.1 hv.2
          omega) with e | e <;> rw [e] at hxz hzy <;> omega
      have sb : ∀ {x y : Point N}, x.OnEdge p q → y.OnEdge p q → x.1 q < m.1 q → m.1 q < y.1 q →
          Point.StrictBetween x m y := fun hx hy h h' =>
        ⟨p, q, h₁.1, fun c c₁ c₂ => ⟨hx c c₁ c₂, hm c c₁ c₂, hy c c₁ c₂⟩, h, h'⟩
      rcases hj with e | e
      · -- the lower point is uncoloured
        have hcase : φ.endFlip.far.1 q = φ.endFlip.near.1 q + 1 := by
          rcases hk with e' | e'
          · exact absurd ((colour h₁.2.1 h₂.2.2 (by omega) (by omega) (by omega)).1 φ.near_mem)
              hfX
          · exact e'
        refine ⟨(φ.tetrahedron, a), φ.far, φ.endFlip.far, Or.inr ⟨⟨φ.far_notMem, hfX,
          ⟨m, sb h₁.2.2 h₂.2.2 (by omega) (by omega)⟩, fun z hz => ?_⟩, hdual⟩⟩
        obtain ⟨hz', hz₁, hz₂⟩ := btw hz h₁.2.2 h₂.2.2 (by omega)
        exact fun hzX => hzX ((colour h₁.2.1 hz' (by omega) (by omega) (by omega)).1 φ.near_mem)
      · -- the lower point is coloured
        have hcase : φ.endFlip.near.1 q = φ.endFlip.far.1 q + 1 := by
          rcases hk with e' | e'
          · exact e'
          · exact absurd ((colour h₁.2.2 h₂.2.1 (by omega) (by omega) (by omega)).2 hnY)
              φ.far_notMem
        refine ⟨(φ.tetrahedron, a), φ.near, φ.endFlip.near, Or.inl ⟨⟨φ.near_mem, hnY,
          ⟨m, sb h₁.2.1 h₂.2.1 (by omega) (by omega)⟩, fun z hz hzY => ?_⟩, hrel⟩⟩
        obtain ⟨hz', hz₁, hz₂⟩ := btw hz h₁.2.1 h₂.2.1 (by omega)
        exact φ.far_notMem ((colour h₁.2.2 hz' (by omega) (by omega) (by omega)).2 hzY)

/-- **A state without bigons of either side has no returning arcs.** -/
theorem hasNoReturn_of_forall_not_isBigon (h : ∀ f x y, ¬Q.IsBigon f x y)
    (h' : ∀ f x y, ¬Q.dual.IsBigon f x y) : Q.HasNoReturn := by
  intro φ p q hφ hψ
  obtain ⟨s, hs⟩ := φ.exists_side
  have hψs : φ.endFlip.OnEdge (φ.face.succAbove s) (φ.face.succAbove (s + 1)) := by
    rcases hφ.edge_eq hs with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · rw [e₁, e₂]; exact hψ
    · rw [e₁, e₂]; exact hψ.symm
  set q' := φ.face.succAbove (s + 1)
  have hne : φ.position q' ≠ φ.endFlip.position q' := fun e => φ.isOtherEnd_endFlip.1
    (hψs.eq_of_switchIndex hs φ.isOtherEnd_endFlip.2.1 φ.isOtherEnd_endFlip.2.2.1 (by
      unfold Crossing.switchIndex
      rw [φ.isOtherEnd_endFlip.2.1, e]))
  have key : ∃ f x y, Q.IsBigon f x y ∨ Q.dual.IsBigon f x y := by
    rcases hne.lt_or_gt with e | e
    · exact exists_bigon_of_return hs hψs e
    · have hf : φ.endFlip.face = φ.face := φ.isOtherEnd_endFlip.2.2.1
      exact exists_bigon_of_return (φ := φ.endFlip) (s := s) (by rw [hf]; exact hψs)
        (by rw [hf, Crossing.endFlip_endFlip]; exact hs)
        (by rw [hf, Crossing.endFlip_endFlip]; exact e)
  obtain ⟨f, x, y, hb | hb⟩ := key
  · exact h f x y hb
  · exact h' f x y hb

end NormalSurfaces.State
