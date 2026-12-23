/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Haken.DevelopMove
import Canon.Lemmas.NormalSurfaces.Pattern.MoveSpherical
import Canon.Lemmas.NormalSurfaces.Pattern.NoShort

/-!
# Normalising developing states

A translation of every face slot that comes from positions of the edges in a covering space lifts
the surface of a state.  Steps keep a state developing and keep it from being a union of
spheres, so from any such state one reaches a closed open one, and with strictly fewer crossings
when the given state was not closed and open.

* `NormalSurfaces.IsEdgePlaced`: translations that come from positions of the edges.
* `NormalSurfaces.State.Develops`: every component of the lifted surface is simply connected.
* `NormalSurfaces.State.exists_normal_of_develops`: the normalised state.

This file contains lemmas and auxiliary definitions only.
-/

open Relation Equiv StateCircles FlagSurface

namespace NormalSurfaces

namespace FlagMove

variable {Φ Ψ G : Type*} [Group G]

/-- A bijection that commutes with the involutions and the shifts keeps developing. -/
theorem Develops.congr (e : Φ ≃ Ψ) {r₀ r₁ r₂ : Perm Φ} {s₀ s₁ s₂ : Perm Ψ} {shift : Φ → G}
    {shift' : Ψ → G} (h₀ : ∀ φ, e (r₀ φ) = s₀ (e φ)) (h₁ : ∀ φ, e (r₁ φ) = s₁ (e φ))
    (h₂ : ∀ φ, e (r₂ φ) = s₂ (e φ)) (hs : ∀ φ, shift' (e φ) = shift φ)
    (hD : Develops r₀ r₁ r₂ shift) : Develops s₀ s₁ s₂ shift' := by
  intro H _ F hF₁ hF₂
  obtain ⟨P, hP₁, hP₂, hP⟩ := hD H (fun φ => F (e φ)) (fun φ t => by rw [h₁, hF₁]) fun φ t => by
    rw [← hs, h₂, h₀, h₀, h₂]
    exact hF₂ _ _
  refine ⟨fun ψ => P (e.symm ψ), fun ψ t => ?_, fun ψ t => ?_, fun ψ t => ?_⟩
  · obtain ⟨φ, rfl⟩ := e.surjective ψ
    rw [← h₁]
    simp [hP₁]
  · obtain ⟨φ, rfl⟩ := e.surjective ψ
    rw [← h₂]
    simp [hs, hP₂]
  · obtain ⟨φ, rfl⟩ := e.surjective ψ
    rw [← h₀]
    simp [hP]

end FlagMove

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {N : ℕ}

/-- The translations of the face slots come from positions of the edges of the tetrahedra: glued
edges differ by the translation of their face. -/
def IsEdgePlaced (g : TetrahedralGluing τ) (κ : τ × Fin 4 → G) : Prop :=
  ∃ U : τ → Fin 4 → Fin 4 → G, (∀ t x y, U t x y = U t y x) ∧
    ∀ (f : τ × Fin 4) x y, x ≠ y → f.2 ≠ x → f.2 ≠ y →
      κ f = U f.1 x y * (U (g.partner f).1 (g.vertexMap f x) (g.vertexMap f y))⁻¹

/-- An inner neighbour lies on the same edge. -/
theorem Point.eq_zero_iff_of_adj {p q : Point N} (h : p.Adj q) (hp : ∀ c, p.1 c ≠ N + 1)
    (hq : ∀ c, q.1 c ≠ N + 1) (c : Fin 4) : p.1 c = 0 ↔ q.1 c = 0 := by
  obtain ⟨a, b, hab, h0, ha, hb⟩ := h
  have sp := Point.weight_add hab (p := p) fun c ha hb => (h0 c ha hb).1
  have sq := Point.weight_add hab (p := q) fun c ha hb => (h0 c ha hb).2
  have := hp a
  have := hp b
  have := hq a
  have := hq b
  by_cases hca : c = a
  · subst hca; omega
  by_cases hcb : c = b
  · subst hcb; omega
  simp [h0 c hca hcb]

namespace State

variable (Q : State g N)

/-- Every component of the lifted surface of the state is simply connected. -/
def Develops (κ : τ × Fin 4 → G) : Prop :=
  FlagMove.Develops Q.endPerm Q.sidePerm Q.sheetPerm fun φ => κ (φ.tetrahedron, φ.face)

/-- The other side develops exactly when the state does. -/
theorem develops_dual_iff {κ : τ × Fin 4 → G} : Q.dual.Develops κ ↔ Q.Develops κ := by
  have key : ∀ R : State g N, R.Develops κ → R.dual.Develops κ := fun R h =>
    h.congr R.crossingDualEquiv R.swap_endPerm R.swap_sidePerm R.swap_sheetPerm fun _ => rfl
  exact ⟨fun h => dual_dual Q ▸ key _ h, key Q⟩

variable {Q}

/-- The position of the edge of a crossing. -/
noncomputable def Crossing.edgePosition (U : τ → Fin 4 → Fin 4 → G) (φ : Q.Crossing) : G :=
  U φ.tetrahedron φ.adj.choose φ.adj.choose_spec.choose

omit [Group G] in
/-- The position is read on the corners that the crossing points between. -/
theorem Crossing.edgePosition_eq (U : τ → Fin 4 → Fin 4 → G) {φ : Q.Crossing} {x y : Fin 4}
    (h : φ.Points x y) : φ.edgePosition U = U φ.tetrahedron x y := by
  obtain ⟨hx, hy⟩ := Crossing.Points.eq h
    (show φ.Points φ.adj.choose φ.adj.choose_spec.choose from φ.adj.choose_spec.choose_spec)
  exact congrArg₂ (U φ.tetrahedron) hx hy

omit [Group G] in
/-- Crossings on one edge of one tetrahedron have one position. -/
theorem Crossing.edgePosition_eq_of_support {U : τ → Fin 4 → Fin 4 → G}
    (hUsymm : ∀ t x y, U t x y = U t y x) {φ ψ : Q.Crossing}
    (ht : ψ.tetrahedron = φ.tetrahedron) (hφ : ∀ c, φ.far.1 c ≠ N + 1)
    (hψ : ∀ c, ψ.far.1 c ≠ N + 1) (h : ∀ c, φ.far.1 c = 0 ↔ ψ.far.1 c = 0) :
    ψ.edgePosition U = φ.edgePosition U := by
  obtain ⟨a, b, hab, h0, ha, hb⟩ := φ.adj
  obtain ⟨a', b', hab', h0', ha', hb'⟩ := ψ.adj
  rw [edgePosition_eq U (φ := φ) ⟨hab, h0, ha, hb⟩,
    edgePosition_eq U (φ := ψ) ⟨hab', h0', ha', hb'⟩, ht]
  have pos : ∀ {x y : Fin 4} {p : Point N}, x ≠ y → (∀ c, c ≠ x → c ≠ y → p.1 c = 0) →
      (∀ c, p.1 c ≠ N + 1) → ∀ c, p.1 c ≠ 0 ↔ c = x ∨ c = y := by
    intro x y p hxy hp0 hin c
    have := Point.weight_add hxy (p := p) hp0
    refine ⟨fun hc => ?_, ?_⟩
    · by_contra e
      simp only [not_or] at e
      exact hc (hp0 c e.1 e.2)
    · rintro (rfl | rfl)
      · have := hin y
        omega
      · have := hin x
        omega
  have key : ∀ c, (c = a ∨ c = b) ↔ (c = a' ∨ c = b') := fun c =>
    (pos hab (fun d u v => (h0 d u v).2) hφ c).symm.trans
      ((not_congr (h c)).trans (pos hab' (fun d u v => (h0' d u v).2) hψ c))
  rcases (key a).1 (Or.inl rfl) with rfl | rfl
  · rcases (key b).1 (Or.inr rfl) with rfl | rfl
    exacts [absurd rfl hab, rfl]
  · rcases (key b).1 (Or.inr rfl) with rfl | rfl
    exacts [hUsymm _ _ _, absurd rfl hab]

/-- The translation at a crossing is the difference of the positions on either side. -/
theorem Crossing.shift_eq {U : τ → Fin 4 → Fin 4 → G} {κ : τ × Fin 4 → G}
    (hκ : ∀ (f : τ × Fin 4) x y, x ≠ y → f.2 ≠ x → f.2 ≠ y →
      κ f = U f.1 x y * (U (g.partner f).1 (g.vertexMap f x) (g.vertexMap f y))⁻¹)
    (φ : Q.Crossing) :
    κ (φ.tetrahedron, φ.face) = φ.edgePosition U * (φ.sheetFlip.edgePosition U)⁻¹ := by
  obtain ⟨x, y, hxy, h0, hx, hy⟩ := φ.adj
  have hφ : φ.Points x y := ⟨hxy, h0, hx, hy⟩
  have hp : φ.sheetFlip.Points (g.vertexMap (φ.tetrahedron, φ.face) x)
      (g.vertexMap (φ.tetrahedron, φ.face) y) :=
    ⟨(g.vertexMap _).injective.ne hxy, fun c hcx hcy =>
      h0 _ (fun e => hcx (by simp [← e])) (fun e => hcy (by simp [← e])),
      by simpa [sheetFlip] using hx, by simpa [sheetFlip] using hy⟩
  rw [edgePosition_eq U hφ, edgePosition_eq U hp,
    hκ (φ.tetrahedron, φ.face) x y hxy hφ.face_ne.1 hφ.face_ne.2]
  rfl

variable {P : τ → Set (Point N)}

omit [Group G] in
/-- The two ends of a run lie on one edge. -/
theorem IsRunFamily.edgePosition_sew (h : Q.IsRunFamily P) {U : τ → Fin 4 → Fin 4 → G}
    (hUsymm : ∀ t x y, U t x y = U t y x) (φ : Q.Crossing) :
    (h.sew φ).edgePosition U = φ.edgePosition U := by
  by_cases hφ : φ.far ∈ P φ.tetrahedron
  · obtain ⟨-, ht, -, e⟩ := h.sew_spec hφ
    have key : ∀ {u v}, EqvGen (AdjWithin (P φ.tetrahedron)) u v →
        ∀ c, u.1 c = 0 ↔ v.1 c = 0 := by
      intro u v huv
      induction huv with
      | rel u v e =>
        exact Point.eq_zero_iff_of_adj e.2.2 (h.inner _ _ e.1) (h.inner _ _ e.2.1)
      | refl => exact fun _ => Iff.rfl
      | symm _ _ _ ih => exact fun c => (ih c).symm
      | trans _ _ _ _ _ ih ih' => exact fun c => (ih c).trans (ih' c)
    exact Crossing.edgePosition_eq_of_support hUsymm ht (h.inner _ _ hφ)
      (h.inner _ _ ((mem_iff_of_eqvGen_adjWithin e).1 hφ)) (key e)
  · rw [h.sew_of_notMem hφ]
    rfl

variable [Finite τ] {κ : τ × Fin 4 → G}

/-- **Filling a short gap keeps a developing state developing and no union of spheres.** -/
theorem develops_fillGap_of_isShort (hrev : g.HasNoReversedEdge) (hκ : IsEdgePlaced g κ)
    {t : τ} {p r : Point N} (hs : Q.IsShort t p r) (hD : Q.Develops κ)
    (hns : ¬ Q.IsSpherical) :
    (Q.fillGap t p r).Develops κ ∧ ¬ (Q.fillGap t p r).IsSpherical := by
  classical
  obtain ⟨U, hUsymm, hU⟩ := hκ
  obtain ⟨h, hconn₀⟩ := hs
  obtain ⟨q, hq⟩ := h.exists_between
  obtain ⟨a, b, hab, h0, -, -⟩ := id hq
  have key : ∀ a b : Fin 4, a ≠ b → ∃ c, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨s, hsa, hsb⟩ := key a b hab
  obtain ⟨φ, hφt, -, hφn, -, hψt, hψn, -, hconn, hφP, hends, hne, hsign⟩ :=
    h.exists_sewing hrev s (h0 s hsa hsb).1 (h0 s hsa hsb).2.2
  set hrun := h.isRunFamily
  have hcurve : circleSetoid Q.endPerm Q.sidePerm φ (hrun.sew φ) :=
    sameCurve_iff.2 ⟨hψt.trans hφt.symm, by rw [hφt, hφn, hψn]; exact hconn₀,
      hφt.symm ▸ hconn⟩
  let shift : Q.Crossing → G := fun ψ => κ (ψ.tetrahedron, ψ.face)
  have hshift : ∀ ψ : Q.Crossing, shift (Q.endPerm ψ) = shift ψ := fun ψ => by
    show κ (ψ.endFlip.tetrahedron, ψ.endFlip.face) = _
    rw [ψ.isOtherEnd_endFlip.2.1, ψ.isOtherEnd_endFlip.2.2.1]
  have hUd : ∀ ψ : Q.Crossing,
      shift ψ = ψ.edgePosition U * ((Q.sheetPerm ψ).edgePosition U)⁻¹ := fun ψ => ψ.shift_eq hU
  have hUσ : ∀ ψ : Q.Crossing, (hrun.sewPerm ψ).edgePosition U = ψ.edgePosition U :=
    hrun.edgePosition_sew hUsymm
  obtain ⟨hD', hle⟩ := hD.replace Q.isFlagSurface (σ := hrun.sewPerm) (a := φ)
    hUd hshift (fun _ => rfl) hUσ hrun.sew_sew hrun.sew_ne
    (fun x => (hrun.sidePerm_ne_sewPerm_iff x).trans ⟨hends x, fun e => e.elim
      (fun e' => (hrun.far_mem_iff_of_circle e').1 hφP)
      fun e' => (hrun.far_mem_iff_of_circle e').1 ((hrun.sew_far_mem_iff φ).2 hφP)⟩)
    hne (fun x _ => hrun.sew_sideFlip x)
    (fun x hx => hrun.sew_sheetFlip ((hrun.sidePerm_ne_sewPerm_iff x).1 hx))
    hcurve Crossing.sign_endFlip Crossing.sign_sideFlip hsign
  refine ⟨?_, fun e => hns ?_⟩
  · have hd := hrun.isContraction.develops hUd hshift hUσ hD'
    have e : shift ∘ hrun.unfill = fun ψ => κ (ψ.tetrahedron, ψ.face) := funext fun ψ => rfl
    rw [e] at hd
    exact hd
  · have h1 := ((Q.fillGap t p r).isSpherical_iff_defect).1 e
    have h2 := hrun.isContraction.defect_eq
    have h3 := FlagMove.defect_nonneg Q.isFlagSurface
    rw [Q.isSpherical_iff_defect]
    unfold FlagMove.IsSpherical at h1 ⊢
    have h4 : FlagMove.defect (Q.fillGap t p r).endPerm (Q.fillGap t p r).sidePerm
        (Q.fillGap t p r).sheetPerm = FlagMove.defect Q.endPerm hrun.sewPerm Q.sheetPerm := h2
    omega

/-- **A step keeps a developing state developing and no union of spheres.** -/
theorem develops_of_step (hrev : g.HasNoReversedEdge) (hκ : IsEdgePlaced g κ) {R : State g N}
    (h : Q.Step R) (hD : Q.Develops κ) (hns : ¬ Q.IsSpherical) :
    R.Develops κ ∧ ¬ R.IsSpherical := by
  rcases h with ⟨t, p, r, hs, rfl⟩ | ⟨t, p, r, hs, hR⟩
  · exact develops_fillGap_of_isShort hrev hκ hs hD hns
  · rw [← R.develops_dual_iff, ← R.isSpherical_dual_iff, hR]
    exact develops_fillGap_of_isShort hrev hκ hs (Q.develops_dual_iff.2 hD)
      fun e => hns (Q.isSpherical_dual_iff.1 e)

/-- **Normalisation**: a developing state that is no union of spheres gives a closed open one with
at most as many crossings, fewer unless it was closed and open itself. -/
theorem exists_normal_of_develops (hrev : g.HasNoReversedEdge) (hκ : IsEdgePlaced g κ)
    (Q : State g N) (hD : Q.Develops κ) (hns : ¬ Q.IsSpherical) :
    ∃ R : State g N, R.IsClosed ∧ R.IsOpen ∧ R.Develops κ ∧ ¬ R.IsSpherical ∧
      R.weight ≤ Q.weight ∧ (¬ (Q.IsClosed ∧ Q.IsOpen) → R.weight < Q.weight) := by
  induction hw : Q.weight using Nat.strong_induction_on generalizing Q with
  | _ n ih =>
    by_cases hQ : Q.IsClosed ∧ Q.IsOpen
    · exact ⟨Q, hQ.1, hQ.2, hD, hns, hw.le, fun e => absurd hQ e⟩
    obtain ⟨Q', hstep⟩ : ∃ Q', Q.Step Q' := by
      by_contra e
      exact hQ (forall_not_step_iff.1 fun R hR => e ⟨R, hR⟩)
    have hlt : Q'.weight < n := (weight_lt_of_step hstep).trans_eq hw
    obtain ⟨hD', hns'⟩ := develops_of_step hrev hκ hstep hD hns
    obtain ⟨R, h1, h2, h3, h4, h5, -⟩ := ih _ hlt Q' hD' hns' rfl
    exact ⟨R, h1, h2, h3, h4, by omega, fun _ => by omega⟩

end State

end NormalSurfaces
