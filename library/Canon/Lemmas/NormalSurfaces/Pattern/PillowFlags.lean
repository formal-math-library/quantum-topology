/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Bands
import Canon.Lemmas.NormalSurfaces.Pattern.FlagPillow

/-!
# The surface between a state and its band

The surface between a state and a band of it is spherical when the two arcs of the band lie on one
curve or in different components.  Conversely, when that surface and one of the two states are
spherical, two crossings on one of its curves can be joined in that state.

* `NormalSurfaces.State.IsHalfSpherical.swap`, `IsHalfSpherical.dual`: first properties.
* `NormalSurfaces.State.IsBandAt.halfEnd_eq_or_exists_repair`: one exchange in the face.
* `NormalSurfaces.State.IsBandAt.isHalfSpherical`: a good band is spherical half way.
* `NormalSurfaces.State.IsHalfSpherical.joinable_left`, `joinable_right`: the curves half way.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv StateCircles FlagSurface

namespace NormalSurfaces

namespace FlagMove

variable {Φ Ψ : Type*}

/-- A bijection that commutes with the three involutions keeps spheres. -/
theorem isSpherical_congr (e : Φ ≃ Ψ) {r₀ r₁ r₂ : Perm Φ} {s₀ s₁ s₂ : Perm Ψ}
    (h₀ : ∀ φ, e (r₀ φ) = s₀ (e φ)) (h₁ : ∀ φ, e (r₁ φ) = s₁ (e φ))
    (h₂ : ∀ φ, e (r₂ φ) = s₂ (e φ)) : IsSpherical r₀ r₁ r₂ ↔ IsSpherical s₀ s₁ s₂ := by
  unfold IsSpherical defect eulerChar
  rw [numCircles_congr e h₁ h₂, numCircles_congr e h₀ h₂, numCircles_congr e h₀ h₁,
    card_flagSetoid_congr e h₀ h₁ h₂]

/-- A bijection that commutes with three involutions carries the doubled flags along. -/
theorem isSpherical_pillow_congr (e : Φ ≃ Ψ) {μ r₁ r₂ : Perm Φ} {μ' s₁ s₂ : Perm Ψ}
    (h₀ : ∀ φ, e (μ φ) = μ' (e φ)) (h₁ : ∀ φ, e (r₁ φ) = s₁ (e φ))
    (h₂ : ∀ φ, e (r₂ φ) = s₂ (e φ)) :
    IsSpherical (pillowEnd μ) (pillowSide r₁ r₂) pillowSheet ↔
      IsSpherical (pillowEnd μ') (pillowSide s₁ s₂) pillowSheet := by
  refine isSpherical_congr (e.prodCongr (Equiv.refl Bool)) (fun p => Prod.ext (h₀ p.1) rfl)
    (fun ⟨x, b⟩ => ?_) fun p => rfl
  cases b
  exacts [Prod.ext (h₁ x) rfl, Prod.ext (h₂ x) rfl]

variable [DecidableEq Φ] {τ : Perm Φ} {a b : Φ}

/-- An exchange is undone by the exchange back. -/
theorem repair_undo (hτ : ∀ x, τ (τ x) = x) (hτ' : ∀ x, τ x ≠ x) (hab : a ≠ b) :
    repair (repair τ a b) a (τ a) = τ := by
  have hi := repair_repair (a := a) (b := b) hτ
  obtain ⟨v1, v2, v3, v4⟩ := repair_apply hτ hτ' hab
  obtain ⟨w1, w2, w3, w4⟩ := repair_apply hi (repair_ne hτ') (hτ' a).symm
  rw [v1] at w3 w4
  rw [v3] at w3 w4
  refine Equiv.ext fun x => ?_
  by_cases e1 : x = a
  · rw [e1, w1]
  by_cases e2 : x = τ a
  · rw [e2, w2, hτ]
  by_cases e3 : x = b
  · rw [e3, w3]
  by_cases e4 : x = τ b
  · rw [e4, w4, hτ]
  rw [repair_of_ne hi e1 (by rwa [v1]) e2 (by rwa [v3]), repair_of_ne hτ e1 e2 e3 e4]

end FlagMove

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q R : State g N} {f : τ × Fin 4}
  {p r : Point N}

/-- Where the regions are the same the ends are the same. -/
theorem endPermOf_eq_of_rel_eq (h : R.pts = Q.pts) {φ : Q.Crossing}
    (hrel : R.rel φ.faceSlot = Q.rel φ.faceSlot) : endPermOf h φ = Q.endPerm φ := by
  obtain ⟨hne, ht, ha, hn, hd⟩ := (crossingCongr h φ).isOtherEnd_endFlip
  refine (Crossing.IsOtherEnd.endFlip_eq (φ := φ) (ψ := endPermOf h φ)
    ⟨fun e => hne ((crossingCongr_endPermOf h φ).symm.trans (congrArg (crossingCongr h) e)),
      ht, ha, ?_, ?_⟩).symm
  · exact hrel ▸ (hn :)
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hd
    exact ⟨h₁, h₂, h ▸ h₃, h ▸ h₄, fun u v e => h₅ u v ((hrel.symm ▸ e :) : R.rel φ.faceSlot u v)⟩

/-- The ends of the first state, on the crossings of the second. -/
theorem endPermOf_symm_apply (h : R.pts = Q.pts) (φ : Q.Crossing) :
    endPermOf h.symm (crossingCongr h φ) = crossingCongr h (Q.endPerm φ) :=
  (crossingCongr h.symm).injective (crossingCongr_endPermOf h.symm _)

/-- States with the same points have the same change of the face at the edge. -/
theorem sidePerm_crossingCongr (h : R.pts = Q.pts) (φ : Q.Crossing) :
    crossingCongr h (Q.sidePerm φ) = R.sidePerm (crossingCongr h φ) :=
  Crossing.eq_sideFlip rfl rfl rfl φ.sideFlip_face_ne

/-- The surface half way, seen from the second state in the glued face. -/
theorem halfEnd_swap (h : R.pts = Q.pts)
    (hoff : ∀ k, k ≠ f → k ≠ g.partner f → R.rel k = Q.rel k) (φ : Q.Crossing) :
    halfEnd h.symm (g.partner f) (crossingCongr h φ) = crossingCongr h (halfEnd h f φ) := by
  by_cases hφ : φ.faceSlot = g.partner f
  · rw [halfEnd_of_eq h.symm (φ := crossingCongr h φ) hφ, endPermOf_symm_apply,
      halfEnd_of_ne h fun e => g.partner_ne f (hφ.symm.trans e)]
  · rw [halfEnd_of_ne h.symm (φ := crossingCongr h φ) hφ, ← crossingCongr_endPermOf h]
    by_cases hf : φ.faceSlot = f
    · rw [halfEnd_of_eq h hf]
    · rw [halfEnd_of_ne h hf, endPermOf_eq_of_rel_eq h (hoff _ hf hφ)]

/-- **Half way from the second state** is half way from the first, in the glued face. -/
theorem IsHalfSpherical.swap (hh : IsHalfSpherical Q R f)
    (hoff : ∀ k, k ≠ f → k ≠ g.partner f → R.rel k = Q.rel k) :
    IsHalfSpherical R Q (g.partner f) := by
  obtain ⟨h, hs⟩ := hh
  exact ⟨h.symm, (FlagMove.isSpherical_pillow_congr (crossingCongr h)
    (fun φ => (halfEnd_swap h hoff φ).symm)
    (sidePerm_crossingCongr h) fun _ => rfl).1 hs⟩

/-- The ends half way of the other sides. -/
theorem halfEnd_dual (h : R.pts = Q.pts) (h' : R.dual.pts = Q.dual.pts) (φ : Q.Crossing) :
    Q.crossingDualEquiv (halfEnd h f φ) = halfEnd h' f (Q.crossingDualEquiv φ) := by
  by_cases hφ : φ.faceSlot = f
  · rw [halfEnd_of_eq h hφ, halfEnd_of_eq h' (φ := Q.crossingDualEquiv φ) hφ]
    apply (crossingCongr h').injective
    rw [crossingCongr_endPermOf h']
    have := R.swap_endPerm (crossingCongr h φ)
    rw [← crossingCongr_endPermOf h] at this
    exact this
  · rw [halfEnd_of_ne h hφ, halfEnd_of_ne h' (φ := Q.crossingDualEquiv φ) hφ]
    exact Q.swap_endPerm φ

/-- The surface half way of the other sides. -/
theorem IsHalfSpherical.dual (hh : IsHalfSpherical Q R f) :
    IsHalfSpherical Q.dual R.dual f := by
  obtain ⟨h, hs⟩ := hh
  have h' : R.dual.pts = Q.dual.pts := funext fun t => by
    change (R.pts t)ᶜ = (Q.pts t)ᶜ
    rw [h]
  exact ⟨h', (FlagMove.isSpherical_pillow_congr Q.crossingDualEquiv (halfEnd_dual h h')
    Q.swap_sidePerm Q.swap_sheetPerm).1 hs⟩

/-- The crossings in the face glued to a face are not in it. -/
theorem Crossing.faceSlot_sheetFlip_ne {φ : Q.Crossing} (hφ : φ.faceSlot = f) :
    φ.sheetFlip.faceSlot ≠ f := by
  change g.partner φ.faceSlot ≠ f
  rw [hφ]
  exact g.partner_ne f

/-- Half of a band at two crossings is their exchange. -/
theorem halfEnd_eq_repair [DecidableEq Q.Crossing] (h : R.pts = Q.pts) {a b : Q.Crossing}
    (ha : a.faceSlot = f) (hb : b.faceSlot = f)
    (hband : endPermOf h = FlagMove.band Q.endPerm Q.sheetPerm a b) :
    halfEnd h f = FlagMove.repair Q.endPerm a b := by
  have hfs := Q.isFlagSurface
  have hi := FlagMove.repair_repair (a := a) (b := b) hfs.invol₀
  have hne : ∀ c : Q.Crossing, c.faceSlot = f → ∀ χ : Q.Crossing, χ.faceSlot = f →
      χ ≠ Q.sheetPerm c := fun c hc χ hχ e => Crossing.faceSlot_sheetFlip_ne hc (e ▸ hχ :)
  have hslot : ∀ c : Q.Crossing, c.faceSlot = f → (Q.endPerm c).faceSlot = f := fun c hc =>
    c.faceSlot_endFlip.trans hc
  have hmate : ∀ c : Q.Crossing, c.faceSlot = f →
      FlagMove.repair Q.endPerm a b (Q.sheetPerm c) = Q.sheetPerm (Q.endPerm c) := fun c hc => by
    rw [FlagMove.repair_of_ne hfs.invol₀ (hne c hc a ha).symm (hne c hc _ (hslot a ha)).symm
      (hne c hc b hb).symm (hne c hc _ (hslot b hb)).symm, hfs.comm]
  refine Equiv.ext fun χ => ?_
  by_cases hχ : χ.faceSlot = f
  · rw [halfEnd_of_eq h hχ, hband, FlagMove.band, FlagMove.repair_of_ne hi (hne a ha χ hχ)
      (by rw [hmate a ha]; exact hne _ (hslot a ha) χ hχ) (hne b hb χ hχ)
      (by rw [hmate b hb]; exact hne _ (hslot b hb) χ hχ)]
  · rw [halfEnd_of_ne h hχ, FlagMove.repair_of_ne hfs.invol₀ (fun e => hχ (by rw [e, ha]))
      (fun e => hχ (by rw [e, hslot a ha])) (fun e => hχ (by rw [e, hb]))
      fun e => hχ (by rw [e, hslot b hb])]

/-- **Half of a band, in either direction, is one exchange in the face**, or nothing. -/
theorem IsBandAt.halfEnd_eq_or_exists_repair [Finite τ] [DecidableEq Q.Crossing]
    (hband : IsBandAt Q R f p r ∨ IsBandAt R Q f p r) (h : R.pts = Q.pts) :
    halfEnd h f = Q.endPerm ∨ ∃ a b : Q.Crossing, a.faceSlot = f ∧ b.faceSlot = f ∧
      a.sign ≠ b.sign ∧ a ≠ b ∧ Q.endPerm a ≠ b ∧
      halfEnd h f = FlagMove.repair Q.endPerm a b := by
  classical
  rcases hband with hQ | hR
  · rcases hQ.endPermOf_eq_or_exists_facing with e | ⟨φ, ψ, hφ, hψ, hp, hr, hfac⟩
    · refine Or.inl (Equiv.ext fun χ => ?_)
      by_cases hχ : χ.faceSlot = f
      · rw [halfEnd_of_eq h hχ, e]
      · rw [halfEnd_of_ne h hχ]
    · obtain ⟨ψ', ρ, hmem, hsign, hab, hab', -, -, -, he⟩ :=
        hQ.exists_endPermOf_eq hφ hψ hp hr hfac
      have hψ' : ψ'.faceSlot = f := by
        rcases hmem with rfl | rfl
        exacts [hψ, ψ.faceSlot_endFlip.trans hψ]
      exact Or.inr ⟨φ, ψ', hφ, hψ', hsign, hab, hab', halfEnd_eq_repair h hφ hψ' he⟩
  -- read the band from the other state
  have hfs := Q.isFlagSurface
  have hinv : ∀ χ, halfEnd h f (halfEnd h f χ) = χ := fun χ => (halfEnd h f).symm_apply_apply χ
  rcases hR.endPermOf_eq_or_exists_facing with e | ⟨φ, ψ, hφ, hψ, hp, hr, hfac⟩
  · refine Or.inl (Equiv.ext fun χ => ?_)
    by_cases hχ : χ.faceSlot = f
    · rw [halfEnd_of_eq h hχ]
      apply (crossingCongr h).injective
      rw [crossingCongr_endPermOf, ← endPermOf_symm_apply h]
      exact (congrArg (fun π : Perm R.Crossing => π (crossingCongr h χ)) e).symm
    · rw [halfEnd_of_ne h hχ]
  obtain ⟨ψ', ρ, hmem, -, hab, hab', -, -, -, he⟩ := hR.exists_endPermOf_eq hφ hψ hp hr hfac
  have hψ' : ψ'.faceSlot = f := by
    rcases hmem with rfl | rfl
    exacts [hψ, ψ.faceSlot_endFlip.trans hψ]
  have hhalf := halfEnd_eq_repair h.symm hφ hψ' he
  obtain ⟨a, rfl⟩ := (crossingCongr h).surjective φ
  obtain ⟨b, rfl⟩ := (crossingCongr h).surjective ψ'
  have ha : a.faceSlot = f := hφ
  have hb : b.faceSlot = f := hψ'
  set μ := halfEnd h f with hμdef
  set e := crossingCongr (Q := Q) h
  have hε : ∀ χ : Q.Crossing, χ.faceSlot = f → R.endPerm (e χ) = e (μ χ) := fun χ hχ => by
    rw [hμdef, halfEnd_of_eq h hχ, crossingCongr_endPermOf]
  have hr₀ : ∀ χ : Q.Crossing, χ.faceSlot = f →
      FlagMove.repair R.endPerm (e a) (e b) (e χ) = e (Q.endPerm χ) := fun χ hχ => by
    rw [← hhalf, halfEnd_of_eq h.symm (φ := e χ) hχ, endPermOf_symm_apply]
  have hμs : ∀ χ : Q.Crossing, χ.faceSlot = f → (μ χ).faceSlot = f := fun χ hχ => by
    rw [hμdef, halfEnd_of_eq h hχ]
    exact (Crossing.faceSlot_endFlip (e χ)).trans hχ
  obtain ⟨w1, w2, w3, w4⟩ := FlagMove.repair_apply R.isFlagSurface.invol₀ R.isFlagSurface.ne₀ hab
  have q1 : Q.endPerm a = b := e.injective (by rw [← hr₀ a ha, w1])
  have q3 : Q.endPerm (μ a) = μ b := e.injective (by
    rw [← hr₀ _ (hμs a ha), ← hε a ha, w3, hε b hb])
  have hne : a ≠ μ a := fun h' => R.isFlagSurface.ne₀ (e a) (by rw [hε a ha, ← h'])
  have hne' : Q.endPerm a ≠ μ a := by
    rw [q1]
    intro h'
    exact hab' (by rw [hε a ha, ← h'])
  refine Or.inr ⟨a, μ a, ha, hμs a ha, fun h' => ?_, hne, hne', ?_⟩
  · rw [hμdef, halfEnd_of_eq h ha, sign_endPermOf] at h'
    cases hc : a.sign <;> simp [hc] at h'
  obtain ⟨v1, v2, v3, v4⟩ := FlagMove.repair_apply hfs.invol₀ hfs.ne₀ hne
  refine Equiv.ext fun χ => ?_
  by_cases e1 : χ = a
  · rw [e1, v1]
  by_cases e2 : χ = Q.endPerm a
  · rw [e2, v3, q3, q1]
  by_cases e3 : χ = μ a
  · rw [e3, v2, hinv]
  by_cases e4 : χ = Q.endPerm (μ a)
  · rw [e4, v4, q3, hinv, q1]
  rw [FlagMove.repair_of_ne hfs.invol₀ e1 e2 e3 e4]
  by_cases hχ : χ.faceSlot = f
  · apply e.injective
    rw [← hr₀ χ hχ, ← hε χ hχ, FlagMove.repair_of_ne R.isFlagSurface.invol₀ (e.injective.ne e1)
      (by rw [hε a ha]; exact e.injective.ne e3) (e.injective.ne (q1 ▸ e2))
      (by rw [hε b hb, ← q3]; exact e.injective.ne e4)]
  · exact halfEnd_of_ne h hχ

/-- Two crossings of one face lie on one lens only as the two ends of an arc. -/
theorem not_lens_of_faceSlot {a b : Q.Crossing} (ha : a.faceSlot = f) (hb : b.faceSlot = f)
    (hab : a ≠ b) (hab' : Q.endPerm a ≠ b) : ¬ circleSetoid Q.sheetPerm Q.endPerm a b := by
  intro h
  rcases FlagMove.eq_of_lens Q.isFlagSurface h with e | e | e | e
  · exact hab e.symm
  · exact hab' e.symm
  · exact Crossing.faceSlot_sheetFlip_ne ha (e ▸ hb :)
  · exact Crossing.faceSlot_sheetFlip_ne (a.faceSlot_endFlip.trans ha) (e ▸ hb :)

/-- **A band between crossings that can be joined is spherical half way.** -/
theorem IsBandAt.isHalfSpherical [Finite τ] (h : IsBandAt Q R f p r) {φ ψ : Q.Crossing}
    (hφ : φ.faceSlot = f) (hψ : ψ.faceSlot = f) (hp : Q.rel f p φ.near) (hr : Q.rel f r ψ.near)
    (hfac : Q.dualRel f φ.far ψ.far) (hQ : Q.IsSpherical) (hj : Joinable φ ψ) :
    IsHalfSpherical Q R f := by
  classical
  obtain ⟨ψ', ρ, hmem, hsign, hab, hab', -, -, -, hband⟩ :=
    h.exists_endPermOf_eq hφ hψ hp hr hfac
  have hψ' : ψ'.faceSlot = f := by
    rcases hmem with rfl | rfl
    exacts [hψ, ψ.faceSlot_endFlip.trans hψ]
  refine ⟨h.pts_eq, ?_⟩
  rw [halfEnd_eq_repair h.pts_eq hφ hψ' hband]
  refine FlagMove.isSpherical_pillow_repair Q.isFlagSurface (Q.isSpherical_iff_defect.1 hQ) hab
    hab' (not_lens_of_faceSlot hφ hψ' hab hab') ?_
  rcases hj with e | e
  · refine Or.inl ⟨(Contraction.circleSetoid_comm _ _).symm ▸ ?_, Crossing.sign,
      Crossing.sign_sideFlip, Crossing.sign_endFlip, hsign⟩
    rcases hmem with rfl | rfl
    · exact e
    · exact Setoid.trans' _ e (circleSetoid_apply_left Q.endPerm Q.sidePerm ψ)
  · refine Or.inr fun e' => e ?_
    rcases hmem with rfl | rfl
    · exact e'
    · exact Setoid.trans' _ e'
        (Setoid.symm' _ (flagSetoid_apply₀ Q.endPerm Q.sidePerm Q.sheetPerm ψ))

/-- **Crossings on one curve half way can be joined in the first state**, if that is spherical. -/
theorem IsHalfSpherical.joinable_left [Finite τ] {h : R.pts = Q.pts}
    (hh : IsHalfSpherical Q R f) (hQ : Q.IsSpherical)
    (hband : IsBandAt Q R f p r ∨ IsBandAt R Q f p r) {x y : Q.Crossing}
    (hxy : circleSetoid Q.sidePerm (halfEnd h f) x y) : Joinable x y := by
  classical
  obtain ⟨_, hs⟩ := hh
  have hfs := Q.isFlagSurface
  have hcomm : ∀ {u v}, circleSetoid Q.sidePerm Q.endPerm u v →
      circleSetoid Q.endPerm Q.sidePerm u v := fun e =>
    (Contraction.circleSetoid_comm _ _).symm ▸ e
  rcases IsBandAt.halfEnd_eq_or_exists_repair hband h with
    e | ⟨a, b, ha, hb, -, hab, hab', e⟩
  · exact Or.inl (hcomm (e ▸ hxy))
  rw [e] at hxy hs
  obtain ⟨v1, -, -, -⟩ := FlagMove.repair_apply hfs.invol₀ hfs.ne₀ hab
  have hundo := FlagMove.repair_undo hfs.invol₀ hfs.ne₀ hab
  have := FlagMove.circle_or_not_component_pillow (FlagMove.repair_repair hfs.invol₀)
    (FlagMove.repair_ne hfs.ne₀) hfs.invol₁ hfs.ne₁ hfs.invol₂ hfs.ne₂ (hfs.ne₀ a).symm
    (by rw [v1]; exact hab'.symm) hs
    (hundo.symm ▸ (FlagMove.isSpherical_pillow_iff hfs).2 (Q.isSpherical_iff_defect.1 hQ))
    (by rw [hundo, v1]; exact not_lens_of_faceSlot ha hb hab hab') hxy
  rw [hundo] at this
  exact this.imp hcomm id

/-- **Crossings on one curve half way can be joined in the second state**, if that is
spherical. -/
theorem IsHalfSpherical.joinable_right [Finite τ] {h : R.pts = Q.pts}
    (hh : IsHalfSpherical Q R f) (hR : R.IsSpherical)
    (hband : IsBandAt Q R f p r ∨ IsBandAt R Q f p r) {x y : Q.Crossing}
    (hxy : circleSetoid Q.sidePerm (halfEnd h f) x y) :
    Joinable (crossingCongr h x) (crossingCongr h y) := by
  have hoff : ∀ k, k ≠ f → k ≠ g.partner f → R.rel k = Q.rel k := fun k e e' =>
    hband.elim (fun hb => hb.rel_eq k e e') fun hb => (hb.rel_eq k e e').symm
  exact (hh.swap hoff).joinable_left (h := h.symm) hR
    (hband.symm.imp IsBandAt.partner IsBandAt.partner)
    (circleSetoid_map (crossingCongr h) (sidePerm_crossingCongr h)
      (fun φ => (halfEnd_swap h hoff φ).symm) hxy)

/-- A crossing and its new end in the face can be joined. -/
theorem IsHalfSpherical.joinable_endPermOf [Finite τ] {h : R.pts = Q.pts}
    (hh : IsHalfSpherical Q R f) (hQ : Q.IsSpherical)
    (hband : IsBandAt Q R f p r ∨ IsBandAt R Q f p r) {φ : Q.Crossing} (hφ : φ.faceSlot = f) :
    Joinable φ (endPermOf h φ) :=
  hh.joinable_left hQ hband (h := h)
    (halfEnd_of_eq h hφ ▸ circleSetoid_right Q.sidePerm (halfEnd h f) φ)

end State

end NormalSurfaces
