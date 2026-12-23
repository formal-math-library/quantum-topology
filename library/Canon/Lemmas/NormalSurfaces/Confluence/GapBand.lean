/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.SphereBand
import Canon.Lemmas.NormalSurfaces.Pattern.BandExists
import Canon.Lemmas.NormalSurfaces.Pattern.EndRuns
import Canon.Lemmas.NormalSurfaces.Pattern.FlagBandSplit
import Canon.Lemmas.NormalSurfaces.Pattern.MoveSpherical

/-!
# The band at a short gap

The two crossings at the ends of a gap in one face of its edge face each other.  When the gap is
short they lie on one curve, so the band between them is good; it makes the gap a bigon and sews
the two crossings to each other.

* `NormalSurfaces.State.IsGapEnds`: the crossings at the ends of a gap in one face.
* `NormalSurfaces.State.IsShort.exists_band`: the band at a short gap.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv StateCircles FlagSurface

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q R : State g N}

/-- The crossings at the two ends of a gap in one face of its edge. -/
structure IsGapEnds (Q : State g N) (t : τ) (p r : Point N) (φ ψ : Q.Crossing) : Prop where
  /-- The first crossing lies in the tetrahedron. -/
  tetrahedron_left : φ.tetrahedron = t
  /-- So does the second. -/
  tetrahedron_right : ψ.tetrahedron = t
  /-- They lie in one face. -/
  face_eq : ψ.face = φ.face
  /-- The first starts at the first end. -/
  near_left : φ.near = p
  /-- The second at the second end. -/
  near_right : ψ.near = r
  /-- The first leads into the gap. -/
  far_left : Point.StrictBetween p φ.far r
  /-- So does the second. -/
  far_right : Point.StrictBetween p ψ.far r

variable {t : τ} {p r : Point N}

namespace IsGap

variable (h : Q.IsGap t p r)
include h

/-- Two crossings into a gap from one end agree in both points. -/
theorem far_eq {φ χ : Q.Crossing} (hφn : φ.near = p) (hφ : Point.StrictBetween p φ.far r)
    (hχn : χ.near = p) (hχ : Point.StrictBetween p χ.far r) : χ.far = φ.far := by
  obtain ⟨q, a, b, hab, h0, h1, h2⟩ := h.exists_between
  have e₁ := points_of_left (φ := φ) hab (fun c ha hb => ⟨(h0 c ha hb).1, (h0 c ha hb).2.2⟩)
    (by omega) hφn hφ
  have e₂ := points_of_left (φ := χ) hab (fun c ha hb => ⟨(h0 c ha hb).1, (h0 c ha hb).2.2⟩)
    (by omega) hχn hχ
  refine Point.eq_of_edge hab (fun c ha hb => (e₂.2.1 c ha hb).2)
    (fun c ha hb => (e₁.2.1 c ha hb).2) ?_
  have := e₁.2.2.2
  have := e₂.2.2.2
  rw [hφn] at *
  rw [hχn] at *
  omega

/-- The points of a gap lie in one region of the other side in each face at its edge. -/
theorem dualRel_of_between {s : Fin 4} (hp : p.OnFace s) (hr : r.OnFace s) {x y : Point N}
    (hx : Point.StrictBetween p x r) (hy : Point.StrictBetween p y r) :
    Q.dualRel (t, s) x y := by
  obtain ⟨a, b, hab, h0, h1, h2⟩ := hx
  have h0' : ∀ c, c ≠ a → c ≠ b → p.1 c = 0 ∧ r.1 c = 0 := fun c ha hb =>
    ⟨(h0 c ha hb).1, (h0 c ha hb).2.2⟩
  obtain ⟨hy0, hy1, hy2⟩ := hy.of_edge hab h0' (by omega)
  have hsp := Point.weight_add hab fun c ha hb => (h0' c ha hb).1
  have hsr := Point.weight_add hab fun c ha hb => (h0' c ha hb).2
  have hsa : s ≠ a := fun e => by
    have hps : p.1 s = 0 := hp
    rw [e] at hps
    omega
  have hsb : s ≠ b := fun e => by
    have hrs : r.1 s = 0 := hr
    rw [e] at hrs
    omega
  suffices ∀ n, ∀ u v : Point N, (∀ c, c ≠ a → c ≠ b → u.1 c = 0 ∧ v.1 c = 0) →
      p.1 b < u.1 b → v.1 b = u.1 b + n → v.1 b < r.1 b → Q.dualRel (t, s) u v by
    rcases le_total (x.1 b) (y.1 b) with e | e
    · exact this (y.1 b - x.1 b) x y (fun c ha hb => ⟨(h0 c ha hb).2.1, hy0 c ha hb⟩) h1
        (by omega) hy2
    · exact Q.dual.rel_symm _ _ _ (this (x.1 b - y.1 b) y x
        (fun c ha hb => ⟨hy0 c ha hb, (h0 c ha hb).2.1⟩) hy1 (by omega) h2)
  intro n
  induction n with
  | zero =>
    intro u v huv hu hn hv
    rw [Point.eq_of_edge hab (fun c ha hb => (huv c ha hb).2) (fun c ha hb => (huv c ha hb).1)
      (by omega)]
    exact Q.dual.rel_refl (t, s) u (huv s hsa hsb).1 (h.notMem_of_between u ⟨a, b, hab,
      fun c ha hb => ⟨(h0' c ha hb).1, (huv c ha hb).1, (h0' c ha hb).2⟩, hu, by omega⟩)
  | succ n ih =>
    intro u v huv hu hn hv
    obtain ⟨w, huw, hw0, hwb⟩ := Point.exists_adj_of_lt hab (fun c ha hb => (huv c ha hb).1)
      (by have := v.le_succ b; omega)
    refine Q.dual.rel_trans _ _ _ _ (Q.dual.rel_adj (t, s) u w (huv s hsa hsb).1 (hw0 s hsa hsb)
      huw ?_ ?_) (ih w v (fun c ha hb => ⟨hw0 c ha hb, (huv c ha hb).2⟩) (by omega) (by omega) hv)
    · exact h.notMem_of_between u ⟨a, b, hab,
        fun c ha hb => ⟨(h0' c ha hb).1, (huv c ha hb).1, (h0' c ha hb).2⟩, hu, by omega⟩
    · exact h.notMem_of_between w ⟨a, b, hab,
        fun c ha hb => ⟨(h0' c ha hb).1, hw0 c ha hb, (h0' c ha hb).2⟩, by omega, by omega⟩

/-- A gap has ends in each face at its edge. -/
theorem exists_gapEnds {s : Fin 4} (hp : p.OnFace s) (hr : r.OnFace s) :
    ∃ φ ψ, Q.IsGapEnds t p r φ ψ ∧ φ.face = s := by
  obtain ⟨φ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, -⟩ := h.exists_ends s hp hr
  exact ⟨φ, _, ⟨h₁, h₅, (h.isRunFamily.sew_spec (h₁ ▸ mem_gapPoints h₄)).2.2.1, h₃, h₆, h₄, h₇⟩, h₂⟩

end IsGap

namespace IsGapEnds

variable {φ ψ : Q.Crossing} (he : Q.IsGapEnds t p r φ ψ)
include he

/-- The ends lie in one face. -/
theorem faceSlot_eq : ψ.faceSlot = φ.faceSlot :=
  Prod.ext (he.tetrahedron_right.trans he.tetrahedron_left.symm) he.face_eq

/-- Both ends of the gap lie on the face. -/
theorem onFace : p.OnFace φ.face ∧ r.OnFace φ.face :=
  ⟨he.near_left ▸ φ.onFace_near, he.near_right ▸ he.face_eq ▸ ψ.onFace_near⟩

/-- The ends face each other. -/
theorem facing (h : Q.IsGap t p r) : Q.dualRel (φ.tetrahedron, φ.face) φ.far ψ.far := by
  rw [he.tetrahedron_left]
  exact h.dualRel_of_between he.onFace.1 he.onFace.2 he.far_left he.far_right

/-- Two different ends: a gap has two sides. -/
theorem ne (h : Q.IsGap t p r) : φ ≠ ψ := fun e => by
  obtain ⟨q, a, b, hab, -, h1, h2⟩ := h.exists_between
  have : p = r := he.near_left.symm.trans ((congrArg Crossing.near e).trans he.near_right)
  subst this
  omega

/-- The ends read from the second end. -/
theorem symm : Q.IsGapEnds t r p ψ φ :=
  ⟨he.tetrahedron_right, he.tetrahedron_left, he.face_eq.symm, he.near_right, he.near_left,
    he.far_right.symm, he.far_left.symm⟩

/-- The ends of a short gap lie on one curve. -/
theorem sameCurve (h : Q.IsShort t p r) : circleSetoid Q.endPerm Q.sidePerm φ ψ := by
  refine sameCurve_iff.2 ⟨he.tetrahedron_right.trans he.tetrahedron_left.symm, ?_,
    Q.dual.conn_of_rel (he.facing h.1)⟩
  rw [he.tetrahedron_left, he.near_left, he.near_right]
  exact h.2

/-- The other faces of the ends are ends. -/
theorem sideFlip : Q.IsGapEnds t p r φ.sideFlip ψ.sideFlip := by
  refine ⟨he.tetrahedron_left, he.tetrahedron_right, ?_, he.near_left, he.near_right, he.far_left,
    he.far_right⟩
  have hf := he.far_left
  obtain ⟨a, b, hab, h0, h1, h2⟩ := he.far_left
  -- there are only two faces at the edge
  have key : ∀ a b s u v : Fin 4, a ≠ b → s ≠ a → s ≠ b → u ≠ a → u ≠ b → v ≠ a → v ≠ b → u ≠ s →
      v ≠ s → v = u := by decide
  have hface : ∀ c : Fin 4, p.OnFace c → r.OnFace c → c ≠ a ∧ c ≠ b := by
    intro c hp hr
    have hsp := Point.weight_add hab fun c ha hb => (h0 c ha hb).1
    have hp' : p.1 c = 0 := hp
    have hr' : r.1 c = 0 := hr
    have := r.le_succ b
    constructor <;> intro e <;> rw [e] at hp' hr' <;> omega
  have hu : p.OnFace φ.sideFlip.face ∧ r.OnFace φ.sideFlip.face := by
    have hp : p.OnFace φ.sideFlip.face := he.near_left ▸ φ.sideFlip.onFace_near
    exact ⟨hp, (hf.onFace φ.sideFlip.onFace_far).2⟩
  have hv : p.OnFace ψ.sideFlip.face ∧ r.OnFace ψ.sideFlip.face :=
    he.far_right.onFace ψ.sideFlip.onFace_far
  exact key a b φ.face _ _ hab (hface _ he.onFace.1 he.onFace.2).1
    (hface _ he.onFace.1 he.onFace.2).2 (hface _ hu.1 hu.2).1 (hface _ hu.1 hu.2).2
    (hface _ hv.1 hv.2).1 (hface _ hv.1 hv.2).2 φ.sideFlip_face_ne
    (he.face_eq ▸ ψ.sideFlip_face_ne)

/-- The ends in a state with the same points. -/
theorem congr (hpts : R.pts = Q.pts) :
    R.IsGapEnds t p r (crossingCongr hpts φ) (crossingCongr hpts ψ) :=
  ⟨he.tetrahedron_left, he.tetrahedron_right, he.face_eq, he.near_left, he.near_right,
    he.far_left, he.far_right⟩

/-- A band between the ends sews them to each other. -/
theorem endPermOf_eq (h : Q.IsGap t p r) (hb : IsBandBy Q R φ ψ) :
    endPermOf hb.band.pts_eq φ = ψ := by
  have hR := (he.congr hb.band.pts_eq).facing (h.congr hb.band.pts_eq)
  have ho : (crossingCongr hb.band.pts_eq φ).IsOtherEnd (crossingCongr hb.band.pts_eq ψ) := by
    refine ⟨fun e => he.ne h ((crossingCongr hb.band.pts_eq).injective e).symm,
      he.tetrahedron_right.trans he.tetrahedron_left.symm, he.face_eq, ?_, hR⟩
    exact (hb.band.rel_iff _ _).2 (Or.inr (Or.inl ⟨hb.band.rel_left, hb.band.rel_right⟩))
  exact (crossingCongr hb.band.pts_eq).injective
    ((crossingCongr_endPermOf hb.band.pts_eq φ).trans ho.endFlip_eq)

/-- **The band at a short gap**: it is good and makes the gap a bigon in the face. -/
theorem exists_band (h : Q.IsShort t p r) (hne : ¬ Q.rel (t, φ.face) p r) :
    ∃ R, IsBandBy Q R φ ψ ∧ IsBandAt Q R (t, φ.face) p r ∧ Q.IsGoodBand R ∧
      R.IsBigon (t, φ.face) p r ∧ R.fillGap t p r = Q.fillGap t p r := by
  obtain ⟨R, hR⟩ := exists_isBandBy φ ψ (he.tetrahedron_right.trans he.tetrahedron_left.symm)
    he.face_eq (he.facing h.1) (by rw [he.tetrahedron_left, he.near_left, he.near_right]; exact hne)
  have hb : IsBandAt Q R (t, φ.face) p r := by
    have := hR.band
    rwa [he.tetrahedron_left, he.near_left, he.near_right] at this
  exact ⟨R, hR, hb, ⟨φ, ψ, hR, Or.inl (he.sameCurve h)⟩, ⟨h.1.congr hb.pts_eq,
    (hb.rel_iff p r).2 (Or.inr (Or.inl ⟨hb.rel_left, hb.rel_right⟩))⟩, hb.fillGap_eq h.1⟩

end IsGapEnds

/-- Two crossings can be joined exactly when their mates on the other side can. -/
theorem joinable_swap_iff {φ ψ : Q.Crossing} :
    Joinable (Q.crossingDualEquiv φ) (Q.crossingDualEquiv ψ) ↔ Joinable φ ψ := by
  have h₀ := Q.swap_endPerm
  have h₁ := Q.swap_sidePerm
  have h₂ := Q.swap_sheetPerm
  set e := Q.crossingDualEquiv
  have back : ∀ {u : Q.Crossing → Q.Crossing} {v : Q.dual.Crossing → Q.dual.Crossing},
      (∀ χ, e (u χ) = v (e χ)) → ∀ χ, e.symm (v χ) = u (e.symm χ) := fun h χ =>
    e.injective (by simp [h])
  refine or_congr ⟨fun h => by
    simpa using circleSetoid_map e.symm (back h₀) (back h₁) h, circleSetoid_map e h₀ h₁⟩
    (not_congr ⟨fun h => ?_, fun h => ?_⟩)
  · have := flagSetoid_le (r := Setoid.comap e.symm Q.componentSetoid)
      (fun x => (Setoid.comap_rel _ _ _ _).2 (back h₀ x ▸ flagSetoid_apply₀ _ _ _ _))
      (fun x => (Setoid.comap_rel _ _ _ _).2 (back h₁ x ▸ flagSetoid_apply₁ _ _ _ _))
      (fun x => (Setoid.comap_rel _ _ _ _).2 (back h₂ x ▸ flagSetoid_apply₂ _ _ _ _)) h
    simpa [Setoid.comap_rel] using this
  · exact flagSetoid_le (r := Setoid.comap e Q.dual.componentSetoid)
      (fun x => (Setoid.comap_rel _ _ _ _).2 (h₀ x ▸ flagSetoid_apply₀ _ _ _ _))
      (fun x => (Setoid.comap_rel _ _ _ _).2 (h₁ x ▸ flagSetoid_apply₁ _ _ _ _))
      (fun x => (Setoid.comap_rel _ _ _ _).2 (h₂ x ▸ flagSetoid_apply₂ _ _ _ _)) h

end NormalSurfaces.State
