/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.GapBand
import Canon.Lemmas.NormalSurfaces.Pattern.FlagCut

/-!
# A band with a witness divides the other side

Let the two regions of a band be joined on the boundary of the tetrahedron on one side of its
face.  Then the band cuts the uncoloured component between them in two.  To see this the
boundary of one tetrahedron is read as a state of the doubled tetrahedron, in which no face
leads back to the same tetrahedron.  If the regions are joined on both sides, both cuts make
new curves, so the two new sides of the band lie in different components of a union of spheres.

* `NormalSurfaces.boundaryDouble`: the doubled tetrahedron.
* `NormalSurfaces.State.boundaryState`: one tetrahedron boundary, doubled.
* `NormalSurfaces.State.IsBandBy.not_dualConn`: the uncoloured component is cut.
* `NormalSurfaces.State.IsBandBy.not_componentSetoid_endFlip`: two cuts separate.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv StateCircles FlagSurface

namespace NormalSurfaces

/-- Two tetrahedra, each face glued to the face of the same name of the other: no face leads back
to its tetrahedron. -/
def boundaryDouble : TetrahedralGluing (Fin 2) where
  partner f := (f.1.rev, f.2)
  vertexMap _ := 1
  partner_partner f := by simp
  partner_ne := by decide
  vertexMap_self _ := rfl
  vertexMap_partner _ := inv_one.symm

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q R : State g N}

/-- The colours and regions on the boundary of one tetrahedron, on both copies of the doubled
tetrahedron. -/
def boundaryState (Q : State g N) (t : τ) : State boundaryDouble N where
  pts _ := Q.pts t
  rel f := Q.rel (t, f.2)
  mem_map f p _ := by simp [boundaryDouble]
  rel_map f p q h := by simpa [boundaryDouble] using h
  rel_mem f := Q.rel_mem (t, f.2)
  rel_refl f := Q.rel_refl (t, f.2)
  rel_symm f := Q.rel_symm (t, f.2)
  rel_trans f := Q.rel_trans (t, f.2)
  rel_adj f := Q.rel_adj (t, f.2)
  noncrossing f := Q.noncrossing (t, f.2)

variable {φ ψ : Q.Crossing}

/-- A band may be read in the partner tetrahedron. -/
theorem IsBandBy.sheetFlip (h : IsBandBy Q R φ ψ) : IsBandBy Q R φ.sheetFlip ψ.sheetFlip := by
  obtain ⟨t, a, p, x, hpf, hxf, hpx, hpY, hxX⟩ := φ
  obtain ⟨s, b, r, y, hrf, hyf, hry, hrY, hyX⟩ := ψ
  obtain ⟨ht, hf, hfac, hb⟩ := h
  dsimp only at ht hf hfac hb
  subst ht hf
  exact ⟨rfl, rfl, Q.dual.rel_map _ _ _ hfac, hb.partner⟩

open Classical in
/-- **The cut makes two curves** when the partner of the face is in another tetrahedron. -/
theorem IsBandBy.not_sameCurve_endFlip_of_ne [Finite τ] (h : IsBandBy Q R φ ψ)
    (hne : φ.sheetFlip.tetrahedron ≠ φ.tetrahedron)
    (h₁ : circleSetoid Q.endPerm Q.sidePerm φ ψ) :
    ¬ circleSetoid R.endPerm R.sidePerm (crossingCongr h.band.pts_eq φ)
      (crossingCongr h.band.pts_eq φ.endFlip) := by
  obtain ⟨ψ', ρ, hmem, hsign, hab, hab', hρ₀, hρ₂, hρ, hband⟩ :=
    h.band.exists_endPermOf_eq rfl h.faceSlot_eq h.band.rel_left h.band.rel_right h.facing
  have hQ := Q.isFlagSurface
  have h₁' : circleSetoid Q.sidePerm Q.endPerm φ ψ' := by
    refine sameCurve_comm.1 ?_
    rcases hmem with rfl | rfl
    · exact h₁
    · exact Setoid.trans' _ h₁ (circleSetoid_apply_left Q.endPerm Q.sidePerm ψ)
  obtain ⟨-, hcut⟩ := FlagMove.numCircles_repair_of_circle hQ.invol₁ hQ.ne₁ hQ.invol₀ hQ.ne₀
    hab hab' Crossing.sign_sideFlip Crossing.sign_endFlip hsign h₁'
  have hψ : ψ'.tetrahedron = φ.tetrahedron := ((sameCurve_iff.1 (sameCurve_comm.2 h₁')).1)
  intro hR
  refine hcut ?_
  rw [sameCurve_crossingCongr_iff, hband] at hR
  refine circleSetoid_of_agree_on (K := {w | circleSetoid Q.sidePerm
      (FlagMove.band Q.endPerm Q.sheetPerm φ ψ') φ w})
    (fun p q e hp => Setoid.trans' _ hp e) (fun w hw => ?_)
    (show φ ∈ {w | circleSetoid Q.sidePerm (FlagMove.band Q.endPerm Q.sheetPerm φ ψ') φ w} from
      (circleSetoid Q.sidePerm (FlagMove.band Q.endPerm Q.sheetPerm φ ψ')).refl' φ) hR
  -- a curve after the band stays in the tetrahedron
  have hwt : w.tetrahedron = φ.tetrahedron := by
    have hw' : circleSetoid Q.sidePerm (endPermOf h.band.pts_eq) φ w := by
      rw [hband]; exact hw
    exact (sameCurve_iff.1 ((sameCurve_crossingCongr_iff h.band.pts_eq).2 hw')).1
  have hfs : ∀ χ : Q.Crossing, χ.endFlip.tetrahedron = χ.tetrahedron := fun χ =>
    χ.isOtherEnd_endFlip.2.1
  have hfar : ∀ χ : Q.Crossing, χ.faceSlot = φ.faceSlot →
      w ≠ χ.sheetFlip := fun χ hχ e => hne (by
    rw [← hwt, e]
    exact congrArg (fun f => (g.partner f).1) hχ.symm)
  have hψs : ψ'.faceSlot = φ.faceSlot := by
    rcases hmem with rfl | rfl
    · exact h.faceSlot_eq
    · exact ψ.faceSlot_endFlip.trans h.faceSlot_eq
  refine FlagMove.repair_of_ne (FlagMove.repair_repair hQ.invol₀) (hfar φ rfl) ?_
    (hfar ψ' hψs) ?_
  · rw [FlagMove.repair_apply_mate hQ hρ₀ hρ₂ hρ rfl]
    exact hfar φ.endFlip φ.faceSlot_endFlip
  · rw [FlagMove.repair_apply_mate hQ hρ₀ hρ₂ hρ hρ.symm]
    exact hfar ψ'.endFlip (ψ'.faceSlot_endFlip.trans hψs)

/-- **A band with a witness cuts the uncoloured component** of that tetrahedron. -/
theorem IsBandBy.not_dualConn (h : IsBandBy Q R φ ψ)
    (hc : Q.Conn φ.tetrahedron φ.near ψ.near) :
    ¬ R.dual.Conn φ.tetrahedron φ.far φ.endFlip.far := by
  obtain ⟨t, a, p, x, hpf, hxf, hpx, hpY, hxX⟩ := φ
  obtain ⟨s, b, r, y, hrf, hyf, hry, hrY, hyX⟩ := ψ
  obtain ⟨ht, hf, hfac, hb⟩ := h
  dsimp only at ht hf hfac hb hc
  subst ht hf
  set φ : Q.Crossing := ⟨s, b, p, x, hpf, hxf, hpx, hpY, hxX⟩
  let Q₂ := Q.boundaryState s
  let φ₂ : Q₂.Crossing := ⟨0, b, p, x, hpf, hxf, hpx, hpY, hxX⟩
  let ψ₂ : Q₂.Crossing := ⟨0, b, r, y, hrf, hyf, hry, hrY, hyX⟩
  obtain ⟨R₂, h₂⟩ := exists_isBandBy φ₂ ψ₂ rfl rfl hfac hb.not_rel
  obtain ⟨hne, het, hef, herel, hedual⟩ := φ.isOtherEnd_endFlip
  let ω : Q₂.Crossing := ⟨0, φ.endFlip.face, φ.endFlip.near, φ.endFlip.far, φ.endFlip.onFace_near,
    φ.endFlip.onFace_far, φ.endFlip.adj, (het ▸ φ.endFlip.near_mem :),
    (het ▸ φ.endFlip.far_notMem :)⟩
  have hω : φ₂.endFlip = ω := by
    refine Crossing.IsOtherEnd.endFlip_eq ⟨fun e => hne ?_, rfl, hef, herel, hedual⟩
    exact Crossing.ext het (congrArg (fun χ : Q₂.Crossing => χ.face) e)
      (congrArg (fun χ : Q₂.Crossing => χ.near) e) (congrArg (fun χ : Q₂.Crossing => χ.far) e)
  -- the regions after the band in the double are regions after the band
  have hle : ∀ c u v, R₂.rel (0, c) u v → R.rel (s, c) u v := by
    intro c u v e
    by_cases hcb : c = b
    · subst hcb
      exact (hb.rel_iff u v).2 ((h₂.band.rel_iff u v).1 e)
    · rw [h₂.band.rel_eq (0, c) (fun e => hcb (congrArg Prod.snd e))
        (fun e => hcb (congrArg Prod.snd e))] at e
      exact hb.le.2 _ _ _ e
  have hpts : ∀ i, R₂.pts i = R.pts s := fun i => by rw [h₂.band.pts_eq, hb.pts_eq]; rfl
  have hdual : ∀ c u v, R.dual.rel (s, c) u v → R₂.dual.rel ((0 : Fin 2), c) u v := by
    intro c u v ⟨hu, hv, huX, hvX, hsep⟩
    exact ⟨hu, hv, fun e => huX (hpts 0 ▸ e), fun e => hvX (hpts 0 ▸ e),
      fun a a' e => hsep a a' (hle c a a' e)⟩
  intro hR
  refine h₂.not_sameCurve_endFlip_of_ne (show (0 : Fin 2).rev ≠ 0 by decide)
    (sameCurve_iff.2 ⟨rfl, hc, Q₂.dual.conn_of_rel hfac⟩) (sameCurve_iff.2 ⟨?_, ?_, ?_⟩)
  · rw [hω]
    rfl
  · rw [hω]
    exact (Q₂.conn_of_rel (t := (0 : Fin 2)) herel).mono h₂.band.le
  · rw [hω]
    exact ⟨fun e => hR.1 (hpts 0 ▸ e), fun e => hR.2.1 (hpts 0 ▸ e),
      Relation.EqvGen.mono (fun u v ⟨c, hc⟩ => ⟨c, hdual c u v hc⟩) _ _ hR.2.2⟩

open Classical in
/-- **Two cuts separate**: after a band between regions that are joined on the boundaries of the
tetrahedra on both sides of its face the new sides lie in different components. -/
theorem IsBandBy.not_componentSetoid_endFlip [Finite τ] (h : IsBandBy Q R φ ψ)
    (hQ : Q.IsSpherical) (hc : Q.Conn φ.tetrahedron φ.near ψ.near)
    (hc' : Q.Conn φ.sheetFlip.tetrahedron φ.sheetFlip.near ψ.sheetFlip.near) :
    ¬ R.componentSetoid (crossingCongr h.band.pts_eq φ)
      (crossingCongr h.band.pts_eq φ.endFlip) := by
  have h₁ : circleSetoid Q.endPerm Q.sidePerm φ ψ :=
    sameCurve_iff.2 ⟨h.tetrahedron_eq, hc, Q.dual.conn_of_rel h.facing⟩
  have hcut := h.sheetFlip.not_dualConn hc'
  obtain ⟨ψ', ρ, hmem, hsign, hab, hab', hρ₀, hρ₂, hρ, hband⟩ :=
    h.band.exists_endPermOf_eq rfl h.faceSlot_eq h.band.rel_left h.band.rel_right h.facing
  have hf := Q.isFlagSurface
  have h₁' : circleSetoid Q.sidePerm Q.endPerm φ ψ' := by
    refine sameCurve_comm.1 ?_
    rcases hmem with rfl | rfl
    · exact h₁
    · exact Setoid.trans' _ h₁ (circleSetoid_apply_left Q.endPerm Q.sidePerm ψ)
  obtain ⟨hF, -⟩ := FlagMove.numCircles_repair_of_circle hf.invol₁ hf.ne₁ hf.invol₀ hf.ne₀
    hab hab' Crossing.sign_sideFlip Crossing.sign_endFlip hsign h₁'
  rw [componentSetoid_crossingCongr_iff, hband]
  intro hsep
  obtain ⟨hfs, -⟩ := FlagMove.isFlagSurface_band hf hab hρ₀ hρ₂ hρ
  have hle : Nat.card (Quotient (flagSetoid (FlagMove.band Q.endPerm Q.sheetPerm φ ψ')
      Q.sidePerm Q.sheetPerm)) ≤
      Nat.card (Quotient (flagSetoid Q.endPerm Q.sidePerm Q.sheetPerm)) :=
    Setoid.card_quotient_le_of_le ((FlagMove.flagSetoid_le_band_sup hf hab hρ₀ hρ₂ hρ).trans
      (Setoid.sup_ofPair_eq_self _ hsep).le)
  have hd := FlagMove.defect_nonneg hfs
  have hsph := Q.isSpherical_iff_defect.1 hQ
  have hV : numCircles (FlagMove.band Q.endPerm Q.sheetPerm φ ψ') Q.sheetPerm =
      numCircles Q.endPerm Q.sheetPerm := by
    have := hfs.card_eq_four_mul
    have := hf.card_eq_four_mul
    omega
  have hcomm := Contraction.numCircles_comm (H := Q.Crossing)
  unfold FlagMove.IsSpherical FlagMove.defect eulerChar at hsph
  unfold FlagMove.defect eulerChar at hd
  rw [hV, hcomm (FlagMove.band Q.endPerm Q.sheetPerm φ ψ') Q.sidePerm] at hd
  rw [hcomm Q.endPerm Q.sidePerm] at hsph
  have hmate := FlagMove.repair_apply_mate hf hρ₀ hρ₂ hρ (v := φ) rfl
  -- the second cut cannot join: it would undo the cut of the partner tetrahedron
  have hjoin : ¬ circleSetoid Q.sidePerm (FlagMove.band Q.endPerm Q.sheetPerm φ ψ')
      (Q.sheetPerm φ) (FlagMove.repair Q.endPerm φ ψ' (Q.sheetPerm φ)) := fun e => by
    rw [hmate] at e
    have e' : circleSetoid Q.sidePerm (endPermOf h.band.pts_eq) φ.sheetFlip
        φ.endFlip.sheetFlip := by
      rw [hband]; exact e
    have := (sameCurve_iff.1 ((sameCurve_crossingCongr_iff h.band.pts_eq).2 e')).2.2
    rw [← Crossing.endFlip_sheetFlip] at this
    exact hcut this
  rcases FlagMove.numCircles_repair hf.invol₁ hf.ne₁
      (FlagMove.repair_repair (a := φ) (b := ψ') hf.invol₀)
      (FlagMove.repair_ne (a := φ) (b := ψ') hf.ne₀) (Q.sheetPerm.injective.ne hab)
      (hmate ▸ Q.sheetPerm.injective.ne hab') with ⟨-, -, e⟩ | ⟨hF', -, -⟩ | ⟨-, -, e, -⟩
  · exact hjoin e
  · change numCircles Q.sidePerm (FlagMove.band Q.endPerm Q.sheetPerm φ ψ') = _ at hF'
    omega
  · exact hjoin e

end State

end NormalSurfaces
