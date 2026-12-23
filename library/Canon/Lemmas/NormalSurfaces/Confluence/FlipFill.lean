/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Exchange
import Canon.Lemmas.NormalSurfaces.Confluence.MoveInvariant
import Canon.Lemmas.NormalSurfaces.Confluence.SphereFill
import Canon.Lemmas.NormalSurfaces.Pattern.FillBand
import Canon.Lemmas.NormalSurfaces.Pattern.PillowFill

/-!
# Filling a gap on both sides of a flip

Two states of a flip are filled at one gap.  When the two ends of the gap lie on one curve half
way, as they do when the gap is a bigon of either state, the fills are equal or make a flip.

* `NormalSurfaces.State.IsGapEnds.isSpherical_fillGap`: filling between ends that can be joined.
* `NormalSurfaces.State.fillGap_eq_or_flip`: ends on one curve half way.
* `NormalSurfaces.State.fillGap_eq_or_flip_of_isBigon`, `Flip.fillGap_eq_or_flip`: bigons of
  either state.
-/

open Relation Equiv StateCircles FlagSurface

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

namespace State

variable {Q R : State g N} {f : τ × Fin 4} {p r : Point N}

section Gap

variable {t : τ} {u v : Point N} {χ ω : Q.Crossing}

/-- **The ends of a gap are sewn to one another**, and are all the places at the gap. -/
theorem IsGapEnds.sewing (he : Q.IsGapEnds t u v χ ω) (h : Q.IsGap t u v)
    (hrev : g.HasNoReversedEdge) :
    χ.far ∈ gapPoints g t u v χ.tetrahedron ∧ h.isRunFamily.sew χ = ω ∧
      (∀ x : Q.Crossing, x.far ∈ gapPoints g t u v x.tetrahedron →
        circleSetoid Q.sheetPerm Q.sidePerm χ x ∨
          circleSetoid Q.sheetPerm Q.sidePerm (h.isRunFamily.sew χ) x) ∧
      ¬ circleSetoid Q.sheetPerm Q.sidePerm χ (h.isRunFamily.sew χ) ∧
      χ.sign ≠ (h.isRunFamily.sew χ).sign := by
  obtain ⟨φ, hφt, hφs, hφn, hφf, hψt, hψn, hψf, -, hP, hends, hne, hsign⟩ :=
    h.exists_sewing hrev χ.face he.onFace.1 he.onFace.2
  obtain rfl : φ = χ := Crossing.ext (hφt.trans he.tetrahedron_left.symm) hφs
    (hφn.trans he.near_left.symm) (h.far_eq he.near_left he.far_left hφn hφf)
  exact ⟨hP, Crossing.ext (hψt.trans he.tetrahedron_right.symm)
    ((h.isRunFamily.sew_spec hP).2.2.1.trans he.face_eq.symm) (hψn.trans he.near_right.symm)
    (h.symm.far_eq he.near_right he.far_right.symm hψn hψf.symm), hends, hne, hsign⟩

variable [Finite τ]

/-- **Filling between ends that can be joined keeps spheres.** -/
theorem IsGapEnds.isSpherical_fillGap (he : Q.IsGapEnds t u v χ ω) (h : Q.IsGap t u v)
    (hrev : g.HasNoReversedEdge) (hQ : Q.IsSpherical) (hj : Joinable χ ω) :
    (Q.fillGap t u v).IsSpherical := by
  obtain ⟨hP, rfl, hends, hne, hsign⟩ := he.sewing h hrev
  exact h.isRunFamily.isSpherical_fill hQ hP hends hne (hj.imp (fun e => ⟨e, hsign⟩) id)

/-- The new ends in the face after filling lie on one curve of the sewn half. -/
theorem IsRunFamily.circle_unfill_endPermOf {P : τ → Set (Point N)} (h : Q.IsRunFamily P)
    (h' : R.IsRunFamily P) (hpts : R.pts = Q.pts)
    (hfill : (R.fill P h'.glue).pts = (Q.fill P h.glue).pts)
    (x : (Q.fill P h.glue).Crossing) (hx : x.faceSlot = f) :
    circleSetoid (halfEnd hpts f) h.sewPerm (h.unfill x) (h.unfill (endPermOf hfill x)) := by
  classical
  set e := crossingCongr (Q := Q) hpts
  have hsew : ∀ z, h'.sew (e z) = e (h.sew z) := fun z => by
    by_cases hz : z.far ∈ P z.tetrahedron
    · obtain ⟨hne, ht, hf, hc⟩ := h.sew_spec hz
      exact h'.sew_eq (φ := e z) hz (e.injective.ne hne) ht hf hc
    · rw [h'.sew_of_notMem (φ := e z) hz, h.sew_of_notMem hz]
      exact (sidePerm_crossingCongr hpts z).symm
  have hunfill : ∀ z, h'.unfill (crossingCongr hfill z) = e (h.unfill z) := fun _ => rfl
  -- the chain stays in the face
  let S : Setoid R.Crossing :=
    ⟨fun a b => a.faceSlot = b.faceSlot ∧
      (a.faceSlot = f → circleSetoid (halfEnd hpts f) h.sewPerm (e.symm a) (e.symm b)),
      fun a => ⟨rfl, fun _ => Setoid.refl' _ _⟩,
      fun {a b} hab => ⟨hab.1.symm, fun hb => Setoid.symm' _ (hab.2 (hab.1.trans hb))⟩,
      fun {a b c} hab hbc => ⟨hab.1.trans hbc.1, fun ha =>
        Setoid.trans' _ (hab.2 ha) (hbc.2 (hab.1 ▸ ha))⟩⟩
  have hle : FlagMove.ChainEnd R.endPerm h'.sewPerm h'.unfill ≤ S := by
    refine circleSetoid_le (fun a => ⟨(Crossing.faceSlot_endFlip a).symm, fun ha => ?_⟩)
      fun a => ?_
    · obtain ⟨z, rfl⟩ := e.surjective a
      rw [← crossingCongr_endPermOf hpts, e.symm_apply_apply, e.symm_apply_apply,
        ← halfEnd_of_eq hpts (φ := z) ha]
      exact circleSetoid_left _ _ _
    · by_cases ha : a ∈ Set.range h'.unfill
      · simp only [FlagMove.chainStep, if_pos ha]
        exact S.refl' a
      have hmem : a.far ∈ P a.tetrahedron := by
        by_contra hn
        exact ha ⟨h'.fillCrossingEquiv ⟨a, hn⟩, by simp [unfill]⟩
      simp only [FlagMove.chainStep, if_neg ha, sewPerm_apply]
      obtain ⟨-, ht, hf, -⟩ := h'.sew_spec hmem
      refine ⟨(Prod.ext ht hf).symm, fun _ => ?_⟩
      obtain ⟨z, rfl⟩ := e.surjective a
      rw [hsew, e.symm_apply_apply, e.symm_apply_apply]
      exact circleSetoid_right (halfEnd hpts f) h.sewPerm z
  have := hle (h'.isContraction.chain (crossingCongr hfill x))
  rw [← crossingCongr_endPermOf hfill, hunfill, hunfill] at this
  simpa using this.2 hx

/-- Forward case of `fillGap_eq_or_flip`. -/
private theorem IsBandAt.fillGap_eq_or_flip (hband : IsBandAt Q R f p r)
    (hrev : g.HasNoReversedEdge) (hh : IsHalfSpherical Q R f) (hQ : Q.IsSpherical)
    (hR : R.IsSpherical) (hg : Q.IsGap t u v) (he : Q.IsGapEnds t u v χ ω)
    (hcirc : circleSetoid Q.sidePerm (halfEnd hband.pts_eq f) χ ω) :
    R.fillGap t u v = Q.fillGap t u v ∨ Flip (Q.fillGap t u v) (R.fillGap t u v) := by
  classical
  set hpts := hband.pts_eq
  have hg' := hg.congr hpts
  have hj := hh.joinable_left hQ (.inl hband) hcirc
  have hA := he.isSpherical_fillGap hg hrev hQ hj
  have hB := (he.congr hpts).isSpherical_fillGap hg' hrev hR
    (hh.joinable_right hR (.inl hband) hcirc)
  refine (hband.fill (isGlueInvariant_gapPoints t u v)).imp id fun hb =>
      ⟨hA, hB, f, p, r, .inl hb, ?_⟩
  obtain ⟨φ, ψ, hφt, hφf, hψt, hpφ, hrψ, hby⟩ := hb.exists_isBandBy
  have hφ : φ.faceSlot = f := Prod.ext hφt hφf
  have hψ : ψ.faceSlot = f := Prod.ext hψt (hby.face_eq.trans hφf)
  have hfac : (Q.fillGap t u v).dualRel f φ.far ψ.far := hφ ▸ hby.facing
  refine hb.isHalfSpherical hφ hψ hpφ hrψ hfac hA ?_
  -- it suffices that the new end can be joined to the crossing
  suffices key : Joinable φ (endPermOf hb.pts_eq φ) by
    rcases hb.endPermOf_eq_of_facing hφ hψ hpφ hrψ hfac with e | e <;> rw [e] at key
    · exact key
    refine key.imp (fun c => Setoid.trans' _ c
      (Setoid.symm' _ (circleSetoid_apply_left (Q.fillGap t u v).endPerm _ ψ))) ?_
    exact fun c c' => c (Setoid.trans' _ c' (flagSetoid_apply₀ _ _ _ ψ))
  obtain ⟨hP, hsew, hends, hne, hsign⟩ := he.sewing hg hrev
  set hrun := hg.isRunFamily
  have hxy := hrun.circle_unfill_endPermOf hg'.isRunFamily hpts hb.pts_eq φ hφ
  rw [Contraction.circleSetoid_comm] at hxy
  have hcomm : ∀ {a b}, circleSetoid hrun.sewPerm Q.endPerm a b →
      circleSetoid Q.endPerm hrun.sewPerm a b := fun c =>
    (Contraction.circleSetoid_comm _ _).symm ▸ c
  rcases IsBandAt.halfEnd_eq_or_exists_repair (Or.inl hband) hpts with
    e | ⟨a, b, ha, hb', -, hab, hab', e⟩
  · exact Or.inl (hrun.sameCurve_unfill_iff.2 (hcomm (e ▸ hxy)))
  have hfs := Q.isFlagSurface
  set μ := halfEnd hpts f with hμ
  have hμ₂ : ∀ z, μ (μ z) = z := e ▸ FlagMove.repair_repair hfs.invol₀
  have hμ' : ∀ z, μ z ≠ z := e ▸ FlagMove.repair_ne hfs.ne₀
  have hμs : ∀ z, (μ z).sign = !z.sign := fun z => by
    by_cases hz : z.faceSlot = f
    · rw [hμ, halfEnd_of_eq hpts hz, sign_endPermOf]
    · rw [hμ, halfEnd_of_ne hpts hz]
      exact z.sign_endFlip
  have hdiff := hrun.sidePerm_ne_sewPerm_iff_ends hP hends
  have hsheet := fun z (hz : Q.sidePerm z ≠ hrun.sewPerm z) =>
    hrun.sew_sheetFlip ((hrun.sidePerm_ne_sewPerm_iff z).1 hz)
  obtain ⟨hfs', hsewn⟩ := FlagMove.isSpherical_replace hfs (Q.isSpherical_iff_defect.1 hQ)
    (a := χ) (σ := hrun.sewPerm) hrun.sew_sew hrun.sew_ne hdiff hne
    (fun z _ => hrun.sew_sideFlip z) hsheet
    (hj.imp (fun c => ⟨((hrun.sewPerm_apply χ).trans hsew).symm ▸ c, Crossing.sign,
        Crossing.sign_endFlip, Crossing.sign_sideFlip,
      hsign⟩) fun c => ((hrun.sewPerm_apply χ).trans hsew).symm ▸ c)
  obtain ⟨_, hs⟩ := hh
  have hnew := FlagMove.isSpherical_pillow_replace hμ₂ hμ' hfs hs
    (a := χ) (σ := hrun.sewPerm) hrun.sew_sew hrun.sew_ne hdiff hne
    (fun z _ => hrun.sew_sideFlip z) hsheet
    (Or.inl ⟨(Contraction.circleSetoid_comm _ _).symm ▸ ((hrun.sewPerm_apply χ).trans hsew).symm ▸
        hcirc, Crossing.sign, hμs,
      Crossing.sign_sideFlip, hsign⟩)
  rw [e] at hxy hnew
  obtain ⟨v1, -, -, -⟩ := FlagMove.repair_apply hfs.invol₀ hfs.ne₀ hab
  have hundo := FlagMove.repair_undo hfs.invol₀ hfs.ne₀ hab
  have := FlagMove.circle_or_not_component_pillow (FlagMove.repair_repair hfs.invol₀)
    (FlagMove.repair_ne hfs.ne₀) hrun.sew_sew hrun.sew_ne hfs.invol₂ hfs.ne₂ (hfs.ne₀ a).symm
    (by rw [v1]; exact hab'.symm) hnew
    (hundo.symm ▸ (FlagMove.isSpherical_pillow_iff hfs').2 hsewn)
    (by rw [hundo, v1]; exact not_lens_of_faceSlot ha hb' hab hab') hxy
  rw [hundo] at this
  exact this.imp (fun c => hrun.sameCurve_unfill_iff.2 (hcomm c))
    fun c c' => c (hrun.componentSetoid_unfill_iff.1 c')

/-- **Fills on both sides of a flip**: when the ends of the gap lie on one curve half way, the
two fills are equal or make a flip. -/
theorem fillGap_eq_or_flip (hrev : g.HasNoReversedEdge)
    (hband : IsBandAt Q R f p r ∨ IsBandAt R Q f p r) (hh : IsHalfSpherical Q R f)
    (hQ : Q.IsSpherical) (hR : R.IsSpherical) (hg : Q.IsGap t u v)
    (he : Q.IsGapEnds t u v χ ω) {h : R.pts = Q.pts}
    (hcirc : circleSetoid Q.sidePerm (halfEnd h f) χ ω) :
    R.fillGap t u v = Q.fillGap t u v ∨ Flip (Q.fillGap t u v) (R.fillGap t u v) := by
  rcases hband with hband | hband
  · exact hband.fillGap_eq_or_flip hrev hh hQ hR hg he hcirc
  have hoff : ∀ k, k ≠ f → k ≠ g.partner f → R.rel k = Q.rel k := fun k e e' =>
    (hband.rel_eq k e e').symm
  exact (hband.partner.fillGap_eq_or_flip hrev (hh.swap hoff) hR hQ (hg.congr h) (he.congr h)
    (circleSetoid_map (crossingCongr h) (sidePerm_crossingCongr h)
      (fun z => (halfEnd_swap h hoff z).symm) hcirc)).imp Eq.symm Flip.symm

omit [Finite τ] in
/-- The ends of a bigon are the two ends of an arc. -/
theorem IsGapEnds.endPerm_eq (he : Q.IsGapEnds t u v χ ω) (h : Q.IsGap t u v)
    (hrel : Q.rel χ.faceSlot u v) : Q.endPerm χ = ω :=
  Crossing.IsOtherEnd.endFlip_eq ⟨(he.ne h).symm,
    he.tetrahedron_right.trans he.tetrahedron_left.symm, he.face_eq,
    he.near_left.symm ▸ he.near_right.symm ▸ hrel, he.facing h⟩

end Gap

variable [Finite τ]

/-- A bigon of the second state of a band, away from the glued face. -/
private theorem IsBandAt.fillGap_eq_or_flip_of_bigon (hband : IsBandAt Q R f p r)
    (hrev : g.HasNoReversedEdge) (hh : IsHalfSpherical Q R f) (hQ : Q.IsSpherical)
    (hR : R.IsSpherical) {k : τ × Fin 4} (hk' : k ≠ g.partner f) {u v : Point N}
    (hb : R.IsBigon k u v) :
    R.fillGap k.1 u v = Q.fillGap k.1 u v ∨ Flip (Q.fillGap k.1 u v) (R.fillGap k.1 u v) := by
  set hpts := hband.pts_eq
  have hg : Q.IsGap k.1 u v := hb.isGap.congr hpts.symm
  obtain ⟨hu, hv, -, -⟩ := R.rel_mem' hb.rel
  obtain ⟨χ, ω, he, hface⟩ := hg.exists_gapEnds hu hv
  have hslot : χ.faceSlot = k := Prod.ext he.tetrahedron_left hface
  refine hband.fillGap_eq_or_flip hrev hh hQ hR hg he ?_
  suffices key : halfEnd hpts f χ = ω from key ▸ circleSetoid_right Q.sidePerm _ χ
  by_cases hk : k = f
  · rw [halfEnd_of_eq hpts (hslot.trans hk)]
    apply (crossingCongr hpts).injective
    rw [crossingCongr_endPermOf]
    exact (he.congr hpts).endPerm_eq hb.isGap (show R.rel χ.faceSlot u v from hslot ▸ hb.rel)
  · rw [halfEnd_of_ne hpts (hslot.trans_ne hk)]
    exact he.endPerm_eq hg (hslot ▸ hband.rel_eq k hk hk' ▸ hb.rel)

/-- **Fills at a bigon of either state of a flip** are equal or make a flip. -/
theorem fillGap_eq_or_flip_of_isBigon (hrev : g.HasNoReversedEdge)
    (hband : IsBandAt Q R f p r ∨ IsBandAt R Q f p r) (hh : IsHalfSpherical Q R f)
    (hQ : Q.IsSpherical) (hR : R.IsSpherical) {k : τ × Fin 4} {u v : Point N}
    (hb : Q.IsBigon k u v ∨ R.IsBigon k u v) :
    R.fillGap k.1 u v = Q.fillGap k.1 u v ∨ Flip (Q.fillGap k.1 u v) (R.fillGap k.1 u v) := by
  have main : ∀ {A B : State g N} {f : τ × Fin 4} {p r : Point N}, IsBandAt A B f p r →
      IsHalfSpherical A B f → A.IsSpherical → B.IsSpherical → B.IsBigon k u v →
        B.fillGap k.1 u v = A.fillGap k.1 u v ∨
          Flip (A.fillGap k.1 u v) (B.fillGap k.1 u v) := by
    intro A B f p r hband hh hA hB hb
    by_cases hk : k = g.partner f
    · have hk' : g.partner k ≠ g.partner f := fun e => g.partner_ne k (e.trans hk.symm)
      obtain ⟨hu, hv, -, -⟩ := B.rel_mem' hb.rel
      simpa only [fillGap, (hb.isGap.partner hu hv).2] using
        hband.fillGap_eq_or_flip_of_bigon hrev hh hA hB hk' hb.partner.1
    · exact hband.fillGap_eq_or_flip_of_bigon hrev hh hA hB hk hb
  rcases hband with hband | hband
  · exact main hband hh hQ hR (hb.elim (fun e => e.of_le hband.pts_eq hband.le) id)
  · have hh' := hh.swap fun k e e' => (hband.rel_eq k e e').symm
    exact (main hband.partner hh' hR hQ
      (hb.elim id fun e => e.of_le hband.pts_eq hband.le)).imp Eq.symm Flip.symm

/-- **A flip carried past a bigon fill** of either of its states.  For a bigon of the other side
use `Flip.dual`. -/
theorem Flip.fillGap_eq_or_flip (hf : Flip Q R) (hrev : g.HasNoReversedEdge) {k : τ × Fin 4}
    {u v : Point N} (hb : Q.IsBigon k u v ∨ R.IsBigon k u v) :
    R.fillGap k.1 u v = Q.fillGap k.1 u v ∨ Flip (Q.fillGap k.1 u v) (R.fillGap k.1 u v) :=
  let ⟨_, _, _, hband, hh⟩ := hf.exists_band
  fillGap_eq_or_flip_of_isBigon hrev hband hh hf.left hf.right hb

end State

end NormalSurfaces
