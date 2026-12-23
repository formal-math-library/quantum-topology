/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Band
import Canon.Lemmas.NormalSurfaces.Pattern.CurveClasses
import Canon.Lemmas.NormalSurfaces.Pattern.CurveSign
import Canon.Lemmas.NormalSurfaces.Pattern.DualFlags
import Canon.Lemmas.NormalSurfaces.Pattern.FillRel
import Canon.Lemmas.NormalSurfaces.Pattern.FlagBand

/-!
# The surface after a band

A band keeps the points, so it keeps the crossings.  Two crossings in the regions that it joins
face each other when their uncoloured points lie in one region of the other side; their arcs, and
the images of these in the glued face, are then joined the other way and no others change.

* `NormalSurfaces.State.crossingCongr`, `endPermOf`: the crossings and the ends after a band.
* `NormalSurfaces.State.IsBandAt.exists_endPermOf_eq`: **the change of the ends is the band of
  flags at two facing crossings.**
* `NormalSurfaces.State.IsBandAt.isSpherical`: a band between regions that are joined on the
  boundary of the tetrahedron, or between different components, keeps spheres.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv StateCircles FlagSurface

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q R : State g N}

namespace Crossing

/-- The face of a crossing, with its tetrahedron. -/
def faceSlot (φ : Q.Crossing) : τ × Fin 4 :=
  (φ.tetrahedron, φ.face)

/-- The two ends of an arc lie in one face. -/
theorem faceSlot_endFlip (φ : Q.Crossing) : φ.endFlip.faceSlot = φ.faceSlot :=
  Prod.ext φ.isOtherEnd_endFlip.2.1 φ.isOtherEnd_endFlip.2.2.1

/-- A chord to a region beyond the uncoloured point of an arc separates its two ends. -/
theorem not_sameSide_endFlip {f : τ × Fin 4} {φ : Q.Crossing} (hφ : φ.faceSlot = f) {y z : Point N}
    (hy : y.OnFace f.2) (hyY : y ∈ Q.pts f.1) (hz : Q.dualRel f φ.far z) (hyz : y.Adj z)
    (hne : ¬ Q.rel f φ.near y) :
    ¬ SameSide (φ.near.key f.2) (y.key f.2) (φ.far.key f.2) (φ.endFlip.far.key f.2) := by
  subst hφ
  dsimp only [faceSlot] at *
  obtain ⟨-, ht, ha, hn, hd⟩ := φ.isOtherEnd_endFlip
  obtain ⟨-, hz', -, hzX, hsep⟩ := hz
  have hn' := (Q.rel_mem' hn).2.1
  have hy' : y ≠ φ.endFlip.near := fun e => hne (e ▸ hn)
  have hne' : y ≠ φ.near := fun e => by
    subst e
    exact hne (Q.rel_refl _ _ φ.onFace_near φ.near_mem)
  have s₁ := hsep _ _ hn
  have s₂ := Point.sameSide_of_adj φ.onFace_near hn' hy hz' hyz hne'.symm
    (fun e => hzX (e ▸ φ.near_mem)) hy'.symm (fun e => hzX (e ▸ (Q.rel_mem' hn).2.2.2))
  have k₁ := Q.key_ne (f := (φ.tetrahedron, φ.face)) φ.onFace_near φ.onFace_far φ.near_mem
    φ.far_notMem
  have k₂ := Q.key_ne (f := (φ.tetrahedron, φ.face)) φ.onFace_near hd.2.1 φ.near_mem hd.2.2.2.1
  have k₃ := Q.key_ne (f := (φ.tetrahedron, φ.face)) hy φ.onFace_far hyY φ.far_notMem
  have k₄ := Q.key_ne (f := (φ.tetrahedron, φ.face)) hy hd.2.1 hyY hd.2.2.2.1
  have k₅ : y.key φ.face ≠ φ.near.key φ.face := fun e =>
    hne' (Point.key_injective hy φ.onFace_near e)
  have k₆ : y.key φ.face ≠ φ.endFlip.near.key φ.face := fun e =>
    hy' (Point.key_injective hy hn' e)
  have b₁ := Point.key_lt φ.onFace_near
  have b₂ := Point.key_lt φ.onFace_far
  have b₃ := Point.key_lt hy
  have b₄ := Point.key_lt hn'
  have b₅ := Point.key_lt hd.2.1
  have hfw := isForward_endFlip_iff φ
  intro hs
  by_cases h : φ.IsForward
  · have h' := backward_of_not_isForward fun e => hfw.1 e h
    rw [ha] at h'
    unfold IsForward at h
    unfold SameSide at hs s₁ s₂
    dsimp only at *
    omega
  · have h' := hfw.2 h
    have := backward_of_not_isForward h
    unfold IsForward at h'
    rw [ha] at h'
    unfold SameSide at hs s₁ s₂
    dsimp only at *
    omega

end Crossing

/-- Between two regions of a face and two regions of the other side there are no four
adjacencies. -/
theorem dualRel_of_two_pairs {f : τ × Fin 4} {x y u v x' y' u' v' : Point N}
    (hxy : Q.rel f x y) (huv : Q.rel f u v) (hne : ¬ Q.rel f x u)
    (hx : x.Adj x') (hy : y.Adj y') (hu : u.Adj u') (hv : v.Adj v')
    (hxu : Q.dualRel f x' u') (hyv : Q.dualRel f y' v') : Q.dualRel f x' y' := by
  refine ⟨hxu.1, hyv.1, hxu.2.2.1, hyv.2.2.1, fun a b hab => ?_⟩
  obtain ⟨ha, hb, haY, hbY⟩ := Q.rel_mem' hab
  have side : ∀ {p q p' q' : Point N}, Q.rel f p q → p.Adj p' → q.Adj q' → p'.OnFace f.2 →
      q'.OnFace f.2 → p' ∉ Q.pts f.1 → q' ∉ Q.pts f.1 → ¬ Q.rel f a p →
        SameSide (a.key f.2) (b.key f.2) (p'.key f.2) (q'.key f.2) := by
    intro p q p' q' hpq hp hq hp' hq' hpX hqX hap
    obtain ⟨hpf, hqf, -, -⟩ := Q.rel_mem' hpq
    have haq : ¬ Q.rel f a q := fun e => hap (Q.rel_trans _ _ _ _ e (Q.rel_symm _ _ _ hpq))
    have e₁ := Point.sameSide_of_adj ha hb hpf hp' hp
      (fun e => hap (e ▸ Q.rel_refl _ _ ha haY)) (fun e => hpX (e ▸ haY))
      (fun e => hap (e ▸ hab)) (fun e => hpX (e ▸ hbY))
    have e₃ := Point.sameSide_of_adj ha hb hqf hq' hq
      (fun e => haq (e ▸ Q.rel_refl _ _ ha haY)) (fun e => hqX (e ▸ haY))
      (fun e => haq (e ▸ hab)) (fun e => hqX (e ▸ hbY))
    have e₂ : SameSide (a.key f.2) (b.key f.2) (p.key f.2) (q.key f.2) :=
      by_contra fun e => hap (Q.noncrossing f a b p q hab hpq e)
    exact (e₁.symm.trans e₂).trans e₃
  by_cases hax : Q.rel f a x
  · have := side huv hu hv hxu.2.1 hyv.2.1 hxu.2.2.2.1 hyv.2.2.2.1
      fun e => hne (Q.rel_trans _ _ _ _ (Q.rel_symm _ _ _ hax) e)
    exact ((hxu.2.2.2.2 a b hab).trans this).trans (hyv.2.2.2.2 a b hab).symm
  · exact side hxy hx hy hxu.1 hyv.1 hxu.2.2.1 hyv.2.2.1 hax

/-- States with the same points have the same crossings. -/
def crossingCongr (h : R.pts = Q.pts) : Q.Crossing ≃ R.Crossing where
  toFun φ := ⟨φ.tetrahedron, φ.face, φ.near, φ.far, φ.onFace_near, φ.onFace_far, φ.adj,
    h ▸ φ.near_mem, h ▸ φ.far_notMem⟩
  invFun φ := ⟨φ.tetrahedron, φ.face, φ.near, φ.far, φ.onFace_near, φ.onFace_far, φ.adj,
    h ▸ φ.near_mem, h ▸ φ.far_notMem⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- States with the same points have the same weight. -/
theorem weight_eq_of_pts_eq (h : R.pts = Q.pts) : R.weight = Q.weight :=
  (Nat.card_congr (crossingCongr h)).symm

/-- The change of the end in a state with the same points, on the crossings of the first. -/
noncomputable def endPermOf (h : R.pts = Q.pts) : Perm Q.Crossing :=
  (crossingCongr h).trans (R.endPerm.trans (crossingCongr h).symm)

/-- The ends of the second state, on the crossings of the first, are its ends. -/
theorem crossingCongr_endPermOf (h : R.pts = Q.pts) (φ : Q.Crossing) :
    crossingCongr h (endPermOf h φ) = R.endPerm (crossingCongr h φ) :=
  (crossingCongr h).apply_symm_apply _

variable {f : τ × Fin 4} {p r : Point N}

/-- A band may be read in the glued face. -/
theorem IsBandAt.partner (h : IsBandAt Q R f p r) :
    IsBandAt Q R (g.partner f) (p.map (g.vertexMap f)) (r.map (g.vertexMap f)) := by
  have back : ∀ (S : State g N) (a b : Point N), S.rel f a b ↔
      S.rel (g.partner f) (a.map (g.vertexMap f)) (b.map (g.vertexMap f)) := fun S a b =>
    ⟨S.rel_map f a b, fun e => by
      simpa [g.partner_partner, g.vertexMap_partner, ← Point.map_mul] using S.rel_map _ _ _ e⟩
  refine ⟨(back Q p p).1 h.rel_left, (back Q r r).1 h.rel_right,
    fun e => h.not_rel ((back Q p r).2 e), h.pts_eq,
    fun k e e' => h.rel_eq k (by rwa [g.partner_partner] at e') e, fun x y => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x', x'.map (g.vertexMap f) = x :=
    ⟨x.map (g.vertexMap f)⁻¹, by simp [← Point.map_mul]⟩
  obtain ⟨y, rfl⟩ : ∃ y', y'.map (g.vertexMap f) = y :=
    ⟨y.map (g.vertexMap f)⁻¹, by simp [← Point.map_mul]⟩
  simp only [← back, h.rel_iff]

/-- The ends after a band lie in the same face, in regions that are joined afterwards. -/
theorem IsBandAt.endPermOf_spec (h : IsBandAt Q R f p r) (φ : Q.Crossing) :
    endPermOf h.pts_eq φ ≠ φ ∧ (endPermOf h.pts_eq φ).faceSlot = φ.faceSlot ∧
      R.rel φ.faceSlot φ.near (endPermOf h.pts_eq φ).near ∧
      R.dualRel φ.faceSlot φ.far (endPermOf h.pts_eq φ).far ∧
      Q.dualRel φ.faceSlot φ.far (endPermOf h.pts_eq φ).far := by
  obtain ⟨hne, ht, ha, hn, hd⟩ := (crossingCongr h.pts_eq φ).isOtherEnd_endFlip
  exact ⟨fun e => hne ((crossingCongr_endPermOf h.pts_eq φ).symm.trans
      (congrArg (crossingCongr h.pts_eq) e)),
    Prod.ext ht ha, hn, hd, (dual_anti h.le).2 _ _ _ hd⟩

/-- An end stays when its new partner lies in its old region. -/
theorem IsBandAt.endPermOf_eq_of_rel (h : IsBandAt Q R f p r) {φ : Q.Crossing}
    (hrel : Q.rel φ.faceSlot φ.near (endPermOf h.pts_eq φ).near) :
    endPermOf h.pts_eq φ = Q.endPerm φ := by
  obtain ⟨hne, hs, -, -, hd⟩ := h.endPermOf_spec φ
  exact (Crossing.eq_or_eq_endFlip (congrArg Prod.fst hs) (congrArg Prod.snd hs) hrel
    hd).resolve_left hne

/-- Changing the tetrahedron commutes with the ends after a band. -/
theorem endPermOf_sheetPerm (hpts : R.pts = Q.pts) (φ : Q.Crossing) :
    endPermOf hpts (Q.sheetPerm φ) = Q.sheetPerm (endPermOf hpts φ) := by
  have h₂ : ∀ χ, crossingCongr hpts (Q.sheetPerm χ) = R.sheetPerm (crossingCongr hpts χ) :=
    fun _ => rfl
  apply (crossingCongr hpts).injective
  rw [crossingCongr_endPermOf, h₂, h₂, crossingCongr_endPermOf]
  exact R.isFlagSurface.comm _

/-- The new ends of an arc have different signs. -/
theorem sign_endPermOf (hpts : R.pts = Q.pts) (φ : Q.Crossing) :
    (endPermOf hpts φ).sign = !φ.sign :=
  (congrArg Crossing.sign (crossingCongr_endPermOf hpts φ)).trans
    (Crossing.sign_endFlip (crossingCongr hpts φ))

/-- At a pair of facing crossings in the joined regions the end changes. -/
theorem IsBandAt.endPermOf_eq_of_facing (h : IsBandAt Q R f p r) {φ ψ : Q.Crossing}
    (hφ : φ.faceSlot = f) (hψ : ψ.faceSlot = f) (hp : Q.rel f p φ.near) (hr : Q.rel f r ψ.near)
    (hfac : Q.dualRel f φ.far ψ.far) :
    endPermOf h.pts_eq φ = ψ ∨ endPermOf h.pts_eq φ = ψ.endFlip := by
  obtain ⟨-, hs, hn, hd, hd'⟩ := h.endPermOf_spec φ
  have hne : ¬ Q.rel f φ.near ψ.near := fun e => h.not_rel (Q.rel_trans _ _ _ _ hp
    (Q.rel_trans _ _ _ _ e (Q.rel_symm _ _ _ hr)))
  have hcut : endPermOf h.pts_eq φ ≠ φ.endFlip := fun e => by
    rw [hφ, e] at hd
    have := congrArg Prod.snd hψ
    refine Crossing.not_sameSide_endFlip hφ (Q.rel_mem' hr).2.1 (Q.rel_mem' hr).2.2.2 hfac ψ.adj
      hne (hd.2.2.2.2 _ _ ((h.rel_iff _ _).2 (Or.inr (Or.inl ⟨Q.rel_symm _ _ _ hp, hr⟩))))
  rw [hφ] at hn hd'
  rcases (h.rel_iff _ _).1 hn with e | ⟨-, e⟩ | ⟨e, -⟩
  · exact absurd (h.endPermOf_eq_of_rel (hφ.symm ▸ e)) hcut
  · exact Crossing.eq_or_eq_endFlip (congrArg Prod.fst (hs.trans (hφ.trans hψ.symm)))
      (congrArg Prod.snd (hs.trans (hφ.trans hψ.symm)))
      (show Q.rel ψ.faceSlot _ _ from hψ.symm ▸ Q.rel_trans _ _ _ _ (Q.rel_symm _ _ _ hr) e)
      (show Q.dualRel ψ.faceSlot _ _ from
        hψ.symm ▸ Q.dual.rel_trans _ _ _ _ (Q.dual.rel_symm _ _ _ hfac) hd')
  · exact absurd (Q.rel_trans _ _ _ _ hp e) h.not_rel

/-- A choice of one of the two sheets at each face: it agrees on the crossings of a slot. -/
theorem exists_sheetHalf [Finite τ] (Q : State g N) :
    ∃ ρ : Q.Crossing → Bool, (∀ χ, ρ (Q.endPerm χ) = ρ χ) ∧
      (∀ χ, ρ (Q.sheetPerm χ) = !ρ χ) ∧ ∀ φ ψ, φ.faceSlot = ψ.faceSlot → ρ φ = ρ ψ := by
  obtain ⟨n, ⟨code⟩⟩ := Finite.exists_equiv_fin (τ × Fin 4)
  refine ⟨fun χ => decide (code χ.faceSlot < code (g.partner χ.faceSlot)), fun χ => ?_,
    fun χ => ?_, fun φ ψ e => by simp only [e]⟩
  · change decide (code χ.endFlip.faceSlot < code (g.partner χ.endFlip.faceSlot)) = _
    rw [χ.faceSlot_endFlip]
  · change decide (code (g.partner χ.faceSlot) < code (g.partner (g.partner χ.faceSlot))) =
      !decide (code χ.faceSlot < code (g.partner χ.faceSlot))
    rw [g.partner_partner, ← decide_not]
    exact decide_eq_decide.2 ⟨fun h => h.asymm, fun h => (not_lt.1 h).lt_of_ne
      fun e => g.partner_ne _ (code.injective e)⟩

/-- **The ends after a band**: two facing arcs in the joined regions, and their images, are
joined the other way.  The half `ρ` tells the two sides of each face apart. -/
theorem IsBandAt.exists_endPermOf_eq [Finite τ] [DecidableEq Q.Crossing]
    (h : IsBandAt Q R f p r) {φ ψ : Q.Crossing}
    (hφ : φ.faceSlot = f) (hψ : ψ.faceSlot = f) (hp : Q.rel f p φ.near) (hr : Q.rel f r ψ.near)
    (hfac : Q.dualRel f φ.far ψ.far) :
    ∃ (ψ' : Q.Crossing) (ρ : Q.Crossing → Bool), (ψ' = ψ ∨ ψ' = ψ.endFlip) ∧
      φ.sign ≠ ψ'.sign ∧ φ ≠ ψ' ∧ Q.endPerm φ ≠ ψ' ∧ (∀ χ, ρ (Q.endPerm χ) = ρ χ) ∧
      (∀ χ, ρ (Q.sheetPerm χ) = !ρ χ) ∧ ρ φ = ρ ψ' ∧
      endPermOf h.pts_eq = FlagMove.band Q.endPerm Q.sheetPerm φ ψ' := by
  set ψ' := endPermOf h.pts_eq φ with hψ'
  set ε := endPermOf (Q := Q) h.pts_eq
  obtain ⟨hφne, hψf, -, -, hd'⟩ := h.endPermOf_spec φ
  rw [hφ] at hψf hd'
  have hends : ∀ χ : Q.Crossing, χ.faceSlot = f → Q.rel f χ.near (Q.endPerm χ).near :=
    fun χ hχ => hχ ▸ χ.isOtherEnd_endFlip.2.2.2.1
  have hmem := h.endPermOf_eq_of_facing hφ hψ hp hr hfac
  have hr' : Q.rel f r ψ'.near := by
    rcases hmem with e | e <;> rw [hψ', e]
    · exact hr
    · exact Q.rel_trans _ _ _ _ hr (hends ψ hψ)
  have hne : ¬ Q.rel f φ.near ψ'.near := fun e => h.not_rel
    (Q.rel_trans _ _ _ _ hp (Q.rel_trans _ _ _ _ e (Q.rel_symm _ _ _ hr')))
  have hab : φ ≠ ψ' := hφne.symm
  have hab' : Q.endPerm φ ≠ ψ' := fun e => hne (e ▸ hends φ hφ)
  have hinv : ∀ χ, ε (ε χ) = χ := fun χ => (crossingCongr h.pts_eq).injective (by
    rw [crossingCongr_endPermOf, crossingCongr_endPermOf]
    exact R.isFlagSurface.invol₀ _)
  have hpick : ∀ χ ω : Q.Crossing, ω.faceSlot = χ.faceSlot → Q.rel χ.faceSlot χ.near ω.near →
      Q.dualRel χ.faceSlot χ.far ω.far → ω = χ ∨ ω = χ.endFlip := fun χ ω e =>
    Crossing.eq_or_eq_endFlip (congrArg Prod.fst e) (congrArg Prod.snd e)
  -- only four ends change in the face
  have hfour : ∀ χ : Q.Crossing, χ.faceSlot = f → ¬ Q.rel f χ.near (ε χ).near →
      χ = φ ∨ χ = φ.endFlip ∨ χ = ψ' ∨ χ = ψ'.endFlip := by
    intro χ hχ hn
    obtain ⟨-, -, hR, -, hd⟩ := h.endPermOf_spec χ
    rw [hχ] at hR hd
    rcases ((h.rel_iff _ _).1 hR).resolve_left hn with ⟨c, d⟩ | ⟨c, d⟩
    · have a : Q.rel f φ.near χ.near :=
        Q.rel_trans _ _ _ _ (Q.rel_symm _ _ _ hp) (Q.rel_symm _ _ _ c)
      have b : Q.rel f ψ'.near (ε χ).near := Q.rel_trans _ _ _ _ (Q.rel_symm _ _ _ hr') d
      have := dualRel_of_two_pairs a b hne φ.adj χ.adj ψ'.adj (ε χ).adj hd' hd
      rcases hpick φ χ (hχ.trans hφ.symm) (hφ.symm ▸ a) (hφ.symm ▸ this) with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · have a : Q.rel f φ.near (ε χ).near := Q.rel_trans _ _ _ _ (Q.rel_symm _ _ _ hp) d
      have b : Q.rel f ψ'.near χ.near :=
        Q.rel_trans _ _ _ _ (Q.rel_symm _ _ _ hr') (Q.rel_symm _ _ _ c)
      have e := dualRel_of_two_pairs a b hne φ.adj (ε χ).adj ψ'.adj χ.adj hd'
        (Q.dual.rel_symm _ _ _ hd)
      have : Q.dualRel f ψ'.far χ.far := Q.dual.rel_trans _ _ _ _ (Q.dual.rel_symm _ _ _ hd')
        (Q.dual.rel_trans _ _ _ _ e (Q.dual.rel_symm _ _ _ hd))
      rcases hpick ψ' χ (hχ.trans hψf.symm) (hψf.symm ▸ b) (hψf.symm ▸ this) with e | e
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
  have hφ' : ε (Q.endPerm φ) = Q.endPerm ψ' := by
    have hs : (Q.endPerm φ).faceSlot = f := φ.faceSlot_endFlip.trans hφ
    have hn : ¬ Q.rel f (Q.endPerm φ).near (ε (Q.endPerm φ)).near := fun e => by
      have := h.endPermOf_eq_of_rel (φ := Q.endPerm φ) (hs.symm ▸ e)
      rw [Q.isFlagSurface.invol₀] at this
      exact hab' ((congrArg ε this).symm.trans (hinv _)).symm
    rcases hfour _ ((h.endPermOf_spec _).2.1.trans hs)
      (fun e => hn (Q.rel_symm _ _ _ (by rwa [hinv] at e))) with e | e | e | e
    · exact absurd ((hinv _).symm.trans (congrArg ε e)) hab'
    · exact absurd e (h.endPermOf_spec _).1
    · exact absurd (ε.injective e) (Q.isFlagSurface.ne₀ φ)
    · exact e
  obtain ⟨ρ, hρ₀, hρ₂, hslot⟩ := Q.exists_sheetHalf
  have hρ : ρ φ = ρ ψ' := hslot φ ψ' (hφ.trans hψf.symm)
  have hQfs := Q.isFlagSurface
  obtain ⟨v1, v2, v3, v4⟩ := FlagMove.repair_apply hQfs.invol₀ hQfs.ne₀ hab
  have hhalf : ∀ χ, ρ χ = ρ φ → ε χ = FlagMove.repair Q.endPerm φ ψ' χ := fun χ hχ => by
    by_cases c1 : χ = φ
    · rw [c1, v1]
    by_cases c2 : χ = Q.endPerm φ
    · rw [c2, v3, hφ']
    by_cases c3 : χ = ψ'
    · rw [c3, v2]
      exact hinv φ
    by_cases c4 : χ = Q.endPerm ψ'
    · rw [c4, v4, ← hφ', hinv]
    rw [FlagMove.repair_of_ne hQfs.invol₀ c1 c2 c3 c4]
    by_cases hf : χ.faceSlot = f
    · refine h.endPermOf_eq_of_rel ?_
      rw [hf]
      by_contra hn
      rcases hfour χ hf hn with e | e | e | e
      exacts [c1 e, c2 e, c3 e, c4 e]
    · refine h.endPermOf_eq_of_rel (h.rel_eq _ hf (fun h' => ?_) ▸ (h.endPermOf_spec χ).2.2.1)
      have : ρ φ = ρ (Q.sheetPerm φ) :=
        hχ.symm.trans (hslot χ (Q.sheetPerm φ) (h'.trans (congrArg g.partner hφ).symm))
      rw [hρ₂] at this
      cases hb : ρ φ <;> simp [hb] at this
  have hband : ε = FlagMove.band Q.endPerm Q.sheetPerm φ ψ' := by
    ext1 χ
    rcases FlagMove.exists_half hQfs hρ₂ φ χ with hχ | ⟨v, hv, rfl⟩
    · rw [(FlagMove.band_apply hQfs hab hρ₀ hρ₂ hρ hχ).1, hhalf χ hχ]
    · rw [(FlagMove.band_apply hQfs hab hρ₀ hρ₂ hρ hv).2,
        endPermOf_sheetPerm h.pts_eq, hhalf v hv]
  -- the two crossings have different signs, as they are joined afterwards
  refine ⟨ψ', ρ, hmem, fun e => ?_, hab, hab', hρ₀, hρ₂, hρ, hband⟩
  have h' : ψ'.sign = !φ.sign := sign_endPermOf h.pts_eq φ
  rw [← e] at h'
  cases hb : φ.sign <;> simp [hb] at h'

/-- A band changes no end, or there are facing crossings in the joined regions. -/
theorem IsBandAt.endPermOf_eq_or_exists_facing (h : IsBandAt Q R f p r) :
    endPermOf h.pts_eq = Q.endPerm ∨ ∃ φ ψ : Q.Crossing, φ.faceSlot = f ∧ ψ.faceSlot = f ∧
      Q.rel f p φ.near ∧ Q.rel f r ψ.near ∧ Q.dualRel f φ.far ψ.far := by
  set ε := endPermOf (Q := Q) h.pts_eq
  by_cases hcut : ∃ φ, φ.faceSlot = f ∧ ε φ ≠ Q.endPerm φ
  · obtain ⟨φ, hφ, hne⟩ := hcut
    obtain ⟨-, hs, hn, -, hd⟩ := h.endPermOf_spec φ
    rw [hφ] at hs hd hn
    rcases (h.rel_iff _ _).1 hn with e | ⟨e, e'⟩ | ⟨e, e'⟩
    · exact absurd (h.endPermOf_eq_of_rel (hφ.symm ▸ e)) hne
    · exact Or.inr ⟨φ, ε φ, hφ, hs, Q.rel_symm _ _ _ e, e', hd⟩
    · exact Or.inr ⟨ε φ, φ, hs, hφ, e', Q.rel_symm _ _ _ e, Q.dual.rel_symm _ _ _ hd⟩
  push Not at hcut
  refine Or.inl (Equiv.ext fun φ => ?_)
  by_cases e : φ.faceSlot = f
  · exact hcut φ e
  by_cases e' : φ.faceSlot = g.partner f
  · have hs : (Q.sheetPerm φ).faceSlot = f := by
      change g.partner φ.faceSlot = f
      rw [e', g.partner_partner]
    have := hcut _ hs
    rw [endPermOf_sheetPerm, Q.isFlagSurface.comm] at this
    exact Q.sheetPerm.injective this
  · exact h.endPermOf_eq_of_rel (h.rel_eq _ e e' ▸ (h.endPermOf_spec φ).2.2.1)

/-- The surface of a state with the same points, on the crossings of the first. -/
theorem isSpherical_iff_endPermOf (hpts : R.pts = Q.pts) :
    R.IsSpherical ↔ FlagMove.IsSpherical (endPermOf hpts) Q.sidePerm Q.sheetPerm := by
  have h₀ := crossingCongr_endPermOf (Q := Q) hpts
  have h₁ : ∀ φ, crossingCongr hpts (Q.sidePerm φ) = R.sidePerm (crossingCongr hpts φ) := fun φ =>
    Crossing.eq_sideFlip rfl rfl rfl φ.sideFlip_face_ne
  have h₂ : ∀ φ, crossingCongr hpts (Q.sheetPerm φ) = R.sheetPerm (crossingCongr hpts φ) :=
    fun _ => rfl
  rw [isSpherical_iff_defect]
  unfold FlagMove.IsSpherical FlagMove.defect eulerChar
  rw [← numCircles_congr _ h₁ h₂, ← numCircles_congr _ h₀ h₂, ← numCircles_congr _ h₀ h₁,
    ← card_flagSetoid_congr _ h₀ h₁ h₂]

/-- The components after a band, on the crossings of the first state. -/
theorem componentSetoid_crossingCongr_iff (hpts : R.pts = Q.pts) {φ ψ : Q.Crossing} :
    R.componentSetoid (crossingCongr hpts φ) (crossingCongr hpts ψ) ↔
      flagSetoid (endPermOf hpts) Q.sidePerm Q.sheetPerm φ ψ := by
  set e := crossingCongr (Q := Q) hpts
  have h₀ := crossingCongr_endPermOf (Q := Q) hpts
  have h₁ : ∀ χ, e (Q.sidePerm χ) = R.sidePerm (e χ) := fun χ =>
    Crossing.eq_sideFlip rfl rfl rfl χ.sideFlip_face_ne
  have h₂ : ∀ χ, e (Q.sheetPerm χ) = R.sheetPerm (e χ) := fun _ => rfl
  constructor
  · intro h
    have := (flagSetoid_le (r := Setoid.comap e.symm (flagSetoid (endPermOf hpts) Q.sidePerm
      Q.sheetPerm)) (fun x => ?_) (fun x => ?_) fun x => ?_) h
    · simpa [Setoid.comap_rel] using this
    all_goals rw [Setoid.comap_rel]
    · rw [show e.symm (R.endPerm x) = endPermOf hpts (e.symm x) from e.injective (by simp [h₀, e])]
      exact flagSetoid_apply₀ _ _ _ _
    · rw [show e.symm (R.sidePerm x) = Q.sidePerm (e.symm x) from e.injective (by simp [h₁])]
      exact flagSetoid_apply₁ _ _ _ _
    · rw [show e.symm (R.sheetPerm x) = Q.sheetPerm (e.symm x) from e.injective (by simp [h₂])]
      exact flagSetoid_apply₂ _ _ _ _
  · intro h
    refine (flagSetoid_le (r := Setoid.comap e R.componentSetoid) (fun x => ?_) (fun x => ?_)
      fun x => ?_) h <;> rw [Setoid.comap_rel]
    · exact h₀ x ▸ flagSetoid_apply₀ _ _ _ _
    · exact h₁ x ▸ flagSetoid_apply₁ _ _ _ _
    · exact h₂ x ▸ flagSetoid_apply₂ _ _ _ _

/-- The curves after a band, on the crossings of the first state. -/
theorem sameCurve_crossingCongr_iff (hpts : R.pts = Q.pts) {φ ψ : Q.Crossing} :
    circleSetoid R.endPerm R.sidePerm (crossingCongr hpts φ) (crossingCongr hpts ψ) ↔
      circleSetoid Q.sidePerm (endPermOf hpts) φ ψ := by
  set e := crossingCongr (Q := Q) hpts
  have h₀ := crossingCongr_endPermOf (Q := Q) hpts
  have h₁ : ∀ χ, e (Q.sidePerm χ) = R.sidePerm (e χ) := fun χ =>
    Crossing.eq_sideFlip rfl rfl rfl χ.sideFlip_face_ne
  constructor
  · intro h
    rw [Contraction.circleSetoid_comm] at h
    simpa using circleSetoid_map e.symm
      (fun x => e.injective (by simp [h₁]) : ∀ x, e.symm (R.sidePerm x) = Q.sidePerm (e.symm x))
      (fun x => e.injective (by simp [h₀, e]) :
        ∀ x, e.symm (R.endPerm x) = endPermOf hpts (e.symm x)) h
  · intro h
    rw [Contraction.circleSetoid_comm]
    exact circleSetoid_map e h₁ h₀ h

/-- **A band between facing crossings on one curve or in different components keeps spheres.** -/
theorem IsBandAt.isSpherical_of_facing [Finite τ] (h : IsBandAt Q R f p r) {φ ψ : Q.Crossing}
    (hφ : φ.faceSlot = f) (hψ : ψ.faceSlot = f) (hp : Q.rel f p φ.near) (hr : Q.rel f r ψ.near)
    (hfac : Q.dualRel f φ.far ψ.far) (hQ : Q.IsSpherical)
    (hgood : circleSetoid Q.endPerm Q.sidePerm φ ψ ∨ ¬ Q.componentSetoid φ ψ) :
    R.IsSpherical := by
  classical
  obtain ⟨ψ', ρ, hmem, hsign, hab, hab', hρ₀, hρ₂, hρ, hband⟩ :=
    h.exists_endPermOf_eq hφ hψ hp hr hfac
  rw [isSpherical_iff_endPermOf h.pts_eq, hband]
  refine FlagMove.isSpherical_band Q.isFlagSurface (Q.isSpherical_iff_defect.1 hQ) hab hab' hρ₀
    hρ₂ hρ ?_
  rcases hgood with e | e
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

/-- **A band keeps spheres** when its regions are joined on the boundary of the tetrahedron on
either side, or their crossings lie in different components. -/
theorem IsBandAt.isSpherical [Finite τ] (h : IsBandAt Q R f p r) (hQ : Q.IsSpherical)
    (hgood : Q.Conn f.1 p r ∨
      Q.Conn (g.partner f).1 (p.map (g.vertexMap f)) (r.map (g.vertexMap f)) ∨
      ∀ φ ψ : Q.Crossing, φ.faceSlot = f → ψ.faceSlot = f → Q.rel f p φ.near →
        Q.rel f r ψ.near → ¬ Q.componentSetoid φ ψ) :
    R.IsSpherical := by
  rcases h.endPermOf_eq_or_exists_facing with e | ⟨φ, ψ, hφ, hψ, hp, hr, hfac⟩
  · rw [isSpherical_iff_endPermOf h.pts_eq, e, ← isSpherical_iff_defect]
    exact hQ
  obtain ⟨t, a⟩ := f
  rw [Crossing.faceSlot, Prod.mk.injEq] at hφ hψ
  rcases hgood with e | e | e
  · refine h.isSpherical_of_facing (Prod.ext hφ.1 hφ.2) (Prod.ext hψ.1 hψ.2) hp hr hfac hQ
      (Or.inl (sameCurve_iff.2 ⟨hψ.1.trans hφ.1.symm, hφ.1.symm ▸ ?_,
        hφ.1.symm ▸ Q.dual.conn_of_rel hfac⟩))
    exact (Q.conn_of_rel hp).symm.trans (e.trans (Q.conn_of_rel hr))
  · have hs : ∀ χ : Q.Crossing, χ.faceSlot = (t, a) →
        (Q.sheetPerm χ).faceSlot = g.partner (t, a) ∧
        (Q.sheetPerm χ).near = χ.near.map (g.vertexMap (t, a)) ∧
        (Q.sheetPerm χ).far = χ.far.map (g.vertexMap (t, a)) := fun χ hχ => by
      rw [← hχ]
      exact ⟨rfl, rfl, rfl⟩
    obtain ⟨u₁, u₂, u₃⟩ := hs φ (Prod.ext hφ.1 hφ.2)
    obtain ⟨v₁, v₂, v₃⟩ := hs ψ (Prod.ext hψ.1 hψ.2)
    have ht : (Q.sheetPerm φ).tetrahedron = (g.partner (t, a)).1 := congrArg Prod.fst u₁
    refine h.partner.isSpherical_of_facing u₁ v₁ (u₂ ▸ Q.rel_map _ _ _ hp)
      (v₂ ▸ Q.rel_map _ _ _ hr) (u₃ ▸ v₃ ▸ Q.dual.rel_map _ _ _ hfac) hQ
      (Or.inl (sameCurve_iff.2 ⟨(congrArg Prod.fst v₁).trans ht.symm, ?_, ?_⟩))
    · rw [ht, u₂, v₂]
      exact (Q.conn_of_rel (a := (g.partner (t, a)).2) (Q.rel_map _ _ _ hp)).symm.trans
        (e.trans (Q.conn_of_rel (a := (g.partner (t, a)).2) (Q.rel_map _ _ _ hr)))
    · rw [ht, u₃, v₃]
      exact Q.dual.conn_of_rel (a := (g.partner (t, a)).2) (Q.dual.rel_map _ _ _ hfac)
  · exact h.isSpherical_of_facing (Prod.ext hφ.1 hφ.2) (Prod.ext hψ.1 hψ.2) hp hr hfac hQ
      (Or.inr (e φ ψ (Prod.ext hφ.1 hφ.2) (Prod.ext hψ.1 hψ.2) hp hr))

end NormalSurfaces.State
