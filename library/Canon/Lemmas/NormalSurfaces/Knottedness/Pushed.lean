/-
A curve of a least surface pushed over a corner.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.LeastNormal
import Canon.Lemmas.NormalSurfaces.Knottedness.SeamSettle

/-!
# A curve pushed over a corner

When the curve of the last point on an edge crosses the seam at the head of that edge, between
lakes, the disc round that vertex banded with it gives another least surface whose curve crosses
the next edge instead and keeps the regions that the old curve crosses away from the corner.

## Main results

* `PatternedComplex.Pattern.IsLeastSurface.exists_pushed`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern}

/-- **A curve leaving an edge last and crossing the seam there does so first.** -/
theorem IsLeastSurface.sameCurve_first (h : P.IsLeastSurface) (hC : C.IsSpherical)
    {x : Fin C.size} {i : Fin (P.count x)} (hi : i.1 + 1 = P.count x) {t : Point P.count}
    (ht : t.1 = C.rot (C.next x)) (hsame : P.SameCurve ⟨x, i⟩ t) :
    ∃ t₀ : Point P.count, t₀.1 = C.rot (C.next x) ∧ t₀.2.1 = 0 ∧ P.SameCurve ⟨x, i⟩ t₀ := by
  obtain ⟨T, k⟩ := t
  obtain rfl : T = C.rot (C.next x) := ht
  let t₀ : Point P.count := ⟨C.rot (C.next x), ⟨0, k.pos⟩⟩
  refine ⟨t₀, rfl, rfl, ?_⟩
  by_contra hno
  let c := P.flipPoint ⟨x, i⟩
  have hc : P.SameCurve ⟨x, i⟩ c := P.sameCurve_flipPoint _
  have hc1 : c.1 = C.flip x := fst_flipPoint P ⟨x, i⟩
  have hc0 : c.2.1 = 0 :=
    (val_flipPoint P ⟨x, i⟩).trans (show P.count x - 1 - i.1 = 0 by omega)
  obtain ⟨ℓ, hℓ⟩ := exists_curveLabel hC (P := P) t₀
  have hnt : ¬ P.SameCurve t₀ ⟨_, k⟩ := fun e => hno (hsame.trans e.symm)
  have hne := h.ne_of_dart hC hℓ (i := k) (j := (⟨0, k.pos⟩ : Fin _)) (Nat.zero_le _)
    (SameCurve.refl _)
  rw [← hℓ.eq_of_sameCurve' hnt (hsame.symm.trans hc),
    hℓ.apply_tail_eq (show C.rot.SameCycle (C.flip x) (C.rot (C.next x)) by
      rw [← rot_rot_next x]
      exact ((Perm.SameCycle.refl _ _).apply_left : C.rot.SameCycle (C.rot _) _))] at hne
  obtain ⟨u, hu, hua, hle⟩ := hℓ.exists_before (z := c) (a := C.flip x)
    (hc1 ▸ Perm.SameCycle.refl _ _) hne
  rw [← hc1, rimPos_self c, hc0] at hle
  have hu1 : u.1 = c.1 := fst_eq_of_rimPos_le (hc1.symm ▸ hua)
    (hle.trans (by have := c.2.pos; omega))
  have hu0 : u.2.1 = 0 := by
    rw [← hu1, rimPos_self u] at hle
    omega
  exact hno ((hc.trans (Point.ext_val hu1 (hu0.trans hc0.symm) ▸ SameCurve.refl _)).trans hu.symm)

/-- **A curve pushed over a corner**: it crosses the next edge and still crosses the regions it
crossed away from the corner. -/
theorem IsLeastSurface.exists_pushed (h : P.IsLeastSurface) (hC : C.IsGoodStage)
    {x : Fin C.size} (hx : C.kind x = .glued) (hl : C.kind (C.flip x) = .lake)
    (hl' : C.kind (C.flip (C.next x)) = .lake) {i : Fin (P.count x)} (hi : i.1 + 1 = P.count x)
    {t : Point P.count} (ht : t.1 = C.rot (C.next x)) (hsame : P.SameCurve ⟨x, i⟩ t) :
    C.next x ∉ P.curveDarts ⟨x, i⟩ ∧ ∃ (Q : C.Pattern) (r : Point Q.count),
      Q.IsLeastSurface ∧ C.next x ∈ Q.curveDarts r ∧
      ∀ z ∈ P.curveDarts ⟨x, i⟩, z ≠ x → z ≠ C.flip x → z ≠ C.rot (C.next x) →
        z ≠ C.flip (C.rot (C.next x)) →
        (C.SameRegion x z → z ∈ Q.curveDarts r) ∧
        (C.kind z = .lake → C.Crosses (Q.curveDarts r) z) := by
  have hS : C.IsShoreCorner x := ⟨hC, hx, hl, hl'⟩
  obtain ⟨t₀, ht1, ht0, hS₀⟩ := h.sameCurve_first hC.spherical hi ht hsame
  set S : Point P.count := ⟨x, i⟩
  let c := P.flipPoint S
  have hSc : P.SameCurve S c := P.sameCurve_flipPoint _
  have hc1 : c.1 = C.flip x := fst_flipPoint P S
  have hc0 : c.2.1 = 0 := (val_flipPoint P S).trans (show P.count x - 1 - i.1 = 0 by omega)
  have hfc : P.flipPoint c = S := P.flipPoint_flipPoint S
  have hft : (P.flipPoint t₀).1 = C.flip (C.rot (C.next x)) := by rw [fst_flipPoint, ht1]
  have hlakeglued : ∀ {a b : Fin C.size}, C.kind a = .lake → C.kind b = .glued → a ≠ b :=
    fun ha hb e => by rw [e, hb] at ha; exact absurd ha (by decide)
  have harc : P.arc c = P.flipPoint t₀ := by
    refine h.eq_arc_of_sameCurve hC.spherical (hc1 ▸ hl)
      (by rw [hc1, hft]; exact (sameRegion_seam_next x).2.symm) (fun e => ?_)
      (hSc.symm.trans (hS₀.trans (P.sameCurve_flipPoint _)))
    exact hlakeglued hS.kind_seam hx
      (C.flip.injective (hft.symm.trans ((congrArg Sigma.fst e).symm.trans hc1)))
  obtain ⟨s, hs, hn⟩ := h.1
  obtain ⟨W, σ, ι, q, u, n, hW⟩ := exists_isSeamBanded hS hs hn hc1 hc0 ht1 ht0 harc
  obtain ⟨Q, r, hQ, hr, hkeep⟩ := hW.exists_least h hc1 ht1
  have hgx : (P.gluePoint (P.flipPoint c)).1 = C.glue x := by rw [hfc, fst_gluePoint]
  have hfgx : (P.flipPoint (P.gluePoint (P.flipPoint c))).1 = C.flip (C.glue x) := by
    rw [fst_flipPoint, hgx]
  -- the darts of the corner points
  have hdarts : ∀ w, P.IsCornerPoint c t₀ w → w.1 = C.flip x ∨ w.1 = x ∨ w.1 = C.glue x ∨
      w = P.flipPoint (P.gluePoint (P.flipPoint c)) ∨ w.1 = C.rot (C.next x) ∨
      w.1 = C.flip (C.rot (C.next x)) := by
    rintro w (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [Or.inl hc1, Or.inr (Or.inl (congrArg Sigma.fst hfc)), Or.inr (Or.inr (Or.inl hgx)),
      Or.inr (Or.inr (Or.inr (Or.inl rfl))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht1)))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hft))))]
  have hnc : ∀ w : Point P.count, C.SameRegion x w.1 → w.1 ≠ x →
      ¬ P.IsCornerPoint c t₀ w := by
    intro w hw hne hcorner
    have hk : C.kind w.1 = .glued := (C.kind_eq_of_sameRegion hw).trans hx
    rcases hdarts w hcorner with e | e | e | e | e | e
    exacts [hlakeglued hl hk e.symm, hne e, (hS.not_sameRegion_glue hw).1 e,
      hlakeglued hS.kind_glue.2.2.1 hk ((congrArg Sigma.fst e).trans hfgx).symm,
      hlakeglued hS.kind_seam hk e.symm,
      hlakeglued ((C.kind_eq_of_sameRegion (sameRegion_seam_next x).2.symm).trans hl) hk e.symm]
  have hmem : ∀ w, P.SameCurve S w → ¬ P.IsCornerPoint c t₀ w →
      w.1 ∈ Q.curveDarts r ∧ (w.1 = r.1 → False) := by
    intro w hw hwc
    obtain ⟨w', hrw, hw1, hne⟩ := hkeep w (hSc.symm.trans hw) hwc
    refine ⟨hw1 ▸ fst_mem_curveDarts hrw, fun e => hne ?_⟩
    obtain ⟨d, j⟩ := r
    obtain ⟨d', j'⟩ := w'
    obtain rfl : d' = d := hw1.trans e
    rw [hQ.eq_of_sameCurve hC.spherical hrw]
  refine ⟨fun hz => ?_, Q, r, hQ, hr ▸ fst_mem_curveDarts (SameCurve.refl _),
    fun z hz hzx hzf hzT hzfT => ?_⟩
  · obtain ⟨k, hk⟩ := mem_curveDarts.1 hz
    exact (hmem _ hk (hnc ⟨_, k⟩ (sameRegion_iterate_next 1 x) hS.next_ne)).2 hr.symm
  obtain ⟨k, hk⟩ := mem_curveDarts.1 hz
  refine ⟨fun hreg => (hmem _ hk (hnc ⟨z, k⟩ hreg hzx)).1, fun hkz => ?_⟩
  by_cases hwc : P.IsCornerPoint c t₀ ⟨z, k⟩
  swap
  · exact crosses_of_mem (hmem _ hk hwc).1
  -- the point of the glued corner passes on along its lake
  have e : (⟨z, k⟩ : Point P.count) = P.flipPoint (P.gluePoint (P.flipPoint c)) := by
    rcases hdarts _ hwc with e | e | e | e | e | e
    exacts [absurd e hzf, absurd e hzx, absurd e (hlakeglued hkz hS.kind_glue.1), e, absurd e hzT,
      absurd e hzfT]
  set w : Point P.count := ⟨z, k⟩
  have hreg : C.SameRegion z (P.arc w).1 := P.sameRegion_arc w
  have hkp : C.kind (P.arc w).1 = .lake := (C.kind_eq_of_sameRegion hreg).trans hkz
  by_cases hpc : P.IsCornerPoint c t₀ (P.arc w)
  swap
  · exact (crosses_of_mem (hmem _ (hk.trans (P.sameCurve_arc w)) hpc).1).congr hreg.symm
  rcases hpc with o | o | o | o | o | o
  · exact absurd (congrArg Sigma.fst ((P.arc_arc w).symm.trans (congrArg P.arc o) |>.trans harc))
      (fun o' => hzfT (o'.trans hft))
  · exact absurd ((congrArg Sigma.fst o).trans (congrArg Sigma.fst hfc)) (hlakeglued hkp hx)
  · exact absurd ((congrArg Sigma.fst o).trans hgx) (hlakeglued hkp hS.kind_glue.1)
  · exact absurd (o.trans e.symm) (P.arc_ne w)
  · refine ⟨C.flip (C.next x), flip_mem_curveDarts (hr ▸ fst_mem_curveDarts (SameCurve.refl _)),
      hreg.trans ?_⟩
    rw [o, ht1]
    exact (sameRegion_seam_next x).1.symm
  · have hwc' : w = c := P.arc.injective (o.trans harc.symm)
    exact absurd ((congrArg Sigma.fst hwc').trans hc1) hzf

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
