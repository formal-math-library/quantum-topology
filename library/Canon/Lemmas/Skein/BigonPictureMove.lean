/-
Maps of the box as rules for the framed tangles of the box.
-/
import Canon.Lemmas.Skein.BigonPicture
import Canon.Lemmas.Tangle.FramedMapImage

/-!
# Maps of the box as rules for framed tangles

A map `Φ` of space gives a rule for points with vectors: `Φ` on the points, its differential on
the vectors (`Skein.Bigon.tangentRule`).  If `Φ` is the end of a smooth family of injective
immersions of space which keep the open box and fix the planes of its bottom and top faces with
the vector `(0, -1, 0)` there, the rule of `Φ` moves every framed tangle of the box
(`Skein.Bigon.exists_isMoveOf_tangentRule`), to a framed tangle whose points with velocities are
the images of those of the given one (`Skein.Bigon.exists_isMoveOf_tangentRule_jets`).
-/

open Set
open scoped ContDiff

noncomputable section

namespace Skein.Bigon

/-- The rule for points with vectors given by a map of space: the map on the points and its
differential on the vectors. -/
def tangentRule (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (Φ x.1, fderiv ℝ Φ x.1 x.2)

/-- The differentials of a jointly smooth family of maps of space, applied to vectors, are
jointly smooth. -/
theorem contDiff_fderiv_family {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) => fderiv ℝ (H p.1) p.2.1 p.2.2 := by
  have e : (fun p : ℝ × ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) => fderiv ℝ (H p.1) p.2.1 p.2.2) =
      fun p => fderiv ℝ (fun q : ℝ × (ℝ × ℝ × ℝ) => H q.1 q.2) (p.1, p.2.1)
        ((0 : ℝ), p.2.2) := by
    funext p
    have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => H p.1 q)
        ((fderiv ℝ (fun q : ℝ × (ℝ × ℝ × ℝ) => H q.1 q.2) (p.1, p.2.1)).comp
          (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ))) p.2.1 :=
      ((hH.differentiable (by simp)) (p.1, p.2.1)).hasFDerivAt.comp p.2.1
        (hasFDerivAt_prodMk_right p.1 p.2.1)
    rw [h1.fderiv]
    rfl
  rw [e]
  exact ((hH.fderiv_right (m := ∞) le_rfl).comp
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).clm_apply
      (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd))

/-- The points with velocities of the image of a tangle under a map which carries it are the
images of its points with velocities under the rule of the map. -/
theorem jets_image_eq_tangentRule {a c : ℕ} {T : TangleB a c} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : T.IsCarriedBy Φ) : h.image.jets = tangentRule Φ '' T.jets := by
  ext j
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩)
    · exact ⟨(T.arc i t, deriv (T.arc i) t), Or.inl ⟨i, t, ht, rfl⟩,
        Prod.ext rfl (h.deriv_image_arc i t).symm⟩
    · exact ⟨(T.circle k t, deriv (T.circle k) t), Or.inr ⟨k, t, rfl⟩,
        Prod.ext rfl (h.deriv_image_circle k t).symm⟩
  · rintro ⟨_, ⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩, rfl⟩
    · exact Or.inl ⟨i, t, ht, Prod.ext rfl (h.deriv_image_arc i t).symm⟩
    · exact Or.inr ⟨k, t, Prod.ext rfl (h.deriv_image_circle k t).symm⟩

/-- **A family of injective immersions of the box moves every framed tangle of the box.**  Let
`H u` be a jointly smooth family of maps of space which begins with the identity and whose
members, for `u ∈ [0, 1]`, are injective with injective differentials, keep the open box of width
`w` and height `h`, and fix the points of the planes of its bottom and top faces, with the
vector `(0, -1, 0)` there.  Then the rule of `H 1` moves every framed tangle of this box, to a
framed tangle whose points with velocities are the images of those of the given one. -/
theorem exists_isMoveOf_tangentRule_jets {w h : ℝ} {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2) (h0 : ∀ p, H 0 p = p)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, Function.Injective (H u))
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p v, fderiv ℝ (H u) p v = 0 → v = 0)
    (hbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ TangleB.openBox w h, H u p ∈ TangleB.openBox w h)
    (hface : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ × ℝ, p.2.2 = 0 ∨ p.2.2 = h →
      H u p = p ∧ fderiv ℝ (H u) p (0, -1, 0) = (0, -1, 0))
    {a c : ℕ} (B : FramedTangleB a c) (hw : B.width = w) (hh : B.height = h) :
    ∃ B' : FramedTangleB a c, IsMoveOf (tangentRule (H 1)) B B' ∧
      B'.toTangleB.jets = tangentRule (H 1) '' B.toTangleB.jets := by
  have hG := contDiff_fderiv_family hH
  have hc : ∀ u ∈ Icc (0 : ℝ) 1, B.IsCarriedBy (H u) fun q => fderiv ℝ (H u) q.1 q.2 :=
    fun u hu =>
    { toTangleB :=
        { contDiff := hH.comp (contDiff_const.prodMk contDiff_id)
          injOn := (hinj u hu).injOn
          fderiv_ne_zero := fun q hq h =>
            B.toTangleB.snd_ne_zero_of_mem_orientedCarrier hq (hd u hu _ _ h)
          mem_openBox := fun p _ hp => by
            rw [hw, hh] at hp ⊢
            exact hbox u hu p hp
          arc_zero := fun i => (hface u hu _ (hh ▸ (B.arc_zero_mem i).2.2.2)).1
          arc_one := fun i => (hface u hu _ (hh ▸ (B.arc_one_mem i).2.2.2)).1 }
      contDiff := hG.comp (contDiff_const.prodMk contDiff_id)
      not_tangent := fun p ν v hν hv r h => by
        refine B.ne_smul_of_mem_framing hν hv r (sub_eq_zero.1 (hd u hu p _ ?_))
        rw [map_sub, map_smul, h, sub_self]
      arc_zero := fun i => (hface u hu _ (hh ▸ (B.arc_zero_mem i).2.2.2)).2
      arc_one := fun i => (hface u hu _ (hh ▸ (B.arc_one_mem i).2.2.2)).2 }
  have hid : H 0 = id := funext h0
  refine ⟨(hc 1 ⟨zero_le_one, le_rfl⟩).image,
    ⟨B.fixedEndIsotopic_image hH hG (fun p _ => h0 p) (fun q _ => ?_) hc,
      (hc 1 ⟨zero_le_one, le_rfl⟩).framing_image⟩,
    jets_image_eq_tangentRule (hc 1 ⟨zero_le_one, le_rfl⟩).toTangleB⟩
  simp only [hid, fderiv_id, ContinuousLinearMap.id_apply]

/-- **A family of injective immersions of the box moves every framed tangle of the box.**  The
rule of the last member of a family as in `Skein.Bigon.exists_isMoveOf_tangentRule_jets` moves
every framed tangle of the box. -/
theorem exists_isMoveOf_tangentRule {w h : ℝ} {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2) (h0 : ∀ p, H 0 p = p)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, Function.Injective (H u))
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p v, fderiv ℝ (H u) p v = 0 → v = 0)
    (hbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ TangleB.openBox w h, H u p ∈ TangleB.openBox w h)
    (hface : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ × ℝ, p.2.2 = 0 ∨ p.2.2 = h →
      H u p = p ∧ fderiv ℝ (H u) p (0, -1, 0) = (0, -1, 0))
    {a c : ℕ} (B : FramedTangleB a c) (hw : B.width = w) (hh : B.height = h) :
    ∃ B' : FramedTangleB a c, IsMoveOf (tangentRule (H 1)) B B' := by
  obtain ⟨B', hB', -⟩ := exists_isMoveOf_tangentRule_jets hH h0 hinj hd hbox hface B hw hh
  exact ⟨B', hB'⟩

end Skein.Bigon
