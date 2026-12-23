import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Brunnian
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.ChangeCoordinates
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Rescale
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Realises

/-!
# The moves of a realised motion

A tree that realises a motion can be put anywhere: in other coordinates of the plane, and between
any tracks below and above it.

## Main results

* `Canon.Clasper.Realises.isSimpleCkMove_between`
* `Canon.Clasper.Realises.isSimpleCkMove_of_brunnianMove`
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.Clasper

open PlaneMotion (MeetsInLines IsTracks TrackGroup mapTracks rect slots brunnian isTracks_brunnian)

variable {f : Fin 3 → ℝ → ℝ} {C C' S : Set ℂ} {F : PlaneMotion}
  {T : GraphClasper (standardOrientation 3)} {v : Fin T.numConstituents}

/-- With any tracks below and above it a realised motion is a simple move: `C'` holds the image
of the region of the tree under the end of `G`, and `y` is the class of the image of the
motion. -/
theorem Realises.isSimpleCkMove_between (h : Realises T v f C S F) {w : ℂ}
    (hw : w ∈ leafAxis f) (G : PlaneMotion) (hC : G.toFun 1 '' C ⊆ C')
    (hin : S ∪ {w} ⊆ interior C) {S' : Set ℂ} (hS' : G.toFun 1 '' (S ∪ {w}) = S') {K : Knot}
    (hK : MeetsInLines K C' S') {hS : S' ⊆ C'} (hy : IsTracks C' S' (G.mapTracks F.tracks))
    (a b : TrackGroup hS) :
    IsSimpleCkMove T.treeDegree (TrackGroup.knotType hK (a * b))
      (TrackGroup.knotType hK (a * TrackGroup.mk hy * b)) := by
  subst hS'
  obtain ⟨α, hα, rfl⟩ := TrackGroup.exists_mk a
  obtain ⟨β, hβ, rfl⟩ := TrackGroup.exists_mk b
  obtain ⟨K₁, h₁, e₁, f₁⟩ := hK.exists_upperHalf hα
  obtain ⟨K₂, h₂, e₂, f₂⟩ := h₁.exists_lowerHalf hβ
  obtain ⟨K₃, h₃, e₃, -, f₃⟩ := h₂.exists_changeCoordinates G.symm
  have hback : ∀ u, G.symm.toFun 1 (G.toFun 1 u) = u := fun u => by simp [G.left_inv]
  have hset : G.symm.toFun 1 '' (G.toFun 1 '' (S ∪ {w})) = S ∪ {w} := by
    simp [image_image, G.left_inv]
  have hCc : IsClosed C := h.upright.isCompact.isClosed
  have hCsub : C ⊆ G.symm.toFun 1 '' C' := fun u hu =>
    ⟨G.toFun 1 u, hC (mem_image_of_mem _ hu), hback u⟩
  have h₄ : MeetsInLines K₃ C (S ∪ {w}) := (hset ▸ h₃).anti hCsub hCc hin
  have hF : IsTracks C (S ∪ {w}) F.tracks := by
    refine PlaneMotion.isTracks_tracks (h.supportedIn.mono sdiff_subset)
      (hin.trans interior_subset) ?_
    rintro u (hu | rfl)
    · exact h.others_back u hu
    · exact h.rect_fixed 1 (leafAxis_subset_planRect hw)
  have move := h.isSimpleCkMove hw h₄ hF
  have hF₃ : IsTracks (G.symm.toFun 1 '' C') (G.symm.toFun 1 '' (G.toFun 1 '' (S ∪ {w})))
      (G.symm.mapTracks (G.mapTracks F.tracks)) := hy.mapTracks G.symm
  have hmap : G.symm.mapTracks (G.mapTracks F.tracks) = F.tracks := by
    funext q z
    simp [mapTracks, PlaneMotion.symm, G.left_inv, G.invFun_before le_rfl]
  have ha : K₃.type = TrackGroup.knotType hK (hS := hS) (TrackGroup.mk hα * TrackGroup.mk hβ) := by
    rw [TrackGroup.mk_mul, TrackGroup.knotType_mk, e₃, e₂, f₁]
  have hb : (h₄.insert hF).type =
      TrackGroup.knotType hK (hS := hS)
        (TrackGroup.mk hα * TrackGroup.mk hy * TrackGroup.mk hβ) := by
    rw [mul_assoc, TrackGroup.mk_mul, TrackGroup.mk_mul, TrackGroup.knotType_mk]
    rw [← f₁ _ (hy.concat hβ (a := 1 / 2) (by norm_num)), ← f₂ _ hy, ← (f₃ _ hy hF₃).1]
    refine ((hset ▸ h₃).insert_anti hCsub h₄ (hset ▸ hmap ▸ hF₃) hF).type_eq.trans ?_
    exact Knot.type_eq_of_curve_eq (by simp only [MeetsInLines.insert_curve, hmap])
  rw [← ha, ← hb]
  exact move

/-- A tree that realises a conjugate of the motion of `Bₙ` makes the moves `Mₙ` backwards, and
one that realises a conjugate of its inverse makes them forwards. -/
theorem Realises.isSimpleCkMove_of_brunnianMove (h : Realises T v f C S F) {w : ℂ}
    (hw : w ∈ leafAxis f) (G : PlaneMotion) {n : ℕ} (hC : G.toFun 1 '' C ⊆ rect (n + 2))
    (hin : S ∪ {w} ⊆ interior C) (hset : G.toFun 1 '' (S ∪ {w}) = slots (n + 2))
    {hS : slots (n + 2) ⊆ rect (n + 2)}
    (hy : IsTracks (rect (n + 2)) (slots (n + 2)) (G.mapTracks F.tracks))
    {a b : KnotType} (hab : BrunnianMove n a b) :
    (IsConj (TrackGroup.mk hy : TrackGroup hS) (TrackGroup.mk (isTracks_brunnian le_rfl)) →
        IsSimpleCkMove T.treeDegree b a) ∧
      (IsConj (TrackGroup.mk hy : TrackGroup hS) (TrackGroup.mk (isTracks_brunnian le_rfl))⁻¹ →
        IsSimpleCkMove T.treeDegree a b) := by
  obtain ⟨K, hK, rfl, rfl⟩ := hab.exists_insert
  have hone : TrackGroup.knotType hK (1 : TrackGroup hS) = K.type := by
    rw [← TrackGroup.mk_const, TrackGroup.knotType_mk]
    exact Knot.type_eq_of_curve_eq hK.insert_const
  constructor <;> intro hc <;> obtain ⟨c, hc⟩ := isConj_iff.1 hc
  · have := h.isSimpleCkMove_between hw G hC hin hset hK hy c c⁻¹
    rwa [mul_inv_cancel, hone, hc] at this
  · have := h.isSimpleCkMove_between hw G hC hin hset hK hy
      (TrackGroup.mk (isTracks_brunnian le_rfl) * c) c⁻¹
    rwa [mul_assoc, mul_inv_cancel, mul_one, mul_assoc _ c, mul_assoc, hc, mul_inv_cancel,
      hone] at this

end Canon.Clasper
