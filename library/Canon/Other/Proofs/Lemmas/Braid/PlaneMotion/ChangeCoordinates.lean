import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Insert
import Canon.Other.Proofs.Lemmas.Knot.Move

/-!
# Tracks seen in other coordinates of the plane

The end of a motion, applied at every height, is the end of an ambient isotopy. It carries a knot
in lines over points to one in lines over their images, and inserted tracks to their images. A
knot in lines over a set is in lines over every smaller one around some of the points and away
from the others; round all of them, inserting tracks does the same there.

## Main results

* `Canon.PlaneMotion.MeetsInLines.exists_changeCoordinates`
* `Canon.PlaneMotion.MeetsInLines.restrict`, `Canon.PlaneMotion.MeetsInLines.anti`,
`Canon.PlaneMotion.MeetsInLines.insert_anti`
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.PlaneMotion

variable (F G : PlaneMotion) {C C' S : Set ℂ}

/-- The end of a motion as a homeomorphism of the plane. -/
def endHomeomorph : ℂ ≃ₜ ℂ where
  toFun := G.toFun 1
  invFun := G.invFun 1
  left_inv := G.left_inv 1
  right_inv := G.right_inv 1
  continuous_toFun := (G.contDiff_toFun_comp le_rfl contDiff_const contDiff_id).continuous
  continuous_invFun := (G.contDiff_invFun_comp le_rfl contDiff_const contDiff_id).continuous

@[simp] lemma endHomeomorph_apply (v : ℂ) : G.endHomeomorph v = G.toFun 1 v := rfl

/-- The motion seen through the end of another. -/
def changeCoordinates : PlaneMotion where
  toFun z v := G.toFun 1 (F.toFun z (G.invFun 1 v))
  invFun z v := G.toFun 1 (F.invFun z (G.invFun 1 v))
  contDiff_toFun := G.contDiff_toFun_comp le_rfl contDiff_const (F.contDiff_toFun_comp le_rfl
    contDiff_fst (G.contDiff_invFun_comp le_rfl contDiff_const contDiff_snd))
  contDiff_invFun := G.contDiff_toFun_comp le_rfl contDiff_const (F.contDiff_invFun_comp le_rfl
    contDiff_fst (G.contDiff_invFun_comp le_rfl contDiff_const contDiff_snd))
  left_inv z v := by rw [G.left_inv, F.left_inv, G.right_inv]
  right_inv z v := by rw [G.left_inv, F.right_inv, G.right_inv]
  before z hz v := by rw [F.before z hz, G.right_inv]
  after z hz v := by rw [F.after z hz]

lemma changeCoordinates_toFun (z : ℝ) (v : ℂ) :
    (F.changeCoordinates G).toFun z v = G.toFun 1 (F.toFun z (G.invFun 1 v)) := rfl

variable {F} in
lemma SupportedIn.changeCoordinates (h : F.SupportedIn C) :
    (F.changeCoordinates G).SupportedIn (G.toFun 1 '' C) := fun z v hv => by
  rw [changeCoordinates_toFun, h z _ fun hm => hv ⟨_, hm, G.right_inv 1 v⟩, G.right_inv]

/-- Tracks seen through the end of a motion. -/
def mapTracks (γ : ℂ → ℝ → ℂ) (q : ℂ) (z : ℝ) : ℂ := G.toFun 1 (γ (G.invFun 1 q) z)

lemma tracks_changeCoordinates : (F.changeCoordinates G).tracks = G.mapTracks F.tracks := rfl

/-- The images of tracks are tracks. -/
theorem IsTracks.mapTracks {γ : ℂ → ℝ → ℂ} (hγ : IsTracks C S γ) :
    IsTracks (G.toFun 1 '' C) (G.toFun 1 '' S) (G.mapTracks γ) where
  contDiff := by
    rintro _ ⟨q, hq, rfl⟩
    unfold PlaneMotion.mapTracks
    rw [G.left_inv]
    exact G.contDiff_toFun_comp le_rfl contDiff_const (hγ.contDiff q hq)
  ends := by
    rintro _ ⟨q, hq, rfl⟩ z hz
    rw [PlaneMotion.mapTracks, G.left_inv, hγ.ends q hq z hz]
  mem := by
    rintro _ ⟨q, hq, rfl⟩ z
    rw [PlaneMotion.mapTracks, G.left_inv]
    exact mem_image_of_mem _ (hγ.mem q hq z)
  injective := by
    rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ z e
    rw [PlaneMotion.mapTracks, PlaneMotion.mapTracks, G.left_inv, G.left_inv] at e
    exact congrArg _ (hγ.injective q hq q' hq' z (G.injective 1 e))

namespace MeetsInLines

variable {K : Knot}

/-- A homeomorphism of the plane which, at every height, is the end of an ambient isotopy carries
a knot in lines and its inserted tracks along, without changing the types. -/
theorem exists_image (h : MeetsInLines K C S) (e : ℂ ≃ₜ ℂ) (ψ : AmbientIsotopy)
    (hψ : ∀ y, ψ.toFun 1 y = point (e (shadow y)) (y 2)) :
    ∃ (K₁ : Knot) (h₁ : MeetsInLines K₁ (e '' C) (e '' S)), K₁.type = K.type ∧
      (∀ t, K₁.curve t = point (e (shadow (K.curve t))) (K.curve t 2)) ∧
      ∀ γ (hγ : IsTracks C S γ)
        (hγ' : IsTracks (e '' C) (e '' S) fun q z => e (γ (e.symm q) z)),
        (h₁.insert hγ').type = (h.insert hγ).type ∧
          (h₁.insert hγ').curve = ψ.toFun 1 ∘ (h.insert hγ).curve := by
  classical
  have hmem : ∀ y, ψ.toFun 1 y ∈ slab (e '' C) ↔ y ∈ slab C := fun y => by
    simp only [hψ, slab, mem_ofPred_eq, shadow_point, point_two, e.injective.mem_set_image]
  have h₁ : MeetsInLines (K.move ψ) (e '' C) (e '' S) := by
    refine ⟨e.isClosedMap _ h.isClosed, h.finite.image _, ?_,
      Subset.antisymm ?_ fun y ⟨⟨q, hq, hqy⟩, hyz⟩ => ?_⟩
    · exact (image_mono h.subset).trans (e.image_interior C).subset
    · rintro _ ⟨⟨t, rfl⟩, ht⟩
      have hin := (hmem _).1 ht
      exact ⟨by rw [show (K.move ψ).curve t = ψ.toFun 1 (K.curve t) from rfl, hψ, shadow_point]
                exact mem_image_of_mem _ (h.shadow_mem hin), ht.2⟩
    · obtain ⟨⟨t, ht⟩, hts⟩ := h.inter_slab.symm.subset
        (show point q (y 2) ∈ slab S from ⟨by simpa using hq, by simpa using hyz⟩)
      refine ⟨⟨t, ?_⟩, ⟨q, interior_subset (h.subset hq), hqy⟩, hyz⟩
      rw [show (K.move ψ).curve t = ψ.toFun 1 (K.curve t) from rfl, hψ, ht]
      simp [hqy]
  refine ⟨_, h₁, (Knot.type_eq_of_ambientIsotopy ψ .id fun t => rfl).symm, fun t => hψ _,
    fun γ hγ hγ' => ?_⟩
  suffices key : ∀ t, ψ.toFun 1 ((h.insert hγ).curve t) = (h₁.insert hγ').curve t from
    ⟨(Knot.type_eq_of_ambientIsotopy ψ .id key).symm, funext fun t => (key t).symm⟩
  intro t
  rw [insert_curve, insert_curve]
  have hK : (K.move ψ).curve t = ψ.toFun 1 (K.curve t) := rfl
  by_cases ht : K.curve t ∈ slab C
  · rw [insertCurve_of_mem ht, insertCurve_of_mem (hK ▸ (hmem _).2 ht), hK, hψ, hψ]
    simp
  · rw [insertCurve_of_notMem ht,
      insertCurve_of_notMem fun hc => ht ((hmem _).1 (hK ▸ hc)), hK]

/-- The end of a motion, at every height, carries a knot in lines and its inserted tracks along,
without changing the types. -/
theorem exists_changeCoordinates (h : MeetsInLines K C S) :
    ∃ (K₁ : Knot) (h₁ : MeetsInLines K₁ (G.toFun 1 '' C) (G.toFun 1 '' S)), K₁.type = K.type ∧
      (∀ t, K₁.curve t = point (G.toFun 1 (shadow (K.curve t))) (K.curve t 2)) ∧
      ∀ γ (hγ : IsTracks C S γ) (hγ' : IsTracks (G.toFun 1 '' C) (G.toFun 1 '' S) (G.mapTracks γ)),
        (h₁.insert hγ').type = (h.insert hγ).type ∧ (h₁.insert hγ').curve =
          (fun y => point (G.toFun 1 (shadow y)) (y 2)) ∘ (h.insert hγ).curve :=
  let ⟨K₁, h₁, ht, hc, hins⟩ :=
      h.exists_image G.endHomeomorph (G.isotopy (φ := fun _ => 1) contDiff_const) fun y =>
    G.isotopy_toFun_one _ y
  ⟨K₁, h₁, ht, hc, fun γ hγ hγ' => ⟨(hins γ hγ hγ').1, (hins γ hγ hγ').2.trans
    (funext fun _ => G.isotopy_toFun_one (φ := fun _ => 1) contDiff_const _)⟩⟩

/-- Lines over a set are lines over those of the points which a smaller closed set has in its
interior, if it has no others. -/
theorem restrict {S' : Set ℂ} (h : MeetsInLines K C S) (hC : C' ⊆ C) (hc : IsClosed C')
    (hS : S' ⊆ interior C') (hsub : S' ⊆ S) (hrest : S ∩ C' ⊆ S') : MeetsInLines K C' S' := by
  refine ⟨hc, h.finite.subset hsub, hS,
    Subset.antisymm (fun y ⟨hy, hy'⟩ => ⟨hrest ⟨?_, hy'.1⟩, hy'.2⟩) fun y hy => ?_⟩
  · exact (h.inter_slab.subset ⟨hy, slab_mono hC hy'⟩).1
  · exact ⟨(h.inter_slab.symm.subset (slab_mono hsub hy)).1, interior_subset (hS hy.1), hy.2⟩

/-- Lines over a set are lines over a smaller one around the points. -/
theorem anti (h : MeetsInLines K C S) (hC : C' ⊆ C) (hc : IsClosed C') (hS : S ⊆ interior C') :
    MeetsInLines K C' S :=
  h.restrict hC hc hS subset_rfl inter_subset_left

/-- Inserting tracks in the smaller set is inserting them in the larger. -/
theorem insert_anti {γ : ℂ → ℝ → ℂ} (h : MeetsInLines K C S) (hC : C' ⊆ C)
    (h' : MeetsInLines K C' S) (hγ : IsTracks C S γ) (hγ' : IsTracks C' S γ) :
    (h'.insert hγ').IsotopicNear (slab C) (h.insert hγ) := by
  classical
  refine .of_curve_eq (funext fun t => ?_)
  rw [insert_curve, insert_curve]
  by_cases ht : K.curve t ∈ slab C
  · rw [insertCurve_of_mem ht,
      insertCurve_of_mem ⟨interior_subset (h'.subset (h.shadow_mem ht)), ht.2⟩]
  · rw [insertCurve_of_notMem ht, insertCurve_of_notMem fun hc => ht (slab_mono hC hc)]

end MeetsInLines

end Canon.PlaneMotion
