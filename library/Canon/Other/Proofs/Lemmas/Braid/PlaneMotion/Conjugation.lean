import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.BandSlide
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.ChangeCoordinates
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Laws

/-!
# Conjugates in the group of tracks

A motion seen in the coordinates of a second one has the class of its conjugate by that one, and
tracks carried out and back along a motion that of the inner motion seen backwards through it.
Motions of disjoint parts of the plane commute, and classes are carried along by the end of a
motion.

## Main results

* `Canon.PlaneMotion.TrackGroup.mk_changeCoordinates`
* `Canon.PlaneMotion.TrackGroup.mk_comm_of_disjoint`
* `Canon.PlaneMotion.homotopic_carried_tracks`
* `Canon.PlaneMotion.TrackGroup.map`
-/

noncomputable section

open Set
open scoped ContDiff
open Real (smoothTransition)

namespace Canon.PlaneMotion

variable {C C' S K₁ K₂ : Set ℂ} {γ δ : ℂ → ℝ → ℂ} {F G H : PlaneMotion}

/-- Tracks in a set are tracks in every larger one. -/
theorem IsTracks.mono (hγ : IsTracks C S γ) (hC : C ⊆ C') : IsTracks C' S γ :=
  ⟨hγ.contDiff, hγ.ends, fun q hq z => hC (hγ.mem q hq z), hγ.injective⟩

/-- Homotopic tracks in a set are homotopic in every larger one. -/
theorem Homotopic.mono (h : Homotopic C S γ δ) (hC : C ⊆ C') : Homotopic C' S γ δ := by
  refine Relation.TransGen.lift id (fun γ δ hstep => ?_) _ _ h
  obtain ⟨Γ, hsm, hΓ, h₀, h₁⟩ := hstep
  exact ⟨Γ, hsm, fun s => (hΓ s).mono hC, h₀, h₁⟩

/-- A motion sees only how the coordinates change where it acts. -/
theorem changeCoordinates_toFun_congr {K : Set ℂ} (hF : F.SupportedIn K)
    (e : ∀ v ∈ K, G.toFun 1 v = H.toFun 1 v) :
    (F.changeCoordinates G).toFun = (F.changeCoordinates H).toFun := by
  funext z v
  simp only [changeCoordinates_toFun]
  by_cases hv : G.invFun 1 v ∈ K
  · have he : H.invFun 1 v = G.invFun 1 v :=
      H.injective 1 (by rw [H.right_inv, ← e _ hv, G.right_inv])
    rw [he, e _ (hF.mem z hv)]
  · have hv' : H.invFun 1 v ∉ K := fun hm => hv (by
      rwa [show G.invFun 1 v = H.invFun 1 v from
        G.injective 1 (by rw [G.right_inv, e _ hm, H.right_inv])])
    rw [hF z _ hv, hF z _ hv', G.right_inv, H.right_inv]

/-- Motions with the same values are equal. -/
theorem eq_of_toFun_eq (h : F.toFun = G.toFun) : F = G := by
  have hi : F.invFun = G.invFun :=
    funext fun z => funext fun v => F.injective z (by rw [F.right_inv, h, G.right_inv])
  cases F; cases G
  simp only at h hi
  subst h hi
  rfl

/-- Changes of coordinates one after the other are one change. -/
theorem changeCoordinates_changeCoordinates :
    ((F.changeCoordinates G).changeCoordinates H).toFun =
      (F.changeCoordinates (G.trans H)).toFun := by
  funext z v
  have hi : (G.trans H).invFun 1 v = G.invFun 1 (H.invFun 1 v) :=
    (G.trans H).injective 1 (by rw [(G.trans H).right_inv, trans_toFun_one, G.right_inv,
      H.right_inv])
  simp only [changeCoordinates_toFun, trans_toFun_one, hi]

/-- Tracks of a motion seen through the end of a motion that fixes their points. -/
theorem IsTracks.changeCoordinates (hF : IsTracks C S F.tracks) (hG : G.SupportedIn C)
    (hfix : ∀ q ∈ S, G.toFun 1 q = q) : IsTracks C S (F.changeCoordinates G).tracks := by
  have h := (hF.mapTracks G).mono (C' := C) (by rintro _ ⟨u, hu, rfl⟩; exact hG.mem 1 hu)
  rwa [show G.toFun 1 '' S = S from (image_congr hfix).trans (image_id' S)] at h

namespace TrackGroup

variable {hS : S ⊆ C}

/-- The class of a motion in other coordinates is a conjugate. -/
theorem mk_changeCoordinates (hF : IsTracks C S F.tracks) (hG : IsTracks C S G.tracks)
    (hCF : F.SupportedIn C) (hCG : G.SupportedIn C)
    (h : IsTracks C S (F.changeCoordinates G).tracks) :
    (mk h : TrackGroup hS) = (mk hG)⁻¹ * mk hF * mk hG := by
  have h₂ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hG1 : ∀ q ∈ S, G.toFun 1 q = q := fun q hq => toFun_one hG hq
  have hσ : Homotopic C S (retime smoothTransition G.tracks) G.tracks :=
    hG.homotopic_retime_id smoothTransition.contDiff
      (fun z hz => (smoothTransition.zero_of_nonpos hz).le)
      fun z hz => (smoothTransition.one_of_one_le hz).ge
  have e : (mk hG : TrackGroup hS) = mk hσ.left := ((mk_eq_mk _ _).2 hσ).symm
  rw [e, mk_inv, mk_mul, mk_mul, mk_eq_mk]
  set α : ℝ → ℝ := fun z => smoothTransition (1 - 4 * z) + smoothTransition (2 * z - 1)
  have hα : ContDiff ℝ ∞ α := (smoothTransition.contDiff.comp (contDiff_const.sub
    (contDiff_const.mul contDiff_id))).add (smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have hα₁ : ∀ z ∉ Ioo (0 : ℝ) 1, α z = 1 := fun z hz => by
    rcases not_and_or.1 hz with hz | hz <;> rw [not_lt] at hz
    · simp [α, smoothTransition.one_of_one_le (show 1 ≤ 1 - 4 * z by linarith),
        smoothTransition.zero_of_nonpos (show 2 * z - 1 ≤ 0 by linarith)]
    · simp [α, smoothTransition.zero_of_nonpos (show 1 - 4 * z ≤ 0 by linarith),
        smoothTransition.one_of_one_le (show 1 ≤ 2 * z - 1 by linarith)]
  have hF4 : ∀ q ∈ S, ∀ z ∉ Ioo (0 : ℝ) 1, F.toFun (4 * z - 1) q = q := fun q hq z hz =>
    hF.ends q hq _ fun hm => hz ⟨by linarith [hm.1], by linarith [hm.2]⟩
  set Γ : ℝ → ℂ → ℝ → ℂ := fun s q z =>
    G.toFun ((1 - s) * α z + s) (F.toFun (4 * z - 1) q)
  have hstep : Homotopic C S (Γ 0) (Γ 1) := by
    refine .single (IsHomotopyStep.of_family (Γ := Γ) (fun q _ => ?_) (fun s _ => ?_)
      (fun _ _ => rfl) fun _ _ => rfl)
    · exact G.contDiff_toFun_comp le_rfl
        (((contDiff_const.sub contDiff_fst).mul (hα.comp contDiff_snd)).add contDiff_fst)
        (F.contDiff_toFun_comp le_rfl ((contDiff_const.mul contDiff_snd).sub contDiff_const)
          contDiff_const)
    · refine ⟨fun q _ => G.contDiff_toFun_comp le_rfl ((contDiff_const.mul hα).add contDiff_const)
          (F.contDiff_toFun_comp le_rfl ((contDiff_const.mul contDiff_id).sub contDiff_const)
            contDiff_const), fun q hq z hz => ?_, fun q hq z => hCG.mem _ (hCF.mem _ (hS hq)),
        fun q hq q' hq' z he => hF.injective q hq q' hq' _ (G.injective _ he)⟩
      show G.toFun _ (F.toFun _ q) = q
      rw [hα₁ z hz, mul_one, sub_add_cancel, hF4 q hq z hz, hG1 q hq]
  refine (h.homotopic_retime_id (φ := fun z => 4 * z - 1) ((contDiff_const.mul contDiff_id).sub
      contDiff_const) (fun z hz => by linarith) fun z hz => by linarith).symm.trans
    ((Homotopic.of_eq (h.retime (φ := fun z => 4 * z - 1)
      ((contDiff_const.mul contDiff_id).sub contDiff_const)
      fun z hz hm => hz ⟨by linarith [hm.1], by linarith [hm.2]⟩) (δ := Γ 1)
      fun q hq => funext fun z => ?_).trans (hstep.symm.trans
        (Homotopic.of_eq hstep.left fun q hq => funext fun z => ?_)))
  · simp only [retime, tracks, changeCoordinates_toFun, Γ, sub_self, zero_mul, zero_add]
    rw [show G.invFun 1 q = q from G.injective 1 (by rw [G.right_inv, hG1 q hq])]
  · simp only [Γ, α, sub_zero, one_mul, add_zero, concat, reverse, retime, tracks]
    rw [show z / (1 / 2 : ℝ) / (1 / 2) = 4 * z by ring,
      show (z / (1 / 2 : ℝ) - 1 / 2) / (1 - 1 / 2) = 4 * z - 1 by ring,
      show (z - 1 / 2 : ℝ) / (1 - 1 / 2) = 2 * z - 1 by ring]
    rcases le_total z (1 / 4) with h₁ | h₁
    · rw [smoothTransition.zero_of_nonpos (show 2 * z - 1 ≤ 0 by linarith),
        F.before (4 * z - 1) (by linarith)]
      simp
    rw [smoothTransition.zero_of_nonpos (show 1 - 4 * z ≤ 0 by linarith), G.toFun_zero, zero_add]
    rcases le_total z (1 / 2) with h₃ | h₃
    · rw [smoothTransition.zero_of_nonpos (show 2 * z - 1 ≤ 0 by linarith)]
      simp
    · rw [F.after (4 * z - 1) (by linarith), toFun_one hF hq]
      simp

/-- Motions of disjoint parts of the plane commute. -/
theorem mk_comm_of_disjoint (hF : IsTracks C S F.tracks) (hG : IsTracks C S G.tracks)
    (h₁ : F.SupportedIn K₁) (h₂ : G.SupportedIn K₂) (hd : Disjoint K₁ K₂) :
    (mk hF : TrackGroup hS) * mk hG = mk hG * mk hF := by
  rw [mk_mul, mk_mul, mk_eq_mk]
  have key : ∀ q u v, F.tracks q u + (G.tracks q v - q) = F.toFun u (G.toFun v q) := fun q u v => by
    by_cases hq : q ∈ K₂
    · rw [tracks, h₁ u q fun h => disjoint_left.1 hd h hq,
        h₁ u _ fun h => disjoint_left.1 hd h (h₂.mem v hq)]
      simp [tracks]
    · rw [tracks, h₂ v q hq]
      simp [tracks, h₂ v q hq]
  refine hF.homotopic_concat_comm hG (fun q hq u v => ?_) fun q _ q' _ u v e => ?_
  · by_cases hqK : q ∈ K₂
    · rw [tracks, h₁ u q fun h => disjoint_left.1 hd h hqK, add_sub_cancel]
      exact hG.mem q hq v
    · rw [tracks, tracks, h₂ v q hqK, sub_self, add_zero]
      exact hF.mem q hq u
  · rw [key, key] at e
    exact G.injective v (F.injective u e)

end TrackGroup

/-- Carried out and back along a motion, a motion is seen backwards through it. -/
theorem homotopic_carried_tracks
    (hmem : ∀ q ∈ S, ∀ u v, H.toFun u (H.invFun 1 (G.toFun v (H.toFun 1 q))) ∈ C)
    (hG1 : ∀ q ∈ S, G.toFun 1 (H.toFun 1 q) = H.toFun 1 q) {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α)
    (hout : ∀ z ∉ Ioo (0 : ℝ) 1, α z = 0) (hwait : ∀ z ∈ Icc (1 / 3 : ℝ) (2 / 3), α z = 1) :
    Homotopic C S (carried (fun q z => H.toFun (α z) q) G.tracks)
      (G.changeCoordinates H.symm).tracks := by
  set Γ : ℝ → ℂ → ℝ → ℂ := fun s q z =>
    H.toFun ((1 - s) * α z) (H.invFun 1 (G.toFun (3 * z - 1) (H.toFun 1 q)))
  have hrest : ∀ q ∈ S, ∀ z, z ∉ Ioo (1 / 3 : ℝ) (2 / 3) →
      G.toFun (3 * z - 1) (H.toFun 1 q) = H.toFun 1 q := fun q hq z hz => by
    rcases not_and_or.1 hz with h | h <;> rw [not_lt] at h
    · exact G.before _ (by linarith) _
    · rw [G.after _ (by linarith), hG1 q hq]
  have hends : ∀ s, ∀ q ∈ S, ∀ z ∉ Ioo (0 : ℝ) 1, Γ s q z = q := fun s q hq z hz => by
    show H.toFun _ _ = q
    rw [hout z hz, mul_zero, H.toFun_zero,
      hrest q hq z fun hm => hz ⟨by linarith [hm.1], by linarith [hm.2]⟩, H.left_inv]
  have ht : ∀ s, IsTracks C S (Γ s) := fun s =>
    ⟨fun q _ => H.contDiff_toFun_comp le_rfl (contDiff_const.mul hα) (H.contDiff_invFun_comp
      le_rfl contDiff_const (G.contDiff_toFun_comp le_rfl
        ((contDiff_const.mul contDiff_id).sub contDiff_const) contDiff_const)),
      hends s, fun q hq _ => hmem q hq _ _, fun q _ q' _ z e =>
        H.injective 1 (G.injective _ ((H.symm.injective 1).eq_iff.1
          (by simpa using H.injective _ e)))⟩
  refine ((Homotopic.of_eq (ht 0) (δ := carried (fun q z => H.toFun (α z) q) G.tracks)
    fun q hq => funext fun z => ?_).symm.trans (.single (IsHomotopyStep.of_family (Γ := Γ)
      (fun q _ => ?_) (fun s _ => ht s) (fun _ _ => rfl) fun _ _ => rfl))).trans
    ((Homotopic.of_eq (ht 1) (δ := retime (fun z => 3 * z - 1)
      (G.changeCoordinates H.symm).tracks) fun q hq => funext fun z => ?_).trans ?_)
  · show H.toFun ((1 - 0) * α z) _ = carried _ _ q z
    simp only [carried, tracks, sub_zero, one_mul, hwait (1 / 2) ⟨by norm_num, by norm_num⟩]
    by_cases hz : z ∈ Ioo (1 / 3 : ℝ) (2 / 3)
    · rw [hwait z (Ioo_subset_Icc_self hz), H.right_inv, add_sub_cancel]
    · rw [hrest q hq z hz, H.left_inv, sub_self, add_zero]
  · exact H.contDiff_toFun_comp le_rfl ((contDiff_const.sub contDiff_fst).mul
      (hα.comp contDiff_snd)) (H.contDiff_invFun_comp le_rfl contDiff_const
        (G.contDiff_toFun_comp le_rfl ((contDiff_const.mul contDiff_snd).sub contDiff_const)
          contDiff_const))
  · simp only [Γ, retime, tracks, changeCoordinates_toFun, sub_self, zero_mul, H.toFun_zero,
      symm_toFun_one]
    congr 2
    simp [symm, H.invFun_before le_rfl]
  · have hcc : IsTracks C S (G.changeCoordinates H.symm).tracks := by
      have hi : ∀ q, H.symm.invFun 1 q = H.toFun 1 q := fun q => by
        simp [symm, H.invFun_before le_rfl]
      refine ⟨fun q _ => (G.changeCoordinates H.symm).contDiff_tracks q, fun q hq z hz => ?_,
        fun q hq z => ?_, fun q _ q' _ z e => (G.changeCoordinates H.symm).injective z e⟩
      · simp only [tracks, changeCoordinates_toFun, hi, symm_toFun_one]
        rcases not_and_or.1 hz with h | h <;> rw [not_lt] at h
        · rw [G.before z h, H.left_inv]
        · rw [G.after z h, hG1 q hq, H.left_inv]
      · simp only [tracks, changeCoordinates_toFun, hi, symm_toFun_one]
        simpa using hmem q hq 0 z
    exact hcc.homotopic_retime_id ((contDiff_const.mul contDiff_id).sub contDiff_const)
      (fun z hz => by linarith) fun z hz => by linarith

/-- The end of a motion respects homotopy. -/
theorem Homotopic.mapTracks (h : Homotopic C S γ δ) (G : PlaneMotion) :
    Homotopic (G.toFun 1 '' C) (G.toFun 1 '' S) (G.mapTracks γ) (G.mapTracks δ) := by
  refine Relation.TransGen.lift G.mapTracks (fun γ δ => ?_) _ _ h
  rintro ⟨Γ, hsm, hΓ, h₀, h₁⟩
  refine ⟨fun s => G.mapTracks (Γ s), ?_, fun s => (hΓ s).mapTracks G, ?_, ?_⟩ <;>
    rintro _ ⟨q, hq, rfl⟩
  · simp only [PlaneMotion.mapTracks, G.left_inv]
    exact G.contDiff_toFun_comp le_rfl contDiff_const (hsm q hq)
  · funext z; simp [PlaneMotion.mapTracks, G.left_inv, h₀ q hq]
  · funext z; simp [PlaneMotion.mapTracks, G.left_inv, h₁ q hq]

namespace TrackGroup

variable {hS : S ⊆ C} (G)

/-- The end of a motion carries the classes along. -/
def map {S' : Set ℂ} {hS' : S' ⊆ C'} (hC : G.toFun 1 '' C ⊆ C') (e : G.toFun 1 '' S = S') :
    TrackGroup hS →* TrackGroup hS' where
  toFun := Quotient.map (fun γ => ⟨G.mapTracks γ.1, e ▸ (γ.2.mapTracks G).mono hC⟩)
    fun _ _ h => show Homotopic C' S' _ _ from e ▸ (h.mapTracks G).mono hC
  map_one' := (mk_eq_mk _ _).2 (.of_eq (e ▸ ((isTracks_const hS).mapTracks G).mono hC)
    fun q _ => funext fun _ => G.right_inv 1 q)
  map_mul' x y := by
    obtain ⟨γ, hγ, rfl⟩ := exists_mk x
    obtain ⟨δ, hδ, rfl⟩ := exists_mk y
    have h₂ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    subst e
    refine (mk_eq_mk _ _).2 (.of_eq (((hγ.concat hδ h₂).mapTracks G).mono hC) ?_)
    rintro _ ⟨q, hq, rfl⟩
    funext z
    rcases le_total z (1 / 2) with h | h
    · rw [((hδ.mapTracks G)).concat_of_le h₂ (mem_image_of_mem _ hq) h]
      simp only [mapTracks, G.left_inv, hδ.concat_of_le h₂ hq h]
    · rw [((hγ.mapTracks G)).concat_of_ge h₂ (mem_image_of_mem _ hq) h]
      simp only [mapTracks, G.left_inv, hγ.concat_of_ge h₂ hq h]

variable {G}

lemma map_mk {S' : Set ℂ} {hS' : S' ⊆ C'} (hC : G.toFun 1 '' C ⊆ C')
    (e : G.toFun 1 '' S = S') (hγ : IsTracks C S γ) (h : IsTracks C' S' (G.mapTracks γ)) :
    map G hC e (mk hγ : TrackGroup hS) = (mk h : TrackGroup hS') := rfl

end TrackGroup

end Canon.PlaneMotion
