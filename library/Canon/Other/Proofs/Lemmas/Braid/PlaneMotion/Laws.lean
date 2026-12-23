import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Homotopy
import Canon.Other.Proofs.Lemmas.FiniteType.Layered.Strands
import Mathlib.Algebra.Group.Commutator

/-!
# The group of tracks up to homotopy

Tracks may be run at any speed, concatenation is associative up to homotopy, resting is neutral
and running backwards is inverse. So homotopy classes of tracks form a group, in which products
run upwards. Tracks that move independently commute.

## Main definitions

* `Canon.PlaneMotion.TrackGroup`
-/

noncomputable section

open Set
open scoped ContDiff commutatorElement
open Real (smoothTransition)

namespace Canon.PlaneMotion

open BraidWord (layerBump)

variable {C S : Set ℂ} {γ δ ε : ℂ → ℝ → ℂ}

/-- Tracks at another speed. -/
def retime (φ : ℝ → ℝ) (γ : ℂ → ℝ → ℂ) (q : ℂ) (z : ℝ) : ℂ := γ q (φ z)

/-- A change of the time that keeps the times outside `(0, 1)` outside gives tracks. -/
theorem IsTracks.retime (hγ : IsTracks C S γ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h : ∀ z ∉ Ioo (0 : ℝ) 1, φ z ∉ Ioo (0 : ℝ) 1) : IsTracks C S (PlaneMotion.retime φ γ) where
  contDiff q hq := (hγ.contDiff q hq).comp hφ
  ends q hq z hz := hγ.ends q hq _ (h z hz)
  mem q hq _ := hγ.mem q hq _
  injective q hq q' hq' _ e := hγ.injective q hq q' hq' _ e

/-- Two changes of the time joined inside the ones allowed give homotopic tracks. -/
theorem IsTracks.homotopic_retime (hγ : IsTracks C S γ) {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ContDiff ℝ ∞ ψ)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∉ Ioo (0 : ℝ) 1, (1 - s) * φ z + s * ψ z ∉ Ioo (0 : ℝ) 1) :
    Homotopic C S (PlaneMotion.retime φ γ) (PlaneMotion.retime ψ γ) := by
  refine .single (IsHomotopyStep.of_family
    (Γ := fun s => PlaneMotion.retime (fun z => (1 - s) * φ z + s * ψ z) γ) (fun q hq => ?_)
    (fun s hs => hγ.retime ((contDiff_const.mul hφ).add (contDiff_const.mul hψ)) (h s hs))
    (fun q _ => by simp) fun q _ => by simp)
  exact (hγ.contDiff q hq).comp (((contDiff_const.sub contDiff_fst).mul (hφ.comp contDiff_snd)).add
    (contDiff_fst.mul (hψ.comp contDiff_snd)))

/-- A change of the time that fixes the sides of `(0, 1)` does not matter. -/
theorem IsTracks.homotopic_retime_id (hγ : IsTracks C S γ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h₀ : ∀ z ≤ 0, φ z ≤ 0) (h₁ : ∀ z, 1 ≤ z → 1 ≤ φ z) :
    Homotopic C S (PlaneMotion.retime φ γ) γ := by
  refine (hγ.homotopic_retime (ψ := id) hφ contDiff_id fun s hs z hz hmem => ?_).trans
    (.of_eq (hγ.retime (φ := id) contDiff_id fun _ h => h) fun _ _ => rfl)
  rcases not_and_or.1 hz with h | h <;> rw [not_lt] at h
  · exact absurd hmem.1 (not_lt.2 (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs.2) (h₀ z h))
      (mul_nonpos_of_nonneg_of_nonpos hs.1 h)))
  · have := h₁ z h
    refine absurd hmem.2 (not_lt.2 ?_)
    simp only [id]
    nlinarith [hs.1, hs.2]

/-- Resting afterwards changes nothing. -/
theorem IsTracks.homotopic_concat_const (hS : S ⊆ C) (hγ : IsTracks C S γ) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) :
    Homotopic C S (PlaneMotion.concat a γ fun q _ => q) γ :=
  (Homotopic.of_eq (hγ.concat (isTracks_const hS) ha) (δ := PlaneMotion.retime (fun z => z / a) γ)
    fun q _ => funext fun z => by simp [PlaneMotion.concat, PlaneMotion.retime]).trans
  (hγ.homotopic_retime_id (contDiff_id.div_const a)
    (fun _ h => div_nonpos_of_nonpos_of_nonneg h ha.1.le)
    fun _ h => (one_le_div ha.1).2 (ha.2.le.trans h))

/-- Resting first changes nothing. -/
theorem IsTracks.homotopic_const_concat (hS : S ⊆ C) (hγ : IsTracks C S γ) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) :
    Homotopic C S (PlaneMotion.concat a (fun q _ => q) γ) γ :=
  (Homotopic.of_eq ((isTracks_const hS).concat hγ ha)
    (δ := PlaneMotion.retime (fun z => (z - a) / (1 - a)) γ)
    fun q _ => funext fun z => by simp [PlaneMotion.concat, PlaneMotion.retime]).trans
  (hγ.homotopic_retime_id ((contDiff_id.sub contDiff_const).div_const _)
    (fun _ h => div_nonpos_of_nonpos_of_nonneg (by linarith [ha.1]) (by linarith [ha.2]))
    fun _ h => (one_le_div (by linarith [ha.2])).2 (by linarith))

/-- Concatenation is associative up to homotopy. -/
theorem IsTracks.homotopic_concat_assoc (hγ : IsTracks C S γ) (hδ : IsTracks C S δ)
    (hε : IsTracks C S ε) : Homotopic C S
      (PlaneMotion.concat (1 / 2) (PlaneMotion.concat (1 / 2) γ δ) ε)
      (PlaneMotion.concat (1 / 2) γ (PlaneMotion.concat (1 / 2) δ ε)) := by
  have h₂ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h₃ : (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h₄ : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine (Homotopic.of_eq ((hγ.concat hδ h₂).concat hε h₂)
    (δ := PlaneMotion.concat (1 / 4) γ (PlaneMotion.concat (1 / 3) δ ε))
    fun q _ => funext fun z => ?_).trans
    ((hγ.homotopic_concat_concat (hδ.concat hε h₃) h₄ h₂).trans
      ((Homotopic.of_eq hγ fun _ _ => rfl).concat (hδ.homotopic_concat_concat hε h₃ h₂) h₂))
  simp only [PlaneMotion.concat]
  rw [show z / (1 / 4 : ℝ) = z / (1 / 2) / (1 / 2) by ring,
    show ((z - 1 / 4) / (1 - 1 / 4) / (1 / 3) : ℝ) = (z / (1 / 2) - 1 / 2) / (1 - 1 / 2) by ring,
    show (((z - 1 / 4) / (1 - 1 / 4) - 1 / 3) / (1 - 1 / 3) : ℝ) = (z - 1 / 2) / (1 - 1 / 2) by
      ring]
  ring

/-- Going out and back is homotopic to resting. -/
theorem IsTracks.homotopic_concat_reverse (hγ : IsTracks C S γ) :
    Homotopic C S (PlaneMotion.concat (1 / 2) γ (PlaneMotion.reverse γ)) fun q _ => q := by
  have h₂ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hσ : Homotopic C S (PlaneMotion.retime smoothTransition γ) γ :=
    hγ.homotopic_retime_id smoothTransition.contDiff
      (fun z h => (smoothTransition.zero_of_nonpos h).le)
      fun z h => (smoothTransition.one_of_one_le h).ge
  have hbump : ∀ z ∉ Ioo (0 : ℝ) 1, layerBump z = 0 := fun z hz =>
    BraidWord.layerBump_outside ((not_and_or.1 hz).imp le_of_not_gt le_of_not_gt)
  refine ((hσ.symm.concat hσ.symm.reverse h₂).trans (Homotopic.of_eq
    (hσ.left.concat hσ.left.reverse h₂) (δ := PlaneMotion.retime layerBump γ)
    fun q hq => funext fun z => ?_)).trans ((hγ.homotopic_retime (φ := layerBump)
      (ψ := fun _ => 0) BraidWord.Layer.contDiff_layerBump contDiff_const
      (fun s _ z hz => by simp [hbump z hz])).trans
      (Homotopic.of_eq (hγ.retime contDiff_const fun _ _ => by simp)
        fun q hq => funext fun _ => hγ.ends q hq 0 (by simp)))
  have h1 := hγ.ends q hq 1 (by simp)
  simp only [PlaneMotion.concat, PlaneMotion.reverse, PlaneMotion.retime, layerBump]
  rw [show z / (1 / 2 : ℝ) = 2 * z by ring,
    show 1 - (z - 1 / 2) / (1 - 1 / 2) = 2 - 2 * z by ring]
  rcases le_total z (1 / 2) with h | h
  · rw [smoothTransition.one_of_one_le (x := 2 - 2 * z) (by linarith), mul_one, h1, sub_self,
      add_zero]
  · rw [smoothTransition.one_of_one_le (x := 2 * z) (by linarith), one_mul, h1]
    ring

/-- Tracks that may run at any two times at once commute. -/
theorem IsTracks.homotopic_concat_comm (hγ : IsTracks C S γ) (hδ : IsTracks C S δ)
    (hmem : ∀ q ∈ S, ∀ u v, γ q u + (δ q v - q) ∈ C)
    (hinj : ∀ q ∈ S, ∀ q' ∈ S, ∀ u v, γ q u + (δ q v - q) = γ q' u + (δ q' v - q') → q = q') :
    Homotopic C S (PlaneMotion.concat (1 / 2) γ δ) (PlaneMotion.concat (1 / 2) δ γ) := by
  refine .single (IsHomotopyStep.of_family
    (Γ := fun s q z => γ q (2 * z - s) + (δ q (2 * z - 1 + s) - q))
    (fun q hq => ?_) (fun s hs => ?_) (fun q _ => funext fun z => ?_) fun q _ => funext fun z => ?_)
  · exact ((hγ.contDiff q hq).comp ((contDiff_const.mul contDiff_snd).sub contDiff_fst)).add
      (((hδ.contDiff q hq).comp (((contDiff_const.mul contDiff_snd).sub contDiff_const).add
        contDiff_fst)).sub contDiff_const)
  · refine ⟨fun q hq => ?_, fun q hq z hz => ?_, fun q hq _ => hmem q hq _ _,
      fun q hq q' hq' _ => hinj q hq q' hq' _ _⟩
    · exact ((hγ.contDiff q hq).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).add
        (((hδ.contDiff q hq).comp (((contDiff_const.mul contDiff_id).sub contDiff_const).add
          contDiff_const)).sub contDiff_const)
    · show γ q (2 * z - s) + (δ q (2 * z - 1 + s) - q) = q
      have : 2 * z - s ∉ Ioo (0 : ℝ) 1 ∧ 2 * z - 1 + s ∉ Ioo (0 : ℝ) 1 := by
        rcases not_and_or.1 hz with h | h <;> rw [not_lt] at h <;>
          constructor <;> intro hm <;> linarith [hm.1, hm.2, hs.1, hs.2]
      rw [hγ.ends q hq _ this.1, hδ.ends q hq _ this.2, sub_self, add_zero]
  · simp only [PlaneMotion.concat, sub_zero, add_zero]
    rw [show z / (1 / 2 : ℝ) = 2 * z by ring, show (z - 1 / 2) / (1 - 1 / 2) = 2 * z - 1 by ring]
  · simp only [PlaneMotion.concat, sub_add_cancel]
    rw [show z / (1 / 2 : ℝ) = 2 * z by ring, show (z - 1 / 2) / (1 - 1 / 2) = 2 * z - 1 by ring]
    ring

/-- Tracks of the points of `S` in `C`, identified when they are homotopic. -/
instance trackSetoid (C S : Set ℂ) : Setoid {γ : ℂ → ℝ → ℂ // IsTracks C S γ} where
  r γ δ := Homotopic C S γ δ
  iseqv := ⟨fun γ => .of_eq γ.2 fun _ _ => rfl, Homotopic.symm, Homotopic.trans⟩

/-- The homotopy classes of tracks of `S` in `C`, a group in which products run upwards. -/
def TrackGroup {C S : Set ℂ} (_hS : S ⊆ C) : Type := Quotient (trackSetoid C S)

namespace TrackGroup

variable {hS : S ⊆ C}

/-- The class of tracks. -/
def mk (hγ : IsTracks C S γ) : TrackGroup hS := Quotient.mk _ ⟨γ, hγ⟩

lemma mk_eq_mk (hγ : IsTracks C S γ) (hδ : IsTracks C S δ) :
    (mk hγ : TrackGroup hS) = mk hδ ↔ Homotopic C S γ δ := Quotient.eq

/-- Every class has tracks. -/
theorem exists_mk (x : TrackGroup hS) : ∃ γ, ∃ hγ : IsTracks C S γ, mk hγ = x :=
  Quotient.inductionOn x fun γ => ⟨γ.1, γ.2, rfl⟩

instance : Mul (TrackGroup hS) :=
  ⟨Quotient.map₂
    (fun γ δ => ⟨concat (1 / 2) γ.1 δ.1, γ.2.concat δ.2 ⟨by norm_num, by norm_num⟩⟩)
    fun _ _ h _ _ h' => Homotopic.concat h h' ⟨by norm_num, by norm_num⟩⟩

instance : One (TrackGroup hS) := ⟨mk (isTracks_const hS)⟩

instance : Inv (TrackGroup hS) :=
  ⟨Quotient.map (fun γ => ⟨reverse γ.1, γ.2.reverse⟩) fun _ _ h => Homotopic.reverse h⟩

lemma mk_mul (hγ : IsTracks C S γ) (hδ : IsTracks C S δ) :
    (mk hγ * mk hδ : TrackGroup hS) =
      mk (hγ.concat hδ (a := 1 / 2) ⟨by norm_num, by norm_num⟩) := rfl

lemma mk_inv (hγ : IsTracks C S γ) : ((mk hγ)⁻¹ : TrackGroup hS) = mk hγ.reverse := rfl

lemma mk_const : (mk (isTracks_const hS) : TrackGroup hS) = 1 := rfl

instance : Group (TrackGroup hS) where
  mul_assoc x y z := by
    obtain ⟨γ, hγ, rfl⟩ := exists_mk x
    obtain ⟨δ, hδ, rfl⟩ := exists_mk y
    obtain ⟨ε, hε, rfl⟩ := exists_mk z
    exact (mk_eq_mk _ _).2 (hγ.homotopic_concat_assoc hδ hε)
  one_mul x := by
    obtain ⟨γ, hγ, rfl⟩ := exists_mk x
    exact (mk_eq_mk _ _).2 (hγ.homotopic_const_concat hS ⟨by norm_num, by norm_num⟩)
  mul_one x := by
    obtain ⟨γ, hγ, rfl⟩ := exists_mk x
    exact (mk_eq_mk _ _).2 (hγ.homotopic_concat_const hS ⟨by norm_num, by norm_num⟩)
  inv_mul_cancel x := by
    obtain ⟨γ, hγ, rfl⟩ := exists_mk x
    refine (mk_eq_mk _ _).2 ((Homotopic.of_eq (hγ.reverse.concat hγ ⟨by norm_num, by norm_num⟩)
      (δ := PlaneMotion.concat (1 / 2) (PlaneMotion.reverse γ)
        (PlaneMotion.reverse (PlaneMotion.reverse γ)))
      fun q _ => funext fun z => ?_).trans hγ.reverse.homotopic_concat_reverse)
    simp only [PlaneMotion.concat, PlaneMotion.reverse, sub_sub_cancel]

variable {F G : PlaneMotion} (hF : IsTracks C S F.tracks) (hG : IsTracks C S G.tracks)

include hF in
lemma toFun_one {q : ℂ} (hq : q ∈ S) : F.toFun 1 q = q := hF.ends q hq 1 (by simp)

/-- The class of motions run one after the other. -/
theorem mk_trans (h : IsTracks C S (F.trans G).tracks) :
    (mk h : TrackGroup hS) = mk hF * mk hG :=
  (mk_eq_mk _ _).2 (.of_eq h fun _ hq => tracks_trans F G (toFun_one hF hq))

/-- The class of a motion run backwards. -/
theorem mk_symm (h : IsTracks C S F.symm.tracks) : (mk h : TrackGroup hS) = (mk hF)⁻¹ :=
  (mk_eq_mk _ _).2 (.of_eq h fun _ hq => tracks_symm F (toFun_one hF hq))

include hF hG in
/-- The class of a commutator of motions. -/
theorem mk_commutator (h : IsTracks C S (F.commutator G).tracks) :
    (mk h : TrackGroup hS) = ⁅(mk hG)⁻¹, (mk hF)⁻¹⁆ := by
  have h₂ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hFi : IsTracks C S F.symm.tracks :=
    hF.reverse.congr fun q hq => (tracks_symm F (toFun_one hF hq)).symm
  have hGi : IsTracks C S G.symm.tracks :=
    hG.reverse.congr fun q hq => (tracks_symm G (toFun_one hG hq)).symm
  have ha : IsTracks C S (G.symm.trans F.symm).tracks :=
    (hGi.concat hFi h₂).congr fun q hq => (tracks_trans _ _ (toFun_one hGi hq)).symm
  have hb : IsTracks C S ((G.symm.trans F.symm).trans G).tracks :=
    (ha.concat hG h₂).congr fun q hq => (tracks_trans _ _ (toFun_one ha hq)).symm
  rw [show (mk h : TrackGroup hS) = mk hb * mk hF from mk_trans hb hF h, mk_trans ha hG hb,
    mk_trans hGi hFi ha, mk_symm hG hGi, mk_symm hF hFi, commutatorElement_def, inv_inv, inv_inv]

/-- The type of the knot with tracks of the class in its lines. -/
def knotType {K : Knot} (h : MeetsInLines K C S) : TrackGroup hS → KnotType :=
  Quotient.lift (fun γ => (h.insert γ.2).type) fun _ _ e =>
    (Homotopic.isotopicNear_insert h e).type_eq

lemma knotType_mk {K : Knot} (h : MeetsInLines K C S) (hγ : IsTracks C S γ) :
    knotType h (mk hγ : TrackGroup hS) = (h.insert hγ).type := rfl

end TrackGroup

end Canon.PlaneMotion
