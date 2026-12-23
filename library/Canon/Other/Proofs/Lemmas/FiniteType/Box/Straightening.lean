import Canon.Other.Proofs.FiniteType.Goussarov.CkMove
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.Relink
import Canon.Other.Proofs.Lemmas.FiniteType.Proper.VassilievSpace
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Flow
import Canon.Other.Proofs.Lemmas.Knot.Closure.PlanarTransport
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.NormalForm
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Balls in space are boxes up to isotopy

A positive embedding of space into space becomes the identity on a given compact set after an
ambient isotopy: the set is shrunk inside the embedding to where it is nearly linear. So a braid
put into a ball of space is, on knot types, a braid put into the box.

## Main results

* `Canon.exists_ambientIsotopy_eqOn_id`: the isotopy.
* `Canon.ProperLink.ReplacesBraid.replacement`: replacements in balls are replacements in the
  box.
* `Canon.ProperLink.IsCkEquivalent.eqvGen_replacement`: so `Cₖ`-equivalent knots are joined by
  replacements of the braids of trees in the box.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff NNReal

namespace Canon

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- An isotopy that rests outside a compact set is carried along an open embedding. -/
theorem AmbientIsotopy.exists_along {φ : V → V} (hφ : ContDiff ℝ ∞ φ) (hemb : IsOpenEmbedding φ)
    (hbij : ∀ q, Bijective (mfderiv (𝓡 3) (𝓡 3) φ q)) (H : AmbientIsotopy) {C : Set V}
    (hC : IsCompact C) (hH : ∀ t x, x ∉ C → H.toFun t x = x) :
    ∃ ψ : AmbientIsotopy, ∀ t x, ψ.toFun t (φ x) = φ (H.toFun t x) := by
  have hH' : ∀ t x, x ∉ C → H.invFun t x = x := fun t x hx => by
    conv_lhs => rw [← hH t x hx]
    exact H.left_inv t x
  have smooth : ∀ {g : ℝ → V → V}, ContDiff ℝ ∞ (uncurry g) → (∀ t x, x ∉ C → g t x = x) →
      ContDiff ℝ ∞ fun p : ℝ × V => extendById φ (g p.1) p.2 := fun hg hgC =>
    contMDiff_iff_contDiff.1 (by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact contMDiff_extendById hφ.contMDiff hemb hbij hg hC hgC)
  have inv : ∀ (f g : V → V), (∀ x, x ∉ C → f x = x) → (∀ x, x ∉ C → g x = x) →
      (∀ x, f (g x) = x) → ∀ y, extendById φ f (extendById φ g y) = y := by
    intro f g hf hg hfg y
    by_cases hy : y ∈ range φ
    · obtain ⟨x, rfl⟩ := hy
      rw [extendById_apply hemb.injective, extendById_apply hemb.injective, hfg]
    · have hn : y ∉ φ '' C := fun h => hy (image_subset_range φ C h)
      rw [extendById_of_notMem hemb (g := fun _ => g) (s := 0) (fun _ => hg) hn,
        extendById_of_notMem hemb (g := fun _ => f) (s := 0) (fun _ => hf) hn]
  refine ⟨
    { toFun := fun t => extendById φ (H.toFun t)
      invFun := fun t => extendById φ (H.invFun t)
      smooth := smooth H.smooth hH
      smooth_inv := smooth H.smooth_inv hH'
      left_inv := fun t => inv _ _ (hH' t) (hH t) (H.left_inv t)
      right_inv := fun t => inv _ _ (hH t) (hH' t) (H.right_inv t)
      map_zero := fun y => ?_ }, fun t x => extendById_apply hemb.injective _ x⟩
  by_cases hy : y ∈ range φ
  · obtain ⟨x, rfl⟩ := hy
    rw [extendById_apply hemb.injective, H.map_zero]
  · exact extendById_of_notMem hemb hH fun h => hy (image_subset_range φ C h)

/-- Some isotopy that rests outside a compact set shrinks a ball towards the origin. -/
theorem exists_ambientIsotopy_shrinkBall (R : ℝ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    ∃ (H : AmbientIsotopy) (C : Set V), IsCompact C ∧ (∀ t x, x ∉ C → H.toFun t x = x) ∧
      ∀ x, ‖x‖ ≤ R → H.toFun 1 x = r • x := by
  set T : ℝ := -Real.log r with hT
  have hT₀ : 0 ≤ T := neg_nonneg.2 (Real.log_nonpos hr₀.le hr₁)
  let χ : ContDiffBump (0 : V) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  set F : V → V := fun x => χ x • (-T • x) with hF
  have hFs : ContDiff ℝ ∞ F := χ.contDiff.smul (contDiff_id.const_smul (-T))
  have hFc : HasCompactSupport F := χ.hasCompactSupport.smul_right
  obtain ⟨H, hH, -⟩ := AmbientIsotopy.exists_flowsAlong hFs hFc
  refine ⟨H, tsupport F, hFc, fun t x hx =>
    hH.toFun_eq_self hFs hFc (image_eq_zero_of_notMem_tsupport hx) t, fun x hx => ?_⟩
  obtain ⟨K, hK⟩ := (hFs.of_le (by simp) : ContDiff ℝ 1 F).lipschitzWith_of_hasCompactSupport
    hFc one_ne_zero
  set γ : ℝ → V := fun u => Real.exp (-T * u) • x with hγ
  have hd : ∀ u, HasDerivAt γ ((Real.exp (-T * u) * -T) • x) u := fun u => by
    simpa [hγ] using (((hasDerivAt_id u).const_mul (-T)).exp).smul_const x
  have hval : ∀ u ∈ Icc (0 : ℝ) 1, F (γ u) = (Real.exp (-T * u) * -T) • x := fun u hu => by
    have h1 : Real.exp (-T * u) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hu.1])
    have hle : ‖γ u‖ ≤ |R| + 1 := by
      rw [hγ, norm_smul, Real.norm_eq_abs, Real.abs_exp]
      nlinarith [le_abs_self R, norm_nonneg x, Real.exp_pos (-T * u)]
    rw [hF]
    dsimp only
    rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hle), one_smul, hγ, smul_smul]
    ring_nf
  have key : EqOn (fun u => H.toFun u x) γ (Icc 0 1) :=
    ODE_solution_unique (v := fun _ => F) (fun _ => hK)
      (fun u _ => (hH x u).continuousAt.continuousWithinAt)
      (fun u _ => (hH x u).hasDerivWithinAt)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u hu => (hval u (Ico_subset_Icc_self hu)).symm ▸ (hd u).hasDerivWithinAt)
      (by simp [hγ, H.map_zero])
  have h1 := key (right_mem_Icc.2 zero_le_one)
  simpa [hγ, hT, Real.exp_log hr₀] using h1

/-- After an ambient isotopy a positive embedding of space is the identity on a compact set. -/
theorem exists_ambientIsotopy_eqOn_id {φ : V → V}
    (hφ : Skein.IsPositiveEmbedding (standardOrientation 3) φ) {B : Set V} (hB : IsCompact B) :
    ∃ ψ : AmbientIsotopy, ∀ x ∈ B, ψ.toFun 1 (φ x) = x := by
  have hs : ContDiff ℝ ∞ φ := hφ.2.1.contDiff
  obtain ⟨α, δ, hδ, hα⟩ := Skein.SpaceBracket.exists_ambientIsotopy_straighten hs hφ.1
    (fun q => by rw [← mfderiv_eq_fderiv]; exact hφ.bijective_mfderiv q)
    (Skein.SpaceBracket.det_pos_of_isPositiveEmbedding hφ 0)
  obtain ⟨R, hR⟩ := hB.isBounded.exists_norm_le
  set r : ℝ := min 1 (δ / (|R| + 1)) with hr
  have hr₀ : 0 < r := lt_min one_pos (div_pos hδ (by positivity))
  obtain ⟨H, C, hC, hHC, hHr⟩ := exists_ambientIsotopy_shrinkBall R hr₀ (min_le_left _ _)
  obtain ⟨Θ, hΘ⟩ := H.exists_along hs hφ.1 hφ.bijective_mfderiv hC hHC
  obtain ⟨l, hl⟩ := (AmbientIsotopy.isLinearlyReached_of_det_pos
    (A := r⁻¹ • ContinuousLinearMap.id ℝ V) (by
      simp [ContinuousLinearMap.det, LinearMap.det_smul, hr₀])).exists_ambientIsotopy
  refine ⟨(Θ.trans α).trans l, fun x hx => ?_⟩
  show l.toFun 1 (α.toFun 1 (Θ.toFun 1 (φ x))) = x
  rw [hΘ, hHr x (hR x hx), hα, hl]
  · simp [smul_smul, hr₀.ne']
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀]
    calc r * ‖x‖ ≤ δ / (|R| + 1) * (|R| + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith [hR x hx, le_abs_self R]) (norm_nonneg _)
            (div_pos hδ (by positivity)).le
      _ = δ := div_mul_cancel₀ _ (by positivity)

namespace ProperLink

variable {L L' : ProperLink (𝓡 3) V 1 0}

/-- A braid put into a ball of space is, on knot types, a braid put into the box. -/
theorem ReplacesBraid.replacement {m : ℕ} {w : BraidWord m}
    (h : L.ReplacesBraid (standardOrientation 3) w L') :
    BraidWord.Replacement w (ProperLinkType.knotType L.type)
      (ProperLinkType.knotType L'.type) := by
  obtain ⟨e, he, h₁, h₂, hag, -⟩ := h
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_eqOn_id he (BraidWord.isCompact_box m)
  obtain ⟨K, hK⟩ := exists_knot_curve_eq L
  obtain ⟨K', hK'⟩ := exists_knot_curve_eq L'
  have himg : ∀ N : ProperLink (𝓡 3) V 1 0, N.image = range (N.circle 0) := fun N => by
    simp only [ProperLink.image, iUnion_of_empty, union_empty]
    exact (congrArg iUnion (funext fun i : Fin 1 => by rw [Subsingleton.elim i 0])).trans
      (iUnion_const _)
  rw [himg, ← hK] at h₁
  rw [himg, ← hK'] at h₂
  obtain ⟨hout, hdir⟩ := hag 0
  rw [← hK, ← hK'] at hout
  have hinj : Injective (ψ.toFun 1) := ψ.injective_at 1
  have hbox : ∀ S ⊆ BraidWord.box m, ψ.toFun 1 '' (e '' S) = S := fun S hS => by
    rw [image_image]
    exact (image_congr fun x hx => hψ x (hS hx)).trans (image_id' S)
  have hb := hbox _ Subset.rfl
  refine ⟨K.move ψ, K'.move ψ,
    (Knot.type_eq_iff.2 (K.isIsotopic_move ψ)).symm.trans (ProperLinkType.knotType_type hK).symm,
    (Knot.type_eq_iff.2 (K'.isIsotopic_move ψ)).symm.trans (ProperLinkType.knotType_type hK').symm,
    ?_, ?_, ?_, fun s t hst hs => ?_⟩
  · rw [Knot.range_move]
    conv_lhs => rw [← hb]
    rw [← image_inter hinj, h₁, hbox _ (BraidWord.geometricBraid_subset_box w)]
  · rw [Knot.range_move]
    conv_lhs => rw [← hb]
    rw [← image_inter hinj, h₂, hbox _ (BraidWord.geometricBraid_subset_box _)]
  · rw [Knot.range_move, Knot.range_move, ← hb, ← image_sdiff hinj, ← image_sdiff hinj, hout]
  · rw [Knot.move_curve_apply, Knot.move_curve_apply] at hst
    have he' : K.curve s = K'.curve t := hinj hst
    have hns : L.circle 0 s ∉ e '' BraidWord.box m := fun hm =>
      hs (hb ▸ ⟨L.circle 0 s, hm, by rw [Knot.move_curve_apply, hK]⟩)
    have hray := hdir s t (by rw [← hK, ← hK']; exact he') hns
    rw [curveVelocity_eq_deriv, curveVelocity_eq_deriv, ← hK, ← hK'] at hray
    rw [Knot.deriv_move, Knot.deriv_move, ← he']
    exact hray.map (fderiv ℝ (ψ.toFun 1) (K.curve s)).toLinearMap

/-- A move of a tree braid on links in space is a replacement of that braid on knot types. -/
theorem IsTreeCkMove.exists_replacement {k : ℕ}
    (h : L.IsTreeCkMove (standardOrientation 3) k L') :
    ∃ w, BraidWord.IsTreeWord (k - 1) w ∧
      (BraidWord.Replacement w (ProperLinkType.knotType L.type)
          (ProperLinkType.knotType L'.type) ∨
        BraidWord.Replacement w (ProperLinkType.knotType L'.type)
          (ProperLinkType.knotType L.type)) := by
  obtain ⟨g, g', hg, hg', w, hw, hr⟩ := h
  rw [show L.type = g.type from Quot.sound hg,
    show L'.type = g'.type from (Quot.sound hg').symm]
  exact ⟨w, hw, hr.imp ReplacesBraid.replacement ReplacesBraid.replacement⟩

/-- Knots equivalent by the moves of trees are joined by replacements of tree braids in the
box. -/
theorem IsCkEquivalent.eqvGen_replacement {k : ℕ}
    (h : L.IsCkEquivalent (standardOrientation 3) k L') :
    Relation.EqvGen (fun s s' => ∃ w, BraidWord.IsTreeWord (k - 1) w ∧
        BraidWord.Replacement w s s')
      (ProperLinkType.knotType L.type) (ProperLinkType.knotType L'.type) := by
  induction h with
  | rel g g' h =>
    rcases h with h | h
    · obtain ⟨w, hw, hr | hr⟩ := h.exists_replacement
      · exact .rel _ _ ⟨w, hw, hr⟩
      · exact .symm _ _ (.rel _ _ ⟨w, hw, hr⟩)
    · rw [show g.type = g'.type from Quot.sound h]
      exact .refl _
  | refl g => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

end ProperLink

end Canon
