/-
The core disc of the cap and its product tube.
-/
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.Cap
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Lemmas.TopManifold.FullDimensionClopen
import Canon.Lemmas.Manifold3.ClopenPiece
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The core disc of the cap

The core `D² × 0` of the handle is a flat disc, and the part `(D² ∖ 0) × D°` of the handle is a
product collar of the open solid torus `S¹ × D°` in which the disc is a product.  In the capped
manifold this collar continues the tube of the knot.

## Main results

* `FarTopology.CG.handleCollar`, `FarTopology.CG.isOpenEmbedding_handleCollar`: the collar.
* `FarTopology.CG.tubeInDisc`: the tube read on the open disc.
* `FarTopology.CG.exists_coreDisc_collar`: the disc in the capped manifold.
-/

open Set Metric Topology Function TopManifold TopManifold.SolidTorusGluing
open scoped Manifold NNReal

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CappedTube (Sphere₃)

/-- The values of the collar lie in the handle. -/
theorem handleCollar_mem (p : ℝ≥0 × (Circle × ℂ)) :
    (((1 + (p.1 : ℝ))⁻¹ • (p.2.1 : ℂ), (Homeomorph.unitBall p.2.2 : ℂ)) : ℂ × ℂ) ∈
      closedBall (0 : ℂ × ℂ) 1 := by
  rw [mem_closedBall_zero_iff, Prod.norm_mk, norm_smul, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (inv_nonneg.2 (by positivity))]
  exact max_le (inv_le_one_of_one_le₀ (le_add_of_nonneg_right p.1.2))
    (mem_ball_zero_iff.1 (Homeomorph.unitBall p.2.2).2).le

/-- The collar `(s, (u, v)) ↦ (u / (1 + s), v / √(1 + ‖v‖²))` in the handle. -/
def handleCollar : C(ℝ≥0 × (Circle × ℂ), Handle) :=
  ⟨fun p => ⟨_, handleCollar_mem p⟩,
    ((((by fun_prop : Continuous fun p : ℝ≥0 × (Circle × ℂ) => 1 + (p.1 : ℝ)).inv₀
      fun p => (zero_lt_one.trans_le (le_add_of_nonneg_right p.1.2)).ne').smul (by fun_prop)).prodMk
        (by fun_prop)).subtype_mk handleCollar_mem⟩

/-- The collar point over `(t, u, z)` is `(u / (1 + t), z')`, `z'` the point `z` of the open unit
disc. -/
theorem coe_handleCollar (p : ℝ≥0 × (Circle × ℂ)) : (handleCollar p).1 =
    ((1 + (p.1 : ℝ))⁻¹ • (p.2.1 : ℂ), (Homeomorph.unitBall p.2.2 : ℂ)) := rfl

/-- The first coordinate of a collar point over `t` has norm `(1 + t)⁻¹`. -/
theorem norm_fst_handleCollar (p : ℝ≥0 × (Circle × ℂ)) :
    ‖(handleCollar p).1.1‖ = (1 + (p.1 : ℝ))⁻¹ := by
  rw [coe_handleCollar, norm_smul, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (inv_nonneg.2 (by positivity))]

/-- The second coordinate of a collar point has norm less than `1`. -/
theorem norm_snd_handleCollar (p : ℝ≥0 × (Circle × ℂ)) : ‖(handleCollar p).1.2‖ < 1 :=
  mem_ball_zero_iff.1 (Homeomorph.unitBall p.2.2).2

/-- A collar point lies on the attaching face exactly at time `0`. -/
theorem handleCollar_mem_face_iff (p : ℝ≥0 × (Circle × ℂ)) :
    ‖(handleCollar p).1.1‖ = 1 ↔ p.1 = 0 := by
  rw [norm_fst_handleCollar, inv_eq_one, add_eq_left, NNReal.coe_eq_zero]

/-- A collar point lies on the core disc exactly over the core circle. -/
theorem snd_handleCollar_eq_zero_iff (p : ℝ≥0 × (Circle × ℂ)) :
    (handleCollar p).1.2 = 0 ↔ p.2.2 = 0 := by
  constructor
  · intro h
    refine Homeomorph.unitBall.injective (Subtype.ext ?_)
    exact (show (Homeomorph.unitBall p.2.2 : ℂ) = 0 from h).trans
      (Homeomorph.coe_unitBall_apply_zero (E := ℂ)).symm
  · intro h
    show (Homeomorph.unitBall p.2.2 : ℂ) = 0
    rw [h, Homeomorph.coe_unitBall_apply_zero]

/-- The collar is openly embedded. -/
theorem isOpenEmbedding_handleCollar : IsOpenEmbedding handleCollar := by
  set O : Set Handle := {p | p.1.1 ≠ 0 ∧ ‖p.1.2‖ < 1}
  have h1c : Continuous fun p : Handle => p.1.1 := by fun_prop
  have hO : IsOpen O := (isOpen_ne.preimage h1c).inter
    (isOpen_lt (by fun_prop : Continuous fun p : Handle => ‖p.1.2‖) continuous_const)
  have hmem : ∀ p, handleCollar p ∈ O := fun p => ⟨by
    rw [← norm_pos_iff, norm_fst_handleCollar]; positivity, norm_snd_handleCollar p⟩
  have hn : Continuous fun p : O => ‖p.1.1.1‖⁻¹ :=
    (by fun_prop : Continuous fun p : O => ‖p.1.1.1‖).inv₀ fun p => norm_ne_zero_iff.2 p.2.1
  have hdm : ∀ p : O, ‖p.1.1.1‖⁻¹ • p.1.1.1 ∈ Submonoid.unitSphere ℂ := fun p => by
    simp [Submonoid.unitSphere, p.2.1]
  have hbm : ∀ p : O, p.1.1.2 ∈ ball (0 : ℂ) 1 := fun p => mem_ball_zero_iff.2 p.2.2
  let d : O → ℝ≥0 × (Circle × ℂ) := fun p =>
    ((‖p.1.1.1‖⁻¹ - 1).toNNReal, (⟨_, hdm p⟩, Homeomorph.unitBall.symm ⟨_, hbm p⟩))
  have hd : Continuous d :=
    (continuous_real_toNNReal.comp (hn.sub continuous_const)).prodMk
      (((hn.smul (by fun_prop)).subtype_mk hdm).prodMk
        (Homeomorph.unitBall.symm.continuous.comp
          ((by fun_prop : Continuous fun p : O => p.1.1.2).subtype_mk hbm)))
  let h : ℝ≥0 × (Circle × ℂ) ≃ₜ O :=
    { toFun := fun p => ⟨_, hmem p⟩
      invFun := d
      left_inv := fun p => by
        refine Prod.ext ?_ (Prod.ext (Circle.ext ?_) ?_)
        · show (‖(handleCollar p).1.1‖⁻¹ - 1).toNNReal = _
          rw [norm_fst_handleCollar, inv_inv, add_sub_cancel_left, Real.toNNReal_coe]
        · show ‖(handleCollar p).1.1‖⁻¹ • (handleCollar p).1.1 = _
          rw [norm_fst_handleCollar, inv_inv, coe_handleCollar]
          exact smul_inv_smul₀ (zero_lt_one.trans_le (le_add_of_nonneg_right p.1.2)).ne' _
        · exact (Homeomorph.unitBall.symm_apply_eq).2 (Subtype.ext rfl)
      right_inv := fun p => by
        have hp : 0 < ‖p.1.1.1‖ := norm_pos_iff.2 p.2.1
        refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
        · show (1 + ((‖p.1.1.1‖⁻¹ - 1).toNNReal : ℝ))⁻¹ • (‖p.1.1.1‖⁻¹ • p.1.1.1) = _
          rw [Real.coe_toNNReal _ (sub_nonneg.2 ((one_le_inv₀ hp).2 (norm_fst_handle p.1))),
            add_sub_cancel, inv_inv, smul_inv_smul₀ hp.ne']
        · show (Homeomorph.unitBall (Homeomorph.unitBall.symm ⟨_, hbm p⟩) : ℂ) = _
          rw [Homeomorph.apply_symm_apply]
      continuous_toFun := handleCollar.continuous.subtype_mk _
      continuous_invFun := hd }
  exact hO.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding

variable {L : Link (𝓡 3) Sphere₃ 1}

/-- The open unit part of a tube, as a copy of `S¹ × ℂ`. -/
def tubeInDisc (T : Tube L) : C(Circle × ℂ, Sphere₃) :=
  T.circleTubeMap.comp ⟨fun q => (q.1, (Homeomorph.unitBall q.2 : ℂ)), by fun_prop⟩

/-- A tube read on the open unit disc is an open embedding. -/
theorem isOpenEmbedding_tubeInDisc (T : Tube L) : IsOpenEmbedding (tubeInDisc T) :=
  T.isOpenEmbedding_circleTubeMap.comp
    (IsOpenEmbedding.id.prodMap
      (isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding))

/-- An interior point of the core is a flat point of it. -/
theorem hasFlatChartAt_core {p : Handle} (hp : p.1.2 = 0) (h1 : ‖p.1.1‖ < 1) :
    HasFlatChartAt 4 2 {p : Handle | p.1.2 = 0} p := by
  let ι : ball (0 : ℂ × ℂ) 1 → Handle := Set.inclusion ball_subset_closedBall
  have hι : IsOpenEmbedding ι :=
    IsOpenEmbedding.inclusion ball_subset_closedBall (isOpen_ball.preimage continuous_subtype_val)
  have hpb : p.1 ∈ ball (0 : ℂ × ℂ) 1 := by
    rw [mem_ball_zero_iff, Prod.norm_def, hp, norm_zero]
    exact max_lt h1 one_pos
  refine HasFlatChartAt.of_isOpenEmbedding hι (x := ⟨p.1, hpb⟩) ?_
  let e : ℂ × ℂ ≃ₜ EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun q => WithLp.toLp 2 ![q.1.re, q.1.im, q.2.re, q.2.im]
      invFun := fun v => (⟨v 0, v 1⟩, ⟨v 2, v 3⟩)
      left_inv := fun q => rfl
      right_inv := fun v => PiLp.ext fun i => by fin_cases i <;> rfl
      continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i
        · exact Complex.continuous_re.comp continuous_fst
        · exact Complex.continuous_im.comp continuous_fst
        · exact Complex.continuous_re.comp continuous_snd
        · exact Complex.continuous_im.comp continuous_snd)
      continuous_invFun :=
        (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
          Continuous fun v : EuclideanSpace ℝ (Fin 4) => (v 0, v 1))).prodMk
          (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
            Continuous fun v : EuclideanSpace ℝ (Fin 4) => (v 2, v 3))) }
  have : Nonempty (ball (0 : ℂ × ℂ) 1) := ⟨⟨p.1, hpb⟩⟩
  set Φ := (isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : ball (0 : ℂ × ℂ) 1 → ℂ × ℂ)).transHomeomorph e
  refine ⟨Φ, by simp [Φ], image_source_inter_eq_of_mem_iff _ _ _ fun x _ => ?_⟩
  show x.1.2 = 0 ↔ e x.1 ∈ coordPlane 4 2
  rw [Complex.ext_iff]
  constructor
  · rintro ⟨h2, h3⟩ i hi
    fin_cases i <;> simp at hi <;> first | exact h2 | exact h3
  · exact fun h => ⟨h 2 le_rfl, h 3 (by decide)⟩

variable {T : Tube L} {W : Type} [TopologicalSpace W] [CompactSpace W]
  {i : C(T.ZeroSurgerySpace, W)} {z : C(Circle × ℂ, T.ZeroSurgerySpace)}

/-- **The core disc in the capped manifold**: closed, flat off the boundary, with the trace the
knot, and a product in a collar that continues the tube. -/
theorem exists_coreDisc_collar (hW : IsTopologicalManifold 4 W) (hi : IsEmbedding i)
    (hib : range i = boundary 4 W) (hz : IsEmbedding z) (e : C(Sphere₃, Glued (i ∘ z) handleTorus))
    (heb : range e = boundary 4 (Glued (i ∘ z) handleTorus))
    (hext : ∀ x : T.exterior, e x = inlMap _ _ (i (T.toSurgery x)))
    (htube : ∀ q, ‖q.2‖ ≤ 1 → e (T.circleTubeMap q) = inrMap _ _ (capPoint q)) :
    let D : Set (Glued (i ∘ z) handleTorus) := inrMap _ _ '' {p | p.1.2 = 0}
    let Ψ := inrMap (i ∘ z) handleTorus ∘ handleCollar
    IsClosed D ∧ (∀ x ∈ D, x ∉ range e → HasFlatChartAt 4 2 D x) ∧
      (∀ x, e x ∈ D ↔ ∃ u, T.circleTubeMap (u, 0) = x) ∧
      IsOpenEmbedding Ψ ∧ (∀ q, Ψ (0, q) = e (tubeInDisc T q)) ∧
      (∀ p, Ψ p ∈ range e → p.1 = 0) ∧ ∀ p, Ψ p ∈ D ↔ p.2.2 = 0 := by
  intro D Ψ
  have hj : IsEmbedding (i ∘ z) := hi.comp hz
  have hs : range (i ∘ z) ⊆ boundary 4 W := (range_comp_subset_range _ _).trans hib.subset
  have hH := isTopologicalManifold_handle
  have := hW.t2Space
  have hrc := isClosedEmbedding_inrMap hW hj hH isEmbedding_handleTorus
  set r := inrMap (i ∘ z) handleTorus
  -- the part of the handle off the seam
  have hseam : ∀ p : Handle, ‖p.1.2‖ ≠ 1 → ∀ w, inlMap _ _ w ≠ r p := by
    intro p hp w he
    obtain ⟨q, hq, -, rfl⟩ :=
      (inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective).1 he
    rw [handleTorus_of_norm_le hq, Circle.norm_coe] at hp
    exact hp rfl
  have hnseam : ∀ p : Handle, ‖p.1.2‖ ≠ 1 → p ∈ (range (seam handleTorus))ᶜ := by
    rintro p hp ⟨q, rfl⟩
    rw [seam, handleTorus_of_norm_le (mem_closedBall_zero_iff.1 q.2.2), Circle.norm_coe] at hp
    exact hp rfl
  have hout := GluedSpace.isOpenEmbedding_inr_compl (isClosedEmbedding_seam hj)
    (isClosedEmbedding_seam isEmbedding_handleTorus)
  have hface : ∀ p : Handle, ‖p.1.2‖ ≠ 1 → (r p ∈ range e ↔ ‖p.1.1‖ = 1) := by
    intro p hp
    rw [heb, boundary_glued hW hj hs hH isEmbedding_handleTorus range_handleTorus_subset,
      boundary_handle_diff]
    refine ⟨?_, fun h => Or.inr ⟨p, h, rfl⟩⟩
    rintro (⟨w, -, he⟩ | ⟨p', hp', he⟩)
    · exact absurd he (hseam p hp w)
    · exact hrc.injective he ▸ hp'
  refine ⟨hrc.isClosedMap _ (isClosed_eq (by fun_prop) continuous_const), ?_, fun x => ?_, ?_,
    fun q => ?_, fun p hp => ?_, fun p => ?_⟩
  · rintro _ ⟨p, hp : p.1.2 = 0, rfl⟩ hnb
    have hp1 : ‖p.1.2‖ ≠ 1 := by simp [hp]
    have h1 : ‖p.1.1‖ < 1 :=
      lt_of_le_of_ne (norm_fst_handle p) fun h => hnb ((hface p hp1).2 h)
    refine HasFlatChartAt.of_isOpenEmbedding hout (x := ⟨p, hnseam p hp1⟩) ?_
    refine HasFlatChartAt.of_isOpenEmbedding
      (f := fun q : {q : Handle // q ∈ (range (seam handleTorus))ᶜ} => q) IsOpenEmbedding.id ?_
    have hop := (isClosedEmbedding_seam isEmbedding_handleTorus).isClosed_range.isOpen_compl
    have hpre : Subtype.val ⁻¹' {p : Handle | p.1.2 = 0} =
        (range (seam handleTorus))ᶜ.domRestrict r ⁻¹' D := by
      ext q
      refine ⟨fun h => ⟨q.1, h, rfl⟩, fun ⟨q', hq', he⟩ => ?_⟩
      obtain rfl := hrc.injective he
      exact hq'
    show HasFlatChartAt 4 2 ((range (seam handleTorus))ᶜ.domRestrict r ⁻¹' D) _
    rw [← hpre]
    refine HasFlatChartAt.of_image_of_isOpenEmbedding hop.isOpenEmbedding_subtypeVal ?_
    refine (hasFlatChartAt_core hp h1).of_inter_eq hop (hnseam p hp1) ?_
    rw [Subtype.image_preimage_coe, inter_comm (range (seam handleTorus))ᶜ, inter_assoc,
      inter_self]
  · constructor
    · intro hx
      by_cases h : x ∈ T.exterior
      · obtain ⟨p, hp : p.1.2 = 0, he⟩ := hx
        rw [hext ⟨x, h⟩] at he
        exact absurd he.symm (hseam p (by simp [hp]) _)
      · rw [Tube.exterior, mem_compl_iff, not_not] at h
        obtain ⟨i', ⟨t, v⟩, hv, rfl⟩ := mem_iUnion.1 h
        obtain rfl : i' = 0 := Subsingleton.elim _ _
        have hv' : ‖((Circle.exp t, v) : Circle × ℂ).2‖ ≤ 1 := (mem_ball_zero_iff.1 hv.2).le
        rw [← T.circleTubeMap_exp, htube _ hv'] at hx
        obtain ⟨p, hp : p.1.2 = 0, he⟩ := hx
        rw [hrc.injective he, coe_capPoint hv'] at hp
        obtain rfl : v = 0 := hp
        exact ⟨Circle.exp t, T.circleTubeMap_exp t 0⟩
    · rintro ⟨u, rfl⟩
      rw [htube _ (by simp)]
      exact ⟨_, show (capPoint (u, 0)).1.2 = 0 by rw [coe_capPoint (by simp)], rfl⟩
  · have hH' : IsOpenEmbedding (fun p => (⟨handleCollar p,
        hnseam _ (norm_snd_handleCollar p).ne⟩ : ↥(range (seam handleTorus))ᶜ)) :=
      IsOpenEmbedding.of_comp _
        (isClosedEmbedding_seam
          isEmbedding_handleTorus).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
        isOpenEmbedding_handleCollar
    exact hout.comp hH'
  · rw [show tubeInDisc T q = T.circleTubeMap (q.1, (Homeomorph.unitBall q.2 : ℂ)) from rfl,
      htube _ (mem_ball_zero_iff.1 (Homeomorph.unitBall q.2).2).le]
    refine congrArg r (Subtype.ext ?_)
    rw [coe_capPoint (mem_ball_zero_iff.1 (Homeomorph.unitBall q.2).2).le, coe_handleCollar]
    simp
  · exact (handleCollar_mem_face_iff p).1 ((hface _ (norm_snd_handleCollar p).ne).1 hp)
  · refine ⟨?_, fun h => ⟨_, (snd_handleCollar_eq_zero_iff p).2 h, rfl⟩⟩
    rintro ⟨p', hp', he⟩
    exact (snd_handleCollar_eq_zero_iff p).1 (hrc.injective he ▸ hp')

end FarTopology.CG
