/-
The model curve inside the middle circles of the collars.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Points

/-!
# The inner parts of the models

Cutting a model curve along the circles of radius `5/4` in the collars leaves the outer core, a
compact subset of the core, and the inner parts of the models.  These are connected and disjoint
from the outer core, and the inner part of a model has the circle of each of its collars in its
closure.

## Main definitions

* `CoverDiscs.outerCore`, `CoverDiscs.inner`, `CoverDiscs.rimPoint`.

## Main results

* `CoverDiscs.isPreconnected_inner`, `CoverDiscs.ofCore_notMem_inner`,
  `CoverDiscs.rimPoint_mem_closure_inner_iff`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

namespace CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)

/-- What is left of `C` outside the open discs of radius `5/4` at the cuts. -/
def outerCore : Set C.carrier :=
  {x | ∀ s : Cut F.crit C.nodes, x ∉ (F.coord (.inl s)).symm '' ball 0 (5 / 4)}

/-- The outer core is compact. -/
theorem isCompact_outerCore : IsCompact F.outerCore := by
  have := C.compactSpace
  refine IsClosed.isCompact ?_
  simp only [outerCore, ofPred_forall]
  exact isClosed_iInter fun s => (F.isOpen_image_symm _ isOpen_ball
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))).isClosed_compl

/-- The outer core lies in the core. -/
theorem outerCore_subset_core : F.outerCore ⊆ F.core := by
  intro x hx hx'
  obtain ⟨s, z, hz, rfl⟩ := mem_iUnion.1 hx'
  exact hx s ⟨z, mem_ball_zero_iff.2
    ((mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num)), rfl⟩

/-- A point of a collar is in the outer core from radius `5/4` on. -/
theorem symm_mem_outerCore {s : Cut F.crit C.nodes} {z : ℂ} (h₁ : 5 / 4 ≤ ‖z‖) (h₂ : ‖z‖ ≤ 2) :
    (F.coord (.inl s)).symm z ∈ F.outerCore := by
  rintro s' ⟨z', hz', he⟩
  rw [mem_ball_zero_iff] at hz'
  obtain ⟨-, rfl⟩ := F.eq_of_symm_eq (hz'.le.trans (by norm_num)) h₂ he
  linarith

variable (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8)

/-- The part of a model inside radius `5/4`. -/
def inner (p : Cut F.crit C.nodes) : Set (F.Carrier w hw) :=
  F.ofPiece w hw ''
    {y | (y : ℂ) - F.shift p ∈ pieceDom w p ∧ pieceRadius w p ((y : ℂ) - F.shift p) < 5 / 4}

/-- Where radius `5/4` is reached in a collar. -/
def rimPoint (s : Cut F.crit C.nodes) : F.Carrier w hw :=
  F.ofCore w hw ⟨(F.coord (.inl s)).symm (5 / 4), F.collar_subset_core s
    (F.symm_mem_collar (by norm_num) (by norm_num))⟩

/-- The models are open in the glued surface, and the core too. -/
theorem isOpenMap_ofCore_ofPiece : IsOpenMap (F.ofCore w hw) ∧ IsOpenMap (F.ofPiece w hw) :=
  ⟨(F.isLocalDiffeomorph_ofCore_ofPiece w hw).1.isLocalHomeomorph.isOpenMap,
    (F.isLocalDiffeomorph_ofCore_ofPiece w hw).2.isLocalHomeomorph.isOpenMap⟩

/-- The distinguished point of a cut lies in the inner part of its model. -/
theorem specialPoint_mem_inner (s : Cut F.crit C.nodes) :
    F.specialPoint w hw s ∈ F.inner w hw (pieceSource w s) := by
  refine ⟨_, ⟨?_, ?_⟩, rfl⟩ <;> simp only [specialPiece, add_sub_cancel_left]
  exacts [(specialValue_mem hw s).1, (specialValue_mem hw s).2.trans (by norm_num)]

/-- An inner part misses the outer core. -/
theorem ofCore_notMem_inner {p : Cut F.crit C.nodes} {x : F.core}
    (hx : (x : C.carrier) ∈ F.outerCore) : F.ofCore w hw x ∉ F.inner w hw p := by
  rintro ⟨y, ⟨hy, hlt⟩, he⟩
  obtain ⟨⟨s, hs⟩, hgl⟩ := (F.ofCore_eq_ofPiece w hw).1 he.symm
  have hedge := F.gluingMap_mem_edge w hw hs
  rw [hgl] at hedge
  obtain rfl := piece_unique hw hedge.1 hy
  obtain ⟨-, h₁, h₂, h₄⟩ := F.mem_collar hs
  rw [← hgl, F.gluingMap_eq w hw hs, add_sub_cancel_left, pieceRadius_toPiece hw s h₁] at hlt
  exact hx s ⟨_, mem_ball_zero_iff.2 hlt, h₄⟩

/-- The radius `5/4` part of a model is a homothetic model, so it is connected. -/
theorem isPreconnected_inner (hw' : ‖w‖ < 1 / 32) (p : Cut F.crit C.nodes) :
    IsPreconnected (F.inner w hw p) := by
  set l : ℝ := 5 / 8
  obtain ⟨w', hw'def⟩ : ∃ w' : Param F.crit C.nodes n, w' = (fun j => w.1 j / (l : ℂ) ^ 2,
      fun k => ((w.2.1 k).1 / (l : ℂ), (w.2.1 k).2 / (l : ℂ) ^ 2), w.2.2) := ⟨_, rfl⟩
  have hl : (0 : ℝ) < l := by norm_num [l]
  have hl' : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  have hsmall : ‖w'‖ < 1 / 8 := by
    have hpow : ∀ z : ℂ, ‖z / (l : ℂ) ^ 2‖ = ‖z‖ * (64 / 25) := fun z => by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hl.le]
      norm_num [l]
      ring
    have h8 : ∀ z : ℂ, ‖z / (l : ℂ)‖ = ‖z‖ * (8 / 5) := fun z => by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hl.le]
      norm_num [l]
      ring
    rw [hw'def, Prod.norm_def, Prod.norm_def]
    refine max_lt ((pi_norm_lt_iff (by norm_num)).2 fun j => ?_)
      (max_lt ((pi_norm_lt_iff (by norm_num)).2 fun k => ?_)
        ((pi_norm_lt_iff (by norm_num)).2 fun i => ?_))
    · show ‖w.1 j / (l : ℂ) ^ 2‖ < 1 / 8
      rw [hpow]
      linarith [Param.norm_crit_lt hw' j]
    · show ‖((w.2.1 k).1 / (l : ℂ), (w.2.1 k).2 / (l : ℂ) ^ 2)‖ < 1 / 8
      rw [Prod.norm_def]
      obtain ⟨h₁, h₂⟩ := Param.norm_node_lt hw' k
      exact max_lt (by rw [h8]; linarith) (by rw [hpow]; linarith [norm_nonneg (w.2.1 k).2])
    · show ‖w.2.2 i‖ < 1 / 8
      linarith [Param.norm_mark_lt hw' i]
  have key : ∀ u, (l : ℂ) * u ∈ pieceRoom w p ↔ u ∈ pieceRoom w' p := by
    intro u
    rcases p with j | ⟨k, b⟩
    · simp [pieceRoom]
    · simp [pieceRoom, hw'def, hl']
  have hrad : ∀ u, pieceRadius w p ((l : ℂ) * u) = l * pieceRadius w' p u := by
    intro u
    rcases p with j | ⟨k, b⟩
    · simp only [pieceRadius, hw'def]
      rw [show ((l : ℂ) * u) ^ 2 + w.1 j = (l : ℂ) ^ 2 * (u ^ 2 + w.1 j / (l : ℂ) ^ 2) by
        field_simp, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hl.le,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hl.le]
    · simp only [pieceRadius, hw'def]
      rw [show (l : ℂ) * u + (w.2.1 k).2 / ((l : ℂ) * u) + (w.2.1 k).1 =
          (l : ℂ) * (u + (w.2.1 k).2 / (l : ℂ) ^ 2 / u + (w.2.1 k).1 / (l : ℂ)) by field_simp,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
  have himg : Subtype.val '' {y : F.pieces w | (y : ℂ) - F.shift p ∈ pieceDom w p ∧
      pieceRadius w p ((y : ℂ) - F.shift p) < 5 / 4} =
      (fun u => F.shift p + (l : ℂ) * u) '' pieceDom w' p := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy, hlt⟩, rfl⟩
      have hu : (l : ℂ) * (((y : ℂ) - F.shift p) / (l : ℂ)) = (y : ℂ) - F.shift p :=
        mul_div_cancel₀ _ hl'
      refine ⟨((y : ℂ) - F.shift p) / (l : ℂ), ⟨(key _).1 (hu.symm ▸ hy.1), ?_⟩, ?_⟩
      · have h := hrad (((y : ℂ) - F.shift p) / (l : ℂ))
        rw [hu] at h
        rw [h, show (5 / 4 : ℝ) = l * 2 by norm_num [l]] at hlt
        exact lt_of_mul_lt_mul_left hlt hl.le
      · show F.shift p + (l : ℂ) * _ = _
        rw [hu, add_sub_cancel]
    · rintro ⟨u, hu, rfl⟩
      have hlt : pieceRadius w p ((l : ℂ) * u) < 5 / 4 := by
        rw [hrad]
        norm_num [l]
        linarith [hu.2]
      have hmem : (l : ℂ) * u ∈ pieceDom w p := ⟨(key u).2 hu.1, hlt.trans (by norm_num)⟩
      exact ⟨⟨_, shift_add_mem hmem⟩, by simp [hmem, hlt], rfl⟩
  refine IsPreconnected.image ?_ _ (F.model w hw).continuous_inr.continuousOn
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
  exact (congrArg IsPreconnected himg).mpr
    ((isPreconnected_pieceDom hsmall p).image _ (by fun_prop))

/-- The closure of the inner part of a model holds the rim points of its collars, and no others. -/
theorem rimPoint_mem_closure_inner_iff (s : Cut F.crit C.nodes) (p : Cut F.crit C.nodes) :
    F.rimPoint w hw s ∈ closure (F.inner w hw p) ↔ p = pieceSource w s := by
  have := F.t2Space_carrier w hw
  constructor
  · intro h
    set K : Set (F.pieces w) := {y | (y : ℂ) - F.shift p ∈ pieceRoom w p ∧
      pieceRadius w p ((y : ℂ) - F.shift p) ≤ 3 / 2}
    have himg : Subtype.val '' K =
        (fun u => F.shift p + u) '' {u | u ∈ pieceRoom w p ∧ pieceRadius w p u ≤ 3 / 2} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, hy, add_sub_cancel _ _⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨_, shift_add_mem ⟨hu.1, hu.2.trans_lt (by norm_num)⟩⟩, by simpa [K] using hu, rfl⟩
    have hK : IsCompact K := Topology.IsInducing.subtypeVal.isCompact_iff.2
      ((congrArg IsCompact himg).mpr ((isCompact_pieceRoom_le hw p).image (by fun_prop)))
    have hsub : F.inner w hw p ⊆ F.ofPiece w hw '' K :=
      image_mono fun y hy => ⟨hy.1.1, hy.2.le.trans (by norm_num)⟩
    obtain ⟨y, hy, he⟩ := closure_minimal hsub
      (hK.image (F.model w hw).continuous_inr).isClosed h
    obtain ⟨⟨s', hs'⟩, hgl⟩ := (F.ofCore_eq_ofPiece w hw).1 he.symm
    have hedge := F.gluingMap_mem_edge w hw hs'
    rw [hgl] at hedge
    rw [← F.collar_unique hs' (F.symm_mem_collar (s := s) (by norm_num) (by norm_num))]
    exact piece_unique hw ⟨hy.1, hy.2.trans_lt (by norm_num)⟩ hedge.1
  · rintro rfl
    obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun k : ℕ => 5 / 4 - 1 / ((k : ℝ) + 5) := ⟨_, rfl⟩
    have ha' : ∀ k, 1 < a k ∧ a k < 5 / 4 := fun k => by
      have h5 : (1 : ℝ) / ((k : ℝ) + 5) ≤ 1 / 5 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have h0 : (0 : ℝ) < 1 / ((k : ℝ) + 5) := by positivity
      simp only [ha]
      constructor <;> linarith
    have hn : ∀ k, ‖(a k : ℂ)‖ = a k := fun k => by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [(ha' k).1])]
    let x : ℕ → F.core := fun k => ⟨(F.coord (.inl s)).symm (a k), F.collar_subset_core s
      (F.symm_mem_collar (by rw [hn]; exact (ha' k).1) (by rw [hn]; linarith [(ha' k).2]))⟩
    refine mem_closure_of_tendsto (f := fun k => F.ofCore w hw (x k)) (b := atTop) ?_
      (Eventually.of_forall fun k => ?_)
    · refine ((F.model w hw).continuous_inl.tendsto _).comp (tendsto_subtype_rng.2 ?_)
      have hlim : Tendsto (fun k => (a k : ℂ)) atTop (𝓝 (5 / 4)) := by
        have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 5)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 : Tendsto a atTop (𝓝 (5 / 4)) := by
          simpa [ha] using tendsto_const_nhds.sub h0
        simpa [comp_def] using (Complex.continuous_ofReal.tendsto _).comp h1
      exact ((F.coord (.inl s)).continuousAt_symm
        (F.closedBall_subset _ (mem_closedBall_zero_iff.2 (by norm_num)))).tendsto.comp hlim
    · have hs : ((x k : F.core) : C.carrier) ∈ F.collar s :=
        F.symm_mem_collar (by rw [hn]; exact (ha' k).1) (by rw [hn]; linarith [(ha' k).2])
      refine ⟨F.gluingMap w hw (x k), ⟨(F.gluingMap_mem_edge w hw hs).1, ?_⟩,
        ((F.ofCore_eq_ofPiece w hw).2 ⟨⟨s, hs⟩, rfl⟩).symm⟩
      have hk2 : ‖(a k : ℂ)‖ ≤ 2 := by rw [hn]; linarith [(ha' k).2]
      rw [F.gluingMap_eq w hw hs, add_sub_cancel_left, (F.coord_symm hk2).2,
        pieceRadius_toPiece hw s (by rw [hn]; exact (ha' k).1), hn]
      exact (ha' k).2

end CoverDiscs

end StableMappingClass.Moduli
