/-
Nearby model curves are nearly within a model curve.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.ModelNecks

/-!
# Model curves nearly within a model curve

At every parameter `w₀` the model curve has coordinates at its branches and marks, read in the
models and in the discs at the marks.  The map of model curves puts the curves of nearby
parameters nearly within it outside any small radius.

## Main definitions

* `CoverDiscs.IsModelCurve.branchCoord`, `CoverDiscs.IsModelCurve.modelCoord`.

## Main results

* `CoverDiscs.IsModelMove.mono`, `CoverDiscs.IsModelMove.necks`.
* `CoverDiscs.IsModelMove.isNearlyWithinBy`, `CoverDiscs.IsModelMove.modelMap_ofCore`.
* `CoverDiscs.IsModelCurve.eventually_isNearlyWithinBy`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C}

namespace IsModelCurve

variable {w₀ : Param F.crit C.nodes n} {hw₀ : ‖w₀‖ < 1 / 8} {D₀ : StableNodalCurve g n}
  {e₀ : F.Carrier w₀ hw₀ ≃ₜ D₀.carrier} {ι₀ : Fin D₀.nodes ≃ F.keptNode w₀}
  (hD₀ : F.IsModelCurve w₀ hw₀ D₀ e₀ ι₀)

/-- The coordinate at a branch of a model curve. -/
def branchCoord (_ : F.IsModelCurve w₀ hw₀ D₀ e₀ ι₀) (p : Fin D₀.nodes × Bool) :
    OpenPartialHomeomorph D₀.carrier ℂ :=
  ((F.piecePatch w₀ hw₀ (.inr ((ι₀ p.1).1, p.2))).trans e₀.toOpenPartialHomeomorph).symm

include hD₀

/-- The coordinates at the branches are centred there and contain the unit disc. -/
theorem branchCoord_spec (p : Fin D₀.nodes × Bool) :
    closedBall 0 1 ⊆ (hD₀.branchCoord p).target ∧
      (toNodalCurve D₀).branch p ∈ (hD₀.branchCoord p).source ∧
      hD₀.branchCoord p ((toNodalCurve D₀).branch p) = 0 := by
  obtain ⟨hbr, h0⟩ := hD₀.branch_eq p.1 p.2
  have hsrc : ((F.piecePatch w₀ hw₀ (.inr ((ι₀ p.1).1, p.2))).trans
      e₀.toOpenPartialHomeomorph).source = pieceDom w₀ (.inr ((ι₀ p.1).1, p.2)) := by
    simp [source_piecePatch]
  refine ⟨fun u hu => ?_, ?_⟩
  · rw [branchCoord, OpenPartialHomeomorph.symm_target, hsrc]
    refine ⟨Or.inl (ι₀ p.1).2, ?_⟩
    simp only [pieceRadius, (ι₀ p.1).2, zero_div, add_zero]
    rw [mem_closedBall_zero_iff] at hu
    linarith [norm_add_le u (w₀.2.1 (ι₀ p.1).1).1, (Param.norm_node_lt hw₀ (ι₀ p.1).1).1]
  · set π := (F.piecePatch w₀ hw₀ (.inr ((ι₀ p.1).1, p.2))).trans e₀.toOpenPartialHomeomorph
    have h0' : (0 : ℂ) ∈ π.source := by rw [hsrc]; exact h0
    have he : (toNodalCurve D₀).branch p = π 0 := hbr
    rw [he]
    exact ⟨π.map_source h0', π.left_inv h0'⟩

/-- Closed discs of radius at most `1` at different branches are disjoint. -/
theorem pairwise_disjoint_branchCoord {r : ℝ} (hr : r ≤ 1) :
    Pairwise (Disjoint on fun p => (hD₀.branchCoord p).symm '' closedBall 0 r) := by
  intro p q hpq
  rw [Function.onFun, disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, h⟩
  have hmem : ∀ (p : Fin D₀.nodes × Bool) {u : ℂ}, u ∈ closedBall 0 r →
      u ∈ pieceDom w₀ (.inr ((ι₀ p.1).1, p.2) : Cut F.crit C.nodes) := fun p u hu => by
    have := (hD₀.branchCoord_spec p).1 (closedBall_subset_closedBall hr hu)
    simpa [branchCoord, source_piecePatch] using this
  have h' := (F.piecePatch_inj w₀ hw₀ (hmem q hv) (hmem p hu) (e₀.injective h)).1
  simp only [Sum.inr.injEq, Prod.mk.injEq] at h'
  exact hpq (Prod.ext (ι₀.injective (Subtype.ext h'.1)) h'.2).symm

omit hD₀ in
/-- The coordinates of a model curve at its branches and, moved to the values at `w₀`, at its
marks. -/
def modelCoord (hD₀ : F.IsModelCurve w₀ hw₀ D₀ e₀ ι₀) :
    (Fin D₀.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph D₀.carrier ℂ :=
  Sum.elim hD₀.branchCoord fun i =>
    ((Homeomorph.addLeft (w₀.2.2 i)).toOpenPartialHomeomorph.trans
      ((F.coord (.inr i)).symm.trans
        ((F.corePatch w₀ hw₀).trans e₀.toOpenPartialHomeomorph))).symm

omit hD₀ in
/-- The inverse coordinate at a mark. -/
theorem modelCoord_inr_symm (hD₀ : F.IsModelCurve w₀ hw₀ D₀ e₀ ι₀) (i : Fin n) (u : ℂ) :
    (hD₀.modelCoord (.inr i)).symm u =
      e₀ (F.corePatch w₀ hw₀ ((F.coord (.inr i)).symm (w₀.2.2 i + u))) :=
  rfl

omit hD₀ in
/-- The closed unit disc at a mark lies in the core, off the collars. -/
theorem markCoord_mem (hw₀ : ‖w₀‖ < 1 / 8) (i : Fin n) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖w₀.2.2 i + u‖ ≤ 2 ∧ (F.coord (.inr i)).symm (w₀.2.2 i + u) ∈ F.core ∧
      ∀ s, (F.coord (.inr i)).symm (w₀.2.2 i + u) ∉ F.collar s := by
  have h : ‖w₀.2.2 i + u‖ ≤ 2 :=
    (norm_add_le _ _).trans (by linarith [Param.norm_mark_lt hw₀ i])
  refine ⟨h, (F.symm_mem_core_iff h).2 fun h' => absurd h' (by simp), ?_⟩
  rintro s ⟨z, hz, he⟩
  exact Sum.inl_ne_inr (F.eq_of_symm_eq (mem_ball_zero_iff.1 hz.1).le h he).1

/-- **The coordinates of a model curve form a coordinate system.** -/
theorem isCoordinateSystem_modelCoord :
    IsCoordinateSystem (Sum.elim (toNodalCurve D₀).branch D₀.mark) hD₀.modelCoord := by
  have := F.riemannSurface_carrier w₀ hw₀
  obtain ⟨hP, hK⟩ := F.mdifferentiableOn_patches w₀ hw₀
  have he : ∀ {π : OpenPartialHomeomorph ℂ D₀.carrier},
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) π π.source →
      π.symm ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D₀.carrier := fun {π} hπ =>
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
      (contMDiffOn_omega_of_mdifferentiableOn π.open_target
        (mdifferentiableOn_symm_of_holomorphic hπ))
      (contMDiffOn_omega_of_mdifferentiableOn π.open_source hπ)
  have htgt : ∀ i, closedBall 0 1 ⊆ (hD₀.modelCoord (.inr i)).target := fun i u hu => by
    obtain ⟨h₁, h₂, -⟩ := markCoord_mem hw₀ i (mem_closedBall_zero_iff.1 hu)
    simp only [modelCoord, Sum.elim_inr, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      OpenPartialHomeomorph.symm_source, source_corePatch, mem_inter_iff, mem_univ, true_and,
      mem_preimage, Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_addLeft]
    exact ⟨F.closedBall_subset _ (mem_closedBall_zero_iff.2 h₁), h₂, trivial⟩
  refine ⟨?_, ?_⟩
  · rintro (p | i)
    · obtain ⟨h₁, h₂, h₃⟩ := hD₀.branchCoord_spec p
      refine ⟨he ?_, h₂, h₃, h₁⟩
      refine hD₀.holomorphic.comp_mdifferentiableOn ((hP _).mono ?_)
      exact inter_subset_left
    · have h0 : (hD₀.modelCoord (.inr i)).symm 0 = D₀.mark i := by
        rw [modelCoord_inr_symm, add_zero, hD₀.mark_eq, (F.specialPoint_markPoint_eq w₀ hw₀).2]
      have hm := htgt i (mem_closedBall_self zero_le_one)
      refine ⟨he ?_, ?_, ?_, htgt i⟩
      · refine hD₀.holomorphic.comp_mdifferentiableOn (hK.comp (f := fun u : ℂ =>
          (F.coord (.inr i)).symm (w₀.2.2 i + u)) (((F.contMDiffOn_coord_symm (.inr i))
            |>.mdifferentiableOn (by simp)).comp (f := fun u : ℂ => w₀.2.2 i + u)
            (mdifferentiableOn_iff_differentiableOn.2
              ((differentiableOn_const _).add differentiableOn_id)) fun u hu => hu.2.1)
          fun u hu => hu.2.2.1)
      · rw [Sum.elim_inr, ← h0]
        exact (hD₀.modelCoord (.inr i)).map_target hm
      · rw [Sum.elim_inr, ← h0]
        exact (hD₀.modelCoord (.inr i)).right_inv hm
  · rintro (p | i) (q | j) hne
    · exact hD₀.pairwise_disjoint_branchCoord le_rfl fun e => hne (congrArg Sum.inl e)
    all_goals
      rw [Function.onFun, disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he'⟩
      rw [mem_closedBall_zero_iff] at hu hv
    · obtain ⟨-, h₂, h₃⟩ := markCoord_mem hw₀ j hv
      have hmem : u ∈ pieceDom w₀ (.inr ((ι₀ p.1).1, p.2) : Cut F.crit C.nodes) := by
        have := (hD₀.branchCoord_spec p).1 (mem_closedBall_zero_iff.2 hu)
        simpa [branchCoord, source_piecePatch] using this
      obtain ⟨s, hs, -, -⟩ := (F.corePatch_eq_piecePatch_iff w₀ hw₀ h₂ hmem).1 (e₀.injective he')
      exact h₃ s hs
    · obtain ⟨-, h₂, h₃⟩ := markCoord_mem hw₀ i hu
      have hmem : v ∈ pieceDom w₀ (.inr ((ι₀ q.1).1, q.2) : Cut F.crit C.nodes) := by
        have := (hD₀.branchCoord_spec q).1 (mem_closedBall_zero_iff.2 hv)
        simpa [branchCoord, source_piecePatch] using this
      obtain ⟨s, hs, -, -⟩ :=
        (F.corePatch_eq_piecePatch_iff w₀ hw₀ h₂ hmem).1 (e₀.injective he').symm
      exact h₃ s hs
    · obtain ⟨h₁, h₂, -⟩ := markCoord_mem hw₀ i hu
      obtain ⟨h₁', h₂', -⟩ := markCoord_mem hw₀ j hv
      have hsrc : ∀ {x}, x ∈ F.core → x ∈ (F.corePatch w₀ hw₀).source := fun {x} hx => by
        rwa [source_corePatch]
      exact hne (congrArg Sum.inr (Sum.inr_injective (F.eq_of_symm_eq h₁ h₁'
        ((F.corePatch w₀ hw₀).injOn (hsrc h₂') (hsrc h₂) (e₀.injective he')).symm).1))

end IsModelCurve

namespace IsModelMove

variable {w₀ w : Param F.crit C.nodes n} {r ε : ℝ} {G : Cut F.crit C.nodes → ℂ ≃ₜ ℂ}
  {Φ : C.carrier → C.carrier} (hM : F.IsModelMove w₀ w r ε G Φ)
include hM

/-- The maps fit at every larger radius. -/
theorem mono {r' : ℝ} (hle : r ≤ r') (hr' : r' ≤ 1 / 2) : F.IsModelMove w₀ w r' ε G Φ := by
  have hdom : ∀ p, modelDomain w₀ r' p ⊆ modelDomain w₀ r p :=
    fun p u hu => ⟨hu.1, fun hp => hle.trans (hu.2 hp)⟩
  have hr := hM.radius_pos
  refine { hM with
    radius_pos := hr.trans_le hle
    radius_le := hr'
    node_small := fun k ht => (hM.node_small k ht).trans_le (by nlinarith)
    piece_band := fun p u hu => hM.piece_band p u (hdom p hu)
    piece_mem := fun p u hu => hM.piece_mem p u (hdom p hu)
    piece_inj := fun p p' u hu u' hu' => hM.piece_inj p p' u (hdom p hu) u' (hdom p' hu')
    piece_cover := fun q y hy hy' => ?_ }
  rcases hM.piece_cover q y hy hy' with ⟨p, u, hu, hs, hf⟩ | ⟨k, b, ht, hq, h₁, h₂⟩
  · by_cases hu' : IsNodeAt w₀ p → r' ≤ ‖u‖
    · exact Or.inl ⟨p, u, ⟨hu.1, hu'⟩, hs, hf⟩
    · rw [Classical.not_imp, not_le] at hu'
      obtain ⟨⟨k, b, rfl, ht⟩, hlt⟩ := hu'
      have hru := hu.2 ⟨k, b, rfl, ht⟩
      rw [hM.piece_id _ ⟨k, b, rfl, ht⟩ u (hlt.le.trans hr')] at hf
      subst hf
      refine Or.inr ⟨k, _, ht, hs.symm.trans rfl, ?_⟩
      have hsmall := hM.node_small k ht
      simp only [modelFlip]
      by_cases hfl : b = true ∧ (w.2.1 k).2 ≠ 0
      · rw [if_pos hfl, norm_div]
        have hupos : 0 < ‖u‖ := hr.trans_le hru
        refine ⟨(div_lt_iff₀ hupos).2 (by nlinarith), Or.inr ?_⟩
        rw [mul_div_assoc', lt_div_iff₀ hupos, mul_comm r']
        exact mul_lt_mul_of_pos_left hlt (norm_pos_iff.2 hfl.2)
      · rw [if_neg hfl]
        exact ⟨hlt, Or.inr (hsmall.trans_le (by nlinarith))⟩
  · exact Or.inr ⟨k, b, ht, hq, h₁.trans_le hle,
      h₂.imp_right fun h => h.trans_le (by nlinarith [norm_nonneg y])⟩

variable {hw₀ : ‖w₀‖ < 1 / 8} {D₀ : StableNodalCurve g n}
  {e₀ : F.Carrier w₀ hw₀ ≃ₜ D₀.carrier} {ι₀ : Fin D₀.nodes ≃ F.keptNode w₀}
  (hD₀ : F.IsModelCurve w₀ hw₀ D₀ e₀ ι₀) {hw : ‖w‖ < 1 / 8} {D : StableNodalCurve g n}
  {e : F.Carrier w hw ≃ₜ D.carrier} {ι : Fin D.nodes ≃ F.keptNode w}
  (hD : F.IsModelCurve w hw D e ι)
include hD₀ hD

/-- **The map between two model curves and its necks.** -/
theorem necks :
    let h : D₀.carrier → D.carrier := fun x => e (F.modelMap w₀ hw₀ w hw G Φ (e₀.symm x))
    let z := hD₀.branchCoord
    let neck := fun l : Fin D₀.nodes => e '' F.neckSet w hw r (ι₀ l).1
    (∀ x ∈ Moduli.core z r, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h x ∧ HasDilatationLE h {x} ε) ∧
      InjOn h (Moduli.core z r) ∧ Disjoint (h '' Moduli.core z r) D.branchSet ∧
      (∀ i, D₀.mark i ∈ Moduli.core z r ∧ h (D₀.mark i) = D.mark i) ∧
      (∀ l, IsNeck D (h '' rim (z (l, false)) r) (h '' rim (z (l, true)) r) (neck l) ∧
        neck l ∩ h '' Moduli.core z r = h '' rim (z (l, false)) r ∪ h '' rim (z (l, true)) r) ∧
      Pairwise (Disjoint on neck) ∧ h '' Moduli.core z r ∪ (⋃ l, neck l) = univ := by
  intro h z neck
  have hr := hM.radius_pos
  have hr' := hM.radius_le
  have := F.riemannSurface_carrier w₀ hw₀
  have := F.riemannSurface_carrier w hw
  have hsym : ∀ p u, (z p).symm u =
      e₀ (F.piecePatch w₀ hw₀ (.inr ((ι₀ p.1).1, p.2)) u) := fun _ _ => rfl
  have hnode : ∀ l, (w₀.2.1 (ι₀ l).1).2 = 0 := fun l => (ι₀ l).2
  have hcore : ∀ x, x ∈ Moduli.core z r ↔ e₀.symm x ∈ F.movedSet w₀ hw₀ r := by
    intro x
    constructor
    · rintro hx q ⟨k, b, rfl, ht⟩ ⟨u, hu, he⟩
      obtain ⟨l, hl⟩ := ι₀.surjective ⟨k, ht⟩
      refine hx (l, b) ⟨u, hu, ?_⟩
      rw [hsym]
      simp only [hl, he, e₀.apply_symm_apply]
    · rintro hx p ⟨u, hu, rfl⟩
      rw [hsym, e₀.symm_apply_apply] at hx
      exact hx _ ⟨_, _, rfl, hnode p.1⟩ ⟨u, hu, rfl⟩
  have hsmooth : ∀ x ∈ Moduli.core z r, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h x ∧
      HasDilatationLE h {x} ε := by
    intro x hx
    obtain ⟨hs, hdil⟩ := hM.contMDiffAt_hasDilatationLE ((hcore x).1 hx)
    have := contMDiffAt_hasDilatationLE_of_coordinates (π := e₀.toOpenPartialHomeomorph)
      (π' := e.toOpenPartialHomeomorph) hD₀.holomorphic.mdifferentiableOn
      hD.holomorphic.mdifferentiableOn (A := F.modelMap w₀ hw₀ w hw G Φ) (h := h)
      (x := e₀.symm x) (mem_univ _) (mem_univ _)
      hs (Eventually.of_forall fun y => by
        simp only [comp_apply, h, Homeomorph.toOpenPartialHomeomorph_apply, e₀.symm_apply_apply])
      hdil
    simpa using this
  have hrim : ∀ l b, h '' rim (z (l, b)) r =
      (fun u => e (F.piecePatch w hw (pieceSource w (.inr ((ι₀ l).1, b)))
        (modelFlip w (.inr ((ι₀ l).1, b)) u))) '' sphere 0 r := by
    intro l b
    rw [rim, ← image_comp]
    refine image_congr fun u hu => ?_
    simp only [comp_apply, h, hsym, e₀.symm_apply_apply]
    exact congrArg e (hM.modelMap_rim (hnode l) b (mem_sphere_zero_iff_norm.1 hu)).2
  have hrimcore : ∀ p, ∀ u ∈ sphere (0 : ℂ) r, (z p).symm u ∈ Moduli.core z r := fun p u hu => by
    rw [hcore, hsym, e₀.symm_apply_apply]
    exact hM.mem_movedSet.1 _ _
      (hM.modelMap_rim (hnode p.1) p.2 (mem_sphere_zero_iff_norm.1 hu)).1
  refine ⟨hsmooth, ?_, ?_, fun i => ?_, fun l => ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx y hy he
    exact e₀.symm.injective (hM.injOn_modelMap ((hcore x).1 hx) ((hcore y).1 hy) (e.injective he))
  · rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hb
    simp only [h] at hb
    rcases hM.exists_of_mem_movedSet ((hcore x).1 hx) with ⟨p, u, hu, hxu⟩ | ⟨x', hx', hs, hxu⟩
    · rw [← hxu, hM.modelMap_piece hu.1] at hb
      obtain ⟨h0, k, b, hk, ht⟩ := hD.of_mem_branchSet (hM.piece_mem p u hu) hb
      rcases p with j | ⟨l, b'⟩
      · simp [pieceSource] at hk
      obtain ⟨rfl, -⟩ : l = k ∧ _ := by simpa [pieceSource] using hk
      have := (hM.flip_ne_zero hu).2 ⟨l, b', rfl, hM.smoothed l ht⟩
      simp only [modelFlip, ne_eq, ht, not_true, and_false, if_false] at h0
      rw [h0, norm_zero] at this
      exact this.not_gt hr
    · rw [← hxu, hM.modelMap_core hx' fun s hh => absurd hh (hs s),
        ← toNodalCurve_branchSet] at hb
      obtain ⟨⟨l, b⟩, hl⟩ := hb
      obtain ⟨h₁, h₂⟩ := hD.branch_eq l b
      exact hM.movePiece_ne hx' hs h₂ (e.injective (h₁.symm.trans hl)).symm
  · have hm := Param.norm_mark_lt hw₀ i
    have hdisc : (F.coord (.inr i)).symm (w₀.2.2 i) ∈ F.markDisc i :=
      ⟨_, mem_closedBall_zero_iff.2 (hm.le.trans (by norm_num)), rfl⟩
    obtain ⟨hsub, hdis⟩ := F.markDisc_subset i
    have he : D₀.mark i = e₀ (F.corePatch w₀ hw₀ ((F.coord (.inr i)).symm (w₀.2.2 i))) := by
      rw [hD₀.mark_eq, (F.specialPoint_markPoint_eq w₀ hw₀).2]
    refine ⟨?_, ?_⟩
    · rw [hcore, he, e₀.symm_apply_apply]
      exact hM.mem_movedSet.2 _ (hsub hdisc)
    · simp only [h, he, e₀.symm_apply_apply]
      rw [hM.modelMap_core (hsub hdisc)
        fun s hs => absurd hs (disjoint_left.1 (hdis s) hdisc), hM.core_mark, hD.mark_eq,
        (F.specialPoint_markPoint_eq w hw).2]
  · rw [hrim, hrim]
    exact hD.isNeck_neckSet hr hr' (hM.node_small _ (hnode l))
  · refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨⟨y, hy, rfl⟩, x, hx, he⟩
      obtain ⟨b, u, hu, hxu⟩ := hM.neckSet_inter ((hcore x).1 hx) (hnode l)
        (by rwa [e.injective he])
      have hmem : e y ∈ h '' rim (z (l, b)) r := by
        refine ⟨x, ⟨u, mem_sphere_zero_iff_norm.2 hu, ?_⟩, he⟩
        rw [hsym, hxu, e₀.apply_symm_apply]
      cases b
      exacts [Or.inl hmem, Or.inr hmem]
    all_goals
      rintro _ ⟨x, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨⟨_, ?_, rfl⟩, _, hrimcore _ u hu, rfl⟩
      simp only [hsym, e₀.symm_apply_apply]
      rw [(hM.modelMap_rim (hnode l) _ (mem_sphere_zero_iff_norm.1 hu)).2]
      exact hM.rim_mem_neckSet (hnode l) _ (mem_sphere_zero_iff_norm.1 hu)
  · intro l l' hl
    exact (disjoint_image_iff e.injective).2
      (disjoint_neckSet w hw r fun he => hl (ι₀.injective (Subtype.ext he)))
  · refine eq_univ_of_forall fun y => ?_
    rcases hM.exists_eq_modelMap (e.symm y) with ⟨x, hx, he⟩ | ⟨k, b, v, ht, hv, he, h₁, h₂⟩
    · refine Or.inl ⟨e₀ x, (hcore _).2 (by rwa [e₀.symm_apply_apply]), ?_⟩
      simp only [h, e₀.symm_apply_apply, he, e.apply_symm_apply]
    · obtain ⟨l, hl⟩ := ι₀.surjective ⟨k, ht⟩
      refine Or.inr (mem_iUnion.2 ⟨l, e.symm y, ?_, e.apply_symm_apply y⟩)
      simp only [hl]
      exact ⟨b, v, hv, h₁.le, h₂.elim (fun h0 => by rw [h0, norm_zero]; positivity) le_of_lt, he⟩

omit hD₀ hD in
/-- On the core, off the inner halves of the collars and the unit discs at the marks, the map is
the identity. -/
theorem modelMap_ofCore {x : C.carrier} (hx : x ∈ F.core)
    (hs : ∀ s, x ∈ F.collar s → 5 / 4 ≤ ‖F.coord (.inl s) x‖) (hm : ∀ i, x ∉ F.markDisc i) :
    F.modelMap w₀ hM.smallBase w hM.small G Φ (F.ofCore w₀ hM.smallBase ⟨x, hx⟩) =
      F.ofCore w hM.small ⟨x, hx⟩ := by
  rw [← F.corePatch_apply w₀ hM.smallBase hx, hM.modelMap_core hx hs,
    (hM.core_fixed x).resolve_right fun ⟨i, hi, _⟩ => hm i hi, F.corePatch_apply w hM.small hx]

/-- **Nearby model curves are nearly within a model curve**, outside every radius larger than
that of the maps, by one map. -/
theorem isNearlyWithinBy {r' : ℝ} (hlt : r < r') (hr' : r' ≤ 1 / 2) :
    IsNearlyWithinBy hD₀.modelCoord r' ε D
      fun x => e (F.modelMap w₀ hw₀ w hw G Φ (e₀.symm x)) := by
  set h : D₀.carrier → D.carrier := fun x => e (F.modelMap w₀ hw₀ w hw G Φ (e₀.symm x))
  set z := hD₀.modelCoord
  set zb := hD₀.branchCoord
  have := D₀.compactSpace
  have hr0 : 0 < r' := hM.radius_pos.trans hlt
  obtain ⟨hs₀, hinj₀, -⟩ := hM.necks hD₀ hD
  obtain ⟨hs, hinj, hbranch, hmark, hneck, hneckd, hcover⟩ :=
    (hM.mono hlt.le hr').necks hD₀ hD
  obtain ⟨hz, hdisj⟩ := hD₀.isCoordinateSystem_modelCoord
  have huniq : ∀ s t u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → (z s).symm u = (z t).symm v → s = t ∧ u = v := by
    intro s t u v hu hv he
    obtain rfl : s = t := by
      by_contra hne
      exact disjoint_left.1 (hdisj hne) ⟨u, mem_closedBall_zero_iff.2 hu, rfl⟩
        ⟨v, mem_closedBall_zero_iff.2 hv, he.symm⟩
    exact ⟨rfl, (z s).symm.injOn ((hz s).2.2.2 (mem_closedBall_zero_iff.2 hu))
      ((hz s).2.2.2 (mem_closedBall_zero_iff.2 hv)) he⟩
  have hr1 : ∀ {u : ℂ}, ‖u‖ ≤ r' → ‖u‖ ≤ 1 := fun hu => hu.trans (hr'.trans (by norm_num))
  have hnot : ∀ s t u, ‖u‖ ≤ 1 → (t = s → r' ≤ ‖u‖) →
      (z s).symm u ∉ (z t).symm '' ball 0 r' := by
    rintro s t u hu hge ⟨v, hv, he⟩
    rw [mem_ball_zero_iff] at hv
    obtain ⟨rfl, rfl⟩ := huniq t s v u (hr1 hv.le) hu he
    exact (hge rfl).not_gt hv
  have hsub : Moduli.core z r' ⊆ Moduli.core zb r' := fun x hx p => hx (.inl p)
  have hdisc : ∀ i u, ‖u‖ ≤ r' → (z (.inr i)).symm u ∈ Moduli.core zb r' := fun i u hu p =>
    hnot (.inr i) (.inl p) u (hr1 hu) fun e' => absurd e' Sum.inl_ne_inr
  have hrimc : ∀ s u, ‖u‖ = r' → (z s).symm u ∈ Moduli.core z r' := fun s u hu t =>
    hnot s t u (hr1 hu.le) fun _ => hu.ge
  have hz0 : ∀ i, (z (.inr i)).symm 0 = D₀.mark i := fun i => by
    have h0 := (z (.inr i)).left_inv (hz (.inr i)).2.1
    rwa [(hz (.inr i)).2.2.1] at h0
  have hmark₀ : ∀ i x, x ∈ Moduli.core zb r' → h x = D.mark i → x = D₀.mark i := fun i x hx he =>
    hinj hx (hmark i).1 (he.trans (hmark i).2.symm)
  let cap : Fin n → Set D.carrier := fun i => h '' ((z (.inr i)).symm '' closedBall 0 r')
  have hU : IsOpen (⋃ p, (zb p).symm '' closedBall 0 r)ᶜ :=
    (isClosed_iUnion_of_finite fun p => ((isCompact_closedBall _ _).image_of_continuousOn
      ((zb p).continuousOn_symm.mono ((closedBall_subset_closedBall
        (hM.radius_le.trans (by norm_num))).trans (hD₀.branchCoord_spec p).1))).isClosed
          ).isOpen_compl
  have hUc : (⋃ p, (zb p).symm '' closedBall 0 r)ᶜ ⊆ Moduli.core zb r :=
    fun x hx p hp => hx (mem_iUnion.2 ⟨p, image_mono ball_subset_closedBall hp⟩)
  refine ⟨_, fun l => e '' F.neckSet w hw r' (ι₀ l).1, cap, hU, fun x hx hx' => ?_,
    fun x hx => (hs₀ x (hUc hx)).1.contMDiffWithinAt, hinj₀.mono hUc,
    fun x hx => (hs x (hsub hx)).2 x rfl, ?_, fun l => ⟨(hneck l).1, ?_⟩, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨p, u, hu, rfl⟩ := mem_iUnion.1 hx'
    exact hx (.inl p) ⟨u, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hu).trans_lt hlt), rfl⟩
  · rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ (hb | ⟨i, hi⟩)
    · exact disjoint_left.1 hbranch ⟨x, hsub hx, rfl⟩ hb
    · obtain rfl := hmark₀ i x (hsub hx) hi.symm
      exact hx (.inr i) ⟨0, mem_ball_self hr0, hz0 i⟩
  · refine Subset.antisymm (fun y hy => ?_) ?_
    · exact (hneck l).2.subset ⟨hy.1, image_mono hsub hy.2⟩
    · refine fun y hy => ⟨((hneck l).2.symm.subset hy).1, ?_⟩
      rcases hy with ⟨_, ⟨u, hu, rfl⟩, rfl⟩ | ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exacts [⟨_, hrimc (.inl (l, false)) u (mem_sphere_zero_iff_norm.1 hu), rfl⟩,
        ⟨_, hrimc (.inl (l, true)) u (mem_sphere_zero_iff_norm.1 hu), rfl⟩]
  · have hsc : ∀ v : closedBall (0 : ℂ) 1, ‖(r' : ℂ) * v‖ ≤ r' := fun v => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact mul_le_of_le_one_right hr0.le (mem_closedBall_zero_iff.1 v.2)
    have hsurj : ∀ v : ℂ, ‖v‖ ≤ r' → ∃ u : closedBall (0 : ℂ) 1, (r' : ℂ) * u = v ∧
        ‖(u : ℂ)‖ = ‖v‖ / r' := fun v hv => by
      have e₁ : ‖v / (r' : ℂ)‖ = ‖v‖ / r' := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact ⟨⟨v / r', mem_closedBall_zero_iff.2 (e₁ ▸ (div_le_one hr0).2 hv)⟩,
        mul_div_cancel₀ v (Complex.ofReal_ne_zero.2 hr0.ne'), e₁⟩
    have hc : ContinuousOn h (Moduli.core zb r') := fun x hx =>
      (hs x hx).1.continuousAt.continuousWithinAt
    refine ⟨⟨fun v => h ((z (.inr i)).symm ((r' : ℂ) * v)), hc.comp_continuous
      ((z (.inr i)).continuousOn_symm.comp_continuous
        (continuous_const.mul continuous_subtype_val)
        fun v => (hz (.inr i)).2.2.2 (mem_closedBall_zero_iff.2 (hr1 (hsc v))))
      fun v => hdisc i _ (hsc v)⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro v v' he
      have h' := (huniq _ _ _ _ (hr1 (hsc v)) (hr1 (hsc v'))
        (hinj (hdisc i _ (hsc v)) (hdisc i _ (hsc v')) he)).2
      exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr0.ne') h')
    · ext y
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨_, ⟨_, mem_closedBall_zero_iff.2 (hsc v), rfl⟩, rfl⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        obtain ⟨u, hu, -⟩ := hsurj v (mem_closedBall_zero_iff.1 hv)
        exact ⟨u, by rw [← hu]; rfl⟩
    · ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        refine ⟨_, ⟨_, mem_sphere_zero_iff_norm.2 ?_, rfl⟩, rfl⟩
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, (hv : ‖(v : ℂ)‖ = 1),
          mul_one]
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hv
        obtain ⟨u, hu, hu'⟩ := hsurj v hv.le
        exact ⟨u, by rw [hv, div_self hr0.ne'] at hu'; exact hu', by rw [← hu]; rfl⟩
    · simp only [ContinuousMap.coe_mk, mul_zero, hz0]
      exact (hmark i).2
    · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨?_, Or.inr (mem_range_self i)⟩)
      · rintro _ ⟨⟨_, ⟨u, hu, rfl⟩, rfl⟩, hb | ⟨j, hj⟩⟩
        · exact absurd hb (disjoint_left.1 hbranch
            ⟨_, hdisc i u (mem_closedBall_zero_iff.1 hu), rfl⟩)
        · have hx := hmark₀ j _ (hdisc i u (mem_closedBall_zero_iff.1 hu)) hj.symm
          rw [← hz0 j] at hx
          obtain ⟨hij, -⟩ := huniq _ _ _ _ (hr1 (mem_closedBall_zero_iff.1 hu)) (by simp) hx
          rw [← hj, Sum.inr_injective hij]
          rfl
      · exact ⟨_, ⟨0, mem_closedBall_self hr0.le, rfl⟩, by rw [hz0]; exact (hmark i).2⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨_, ⟨u, hu, rfl⟩, rfl⟩, x, hx, he⟩
      rw [mem_closedBall_zero_iff] at hu
      have hxu := hinj (hsub hx) (hdisc i u hu) he
      have hu' : ¬‖u‖ < r' := fun h' =>
        hx (.inr i) ⟨u, mem_ball_zero_iff.2 h', hxu.symm⟩
      exact ⟨_, ⟨u, mem_sphere_zero_iff_norm.2 (le_antisymm hu (not_lt.1 hu')), rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨⟨_, ⟨u, sphere_subset_closedBall hu, rfl⟩, rfl⟩,
        ⟨_, hrimc (.inr i) u (mem_sphere_zero_iff_norm.1 hu), rfl⟩⟩
  · have hkey : ∀ l i, Disjoint (e '' F.neckSet w hw r' (ι₀ l).1) (cap i) := by
      intro l i
      rw [disjoint_left]
      rintro y hy ⟨x, ⟨u, hu, hxu⟩, rfl⟩
      rw [mem_closedBall_zero_iff] at hu
      subst hxu
      rcases (hneck l).2.subset ⟨hy, ⟨_, hdisc i u hu, rfl⟩⟩ with
          ⟨x', ⟨v, hv, rfl⟩, he⟩ | ⟨x', ⟨v, hv, rfl⟩, he⟩
      all_goals
        rw [mem_sphere_zero_iff_norm] at hv
        refine Sum.inl_ne_inr (huniq _ (.inr i) v u (hr1 hv.le) (hr1 hu)
          (hinj (hsub (hrimc (.inl _) v hv)) (hdisc i u hu) he)).1
    rintro (l | i) (l' | j) hne
    · exact hneckd fun e' => hne (congrArg Sum.inl e')
    · exact hkey l j
    · exact (hkey l' i).symm
    · simp only [Function.onFun, Sum.elim_inr, cap]
      rw [disjoint_left]
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ ⟨_, ⟨v, hv, rfl⟩, he⟩
      rw [mem_closedBall_zero_iff] at hu hv
      exact hne (congrArg Sum.inr (Sum.inr_injective (huniq _ _ _ _ (hr1 hv) (hr1 hu)
        (hinj (hdisc j v hv) (hdisc i u hu) he)).1.symm))
  · refine eq_univ_of_forall fun y => ?_
    rcases hcover.symm.subset (mem_univ y) with ⟨x, hx, rfl⟩ | hy
    · by_cases h' : ∃ i, x ∈ (z (.inr i)).symm '' ball 0 r'
      · obtain ⟨i, hi⟩ := h'
        exact Or.inr (mem_iUnion.2 ⟨i, x, image_mono ball_subset_closedBall hi, rfl⟩)
      · refine Or.inl (Or.inl ⟨x, ?_, rfl⟩)
        rintro (p | i)
        exacts [hx p, fun hi => h' ⟨i, hi⟩]
    · exact Or.inl (Or.inr hy)

end IsModelMove

/-- **For parameters near `w₀`** the model curves are nearly within that of `w₀` by maps that are
the identity on the core, off the inner halves of the collars and the unit discs at the marks. -/
theorem IsModelCurve.eventually_isNearlyWithinBy {w₀ : Param F.crit C.nodes n}
    {hw₀ : ‖w₀‖ < 1 / 8} {D₀ : StableNodalCurve g n} {e₀ : F.Carrier w₀ hw₀ ≃ₜ D₀.carrier}
    {ι₀ : Fin D₀.nodes ≃ F.keptNode w₀} (hD₀ : F.IsModelCurve w₀ hw₀ D₀ e₀ ι₀) {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 w₀, ∀ (hw : ‖w‖ < 1 / 8) (D : StableNodalCurve g n)
      (e : F.Carrier w hw ≃ₜ D.carrier) (ι : Fin D.nodes ≃ F.keptNode w),
      F.IsModelCurve w hw D e ι → ∃ h, IsNearlyWithinBy hD₀.modelCoord r ε D h ∧
        ∀ (x : C.carrier) (hx : x ∈ F.core),
          (∀ s, x ∈ F.collar s → 5 / 4 ≤ ‖F.coord (.inl s) x‖) → (∀ i, x ∉ F.markDisc i) →
            h (e₀ (F.ofCore w₀ hw₀ ⟨x, hx⟩)) = e (F.ofCore w hw ⟨x, hx⟩) := by
  filter_upwards [eventually_isModelMove hw₀ (half_pos hr) (by linarith) hε]
    with w ⟨G, Φ, hM⟩ hw D e ι hD
  refine ⟨_, hM.isNearlyWithinBy hD₀ hD (half_lt_self hr) hr', fun x hx hs hm => ?_⟩
  simp only [e₀.symm_apply_apply]
  exact congrArg e (hM.modelMap_ofCore hx hs hm)

end StableMappingClass.Moduli.CoverDiscs
