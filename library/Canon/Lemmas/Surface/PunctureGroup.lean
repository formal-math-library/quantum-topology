/-
The fundamental group of a closed surface with one point removed.
-/
import Canon.Lemmas.Surface.DiscComplementGroup

/-!
# The fundamental group of a punctured closed surface

Removing the centre of a disc or the open disc gives homotopy equivalent spaces.  So the
fundamental group of the standard surface of genus `g ≥ 1` minus a point is free on `2 g`
generators, and the kernel of its map to the fundamental group of the surface is the normal closure
of the surface relator.
-/

open Set Metric Topology unitInterval

noncomputable section

namespace Surface.PunctureGroup

variable {N : Type*} [TopologicalSpace N] [T2Space N] {D : EuclideanSpace ℝ (Fin 2) → N}

/-- The disc `D` shrunk by one half: its disc of radius `2` is the unit disc of `D`. -/
def halfDisc (D : EuclideanSpace ℝ (Fin 2) → N) (v : EuclideanSpace ℝ (Fin 2)) : N :=
  D ((2 : ℝ)⁻¹ • v)

omit [T2Space N] in
theorem isOpenEmbedding_halfDisc (hD : IsOpenEmbedding D) : IsOpenEmbedding (halfDisc D) :=
  hD.comp (Homeomorph.smulOfNeZero ((2 : ℝ)⁻¹) (by norm_num)).isOpenEmbedding

omit [T2Space N] [TopologicalSpace N] in
theorem halfDisc_image_ball : halfDisc D '' ball 0 2 = D '' ball 0 1 := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨_, ?_, rfl⟩
    rw [mem_ball_zero_iff, norm_smul] at *
    norm_num at *
    linarith
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(2 : ℝ) • v, ?_, by simp [halfDisc]⟩
    rw [mem_ball_zero_iff, norm_smul] at *
    norm_num at *
    linarith

/-- The push is continuous off the centre of the disc. -/
theorem continuousOn_discPush_compl_centre (hD : IsOpenEmbedding D) :
    ContinuousOn (fun q : ℝ × N => discPush D q.1 q.2) {q | q.2 ≠ D 0} := by
  have hinj := hD.injective
  have hinv : ContinuousOn (Function.invFun D) (range D) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : (range D).domRestrict (Function.invFun D) =
        fun x => hD.isEmbedding.toHomeomorph.symm x := by
      funext x
      obtain ⟨v, hv⟩ := x.2
      have hx : x = hD.isEmbedding.toHomeomorph v := Subtype.ext hv.symm
      rw [hx, Homeomorph.symm_apply_apply]
      exact Function.leftInverse_invFun hinj v
    rw [h]
    exact hD.isEmbedding.toHomeomorph.symm.continuous
  refine continuousOn_of_locally_continuousOn fun q hq => ?_
  by_cases hq' : q.2 ∈ range D
  · refine ⟨univ ×ˢ range D, isOpen_univ.prod hD.isOpen_range, ⟨mem_univ _, hq'⟩, ?_⟩
    have h2 : ContinuousOn (fun q : ℝ × N => D (radialPush q.1 (Function.invFun D q.2)))
        ({q | q.2 ≠ D 0} ∩ univ ×ˢ range D) := by
      refine hD.continuous.comp_continuousOn (continuousOn_radialPush.comp
        (continuousOn_fst.prodMk (hinv.comp continuousOn_snd fun q hq => hq.2.2)) ?_)
      rintro ⟨s, x⟩ ⟨hx, -, v, rfl⟩
      change Function.invFun D (D v) ≠ 0
      rw [Function.leftInverse_invFun hinj v]
      exact fun h => hx (by rw [h])
    refine h2.congr ?_
    rintro ⟨s, x⟩ ⟨-, -, hx⟩
    exact if_pos hx
  · have hcl : IsClosed (D '' closedBall 0 2) :=
      ((isCompact_closedBall 0 2).image hD.continuous).isClosed
    refine ⟨univ ×ˢ (D '' closedBall 0 2)ᶜ, isOpen_univ.prod hcl.isOpen_compl,
      ⟨mem_univ _, fun h => hq' (image_subset_range _ _ h)⟩, continuousOn_snd.congr ?_⟩
    rintro ⟨s, x⟩ ⟨-, -, hx⟩
    exact discPush_of_notMem_image_ball hinj
      (fun h => hx (image_mono ball_subset_closedBall h)) s

omit [T2Space N] [TopologicalSpace N] in
theorem discPush_ne_centre (hinj : Function.Injective D) {s : ℝ} (hs : 0 ≤ s) {x : N}
    (hx : x ≠ D 0) : discPush D s x ≠ D 0 := by
  by_cases h : x ∈ range D
  · obtain ⟨v, rfl⟩ := h
    have hv : v ≠ 0 := fun h => hx (by rw [h])
    rw [discPush_apply hinj]
    refine fun e => hv (norm_le_zero_iff.1 ?_)
    have := norm_le_norm_radialPush hs hv
    rwa [hinj e, norm_zero] at this
  · rwa [discPush_of_notMem h]

omit [T2Space N] [TopologicalSpace N] in
theorem discPush_one_mem (hinj : Function.Injective D) {x : N} (hx : x ≠ D 0) :
    discPush D 1 x ∉ D '' ball 0 2 := by
  by_cases h : x ∈ range D
  · obtain ⟨v, rfl⟩ := h
    have hv : v ≠ 0 := fun h => hx (by rw [h])
    rw [discPush_apply hinj]
    rintro ⟨w, hw, e⟩
    rw [hinj e, mem_ball_zero_iff] at hw
    linarith [two_le_norm_radialPush_one hv]
  · rw [discPush_of_notMem h]
    exact fun e => h (image_subset_range _ _ e)

/-- Removing the centre of a disc or removing the open disc gives isomorphic fundamental
groups, by the inclusion. -/
theorem bijective_map_compl_disc {C : Type*} [TopologicalSpace C] (hD : IsOpenEmbedding D)
    (ι : C(C, ({D 0}ᶜ : Set N))) (hι : IsEmbedding fun c => (ι c : N))
    (hrange : range (fun c => (ι c : N)) = (D '' ball 0 1)ᶜ) (c : C) :
    Function.Bijective (FundamentalGroup.map ι c) := by
  set D' := halfDisc D
  have hD' : IsOpenEmbedding D' := isOpenEmbedding_halfDisc hD
  have h0 : D' 0 = D 0 := by simp [D', halfDisc]
  have hinj := hD'.injective
  let e := hι.toHomeomorph
  have hne : ∀ x : ({D 0}ᶜ : Set N), (x : N) ≠ D' 0 := fun x => by rw [h0]; exact x.2
  have hpush : Continuous fun q : ℝ × ({D 0}ᶜ : Set N) => discPush D' q.1 (q.2 : N) :=
    (continuousOn_discPush_compl_centre hD').comp_continuous
      (f := fun q : ℝ × ({D 0}ᶜ : Set N) => (q.1, (q.2 : N))) (by fun_prop) fun q => hne q.2
  have hmem : ∀ y : ({D 0}ᶜ : Set N),
      discPush D' 1 (y : N) ∈ range fun c => (ι c : N) := fun y => by
    rw [hrange, ← halfDisc_image_ball]
    exact discPush_one_mem hinj (hne y)
  let r : C(({D 0}ᶜ : Set N), C) :=
    ⟨fun y => e.symm ⟨discPush D' 1 y, hmem y⟩,
      e.symm.continuous.comp ((hpush.comp (by fun_prop :
        Continuous fun y : ({D 0}ᶜ : Set N) => ((1 : ℝ), y))).subtype_mk hmem)⟩
  have hιr : ∀ y, (ι (r y) : N) = discPush D' 1 y := fun y =>
    congrArg Subtype.val (e.apply_symm_apply _)
  have hrι : r.comp ι = ContinuousMap.id _ := ContinuousMap.ext fun a => hι.injective <| by
    refine (hιr (ι a)).trans (discPush_of_notMem_image_ball hinj ?_ 1)
    rw [halfDisc_image_ball, ← mem_compl_iff, ← hrange]
    exact ⟨a, rfl⟩
  let H : ContinuousMap.Homotopy (ContinuousMap.id ({D 0}ᶜ : Set N)) (ι.comp r) :=
    { toFun := fun q => ⟨discPush D' (q.1 : ℝ) (q.2 : N),
        fun e => discPush_ne_centre hinj q.1.2.1 (hne q.2) (e.trans h0.symm)⟩
      continuous_toFun := (hpush.comp (by fun_prop :
        Continuous fun q : I × ({D 0}ᶜ : Set N) => ((q.1 : ℝ), q.2))).subtype_mk _
      map_zero_left := fun y => Subtype.ext (discPush_zero hinj _)
      map_one_left := fun y => Subtype.ext (hιr y).symm }
  let he : ContinuousMap.HomotopyEquiv C ({D 0}ᶜ : Set N) :=
    { toFun := ι
      invFun := r
      left_inv := by rw [hrι]
      right_inv := ContinuousMap.Homotopic.symm ⟨H⟩ }
  exact (FundamentalGroup.mulEquivOfHomotopyEquiv he c).bijective

end Surface.PunctureGroup
