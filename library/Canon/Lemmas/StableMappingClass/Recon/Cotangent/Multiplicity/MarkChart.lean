/-
Fibred coordinates of a family at one of its sections.
-/
import Canon.Lemmas.StableMappingClass.Recon.Framed.AddPoint

/-!
# Coordinates at a section of a ball family

At the value of a section over the centre a ball family has holomorphic coordinates `(z, b)` in
which the projection is `b` and the section is `z = 0`.  The fibre coordinate may be any
coordinate of the central curve at the mark.

## Main definitions

* `StableMappingClass.Recon.IsMarkChart B i Ψ`: such coordinates.

## Main results

* `exists_isMarkChart`, `IsMarkChart.exists_extending`: existence, with a given fibre coordinate.
* `IsMarkChart.exists_incl`: the points with given coordinates.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n d : ℕ}

/-- **Coordinates at the section `i`** over the centre: the second is the projection, the first
vanishes on the section alone, and the other sections stay away. -/
structure IsMarkChart (B : BallFamilyData g n d) (i : Fin n)
    (Ψ : OpenPartialHomeomorph B.total (ℂ × (Fin d → ℂ))) : Prop where
  /-- The mark of the central curve is covered. -/
  mem : B.incl (ballCentre d) ((B.curve (ballCentre d)).mark i) ∈ Ψ.source
  /-- The second coordinate is the projection. -/
  snd : ∀ y ∈ Ψ.source, (Ψ y).2 = B.proj y
  /-- The section is the zero of the first coordinate. -/
  fst_eq_zero : ∀ y ∈ Ψ.source, (Ψ y).1 = 0 ↔ y = B.sect i (B.proj y)
  /-- The other sections stay away. -/
  ne_sect : ∀ y ∈ Ψ.source, ∀ j ≠ i, B.sect j (B.proj y) ≠ y
  /-- The coordinates are holomorphic. -/
  mdifferentiableOn : MDifferentiableOn 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) Ψ Ψ.source
  /-- Their inverse is holomorphic. -/
  mdifferentiableOn_symm :
    MDifferentiableOn 𝓘(ℂ, ℂ × (Fin d → ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ) Ψ.symm Ψ.target

/-- There are coordinates at every section. -/
theorem exists_isMarkChart (B : BallFamilyData g n d) (i : Fin n) :
    ∃ Ψ, IsMarkChart B i Ψ := by
  have hx : B.incl (ballCentre d) ((B.curve (ballCentre d)).mark i) = B.sect i 0 :=
    (B.isFibre_incl _).2.2.2.2 i
  have hopen : IsOpen {y : B.total | ∀ j ≠ i, B.sect j (B.proj y) ≠ y} := by
    have h : ∀ j, IsOpen {y : B.total | B.sect j (B.proj y) ≠ y} := fun j =>
      isOpen_ne_fun ((B.isSection_sect j).1.continuousOn.comp_continuous B.continuous_proj
        fun y => B.range_proj (mem_range_self y)) continuous_id
    simpa only [ofPred_forall] using
      isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ : j ≠ i => h j
  obtain ⟨Ψ, hmem, hU, hyp, -, hd, hd', -⟩ := exists_sectionDiscChart
    (V := Fin (d + 1) → ℂ) hopen B.mdifferentiable_proj.mdifferentiableOn isOpen_ball
    (B.isSection_sect i).1 (B.isSection_sect i).2 (mem_ball_self one_pos) (fun j hj h => by
      rw [(B.isSection_sect i).2 0 (mem_ball_self one_pos),
        ← (B.isFibre_incl (ballCentre d)).2.2.2.2 j, ← hx] at h
      exact hj ((B.curve _).injective_mark ((B.isFibre_incl _).2.1 h)))
    (B.surjective_mfderiv _) (by simp)
  exact ⟨Ψ, by rwa [hx], fun y hy => by rw [(hyp y hy).2.1, sub_zero],
    fun y hy => (hyp y hy).2.2, fun y hy => hU hy, hd, hd'⟩

namespace IsMarkChart

variable {B : BallFamilyData g n d} {i : Fin n}
  {Ψ : OpenPartialHomeomorph B.total (ℂ × (Fin d → ℂ))}

/-- The mark of the central curve is the centre of the coordinates. -/
theorem apply_mark (h : IsMarkChart B i Ψ) :
    Ψ (B.incl (ballCentre d) ((B.curve (ballCentre d)).mark i)) = (0, 0) := by
  refine Prod.ext ((h.fst_eq_zero _ h.mem).2 ?_) ((h.snd _ h.mem).trans (B.proj_incl _ _))
  rw [B.proj_incl]
  exact (B.isFibre_incl _).2.2.2.2 i

/-- The point with given coordinates lies over the second. -/
theorem exists_incl (h : IsMarkChart B i Ψ) {p : ℂ × (Fin d → ℂ)} (hp : p ∈ Ψ.target) :
    ∃ (hb : p.2 ∈ ball (0 : Fin d → ℂ) 1) (y : (B.curve ⟨p.2, hb⟩).carrier),
      B.incl ⟨p.2, hb⟩ y = Ψ.symm p ∧ (y ∈ range (B.curve ⟨p.2, hb⟩).mark ↔ p.1 = 0) ∧
        (p.1 = 0 → y = (B.curve ⟨p.2, hb⟩).mark i) := by
  have hsnd : B.proj (Ψ.symm p) = p.2 := by
    rw [← h.snd _ (Ψ.map_target hp), Ψ.right_inv hp]
  have hb : p.2 ∈ ball (0 : Fin d → ℂ) 1 := hsnd ▸ B.range_proj (mem_range_self _)
  obtain ⟨y, hy⟩ := (B.isFibre_incl ⟨p.2, hb⟩).2.2.2.1.superset hsnd
  have hzero : p.1 = 0 → y = (B.curve ⟨p.2, hb⟩).mark i := fun h0 =>
    (B.isFibre_incl _).2.1 (by
      rw [hy, (B.isFibre_incl _).2.2.2.2 i]
      have := (h.fst_eq_zero _ (Ψ.map_target hp)).1 (by rwa [Ψ.right_inv hp])
      rwa [hsnd] at this)
  refine ⟨hb, y, hy, ⟨?_, fun h0 => ⟨i, (hzero h0).symm⟩⟩, hzero⟩
  rintro ⟨j, rfl⟩
  rw [(B.isFibre_incl _).2.2.2.2 j] at hy
  rcases eq_or_ne j i with rfl | hji
  · have := (h.fst_eq_zero _ (Ψ.map_target hp)).2 (by rw [hsnd]; exact hy.symm)
    rwa [Ψ.right_inv hp] at this
  · exact absurd (by rw [hsnd]; exact hy) (h.ne_sect _ (Ψ.map_target hp) j hji)

/-- A change of the first coordinate fixing `0` gives coordinates again. -/
theorem transFst (hΨ : IsMarkChart B i Ψ) (h : OpenPartialHomeomorph ℂ ℂ) (h0 : (0 : ℂ) ∈ h.source)
    (hh0 : h 0 = 0) (hd : DifferentiableOn ℂ h h.source)
    (hd' : DifferentiableOn ℂ h.symm h.target) :
    IsMarkChart B i (Ψ.trans (h.prod (OpenPartialHomeomorph.refl _))) := by
  have hsrc : ∀ y, y ∈ (Ψ.trans (h.prod (OpenPartialHomeomorph.refl (Fin d → ℂ)))).source ↔
      y ∈ Ψ.source ∧ (Ψ y).1 ∈ h.source := fun y => by simp
  refine ⟨(hsrc _).2 ⟨hΨ.mem, by rwa [hΨ.apply_mark]⟩, fun y hy => ?_, fun y hy => ?_,
    fun y hy => hΨ.ne_sect y ((hsrc y).1 hy).1, ?_, ?_⟩
  · exact hΨ.snd y ((hsrc y).1 hy).1
  · rw [← hΨ.fst_eq_zero y ((hsrc y).1 hy).1]
    exact ⟨fun hz => h.injOn ((hsrc y).1 hy).2 h0 (hz.trans hh0.symm),
      fun hz => (congrArg h hz).trans hh0⟩
  · have h1 : DifferentiableOn ℂ (fun p : ℂ × (Fin d → ℂ) => (h p.1, p.2)) (h.source ×ˢ univ) :=
      (hd.comp differentiableOn_fst fun _ hp => hp.1).prodMk differentiableOn_snd
    exact (mdifferentiableOn_iff_differentiableOn.2 h1).comp
      (hΨ.mdifferentiableOn.mono fun y hy => ((hsrc y).1 hy).1)
      fun y hy => ⟨((hsrc y).1 hy).2, mem_univ _⟩
  · refine hΨ.mdifferentiableOn_symm.comp (mdifferentiableOn_iff_differentiableOn.2 ?_)
      fun p hp => hp.2
    exact ((hd'.comp differentiableOn_fst fun _ hp => hp.1.1).prodMk differentiableOn_snd)

/-- **Any coordinate of the central curve at the mark extends.** -/
theorem exists_extending (hΨ : IsMarkChart B i Ψ)
    {ξ : OpenPartialHomeomorph (B.curve (ballCentre d)).carrier ℂ}
    (hξ : ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (B.curve (ballCentre d)).carrier)
    (hmem : (B.curve (ballCentre d)).mark i ∈ ξ.source)
    (h0 : ξ ((B.curve (ballCentre d)).mark i) = 0) :
    ∃ Ψ', IsMarkChart B i Ψ' ∧ ∀ᶠ z in 𝓝 (0 : ℂ),
      Ψ'.symm (z, 0) = B.incl (ballCentre d) (ξ.symm z) := by
  set x := (B.curve (ballCentre d)).mark i
  obtain ⟨hincl, hinj, hder, -, -⟩ := B.isFibre_incl (ballCentre d)
  have hξd : ξ.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hξ).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hξ).mdifferentiableOn (by simp)⟩
  set k : ℂ → ℂ := fun z => (Ψ (B.incl (ballCentre d) (ξ.symm z))).1
  set W := ξ.target ∩ ξ.symm ⁻¹' (B.incl (ballCentre d) ⁻¹' Ψ.source)
  have hW : IsOpen W :=
    ξ.continuousOn_symm.isOpen_inter_preimage ξ.open_target
      (Ψ.open_source.preimage hincl.continuous)
  have hξ0 : ξ.symm 0 = x := by rw [← h0, ξ.left_inv hmem]
  have h0W : (0 : ℂ) ∈ W := ⟨h0 ▸ ξ.map_source hmem, by
    show B.incl (ballCentre d) (ξ.symm 0) ∈ Ψ.source
    rw [hξ0]
    exact hΨ.mem⟩
  have hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ))
      (fun z => Ψ (B.incl (ballCentre d) (ξ.symm z))) W :=
    hΨ.mdifferentiableOn.comp (hincl.comp_mdifferentiableOn
      (hξd.2.mono inter_subset_left)) fun z hz => hz.2
  have hFd := mdifferentiableOn_iff_differentiableOn.1 hF
  have hsndF : ∀ z ∈ W, (Ψ (B.incl (ballCentre d) (ξ.symm z))).2 = 0 := fun z hz =>
    (hΨ.snd _ hz.2).trans (B.proj_incl _ _)
  have hk : DifferentiableOn ℂ k W := differentiableOn_fst.comp hFd (mapsTo_univ _ _)
  have hkinj : InjOn k W := fun z hz w hw h => ξ.symm.injOn hz.1 hw.1 (hinj (Ψ.injOn hz.2 hw.2
    (Prod.ext h ((hsndF z hz).trans (hsndF w hw).symm))))
  -- the change of coordinate has no critical point
  have hderiv : ∀ z ∈ W, deriv k z ≠ 0 := fun z hz h0' => by
    have hΨd : Ψ.MDifferentiable 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) :=
      ⟨hΨ.mdifferentiableOn, hΨ.mdifferentiableOn_symm⟩
    have hξz := hξd.mdifferentiableAt_symm hz.1
    have hcomp : Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ))
        (fun w => Ψ (B.incl (ballCentre d) (ξ.symm w))) z) := by
      rw [show (fun w => Ψ (B.incl (ballCentre d) (ξ.symm w))) =
          Ψ ∘ B.incl (ballCentre d) ∘ ξ.symm from rfl,
        mfderiv_comp z (hΨd.mdifferentiableAt hz.2) ((hincl _).comp z hξz),
        mfderiv_comp z (hincl _) hξz]
      exact (hΨd.mfderiv_injective hz.2).comp
        ((hder _).comp (hξd.symm.mfderiv_injective hz.1))
    rw [mfderiv_eq_fderiv] at hcomp
    have hF' := (hFd.differentiableAt (hW.mem_nhds hz)).hasFDerivAt
    have hsnd' : HasDerivAt (fun w => (Ψ (B.incl (ballCentre d) (ξ.symm w))).2)
        (fderiv ℂ (fun w => Ψ (B.incl (ballCentre d) (ξ.symm w))) z 1).2 z :=
      ((ContinuousLinearMap.snd ℂ ℂ (Fin d → ℂ)).hasFDerivAt.comp z hF').hasDerivAt
    have hfst' : HasDerivAt k (fderiv ℂ (fun w => Ψ (B.incl (ballCentre d) (ξ.symm w))) z 1).1 z :=
      ((ContinuousLinearMap.fst ℂ ℂ (Fin d → ℂ)).hasFDerivAt.comp z hF').hasDerivAt
    have h1 : fderiv ℂ (fun w => Ψ (B.incl (ballCentre d) (ξ.symm w))) z (1 : ℂ) = 0 := by
      refine Prod.ext (hfst'.deriv.symm.trans h0') ?_
      exact hsnd'.unique ((hasDerivAt_const z (0 : Fin d → ℂ)).congr_of_eventuallyEq
        (eventually_of_mem (hW.mem_nhds hz) hsndF))
    exact one_ne_zero (α := ℂ) (hcomp (h1.trans (map_zero _).symm))
  have hstrict : ∀ z ∈ W, HasStrictDerivAt k (deriv k z) z := fun z hz =>
    (((hk.analyticAt (hW.mem_nhds hz)).contDiffAt (n := 1)).hasStrictFDerivAt
      one_ne_zero).hasStrictDerivAt
  have hopen : IsOpenMap (W.domRestrict k) := by
    refine isOpenMap_iff_nhds_le.2 fun z => ?_
    rw [show W.domRestrict k = k ∘ Subtype.val from rfl, ← Filter.map_map, map_nhds_subtype_val,
      hW.nhdsWithin_eq z.2]
    exact ((hstrict z z.2).map_nhds_eq (hderiv z z.2)).ge
  set h : OpenPartialHomeomorph ℂ ℂ :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict (hkinj.toPartialEquiv k W) hk.continuousOn
      hopen hW
  have hheq : ∀ {z}, z ∈ h.source → h z = k z := fun _ => rfl
  have hhW : h.source ⊆ W := subset_rfl
  have hh0 : (0 : ℂ) ∈ h.source := h0W
  have hhd : DifferentiableOn ℂ h h.source := hk
  have hhd' : DifferentiableOn ℂ h.symm h.target := fun w hw =>
    (h.hasDerivAt_symm hw (hderiv _ (h.map_target hw))
      (hk.differentiableAt (hW.mem_nhds (h.map_target hw))).hasDerivAt
      ).differentiableAt.differentiableWithinAt
  have hk0 : k 0 = 0 := by
    show (Ψ (B.incl (ballCentre d) (ξ.symm 0))).1 = 0
    rw [hξ0, hΨ.apply_mark]
  have hh00 : h 0 = 0 := (hheq hh0).trans hk0
  have hmem' : (0 : ℂ) ∈ h.symm.source := by
    rw [← hh00]
    exact h.map_source hh0
  refine ⟨_, hΨ.transFst h.symm hmem' ((congrArg h.symm hh00.symm).trans (h.left_inv hh0))
    hhd' (by rwa [OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.symm_target]), ?_⟩
  filter_upwards [h.open_source.mem_nhds hh0] with z hz
  show Ψ.symm (h z, 0) = _
  rw [hheq hz, ← Ψ.left_inv (hhW hz).2]
  exact congrArg Ψ.symm (Prod.ext rfl (hsndF z (hhW hz)).symm)

end IsMarkChart

end StableMappingClass.Recon
