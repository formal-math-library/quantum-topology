/-
An innermost loop of a tangle in a disc.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Crosscut
import Canon.Lemmas.MarkedSurface.DiskTangle.Resolve
import Canon.Lemmas.MarkedSurface.StateSum.Reduction
import Canon.Lemmas.MarkedSurface.StateSum.TransverseParts
import Canon.Lemmas.MarkedSurface.SimpleCurves
import Canon.Lemmas.MarkedSurface.WindingParity
import Canon.Lemmas.Jordan.CirclePartition

/-!
# An innermost loop of a tangle in a disc

A closed disc `B` of a Hausdorff space, with boundary circle `Γ` and open interior, has plane
coordinates: a map of the plane that carries the closed unit disc onto `B`.  In these coordinates
a Jordan curve in the interior of `B` bounds a closed disc in the interior of `B`, by the
Schoenflies theorem, and among finitely many such curves one is innermost: the interior of its
disc contains none of the others.

For a tangle without crossings in the disc this gives: the loops of the tangle inside the disc
are open and closed in the tangle, there are finitely many of them, and an innermost one can be
removed; the disc it bounds contains nothing else of the tangle unless it contains a marked
point of the tangle.

## Main results

* `MarkedSurface.IsDisk.exists_plane_coordinates`: plane coordinates of a disc.
* `MarkedSurface.IsDisk.exists_innermost_isJordanCurve`: among finitely many Jordan curves in the
  interior of a disc one bounds a disc whose interior contains none of the others.
* `MarkedSurface.IsDisk.exists_isDisk_of_isJordanCurve`: a Jordan curve in the interior of a disc
  bounds a disc there.
* `MarkedSurface.IsDisk.isOpen_diff_of_subset_diff`: a disc in the open interior of a disc has
  open interior.
* `MarkedSurface.IsDiskTangle.finite_tangleLoops`: a tangle without crossings has finitely many
  loops inside the disc.
* `MarkedSurface.IsDiskTangle.exists_innermost_loop`: removing an innermost loop.
-/

open Set Topology Metric

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-! ### Plane coordinates of a disc -/

/-- **Plane coordinates of a disc.**  A closed disc `B` with boundary circle `Γ` is the image of
the closed unit disc under a map `φ` of the plane that is continuous and injective on the closed
unit disc and carries the unit circle onto `Γ`; the inverse `ψ` is continuous on `B`; and `φ`
maps the open subsets of the open unit disc onto open sets if the interior of `B` is open. -/
theorem IsDisk.exists_plane_coordinates {B Γ : Set S} (hB : IsDisk B Γ) :
    ∃ (φ : ℂ → S) (ψ : S → ℂ), ContinuousOn φ (closedBall 0 1) ∧ InjOn φ (closedBall 0 1) ∧
      φ '' closedBall 0 1 = B ∧ φ '' sphere 0 1 = Γ ∧ ContinuousOn ψ B ∧ InjOn ψ B ∧
      (∀ x, ψ x ∈ closedBall (0 : ℂ) 1) ∧ (∀ x ∈ B, φ (ψ x) = x) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ψ (φ z) = z) ∧
      (IsOpen (B \ Γ) → ∀ U : Set ℂ, IsOpen U → U ⊆ ball 0 1 → IsOpen (φ '' U)) := by
  classical
  obtain ⟨f, hf, hfB, hfΓ⟩ := hB
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have : Nonempty (closedBall (0 : ℂ) 1) := ⟨⟨0, h0⟩⟩
  set φ : ℂ → S := fun z => if h : z ∈ closedBall (0 : ℂ) 1 then f ⟨z, h⟩ else f ⟨0, h0⟩ with hφ
  set ψ : S → ℂ := fun x => (Function.invFun f x : closedBall (0 : ℂ) 1) with hψ
  have hφf : ∀ w : closedBall (0 : ℂ) 1, φ w = f w := fun w => by
    simp only [hφ, dif_pos w.2]
  have hψf : ∀ w : closedBall (0 : ℂ) 1, ψ (f w) = w := fun w => by
    simp only [hψ, Function.leftInverse_invFun hf.injective w]
  have hψφ : ∀ z ∈ closedBall (0 : ℂ) 1, ψ (φ z) = z := fun z hz => by
    have h := hψf ⟨z, hz⟩
    rwa [← hφf ⟨z, hz⟩] at h
  have hφψ : ∀ x ∈ B, φ (ψ x) = x := by
    intro x hx
    rw [← hfB] at hx
    obtain ⟨w, rfl⟩ := hx
    rw [hψf, hφf]
  have hφi : InjOn φ (closedBall 0 1) := by
    intro z hz w hw h
    have h' := congrArg ψ h
    rwa [hψφ z hz, hψφ w hw] at h'
  have hφB : φ '' closedBall 0 1 = B := by
    rw [← hfB]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, (hφf ⟨z, hz⟩).symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w, w.2, hφf w⟩
  have hφΓ : φ '' sphere 0 1 = Γ := by
    rw [← hfΓ]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
      exact ⟨⟨z, hz'⟩, mem_sphere_zero_iff_norm.1 hz, (hφf ⟨z, hz'⟩).symm⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, mem_sphere_zero_iff_norm.2 hw, hφf w⟩
  refine ⟨φ, ψ, ?_, hφi, hφB, hφΓ, ?_, fun x hx y hy h => by rw [← hφψ x hx, ← hφψ y hy, h],
    fun x => (Function.invFun f x).2, hφψ, hψφ, fun hBo U hU hUb => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h : (closedBall (0 : ℂ) 1).domRestrict φ = f := funext fun w => hφf w
    rw [h]
    exact hf.continuous
  · have h1 : ContinuousOn (Function.invFun f) B := by
      rw [hf.isInducing.continuousOn_iff]
      refine continuousOn_id.congr fun x hx => ?_
      rw [← hfB] at hx
      exact Function.invFun_eq hx
    exact continuous_subtype_val.comp_continuousOn h1
  · obtain ⟨t, ht, hft⟩ := hf.isInducing.isOpen_iff.1 (hU.preimage continuous_subtype_val)
    have h : φ '' U = t ∩ (B \ Γ) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hzb := hUb hz
        have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hzb
        refine ⟨?_, hφB ▸ mem_image_of_mem φ hzc, ?_⟩
        · have h1 : (⟨z, hzc⟩ : closedBall (0 : ℂ) 1) ∈ f ⁻¹' t := hft ▸ hz
          rw [mem_preimage, ← hφf ⟨z, hzc⟩] at h1
          exact h1
        · rw [← hφΓ]
          rintro ⟨w, hw, hwz⟩
          have h2 := hφi (sphere_subset_closedBall hw) hzc hwz
          subst h2
          exact (mem_ball_zero_iff.1 hzb).ne (mem_sphere_zero_iff_norm.1 hw)
      · rintro ⟨hxt, hxB, -⟩
        rw [← hfB] at hxB
        obtain ⟨w, rfl⟩ := hxB
        have h1 : w ∈ Subtype.val ⁻¹' U := hft ▸ hxt
        exact ⟨w, h1, hφf w⟩
    rw [h]
    exact ht.inter hBo

/-! ### An innermost curve -/

/-- **An innermost curve.**  Among finitely many Jordan curves in the interior of a closed disc
`B` of a Hausdorff space, the interior being open, there is one that bounds a closed disc `E` in
the interior of `B` such that the interior of `E` is open and contains none of the curves. -/
theorem IsDisk.exists_innermost_isJordanCurve [T2Space S] {B Γ : Set S} (hB : IsDisk B Γ)
    (hBo : IsOpen (B \ Γ)) {𝓛 : Set (Set S)} (hfin : 𝓛.Finite) (hne : 𝓛.Nonempty)
    (h𝓛 : ∀ J ∈ 𝓛, Jordan.IsJordanCurve J ∧ J ⊆ B \ Γ) :
    ∃ J ∈ 𝓛, ∃ E : Set S, IsDisk E J ∧ E ⊆ B \ Γ ∧ IsOpen (E \ J) ∧ ∀ J' ∈ 𝓛, ¬ J' ⊆ E \ J := by
  obtain ⟨φ, ψ, hφc, hφi, hφB, hφΓ, hψc, hψi, hψmem, hφψ, hψφ, hopen⟩ :=
    hB.exists_plane_coordinates
  -- the curves in the open unit disc
  have hcurve : ∀ J ∈ 𝓛, Jordan.IsJordanCurve (ψ '' J) := by
    intro J hJ
    obtain ⟨⟨γ, hγ, hinj, rfl⟩, hJB⟩ := h𝓛 J hJ
    have hmem : ∀ t, γ t ∈ B := fun t => (hJB (mem_range_self t)).1
    exact ⟨ψ ∘ γ, hψc.comp_continuous hγ hmem,
      fun s t hst => hinj (hψi (hmem s) (hmem t) hst), range_comp ψ γ⟩
  have hball : ∀ J ∈ 𝓛, ψ '' J ⊆ ball 0 1 := by
    rintro J hJ _ ⟨x, hx, rfl⟩
    have hxB := (h𝓛 J hJ).2 hx
    refine mem_ball_zero_iff.2
      (lt_of_le_of_ne (mem_closedBall_zero_iff.1 (hψmem x)) fun h => hxB.2 ?_)
    rw [← hφΓ]
    exact ⟨ψ x, mem_sphere_zero_iff_norm.2 h, hφψ x hxB.1⟩
  have hcell : ∀ J ∈ 𝓛, Jordan.cell (ψ '' J) ⊆ ball 0 1 := by
    intro J hJ
    obtain ⟨z, hz⟩ := (hcurve J hJ).nonempty
    have h1 : Jordan.cell (ψ '' J) ⊆ Jordan.inside (sphere (0 : ℂ) 1) := by
      refine (Jordan.isJordanCurve_sphere one_pos).cell_subset_inside_of_mem (hcurve J hJ)
        (disjoint_left.2 fun w hw hw' => ?_) hz ?_
      · exact (mem_ball_zero_iff.1 (hball J hJ hw)).ne (mem_sphere_zero_iff_norm.1 hw')
      · rw [cell_sphere]
        exact ball_subset_closedBall (hball J hJ hz)
    rwa [Jordan.inside_sphere one_pos] at h1
  have hφball : ∀ z ∈ ball (0 : ℂ) 1, φ z ∈ B \ Γ := by
    intro z hz
    have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    refine ⟨hφB ▸ mem_image_of_mem φ hzc, ?_⟩
    rw [← hφΓ]
    rintro ⟨w, hw, hwz⟩
    have h2 := hφi (sphere_subset_closedBall hw) hzc hwz
    subst h2
    exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hw)
  -- a curve whose closed Jordan domain is minimal
  obtain ⟨J, hJ, hmin⟩ := hfin.exists_minimalFor (fun J => Jordan.cell (ψ '' J)) 𝓛 hne
  have hJB : J ⊆ B := fun x hx => ((h𝓛 J hJ).2 hx).1
  have hφJ : φ '' (ψ '' J) = J := by
    rw [image_image]
    exact (image_congr fun x hx => hφψ x (hJB hx)).trans (image_id' J)
  have hsub : Jordan.cell (ψ '' J) ⊆ closedBall 0 1 := (hcell J hJ).trans ball_subset_closedBall
  have hdiff : φ '' Jordan.cell (ψ '' J) \ J = φ '' Jordan.inside (ψ '' J) := by
    ext x
    constructor
    · rintro ⟨⟨z, hz | hz, rfl⟩, hxJ⟩
      · exact ⟨z, hz, rfl⟩
      · exact absurd (hφJ ▸ mem_image_of_mem φ hz) hxJ
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z, Or.inl hz, rfl⟩, fun hzJ => ?_⟩
      have h1 : ψ (φ z) ∈ ψ '' J := mem_image_of_mem ψ hzJ
      rw [hψφ z (hsub (Or.inl hz))] at h1
      exact (Jordan.disjoint_inside (ψ '' J)).le_bot ⟨hz, h1⟩
  refine ⟨J, hJ, φ '' Jordan.cell (ψ '' J), ?_, ?_, ?_, fun J' hJ' hsubJ' => ?_⟩
  · have h1 := (isDisk_cell (hcurve J hJ)).image_of_injOn (hφc.mono hsub) (hφi.mono hsub)
    rwa [hφJ] at h1
  · rintro _ ⟨z, hz, rfl⟩
    exact hφball z (hcell J hJ hz)
  · rw [hdiff]
    exact hopen hBo _ (hcurve J hJ).isOpen_inside
      ((Jordan.inside_subset_cell _).trans (hcell J hJ))
  · -- a curve in the interior of the disc has a smaller closed Jordan domain
    rw [hdiff] at hsubJ'
    have hin : ψ '' J' ⊆ Jordan.inside (ψ '' J) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hsubJ' hx
      rwa [hψφ z (hsub (Or.inl hz))]
    obtain ⟨w, hw⟩ := (hcurve J' hJ').nonempty
    have h1 : Jordan.cell (ψ '' J') ⊆ Jordan.inside (ψ '' J) :=
      (hcurve J hJ).cell_subset_inside_of_mem (hcurve J' hJ')
        (disjoint_left.2 fun u hu hu' => (Jordan.disjoint_inside (ψ '' J)).le_bot ⟨hin hu, hu'⟩)
        hw (Or.inl (hin hw))
    have h2 : Jordan.cell (ψ '' J) ⊆ Jordan.cell (ψ '' J') :=
      hmin hJ' (h1.trans (Jordan.inside_subset_cell _))
    obtain ⟨u, hu⟩ := (hcurve J hJ).nonempty
    exact (Jordan.disjoint_inside (ψ '' J)).le_bot ⟨h1 (h2 (Jordan.subset_cell _ hu)), hu⟩

/-- A Jordan curve in the interior of a closed disc `B` of a Hausdorff space, the interior being
open, bounds a closed disc in the interior of `B` whose interior is open. -/
theorem IsDisk.exists_isDisk_of_isJordanCurve [T2Space S] {B Γ J : Set S} (hB : IsDisk B Γ)
    (hBo : IsOpen (B \ Γ)) (hJ : Jordan.IsJordanCurve J) (hJB : J ⊆ B \ Γ) :
    ∃ E : Set S, IsDisk E J ∧ E ⊆ B \ Γ ∧ IsOpen (E \ J) := by
  obtain ⟨J', hJ', E, hE, hEB, hEo, -⟩ := hB.exists_innermost_isJordanCurve hBo
    (finite_singleton J) (singleton_nonempty J) (fun J' hJ' => by
      rw [mem_singleton_iff.1 hJ']
      exact ⟨hJ, hJB⟩)
  rw [mem_singleton_iff.1 hJ'] at hE hEo
  exact ⟨E, hE, hEB, hEo⟩

/-- A closed disc in the interior of a closed disc `B` of a Hausdorff space has open interior if
`B` has: in the plane coordinates of `B` it is a closed disc of the plane. -/
theorem IsDisk.isOpen_diff_of_subset_diff [T2Space S] {B Γ E J : Set S} (hB : IsDisk B Γ)
    (hBo : IsOpen (B \ Γ)) (hE : IsDisk E J) (hEB : E ⊆ B \ Γ) : IsOpen (E \ J) := by
  obtain ⟨φ, ψ, -, -, -, hφΓ, hψc, hψi, hψmem, hφψ, -, hopen⟩ := hB.exists_plane_coordinates
  have hEB' : E ⊆ B := fun x hx => (hEB hx).1
  have hJE : J ⊆ E := by
    obtain ⟨f, -, rfl, rfl⟩ := hE
    exact image_subset_range _ _
  have h1 : IsDisk (ψ '' E) (ψ '' J) := hE.image_of_injOn (hψc.mono hEB') (hψi.mono hEB')
  have h2 : E \ J = φ '' (ψ '' E \ ψ '' J) := by
    ext x
    constructor
    · rintro ⟨hxE, hxJ⟩
      refine ⟨ψ x, ⟨mem_image_of_mem ψ hxE, ?_⟩, hφψ x (hEB' hxE)⟩
      rintro ⟨y, hy, hyx⟩
      exact hxJ (hψi (hEB' (hJE hy)) (hEB' hxE) hyx ▸ hy)
    · rintro ⟨_, ⟨⟨y, hy, rfl⟩, hyJ⟩, rfl⟩
      rw [hφψ y (hEB' hy)]
      exact ⟨hy, fun h => hyJ (mem_image_of_mem ψ h)⟩
  rw [h2]
  refine hopen hBo _ h1.isOpen_diff ?_
  rintro _ ⟨⟨y, hy, rfl⟩, -⟩
  refine mem_ball_zero_iff.2
    (lt_of_le_of_ne (mem_closedBall_zero_iff.1 (hψmem y)) fun h => (hEB hy).2 ?_)
  rw [← hφΓ]
  exact ⟨ψ y, mem_sphere_zero_iff_norm.2 h, hφψ y (hEB' hy)⟩

/-! ### The loops of a tangle without crossings -/

variable {M B Γ K₀ F : Set S}

/-- A tangle without crossings inside the disc is a line in a planar chart at each of its points
inside the disc that is not marked. -/
theorem IsDiskTangle.planarAt_line_of_tangleCrossings_eq_empty (h : IsDiskTangle M B Γ K₀ F)
    (hc : tangleCrossings M B Γ K₀ = ∅) {p : S} (hp : p ∈ K₀) (hpB : p ∈ B \ Γ) (hpM : p ∉ M) :
    PlanarAt K₀ p {z | z.im = 0} := by
  obtain ⟨K, hK, hKeq⟩ := h.diagram
  have hpK : p ∈ K := (hKeq.symm.subset ⟨hp, hpB⟩).1
  rcases hK.unmarked p hpK hpM with h1 | h1
  · exact h1.of_inter_eq h.isOpen hpB hKeq
  · exact absurd (hc ▸ (⟨hpB, hpM, h1.of_inter_eq h.isOpen hpB hKeq⟩ :
      p ∈ tangleCrossings M B Γ K₀)) (notMem_empty p)

/-- A loop of a tangle without crossings that bounds a disc has an open neighbourhood in the
interior of the disc of the tangle which contains nothing else of the tangle. -/
theorem IsDiskTangle.exists_isOpen_inter_eq_of_mem_tangleLoops (h : IsDiskTangle M B Γ K₀ F)
    (hc : tangleCrossings M B Γ K₀ = ∅) {J E : Set S} (hJ : J ∈ tangleLoops M B Γ K₀)
    (hE : IsDisk E J) : ∃ W : Set S, IsOpen W ∧ J ⊆ W ∧ W ⊆ B \ Γ ∧ K₀ ∩ W = J := by
  obtain ⟨-, hJK, hJM⟩ := hJ
  have h1 : ∀ p ∈ J, ∃ U : Set S, IsOpen U ∧ p ∈ U ∧ K₀ ∩ U ⊆ J := fun p hp =>
    hE.exists_isOpen_inter_subset (hJK.trans inter_subset_left) hp
      (h.planarAt_line_of_tangleCrossings_eq_empty hc (hJK hp).1 (hJK hp).2 fun hpM =>
        notMem_empty p (hJM ▸ (⟨hp, hpM⟩ : p ∈ J ∩ M)))
  choose! U hU using h1
  refine ⟨(⋃ p ∈ J, U p) ∩ (B \ Γ), (isOpen_biUnion fun p hp => (hU p hp).1).inter h.isOpen,
    fun p hp => ⟨mem_biUnion hp (hU p hp).2.1, (hJK hp).2⟩, inter_subset_right, ?_⟩
  ext x
  constructor
  · rintro ⟨hxK, hxU, -⟩
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hxU
    exact (hU p hp).2.2 ⟨hxK, hxp⟩
  · intro hx
    exact ⟨(hJK hx).1, mem_biUnion hx (hU x hx).2.1, (hJK hx).2⟩

/-- **A tangle without crossings has finitely many loops** inside the disc: every loop bounds a
disc, hence is open and closed in the curve diagram with which the tangle agrees inside the
disc. -/
theorem IsDiskTangle.finite_tangleLoops [T2Space S] (h : IsDiskTangle M B Γ K₀ F)
    (hc : tangleCrossings M B Γ K₀ = ∅) : (tangleLoops M B Γ K₀).Finite := by
  obtain ⟨K, hK, hKeq⟩ := h.diagram
  refine hK.finite_setOf_isClosed_diff.subset fun J hJ => ?_
  obtain ⟨E, hE, -⟩ := h.disk.exists_isDisk_of_isJordanCurve h.isOpen hJ.1
    (hJ.2.1.trans inter_subset_right)
  obtain ⟨W, hWo, hJW, hWB, hKW⟩ := h.exists_isOpen_inter_eq_of_mem_tangleLoops hc hJ hE
  have hJK : J ⊆ K := fun x hx => (hKeq.symm ▸ hJ.2.1 hx : x ∈ K ∩ (B \ Γ)).1
  have hdiff : K \ J = K ∩ Wᶜ := by
    ext x
    refine ⟨fun hx => ⟨hx.1, fun hxW => hx.2 ?_⟩, fun hx => ⟨hx.1, fun hxJ => hx.2 (hJW hxJ)⟩⟩
    have h1 : x ∈ K₀ ∩ (B \ Γ) := hKeq ▸ ⟨hx.1, hWB hxW⟩
    exact hKW ▸ ⟨h1.1, hxW⟩
  refine ⟨hJK, hE.isCompact_circle.isClosed, ?_⟩
  rw [hdiff]
  exact hK.isCompact.isClosed.inter hWo.isClosed_compl

/-! ### Removing an innermost loop -/

/-- **An innermost loop.**  A tangle without crossings that has a loop inside the disc has an
innermost one `J`: it bounds a disc `E` in the interior of the disc of the tangle, and `E`
contains nothing else of the tangle unless it contains a marked point of the tangle.  Removing
`J` leaves a tangle without crossings with fewer loops, and a curve diagram from every curve
diagram `K₀ ∪ A` whose other part `A` misses the interior of the disc. -/
theorem IsDiskTangle.exists_innermost_loop [T2Space S] (h : IsDiskTangle M B Γ K₀ F)
    (hc : tangleCrossings M B Γ K₀ = ∅) (hl : (tangleLoops M B Γ K₀).Nonempty) :
    ∃ J E : Set S, J ∈ tangleLoops M B Γ K₀ ∧ IsDisk E J ∧ E ⊆ B \ Γ ∧
      (K₀ ∩ E ∩ M = ∅ → K₀ ∩ E = J) ∧ IsDiskTangle M B Γ (K₀ \ J) F ∧
      tangleCrossings M B Γ (K₀ \ J) = ∅ ∧
      (tangleLoops M B Γ (K₀ \ J)).ncard < (tangleLoops M B Γ K₀).ncard ∧
      ∀ A : Set S, A ∩ (B \ Γ) = ∅ → IsCurveDiagram M (K₀ ∪ A) →
        IsCurveDiagram M (K₀ \ J ∪ A) := by
  have hfin := h.finite_tangleLoops hc
  obtain ⟨J, hJ, E, hE, hEB, hEo, hinner⟩ := h.disk.exists_innermost_isJordanCurve h.isOpen
    hfin hl fun J hJ => ⟨hJ.1, hJ.2.1.trans inter_subset_right⟩
  obtain ⟨W, hWo, hJW, hWB, hKW⟩ := h.exists_isOpen_inter_eq_of_mem_tangleLoops hc hJ hE
  obtain ⟨K, hK, hKeq⟩ := h.diagram
  have hJcl : IsClosed J := hE.isCompact_circle.isClosed
  have hJK₀ : J ⊆ K₀ := hJ.2.1.trans inter_subset_left
  have hJB : J ⊆ B \ Γ := hJ.2.1.trans inter_subset_right
  have hJK : J ⊆ K := fun x hx => (hKeq.symm ▸ hJ.2.1 hx : x ∈ K ∩ (B \ Γ)).1
  have hKJ : K ∩ W ⊆ J := by
    rintro x ⟨hxK, hxW⟩
    have h1 : x ∈ K₀ ∩ (B \ Γ) := hKeq ▸ ⟨hxK, hWB hxW⟩
    exact hKW ▸ ⟨h1.1, hxW⟩
  -- removing the loop is removing the neighbourhood `W`
  have hdiff₀ : K₀ \ J = K₀ ∩ Wᶜ := by
    ext x
    exact ⟨fun hx => ⟨hx.1, fun hxW => hx.2 (hKW ▸ ⟨hx.1, hxW⟩)⟩,
      fun hx => ⟨hx.1, fun hxJ => hx.2 (hJW hxJ)⟩⟩
  have hdiff : K \ J = K ∩ Wᶜ := by
    ext x
    exact ⟨fun hx => ⟨hx.1, fun hxW => hx.2 (hKJ ⟨hx.1, hxW⟩)⟩,
      fun hx => ⟨hx.1, fun hxJ => hx.2 (hJW hxJ)⟩⟩
  have hcl₀ : IsClosed (K₀ \ J) := hdiff₀ ▸ h.closed.inter hWo.isClosed_compl
  have hcl : IsClosed (K \ J) := hdiff ▸ hK.isCompact.isClosed.inter hWo.isClosed_compl
  have hloc : K₀ ∩ Jᶜ = K₀ \ J ∩ Jᶜ := by
    ext x
    exact ⟨fun hx => ⟨⟨hx.1, hx.2⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
  refine ⟨J, E, hJ, hE, hEB, fun hEM => ?_, ⟨h.disk, h.isOpen, hcl₀, h.finite_corners,
    h.finite_inter.subset fun x hx => ⟨hx.1.1, hx.2⟩, fun x hx hxF => ?_, K \ J, ?_, ?_⟩, ?_, ?_,
    fun A hA hd => ?_⟩
  · -- the disc of an innermost loop contains nothing else of the tangle
    have hJE : J ⊆ E := by
      obtain ⟨f, -, rfl, rfl⟩ := hE
      exact image_subset_range _ _
    refine Subset.antisymm (fun p hp => ?_) (subset_inter hJK₀ hJE)
    by_contra hpJ
    have hXeq : K ∩ (E \ J) = K₀ ∩ (E \ J) := by
      ext x
      constructor
      · rintro ⟨hxK, hxE⟩
        have h1 : x ∈ K₀ ∩ (B \ Γ) := hKeq ▸ ⟨hxK, hEB hxE.1⟩
        exact ⟨h1.1, hxE⟩
      · rintro ⟨hxK, hxE⟩
        have h1 : x ∈ K ∩ (B \ Γ) := hKeq.symm ▸ ⟨hxK, hEB hxE.1⟩
        exact ⟨h1.1, hxE⟩
    have hXc : IsCompact (K ∩ (E \ J)) := by
      have h1 : K ∩ (E \ J) = K \ J ∩ E := by
        ext x
        exact ⟨fun hx => ⟨⟨hx.1, hx.2.2⟩, hx.2.1⟩, fun hx => ⟨hx.1.1, hx.2, hx.1.2⟩⟩
      rw [h1]
      exact (hK.isCompact.of_isClosed_subset hcl sdiff_subset).inter_right hE.isClosed_disc
    have hX : IsCurveDiagram M (K ∩ (E \ J)) := hK.inter_of_isOpen hEo hXc
    have hXM : ∀ x ∈ K ∩ (E \ J), x ∉ M := fun x hx hxM => by
      have h1 : x ∈ K₀ ∩ (E \ J) := hXeq ▸ hx
      exact notMem_empty x (hEM ▸ (⟨⟨h1.1, h1.2.1⟩, hxM⟩ : x ∈ K₀ ∩ E ∩ M))
    have hXcr : ∀ q, ¬ IsCrossing M (K ∩ (E \ J)) q := by
      rintro q ⟨hq, hqM, hqc⟩
      have h1 : PlanarAt K₀ q cross := hqc.of_inter_eq hEo hq.2 (by
        rw [inter_assoc, inter_self, hXeq])
      exact notMem_empty q (hc ▸ (⟨hEB hq.2.1, hqM, h1⟩ : q ∈ tangleCrossings M B Γ K₀))
    obtain ⟨𝒞, -, hun, -, h𝒞⟩ := hX.exists_finite_simple_curves hXcr
    have hpX : p ∈ K ∩ (E \ J) := hXeq ▸ ⟨hp.1, hp.2, hpJ⟩
    rw [← hun] at hpX
    obtain ⟨C, hC, -⟩ := hpX
    have hCX : C ⊆ K ∩ (E \ J) := hun ▸ subset_sUnion_of_mem hC
    rcases h𝒞 C hC with ⟨hCM, γ, hγ, rfl⟩ | ⟨γ, -, rfl, hγ0, -⟩
    · refine hinner (range γ) ⟨⟨γ, hγ.continuous, hγ.injective, rfl⟩, fun x hx => ?_, hCM⟩
        fun x hx => (hCX hx).2
      have h1 : x ∈ K₀ ∩ (E \ J) := hXeq ▸ hCX hx
      exact ⟨h1.1, hEB h1.2.1⟩
    · exact hXM _ (hCX (mem_range_self 0)) hγ0
  · exact (h.crosses x ⟨hx.1.1, hx.2⟩ hxF).of_inter_eq hJcl.isOpen_compl hx.1.2 hloc rfl
  · refine hK.of_isClosed_diff sdiff_subset hcl ?_
    have h1 : K \ (K \ J) = J := by
      ext x
      exact ⟨fun hx => by_contra fun hxJ => hx.2 ⟨hx.1, hxJ⟩, fun hx => ⟨hJK hx, fun h' => h'.2 hx⟩⟩
    rw [h1]
    exact hJcl
  · ext x
    constructor
    · rintro ⟨⟨hxK, hxJ⟩, hxB⟩
      have h1 : x ∈ K₀ ∩ (B \ Γ) := hKeq ▸ ⟨hxK, hxB⟩
      exact ⟨⟨h1.1, hxJ⟩, hxB⟩
    · rintro ⟨⟨hxK, hxJ⟩, hxB⟩
      have h1 : x ∈ K ∩ (B \ Γ) := hKeq.symm ▸ ⟨hxK, hxB⟩
      exact ⟨⟨h1.1, hxJ⟩, hxB⟩
  · -- no new crossing
    refine eq_empty_of_forall_notMem fun q hq => ?_
    obtain ⟨hqB, hqM, hqc⟩ := hq
    have hqK : q ∈ K₀ \ J := hqc.mem_of_zero_mem (Or.inl Complex.zero_re)
    have h1 : PlanarAt K₀ q cross := hqc.of_inter_eq hJcl.isOpen_compl hqK.2 hloc.symm
    exact notMem_empty q (hc ▸ (⟨hqB, hqM, h1⟩ : q ∈ tangleCrossings M B Γ K₀))
  · -- one loop less
    refine ncard_lt_ncard ⟨fun J' hJ' => ⟨hJ'.1, fun x hx => ⟨(hJ'.2.1 hx).1.1, (hJ'.2.1 hx).2⟩,
      hJ'.2.2⟩, fun hsub => ?_⟩ hfin
    obtain ⟨γ, -, -, hγ⟩ := hJ.1
    have hx : γ 1 ∈ J := hγ ▸ mem_range_self 1
    exact ((hsub hJ).2.1 hx).1.2 hx
  · -- the rest of a diagram
    have hKA : IsClosed (K₀ ∪ A) := hd.isCompact.isClosed
    have hJA : ∀ x ∈ J, x ∉ A := fun x hx hxA =>
      notMem_empty x (hA ▸ (⟨hxA, hJB hx⟩ : x ∈ A ∩ (B \ Γ)))
    have h1 : K₀ \ J ∪ A = (K₀ ∪ A) ∩ Wᶜ := by
      ext x
      constructor
      · rintro (hx | hx)
        · exact ⟨Or.inl hx.1, (hdiff₀ ▸ hx : x ∈ K₀ ∩ Wᶜ).2⟩
        · exact ⟨Or.inr hx, fun hxW => notMem_empty x (hA ▸ (⟨hx, hWB hxW⟩ : x ∈ A ∩ (B \ Γ)))⟩
      · rintro ⟨hx | hx, hxW⟩
        · exact Or.inl ⟨hx, fun hxJ => hxW (hJW hxJ)⟩
        · exact Or.inr hx
    have h2 : (K₀ ∪ A) \ (K₀ \ J ∪ A) = J := by
      ext x
      constructor
      · rintro ⟨hx | hx, hx'⟩
        · exact by_contra fun hxJ => hx' (Or.inl ⟨hx, hxJ⟩)
        · exact absurd (Or.inr hx) hx'
      · intro hx
        refine ⟨Or.inl (hJK₀ hx), ?_⟩
        rintro (hx' | hx')
        · exact hx'.2 hx
        · exact hJA x hx hx'
    refine hd.of_isClosed_diff (union_subset (sdiff_subset.trans subset_union_left)
      subset_union_right) ?_ ?_
    · rw [h1]
      exact hKA.inter hWo.isClosed_compl
    · rw [h2]
      exact hJcl

end MarkedSurface
