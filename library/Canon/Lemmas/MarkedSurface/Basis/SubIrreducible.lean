/-
A part of an irreducible diagram is irreducible.
-/
import Canon.MarkedSurface.Lamination
import Canon.Lemmas.MarkedSurface.CircleOnLine
import Canon.Lemmas.MarkedSurface.Crossings
import Canon.Lemmas.MarkedSurface.DiskTangle.Arcs
import Canon.Lemmas.MarkedSurface.DiskTangle.DiskOpen
import Canon.Lemmas.MarkedSurface.DiskTangle.InnermostLoop
import Canon.Lemmas.MarkedSurface.SimpleCurves

/-!
# A part of an irreducible diagram is irreducible

Let `K` be a curve diagram without crossings on a marked surface.  It is a finite union of
curves: simple closed curves off the marked points and simple arcs between marked points
(`MarkedSurface.IsCurveDiagram.exists_finite_simple_curves`).  Each curve is compact, connected
off the marked points, the closure of its part off the marked points, and a Jordan curve when at
most one marked point lies on it (`MarkedSurface.IsCurveDiagram.exists_finite_curves`).

Let `B` be a closed disc with at most one marked point whose boundary circle lies on `K`.  The
circle is one of the curves of `K`, because it is open and closed in `K` off the marked points.
So some curves of `K` lie in `B`; they are Jordan curves, and in plane coordinates of `B` each
bounds a closed disc.  One of these discs, `E`, is minimal.  A curve of `K` that meets `E` off
the boundary circle `X` of `E` lies in `E`, since it does not cross `X` and the interior of `E`
is open; it would bound a smaller disc.  So `K` meets `E` in `X` only, and `K` can be reduced:
`X` is a loop that bounds a disc without marked points, or with one marked point off `X`, or `K`
has a monogon (`MarkedSurface.IsCurveDiagram.exists_reduction_of_isDisk`).

Hence a disc that reduces a part of an irreducible diagram would reduce the diagram, and a
part of an irreducible diagram which is open in it off the marked points is irreducible
(`MarkedSurface.IsIrreducible.of_subset`).

## Main results

* `Jordan.IsJordanCurve.cell_subset_cell`: a Jordan curve in the closed cell of another bounds a
  closed cell in that cell.
* `MarkedSurface.IsCurveDiagram.exists_finite_curves`: the curves of a diagram without
  crossings.
* `MarkedSurface.IsCurveDiagram.exists_reduction_of_isDisk`: a diagram without crossings that
  contains the boundary circle of a disc with at most one marked point can be reduced.
* `MarkedSurface.IsIrreducible.of_subset`: a part of an irreducible diagram is irreducible.
-/

open scoped Manifold ContDiff
open Set Topology Metric

namespace Jordan

/-- A Jordan curve in the closed cell of a Jordan curve `J` bounds a closed cell contained in
the closed cell of `J`; the two curves may touch. -/
theorem IsJordanCurve.cell_subset_cell {J K : Set ℂ} (hJ : IsJordanCurve J)
    (hK : IsJordanCurve K) (h : K ⊆ cell J) : cell K ⊆ cell J := by
  obtain ⟨R, hR⟩ := (hJ.isCompact.union hK.isCompact).isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨a, ha⟩ := nonempty_compl_closedBall (0 : ℂ) R
  have haJ : a ∈ outside J := compl_closedBall_subset_outside (subset_union_left.trans hR) ha
  have haK : a ∈ outside K := compl_closedBall_subset_outside (subset_union_right.trans hR) ha
  have hout : outside J ⊆ outside K :=
    subset_outside_of_isPreconnected (isPreconnected_outside hJ.isCompact)
      ((disjoint_cell_outside J).symm.mono_right h) haJ haK
  intro x hx
  by_contra hxJ
  have hxo : x ∈ outside J :=
    (mem_inside_or_mem_outside fun h' => hxJ (Or.inr h')).resolve_left fun h' => hxJ (Or.inl h')
  exact (disjoint_cell_outside K).le_bot ⟨hx, hout hxo⟩

/-- Two Jordan curves with the same closed cell are equal. -/
theorem IsJordanCurve.eq_of_cell_eq {J K : Set ℂ} (hJ : IsJordanCurve J) (hK : IsJordanCurve K)
    (h : cell J = cell K) : J = K := by
  rw [← hJ.frontier_inside, ← hK.frontier_inside, ← hJ.interior_cell, ← hK.interior_cell, h]

end Jordan

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S}

/-! ### The curves of a diagram without crossings -/

/-- **The curves of a diagram without crossings.**  A curve diagram without crossings is a
finite union of sets, any two of which meet at most in marked points, each of which is compact,
connected off the marked points, contained in the closure of its part off the marked points,
and a Jordan curve if at most one marked point lies on it. -/
theorem IsCurveDiagram.exists_finite_curves {K : Set S} (hK : IsCurveDiagram M K)
    (hc : ∀ p, ¬ IsCrossing M K p) :
    ∃ 𝒞 : Set (Set S), 𝒞.Finite ∧ ⋃₀ 𝒞 = K ∧
      (∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' → C ∩ C' ⊆ M) ∧
      ∀ C ∈ 𝒞, IsCompact C ∧ IsConnected (C \ M) ∧ C ⊆ closure (C \ M) ∧
        ((C ∩ M).Subsingleton → Jordan.IsJordanCurve C) := by
  obtain ⟨𝒞, hfin, hU, hd, hmem⟩ := hK.exists_finite_simple_curves hc
  refine ⟨𝒞, hfin, hU, hd, fun C hC => ?_⟩
  rcases hmem C hC with ⟨hCM, γ, hγ, rfl⟩ | ⟨γ, hγ, rfl, h0, h1, hint, hinj⟩
  · -- a simple closed curve off the marked points
    have hdiff : range γ \ M = range γ :=
      sdiff_eq_left.2 (disjoint_iff_inter_eq_empty.2 hCM)
    rw [hdiff]
    exact ⟨isCompact_range hγ.continuous, isConnected_range hγ.continuous, subset_closure,
      fun _ => ⟨γ, hγ.continuous, hγ.injective, rfl⟩⟩
  · -- a simple arc between marked points
    set g : ℝ → S := fun t => γ (projIcc 0 1 zero_le_one t) with hg
    have hgc : Continuous g := hγ.comp continuous_projIcc
    have hgval : ∀ t : unitInterval, g t = γ t := fun t => by
      rw [hg]
      exact congrArg γ (projIcc_val zero_le_one t)
    have hdiff : range γ \ M = g '' Ioo 0 1 := by
      ext x
      constructor
      · rintro ⟨⟨t, rfl⟩, hxM⟩
        have ht0 : t ≠ 0 := fun h => hxM (h ▸ h0)
        have ht1 : t ≠ 1 := fun h => hxM (h ▸ h1)
        exact ⟨t, ⟨lt_of_le_of_ne t.2.1 fun h => ht0 (Subtype.ext h.symm),
          lt_of_le_of_ne t.2.2 fun h => ht1 (Subtype.ext h)⟩, hgval t⟩
      · rintro ⟨t, ht, rfl⟩
        have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
        rw [show g t = γ ⟨t, ht'⟩ from hgval ⟨t, ht'⟩]
        refine ⟨mem_range_self _, hint _ (fun h => ?_) fun h => ?_⟩
        · exact ht.1.ne' (congrArg Subtype.val h)
        · exact ht.2.ne (congrArg Subtype.val h)
    have hsub : range γ ⊆ g '' Icc 0 1 := by
      rintro _ ⟨t, rfl⟩
      exact ⟨t, t.2, hgval t⟩
    refine ⟨isCompact_range hγ, ?_, ?_, fun hsing => ?_⟩
    · rw [hdiff]
      exact (isConnected_Ioo zero_lt_one).image g hgc.continuousOn
    · rw [hdiff]
      refine hsub.trans ?_
      rw [← closure_Ioo (zero_ne_one' ℝ)]
      exact image_closure_subset_closure_image hgc
    · exact isJordanCurve_range_of_loop hγ
        (hsing ⟨mem_range_self _, h0⟩ ⟨mem_range_self _, h1⟩) hinj

/-! ### A disc on a curve of a diagram reduces the diagram -/

/-- **A disc on a circle of a diagram without crossings reduces the diagram.**  Let `K` be a
curve diagram without crossings and `B` a closed disc with open interior which contains at most
one marked point and whose boundary circle lies on `K`.  Then one of the reductions applies to
`K`: a loop of `K` bounds a disc without marked points that misses the rest of `K` (U), or such
a disc with one marked point off the loop (P), or `K` has a monogon (M). -/
theorem IsCurveDiagram.exists_reduction_of_isDisk {K : Set S} (hK : IsCurveDiagram M K)
    (hline : ∀ p ∈ K, p ∉ M → PlanarAt K p {z | z.im = 0}) {B Γ : Set S} (hB : IsDisk B Γ)
    (hBo : IsOpen (B \ Γ)) (hΓK : Γ ⊆ K) (hBM : (B ∩ M).Subsingleton) :
    (∃ K', IsLoopRemoval M K K' ∅) ∨ (∃ K' q, IsLoopRemoval M K K' {q}) ∨ HasMonogon M K := by
  have hc : ∀ q, ¬ IsCrossing M K q := fun q hq => (hline q hq.1 hq.2.1).not_cross hq.2.2
  obtain ⟨𝒞, hfin, hU, hd, hmem⟩ := hK.exists_finite_curves hc
  have hΓB : Γ ⊆ B := hB.circle_subset_disc
  have hΓcl : IsClosed Γ := hB.isCompact_circle.isClosed
  have hsubK : ∀ Z ∈ 𝒞, Z ⊆ K := fun Z hZ => hU ▸ subset_sUnion_of_mem hZ
  have hcover : ∀ x ∈ K, ∃ Z ∈ 𝒞, x ∈ Z := fun x hx => by
    rw [← hU] at hx
    exact hx
  -- the circle contains one of the curves
  obtain ⟨Y, hY, hYΓ⟩ : ∃ Y ∈ 𝒞, Y ⊆ Γ := by
    -- a point of the circle that is not marked
    obtain ⟨x₀, hx₀Γ, hx₀M⟩ : ∃ x₀ ∈ Γ, x₀ ∉ M := by
      obtain ⟨f, hf, -, hfΓ⟩ := id hB
      have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
      have hm1 : ‖(-1 : ℂ)‖ = 1 := by rw [norm_neg, norm_one]
      set u : closedBall (0 : ℂ) 1 := ⟨1, mem_closedBall_zero_iff.2 h1.le⟩ with hu
      set v : closedBall (0 : ℂ) 1 := ⟨-1, mem_closedBall_zero_iff.2 hm1.le⟩ with hv
      have huΓ : f u ∈ Γ := hfΓ ▸ mem_image_of_mem f h1
      have hvΓ : f v ∈ Γ := hfΓ ▸ mem_image_of_mem f hm1
      by_cases huM : f u ∈ M
      · refine ⟨f v, hvΓ, fun hvM => ?_⟩
        have h2 := congrArg Subtype.val (hf.injective (hBM ⟨hΓB huΓ, huM⟩ ⟨hΓB hvΓ, hvM⟩))
        norm_num [hu, hv] at h2
      · exact ⟨f u, huΓ, huM⟩
    obtain ⟨Y, hY, hx₀Y⟩ := hcover x₀ (hΓK hx₀Γ)
    obtain ⟨-, hYconn, hYcl, -⟩ := hmem Y hY
    -- off the marked points the circle is open in the diagram
    have h1 : ∀ c ∈ Γ \ M, ∃ V : Set S, IsOpen V ∧ c ∈ V ∧ K ∩ V ⊆ Γ := fun c hc' =>
      hB.exists_isOpen_inter_subset hΓK hc'.1 (hline c (hΓK hc'.1) hc'.2)
    choose! V hVo hcV hKV using h1
    have hsub : Y \ M ⊆ Γ := by
      by_contra hne
      obtain ⟨y, hy, hyΓ⟩ := not_subset.1 hne
      have hcov : Y \ M ⊆ (⋃ c ∈ Γ \ M, V c) ∪ Γᶜ := fun w hw => by
        by_cases hwΓ : w ∈ Γ
        · exact Or.inl (mem_biUnion (⟨hwΓ, hw.2⟩ : w ∈ Γ \ M) (hcV w ⟨hwΓ, hw.2⟩))
        · exact Or.inr hwΓ
      obtain ⟨z, hz, hzu, hzv⟩ := hYconn.isPreconnected (⋃ c ∈ Γ \ M, V c) Γᶜ
        (isOpen_biUnion fun c hc' => hVo c hc') hΓcl.isOpen_compl hcov
        ⟨x₀, ⟨hx₀Y, hx₀M⟩, mem_biUnion (⟨hx₀Γ, hx₀M⟩ : x₀ ∈ Γ \ M) (hcV x₀ ⟨hx₀Γ, hx₀M⟩)⟩
        ⟨y, hy, hyΓ⟩
      obtain ⟨c, hc', hzc⟩ := mem_iUnion₂.1 hzu
      exact hzv (hKV c hc' ⟨hsubK Y hY hz.1, hzc⟩)
    exact ⟨Y, hY, hYcl.trans (closure_minimal hsub hΓcl)⟩
  -- the curves of the diagram in the disc are Jordan curves
  set 𝓛 : Set (Set S) := {X ∈ 𝒞 | X ⊆ B} with h𝓛
  have h𝓛fin : 𝓛.Finite := hfin.subset (sep_subset _ _)
  have h𝓛ne : 𝓛.Nonempty := ⟨Y, hY, hYΓ.trans hΓB⟩
  have hjordan : ∀ X ∈ 𝓛, Jordan.IsJordanCurve X := fun X hX =>
    (hmem X hX.1).2.2.2 (hBM.anti (inter_subset_inter_left M hX.2))
  -- plane coordinates of the disc
  obtain ⟨φ, ψ, hφc, hφi, hφB, -, hψc, hψi, hψmem, hφψ, hψφ, hopen⟩ :=
    hB.exists_plane_coordinates
  have hcurve : ∀ X ∈ 𝓛, Jordan.IsJordanCurve (ψ '' X) := by
    intro X hX
    obtain ⟨γ, hγ, hinj, rfl⟩ := hjordan X hX
    have hmemB : ∀ t, γ t ∈ B := fun t => hX.2 (mem_range_self t)
    exact ⟨ψ ∘ γ, hψc.comp_continuous hγ hmemB,
      fun s t hst => hinj (hψi (hmemB s) (hmemB t) hst), range_comp ψ γ⟩
  have hcellB : ∀ X ∈ 𝓛, Jordan.cell (ψ '' X) ⊆ closedBall 0 1 := by
    intro X hX
    have h1 : Jordan.cell (ψ '' X) ⊆ Jordan.cell (sphere (0 : ℂ) 1) := by
      refine (Jordan.isJordanCurve_sphere one_pos).cell_subset_cell (hcurve X hX) ?_
      rw [cell_sphere]
      rintro _ ⟨x, -, rfl⟩
      exact hψmem x
    rwa [cell_sphere] at h1
  have hφψimage : ∀ X ⊆ B, φ '' (ψ '' X) = X := fun X hXB => by
    rw [image_image]
    exact (image_congr fun x hx => hφψ x (hXB hx)).trans (image_id' X)
  -- a curve whose closed Jordan domain is minimal, and the disc that it bounds
  obtain ⟨X, hX, hmin⟩ := h𝓛fin.exists_minimalFor (fun X => Jordan.cell (ψ '' X)) 𝓛 h𝓛ne
  have hXK : X ⊆ K := hsubK X hX.1
  have hφX : φ '' (ψ '' X) = X := hφψimage X hX.2
  have hsub : Jordan.cell (ψ '' X) ⊆ closedBall 0 1 := hcellB X hX
  set D : Set S := φ '' Jordan.cell (ψ '' X) with hD
  have hDdisk : IsDisk D X := by
    have h1 := (isDisk_cell (hcurve X hX)).image_of_injOn (hφc.mono hsub) (hφi.mono hsub)
    rwa [hφX] at h1
  have hDB : D ⊆ B := by
    rw [← hφB]
    exact image_mono hsub
  have hXD : X ⊆ D := by
    rw [← hφX]
    exact image_mono (Jordan.subset_cell _)
  have hDcl : IsClosed D :=
    ((hcurve X hX).isCompact_cell.image_of_continuousOn (hφc.mono hsub)).isClosed
  have hdiff : D \ X = φ '' Jordan.inside (ψ '' X) := by
    ext x
    constructor
    · rintro ⟨⟨z, hz | hz, rfl⟩, hxX⟩
      · exact ⟨z, hz, rfl⟩
      · exact absurd (hφX ▸ mem_image_of_mem φ hz) hxX
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z, Or.inl hz, rfl⟩, fun hzX => ?_⟩
      have h1 : ψ (φ z) ∈ ψ '' X := mem_image_of_mem ψ hzX
      rw [hψφ z (hsub (Or.inl hz))] at h1
      exact (Jordan.disjoint_inside (ψ '' X)).le_bot ⟨hz, h1⟩
  have hDo : IsOpen (D \ X) := by
    rw [hdiff]
    refine hopen hBo _ (hcurve X hX).isOpen_inside ?_
    rw [← interior_closedBall (0 : ℂ) one_ne_zero, ← (hcurve X hX).interior_cell]
    exact interior_mono hsub
  -- the diagram meets the disc in its boundary circle only
  have hKD : K ∩ D ⊆ X := by
    rintro x ⟨hxK, hxD⟩
    by_contra hxX
    obtain ⟨Z, hZ, hxZ⟩ := hcover x hxK
    have hZX : Z ≠ X := fun h => hxX (h ▸ hxZ)
    obtain ⟨-, hZconn, hZcl, -⟩ := hmem Z hZ
    have hZdisj : ∀ y ∈ Z \ M, y ∉ X := fun y hy hyX =>
      hy.2 (hd Z hZ X hX.1 hZX ⟨hy.1, hyX⟩)
    -- the curve through the point meets the interior of the disc off the marked points
    have hmeet : ((Z \ M) ∩ (D \ X)).Nonempty := by
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 (hZcl hxZ) (D \ X) hDo ⟨hxD, hxX⟩
      exact ⟨y, hy2, hy1⟩
    -- so it lies in the disc
    have hZD : Z \ M ⊆ D := by
      by_contra hne
      obtain ⟨y, hy, hyD⟩ := not_subset.1 hne
      have hcov : Z \ M ⊆ D \ X ∪ Dᶜ := fun w hw => by
        by_cases hwD : w ∈ D
        · exact Or.inl ⟨hwD, hZdisj w hw⟩
        · exact Or.inr hwD
      obtain ⟨z, -, hzu, hzv⟩ := hZconn.isPreconnected (D \ X) Dᶜ hDo hDcl.isOpen_compl
        hcov hmeet ⟨y, hy, hyD⟩
      exact hzv hzu.1
    have hZD' : Z ⊆ D := hZcl.trans (closure_minimal hZD hDcl)
    have hZ𝓛 : Z ∈ 𝓛 := ⟨hZ, hZD'.trans hDB⟩
    -- and bounds a smaller disc
    have h1 : ψ '' Z ⊆ Jordan.cell (ψ '' X) := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hZD' hy
      rwa [hψφ w (hsub hw)]
    have h2 : Jordan.cell (ψ '' Z) ⊆ Jordan.cell (ψ '' X) :=
      (hcurve X hX).cell_subset_cell (hcurve Z hZ𝓛) h1
    have h3 : ψ '' X = ψ '' Z :=
      (hcurve X hX).eq_of_cell_eq (hcurve Z hZ𝓛) (Subset.antisymm (hmin hZ𝓛 h2) h2)
    apply hZX
    rw [← hφψimage Z hZ𝓛.2, ← h3, hφX]
  have hKDX : D ∩ (K \ X) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hxD, hxK, hxX⟩
    exact hxX (hKD ⟨hxK, hxD⟩)
  have hDM : (D ∩ M).Subsingleton := hBM.anti (inter_subset_inter_left M hDB)
  rcases hDM.eq_empty_or_singleton with hDM0 | ⟨q, hq⟩
  · -- the disc has no marked point: relation (U)
    exact Or.inl ⟨K \ X, D, X, hDdisk, (sdiff_union_of_subset hXK).symm, hKDX, hDM0,
      empty_inter X⟩
  · by_cases hqX : q ∈ X
    · -- the marked point lies on the circle: a monogon
      refine Or.inr (Or.inr ⟨D, X, {q} ∪ ⋃₀ (𝒞 \ {X}), q, hDdisk, ?_, ?_, ?_, hq, hqX⟩)
      · refine isClosed_singleton.union ?_
        rw [sUnion_eq_biUnion]
        exact (hfin.subset sdiff_subset).isClosed_biUnion fun Z hZ => (hmem Z hZ.1).1.isClosed
      · apply Subset.antisymm
        · intro x hx
          obtain ⟨Z, hZ, hxZ⟩ := hcover x hx
          by_cases hZX : Z = X
          · exact Or.inr (hZX ▸ hxZ)
          · exact Or.inl (Or.inr ⟨Z, ⟨hZ, hZX⟩, hxZ⟩)
        · rintro x ((hx | ⟨Z, hZ, hxZ⟩) | hx)
          · rw [mem_singleton_iff.1 hx]
            exact hXK hqX
          · exact hsubK Z hZ.1 hxZ
          · exact hXK hx
      · rintro x ⟨hxD, hx | ⟨Z, hZ, hxZ⟩⟩
        · exact hx
        · have hxX : x ∈ X := hKD ⟨hsubK Z hZ.1 hxZ, hxD⟩
          exact hq ▸ (⟨hxD, hd Z hZ.1 X hX.1 hZ.2 ⟨hxZ, hxX⟩⟩ : x ∈ D ∩ M)
    · -- the marked point lies off the circle: relation (P)
      exact Or.inr (Or.inl ⟨K \ X, q, D, X, hDdisk, (sdiff_union_of_subset hXK).symm, hKDX, hq,
        singleton_inter_eq_empty.2 hqX⟩)

/-! ### Parts of an irreducible diagram -/

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [SecondCountableTopology S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **A part of an irreducible diagram is irreducible.**  A curve diagram inside an irreducible
diagram `K` of a marked surface which is, off the marked points, a relatively open part of `K`
(a union of some of the curves of `K`) is irreducible: a disc that reduces the part has its
boundary circle on `K` and at most one marked point, so `K` could be reduced. -/
theorem IsIrreducible.of_subset (hSM : IsMarkedSurface I S M) {K C : Set S}
    (hK : IsIrreducible M K) (hC : IsCurveDiagram M C) (hCK : C ⊆ K)
    (hopen : ∃ U : Set S, IsOpen U ∧ C \ M = (K \ M) ∩ U) : IsIrreducible M C := by
  obtain ⟨hKd, hline, hKU, hKP, hKM⟩ := hK
  have key : ∀ {B Γ : Set S}, IsDisk B Γ → Γ ⊆ C → (B ∩ M).Subsingleton → False := by
    intro B Γ hB hΓ hBM
    rcases hKd.exists_reduction_of_isDisk hline hB (hB.isOpen_diff_of_isMarkedSurface hSM)
      (hΓ.trans hCK) hBM with ⟨K', h⟩ | ⟨K', q, h⟩ | h
    · exact hKU K' h
    · exact hKP K' q h
    · exact hKM h
  refine ⟨hC, fun p hp hpM => ?_, ?_, ?_, ?_⟩
  · -- off the marked points the part is the diagram near each of its points
    obtain ⟨U, hUo, hCU⟩ := hopen
    have hpU : p ∈ (K \ M) ∩ U := hCU ▸ (⟨hp, hpM⟩ : p ∈ C \ M)
    refine (hline p (hCK hp) hpM).of_inter_eq (hUo.inter hSM.finite.isClosed.isOpen_compl)
      (⟨hpU.2, hpM⟩ : p ∈ U ∩ Mᶜ) ?_
    ext x
    constructor
    · rintro ⟨hxK, hxU, hxM⟩
      have hx : x ∈ C \ M := hCU ▸ (⟨⟨hxK, hxM⟩, hxU⟩ : x ∈ (K \ M) ∩ U)
      exact ⟨hx.1, hxU, hxM⟩
    · rintro ⟨hxC, hx⟩
      exact ⟨hCK hxC, hx⟩
  · rintro K' ⟨B, Γ, hB, hCeq, -, hBM, -⟩
    exact key hB (hCeq ▸ subset_union_right) (hBM ▸ subsingleton_empty)
  · rintro K' p ⟨B, Γ, hB, hCeq, -, hBM, -⟩
    exact key hB (hCeq ▸ subset_union_right) (hBM ▸ subsingleton_singleton)
  · rintro ⟨B, Γ, K', p, hB, -, hCeq, -, hBM, -⟩
    exact key hB (hCeq ▸ subset_union_right) (hBM ▸ subsingleton_singleton)

end Surface

end MarkedSurface
