/-
The U-turn, the teardrop and the arc across the strip as tangle diagrams.
-/
import Canon.Skein.TangleMonoid
import Canon.Lemmas.Skein.TangleStack
import Canon.Lemmas.Skein.TangleDiagram.ArchPair

/-!
# Three tangles and their diagrams

The empty tangle stands in diagram position.
The U-turn of the half-plane and the straight arc across the strip stand in diagram position;
the teardrop of the half-plane, which comes back to the boundary point that it left, does not,
since its projection has a double point on the boundary.  The boundary of the half-plane is
connected, so the two ends of the U-turn lie on one boundary edge, and the two ends of the arc
across the strip lie on different boundary edges.

## Main statements

* `Skein.isInDiagramPosition_empty`, `Skein.isInDiagramPosition_uTurn`,
  `Skein.isInDiagramPosition_stripTangle`: the empty tangle, the U-turn and the arc across the
  strip stand in diagram position.
* `Skein.coreDoublePoints_uTurn`, `Skein.coreDoublePoints_stripPath`: the U-turn and the arc
  across the strip have no double point.
* `Skein.not_isInDiagramPosition_teardrop`: the teardrop does not.
* `Skein.fst_image_uTurnTangle_inter_boundary`, `Skein.fst_image_stripTangle_inter_boundary`:
  the boundary points of the two diagrams.
* `Skein.connectedSpace_boundary_halfPlane`, `Skein.mk_stripPath_zero_ne`: the boundary edges.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

open HalfPlaneBoundary

variable {L : Type*}

/-! ### The empty tangle -/

section Empty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S}

/-- The empty tangle stands in diagram position. -/
theorem isInDiagramPosition_empty : (StatedTangle.empty I X L).IsInDiagramPosition := by
  refine ⟨0, 0, fun i => i.elim0, fun j => j.elim0, fun j => j.elim0,
    ⟨TangleStack.isTangleParam_empty, fun i => i.elim0, fun j => j.elim0, ?_, ?_, ?_⟩, ?_⟩
  · rintro (i | j)
    · exact i.elim0
    · exact j.elim0
  · refine finite_empty.subset ?_
    rintro z ⟨κ, -⟩
    rcases κ with i | j
    · exact i.elim0
    · exact j.elim0
  · rintro (i | j)
    · exact i.elim0
    · exact j.elim0
  · refine Prod.ext ?_ ?_
    · change (∅ : Set (S × ℝ)) = _
      ext x
      simp only [bandSystemSet, bandSet, arcBandSet, mem_empty_iff_false, mem_union,
        mem_ofPred_eq, mem_iUnion, false_iff, not_or, not_exists]
      exact ⟨fun i => i.elim0, fun j => j.elim0⟩
    · change (fun _ : L => (∅ : Set (S × ℝ))) = _
      funext l
      ext x
      simp only [bandEnds, mem_empty_iff_false, mem_ofPred_eq, false_iff, not_exists]
      exact fun j => j.elim0

end Empty

/-! ### The U-turn -/

section UTurn

variable {h₀ h₁ : ℝ}

/-- The band of the U-turn of the half-plane stands in diagram position: its shadow is an
embedded arc. -/
theorem isDiagramPosition_uTurn (hh : 1 < |h₀ - h₁|) :
    IsDiagramPosition (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (arch id) (fun t => h₀ + (h₁ - h₀) * t) (1 / 2)) := by
  refine isDiagramPosition_verticalArcs (γ := fun _ => arch id)
    (η := fun _ t => h₀ + (h₁ - h₀) * t) (r := fun _ => 1 / 2) _ (isTangleParam_uTurn hh)
    ?_ ?_ ?_
  · intro j t ht
    exact mfderivWithin_arch_ne_zero contDiff_id ht (Or.inr (by simp))
  · refine finite_empty.subset ?_
    rintro z ⟨j, j', t, ht, t', ht', hne, hz, hz'⟩
    exact hne (Prod.ext (Subsingleton.elim _ _) (injective_arch_id (hz.trans hz'.symm)))
  · intro j j' t ht t' ht' hne heq
    exact absurd (Prod.ext (Subsingleton.elim _ _) (injective_arch_id heq)) hne

/-- The U-turn tangle of the half-plane stands in diagram position. -/
theorem isInDiagramPosition_uTurn (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : L) :
    (uTurnTangle h₀ h₁ hh ε₀ ε₁).IsInDiagramPosition :=
  ⟨0, 1, _, _, _, isDiagramPosition_uTurn hh, rfl⟩

/-- The shadow of the core of the U-turn has no double point. -/
theorem coreDoublePoints_uTurn :
    coreDoublePoints (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (arch id) (fun t => h₀ + (h₁ - h₀) * t) (1 / 2)) = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro z ⟨κ, κ', t, ht, t', ht', hne, hz, hz'⟩
  rcases κ with i | j
  · exact i.elim0
  rcases κ' with i' | j'
  · exact i'.elim0
  have e : arch id t = arch id t' := hz.trans hz'.symm
  exact hne (Prod.ext (congrArg Sum.inr (Subsingleton.elim _ _)) (injective_arch_id e))

/-- The diagram of the U-turn has the two boundary points `(0, 0)` and `(0, 1)`. -/
theorem fst_image_uTurnTangle_inter_boundary (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : L) :
    Prod.fst '' (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.1 ∩ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) =
      {bpt 0, bpt 1} := by
  change Prod.fst '' bandSystemSet (fun i : Fin 0 => i.elim0)
    (fun _ : Fin 1 => verticalBand (arch id) (fun t => h₀ + (h₁ - h₀) * t) (1 / 2)) ∩ _ = _
  rw [(isTangleParam_uTurn hh).fst_image_inter_boundary]
  ext z
  simp only [mem_range, Prod.exists, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨j, b, rfl⟩
    cases b
    · exact Or.inl (arch_zero id)
    · exact Or.inr (arch_one id)
  · rintro (rfl | rfl)
    · exact ⟨0, false, arch_zero id⟩
    · exact ⟨0, true, arch_one id⟩

end UTurn

/-- The boundary line of the half-plane is connected: the half-plane has one boundary edge. -/
theorem connectedSpace_boundary_halfPlane :
    ConnectedSpace ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) := by
  have hmem : ∀ u : ℝ, bpt u ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := fun u =>
    (Manifold.mem_boundary_euclideanHalfSpace_iff _).2 (bpt_val_zero u)
  have hsurj : Function.Surjective fun u : ℝ =>
      (⟨bpt u, hmem u⟩ : (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) := by
    rintro ⟨z, hz⟩
    exact ⟨z.1 1, Subtype.ext (eq_bpt ((Manifold.mem_boundary_euclideanHalfSpace_iff _).1 hz)).symm⟩
  exact hsurj.connectedSpace (continuous_bpt.subtype_mk hmem)

/-! ### The teardrop -/

section Teardrop

/-- The points of the teardrop tangle: those over a point of the teardrop curve whose height
differs from the parameter of the point by at most `1 / 4`. -/
theorem mem_teardropTangle_iff (ε₀ ε₁ : L) (p : EuclideanHalfSpace 2 × ℝ) :
    p ∈ (teardropTangle ε₀ ε₁).1.1 ↔
      ∃ t ∈ Icc (0 : ℝ) 1, p.1 = arch teardropCoord t ∧ |p.2 - t| ≤ 1 / 4 := by
  rw [teardropTangle, arcTangle_bands, image_verticalBand_bandRect _ _ (by norm_num)]
  simp

/-- The boundary point `(0, 0)` is a double point of the teardrop tangle: the tangle passes
over it at the heights `0` and `1`, and not at the height `1 / 2`. -/
theorem arch_teardropCoord_zero_mem_doublePoints (ε₀ ε₁ : L) :
    arch teardropCoord 0 ∈ (teardropTangle ε₀ ε₁).doublePoints := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨0, 1 / 2, 1, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact (mem_teardropTangle_iff ε₀ ε₁ _).2 ⟨0, h0, rfl, by norm_num⟩
  · intro hmem
    obtain ⟨t, ht, e, hle⟩ := (mem_teardropTangle_iff ε₀ ε₁ _).1 hmem
    rw [abs_le] at hle
    rcases arch_teardropCoord_eq h0 ht e with rfl | ⟨-, rfl⟩ | ⟨h01, -⟩
    · norm_num at hle
    · norm_num at hle
    · norm_num at h01
  · exact (mem_teardropTangle_iff ε₀ ε₁ _).2
      ⟨1, h1, arch_teardropCoord_zero_eq_one, by norm_num⟩

/-- The double point `(0, 0)` of the teardrop tangle is a boundary point of the half-plane. -/
theorem arch_teardropCoord_zero_mem_boundary :
    arch teardropCoord 0 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
  (arch_mem_boundary_iff teardropCoord (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl)

/-- The teardrop tangle of the half-plane leaves the boundary point `(0, 0)` and comes back to
it at another height: its projection has a double point on the boundary, so it does not stand
in diagram position. -/
theorem not_isInDiagramPosition_teardrop (ε₀ ε₁ : L) :
    ¬ (teardropTangle ε₀ ε₁).IsInDiagramPosition := fun hT =>
  hT.notMem_boundary_of_mem_doublePoints (arch_teardropCoord_zero_mem_doublePoints ε₀ ε₁)
    arch_teardropCoord_zero_mem_boundary

end Teardrop

/-! ### The arc across the strip -/

section Strip

variable {h₀ h₁ r : ℝ}

/-- The band of the arc across the strip stands in diagram position: its shadow is a straight
segment. -/
theorem isDiagramPosition_stripPath (hr : 0 < r) :
    IsDiagramPosition ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand stripPath (fun t => h₀ + (h₁ - h₀) * t) r) := by
  refine isDiagramPosition_verticalArcs (γ := fun _ => stripPath)
    (η := fun _ t => h₀ + (h₁ - h₀) * t) (r := fun _ => r) _ (isTangleParam_stripPath hr _)
    ?_ ?_ ?_
  · intro j t ht
    exact mfderivWithin_stripPath_ne_zero ht
  · refine finite_empty.subset ?_
    rintro z ⟨j, j', t, ht, t', ht', hne, hz, hz'⟩
    exact hne (Prod.ext (Subsingleton.elim _ _) (injOn_stripPath ht ht' (hz.trans hz'.symm)))
  · intro j j' t ht t' ht' hne heq
    exact absurd (Prod.ext (Subsingleton.elim _ _) (injOn_stripPath ht ht' heq)) hne

/-- The arc across the strip stands in diagram position. -/
theorem isInDiagramPosition_stripTangle (hr : 0 < r) (ε₀ ε₁ : L) :
    (stripTangle h₀ h₁ r hr ε₀ ε₁).IsInDiagramPosition :=
  ⟨0, 1, _, _, _, isDiagramPosition_stripPath hr, rfl⟩

/-- The shadow of the core of the arc across the strip has no double point. -/
theorem coreDoublePoints_stripPath :
    coreDoublePoints (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand stripPath (fun t => h₀ + (h₁ - h₀) * t) r) = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro z ⟨κ, κ', t, ht, t', ht', hne, hz, hz'⟩
  rcases κ with i | j
  · exact i.elim0
  rcases κ' with i' | j'
  · exact i'.elim0
  have e : stripPath t = stripPath t' := hz.trans hz'.symm
  exact hne (Prod.ext (congrArg Sum.inr (Subsingleton.elim _ _)) (injOn_stripPath ht ht' e))

/-- The diagram of the arc across the strip has two boundary points, the ends of the straight
path. -/
theorem fst_image_stripTangle_inter_boundary (hr : 0 < r) (ε₀ ε₁ : L) :
    Prod.fst '' (stripTangle h₀ h₁ r hr ε₀ ε₁).1.1 ∩
        ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) = {stripPath 0, stripPath 1} := by
  change Prod.fst '' bandSystemSet (fun i : Fin 0 => i.elim0)
    (fun _ : Fin 1 => verticalBand stripPath (fun t => h₀ + (h₁ - h₀) * t) r) ∩ _ = _
  rw [(isTangleParam_stripPath hr _).fst_image_inter_boundary]
  ext z
  simp only [mem_range, Prod.exists, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨j, b, rfl⟩
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, false, rfl⟩
    · exact ⟨0, true, rfl⟩

/-- The two ends of the straight path across the strip lie on different boundary edges of the
strip. -/
theorem mk_stripPath_zero_ne
    (h0 : stripPath 0 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
    (h1 : stripPath 1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) :
    ConnectedComponents.mk
        (⟨stripPath 0, h0⟩ : ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ≠
      ConnectedComponents.mk ⟨stripPath 1, h1⟩ := by
  intro h
  apply connectedComponentIn_boundary_strip_ne
  rw [connectedComponentIn_eq_image h0, connectedComponentIn_eq_image h1,
    ConnectedComponents.coe_eq_coe.1 h]

end Strip

end Skein
