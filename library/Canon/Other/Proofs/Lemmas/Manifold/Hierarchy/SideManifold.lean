import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.HalfCharts
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Lemmas.Manifold.LocalExtremum
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Torus
import Canon.Other.Proofs.Manifold.Orientation
import Canon.Other.Proofs.Manifold.TopologicalOrientation

/-!
# A compact side as a manifold with boundary

The side `0 ≤ h` of a compact side is a compact smooth manifold with boundary, the edge, smoothly
included, with retractions smooth within the side; it is orientable when the ambient manifold is.

## Main results

* `Canon.Chartwise.IsCompactSide.exists_sideManifold`
* `Canon.Chartwise.IsCompactSide.isOrientableManifold`
* `Canon.Chartwise.nonempty_orientation_side`: an orientation of the manifold orients the side.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

omit [IsManifold (𝓡 3) ∞ N] in
/-- The interior of a compact side is the open side. -/
theorem IsCompactSide.interior_eq (hh : IsCompactSide h) :
    interior {x | 0 ≤ h x} = {x | 0 < h x} := by
  refine Subset.antisymm (fun x hx => ?_) (interior_maximal (fun x (hx : 0 < h x) => hx.le)
    hh.isOpen_pos)
  refine lt_of_le_of_ne (show x ∈ {y | 0 ≤ h y} from interior_subset hx)
    fun h0 => hh.regular x h0.symm ?_
  have hmin : IsLocalMin h x := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hx] with y hy
    exact h0 ▸ hy
  exact hmin.mfderiv_eq_zero

omit [IsManifold (𝓡 3) ∞ N] in
/-- Round each point of a compact side there is a chart in which the side is the upper half. -/
theorem IsCompactSide.exists_halfChart [IsManifold (𝓡 3) ∞ N] (hh : IsCompactSide h) {x : N}
    (hx : 0 ≤ h x) :
    ∃ e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)), x ∈ e.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target ∧
      ∀ y ∈ e.source, 0 ≤ h y ↔ 0 ≤ e y 0 := by
  rcases hx.lt_or_eq with hx | hx
  · set c := chartAt (EuclideanSpace ℝ (Fin 3)) x
    have hO : IsOpen (c.source ∩ c ⁻¹' {z | c x 0 - 1 < z 0} ∩ {y | 0 < h y}) :=
      (c.continuousOn.isOpen_inter_preimage c.open_source
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))).inter hh.isOpen_pos
    set c' := c.restrOpen _ hO
    have hsrc : c'.source ⊆ c ⁻¹' {z | c x 0 - 1 < z 0} ∩ {y | 0 < h y} :=
      fun y hy => ⟨hy.2.1.2, hy.2.2⟩
    set d : EuclideanSpace ℝ (Fin 3) := (1 - c x 0) • EuclideanSpace.single 0 1
    refine ⟨c'.trans (Homeomorph.addRight d).toOpenPartialHomeomorph,
      by simp [c', c, hx], ?_, ?_, fun y hy => ?_⟩
    · refine ((contDiff_id.add contDiff_const).contMDiff.comp_contMDiffOn
        ((contMDiffOn_chart (x := x)).mono fun y hy => hy.1.1)).congr fun y _ => rfl
    · refine ((contMDiffOn_chart_symm (x := x)).comp
        (contDiff_id.add contDiff_const).contMDiff.contMDiffOn fun z hz => hz.2.1).congr
          fun z _ => rfl
    · obtain ⟨h1, h2⟩ := hsrc hy.1
      refine iff_of_true h2.le ?_
      have h1' : c x 0 - 1 < c y 0 := h1
      show 0 ≤ (c y + d) 0
      simp [d]
      linarith
  · obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x v ≠ (0 : ℝ) := by
      by_contra! hall
      exact hh.regular x hx.symm (ContinuousLinearMap.ext hall)
    obtain ⟨ψ, hxψ, -, hψ, hψs, hψs'⟩ :=
      exists_levelCoordinates isOpen_univ hh.contMDiff.contMDiffOn (mem_univ x) hv
    let L : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p => !₂[p.2, p.1.re, p.1.im]
        invFun := fun z => (⟨z 1, z 2⟩, z 0)
        map_add' := fun p q => by ext i; fin_cases i <;> simp
        map_smul' := fun c p => by ext i; fin_cases i <;> simp
        left_inv := fun p => by simp
        right_inv := fun z => by ext i; fin_cases i <;> simp }
    refine ⟨ψ.transHomeomorph L.toHomeomorph, hxψ, L.contDiff.contMDiff.comp_contMDiffOn hψs,
      hψs'.comp L.symm.contDiff.contMDiff.contMDiffOn fun z hz => hz, fun y hy => ?_⟩
    show _ ↔ 0 ≤ (L (ψ y)) 0
    simp [L, hψ y hy]

/-- A compact side is a smooth manifold with boundary, the edge, and inclusion and any retraction
to it, within the side, are smooth. -/
theorem IsCompactSide.exists_sideManifold (hh : IsCompactSide h) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x},
      IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x} ∧
      ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ h x} → N) ∧
      manifoldBoundary 3 {x // 0 ≤ h x} = {x : {x // 0 ≤ h x} | h x = 0} ∧
      ∀ r : N → {x // 0 ≤ h x}, (∀ x : {x // 0 ≤ h x}, r x = x) →
        ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ h x} := by
  obtain ⟨cs, hM, hval, hint, hinv⟩ := exists_isManifold_of_halfCharts (I := 𝓡 3)
    (L := {x | 0 ≤ h x}) (n := 3) fun x hx => hh.exists_halfChart hx
  refine ⟨cs, hM, hval, ?_, hinv⟩
  ext x
  show x ∈ manifoldBoundary 3 {x | 0 ≤ h x} ↔ h x.1 = 0
  rw [manifoldBoundary_eq_boundary, ← ModelWithCorners.compl_interior, mem_compl_iff,
    show x ∈ (𝓡∂ 3).interior {x | 0 ≤ h x} ↔ (x : N) ∈ interior {x | 0 ≤ h x} from hint x,
    hh.interior_eq]
  exact ⟨fun h' => le_antisymm (not_lt.1 h') x.2, fun h' => not_lt.2 h'.le⟩

/-- A compact side in an orientable manifold is orientable. -/
theorem IsCompactSide.isOrientableManifold [SecondCountableTopology N] [T2Space N]
    (hh : IsCompactSide h) (hN : IsOrientableManifold 3 N) :
    IsOrientableManifold 3 {x // 0 ≤ h x} := by
  obtain ⟨cs, hM, -, hbd, -⟩ := hh.exists_sideManifold
  have : SecondCountableTopology {x // 0 ≤ h x} :=
    IsEmbedding.subtypeVal.secondCountableTopology
  rcases isEmpty_or_nonempty {x // 0 ≤ h x} with he | ⟨⟨x₀⟩⟩
  · exact ⟨isTopologicalManifoldWithBoundary_of_chartedSpace, ∅, fun x => (he.false x).elim,
      by simp⟩
  classical
  let r : N → {x // 0 ≤ h x} := fun y => if hy : 0 ≤ h y then ⟨y, hy⟩ else x₀
  have hr : ∀ {y}, 0 < h y → (r y : N) = y := fun hy => congrArg Subtype.val (dif_pos hy.le)
  let ι : OpenPartialHomeomorph {x // 0 ≤ h x} N :=
    { toFun := Subtype.val
      invFun := r
      source := {x | 0 < h x}
      target := {y | 0 < h y}
      map_source' := fun x hx => hx
      map_target' := fun y hy => show 0 < h (r y) by rwa [hr hy]
      left_inv' := fun x hx => Subtype.ext (hr hx)
      right_inv' := fun y hy => hr hy
      open_source := hh.isOpen_pos.preimage continuous_subtype_val
      open_target := hh.isOpen_pos
      continuousOn_toFun := continuous_subtype_val.continuousOn
      continuousOn_invFun := by
        rw [IsEmbedding.subtypeVal.isInducing.continuousOn_iff]
        exact continuousOn_id.congr fun y hy => hr hy }
  refine isOrientableManifold_of_partialHomeomorph
    isTopologicalManifoldWithBoundary_of_chartedSpace hN ι fun x hx => ?_
  refine lt_of_le_of_ne x.2 fun h0 => ?_
  exact (hbd.symm.subset (show x ∈ {x : {x // 0 ≤ h x} | h x = 0} from h0.symm) :) hx

/-- An orientation of the manifold orients a side manifold smoothly included in it with smooth
retractions. -/
theorem nonempty_orientation_side [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}]
    [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}] (o : ManifoldOrientation (𝓡 3) N)
    (hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ h x} → N))
    (hinv : ∀ r : N → {x // 0 ≤ h x}, (∀ x : {x // 0 ≤ h x}, r x = x) →
      ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ h x}) :
    Nonempty (ManifoldOrientation (𝓡∂ 3) {x // 0 ≤ h x}) := by
  classical
  refine ⟨o.comap Subtype.val (hval.of_le (by simp)) fun x => ?_⟩
  let r : N → {x // 0 ≤ h x} := fun y => if hy : 0 ≤ h y then ⟨y, hy⟩ else x
  have hr : ∀ y : {x // 0 ≤ h x}, r y = y := fun y => dif_pos y.2
  have hd := ((hinv r hr).mdifferentiableOn (by simp) x x.2).hasMFDerivWithinAt.comp x
    (hval.mdifferentiableAt (by simp) (x := x)).hasMFDerivAt.hasMFDerivWithinAt (s := univ)
    fun y _ => y.2
  have hid : HasMFDerivAt (𝓡∂ 3) (𝓡∂ 3) (r ∘ Subtype.val) x
      (ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ 3) x)) :=
    (hasMFDerivAt_id x).congr_of_eventuallyEq (Eventually.of_forall hr)
  have he := hasMFDerivAt_unique (hasMFDerivWithinAt_univ.1 hd) hid
  have hinj : Function.Injective (differential (𝓡∂ 3) (𝓡 3) (Subtype.val : {x // 0 ≤ h x} → N) x) :=
    Function.LeftInverse.injective fun v => DFunLike.congr_fun he v
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

end Canon.Chartwise
