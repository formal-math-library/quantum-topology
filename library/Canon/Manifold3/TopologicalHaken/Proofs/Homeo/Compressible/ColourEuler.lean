/-
The number of bands of each colour of a built manifold.
-/
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.SingularHomology.EulerParts
import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.BlueprintAbsorb
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscEuler
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.InteriorMaps

/-!
# The Euler characteristics of the colours of a built manifold

The Euler characteristic of a colour is the sum over its labels less two for each pair of that
colour, and a label that bounds a ball has Euler characteristic two.  So the colours and the labels
determine the number of pairs of each colour.

## Main results

* `LowDimensionalTopology.IsBoundaryColouring.exists_isHomologyFinite`.
* `LowDimensionalTopology.Blueprint.IsBuilt.eulerCharacteristic_colour`.
* `LowDimensionalTopology.Blueprint.IsBallPart.eulerCharacteristic_eq_two`.
-/

open Set Metric Topology Function AlgebraicTopology
open Canon (manifoldBoundary manifoldInterior IsTopologicalManifoldWithBoundary)
open scoped Manifold

noncomputable section

namespace LowDimensionalTopology

/-- A colour of the boundary of a manifold is a surface. -/
theorem IsBoundaryColouring.isPlanarAt {K : Type} [TopologicalSpace K] {ι : Type*} [Finite ι]
    {col : ι → Set K} (hc : IsBoundaryColouring col) (hK : IsTopologicalManifoldWithBoundary 3 K)
    {j : ι} (x : col j) : Surface.IsPlanarAt x := by
  have hsub : col j ⊆ manifoldBoundary 3 K := (subset_iUnion col j).trans hc.iUnion_eq.le
  let e : (Subtype.val ⁻¹' col j : Set (manifoldBoundary 3 K)) ≃ₜ col j :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hsub x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact (Surface.isPlanarAt_homeomorph_iff e.symm).1
    ((Surface.isPlanarAt_subtype_iff (hc.isOpen_preimage j)).1
      (isPlanarAt_manifoldBoundary hK _))

/-- A colour of the boundary of a compact manifold has homology of finite type. -/
theorem IsBoundaryColouring.exists_isHomologyFinite {K : Type} [TopologicalSpace K] [CompactSpace K]
    {ι : Type*} [Finite ι] {col : ι → Set K} (hc : IsBoundaryColouring col)
    (hK : IsTopologicalManifoldWithBoundary 3 K) (j : ι) : ∃ N, IsHomologyFinite (col j) N := by
  have := hK.t2Space
  have : CompactSpace (col j) := isCompact_iff_compactSpace.1 (hc.isClosed j).isCompact
  have hplanar : ∀ x : col j, Surface.IsPlanarAt x := hc.isPlanarAt hK
  choose c hmem using hplanar
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (col j) :=
    { atlas := range c, chartAt := c, mem_chart_source := hmem, chart_mem_atlas := mem_range_self }
  exact exists_isHomologyFinite_of_compactSpace (𝓡 2) (col j)

namespace Blueprint

variable {X K V ι : Type} [TopologicalSpace X] [TopologicalSpace K] {P : Blueprint K V ι}

/-- **The colours and the labels count the pairs.** -/
theorem IsBuilt.eulerCharacteristic_colour [Fintype V] [Finite ι] [DecidableEq ι] (hP : P.IsProper)
    {hX : IsTopologicalManifoldWithBoundary 3 X}
    {O : singularChain (manifoldInterior 3 X) 3 → manifoldInterior 3 X → Prop} {col : ι → Set X}
    (hc : IsBoundaryColouring col) (hb : P.IsBuilt hX O col) (j : ι) :
    eulerCharacteristic (col j) + 2 * (P.edges.countP fun e => P.colour e.1 = j : ℤ) =
      ∑ v ∈ Finset.univ.filter fun v => P.colour v = j, eulerCharacteristic (P.vert v) := by
  obtain ⟨D, φ, g, -, hcol, hedges, hends⟩ := hb
  have := hP.compactSpace
  have := hX.t2Space
  have : CompactSpace D.core := φ.compactSpace
  have hcd := D.isBoundaryColouring_coreColour hX hc
  have hlabel : ∀ {v : V} {x : K} {i : ι}, x ∈ P.vert v → φ x ∈ D.coreColour col i →
      P.colour v = i := fun {v x i} hv hi => by_contra fun hne =>
    disjoint_left.1 (hcd.disjoint hne) (hcol v (mem_image_of_mem φ hv)) hi
  -- the colour of the core is cut into the labels
  let W : {v // P.colour v = j} → Set (D.coreColour col j) := fun v =>
    {y | φ.symm y.1 ∈ P.vert v.1}
  have hdW : Pairwise (Disjoint on W) := fun v w hvw => disjoint_left.2 fun y hv hw =>
    disjoint_left.1 (hP.isColouring.disjoint (Subtype.coe_injective.ne hvw)) hv hw
  have hcovW : ⋃ v, W v = univ := eq_univ_of_forall fun y => by
    have hy : φ.symm y.1 ∈ manifoldBoundary 3 K := by
      rw [← Canon.image_manifoldBoundary φ.symm]
      exact mem_image_of_mem _ (hcd.iUnion_eq.le (mem_iUnion.2 ⟨j, y.2⟩))
    obtain ⟨v, hv⟩ := mem_iUnion.1 (hP.isColouring.iUnion_eq.ge hy)
    exact mem_iUnion.2 ⟨⟨v, hlabel hv (by simp)⟩, hv⟩
  have hWc : ∀ v, IsClosed (W v) := fun v =>
    (hP.isColouring.isClosed v.1).preimage (φ.symm.continuous.comp continuous_subtype_val)
  have hWo : ∀ v, IsOpen (W v) := fun v => by
    have h : (W v)ᶜ = ⋃ w : {w // w ≠ v}, W w.1 := by
      ext y
      refine ⟨fun hy => ?_, fun hy hv => ?_⟩
      · obtain ⟨w, hw⟩ := mem_iUnion.1 (hcovW.ge (mem_univ y))
        exact mem_iUnion.2 ⟨⟨w, fun e => hy (e ▸ hw)⟩, hw⟩
      · obtain ⟨⟨w, hwv⟩, hw⟩ := mem_iUnion.1 hy
        exact disjoint_left.1 (hdW hwv) hw hv
    rw [← isClosed_compl_iff, h]
    exact isClosed_iUnion_of_finite fun w => hWc _
  let eW : ∀ v : {v // P.colour v = j}, W v ≃ₜ P.vert v.1 := fun v =>
    { toFun := fun y => ⟨φ.symm y.1.1, y.2⟩
      invFun := fun x => ⟨⟨φ x.1, (congrArg (fun i => φ x.1 ∈ D.coreColour col i) v.2).mp
          (hcol v.1 (mem_image_of_mem φ x.2))⟩,
        (congrArg (fun z => z ∈ P.vert v.1) (φ.symm_apply_apply x.1)).mpr x.2⟩
      left_inv := fun y => by ext; simp
      right_inv := fun x => by ext; simp
      continuous_toFun := (φ.symm.continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := ((φ.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  choose Nv hNv using fun v : V => hP.isColouring.exists_isHomologyFinite hP.isManifold v
  have hWfin : ∀ v, IsHomologyFinite (W v) (∑ v, Nv v) := fun v =>
    ((hNv v.1).mono (Finset.single_le_sum (fun w _ => Nat.zero_le _) (Finset.mem_univ v.1)))
      |>.of_homeomorph (eW v).symm
  obtain ⟨N', -, hfin, hsum⟩ := exists_isHomologyFinite_of_parts W hWo hdW Finset.univ
    fun v _ => hWfin v
  have hall : (⋃ v ∈ (Finset.univ : Finset {v // P.colour v = j}), W v) = univ := by
    simpa using hcovW
  rw [hall, eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ _)] at hsum
  rw [hall] at hfin
  have hmain := D.eulerCharacteristic_colour_add hc j (hfin.of_homeomorph (Homeomorph.Set.univ _))
  -- the bands of the colour are its pairs
  have hband : ∀ i, D.base i ∈ col j ↔ P.colour (g i).1 = j := by
    intro i
    obtain ⟨x, hx, hxi⟩ := hends i DiscSystem.rimPoint true
    rw [if_pos rfl] at hx hxi
    have key : ∀ k, D.base i ∈ col k → P.colour (g i).1 = k := fun k hk =>
      hlabel hx (Or.inr ⟨(i, DiscSystem.rimPoint, 1), abs_one, hk, hxi.symm⟩)
    refine ⟨key j, fun h => ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hc.iUnion_eq.ge (D.base_mem_boundary i))
    exact h ▸ key k hk ▸ hk
  have hcount : P.edges.countP (fun e => P.colour e.1 = j) = Nat.card {i // D.base i ∈ col j} := by
    rw [hedges, Multiset.countP_map, ← Finset.filter_val, Finset.card_val, Nat.card_congr
      (Equiv.subtypeEquivRight hband), Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcount, hmain, hsum, Finset.sum_subtype (p := fun v => P.colour v = j) _ (by simp)]
  exact Finset.sum_congr rfl fun v _ => eulerCharacteristic_eq_of_homeomorph (eW v)

/-- **A label that bounds a ball has Euler characteristic two.** -/
theorem IsBallPart.eulerCharacteristic_eq_two {b : V} {B : Set K} (hb : P.IsBallPart b B) :
    eulerCharacteristic (P.vert b) = 2 := by
  obtain ⟨h⟩ := hb.nonempty_homeomorph
  have hmem : ∀ x : B, x ∈ manifoldBoundary 3 B ↔ (x : K) ∈ manifoldBoundary 3 K := fun x => by
    have : Nonempty B := ⟨x⟩
    exact Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff
      (hb.isClopen.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)
      (mem_univ x)
  have hS : ∀ x : B, (x : K) ∈ manifoldBoundary 3 K ↔
      (h x : EuclideanSpace ℝ (Fin 3)) ∈ sphere 0 1 := fun x => by
    rw [← hmem, mem_sphere_zero_iff_norm, ← Canon.mem_manifoldBoundary_closedBall_iff,
      ← Canon.image_manifoldBoundary h, h.injective.mem_set_image]
  let e : P.vert b ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    { toFun := fun x => ⟨h ⟨x.1, (hb.vert_eq.ge x.2).1⟩, (hS _).1 (hb.vert_eq.ge x.2).2⟩
      invFun := fun y => ⟨h.symm ⟨y.1, sphere_subset_closedBall y.2⟩,
        hb.vert_eq.le ⟨Subtype.coe_prop _, (hS _).2 (by simp)⟩⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp
      continuous_toFun := (continuous_subtype_val.comp
        (h.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp
        (h.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _ }
  have hpt : IsHomologyFinite PUnit.{1} 1 := isHomologyFinite_of_contractibleSpace
  rw [eulerCharacteristic_eq_of_homeomorph e,
    ← eulerCharacteristic_eq_of_homeomorph (Homeomorph.punitProd _), (hpt.prod_sphere 2).2,
    eulerCharacteristic_eq_sum_range 1 fun n hn =>
      bettiNumber_of_contractibleSpace (by omega) _, Finset.sum_range_one,
    bettiNumber_zero_of_pathConnectedSpace]
  simp

end Blueprint

end LowDimensionalTopology
