import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Compressing.Slab
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.Pieces

/-!
# Components of a level part

A component of a transversal level part is a compact orientable surface. With a point on the edge
its Euler characteristic is at most one, and one only for a disc, whose edge is connected; if its
edge falls into two closed parts it is at most zero, and zero only when each is connected. A disc
in a component, with rim on the edge and interior off it, is the component.

## Main results

* `Canon.Sutured.IsLevelPart.surface_component`
* `Canon.Sutured.IsLevelPart.exists_hasEulerChar_component`
* `Canon.Sutured.IsLevelPart.exists_hasEulerChar_component_split`
* `Canon.Sutured.IsLevelPart.image_disc_eq_component`
* `Canon.Sutured.IsLevelPart.exists_hasEulerChar_le_component`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.IsLevelPart

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {L O : Set N} {h F : N → ℝ}
  (hN : IsOrientableManifold 3 N) (hL : IsLevelPart L O h F) {x : N} (hx : x ∈ L)
include hN hL hx

/-- A component is a compact connected orientable surface whose boundary is its part on the
edge. -/
theorem surface_component :
    CompactSpace (connectedComponentIn L x) ∧ ConnectedSpace (connectedComponentIn L x) ∧
      IsOrientableManifold 2 (connectedComponentIn L x) ∧
      manifoldBoundary 2 (connectedComponentIn L x) = {y | h y.1 = 0} := by
  obtain ⟨hcl, U, hU, hXU⟩ := hL.exists_isOpen_component hx
  have hX := hL.restrict hcl hU hXU
  exact ⟨isCompact_iff_compactSpace.1 hX.isCompact,
    Subtype.connectedSpace ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩,
    isOrientableManifold_levelPart hN hX.isCompactSide hX.contMDiff hX.isOpen hX.eq hX.isCompact
      hX.regular hX.transverse ⟨x, mem_connectedComponentIn hx⟩,
    (isTopologicalManifoldWithBoundary_levelPart hX.isCompactSide hX.contMDiff hX.isOpen hX.eq
      hX.isCompact hX.regular hX.transverse).2⟩

/-- A component has an Euler characteristic, at most one when it meets the edge and not positive
when it does not and is no sphere. -/
theorem exists_hasEulerChar_component :
    ∃ χ, HasEulerChar (connectedComponentIn L x) χ ∧
      ((∃ y ∈ connectedComponentIn L x, h y = 0) → χ ≤ 1 ∧ (0 < χ →
        Nonempty (connectedComponentIn L x ≃ₜ closedBall (0 : ℂ) 1))) ∧
      ((∀ y ∈ connectedComponentIn L x, h y ≠ 0) → IsEmpty (connectedComponentIn L x ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → χ ≤ 0) := by
  obtain ⟨a, ha, -, hon, hoff⟩ := exists_hasEulerChar_component_levelPart hN hL.isCompactSide
    hL.contMDiff hL.isOpen hL.eq hL.isCompact hL.regular hL.transverse ⟨x, hx⟩
  obtain ⟨hc, hcon, hor, hB⟩ := hL.surface_component hN hx
  let e : connectedComponent (⟨x, hx⟩ : L) ≃ₜ connectedComponentIn L x :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr (connectedComponentIn_eq_image hx).symm)
  have ha' := ha.of_homeomorph e
  refine ⟨a, ha', fun ⟨y, hy, h0⟩ => ⟨?_, fun hpos =>
    hor.nonempty_homeomorph_closedBall_of_eulerChar_pos ⟨⟨y, hy⟩, by rw [hB]; exact h0⟩ ha' hpos⟩,
    fun hno hns => hoff (fun z hz => hno z.1 ?_) ⟨fun d => hns.false (e.symm.trans d)⟩⟩
  · rw [connectedComponentIn_eq_image hx] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact hon ⟨z, hz, h0⟩
  · rw [connectedComponentIn_eq_image hx]
    exact mem_image_of_mem _ hz

/-- If the part of a component on the edge falls into two non-empty closed parts its Euler
characteristic is at most zero, and if it is zero each part is preconnected. -/
theorem exists_hasEulerChar_component_split {A A' : Set N} (hA : IsClosed A) (hA' : IsClosed A')
    (hd : ∀ y ∈ connectedComponentIn L x, h y = 0 → (y ∈ A ↔ y ∉ A'))
    {a : N} (haX : a ∈ connectedComponentIn L x) (ha0 : h a = 0) (haA : a ∈ A)
    {a' : N} (ha'X : a' ∈ connectedComponentIn L x) (ha'0 : h a' = 0) (ha'A : a' ∈ A') :
    ∃ χ, HasEulerChar (connectedComponentIn L x) χ ∧ χ ≤ 0 ∧
      (χ = 0 → IsPreconnected (connectedComponentIn L x ∩ {y | h y = 0} ∩ A)) := by
  obtain ⟨hc, hcon, hor, hB⟩ := hL.surface_component hN hx
  obtain ⟨χ, hχ, -⟩ := hL.exists_hasEulerChar_component hN hx
  have h0 : ∀ y : manifoldBoundary 2 (connectedComponentIn L x), h y.1.1 = 0 :=
    fun y => hB.subset y.2
  set U : Set (manifoldBoundary 2 (connectedComponentIn L x)) := {y | y.1.1 ∈ A}
  have hUc : Uᶜ = {y | y.1.1 ∈ A'} := by
    ext y
    have := hd y.1.1 y.1.2 (h0 y)
    show ¬ y.1.1 ∈ A ↔ y.1.1 ∈ A'
    tauto
  have hcont : Continuous fun y : manifoldBoundary 2 (connectedComponentIn L x) => y.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  obtain ⟨hle, hpre⟩ := hor.eulerChar_le_zero_of_isClopen (U := U)
    ⟨hA.preimage hcont, isClosed_compl_iff.1 (hUc ▸ hA'.preimage hcont)⟩
    ⟨⟨⟨a, haX⟩, by rw [hB]; exact ha0⟩, haA⟩
    (hUc ▸ ⟨⟨⟨a', ha'X⟩, by rw [hB]; exact ha'0⟩, ha'A⟩) hχ
  refine ⟨χ, hχ, hle, fun hz => ?_⟩
  convert (hpre hz).image _ hcont.continuousOn using 1
  ext y
  exact ⟨fun hy => ⟨⟨⟨y, hy.1.1⟩, by rw [hB]; exact hy.1.2⟩, hy.2, rfl⟩,
    by rintro ⟨z, hz, rfl⟩; exact ⟨⟨z.1.2, h0 z⟩, hz⟩⟩

/-- A disc in a component, with rim on the edge and the rest off it, is the component. -/
theorem image_disc_eq_component {T : ℂ → N} (hT : IsDiscMap T)
    (hm : MapsTo T (closedBall 0 1) (connectedComponentIn L x))
    (hrim : ∀ u ∈ sphere (0 : ℂ) 1, h (T u) = 0) (hball : ∀ u ∈ ball (0 : ℂ) 1, h (T u) ≠ 0) :
    T '' closedBall 0 1 = connectedComponentIn L x := by
  obtain ⟨hc, hcon, hor, hB⟩ := hL.surface_component hN hx
  set X := connectedComponentIn L x
  obtain ⟨g, hg, hgT⟩ : ∃ g : ℂ → X, IsDiscMap g ∧ ∀ u ∈ closedBall (0 : ℂ) 1, (g u : N) = T u := by
    classical
    set g : ℂ → X := fun u => if hu : u ∈ closedBall (0 : ℂ) 1 then ⟨T u, hm hu⟩
      else ⟨x, mem_connectedComponentIn hx⟩
    have hg : ∀ u ∈ closedBall (0 : ℂ) 1, (g u : N) = T u := fun u hu => by
      simp only [g, dif_pos hu]
    exact ⟨g, ⟨IsInducing.subtypeVal.continuousOn_iff.2 (hT.continuousOn.congr hg),
      fun u hu v hv e => hT.injOn hu hv (by rw [← hg u hu, ← hg v hv, e])⟩, hg⟩
  set I := manifoldInterior 2 X
  have hIh : ∀ y : X, y ∈ I ↔ h y.1 ≠ 0 := fun y => by
    have := Set.ext_iff.1 hB y
    show y ∈ manifoldInterior 2 X ↔ _
    rw [← not_iff_not, not_not]
    exact this
  have hgI : MapsTo g (ball 0 1) I := fun u hu =>
    (hIh _).2 (by rw [hgT u (ball_subset_closedBall hu)]; exact hball u hu)
  -- the open disc is clopen in the interior
  have hopen : IsOpen (g '' ball 0 1) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu1 := mem_ball_zero_iff.1 hu
    set r := (1 + ‖u‖) / 2 with hr
    have hr0 : 0 < r := by positivity
    have hmaps : MapsTo (fun w : ℂ => r • w) (closedBall 0 1) (ball 0 1) := fun w hw => by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le]
      nlinarith [mem_closedBall_zero_iff.1 hw, norm_nonneg w]
    classical
    let g' : ℂ → I := fun w => if hw : g (r • w) ∈ I then ⟨g (r • w), hw⟩
      else ⟨g 0, hgI (mem_ball_self one_pos)⟩
    have hg' : ∀ w ∈ closedBall (0 : ℂ) 1, (g' w : X) = g (r • w) := fun w hw => by
      simp only [g', dif_pos (hgI (hmaps hw))]
    have hd : IsDiscMap g' := by
      refine ⟨IsInducing.subtypeVal.continuousOn_iff.2 ((hg.continuousOn.comp
        (continuous_const_smul r).continuousOn fun w hw => ball_subset_closedBall (hmaps hw)).congr
          hg'), fun v hv w hw e => ?_⟩
      refine smul_right_injective ℂ hr0.ne' (hg.injOn (ball_subset_closedBall (hmaps hv))
        (ball_subset_closedBall (hmaps hw)) ?_)
      rw [← hg' v hv, ← hg' w hw, e]
    have ho := isOpen_manifoldInterior.isOpenMap_subtype_val _ (hd.isOpen_image_ball
      (hasPlaneCharts_of_manifoldInterior_eq_univ (manifoldInterior_manifoldInterior 2)))
    refine Filter.mem_of_superset (ho.mem_nhds ?_) ?_
    · have hw : r⁻¹ • u ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr0.le),
          ← lt_div_iff₀' (inv_pos.2 hr0), one_div, inv_inv, hr]
        linarith
      exact ⟨g' (r⁻¹ • u), mem_image_of_mem _ hw,
        by rw [hg' _ (ball_subset_closedBall hw), smul_inv_smul₀ hr0.ne']⟩
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [hg' w (ball_subset_closedBall hw)]
      exact mem_image_of_mem g (hmaps (ball_subset_closedBall hw))
  have hclosed : IsClosed (g '' closedBall 0 1) :=
    (hg.isCompact_image).isClosed
  have hI : I ⊆ g '' ball 0 1 := by
    have : ConnectedSpace X := hcon
    refine hor.1.isPreconnected_manifoldInterior.subset_left_of_subset_union hopen
      hclosed.isOpen_compl (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall))
      (fun y hy => ?_)
      ⟨g 0, hgI (mem_ball_self one_pos), mem_image_of_mem g (mem_ball_self one_pos)⟩
    by_cases hyc : y ∈ g '' closedBall 0 1
    · obtain ⟨u, hu, rfl⟩ := hyc
      refine .inl (mem_image_of_mem g (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hu).lt_of_ne
        fun h1 => (hIh _).1 hy ?_)))
      rw [hgT u hu]
      exact hrim u (mem_sphere_zero_iff_norm.2 h1)
    · exact .inr hyc
  refine Subset.antisymm hm.image_subset fun y hy => ?_
  obtain ⟨u, hu, e⟩ : (⟨y, hy⟩ : X) ∈ g '' closedBall 0 1 :=
    closure_minimal (hI.trans (image_mono ball_subset_closedBall)) hclosed
      (hor.1.dense_manifoldInterior _)
  exact ⟨u, hu, by rw [← hgT u hu, e]⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [SigmaCompactSpace N] hN hx hL in
/-- The component of a point of a closed relatively open part lies in it. -/
theorem component_subset {S U : Set N} (hS : IsClosed S) (hU : IsOpen U) (hSU : S = L ∩ U)
    {y : N} (hy : y ∈ S) : connectedComponentIn L y ⊆ S := by
  have hsub : S ⊆ L := hSU ▸ inter_subset_left
  have hcl : IsClopen (Subtype.val ⁻¹' S : Set L) :=
    ⟨hS.preimage continuous_subtype_val, isOpen_induced_iff.2 ⟨U, hU, by
      ext z
      exact ⟨fun hz => hSU.symm.subset ⟨z.2, hz⟩, fun hz => (hSU.subset hz).2⟩⟩⟩
  rw [connectedComponentIn_eq_image (hsub hy)]
  rintro _ ⟨z, hz, rfl⟩
  exact hcl.connectedComponent_subset (x := ⟨y, hsub hy⟩) hy hz

omit hx in
/-- A closed relatively open part whose components have non-positive Euler characteristic has
one. -/
theorem exists_hasEulerChar_nonpos {S U : Set N} (hS : IsClosed S) (hU : IsOpen U)
    (hSU : S = L ∩ U)
    (h0 : ∀ y ∈ S, ∃ χ, HasEulerChar (connectedComponentIn L y) χ ∧ χ ≤ 0) :
    ∃ χ, HasEulerChar S χ ∧ χ ≤ 0 := by
  have hS' := hL.restrict hS hU hSU
  obtain ⟨hfin, -⟩ := exists_hasEulerChar_levelPart hN hS'.isCompactSide hS'.contMDiff hS'.isOpen
    hS'.eq hS'.isCompact hS'.regular hS'.transverse
  obtain ⟨χ, hχ, hle⟩ := exists_hasEulerChar_of_components hfin (fun _ => 0) fun y => by
    obtain ⟨a, ha, hle⟩ := h0 y.1 y.2
    have hcomp : connectedComponentIn L y.1 = connectedComponentIn S y.1 :=
      Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (hSU.subset y.2).1) (component_subset hS hU hSU y.2))
        (connectedComponentIn_mono _ (hSU ▸ inter_subset_left))
    exact ⟨a, ha.of_homeomorph ((IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr (hcomp.trans (connectedComponentIn_eq_image y.2)).symm)).symm, hle⟩
  exact ⟨χ, hχ, hle.trans_eq Finset.sum_const_zero⟩

omit hx in
/-- When the other components have non-positive Euler characteristic, a closed relatively open
part has at most that of the remaining one. -/
theorem exists_hasEulerChar_le_component {S U : Set N} (hS : IsClosed S) (hU : IsOpen U)
    (hSU : S = L ∩ U) {y₀ : N} (hy₀ : y₀ ∈ S)
    (h0 : ∀ y ∈ S, y ∉ connectedComponentIn L y₀ →
      ∃ χ, HasEulerChar (connectedComponentIn L y) χ ∧ χ ≤ 0) :
    ∃ χ χ₀, HasEulerChar S χ ∧ HasEulerChar (connectedComponentIn L y₀) χ₀ ∧ χ ≤ χ₀ := by
  have hy₀L : y₀ ∈ L := (hSU.subset hy₀).1
  obtain ⟨hDc, V, hV, hDV⟩ := hL.exists_isOpen_component hy₀L
  obtain ⟨χ₀, hχ₀, -⟩ := hL.exists_hasEulerChar_component hN hy₀L
  set D := connectedComponentIn L y₀
  have hDS : D ⊆ S := component_subset hS hU hSU hy₀
  have hrest : S \ D = S \ V := Set.ext fun y => and_congr_right fun hy =>
    not_congr ⟨fun h => (hDV.subset h).2, fun h => hDV.symm.subset ⟨(hSU.subset hy).1, h⟩⟩
  obtain ⟨χ, hχ, hle⟩ := hL.exists_hasEulerChar_nonpos hN (S := S \ D)
    (by rw [hrest]; exact hS.sdiff hV) (hU.inter hDc.isOpen_compl)
    (Set.ext fun y => ⟨fun h => ⟨(hSU.subset h.1).1, (hSU.subset h.1).2, h.2⟩,
      fun h => ⟨hSU.symm.subset ⟨h.1, h.2.1⟩, h.2.2⟩⟩) fun y hy => h0 y hy.1 hy.2
  have hsplit : IsLevelSplit S D (S \ D) ∅ F F := ⟨isOpen_empty, hL.contMDiff, hL.contMDiff,
    hL.isCompact.of_isClosed_subset hS (hSU ▸ inter_subset_left), hDc,
    (by rw [hrest]; exact hS.sdiff hV), union_sdiff_cancel hDS,
    by rw [inter_sdiff_self], fun y hy => hy.elim, fun y hy => hy.elim, fun y hy => hy.elim,
    fun y hy => absurd hy.1 hy.2.2⟩
  exact ⟨_, χ₀, hsplit.hasEulerChar hχ₀ hχ, hχ₀, by omega⟩

end Canon.Sutured.IsLevelPart

end
