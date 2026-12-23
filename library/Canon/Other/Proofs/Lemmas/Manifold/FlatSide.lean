import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.HalfCharts
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Torus
import Canon.Other.Proofs.Manifold.ThreeManifold.Irreducible
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The closure of a side of a locally flat surface

An open set of a 3-manifold without boundary is a flat side when round each point of its frontier
it is, in a chart, the part where the first coordinate is positive. Its closure is then a manifold
with boundary whose boundary is the frontier. It is orientable if the manifold is, and it is
irreducible if it lies in an irreducible open set no ball of which contains a whole component of
the frontier.

## Main definitions

* `Canon.IsFlatSide`

## Main results

* `Canon.IsFlatSide.isTopologicalManifoldWithBoundary`, `Canon.IsFlatSide.manifoldBoundary_eq`
* `Canon.IsFlatSide.interior_closure`
* `Canon.IsFlatSide.isOrientableManifold`, `Canon.IsFlatSide.isIrreducible`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : Type*} [TopologicalSpace X]

/-- Round each point of its frontier the set is, in a chart, the part where the first coordinate is
positive. -/
def IsFlatSide (U : Set X) : Prop :=
  IsOpen U ∧ ∀ x ∈ frontier U, ∃ e : OpenPartialHomeomorph X E3,
    x ∈ e.source ∧ ∀ y ∈ e.source, y ∈ U ↔ 0 < e y 0

namespace IsFlatSide

variable {U : Set X}

/-- In such a chart the closure is the part where the first coordinate is not negative. -/
theorem mem_closure_iff {e : OpenPartialHomeomorph X E3}
    (he : ∀ y ∈ e.source, y ∈ U ↔ 0 < e y 0) {y : X} (hy : y ∈ e.source) :
    y ∈ closure U ↔ 0 ≤ e y 0 := by
  have h0 : Continuous fun z : E3 => z 0 := PiLp.continuous_apply 2 _ 0
  refine ⟨fun hc => not_lt.1 fun hlt => ?_, fun hle => ?_⟩
  · obtain ⟨z, ⟨hz, hz0⟩, hzU⟩ := _root_.mem_closure_iff.1 hc _
      (e.continuousOn.isOpen_inter_preimage e.open_source (isOpen_gt' 0 |>.preimage h0)) ⟨hy, hlt⟩
    exact lt_asymm ((he z hz).1 hzU) hz0
  · have ht : Filter.Tendsto (fun t : ℝ => e y + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        (𝓝[>] 0) (𝓝 (e y)) := by
      refine Filter.Tendsto.mono_left (Continuous.tendsto' (by fun_prop) 0 _ (by simp))
        nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ((e.continuousAt_symm (e.map_source hy)).tendsto.comp ht |>.trans
      (by rw [e.left_inv hy])) ?_
    filter_upwards [ht.eventually (e.open_target.mem_nhds (e.map_source hy)),
      self_mem_nhdsWithin] with t ht' htpos
    refine (he _ (e.map_target ht')).2 ?_
    show 0 < (e (e.symm (e y + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))) 0
    rw [e.right_inv ht']
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul,
      mul_one]
    linarith [show (0 : ℝ) < t from htpos]

/-- A flat side is all that is inner in its closure. -/
theorem interior_closure (hU : IsFlatSide U) : interior (closure U) = U := by
  refine (interior_maximal subset_closure hU.1).antisymm' fun x hx => ?_
  by_contra hxU
  obtain ⟨e, he, hiff⟩ := hU.2 x ⟨interior_subset hx, by rwa [hU.1.interior_eq]⟩
  have h0 : e x 0 ≤ 0 := not_lt.1 fun h => hxU ((hiff x he).2 h)
  have ht : Filter.Tendsto (fun t : ℝ => e x - t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (𝓝[>] 0) (𝓝 (e x)) :=
    ((Continuous.tendsto' (by fun_prop) 0 _ (by simp))).mono_left nhdsWithin_le_nhds
  have hback : Filter.Tendsto (fun t : ℝ =>
      e.symm (e x - t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) (𝓝[>] 0) (𝓝 x) := by
    simpa only [e.left_inv he, Function.comp_def] using
      (e.continuousAt_symm (e.map_source he)).tendsto.comp ht
  obtain ⟨t, ⟨htt, hin⟩, htpos⟩ := (((ht.eventually (e.open_target.mem_nhds (e.map_source he))).and
    (hback.eventually (isOpen_interior.mem_nhds hx))).and self_mem_nhdsWithin).exists
  have := (mem_closure_iff hiff (e.map_target htt)).1 (interior_subset hin)
  rw [e.right_inv htt] at this
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul,
    mul_one] at this
  linarith [show (0 : ℝ) < t from htpos]

variable [T2Space X] [SecondCountableTopology X] [ChartedSpace E3 X]

omit [T2Space X] [SecondCountableTopology X] [ChartedSpace E3 X] in
/-- The side as an open piece of the closure and of the manifold. -/
theorem exists_interiorChart (hU : IsFlatSide U) (hne : U.Nonempty) :
    ∃ ι : OpenPartialHomeomorph (closure U) X, ι.source = Subtype.val ⁻¹' U := by
  have : Nonempty U := hne.to_subtype
  have hr : range (inclusion (subset_closure (s := U))) = Subtype.val ⁻¹' U := range_inclusion _
  have hi : IsOpenEmbedding (inclusion (subset_closure (s := U))) :=
    ⟨IsEmbedding.inclusion subset_closure, hr ▸ hU.1.preimage continuous_subtype_val⟩
  exact ⟨(hi.toOpenPartialHomeomorph _).symm.trans
    (hU.1.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _), by simp [hr]⟩

/-- The closure is a manifold with boundary. -/
theorem isTopologicalManifoldWithBoundary (hU : IsFlatSide U) :
    IsTopologicalManifoldWithBoundary 3 (closure U) := by
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  by_cases hx : (x : X) ∈ U
  · obtain ⟨ι, hι⟩ := hU.exists_interiorChart ⟨x, hx⟩
    refine exists_halfSpace_chart_of_mem_manifoldInterior
      ((OpenPartialHomeomorph.mem_manifoldInterior_iff ι (hι.symm ▸ hx)).2 ?_)
    rw [manifoldInterior_eq_univ_of_chartedSpace]
    trivial
  · obtain ⟨e, he, hiff⟩ := hU.2 x ⟨x.2, by rwa [hU.1.interior_eq]⟩
    exact ⟨halfChart e x fun y hy => mem_closure_iff hiff hy, he⟩

/-- The boundary of the closure is the frontier. -/
theorem manifoldBoundary_eq (hU : IsFlatSide U) :
    manifoldBoundary 3 (closure U) = Subtype.val ⁻¹' frontier U := by
  ext x
  rw [hU.1.frontier_eq]
  refine ⟨fun hx => ⟨x.2, fun hxU => hx ?_⟩, fun hx => ?_⟩
  · obtain ⟨ι, hι⟩ := hU.exists_interiorChart ⟨x, hxU⟩
    refine (OpenPartialHomeomorph.mem_manifoldInterior_iff ι (hι.symm ▸ hxU)).2 ?_
    rw [manifoldInterior_eq_univ_of_chartedSpace]
    trivial
  · obtain ⟨e, he, hiff⟩ := hU.2 x (by rw [hU.1.frontier_eq]; exact hx)
    refine hU.isTopologicalManifoldWithBoundary.mem_manifoldBoundary_iff.2
      ⟨halfChart e x fun y hy => mem_closure_iff hiff hy, he, ?_⟩
    have h1 : 0 ≤ e x 0 := (mem_closure_iff hiff he).1 x.2
    have h2 : ¬ 0 < e x 0 := fun h => hx.2 ((hiff x he).2 h)
    show ((𝓡∂ 3).symm (e x)).val 0 = 0
    rw [show ((𝓡∂ 3).symm (e x)).val = e x from (𝓡∂ 3).right_inv (by
      rw [range_modelWithCornersEuclideanHalfSpace]; exact h1)]
    linarith [not_lt.1 h2]

/-- The closure is orientable if the manifold is. -/
theorem isOrientableManifold (hU : IsFlatSide U) (hne : U.Nonempty)
    (hX : IsOrientableManifold 3 X) : IsOrientableManifold 3 (closure U) := by
  obtain ⟨ι, hι⟩ := hU.exists_interiorChart hne
  refine isOrientableManifold_of_partialHomeomorph hU.isTopologicalManifoldWithBoundary hX ι
    fun x hx => ?_
  have hxU : (x : X) ∈ U := by
    by_contra h
    refine (show x ∈ manifoldBoundary 3 (closure U) from ?_) hx
    rw [hU.manifoldBoundary_eq, mem_preimage, hU.1.frontier_eq]
    exact ⟨x.2, h⟩
  exact hι.symm ▸ hxU

/-- The closure is irreducible if the side lies in an irreducible open set no ball of which
contains a component of the frontier. -/
theorem isIrreducible (hU : IsFlatSide U) {V : Set X}
    (hV : IsOpen V) (hirr : IsIrreducible V) (hUV : U ⊆ V)
    (hball : ∀ y ∈ frontier U, ∀ f : closedBall (0 : E3) 1 → X, IsEmbedding f → range f ⊆ V →
      ¬ connectedComponentIn (frontier U) y ⊆ range f) :
    IsIrreducible (closure U) := by
  refine ⟨hU.isTopologicalManifoldWithBoundary, fun S hS ⟨c, hc, hc0⟩ => ?_⟩
  obtain ⟨σ⟩ := hS
  -- the sphere lies in the side
  have hmem : ∀ q, (c q : X) ∈ U := fun q => by
    by_contra h
    refine (show c q ∈ manifoldBoundary 3 (closure U) by
      rw [hU.manifoldBoundary_eq, mem_preimage, hU.1.frontier_eq]; exact ⟨(c q).2, h⟩) ?_
    have : Nonempty (↥S × Ioo (-1 : ℝ) 1) := ⟨q⟩
    have hq : c q ∈ ((hc.toOpenPartialHomeomorph c).symm).source := by simp
    refine (OpenPartialHomeomorph.mem_manifoldInterior_iff _ hq).2 ?_
    rw [hc.toOpenPartialHomeomorph_left_inv]
    have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨q.2⟩
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
    let L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] E3 :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    exact ⟨((σ.toOpenPartialHomeomorph.trans
        (chartAt (EuclideanSpace ℝ (Fin 2)) (σ q.1))).prod
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)).trans
        L.toHomeomorph.toOpenPartialHomeomorph, by simp⟩
  -- the same sphere in the irreducible set
  let S' : Set V := (fun v : V => (v : X)) ⁻¹' (Subtype.val '' S)
  have hSU : ∀ x : closure U, x ∈ S → (x : X) ∈ U := fun x hx => by
    have := hmem (⟨x, hx⟩, ⟨0, by simp⟩)
    rwa [hc0] at this
  let toV : S ≃ₜ S' :=
    { toFun := fun x => ⟨⟨x.1.1, hUV (hSU _ x.2)⟩, mem_image_of_mem _ x.2⟩
      invFun := fun y => ⟨⟨y.1.1, by
        obtain ⟨x, -, hx⟩ := y.2
        rw [show (y.1 : X) = x from hx.symm]
        exact x.2⟩, by
        obtain ⟨x, hxS, hx⟩ := y.2
        convert hxS using 1
        exact Subtype.ext hx.symm⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let c' : ↥S' × Ioo (-1 : ℝ) 1 → V := fun p => ⟨c (toV.symm p.1, p.2), hUV (hmem _)⟩
  have hc' : IsOpenEmbedding c' := by
    refine .of_comp c' hV.isOpenEmbedding_subtypeVal ?_
    have h2 : IsOpenEmbedding fun p : ↥S × Ioo (-1 : ℝ) 1 => (c p : X) := by
      refine ⟨IsEmbedding.subtypeVal.comp hc.isEmbedding, ?_⟩
      have hr : range (fun p : ↥S × Ioo (-1 : ℝ) 1 => (c p : X)) =
          (Subtype.val '' range c) ∩ U := by
        ext y
        exact ⟨fun ⟨p, hp⟩ => hp ▸ ⟨⟨_, ⟨p, rfl⟩, rfl⟩, hmem p⟩,
          fun ⟨⟨_, ⟨p, rfl⟩, hp⟩, _⟩ => ⟨p, hp⟩⟩
      rw [hr]
      obtain ⟨O, hO, hOr⟩ := isOpen_induced_iff.1 hc.isOpen_range
      rw [← hOr, Subtype.image_preimage_coe, inter_comm (closure U), inter_assoc,
        inter_eq_right.2 subset_closure]
      exact hO.inter hU.1
    exact h2.comp ((toV.symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding)
  obtain ⟨f, hf, hfS⟩ := hirr.2 S' ⟨toV.symm.trans σ⟩ ⟨c', hc', fun y => Subtype.ext (by
    show (c (toV.symm y, _) : X) = _
    rw [hc0]
    rfl)⟩
  -- the ball
  let B : closedBall (0 : E3) 1 → X := fun p => f p
  have hB : IsEmbedding B := IsEmbedding.subtypeVal.comp hf
  have hBS : B '' {p | ‖(p : E3)‖ = 1} = Subtype.val '' S := by
    show (fun p => (f p : X)) '' _ = _
    rw [← image_image (Subtype.val : V → X), hfS, Subtype.image_preimage_coe, inter_eq_right]
    rintro _ ⟨x, hx, rfl⟩
    exact hUV (hSU x hx)
  have hopen : IsOpen (B '' {p | ‖(p : E3)‖ < 1}) := by
    classical
    let j : E3 → X := fun v =>
      if hv : v ∈ closedBall (0 : E3) 1 then B ⟨v, hv⟩ else B ⟨0, mem_closedBall_self zero_le_one⟩
    have hj : ∀ p : closedBall (0 : E3) 1, j p = B p := fun p => dif_pos p.2
    have hjc : ContinuousOn j (closedBall 0 1) := continuousOn_iff_continuous_domRestrict.2
      (hB.continuous.congr fun p => (hj p).symm)
    have hji : InjOn j (closedBall 0 1) := fun a ha b hb e => congrArg Subtype.val
      (hB.injective ((hj ⟨a, ha⟩).symm.trans (e.trans (hj ⟨b, hb⟩))))
    have h := (isOpen_image_and_subset_manifoldInterior
      (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
        manifoldInterior_eq_univ_of_chartedSpace) isOpen_ball
      (hjc.mono ball_subset_closedBall) (hji.mono ball_subset_closedBall)).1
    convert h using 1
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, mem_ball_zero_iff.2 hp, hj p⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv, (hj _).symm⟩
  have hsplit : ∀ y ∈ range B, y ∈ B '' {p | ‖(p : E3)‖ < 1} ∨ y ∈ U := by
    rintro _ ⟨p, rfl⟩
    rcases (mem_closedBall_zero_iff.1 p.2).lt_or_eq with h | h
    · exact .inl (mem_image_of_mem B h)
    · obtain ⟨x, hx, hxp⟩ := hBS.subset (mem_image_of_mem B h)
      exact .inr (hxp ▸ hSU x hx)
  have hcl : IsClosed (range B) := (isCompact_range hB.continuous).isClosed
  have hdisj : Disjoint (frontier U) (range B) := by
    by_contra hn
    obtain ⟨y, hy, hyB⟩ := not_disjoint_iff.1 hn
    refine hball y hy B hB (range_subset_iff.2 fun p => (f p).2)
      ((isPreconnected_connectedComponentIn.subset_left_of_subset_union
      hopen hcl.isOpen_compl (disjoint_compl_right.mono_left (image_subset_range _ _))
      (fun z hz => ?_) ⟨y, mem_connectedComponentIn hy, ?_⟩).trans (image_subset_range _ _))
    · by_cases hzB : z ∈ range B
      · exact .inl ((hsplit z hzB).resolve_right fun h =>
          (hU.1.frontier_eq ▸ connectedComponentIn_subset _ _ hz).2 h)
      · exact .inr hzB
    · exact (hsplit y hyB).resolve_right fun h => (hU.1.frontier_eq ▸ hy).2 h
  have hBU : range B ⊆ U := by
    have hcon : IsPreconnected (range B) := by
      have : PreconnectedSpace (closedBall (0 : E3) 1) :=
        isPreconnected_iff_preconnectedSpace.1 (convex_closedBall 0 1).isPreconnected
      exact isPreconnected_range hB.continuous
    refine hcon.subset_left_of_subset_union hU.1 isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun z hz => ?_) ?_
    · by_cases hzc : z ∈ closure U
      · refine .inl (not_not.1 fun hzU => disjoint_left.1 hdisj ?_ hz)
        rw [hU.1.frontier_eq]
        exact ⟨hzc, hzU⟩
      · exact .inr hzc
    · obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (E := E3) (x := 0) (r := 1)).2 zero_le_one
      obtain ⟨x, hx⟩ : ∃ x, x ∈ S := ⟨_, (σ.symm ⟨v, hv⟩).2⟩
      obtain ⟨p, -, hp⟩ := hBS.superset (mem_image_of_mem Subtype.val hx)
      exact ⟨B p, mem_range_self p, hp ▸ hSU x hx⟩
  refine ⟨fun p => ⟨B p, subset_closure (hBU (mem_range_self p))⟩,
    hB.codRestrict _ _, image_injective.2 Subtype.val_injective ?_⟩
  rw [image_image]
  exact hBS

end IsFlatSide

end Canon

end
