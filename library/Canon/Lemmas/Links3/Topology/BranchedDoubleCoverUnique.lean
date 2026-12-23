/-
Uniqueness of the double covers of a simply connected space branched along a given subset.
-/
import Canon.Lemmas.Covering.LocallyIsomorphic
import Canon.Lemmas.Covering.TwoSheetsTube
import Canon.Lemmas.Links3.Topology.FlatBranchedDoubleCover
import Canon.Lemmas.Topology.PuncturedPreconnected

/-!
# Uniqueness of branched double covers

A simply connected space has at most one double cover branched along a given subset `B` that is
locally flat of codimension two: near each of its points `B` is the axis `Y × 0` of a tube `Y × ℂ`.

In particular any two double covers of the 4-ball branched along the same properly embedded surface
are homeomorphic over the ball.

## Main results

* `Published3.BranchedDoubleCover.exists_homeomorph_of_tubes`
* `Manifold.IsBranchedDoubleCoverOfBall.exists_homeomorph`
-/

namespace Published3.BranchedDoubleCover

open Set Topology

variable {M M' X : Type*} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace X]
  {p : M → X} {p' : M' → X} {B : Set X}

/-- Near a point of the branch set there is no section over the complement of the branch set. -/
theorem not_exists_section_restrictPreimage (h : IsBranchedDoubleCover p B) {b : X} (hb : b ∈ B)
    {U : Set X} (hU : U ∈ 𝓝 b) : ¬ ∃ s : X → ↥(p ⁻¹' Bᶜ),
      ContinuousOn s (U ∩ Bᶜ) ∧ ∀ x ∈ U ∩ Bᶜ, (Bᶜ.restrictPreimage p (s x) : X) = x :=
  fun ⟨s, hs, hps⟩ => (h.2.2 b hb).2 U hU
    ⟨fun x => s x, continuous_subtype_val.comp_continuousOn hs, hps⟩

/-- **Uniqueness.**  Two double covers of a simply connected space branched along the same locally
flat subset of codimension two are isomorphic. -/
theorem exists_homeomorph_of_tubes [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (h : IsBranchedDoubleCover p B) (h' : IsBranchedDoubleCover p' B)
    (hB : ∀ b ∈ B, ∃ (Y : Type) (_ : TopologicalSpace Y) (e : Y × ℂ → X), SimplyConnectedSpace Y ∧
      LocallyPathConnectedSpace Y ∧ IsOpenEmbedding e ∧ b ∈ range e ∧ ∀ q, e q ∈ B ↔ q.2 = 0) :
    ∃ ψ : M ≃ₜ M', ∀ y, p' (ψ y) = p y := by
  have hD : IsOpen Bᶜ := (isClosed h).isOpen_compl
  have hq := isCoveringMap_restrictPreimage h
  have hq' := isCoveringMap_restrictPreimage h'
  have h2 : ∀ x, (Bᶜ.restrictPreimage p ⁻¹' {x}).ncard = 2 := natCard_fiber_restrictPreimage h
  have h2' : ∀ x, (Bᶜ.restrictPreimage p' ⁻¹' {x}).ncard = 2 := natCard_fiber_restrictPreimage h'
  refine Exists.elim (hq.exists_homeomorph_of_locally hD hq' h2 h2' (fun x V hV => ?_) fun x => ?_)
    fun φ hφ => exists_homeomorph_of_compl h h' φ fun a => congrArg Subtype.val (hφ a)
  · by_cases hx : x ∈ B
    · obtain ⟨Y, _, e, _, _, he, ⟨⟨y, z⟩, rfl⟩, heB⟩ := hB x hx
      obtain rfl : z = 0 := (heB _).1 hx
      obtain ⟨Y₁, hY₁, B₁, hB₁, hV₁⟩ := mem_nhds_prod_iff.1 (he.continuous.continuousAt hV)
      obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 hB₁
      obtain ⟨W, ⟨hW, hWc⟩, hWY⟩ := (path_connected_basis y).mem_iff.1 hY₁
      have h1 : e '' (W ×ˢ Metric.ball 0 r) ∩ Bᶜ = e '' (W ×ˢ (Metric.ball 0 r \ {0})) := by
        ext x
        constructor
        · rintro ⟨⟨q, hq, rfl⟩, hqB⟩
          exact ⟨q, ⟨hq.1, hq.2, fun h0 => hqB ((heB q).2 h0)⟩, rfl⟩
        · rintro ⟨q, hq, rfl⟩
          exact ⟨⟨q, ⟨hq.1, hq.2.1⟩, rfl⟩, fun h0 => hq.2.2 ((heB q).1 h0)⟩
      refine ⟨e '' (W ×ˢ Metric.ball 0 r), he.isOpenMap.image_mem_nhds
        (prod_mem_nhds hW (Metric.ball_mem_nhds 0 hr)),
        image_subset_iff.2 ((prod_mono hWY hrB).trans hV₁), ?_⟩
      rw [h1]
      refine ⟨⟨_, mem_image_of_mem e (show (y, ((r / 2 : ℝ) : ℂ)) ∈ _ from
        ⟨mem_of_mem_nhds hW, ?_, ?_⟩)⟩, (hWc.isConnected.isPreconnected.prod
          (Metric.isPreconnected_ball_diff_center ?_ _ _)).image _ he.continuous.continuousOn⟩
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      · simpa using hr.ne'
      · simp
    · obtain ⟨W, ⟨hW, hWc⟩, hWV⟩ := (path_connected_basis x).mem_iff.1
        (Filter.inter_mem hV (hD.mem_nhds hx))
      refine ⟨W, hW, hWV.trans inter_subset_left, ?_⟩
      rw [show W ∩ Bᶜ = W from inter_eq_self_of_subset_left (hWV.trans inter_subset_right)]
      exact ⟨hWc.nonempty, hWc.isConnected.isPreconnected⟩
  · by_cases hx : x ∈ B
    · obtain ⟨Y, _, e, _, _, he, hxe, heB⟩ := hB x hx
      exact ⟨range e, he.isOpen_range, hxe, hq.exists_isomorphism_of_tube hq' h2 h2' he
        (fun q => (heB q).not)
        (not_exists_section_restrictPreimage h hx (he.isOpen_range.mem_nhds hxe))
        (not_exists_section_restrictPreimage h' hx (he.isOpen_range.mem_nhds hxe))⟩
    · let t := ((h.2.1 x hx).restrictPreimage Bᶜ hx).toTrivialization'
      let t' := ((h'.2.1 x hx).restrictPreimage Bᶜ hx).toTrivialization'
      have ht : ⟨x, hx⟩ ∈ t.baseSet := ((h.2.1 x hx).restrictPreimage Bᶜ hx).2.choose_spec.1
      have ht' : ⟨x, hx⟩ ∈ t'.baseSet := ((h'.2.1 x hx).restrictPreimage Bᶜ hx).2.choose_spec.1
      refine ⟨Subtype.val '' (t.baseSet ∩ t'.baseSet),
        hD.isOpenMap_subtype_val _ (t.open_baseSet.inter t'.open_baseSet), ⟨_, ⟨ht, ht'⟩, rfl⟩,
        fun n => t'.toOpenPartialHomeomorph.symm (Bᶜ.restrictPreimage p n, (t n).2), ?_⟩
      rintro n ⟨y, ⟨hy, hy'⟩, hyn⟩
      obtain rfl : y = Bᶜ.restrictPreimage p n := Subtype.ext hyn
      have htn : (Bᶜ.restrictPreimage p n, (t n).2) ∈ t'.target := t'.mem_target.2 hy'
      refine ⟨(t'.toOpenPartialHomeomorph.continuousAt_symm htn).comp_of_eq
        (hq.continuous.continuousAt.prodMk (t.continuousAt (t.mem_source.2 hy)).snd) rfl,
        t'.proj_symm_apply htn, fun m hm hmn => ?_⟩
      have h3 := t'.toOpenPartialHomeomorph.symm.injOn (t'.mem_target.2 (hm ▸ hy')) htn hmn
      exact t.injOn (t.mem_source.2 (hm ▸ hy)) (t.mem_source.2 hy) (Prod.ext
        ((t.coe_fst' (hm ▸ hy)).trans (hm.trans (t.coe_fst' hy).symm)) (Prod.ext_iff.1 h3).2)

end Published3.BranchedDoubleCover

namespace Manifold.IsBranchedDoubleCoverOfBall

open Set Topology Metric Published3.BranchedDoubleCover
open scoped Manifold ContDiff

/-- A point of the plane `y₂ = y₃ = 0` in the half-space `y₀ ≥ 0` has arbitrarily small tubes
`Y × ℂ`, in which the plane is the axis. -/
theorem exists_tube_halfSpace {b : EuclideanSpace ℝ (Fin 4)} (h0 : 0 ≤ b 0) (h2 : b 2 = 0)
    (h3 : b 3 = 0) {U : Set (EuclideanSpace ℝ (Fin 4))} (hU : U ∈ 𝓝 b) :
    ∃ (Y : Set (ℝ × ℝ)) (j : Y × ℂ → EuclideanSpace ℝ (Fin 4))
      (W : Set (EuclideanSpace ℝ (Fin 4))), Convex ℝ Y ∧ Y.Nonempty ∧ IsEmbedding j ∧ IsOpen W ∧
      b ∈ W ∧ W ⊆ U ∧ range j = W ∩ {y | 0 ≤ y 0} ∧ ∀ q, j q 2 = 0 ∧ j q 3 = 0 ↔ q.2 = 0 := by
  let L : (ℝ × ℝ) × ℂ → EuclideanSpace ℝ (Fin 4) := fun q => !₂[q.1.1, q.1.2, q.2.re, q.2.im]
  let k : EuclideanSpace ℝ (Fin 4) → (ℝ × ℝ) × ℂ := fun y => ((y 0, y 1), ⟨y 2, y 3⟩)
  have hL : Continuous L := by fun_prop
  have hk : Continuous k := (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin 4) =>
    (y 0, y 1)).prodMk (Complex.equivRealProdCLM.symm.continuous.comp
      (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin 4) => (y 2, y 3)))
  have hLk : ∀ y, L (k y) = y := fun y => by
    ext i
    fin_cases i <;> rfl
  have hkL : Function.LeftInverse k L := fun q => rfl
  have hkb : k b = ((b 0, b 1), 0) := Prod.ext rfl (Complex.ext h2 h3)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1
    (hL.continuousAt.preimage_mem_nhds (x := k b) (by rwa [hLk]))
  rw [hkb, ← ball_prod_same] at hrU
  let s := OpenPartialHomeomorph.univBall (0 : ℂ) r
  have hs : IsOpenEmbedding s :=
    s.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hsr : range s = ball 0 r := by
    rw [← image_univ, ← OpenPartialHomeomorph.univBall_source (0 : ℂ) r,
      s.image_source_eq_target, OpenPartialHomeomorph.univBall_target _ hr]
  refine ⟨ball (b 0, b 1) r ∩ {u | 0 ≤ u.1}, fun q => L (q.1, s q.2),
    k ⁻¹' (ball (b 0, b 1) r ×ˢ ball 0 r), (convex_ball _ _).inter ?_, ⟨_, mem_ball_self hr, h0⟩,
    (hkL.isEmbedding hk hL).comp (IsEmbedding.subtypeVal.prodMap hs.isEmbedding),
    (isOpen_ball.prod isOpen_ball).preimage hk, ?_, fun y hy => ?_, ?_, fun q => ?_⟩
  · exact (convex_Ici (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
  · rw [mem_preimage, hkb]
    exact ⟨mem_ball_self hr, mem_ball_self hr⟩
  · rw [← hLk y]
    exact hrU hy
  · ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨⟨q.1.2.1, hsr ▸ mem_range_self q.2⟩, q.1.2.2⟩
    · rintro ⟨⟨h1, h4⟩, h5⟩
      obtain ⟨z, hz⟩ := hsr.symm.subset h4
      exact ⟨(⟨(k y).1, h1, h5⟩, z), (congrArg (fun w => L ((k y).1, w)) hz).trans (hLk y)⟩
  · exact Complex.ext_iff.symm.trans
      (hs.injective.eq_iff' (OpenPartialHomeomorph.univBall_apply_zero _ _))

variable {N N' : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 4) N]
  [IsManifold (𝓡∂ 4) 1 N] [TopologicalSpace N'] [ChartedSpace (EuclideanHalfSpace 4) N']
  [IsManifold (𝓡∂ 4) 1 N'] {o : Orientation (𝓡∂ 4) N} {o' : Orientation (𝓡∂ 4) N'}
  {π : N → EuclideanSpace ℝ (Fin 4)} {π' : N' → EuclideanSpace ℝ (Fin 4)}
  {F : Set (EuclideanSpace ℝ (Fin 4))}

/-- **Uniqueness.**  Any two double covers of the 4-ball branched along the same properly embedded
surface are homeomorphic over the ball. -/
theorem exists_homeomorph (h : IsBranchedDoubleCoverOfBall o π F)
    (h' : IsBranchedDoubleCoverOfBall o' π' F) : ∃ ψ : N ≃ₜ N', ∀ y, π' (ψ y) = π y := by
  have hc : Convex ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) := convex_closedBall 0 1
  have := hc.locallyPathConnectedSpace
  have := hc.contractibleSpace ⟨0, by simp⟩
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_of_tubes (of_isBranchedDoubleCoverOfBall h)
    (of_isBranchedDoubleCoverOfBall h') fun b hb => by
      obtain ⟨φ, -, hbs, hball, hFφ, -⟩ := h.2.2.2.2.2.2.2 b hb
      obtain ⟨-, h0, h2, h3⟩ := hFφ.subset ⟨b, ⟨hbs, hb⟩, rfl⟩
      obtain ⟨Y, j, W, hY, hYn, hj, hW, hbW, hWφ, hjW, hj0⟩ :=
        exists_tube_halfSpace h0 h2 h3 (φ.open_target.mem_nhds (φ.map_source hbs))
      have hjW' : ∀ q, j q ∈ W ∩ {y | 0 ≤ y 0} := fun q => hjW ▸ mem_range_self q
      have hjb : ∀ q, φ.symm (j q) ∈ closedBall 0 1 := fun q => by
        obtain ⟨x, ⟨hxs, hx⟩, hxj⟩ := hball.symm.subset ⟨hWφ (hjW' q).1, (hjW' q).2⟩
        rwa [← hxj, φ.left_inv hxs]
      have := hY.locallyPathConnectedSpace
      have := hY.contractibleSpace hYn
      refine ⟨Y, inferInstance, fun q => ⟨φ.symm (j q), hjb q⟩, inferInstance, inferInstance,
        ⟨?_, ?_⟩, ?_, fun q => ?_⟩
      · exact (IsEmbedding.subtypeVal.comp (φ.toHomeomorphSourceTarget.symm.isEmbedding.comp
          (hj.codRestrict φ.target fun q => hWφ (hjW' q).1))).codRestrict _ hjb
      · convert (φ.isOpen_inter_preimage hW).preimage continuous_subtype_val using 1
        ext x
        constructor
        · rintro ⟨q, rfl⟩
          exact ⟨φ.map_target (hWφ (hjW' q).1), by
            rw [mem_preimage, φ.right_inv (hWφ (hjW' q).1)]; exact (hjW' q).1⟩
        · rintro ⟨hxs, hxW⟩
          obtain ⟨q, hq⟩ := hjW.symm.subset ⟨hxW, (hball.subset ⟨_, ⟨hxs, x.2⟩, rfl⟩).2⟩
          exact ⟨q, Subtype.ext ((congrArg φ.symm hq).trans (φ.left_inv hxs))⟩
      · obtain ⟨q, hq⟩ := hjW.symm.subset ⟨hbW, h0⟩
        exact ⟨q, Subtype.ext ((congrArg φ.symm hq).trans (φ.left_inv hbs))⟩
      · rw [← hj0]
        refine ⟨fun hq => ?_, fun hq => ?_⟩
        · have h1 := (hFφ.subset ⟨_, ⟨φ.map_target (hWφ (hjW' q).1), hq⟩, rfl⟩).2.2
          rwa [φ.right_inv (hWφ (hjW' q).1)] at h1
        · obtain ⟨x, ⟨hxs, hx⟩, hxj⟩ := hFφ.symm.subset ⟨hWφ (hjW' q).1, (hjW' q).2, hq⟩
          show φ.symm (j q) ∈ F
          rwa [← hxj, φ.left_inv hxs]
  have h1 : ∀ y, π y ∈ closedBall 0 1 := fun y => h.2.2.2.1 ▸ mem_range_self y
  have h1' : ∀ y, π' y ∈ closedBall 0 1 := fun y => h'.2.2.2.1 ▸ mem_range_self y
  exact ⟨⟨⟨fun y => ψ ⟨y, h1 y⟩, fun y => ψ.symm ⟨y, h1' y⟩, fun y => by simp, fun y => by simp⟩,
    by fun_prop, by fun_prop⟩, fun y => congrArg Subtype.val (hψ ⟨y, h1 y⟩)⟩

end Manifold.IsBranchedDoubleCoverOfBall
