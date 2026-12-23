import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Normal.OffState
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.StandardTubes
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.StandardTubesSurgery
import Canon.Other.Proofs.Lemmas.Knot.GridLinking
import Canon.Other.Proofs.Lemmas.Manifold.Casson.DiagonalPresentation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnionPresentation
import Canon.Other.Proofs.FiniteType.HomologySphere.Filtration

/-!
# The members of a Y-graph bracket presented in space

A homology sphere is surgery on a link, and disjoint Y-graphs in it are read in space off the
link. The member of the bracket for a set of Y-graphs is presented by the link with all curves,
the first ellipses of the other Y-graphs lifted off, one choice of framing numbers serving for
all sets.

## Main results

* `Canon.YGraphModel.exists_spatial_presentations`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Canon.YGraphModel

open Link (tubeCover)
open BorromeanTubes (standardTubes componentMap componentCentre)

private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {K : Link} {d : ℕ} {W : Set V} {E : Fin d → V → V}

/-- The core and the longitude of a standard tube read in space. -/
private theorem areDisjointLoops_tube (hE : IsSpatialFamily K W E)
    (hW : ∀ c, tubeRegion c ⊆ W) (a : Fin d × Bool × Fin 3) :
    AreDisjointLoops (fun t => E a.1 (standardTubes a.2 (tubeCover (t, 0))))
      (fun t => E a.1 (standardTubes a.2 (tubeCover (t, 1)))) := by
  have ht := ((isStandardYGraphTubes_standardTubes.1 a.2).1.1)
  have hmem : ∀ q, standardTubes a.2 q ∈ W := fun q =>
    hW _ (range_standardTubes_subset _ (mem_range_self q))
  have hs : ∀ w : ℂ, ContDiff ℝ 1 fun t => E a.1 (standardTubes a.2 (tubeCover (t, w))) :=
    fun w => contDiff_iff_contDiffAt.2 fun t =>
        ((hE.contDiffAt a.1 (hmem _)).of_le (by simp)).comp t
      ((((CircleSurgery.isLocalDiffeomorph_tubeCover (t, w)).comp _ _
        (ht.isLocalDiffeomorph _)).contMDiffAt.contDiffAt.of_le (by simp)).comp t
          (f := fun t : ℝ => (t, w)) (by fun_prop))
  have hp : ∀ w : ℂ, Periodic (fun t => E a.1 (standardTubes a.2 (tubeCover (t, w)))) 1 :=
    fun w t => by
      show E a.1 (standardTubes a.2 (tubeCover (t + 1, w))) = _
      rw [show tubeCover (t + 1, w) = tubeCover (t, w) from
        Prod.ext (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩) rfl]
  exact ⟨hs 0, hs 1, hp 0, hp 1, fun s t e => zero_ne_one (α := ℂ) (congrArg Prod.snd
    (ht.isOpenEmbedding.injective (hE.injOn a.1 (hmem _) (hmem _) e)))⟩

/-- Read in space, the longitude of the tube of an ellipse does not link it: it shrinks to a point
just above the disc. -/
private theorem linkingNumber_ellipse (hE : IsSpatialFamily K W E) (hW : ∀ c, tubeRegion c ⊆ W)
    (i : Fin d) (j : Fin 3) :
    Canon.linkingNumber (areDisjointLoops_tube hE hW (i, false, j)) = 0 := by
  set A := componentMap (false, j) with hA
  set P : V := EuclideanSpace.single 2 (1 / 50 : ℝ) with hP
  set δ : ℝ → V := fun t => A.symm (standardTubes (false, j) (tubeCover (t, 1))) with hδ
  have hstd : ∀ q, standardTubes (false, j) q =
      A (UnknotTube.tube (q.1, BorromeanTubes.squeeze (1 / 100) q.2)) := fun q => by
    simp [standardTubes, BorromeanTubes.affineTube, componentCentre, hA]
  have hδR : ∀ t, δ t 0 ^ 2 + δ t 1 ^ 2 ≤ 11 / 10 ∧ |δ t 2| ≤ 1 / 20 ∧ 0 < δ t 2 := fun t => by
    obtain ⟨h₁, h₂, -⟩ := range_standardTubes_subset (false, j)
      (mem_range_self (tubeCover (t, (1 : ℂ))))
    simp only [componentCentre, sub_zero] at h₁ h₂
    refine ⟨h₁, h₂, ?_⟩
    simp only [hδ, hstd, ContinuousLinearEquiv.symm_apply_apply, UnknotTube.tube_two]
    refine mul_pos (inv_pos.2 (UnknotTube.den_pos _)) ?_
    simp [tubeCover, BorromeanTubes.squeeze, OpenPartialHomeomorph.univUnitBall_apply]
  let x : ℝ → ℝ → V := fun u t => (1 - max 0 (min 1 u)) • δ t + max 0 (min 1 u) • P
  have hx : ∀ u t, A (x u t) ∈ W ∧ 0 < x u t 2 := fun u t => by
    obtain ⟨h₁, h₂, h₃⟩ := hδR t
    have h₀ : 0 ≤ max 0 (min 1 u) := le_max_left _ _
    have h₁' : max 0 (min 1 u) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    set v := max 0 (min 1 u)
    have e0 : x u t 0 = (1 - v) * δ t 0 := by simp [x, hP, v]
    have e1 : x u t 1 = (1 - v) * δ t 1 := by simp [x, hP, v]
    have e2 : x u t 2 = (1 - v) * δ t 2 + v * (1 / 50) := by simp [x, hP, v]
    rw [abs_of_pos h₃] at h₂
    have hpos : 0 < x u t 2 := by
      rw [e2]
      rcases h₀.eq_or_lt with e | e
      · rw [← e]; linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 h₁') h₃.le]
    refine ⟨hW (false, j) ⟨?_, ?_, by simp⟩, hpos⟩ <;>
      simp only [componentCentre, sub_zero, ← hA, ContinuousLinearEquiv.symm_apply_apply]
    · rw [e0, e1]
      have : (1 - v) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      nlinarith [sq_nonneg (δ t 0), sq_nonneg (δ t 1)]
    · rw [abs_of_pos hpos, e2]
      nlinarith
  have hxc : Continuous (uncurry x) := by
    have hδc : Continuous δ := A.symm.continuous.comp
      ((isStandardYGraphTubes_standardTubes.1 (false, j)).1.1.isOpenEmbedding.continuous.comp
        (by unfold tubeCover; fun_prop))
    fun_prop
  have hne : ∀ u t s, E i (standardTubes (false, j) (tubeCover (s, 0))) ≠ E i (A (x u t)) := by
    intro u t s e
    have h := hE.injOn i (hW _ (range_standardTubes_subset _ (mem_range_self _))) (hx u t).1 e
    rw [hstd] at h
    have h2 := congrArg (fun v : V => v 2) (A.injective h)
    simp [UnknotTube.tube_two, tubeCover, BorromeanTubes.squeeze_zero] at h2
    exact (hx u t).2.ne h2
  have hd' : AreDisjointLoops (fun t => E i (standardTubes (false, j) (tubeCover (t, 0))))
      fun _ => E i (A P) :=
    ⟨(areDisjointLoops_tube hE hW (i, false, j)).contDiff_left, contDiff_const,
      (areDisjointLoops_tube hE hW (i, false, j)).periodic_left, fun _ => rfl,
      fun s t e => hne 1 t s (by simpa [x] using e)⟩
  refine (GridPolygon.linkingNumber_eq_of_deformation _ hd' (H := fun u t => E i (A (x u t))) ?_
      (fun u => ?_)
    (fun t => ?_) (fun t => by simp [x]) fun u t s => hne u t s).trans
      (linkingNumber_eq_of_eq_intCast hd' (by simp [gaussLinkingIntegral, Matrix.det_fin_three]))
  · exact continuous_iff_continuousAt.2 fun p => ContinuousAt.comp (g := E i)
      (hE.contDiffAt i (hx p.1 p.2).1).continuousAt (A.continuous.comp hxc).continuousAt
  · have : δ 1 = δ 0 := by
      simp only [hδ]
      rw [show tubeCover (1, (1 : ℂ)) = tubeCover (0, 1) from
        Prod.ext (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩) rfl]
    simp [x, this]
  · simp [x, hδ]

/-- The members of a Y-graph bracket are presented by one link in space with the curves of the
Y-graphs, the first ellipse lifted off outside the set, with one choice of framing numbers. -/
theorem exists_spatial_presentations {M : OrientedHomologySphere} {d : ℕ}
    {e : Fin d → V → M.carrier} {τ : Fin d × Bool × Fin 3 → Circle × ℂ → M.carrier}
    {N : Finset (Fin d) → OrientedHomologySphere}
    (hY : IsYGraphSurgeryLink M.orientation e τ)
    (hN : ∀ S, IsFramedSurgery M.orientation (N S).orientation
      fun c : {c : Fin d × Bool × Fin 3 // c.1 ∈ S} => τ c)
    {C : Set V} (hC : IsCompact C) (hCd : C ⊆ yGraphDomain) :
    ∃ (K : Link) (W : Set V) (E : Fin d → V → V)
      (φ : Fin K.numComponents ⊕ (Fin d × Bool × Fin 3) → ℤ),
      IsSpatialFamily K W E ∧ stateRegion ⊆ W ∧ C ⊆ W ∧
      ∀ (S : Finset (Fin d)) (h : Fin d → ℝ) (F : SpatialFramedLink),
        (∀ i ∈ S, h i = 0) → (∀ i ∉ S, h i = 1) → IsStateLink K E h φ Finset.univ F →
          F.IsSurgeryPresentation (N S).orientation := by
  classical
  obtain ⟨F₀, -, -, -, T, ψ, σ, hT, g⟩ := M.exists_diagonal_integralSurgery
  obtain ⟨he, θ, hθ, hτ⟩ := hY
  obtain ⟨ψ', σ', W, E, g', hCW, hE, heq⟩ := exists_spatial_family
    (M := M.toClosedOrientedManifold) g he
    (C := stateRegion ∪ (⋃ c, tubeRegion c) ∪ C)
    ((isCompact_stateRegion.union (isCompact_iUnion isCompact_tubeRegion)).union hC)
    (union_subset (union_subset stateRegion_subset_domain
      (iUnion_subset tubeRegion_subset_domain)) hCd)
  have hR : ∀ c, tubeRegion c ⊆ W := fun c p hp =>
    hCW (.inl (.inr (mem_iUnion.2 ⟨c, hp⟩)))
  have hsW : stateRegion ⊆ W := fun p hp => hCW (.inl (.inl hp))
  let φ : Fin F₀.numComponents ⊕ (Fin d × Bool × Fin 3) → ℤ :=
    Sum.elim F₀.framingNumber fun a => Canon.linkingNumber (areDisjointLoops_tube hE hR a)
  refine ⟨F₀.toLink, W, E, φ, hE, hsW, fun p hp => hCW (.inr hp), fun S h F hS hS' hF => ?_⟩
  have hh : ∀ i, h i = 0 ∨ h i = 1 := fun i =>
    if hi : i ∈ S then .inl (hS i hi) else .inr (hS' i hi)
  obtain ⟨G, hG⟩ := hE.exists_isStateLink hsW hh φ (S ×ˢ Finset.univ)
  have hK : F.IsKirbyEquivalent G :=
    hE.isKirbyEquivalent_off hsW hS hS' (fun i j => linkingNumber_ellipse hE hR i j) hF hG
  -- the member is surgery on the standard tubes of the Y-graphs in the set
  have heS : IsYGraphFamily M.orientation fun i : {i // i ∈ S} => e i :=
    ⟨fun i => he.yGraph i, fun i j hij => he.disjoint fun h => hij (Subtype.ext h)⟩
  let r : {i // i ∈ S} × Bool × Fin 3 ≃ {c : Fin d × Bool × Fin 3 // c.1 ∈ S} :=
    { toFun := fun x => ⟨(x.1.1, x.2), x.1.2⟩
      invFun := fun c => (⟨c.1.1, c.2⟩, c.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h₁ : IsFramedSurgery M.orientation (N S).orientation
      fun x : {i // i ∈ S} × Bool × Fin 3 => e x.1 ∘ θ x.2 := by
    rw [show (fun x : {i // i ∈ S} × Bool × Fin 3 => e x.1 ∘ θ x.2) =
      (fun c : {c : Fin d × Bool × Fin 3 // c.1 ∈ S} => τ c) ∘ r from
        funext fun x => (hτ x.1 x.2).symm]
    exact (hN S).reindex r
  let u : {a // a ∈ S ×ˢ (Finset.univ : Finset (Bool × Fin 3))} ≃
      {i // i ∈ S} × Bool × Fin 3 :=
    { toFun := fun a => (⟨a.1.1, (Finset.mem_product.1 a.2).1⟩, a.1.2)
      invFun := fun x => ⟨(x.1.1, x.2), Finset.mem_product.2 ⟨x.1.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let t : {a // a ∈ S ×ˢ (Finset.univ : Finset (Bool × Fin 3))} → Circle × ℂ → V :=
    fun a => E a.1.1 ∘ standardTubes a.1.2
  have h₂ : IsFramedSurgery M.orientation (N S).orientation
      fun a => ψ' ∘ toSphereThree ∘ t a := by
    rw [show (fun a => ψ' ∘ toSphereThree ∘ t a) =
      (fun x : {i // i ∈ S} × Bool × Fin 3 => e x.1 ∘ standardTubes x.2) ∘ u from
        funext fun a => funext fun q =>
          heq _ _ (hR _ (range_standardTubes_subset _ (mem_range_self q)))]
    exact (heS.isFramedSurgery_standardTubes hθ isStandardYGraphTubes_standardTubes h₁).reindex u
  -- the tubes read in space
  have hmem : ∀ c q, standardTubes c q ∈ W := fun c q =>
    hR c (range_standardTubes_subset c (mem_range_self q))
  have hl : IsFramedLinkTubes (standardOrientation 3) t :=
    { tube := fun a => (isStandardYGraphTubes_standardTubes.1 a.1.2).1.1.comp_of_subset
        (range_subset_iff.2 (hmem _)) (hE.injOn _) (hE.isLocalDiffeomorphAt _) (hE.orientation _)
      disjoint := fun a b hab => by
        show Disjoint _ _
        simp only [t, range_comp]
        by_cases hi : a.1.1 = b.1.1
        · rw [← hi]
          exact disjoint_image_image fun x hx y hy hxy =>
            (isStandardYGraphTubes_standardTubes.2 fun hc =>
              hab (Subtype.ext (Prod.ext hi hc))).ne_of_mem hx hy
              (hE.injOn _ (range_subset_iff.2 (hmem _) hx) (range_subset_iff.2 (hmem _) hy) hxy)
        · exact (hE.disjoint hi).mono (image_mono (range_subset_iff.2 (hmem _)))
            (image_mono (range_subset_iff.2 (hmem _)))
      finite := inferInstance }
  set C' : Set V := ⋃ i, E i '' ⋃ c, tubeRegion c
  have hC' : IsCompact C' := isCompact_iUnion fun i =>
    (isCompact_iUnion isCompact_tubeRegion).image_of_continuousOn fun p hp => by
      obtain ⟨c, hc⟩ := mem_iUnion.1 hp
      exact (hE.contDiffAt i (hR c hc)).continuousAt.continuousWithinAt
  have hC'K : Disjoint C' F₀.toLink.image := disjoint_left.2 fun x hx hk => by
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨c, hc⟩ := mem_iUnion.1 hp
    exact hE.notMem i p (hR c hc) hk
  obtain ⟨eG, heG⟩ := hG
  have hGN : G.IsSurgeryPresentation (N S).orientation := by
    refine g'.isSurgeryPresentation_union hT hl hC' hC'K (fun a => ?_) h₂ eG
      (fun k => ⟨congrArg range (heG (.inl k)).1, (heG (.inl k)).2⟩) fun a => ⟨?_, fun hd => ?_⟩
    · rintro _ ⟨q, rfl⟩
      exact mem_iUnion.2 ⟨_, _, mem_iUnion.2 ⟨_, range_standardTubes_subset _ (mem_range_self q)⟩,
        rfl⟩
    · rw [(heG (.inr a)).1]
      show range (E a.1.1 ∘ fun s => stateCurve (h a.1.1) a.1.2 s) = _
      rw [range_comp, hS _ (Finset.mem_product.1 a.2).1, range_stateCurve_zero,
        ← (isStandardYGraphTubes_standardTubes.1 a.1.2).1.1.range_core, ← range_comp]
      rfl
    · exact (heG (.inr a)).2
  obtain ⟨Y, hY⟩ := F.exists_isSurgeryPresentation
  obtain ⟨f, hf⟩ := hK.exists_diffeomorph (Y := (N S).toClosedOrientedManifold) hY hGN
  exact hY.map_diffeomorph f hf

end Canon.YGraphModel

end
