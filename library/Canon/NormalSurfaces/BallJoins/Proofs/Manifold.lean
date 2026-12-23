/-
Balls in closed 3-manifolds: the sphere of a ball is its frontier.
-/
import Canon.TopManifold.Closed
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.NormalSurfaces.BallJoins.Proofs.Union

/-!
# Balls in a closed 3-manifold

In a closed 3-manifold the sphere of an embedded ball is the frontier of the ball, by invariance of
domain.  So balls joined along a disc need no record of their spheres.

## Main results

* `NormalSurfaces.inter_eq_frontier_of_isBallPair`: the sphere is the frontier.
* `NormalSurfaces.isBallPair_union_manifold`: a ball added along a disc of its sphere.
* `NormalSurfaces.nonempty_homeomorph_sphere_of_two_balls`: two balls with a common frontier.
-/

open Set Metric Topology BallCut

namespace NormalSurfaces

variable {M : Type*} [TopologicalSpace M]

/-- The inside of a ball in a closed 3-manifold is open. -/
theorem diff_subset_interior_of_isBallPair (hM : TopManifold.IsClosedManifold 3 M) {A T : Set M}
    (h : IsBallPair (EuclideanSpace ℝ (Fin 3)) A T) : A \ T ⊆ interior A := by
  have : T2Space M := hM.2.1
  obtain ⟨a, ha⟩ := h
  have hcharts := hM.2.2.2
  let v : ball (0 : (EuclideanSpace ℝ (Fin 3))) 1 → M := fun p =>
      a.symm ⟨p, ball_subset_closedBall p.2⟩
  have hv : Continuous v :=
    continuous_subtype_val.comp (a.symm.continuous.comp (by fun_prop))
  have hvi : Function.Injective v := fun p q e => Subtype.ext
    (congrArg Subtype.val (a.symm.injective (Subtype.ext e)) :)
  have hopen : IsOpen (range v) := by
    refine image_univ (f := v) ▸ ?_
    refine Brouwer.isOpenMap_of_continuous_of_injective (E := (EuclideanSpace ℝ (Fin 3)))
        (F := (EuclideanSpace ℝ (Fin 3))) rfl
      (ι := (Subtype.val :
          {y : (EuclideanSpace ℝ (Fin 3)) // ∀ i : Fin 3, (i : ℕ) + 1 = 3 → 0 ≤ y i} →
          (EuclideanSpace ℝ (Fin 3))))
      continuous_subtype_val Subtype.val_injective ?_ (fun q => ?_) hv hvi _ isOpen_univ
    · intro p
      have : Nonempty (ball (0 : (EuclideanSpace ℝ (Fin 3))) 1) := ⟨p⟩
      exact ⟨isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph, by simp⟩
    · obtain ⟨Φ, hΦ, -⟩ := hcharts q
      exact ⟨Φ, hΦ⟩
  intro x hx
  have hlt : ‖(a ⟨x, hx.1⟩ : (EuclideanSpace ℝ (Fin 3)))‖ < 1 := lt_of_le_of_ne
    (mem_closedBall_zero_iff.1 (a ⟨x, hx.1⟩).2) fun e => hx.2 ((ha ⟨x, hx.1⟩).2 e)
  refine mem_interior.2 ⟨range v, ?_, hopen, ⟨a ⟨x, hx.1⟩, mem_ball_zero_iff.2 hlt⟩, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact (a.symm _).2
  · simp [v]

/-- **The sphere of a ball in a closed 3-manifold is the frontier of the ball.** -/
theorem inter_eq_frontier_of_isBallPair (hM : TopManifold.IsClosedManifold 3 M) {A T : Set M}
    (h : IsBallPair (EuclideanSpace ℝ (Fin 3)) A T) : A ∩ T = frontier A := by
  have : T2Space M := hM.2.1
  obtain ⟨a, ha⟩ := h
  have hA : IsClosed A := IsBallPair.isClosed ⟨a, ha⟩
  have hcharts := hM.2.2.2
  rw [hA.frontier_eq]
  -- the inside of the ball is open
  have hin : A \ T ⊆ interior A := diff_subset_interior_of_isBallPair hM ⟨a, ha⟩
  refine Subset.antisymm ?_ fun x hx => ⟨hx.1, by_contra fun hT => hx.2 (hin ⟨hx.1, hT⟩)⟩
  -- no point of the sphere is inside
  rintro x ⟨hxA, hxT⟩
  refine ⟨hxA, fun hx => ?_⟩
  obtain ⟨Φ, hΦ, hpos⟩ := hcharts x
  let H : Set (EuclideanSpace ℝ (Fin 3)) := {y | ∀ i : Fin 3, (i : ℕ) + 1 = 3 → 0 < y i}
  have hH : IsOpen H := by
    simp only [H, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (by fun_prop)
  let J : {y : (EuclideanSpace ℝ (Fin 3)) // ∀ i : Fin 3, (i : ℕ) + 1 = 3 → 0 ≤ y i} →
      (EuclideanSpace ℝ (Fin 3)) := Subtype.val
  have hU : IsOpen (J '' (Φ '' (Φ.source ∩ interior A) ∩ J ⁻¹' H)) := by
    obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1
      ((Φ.isOpen_image_of_subset_source (Φ.open_source.inter isOpen_interior)
        inter_subset_left).inter (hH.preimage continuous_subtype_val))
    have : J '' (Φ '' (Φ.source ∩ interior A) ∩ J ⁻¹' H) = O ∩ H := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨show z ∈ Subtype.val ⁻¹' O from hOeq ▸ hz, hz.2⟩
      · rintro ⟨hyO, hyH⟩
        refine ⟨⟨y, fun i hi => (hyH i hi).le⟩, ?_, rfl⟩
        exact hOeq ▸ (show (⟨y, fun i hi => (hyH i hi).le⟩ :
          {y : (EuclideanSpace ℝ (Fin 3)) // ∀ i : Fin 3, (i : ℕ) + 1 = 3 → 0 ≤ y i})
              ∈ Subtype.val ⁻¹' O from hyO)
    exact this ▸ hO.inter hH
  classical
  let f : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) := fun y =>
    if hy : ∀ i : Fin 3, (i : ℕ) + 1 = 3 → 0 ≤ y i then
      if hA' : Φ.symm ⟨y, hy⟩ ∈ A then (a ⟨_, hA'⟩ : (EuclideanSpace ℝ (Fin 3))) else 0 else 0
  have hf : ∀ z ∈ Φ '' (Φ.source ∩ interior A), ∃ hA' : Φ.symm z ∈ A,
      f (J z) = (a ⟨_, hA'⟩ : (EuclideanSpace ℝ (Fin 3))) := by
    rintro _ ⟨w, hw, rfl⟩
    have hwA : Φ.symm (Φ w) ∈ A := by rw [Φ.left_inv hw.1]; exact interior_subset hw.2
    exact ⟨hwA, by simp only [f, J, dif_pos (Φ w).2, Subtype.coe_eta, dif_pos hwA]⟩
  have hcont : ContinuousOn f (J '' (Φ '' (Φ.source ∩ interior A) ∩ J ⁻¹' H)) := by
    rw [(IsEmbedding.subtypeVal).isInducing.continuousOn_image_iff]
    refine ContinuousOn.mono ?_ inter_subset_left
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun z : Φ '' (Φ.source ∩ interior A) =>
        (a ⟨Φ.symm z, (hf z z.2).1⟩ : (EuclideanSpace ℝ (Fin 3))) := by
      refine continuous_subtype_val.comp (a.continuous.comp (Continuous.subtype_mk ?_ _))
      exact (Φ.continuousOn_symm.mono (by
        rintro _ ⟨w, hw, rfl⟩
        exact Φ.map_source hw.1)).comp_continuous continuous_subtype_val fun z => z.2
    exact hc.congr fun z => ((hf z z.2).2).symm
  have hinj : InjOn f (J '' (Φ '' (Φ.source ∩ interior A) ∩ J ⁻¹' H)) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ e
    obtain ⟨h1, e1⟩ := hf z hz.1
    obtain ⟨h2, e2⟩ := hf z' hz'.1
    rw [e1, e2] at e
    have e' : Φ.symm z = Φ.symm z' := congrArg Subtype.val (a.injective (Subtype.ext e))
    obtain ⟨w, hw, rfl⟩ := hz.1
    obtain ⟨w', hw', rfl⟩ := hz'.1
    rw [Φ.left_inv hw.1, Φ.left_inv hw'.1] at e'
    rw [e']
  have himg := Brouwer.isOpen_image_of_injOn_of_finrank_eq (E := (EuclideanSpace ℝ (Fin 3)))
      (F := (EuclideanSpace ℝ (Fin 3))) rfl hU hcont hinj
  have hsub : f '' (J '' (Φ '' (Φ.source ∩ interior A) ∩ J ⁻¹' H))
      ⊆ closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1 := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨h1, e1⟩ := hf z hz.1
    rw [e1]
    exact (a _).2
  have hmem : (a ⟨x, hxA⟩ : (EuclideanSpace ℝ (Fin 3)))
      ∈ f '' (J '' (Φ '' (Φ.source ∩ interior A) ∩ J ⁻¹' H)) := by
    refine ⟨J (Φ x), ⟨Φ x, ⟨⟨x, ⟨hΦ, hx⟩, rfl⟩, hpos⟩, rfl⟩, ?_⟩
    obtain ⟨h1, e1⟩ := hf (Φ x) ⟨x, ⟨hΦ, hx⟩, rfl⟩
    rw [e1]
    simp only [Φ.left_inv hΦ]
  have hball : (a ⟨x, hxA⟩ : (EuclideanSpace ℝ (Fin 3)))
      ∈ interior (closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1) :=
    mem_interior.2 ⟨_, hsub, himg, hmem⟩
  rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at hball
  exact hball.ne ((ha ⟨x, hxA⟩).1 hxT)

/-- A ball in a closed 3-manifold is a ball bounded by its frontier. -/
theorem isBallPair_frontier (hM : TopManifold.IsClosedManifold 3 M) {A T : Set M}
    (h : IsBallPair (EuclideanSpace ℝ (Fin 3)) A T) : IsBallPair (EuclideanSpace ℝ (Fin 3))
        A (frontier A) := by
  have e := inter_eq_frontier_of_isBallPair hM h
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun x => ?_⟩
  rw [← ha, ← e]
  simp only [mem_inter_iff, x.2, true_and]

/-- **A ball added to another along a disc of its own sphere gives a ball.** -/
theorem isBallPair_union_manifold (hM : TopManifold.IsClosedManifold 3 M) {K T B R D C : Set M}
    (hK : IsBallPair (EuclideanSpace ℝ (Fin 3)) K T)
        (hB : IsBallPair (EuclideanSpace ℝ (Fin 3)) B R)
    (hD : IsBallPair (EuclideanSpace ℝ (Fin 2)) D C) (hint : K ∩ B = D) (hDR : D ⊆ R) :
    IsBallPair (EuclideanSpace ℝ (Fin 3)) (K ∪ B) (frontier (K ∪ B)) := by
  have : T2Space M := hM.2.1
  refine isBallPair_frontier hM (isBallPair_union (isBallPair_frontier hM hK) hB hD hint ?_ hDR)
  intro x hx
  have hxK : x ∈ K := (hint.symm.subset hx).1
  rw [hK.isClosed.frontier_eq]
  refine ⟨hxK, fun hxi => ?_⟩
  have hxB : x ∈ B ∩ R := ⟨(hint.symm.subset hx).2, hDR hx⟩
  rw [inter_eq_frontier_of_isBallPair hM hB, hB.isClosed.frontier_eq] at hxB
  -- near the point there are points inside the added ball, and these are off the first ball
  obtain ⟨φ, hφ, hφr, hφR⟩ := exists_isEmbedding_of_isBallPair hB
  obtain ⟨p, hp⟩ := hφr.symm.subset hxB.1
  have hd : p ∈ closure {q : closedBall (0 : (EuclideanSpace ℝ (Fin 3)))
      1 | ‖(q : (EuclideanSpace ℝ (Fin 3)))‖ < 1} := by
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage]
    refine closure_mono ?_ ((closure_ball (0 : (EuclideanSpace ℝ (Fin 3))) one_ne_zero).symm.subset
        p.2)
    exact fun v hv => ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv, rfl⟩
  obtain ⟨q, hq, hqlt⟩ := mem_closure_iff.1 hd _ (hφ.continuous.isOpen_preimage _ isOpen_interior)
    (show p ∈ φ ⁻¹' interior K by rw [mem_preimage, hp]; exact hxi)
  have hqB : φ q ∈ B := hφr ▸ mem_range_self q
  have hqD : φ q ∈ D := hint ▸ ⟨interior_subset hq, hqB⟩
  obtain ⟨q', hq', e⟩ := hφR.symm.subset ⟨hqB, hDR hqD⟩
  exact (hqlt : ‖(q : (EuclideanSpace ℝ (Fin 3)))‖ < 1).ne (hφ.injective e ▸ hq')

/-- **Two balls that cover a closed 3-manifold and meet in both frontiers make the 3-sphere.** -/
theorem nonempty_homeomorph_sphere_of_two_balls (hM : TopManifold.IsClosedManifold 3 M)
    {A T B R : Set M} (hA : IsBallPair (EuclideanSpace ℝ (Fin 3)) A T)
        (hB : IsBallPair (EuclideanSpace ℝ (Fin 3)) B R) (hcov : A ∪ B = univ)
    (hint : A ∩ B = frontier A) (hfr : frontier A = frontier B) :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have : T2Space M := hM.2.1
  refine nonempty_homeomorph_sphere_of_isBallPair (isBallPair_frontier hM hA)
    (hfr ▸ isBallPair_frontier hM hB) hcov hint.subset ?_
  rw [inter_eq_right.2 hA.isClosed.frontier_subset, hfr,
    inter_eq_right.2 hB.isClosed.frontier_subset]

end NormalSurfaces
