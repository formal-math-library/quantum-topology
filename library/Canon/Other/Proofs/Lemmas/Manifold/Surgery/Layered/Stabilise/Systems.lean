import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Tube
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Sides
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Complements
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Maximal
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Outside

/-!
# Systems of curves on the bent surface

Two curves on the frontier of the bent side which meet once inside the ball, and the lifts of a
cut system off the bend, make a cut system of the bent surface; lifts of non-separating curves
stay non-separating.

## Main results

* `IsSideCollar.exists_curve`, `IsSideCollar.meetsOnce`: curves on the frontier, on the surface;
* `IsLevelMap.isPreconnected_compl_lift`;
* `IsLevelMap.exists_cutVertex`: the system one larger.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

section Frontier

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  {F' : Type} [TopologicalSpace F'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F']
  [IsManifold (𝓡 2) ∞ F'] {C' : F' × ℝ → X} {V : Set X}

omit [IsManifold (𝓡 2) ∞ F'] in
/-- The collar read along the level zero differentiates through the first factor. -/
private theorem hasMFDerivAt_levelZero (hC' : IsSideCollar C' V) (q : F') :
    HasMFDerivAt (𝓡 2) (𝓡 3) (fun p => C' (p, 0)) q
      ((mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C' (q, 0)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod 0)) :=
  ((hC'.isLocalDiffeomorph.mdifferentiable (by simp) _).hasMFDerivAt).comp q
    ((hasMFDerivAt_id q).prodMk (hasMFDerivAt_const (0 : ℝ) q))

omit [IsManifold (𝓡 2) ∞ F'] in
/-- A curve on the frontier of a side is a curve on the surface of a collar. -/
theorem IsSideCollar.exists_curve [Nonempty F'] (hC' : IsSideCollar C' V)
    (γ : SimpleClosedCurve (𝓡 3) X) (hγ : γ.range ⊆ frontier V) :
    ∃ γ' : SimpleClosedCurve (𝓡 2) F', ∀ t, C' (γ' t, 0) = γ t := by
  have hfr : ∀ t, ∃ q, C' (q, 0) = γ t := fun t => by
    obtain ⟨⟨q, s⟩, ⟨-, rfl : s = 0⟩, hq⟩ := hC'.frontier_eq ▸ hγ (mem_range_self t)
    exact ⟨q, hq⟩
  let f : ℝ → F' := fun t => (invFun C' (γ.toFun t)).1
  have hf : ∀ t, C' (f t, 0) = γ.toFun t := fun t => by
    obtain ⟨q, hq⟩ := hfr t
    simp only [f, ← hq, leftInverse_invFun hC'.injective (q, (0 : ℝ))]
  have hs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ f := fun t => by
    obtain ⟨q, hq⟩ := hfr t
    have hinv : ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ (invFun C') (γ.toFun t) :=
      (hC'.isLocalDiffeomorph.toPartialDiffeomorphOfInjective
        hC'.injective).contMDiffOn_invFun.contMDiffAt
          (hC'.isLocalDiffeomorph.isOpen_range.mem_nhds ⟨(q, 0), hq⟩)
    exact contMDiffAt_fst.comp t (hinv.comp t (γ.contMDiff_toFun t))
  refine ⟨⟨f, hs, fun t => by simp only [f, γ.periodic t], fun s t e => γ.injective_mod s t ?_,
    fun t h0 => γ.immersion t ?_⟩, hf⟩
  · rw [← hf s, ← hf t, e]
  · rw [show γ.toFun = (fun p => C' (p, 0)) ∘ f from funext fun u => (hf u).symm,
      mfderiv_comp t (hasMFDerivAt_levelZero hC' (f t)).mdifferentiableAt
        (hs.mdifferentiableAt (by simp))]
    exact (congrArg (mfderiv (𝓡 2) (𝓡 3) (fun p => C' (p, 0)) (f t)) h0).trans (map_zero _)

omit [IsManifold (𝓡 2) ∞ F'] in
/-- Curves on the frontier meeting once with independent velocities meet once on the surface. -/
theorem IsSideCollar.meetsOnce (hC' : IsSideCollar C' V) {a b : SimpleClosedCurve (𝓡 3) X}
    {a' b' : SimpleClosedCurve (𝓡 2) F'} (ha : ∀ t, C' (a' t, 0) = a t)
    (hb : ∀ t, C' (b' t, 0) = b t) {s t : ℝ} (hst : a s = b t)
    (hmeet : a.range ∩ b.range = {a s}) (hind : LinearIndependent ℝ ![a.velocity s, b.velocity t]) :
    a'.MeetsOnce b' := by
  have hinj : Injective fun p : F' => C' (p, 0) := fun p q h => congrArg Prod.fst (hC'.injective h)
  have himg : ∀ (c : SimpleClosedCurve (𝓡 3) X) (c' : SimpleClosedCurve (𝓡 2) F'),
      (∀ u, C' (c' u, 0) = c u) → (fun p => C' (p, 0)) '' c'.range = c.range := fun c c' hc => by
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext hc)
  refine ⟨fun u v huv => ?_, ?_⟩
  · have hu : a u ∈ a.range ∩ b.range :=
      ⟨mem_range_self u, v, ((hb v).symm.trans (by rw [← huv, ha u])).trans rfl⟩
    rw [hmeet, mem_singleton_iff] at hu
    have hv : b v = b t := by rw [← hb v, ← huv, ha u, hu, hst]
    obtain ⟨m, rfl⟩ := a.injective_mod s u hu.symm
    obtain ⟨n, rfl⟩ := b.injective_mod t v hv.symm
    set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 2) (𝓡 3) (fun p => C' (p, 0)) (a' (s + m))
    have hvel : ∀ (c : SimpleClosedCurve (𝓡 3) X) (c' : SimpleClosedCurve (𝓡 2) F'),
        (∀ u, C' (c' u, 0) = c u) → ∀ u, mfderiv (𝓡 2) (𝓡 3) (fun p => C' (p, 0)) (c' u)
          (c'.velocity u) = c.velocity u := fun c c' hc u => by
      unfold SimpleClosedCurve.velocity
      rw [show c.toFun = (fun p => C' (p, 0)) ∘ c'.toFun from funext fun w => (hc w).symm,
        mfderiv_comp u (hasMFDerivAt_levelZero hC' (c' u)).mdifferentiableAt
          (c'.contMDiff_toFun.mdifferentiableAt (by simp))]
      rfl
    have h1 : L (a'.velocity (s + m)) = a.velocity s := by
      rw [show L (a'.velocity (s + m)) = _ from hvel a a' ha (s + m), a.velocity_add_int]
    have h2 : L (b'.velocity (t + n)) = b.velocity t := by
      have := hvel b b' hb (t + n)
      rw [← huv, b.velocity_add_int] at this
      exact this
    have hli : LinearIndependent ℝ ![a'.velocity (s + m), b'.velocity (t + n)] := by
      refine LinearIndependent.of_comp L.toLinearMap ?_
      convert hind using 1
      funext i
      fin_cases i <;> simp [h1, h2]
    have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp)
    rwa [Matrix.range_cons_cons_empty] at hspan
  · rw [← ncard_image_of_injective _ hinj, image_inter hinj, himg a a' ha, himg b b' hb, hmeet,
      ncard_singleton]

end Frontier

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [T2Space F] [CompactSpace F] {F' : Type} [TopologicalSpace F']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F'] [IsManifold (𝓡 2) ∞ F'] [T2Space F']
  [CompactSpace F'] [ConnectedSpace F']
  {π : EuclideanSpace ℝ (Fin 2) → F} {h : PlaneLine → ℝ} {B : ℝ} {k : F' → F × ℝ}

namespace IsLevelMap

omit [T2Space F] [CompactSpace F] [IsManifold (𝓡 2) ∞ F'] [T2Space F'] [CompactSpace F']
  [ConnectedSpace F'] in
/-- A point of the surface is left over the outside next to the bend. -/
private theorem exists_ring (K : IsLevelMap π h B k) {W : Set F} (hW : IsOpen W)
    (hsub : Wᶜ ⊆ bentOutside π B) (hB : 0 < B) :
    ∃ r, Real.sqrt (B + 2) < r ∧ π '' Metric.ball 0 r ⊆ W ∧
      π '' {x | ‖x‖ ^ 2 ≤ B + 2} = π '' Metric.closedBall 0 (Real.sqrt (B + 2)) := by
  have e : {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ^ 2 ≤ B + 2} =
      Metric.closedBall 0 (Real.sqrt (B + 2)) := by
    ext x
    rw [mem_ofPred_eq, mem_closedBall_zero_iff, Real.le_sqrt (norm_nonneg x) (by linarith)]
  have hin : Metric.closedBall 0 (Real.sqrt (B + 2)) ⊆ π ⁻¹' W := fun x hx => by
    by_contra hn
    exact hsub hn ⟨x, e.symm ▸ hx, rfl⟩
  obtain ⟨δ, hδ, hδW⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    (Real.sqrt (B + 2))).exists_thickening_subset_open
      (hW.preimage K.isLocalDiffeomorph_plane.contMDiff.continuous) hin
  rw [thickening_closedBall hδ (Real.sqrt_nonneg _)] at hδW
  exact ⟨δ + Real.sqrt (B + 2), by linarith, image_subset_iff.2 hδW, congrArg _ e⟩

/-- Off the lift of a closed set of the outside with connected complement the bent surface is
connected, and there is such a point over the outside. -/
theorem isPreconnected_compl_lift (K : IsLevelMap π h B k) (hB : 0 < B) {S : Set F}
    (hS : IsClosed S) (hSO : S ⊆ bentOutside π B) (hc : IsPreconnected Sᶜ) :
    IsPreconnected (outsideLift k '' S)ᶜ ∧ ∃ p ∈ bentOutside π B, p ∉ S := by
  obtain ⟨r, hr, hrS, he⟩ := K.exists_ring hS.isOpen_compl (by rwa [compl_compl]) hB
  have hsqrt := Real.sqrt_nonneg (B + 2)
  have hπ := K.isLocalDiffeomorph_plane.contMDiff.continuous
  have hD : IsClosed (π '' {x | ‖x‖ ^ 2 ≤ B + 2}) := isClosed_image_bendBall hπ _
  have hA : IsPreconnected (bentOutside π B \ S) := by
    have := IsPreconnected.diff_of_ring hc hD
      (K.isLocalDiffeomorph_plane.isLocalHomeomorph.isOpenMap _
      Metric.isOpen_ball) (he.trans_subset (image_mono (Metric.closedBall_subset_ball hr))) hrS (by
        rw [he, ← image_sdiff K.injective_plane]
        exact isPreconnected_ring hπ hsqrt)
    rwa [bentOutside, Set.sdiff_eq, inter_comm, ← Set.sdiff_eq]
  have hcont : ContinuousOn (outsideLift k) (bentOutside π B) := fun p hp =>
    (K.isLocalDiffeomorphAt_lift hp).contMDiffAt.continuousAt.continuousWithinAt
  refine ⟨isPreconnected_of_compact_rest (A := outsideLift k '' (bentOutside π B \ S))
    (I := (fun q => (k q).1) ⁻¹' (π '' {x | ‖x‖ ^ 2 ≤ B + 2}))
    ((hS.isCompact.image_of_continuousOn (hcont.mono hSO)).isClosed.isOpen_compl)
    (hA.image _ (hcont.mono sdiff_subset)) ?_
    ((hD.preimage (continuous_fst.comp K.contMDiff.continuous)).isCompact) ?_ ?_, ?_⟩
  · rintro _ ⟨p, ⟨hp, hpS⟩, rfl⟩ ⟨x, hx, e⟩
    exact hpS (K.injOn_lift (hSO hx) hp e ▸ hx)
  · rintro q hq ⟨x, hx, rfl⟩
    have hq' : (k (outsideLift k x)).1 ∈ π '' {x | ‖x‖ ^ 2 ≤ B + 2} := hq
    rw [K.apply_lift (hSO hx)] at hq'
    exact hSO hx hq'
  · intro q hq
    by_cases hqI : (k q).1 ∈ π '' {x | ‖x‖ ^ 2 ≤ B + 2}
    · exact .inr hqI
    · exact .inl ⟨(k q).1, ⟨hqI, fun hs => hq ⟨_, hs, K.lift_fst hqI⟩⟩, K.lift_fst hqI⟩
  · obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 2), Real.sqrt (B + 2) < ‖u‖ ∧ ‖u‖ < r :=
      ⟨EuclideanSpace.single 0 ((Real.sqrt (B + 2) + r) / 2), by
        rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]
        constructor <;> linarith⟩
    refine ⟨π u, ?_, hrS ⟨u, mem_ball_zero_iff.2 hu.2, rfl⟩⟩
    rintro ⟨w, hw, hwu⟩
    rw [K.injective_plane hwu] at hw
    exact not_le.2 hu.1 ((Real.le_sqrt (norm_nonneg u) (by linarith)).2 hw)

/-- A curve in the bend and the lifts of a cut system off it are a maximal cut system, when
another curve of the bend crosses the first one once. -/
theorem exists_cutVertex {g : ℕ} (K : IsLevelMap π h B k) (hB : 0 < B)
    (o' : ManifoldOrientation (𝓡 2) F') (v : CutVertex (g + 1) F') {x : CutVertex g F}
    (hx : ∀ i, (x.curve i).range ⊆ bentOutside π B) {a b : SimpleClosedCurve (𝓡 2) F'}
    (ha : ∀ q ∈ a.range, (k q).1 ∉ bentOutside π B) (hb : ∀ q ∈ b.range, (k q).1 ∉ bentOutside π B)
    (hab : a.MeetsOnce b) :
    ∃ x' : CutVertex (g + 1) F', x'.curve 0 = a ∧
      ∀ i : Fin g, (x'.curve i.succ).toFun = outsideLift k ∘ (x.curve i).toFun := by
  choose γ hγ hγr _ using fun i => K.exists_curve (x.curve i) (hx i)
  set S := ⋃ i, (x.curve i).range
  have hScl : IsClosed S := isClosed_iUnion_of_finite fun i => by
    rw [SimpleClosedCurve.range, ← (x.curve i).periodic.image_Icc one_pos 0]
    exact (isCompact_Icc.image (x.curve i).contMDiff_toFun.continuous).isClosed
  have hSO : S ⊆ bentOutside π B := iUnion_subset hx
  obtain ⟨hU, p, hp, hpS⟩ := K.isPreconnected_compl_lift hB hScl hSO x.isCutSystem.2.isPreconnected
  have hun : ⋃ i, (γ i).range = outsideLift k '' S := by rw [image_iUnion, iUnion_congr hγr]
  have hmiss : ∀ c : SimpleClosedCurve (𝓡 2) F', (∀ q ∈ c.range, (k q).1 ∉ bentOutside π B) →
      c.range ⊆ (outsideLift k '' S)ᶜ := by
    rintro c hc q hq ⟨y, hy, rfl⟩
    exact hc _ hq (by rw [K.apply_lift (hSO hy)]; exact hSO hy)
  have hopen : IsOpen (outsideLift k '' S)ᶜ := by
    rw [← hun]
    refine (isClosed_iUnion_of_finite fun i => ?_).isOpen_compl
    rw [SimpleClosedCurve.range, ← (γ i).periodic.image_Icc one_pos 0]
    exact (isCompact_Icc.image (γ i).contMDiff_toFun.continuous).isClosed
  have hcompl : (⋃ i, ((Fin.cons a γ : Fin (g + 1) → SimpleClosedCurve (𝓡 2) F') i).range)ᶜ =
      (outsideLift k '' S)ᶜ \ a.range := by
    rw [← hun]
    ext q
    simp [Fin.forall_fin_succ, and_comm]
  have hcut : IsCutSystem (Fin.cons a γ : Fin (g + 1) → SimpleClosedCurve (𝓡 2) F') := by
    refine ⟨fun i j hij => ?_, ?_⟩
    · have hagain : ∀ i, Disjoint a.range (γ i).range := fun i =>
        disjoint_left.2 fun q hq hq' => hmiss a ha hq (hun ▸ mem_iUnion.2 ⟨i, hq'⟩)
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact absurd rfl hij
      · simpa using hagain _
      · simpa using (hagain _).symm
      · simp only [Fin.cons_succ, hγr]
        exact (x.isCutSystem.1 fun e => hij (congrArg Fin.succ e)).image K.injOn_lift (hx _) (hx _)
    · rw [hcompl]
      refine ⟨⟨outsideLift k p, ?_, fun hpa => ha _ hpa ?_⟩,
        isPreconnected_diff_of_odd o' hopen hU (hmiss a ha) (hmiss b hb) hab.1
          (by rw [hab.2]; exact odd_one)⟩
      · rintro ⟨y, hy, e⟩
        exact hpS (K.injOn_lift (hSO hy) hp e ▸ hy)
      · rw [K.apply_lift hp]
        exact hp
  exact ⟨CutVertex.ofCutSystem o' v hcut, rfl, fun i => by
    show ((Fin.cons a γ : Fin (g + 1) → SimpleClosedCurve (𝓡 2) F') i.succ).toFun = _
    rw [Fin.cons_succ, hγ]⟩

end IsLevelMap

end Canon
