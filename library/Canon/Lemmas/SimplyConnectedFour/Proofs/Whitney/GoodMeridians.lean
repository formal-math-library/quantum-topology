/-
Two families of spheres with intersection numbers the identity modulo two have good meridians.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Position.Straighten
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Shrink
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.Meridian

/-!
# The meridians of dual families

Let two families of spheres cross in fibres, the `i`-th of the first and the `j`-th of the second
an odd number of times exactly when `i = j`, and let the set left by removing both be simply
connected and spin.  Being spin near a point is constant on each sphere of the second family off
the crossings, and a parallel of the `i`-th sphere of the first has an even number of bad
punctures.  So it stays spin near all these points.

## Main results

* `SimplyConnectedFour.isSpinNear_of_odd_crossings`: all points are good.
-/

open Set Function Filter Topology Metric Module Canon HandleCalculus.Wall
open scoped Manifold ContDiff Real

noncomputable section

namespace SimplyConnectedFour

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

variable {Z : ClosedFour}

/-- A parallel of a sphere tube, thinned, is a sphere tube. -/
theorem isSphereTube_parallel {F : SphereModel → Z.carrier} (hF : IsSphereTube Z F) (w : R2)
    {r : ℝ} (hr : 0 < r) : IsSphereTube Z fun q => F (q.1, w + squash r q.2) := by
  have hs := isLocalDiffeomorph_squash (E := R2) hr
  let τ : R2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ R2 :=
    { toEquiv := Equiv.addLeft w
      contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
  have hg : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ fun v : R2 => w + squash r v := fun v =>
    IsLocalDiffeomorphAt.comp _ _ (hs v) (τ.isLocalDiffeomorph _)
  have hgo : (Manifold.Orientation.euclidean 2).Preserves (Manifold.Orientation.euclidean 2)
      fun v : R2 => w + squash r v := fun v => by
    have h := Manifold.Orientation.euclidean_preservesAt_iff_det_pos.1 (preserves_squash hr v)
    refine Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 ?_
    rwa [fderiv_const_add]
  refine ⟨fun p => IsLocalDiffeomorphAt.comp (g := F)
    (f := Prod.map id fun v : R2 => w + squash r v) _ _
    (((Diffeomorph.refl (𝓡 2) S2 ∞).isLocalDiffeomorph p.1).prodMap (hg p.2))
    (hF.isLocalDiffeomorph _), fun p q hpq => ?_, fun p => ?_⟩
  · have h := Prod.ext_iff.1 (hF.injective hpq)
    exact Prod.ext h.1 (injective_squash hr (add_left_cancel h.2))
  · exact Manifold.Orientation.PreservesAt.comp (hF.preserves _)
      (Manifold.Orientation.PreservesAt.prodMap
        ((Manifold.sphereOrientation 2).preservesAt_id p.1) (hgo p.2)
        mdifferentiableAt_id ((hg p.2).contMDiffAt.mdifferentiableAt (by simp)))
      (hF.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      ((((Diffeomorph.refl (𝓡 2) S2 ∞).isLocalDiffeomorph p.1).prodMap
        (hg p.2)).contMDiffAt.mdifferentiableAt (by simp))

/-- A chart about a point of a core in a given open set, in which the core is a plane. -/
theorem exists_chart_core {G : SphereModel → Z.carrier} (hG : IsSphereTube Z G) (p : S2)
    {U : Set Z.carrier} (hU : IsOpen U) (hp : G (p, 0) ∈ U) :
    ∃ e : ℂ × ℂ → Z.carrier, IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ e ∧ Injective e ∧
      range e ⊆ U ∧ (∀ z, e z ∈ sphereCore G ↔ z.1 = 0) ∧ G (p, 0) ∈ range e := by
  set e₀ := chartTube G p
  have he₀ := hG.isLocalDiffeomorph_chartTube p
  have hne : p ≠ -p := fun h => by
    have h1 : (p : EuclideanSpace ℝ (Fin 3)) = -(p : EuclideanSpace ℝ (Fin 3)) :=
      congrArg Subtype.val h
    exact ne_zero_of_mem_unit_sphere p (by
      simpa [eq_neg_iff_add_eq_zero, ← two_smul ℝ] using h1)
  set c : ℂ := planeCoord p p
  have hc : e₀ (c, 0) = G (p, 0) := by simp [e₀, c, chartTube, planeChart_planeCoord hne]
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 (hU.preimage he₀.contMDiff.continuous) (c, 0)
    (show e₀ (c, 0) ∈ U from hc.symm ▸ hp)
  let σ : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) := ContinuousLinearEquiv.prodComm ℝ ℂ ℂ
  let e₁ : ℂ × ℂ → Z.carrier := fun z => e₀ (OpenPartialHomeomorph.univBall c r z.1, z.2)
  have he₁ : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ e₁ := isLocalDiffeomorph_comp_univBall he₀ c hr
  have he₂ : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (e₁ ∘ σ) := fun z =>
    IsLocalDiffeomorphAt.comp _ _ (σ.toDiffeomorph.isLocalDiffeomorph z) (he₁ _)
  refine ⟨fun z => (e₁ ∘ σ) (OpenPartialHomeomorph.univBall (0 : ℂ) r z.1, z.2),
    isLocalDiffeomorph_comp_univBall he₂ 0 hr, ?_, ?_, fun z => ?_, ⟨0, ?_⟩⟩
  · intro z z' h
    have h' := Prod.ext_iff.1 (hG.injective_chartTube p h)
    exact Prod.ext ((OpenPartialHomeomorph.univBall (0 : ℂ) r).injOn (by simp) (by simp) h'.2)
      ((OpenPartialHomeomorph.univBall c r).injOn (by simp) (by simp) h'.1)
  · rintro _ ⟨z, rfl⟩
    have hb : ∀ a v : ℂ, dist (OpenPartialHomeomorph.univBall a r v) a < r := fun a v =>
      mem_ball.1 (OpenPartialHomeomorph.univBall_target a hr ▸
        (OpenPartialHomeomorph.univBall a r).map_source (by simp))
    exact hrU (mem_ball.2 ((Prod.dist_eq).trans_lt (max_lt (hb c z.2) (hb 0 z.1))))
  · show chartTube G p (OpenPartialHomeomorph.univBall c r z.2,
      OpenPartialHomeomorph.univBall (0 : ℂ) r z.1) ∈ sphereCore G ↔ _
    rw [hG.chartTube_mem_core_iff]
    exact ⟨fun h => (OpenPartialHomeomorph.univBall (0 : ℂ) r).injOn (by simp) (by simp)
      (h.trans (OpenPartialHomeomorph.univBall_apply_zero 0 r).symm),
      fun h => by rw [h, OpenPartialHomeomorph.univBall_apply_zero]⟩
  · show e₀ (OpenPartialHomeomorph.univBall c r (0 : ℂ × ℂ).2,
      OpenPartialHomeomorph.univBall (0 : ℂ) r (0 : ℂ × ℂ).1) = _
    rw [Prod.fst_zero, Prod.snd_zero, OpenPartialHomeomorph.univBall_apply_zero,
      OpenPartialHomeomorph.univBall_apply_zero, hc]

variable {κ : Type} [Fintype κ] {F G : κ → SphereModel → Z.carrier} {O : Set Z.carrier}

/-- A parallel of one sphere in `O` off its family, meeting the second family exactly in the
fibres over the crossings. -/
theorem exists_parallel_crossing (hF : ∀ i, IsSphereTube Z (F i))
    (hFd : Pairwise fun i j => Disjoint (sphereCore (F i)) (sphereCore (F j)))
    (hG : ∀ j, IsSphereTube Z (G j)) (hO : IsOpen O) (hFO : ∀ i, sphereCore (F i) ⊆ O) (i : κ)
    (hfin : {p : S2 | F i (p, 0) ∈ ⋃ j, sphereCore (G j)}.Finite)
    (hcr : ∀ j p, F i (p, 0) ∈ sphereCore (G j) → ∃ U, IsOpen U ∧ F i (p, 0) ∈ U ∧
      sphereCore (G j) ∩ U = F i '' ({p} ×ˢ univ) ∩ U) :
    ∃ ρ > 0, ∀ p : S2, ∀ v : R2, ‖v‖ < ρ → F i (p, v) ∈ O ∧
      (∀ k, F i (p, v) ∈ sphereCore (F k) ↔ k = i ∧ v = 0) ∧
      ∀ j, F i (p, v) ∈ sphereCore (G j) ↔ F i (p, 0) ∈ sphereCore (G j) := by
  have hc : Continuous (F i) := (hF i).isLocalDiffeomorph.contMDiff.continuous
  let Good : Set SphereModel := {q | F i q ∈ O ∧ (∀ k ≠ i, F i q ∉ sphereCore (F k)) ∧
    ∀ j, F i q ∈ sphereCore (G j) ↔ F i (q.1, 0) ∈ sphereCore (G j)}
  have hnhds : ∀ p : S2, Good ∈ 𝓝 (p, (0 : R2)) := fun p => by
    have h1 : ∀ᶠ q in 𝓝 (p, (0 : R2)), F i q ∈ O :=
      hc.continuousAt.eventually (hO.mem_nhds (hFO i ⟨_, rfl, rfl⟩))
    have h2 : ∀ᶠ q in 𝓝 (p, (0 : R2)), ∀ k ≠ i, F i q ∉ sphereCore (F k) :=
      eventually_all.2 fun k => by
        by_cases hk : k = i
        · exact Eventually.of_forall fun q h => absurd hk h
        · exact (hc.continuousAt.eventually ((hF k).isClosed_core.isOpen_compl.mem_nhds
            fun h => disjoint_left.1 (hFd hk) h ⟨_, rfl, rfl⟩)).mono fun q hq _ => hq
    have hother : ∀ᶠ q in 𝓝 (p, (0 : R2)),
        ∀ p' ∈ {p' : S2 | F i (p', 0) ∈ ⋃ j, sphereCore (G j)}, p' ≠ p → q.1 ≠ p' := by
      refine (hfin.eventually_all).2 fun p' _ => ?_
      by_cases hp' : p' = p
      · exact Eventually.of_forall fun q h => absurd hp' h
      · exact (continuous_fst.continuousAt.eventually
          (isOpen_ne.mem_nhds (Ne.symm hp'))).mono fun q hq _ => hq
    have h3 : ∀ j, ∀ᶠ q in 𝓝 (p, (0 : R2)),
        (F i q ∈ sphereCore (G j) ↔ F i (q.1, 0) ∈ sphereCore (G j)) := fun j => by
      by_cases hj : F i (p, 0) ∈ sphereCore (G j)
      · obtain ⟨U, hU, hpU, heq⟩ := hcr j p hj
        filter_upwards [hc.continuousAt.eventually (hU.mem_nhds hpU), hother] with q hq hq'
        constructor
        · intro h
          have h' : F i q ∈ sphereCore (G j) ∩ U := ⟨h, hq⟩
          rw [heq] at h'
          obtain ⟨⟨q', ⟨hq1, -⟩, he⟩, -⟩ := h'
          rw [← (hF i).injective he, show q'.1 = p from hq1]
          exact hj
        · intro h
          have hqp : q.1 = p := by
            by_contra hne
            exact hq' q.1 (mem_iUnion.2 ⟨j, h⟩) hne rfl
          exact (heq.symm ▸ (⟨⟨q, ⟨hqp, trivial⟩, rfl⟩, hq⟩ :
            F i q ∈ F i '' ({p} ×ˢ univ) ∩ U) : F i q ∈ sphereCore (G j) ∩ U).1
      · have hopen := (hG j).isClosed_core.isOpen_compl.mem_nhds hj
        have hc0 : Continuous fun q : SphereModel => F i (q.1, 0) :=
          hc.comp (continuous_fst.prodMk continuous_const)
        filter_upwards [hc.continuousAt.eventually hopen,
          (hc0.continuousAt (x := (p, (0 : R2)))).eventually hopen] with q hq hq'
        exact iff_of_false hq hq'
    exact (h1.and (h2.and (eventually_all.2 h3))).mono fun q hq => hq
  obtain ⟨u, w, -, hw, hu, hw0, huw⟩ := generalized_tube_lemma (isCompact_univ (X := S2))
    (isCompact_singleton (x := (0 : R2))) isOpen_interior
    (fun q hq => by
      obtain ⟨p, v⟩ := q
      obtain rfl : v = 0 := hq.2
      exact mem_interior_iff_mem_nhds.2 (hnhds p))
  obtain ⟨ρ, hρ, hρw⟩ := Metric.mem_nhds_iff.1 (hw.mem_nhds (hw0 rfl))
  refine ⟨ρ, hρ, fun p v hv => ?_⟩
  obtain ⟨hO', hF', hG'⟩ : (p, v) ∈ Good :=
    interior_subset (huw (mk_mem_prod (hu (mem_univ _)) (hρw (mem_ball_zero_iff.2 hv))))
  refine ⟨hO', fun k => ⟨fun h => ?_, ?_⟩, hG'⟩
  · obtain rfl : k = i := by_contra fun hk => hF' k hk h
    exact ⟨rfl, (hF k).mem_core_iff.1 h⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, rfl, rfl⟩

/-- **Good meridians.**  Off the crossings the set stays spin near every point of the second
family. -/
theorem isSpinNear_of_odd_crossings (hF : ∀ i, IsSphereTube Z (F i))
    (hFd : Pairwise fun i j => Disjoint (sphereCore (F i)) (sphereCore (F j)))
    (hG : ∀ j, IsSphereTube Z (G j))
    (hGd : Pairwise fun i j => Disjoint (sphereCore (G i)) (sphereCore (G j)))
    (hO : IsOpen O) (hFO : ∀ i, sphereCore (F i) ⊆ O) (hGO : ∀ j, sphereCore (G j) ⊆ O)
    {S : Set Z.carrier} (hS : S = O \ ((⋃ i, sphereCore (F i)) ∪ ⋃ j, sphereCore (G j)))
    [SimplyConnectedSpace ↥S] (hsp : IsSpinOn Z.orientation S)
    (hfin : ∀ i j, {p : S2 | F i (p, 0) ∈ sphereCore (G j)}.Finite)
    (hcr : ∀ i j p, F i (p, 0) ∈ sphereCore (G j) → ∃ U, IsOpen U ∧ F i (p, 0) ∈ U ∧
      sphereCore (G j) ∩ U = F i '' ({p} ×ˢ univ) ∩ U)
    (hodd : ∀ i j, Odd {p : S2 | F i (p, 0) ∈ sphereCore (G j)}.ncard ↔ i = j)
    {j : κ} {y : Z.carrier} (hy : y ∈ sphereCore (G j)) (hyF : ∀ i, y ∉ sphereCore (F i)) :
    IsSpinNear Z S y := by
  classical
  have hFc : IsClosed (⋃ i, sphereCore (F i)) :=
    isClosed_iUnion_of_finite fun i => (hF i).isClosed_core
  have hSo : IsOpen S := hS ▸ hO.sdiff
    (hFc.union (isClosed_iUnion_of_finite fun j => (hG j).isClosed_core))
  -- constancy on each sphere of the second family
  have hconst : ∀ k a b, a ∈ sphereCore (G k) → (∀ i, a ∉ sphereCore (F i)) →
      b ∈ sphereCore (G k) → (∀ i, b ∉ sphereCore (F i)) →
      IsSpinNear Z S a → IsSpinNear Z S b := by
    intro k a b ha haF hb hbF h
    have hP : {p : S2 | G k (p, 0) ∈ ⋃ i, sphereCore (F i)}.Finite := by
      simp only [mem_iUnion, ofPred_exists]
      refine finite_iUnion fun i => ?_
      refine Finite.of_finite_image (f := fun p : S2 => G k (p, 0))
        (((hfin i k).image fun p : S2 => F i (p, 0)).subset ?_)
        fun a _ b _ hab => (Prod.ext_iff.1 ((hG k).injective hab)).1
      rintro _ ⟨p, ⟨⟨x, v⟩, hv, hx⟩, rfl⟩
      obtain rfl : v = 0 := hv
      exact ⟨x, show F i (x, 0) ∈ sphereCore (G k) from hx ▸ ⟨(p, 0), rfl, rfl⟩, hx⟩
    set L := (fun p : S2 => G k (p, 0)) '' (↑hP.toFinset : Set S2)ᶜ
    have hL : IsPreconnected L := ((isPathConnected_compl_finset _).image
      ((hG k).isLocalDiffeomorph.contMDiff.continuous.comp
        (continuous_id.prodMk continuous_const))).isConnected.isPreconnected
    have hmemL : ∀ z, z ∈ sphereCore (G k) → (∀ i, z ∉ sphereCore (F i)) → z ∈ L := by
      rintro _ ⟨⟨p, v⟩, hv, rfl⟩ hz
      obtain rfl : v = 0 := hv
      exact ⟨p, by simpa using hz, rfl⟩
    refine isSpinNear_congr hSo hL ?_ ?_ (hmemL a ha haF) (hmemL b hb hbF) h
    · rintro _ ⟨p, hp, rfl⟩
      let U : Set Z.carrier :=
        O \ ((⋃ i, sphereCore (F i)) ∪ ⋃ l ∈ {l : κ | l ≠ k}, sphereCore (G l))
      have hUo : IsOpen U := hO.sdiff (hFc.union
        ((Set.toFinite _).isClosed_biUnion fun l _ => (hG l).isClosed_core))
      have hpU : G k (p, 0) ∈ U := by
        refine ⟨hGO k ⟨_, rfl, rfl⟩, ?_⟩
        rintro (h | h)
        · exact hp (hP.mem_toFinset.2 h)
        · obtain ⟨l, hl, hl'⟩ := mem_iUnion₂.1 h
          exact disjoint_left.1 (hGd hl) hl' ⟨_, rfl, rfl⟩
      obtain ⟨e, he, hei, heU, hmem, hpe⟩ := exists_chart_core (hG k) p hUo hpU
      refine ⟨e, he, hei, fun z => ?_, hpe⟩
      have hz := heU (mem_range_self z)
      rw [hS, ← not_iff_not, not_not, ← hmem z]
      constructor
      · intro h
        by_contra hk
        refine h ⟨hz.1, fun h' => ?_⟩
        rcases h' with h' | h'
        · exact hz.2 (Or.inl h')
        · obtain ⟨l, hl⟩ := mem_iUnion.1 h'
          exact hz.2 (Or.inr (mem_iUnion₂.2 ⟨l, fun hlk => hk (hlk ▸ hl), hl⟩))
      · exact fun h h' => h'.2 (Or.inr (mem_iUnion.2 ⟨k, h⟩))
    · rw [hS]
      exact disjoint_left.2 fun z ⟨p, _, hz⟩ h =>
        h.2 (Or.inr (mem_iUnion.2 ⟨k, hz ▸ ⟨_, rfl, rfl⟩⟩))
  by_contra hbad
  -- the parallel of the dual sphere
  let P : κ → Finset S2 := fun k => (hfin j k).toFinset
  have hfinj : {p : S2 | F j (p, 0) ∈ ⋃ k, sphereCore (G k)}.Finite := by
    simp only [mem_iUnion, ofPred_exists]
    exact finite_iUnion fun k => hfin j k
  obtain ⟨ρ, hρ, hρ'⟩ := exists_parallel_crossing hF hFd hG hO hFO j hfinj (hcr j)
  set w : R2 := EuclideanSpace.single 0 (ρ / 2)
  have hw : ‖w‖ = ρ / 2 := by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]
  set T : SphereModel → Z.carrier := fun q => F j (q.1, w + squash (ρ / 4) q.2)
  have hT : IsSphereTube Z T := isSphereTube_parallel (hF j) w (by positivity)
  have hnorm : ∀ v : R2, ‖w + squash (ρ / 4) v‖ < ρ ∧ w + squash (ρ / 4) v ≠ 0 := fun v => by
    have h1 := norm_squash_lt (E := R2) (show 0 < ρ / 4 by positivity) v
    refine ⟨(norm_add_le _ _).trans_lt (by linarith), fun h => ?_⟩
    rw [eq_neg_of_add_eq_zero_left h, norm_neg] at hw
    linarith
  have hTS : ∀ q, T q ∈ S ↔ q.1 ∉ Finset.univ.biUnion P := fun q => by
    obtain ⟨hO', hFc', hG'⟩ := hρ' q.1 _ (hnorm q.2).1
    simp only [hS, Set.mem_sdiff, Set.mem_union, mem_iUnion, Finset.mem_biUnion, Finset.mem_univ,
      true_and, P, Set.Finite.mem_toFinset, mem_ofPred_eq, not_or, not_exists, T]
    exact ⟨fun h k hk => h.2.2 k ((hG' k).2 hk),
      fun h => ⟨hO', fun k hk => (hnorm q.2).2 ((hFc' k).1 hk).2, fun k hk => h k ((hG' k).1 hk)⟩⟩
  have heven := even_ncard_not_isSpinNear hT hSo hsp _ hTS
  -- a puncture on the `k`-th sphere is bad exactly if that sphere is
  let B : κ → Prop := fun k => ∀ z ∈ sphereCore (G k), (∀ i, z ∉ sphereCore (F i)) →
    ¬ IsSpinNear Z S z
  have hTcore : ∀ k, ∀ p ∈ P k, T (p, 0) ∈ sphereCore (G k) ∧
      ∀ i, T (p, 0) ∉ sphereCore (F i) := fun k p hp => by
    obtain ⟨-, hFc', hG'⟩ := hρ' p _ (hnorm 0).1
    exact ⟨(hG' k).2 ((hfin j k).mem_toFinset.1 hp), fun i h => (hnorm 0).2 ((hFc' i).1 h).2⟩
  have hset : {p : S2 | p ∈ Finset.univ.biUnion P ∧ ¬ IsSpinNear Z S (T (p, 0))} =
      ↑((Finset.univ.filter B).biUnion P) := by
    ext p
    simp only [mem_ofPred_eq, Finset.coe_biUnion, Finset.mem_biUnion, Finset.mem_univ, true_and,
      mem_iUnion, Finset.coe_filter, Finset.mem_coe, exists_prop]
    constructor
    · rintro ⟨⟨k, hk⟩, hn⟩
      exact ⟨k, fun z hz hzF hs =>
        hn (hconst k z _ hz hzF (hTcore k p hk).1 (hTcore k p hk).2 hs), hk⟩
    · rintro ⟨k, hB, hk⟩
      exact ⟨⟨k, hk⟩, hB _ (hTcore k p hk).1 (hTcore k p hk).2⟩
  rw [hset, ncard_coe_finset, Finset.card_biUnion fun k _ l _ hkl => Finset.disjoint_left.2
    fun p hp hp' => disjoint_left.1 (hGd hkl) ((hfin j k).mem_toFinset.1 hp)
      ((hfin j l).mem_toFinset.1 hp')] at heven
  have hodd' : ∀ k, Odd (P k).card ↔ j = k := fun k => by
    rw [← ncard_eq_toFinset_card _ (hfin j k)]; exact hodd j k
  rw [← Nat.not_odd_iff_even, Finset.odd_sum_iff_odd_card_odd] at heven
  refine heven ?_
  rw [show ((Finset.univ.filter B).filter fun k => Odd (P k).card) = {j} by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hodd']
    exact ⟨fun h => h.2.symm, fun h => ⟨fun z hz hzF hs =>
      hbad (hconst j z y (h ▸ hz) hzF hy hyF hs), h.symm⟩⟩]
  simp

end SimplyConnectedFour
