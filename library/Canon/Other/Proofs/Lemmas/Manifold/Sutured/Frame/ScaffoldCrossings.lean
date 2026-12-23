import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.JordanDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Scaffold
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic
import Canon.Other.Proofs.Lemmas.Topology.Plane.Caratheodory

/-!
# The crossings of the free discs of a scaffold

In a scaffold in position for the sutures of a piece a disc off the cores crosses the sutures at
least twice, when each circle off the sutures that bounds a singular disc in the piece bounds a
disc in the edge off the sutures: with no crossing its rim would bound such a disc, and at a single
crossing the rim would change sides.

## Main results

* `Canon.Sutured.Scaffold.two_le_ncard_sutures`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Scaffold

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} (S : Scaffold P.height)

omit [T2Space N] in
/-- At a crossing of the sheet with the sutures off the cores height, suture function and the
imaginary part of the sheet map are coordinates. -/
private theorem exists_crossing_box
    (htr : ∀ x ∈ S.sheet, P.height x = 0 → P.sign x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, P.sign y, (S.disc y).im)) x))
    {p : N} (hp : p ∈ S.sheet) (hs : p ∈ P.sutures) (hk : ∀ i, S.core i p < 0) :
    ∃ W ∈ 𝓝 p, (∀ q ∈ W, q ∈ S.sheet → q ∈ P.sutures → q = p) ∧
      ∃ (c : ℝ → N) (ε : ℝ), 0 < ε ∧ ContinuousOn c (Icc (-ε) ε) ∧ c 0 = p ∧
        ∀ s ∈ Icc (-ε) ε, c s ∈ S.sheet ∧ P.height (c s) = 0 ∧ P.sign (c s) = s := by
  set G : N → ℝ × ℝ × ℝ := fun y => (P.height y, P.sign y, (S.disc y).im)
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ G := P.isCompactSide.contMDiff.prodMk_space
    (P.contMDiff_sign.prodMk_space (Complex.imCLM.contMDiff.comp S.contMDiff))
  have hd : S.disc p = 1 := hp.2
  have hG0 : G p = (0, 0, 0) := by simp [G, hs.1, hs.2, hd]
  have hbij : Bijective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) G p) := by
    have hsur := htr p hp hs.1 hs.2
    refine ⟨?_, hsur⟩
    have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ (ℝ × ℝ × ℝ) := by
      simp
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
      (f := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) G p).toLinearMap)).2 hsur
  obtain ⟨Φ, hpΦ, hΦ⟩ :=
    isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hG.contMDiffOn (mem_univ p) hbij
  set e := Φ.toOpenPartialHomeomorph
  have he : ∀ y ∈ e.source, G y = e y := fun y hy => hΦ hy
  have hep : e p = (0, 0, 0) := (he p hpΦ).symm.trans hG0
  refine ⟨e.source, e.open_source.mem_nhds hpΦ, fun q hq hqS hqs => e.injOn hq hpΦ ?_, ?_⟩
  · rw [← he q hq, hep]
    simp [G, hqs.1, hqs.2, show S.disc q = 1 from hqS.2]
  have hb : Tendsto (fun s : ℝ => ((0 : ℝ), s, (0 : ℝ))) (𝓝 0) (𝓝 (e p)) :=
    hep ▸ (by fun_prop : Continuous fun s : ℝ => ((0 : ℝ), s, (0 : ℝ))).tendsto' 0 _ rfl
  have hσ : Tendsto (fun s : ℝ => e.symm (0, s, 0)) (𝓝 0) (𝓝 p) := by
    have h := (e.continuousAt_symm (e.map_source hpΦ)).tendsto
    rw [e.left_inv hpΦ] at h
    exact h.comp hb
  have hW : ∀ᶠ y in 𝓝 p, 0 < (S.disc y).re ∧ ∀ i, S.core i y < 0 :=
    (continuousAt_const.eventually_lt
      (Complex.continuous_re.comp S.contMDiff.continuous).continuousAt (by simp [hd])).and
      (eventually_all.2 fun i => (S.contMDiff_core i).continuous.continuousAt.eventually_lt
        continuousAt_const (hk i))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((hb.eventually (e.open_target.mem_nhds (e.map_source hpΦ))).and (hσ.eventually hW))
  have hball' : ∀ s ∈ Icc (-(ε / 2)) (ε / 2), ((0 : ℝ), s, (0 : ℝ)) ∈ e.target ∧
      (0 < (S.disc (e.symm (0, s, 0))).re ∧ ∀ i, S.core i (e.symm (0, s, 0)) < 0) := fun s hs =>
    hball (by rw [Real.dist_eq, sub_zero]; exact abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  refine ⟨fun s => e.symm (0, s, 0), ε / 2, half_pos hε, e.continuousOn_symm.comp
    (by fun_prop) fun s hs => (hball' s hs).1, ?_, fun s hs => ?_⟩
  · show e.symm (0, 0, 0) = p
    rw [show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = e p from hep.symm]
    exact e.left_inv hpΦ
  obtain ⟨ht, hre, hneg⟩ := hball' s hs
  have h := he _ (e.map_target ht)
  rw [e.right_inv ht] at h
  simp only [G, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hoff : e.symm (0, s, 0) ∈ offCoresOf P.height S.core := ⟨h1.ge, fun i => (hneg i).le⟩
  have hn := S.norm_eq_one _ hoff
  refine ⟨⟨hoff, Complex.ext ?_ (by simpa using h3)⟩, h1, h2⟩
  rw [Complex.norm_def, Complex.normSq_apply, h3] at hn
  rw [mul_zero, add_zero, Real.sqrt_mul_self hre.le] at hn
  simpa using hn

/-- A disc off the cores crosses the sutures at least twice. -/
theorem two_le_ncard_sutures
    (htr : ∀ x ∈ S.sheet, P.height x = 0 → P.sign x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, P.sign y, (S.disc y).im)) x))
    (hinc : ∀ f : ℂ → N, ContinuousOn f (closedBall 0 1) → MapsTo f (closedBall 0 1) P.side →
      InjOn f (sphere 0 1) → MapsTo f (sphere 0 1) (P.edge \ P.sutures) →
      ∃ D, IsDiscMap D ∧ MapsTo D (closedBall 0 1) (P.edge \ P.sutures) ∧
        D '' sphere 0 1 = f '' sphere 0 1)
    {x : N} (hx : x ∈ S.sheet)
    (hfree : ∀ i, Disjoint (connectedComponentIn S.sheet x) {y | S.core i y = 0}) :
    2 ≤ (connectedComponentIn S.sheet x ∩ P.sutures).ncard := by
  classical
  set D := connectedComponentIn S.sheet x
  obtain ⟨⟨f, hf⟩, hno⟩ := S.essential x hx hfree
  have hDS : D ⊆ S.sheet := connectedComponentIn_subset _ _
  have hneg : ∀ y ∈ D, ∀ i, S.core i y < 0 := fun y hy i =>
    lt_of_le_of_ne ((hDS hy).1.2 i) fun h => disjoint_left.1 (hfree i) hy h
  set F : ℂ → N :=
    Function.extend Subtype.val (fun z : closedBall (0 : ℂ) 1 => (f z : N)) fun _ => x
  have hF : ∀ z : closedBall (0 : ℂ) 1, F z = f z := fun z =>
    Subtype.val_injective.extend_apply _ _ z
  have hFc : ContinuousOn F (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp f.continuous).congr fun z => (hF z).symm
  have hFD : MapsTo F (closedBall 0 1) D := fun z hz => hF ⟨z, hz⟩ ▸ (f ⟨z, hz⟩).2
  have hFi : InjOn F (closedBall 0 1) := fun z hz w hw h => by
    rw [hF ⟨z, hz⟩, hF ⟨w, hw⟩] at h
    exact congrArg Subtype.val (f.injective (Subtype.ext h))
  have hrim : F '' sphere 0 1 = D ∩ P.edge := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨hFD (sphere_subset_closedBall hz), ?_⟩
      show P.height _ = 0
      rw [hF ⟨z, sphere_subset_closedBall hz⟩]
      exact (hf _).2 (mem_sphere_zero_iff_norm.1 hz)
    · rintro ⟨hy, hy0 : P.height y = 0⟩
      obtain ⟨z, hz⟩ := f.surjective ⟨y, hy⟩
      refine ⟨z, mem_sphere_zero_iff_norm.2 ((hf z).1 (by rw [hz]; exact hy0)), ?_⟩
      rw [hF, hz]
  -- the crossings are finitely many
  have hDc : IsCompact D := by
    have := isCompact_range (continuous_subtype_val.comp f.continuous)
    rwa [range_comp, f.surjective.range_eq, image_univ, Subtype.range_coe] at this
  have hfin : (D ∩ P.sutures).Finite := by
    choose! W hW hWp _ using fun p (hp : p ∈ D ∩ P.sutures) =>
      S.exists_crossing_box htr (hDS hp.1) hp.2 (hneg p hp.1)
    obtain ⟨t, ht, hcov⟩ :=
      (hDc.inter_right P.isCompact_sutures.isClosed).elim_nhds_subcover W hW
    refine t.finite_toSet.subset fun y hy => ?_
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 (hcov hy)
    rwa [hWp p (ht p hp) y hyp (hDS hy.1) hy.2]
  by_contra! hlt
  interval_cases hcard : (D ∩ P.sutures).ncard
  · -- no crossing
    rw [ncard_eq_zero hfin] at hcard
    have hmiss : MapsTo F (sphere 0 1) (P.edge \ P.sutures) := fun z hz => by
      have hmem := hrim.subset (mem_image_of_mem F hz)
      exact ⟨hmem.2, fun h => hcard.subset ⟨hmem.1, h⟩⟩
    obtain ⟨G, hG, hGE, hGF⟩ := hinc F hFc (fun z hz => (hDS (hFD hz)).1.1)
      (hFi.mono sphere_subset_closedBall) hmiss
    refine hno ?_
    have := boundsDiscIn_image_sphere_of_mapsTo hG.continuousOn hG.injOn
      (A := {y | P.height y = 0}) fun z hz => (hGE hz).1
    rwa [hGF, hrim] at this
  · -- one crossing
    obtain ⟨p, hp⟩ := ncard_eq_one.1 hcard
    have hpDs : p ∈ D ∩ P.sutures := hp.superset rfl
    obtain ⟨z₀, hz₀, hzp⟩ := hrim.superset ⟨hpDs.1, hpDs.2.1⟩
    set u₀ : Circle := ⟨z₀, hz₀⟩
    have hconn : IsPreconnected (F '' (sphere 0 1 \ {z₀})) := by
      have h : ((↑) : Circle → ℂ) '' ({u₀}ᶜ) = sphere 0 1 \ {z₀} := by
        ext z
        exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨u.2, fun h => hu (Circle.coe_injective h)⟩,
          fun h => ⟨⟨z, h.1⟩, fun e => h.2 (congrArg Subtype.val e), rfl⟩⟩
      rw [← h]
      exact ((isConnected_compl_singleton_circle u₀).isPreconnected.image _
        continuous_subtype_val.continuousOn).image _ (hFc.mono fun z hz => by
          obtain ⟨u, -, rfl⟩ := hz
          exact sphere_subset_closedBall u.2)
    obtain ⟨-, -, -, c, ε, hε, hcc, hc0, hc⟩ :=
      S.exists_crossing_box htr (hDS hpDs.1) hpDs.2 (hneg p hpDs.1)
    have hcD : ∀ s ∈ Icc (-ε) ε, c s ∈ D := fun s hs => by
      have h := (isPreconnected_Icc.image c hcc).subset_connectedComponentIn
        (mem_image_of_mem c (show (0 : ℝ) ∈ Icc (-ε) ε from ⟨by linarith, hε.le⟩))
        (image_subset_iff.2 fun r hr => (hc r hr).1) (mem_image_of_mem c hs)
      rw [hc0] at h
      show c s ∈ connectedComponentIn S.sheet x
      rw [connectedComponentIn_eq hpDs.1]
      exact h
    have hsign : ∀ s ∈ Icc (-ε) ε, s ≠ 0 → s ∈ P.sign '' (F '' (sphere 0 1 \ {z₀})) :=
      fun s hs hs0 => by
        obtain ⟨z, hz, hzc⟩ := hrim.superset ⟨hcD s hs, (hc s hs).2.1⟩
        refine ⟨_, ⟨z, ⟨hz, fun h => hs0 ?_⟩, rfl⟩, by rw [hzc]; exact (hc s hs).2.2⟩
        rw [← (hc s hs).2.2, ← hzc, show z = z₀ from h, hzp]
        exact hpDs.2.2
    obtain ⟨y, hy, hy0⟩ := (hconn.image _ P.continuous_sign.continuousOn).ordConnected.out
      (hsign (-ε) ⟨le_rfl, by linarith⟩ (neg_ne_zero.2 hε.ne'))
      (hsign ε ⟨by linarith, le_rfl⟩ hε.ne') (show (0 : ℝ) ∈ Icc (-ε) ε from ⟨by linarith, hε.le⟩)
    obtain ⟨z, hz, rfl⟩ := hy
    have hmem := hrim.subset (mem_image_of_mem F hz.1)
    have : F z = p := hp.subset ⟨hmem.1, hmem.2, hy0⟩
    exact hz.2 (hFi (sphere_subset_closedBall hz.1) (sphere_subset_closedBall hz₀)
      (this.trans hzp.symm))

end Canon.Sutured.Scaffold

end
