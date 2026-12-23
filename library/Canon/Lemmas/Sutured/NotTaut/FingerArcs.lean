/-
Disjoint arcs from upper circles to the regions that reach the boundary.
-/
import Canon.Lemmas.FloerAnalysis.BP.FingerEnd
import Canon.Lemmas.FloerAnalysis.BP.GenericShear
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.Lemmas.Sutured.FloerDataExists
import Canon.Lemmas.Sutured.OuterRegions

/-!
# Arcs for fingers

Every component of the surface of a balanced diagram without the upper circles has points in
regions that reach the boundary.  So small discs on some upper circles are carried, by a
diffeomorphism with compact support off these circles and off given points, to disjoint discs
whose axes run into such regions, and a small parallel shift makes the axes transverse to the
lower circles.

## Main results

* `Sutured.BalancedDiagram.exists_push_to_outerRegions`: the diffeomorphism.
* `Sutured.BalancedDiagram.exists_fingerArcs`: the discs.
-/

open Set Function Filter Topology Metric
open FloerAnalysis.BP (IsDisc)
open Manifold3 (circleSet)
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- A component of the surface without the upper circles meets a region that reaches the
boundary. -/
theorem inter_outerRegions_nonempty {p : D.Surface} (hp : p ∉ circleSet D.upper) :
    (connectedComponentIn (circleSet D.upper)ᶜ p ∩ D.outerRegions).Nonempty := by
  obtain ⟨q, hq, hqb⟩ := D.upper_reaches p hp
  have hK : IsClosed (D.inclusion '' ⋃ k, range (D.lower k) ∪ range (D.upper k)) :=
    (D.isCompact_circles.image D.isEmbedding.continuous).isClosed
  have hq0 : D.height q = 0 := by
    refine (isClosed_singleton.preimage D.isGradientLike.2.1.continuous).closure_subset_iff.2 ?_
      (closure_mono (image_subset_range _ _) hq)
    rintro _ ⟨x, rfl⟩
    exact (D.range_inclusion.subset (mem_range_self x)).2
  have hqK : q ∉ D.inclusion '' ⋃ k, range (D.lower k) ∪ range (D.upper k) := fun h =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1
      (D.range_inclusion.subset (image_subset_range _ _ h)).1 hqb
  obtain ⟨U, hU, hUK, hUc⟩ :=
    D.exists_nhds_isPreconnected_surface hqb hq0 (hK.isOpen_compl.mem_nhds hqK)
  obtain ⟨_, hzU, z, hz, rfl⟩ := mem_closure_iff_nhds.1 hq U hU
  have hpre : IsPreconnected (D.inclusion ⁻¹' U) := by
    rw [← D.isEmbedding.isInducing.isPreconnected_image, image_preimage_eq_inter_range]
    exact hUc
  have hoff : ∀ x ∈ D.inclusion ⁻¹' U, x ∉ circleSet D.lower ∪ circleSet D.upper := fun x hx h =>
    hUK hx (mem_image_of_mem _ (by
      rw [iUnion_union_distrib]
      exact h))
  refine ⟨z, hz, hoff z hzU, q, mem_closure_iff_nhds.2 fun N hN => ?_, hqb⟩
  obtain ⟨_, ⟨hxN, hxU⟩, x, -, rfl⟩ := mem_closure_iff_nhds.1 hq (N ∩ U) (inter_mem hN hU)
  exact ⟨_, hxN, x, hpre.subset_connectedComponentIn hzU hoff hxU, rfl⟩

/-- **Pushing to the boundary.**  A diffeomorphism with compact support off the upper circles and
off given points moves finitely many other points off these circles into the regions that reach
the boundary. -/
theorem exists_push_to_outerRegions {n : ℕ} {x : Fin n → D.Surface} (hx : Injective x)
    (hxu : ∀ C, x C ∉ circleSet D.upper) {P : Set D.Surface} (hP : P.Finite)
    (hxP : ∀ C, x C ∉ P) :
    ∃ (Θ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) (K : Set D.Surface),
      IsClosed K ∧ Disjoint K (circleSet D.upper ∪ P) ∧ (∀ z ∉ K, Θ z = z) ∧
      (∀ z, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Θ z : ℂ →L[ℝ] ℂ).det) ∧
      ∀ C, Θ (x C) ∈ D.outerRegions := by
  classical
  have : T2Space D.Surface := D.t2Space_surface
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have : LocallyPathConnectedSpace D.Surface :=
    ChartedSpace.locallyPathConnectedSpace ℂ D.Surface
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  have hE : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Nat.one_lt_ofNat
  suffices h : ∀ s : Finset (Fin n), ∃ (Θ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface)
      (K : Set D.Surface), IsCompact K ∧ Disjoint K (circleSet D.upper ∪ P) ∧
      (∀ z ∉ K, Θ z = z) ∧ (∀ z, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Θ z : ℂ →L[ℝ] ℂ).det) ∧
      ∀ C ∈ s, Θ (x C) ∈ D.outerRegions by
    obtain ⟨Θ, K, hK, h1, h2, h3, h4⟩ := h Finset.univ
    exact ⟨Θ, K, hK.isClosed, h1, h2, h3, fun C => h4 C (Finset.mem_univ C)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞, ∅, isCompact_empty, empty_disjoint _,
      fun _ _ => rfl, fun z => ?_, fun C hC => absurd hC (Finset.notMem_empty C)⟩
    show 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : D.Surface → D.Surface) z : ℂ →L[ℝ] ℂ).det
    rw [mfderiv_id]
    show 0 < (ContinuousLinearMap.id ℝ ℂ).det
    simp [ContinuousLinearMap.det]
  | insert j s hj ih =>
    obtain ⟨Θ, K, hK, hKd, hfix, hdet, hout⟩ := ih
    set F := P ∪ (fun C => Θ (x C)) '' (s : Set (Fin n)) with hFdef
    have hF : F.Finite := hP.union (s.finite_toSet.image _)
    have hfixed : ∀ z ∈ circleSet D.upper ∪ P, Θ z = z :=
      fun z hz => hfix z fun h => disjoint_left.1 hKd h hz
    have hju : Θ (x j) ∉ circleSet D.upper := fun h => by
      have := Θ.injective (hfixed _ (Or.inl h))
      exact hxu j (this ▸ h)
    have hjF : Θ (x j) ∉ F := by
      rintro (h | ⟨C, hC, hCj⟩)
      · have := Θ.injective (hfixed _ (Or.inr h))
        exact hxP j (this ▸ h)
      · exact hj (hx (Θ.injective hCj) ▸ hC)
    set U := connectedComponentIn (circleSet D.upper)ᶜ (Θ (x j)) with hUdef
    have hUo : IsOpen U := (isCompact_iUnion fun i => isCompact_range
      (D.upper_isSmoothEmbedding i).isEmbedding.continuous).isClosed.isOpen_compl
        |>.connectedComponentIn
    obtain ⟨y, ⟨hyU, hyo⟩, hyF⟩ := (FloerAnalysis.Isotopy.dense_compl_of_finite (𝓘(ℝ, ℂ)) hF
      ).inter_open_nonempty _ (hUo.inter D.isOpen_outerRegions) (D.inter_outerRegions_nonempty hju)
    have hUF : IsPathConnected (U \ F) := by
      rw [← (hUo.sdiff hF.isClosed).isConnected_iff_isPathConnected]
      exact ⟨⟨y, hyU, hyF⟩, Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) hE hUo
        isPreconnected_connectedComponentIn
        (fun _ _ => BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℂ))) hF⟩
    have hj' : JoinedIn (U \ F) (Θ (x j)) y :=
      hUF.joinedIn _ ⟨mem_connectedComponentIn hju, hjF⟩ _ ⟨hyU, hyF⟩
    obtain ⟨K₁, hK₁, hpK₁, hK₁U⟩ := exists_compact_between
      (isCompact_range hj'.somePath.continuous) (hUo.sdiff hF.isClosed)
      (range_subset_iff.2 hj'.somePath_mem)
    set U₀ := connectedComponentIn (interior K₁) (Θ (x j)) with hU₀
    have hyU₀ : y ∈ U₀ := (isPreconnected_range hj'.somePath.continuous).subset_connectedComponentIn
      ⟨0, hj'.somePath.source⟩ hpK₁ ⟨1, hj'.somePath.target⟩
    have hxU₀ : Θ (x j) ∈ U₀ :=
      mem_connectedComponentIn (hpK₁ ⟨0, hj'.somePath.source⟩)
    obtain ⟨e, he, hefix, hey⟩ := FloerAnalysis.BP.exists_diffeomorph_push
      isOpen_interior.connectedComponentIn isPreconnected_connectedComponentIn hxU₀ hyU₀
    have hefix' : ∀ z ∉ K₁, e z = z := fun z hz =>
      hefix z fun h => hz (interior_subset (connectedComponentIn_subset _ _ h))
    refine ⟨Θ.trans e, K ∪ K₁, hK.union hK₁, disjoint_union_left.2 ⟨hKd, disjoint_left.2 ?_⟩,
      fun z hz => ?_, fun z => FloerAnalysis.BP.det_mfderiv_comp_pos (f := Θ) (g := e)
        (Θ.contMDiff.mdifferentiable (by simp) z) (e.contMDiff.mdifferentiable (by simp) _)
        (hdet z) (he _), fun C hC => ?_⟩
    · rintro z hz (h | h)
      · exact connectedComponentIn_subset _ _ (hK₁U hz).1 h
      · exact (hK₁U hz).2 (Or.inl h)
    · show e (Θ z) = z
      rw [hfix z fun h => hz (Or.inl h), hefix' z fun h => hz (Or.inr h)]
    · show e (Θ (x C)) ∈ D.outerRegions
      rcases Finset.mem_insert.1 hC with rfl | hC
      · exact hey ▸ hyo
      · rw [hefix' _ fun h => (hK₁U h).2 (Or.inr ⟨C, hC, rfl⟩)]
        exact hout C hC

/-- **The arcs.**  Small discs on upper circles give disjoint discs off given points, which near
the circle are the small ones and whose axes meet no other upper circle, run into regions that
reach the boundary and cross the lower circles transversally. -/
theorem exists_fingerArcs {n : ℕ} {arc : Fin n → Fin D.size} (harc : Injective arc)
    {seed : Fin n → ℂ → D.Surface} (hseed : ∀ C, IsDisc (seed C) (ball 0 1))
    (hlow : ∀ C, ∀ z ∈ ball (0 : ℂ) 1, seed C z ∉ circleSet D.lower)
    (hup : ∀ C, ∀ z ∈ ball (0 : ℂ) 1, ∀ j,
      seed C z ∈ range (D.upper j) ↔ j = arc C ∧ z.re = 0)
    {P : Set D.Surface} (hP : P.Finite)
    (hPc : Disjoint P (circleSet D.lower ∪ circleSet D.upper)) :
    ∃ (Φ : Fin n → ℂ → D.Surface) (O : Fin n → Set ℂ),
      (Pairwise fun C C' => Disjoint (Φ C '' O C) (Φ C' '' O C')) ∧ ∀ C,
      IsDisc (Φ C) (O C) ∧ Disjoint (Φ C '' O C) P ∧
      (∀ z ∈ O C, ∀ j, Φ C z ∈ range (D.upper j) ↔ j = arc C ∧ z.re = 0) ∧
      ∃ a t b d : ℝ, a < 0 ∧ 0 < d ∧ 0 < t ∧ t < b ∧ (∀ x ∈ Icc a b, (x : ℂ) ∈ O C) ∧
        (∀ x ∈ Icc a d, Φ C x ∉ circleSet D.lower) ∧
        (∀ x ∈ Icc a d, ∃ w ∈ ball (0 : ℂ) 1, w.re = x ∧ Φ C x = seed C w) ∧
        (∀ x ∈ Icc t b, Φ C x ∈ D.outerRegions) ∧
        ∀ l s, ∀ x ∈ Icc a b, D.lower l s = Φ C x → FloerAnalysis.signedArea
          (HeegaardFloer.velocity (D.lower l) s)
          (FloerAnalysis.curveVelocity (fun u : ℝ => Φ C u) x) ≠ 0 := by
  classical
  have : T2Space D.Surface := D.t2Space_surface
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have h01 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hcentre : ∀ C, seed C 0 ∈ range (D.upper (arc C)) := fun C =>
    (hup C 0 h01 _).2 ⟨rfl, rfl⟩
  have hcinj : Injective fun C => seed C 0 := fun C C' h => harc <| by
    by_contra hne
    exact disjoint_left.1 (D.upper_pairwise_disjoint hne) (hcentre C)
      (show seed C 0 ∈ _ from (show seed C 0 = seed C' 0 from h) ▸ hcentre C')
  obtain ⟨U, hU, hUd⟩ := (finite_range fun C => seed C 0).t2_separation
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) 1 ∧
      ∀ C, seed C z ∈ U (seed C 0) ∧ seed C z ∉ P := by
    refine Filter.Eventually.and (isOpen_ball.mem_nhds h01) (eventually_all.2 fun C => ?_)
    have hc : ContinuousAt (seed C) 0 :=
      (hseed C).contMDiffOn.continuousOn.continuousAt (isOpen_ball.mem_nhds h01)
    exact Filter.Eventually.and
      (show ∀ᶠ z in 𝓝 (0 : ℂ), seed C z ∈ U (seed C 0) from
        hc.preimage_mem_nhds ((hU _).2.mem_nhds (hU _).1))
      (hc.preimage_mem_nhds (hP.isClosed.isOpen_compl.mem_nhds fun h =>
        disjoint_left.1 hPc h (Or.inr (mem_iUnion.2 ⟨_, hcentre C⟩))))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hsep : ∀ C C', ∀ z ∈ ball (0 : ℂ) r, ∀ z' ∈ ball (0 : ℂ) r,
      seed C z = seed C' z' → C = C' := fun C C' z hz z' hz' h => by
    by_contra hne
    exact disjoint_left.1 (hUd (mem_range_self C) (mem_range_self C') (hcinj.ne hne))
      ((hball z hz).2 C).1 (h ▸ ((hball z' hz').2 C').1)
  have hhalf : ((r / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  set x : Fin n → D.Surface := fun C => seed C ((r / 2 : ℝ) : ℂ) with hx
  have hxu : ∀ C, x C ∉ circleSet D.upper := fun C h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    have := ((hup C _ (hball _ hhalf).1 j).1 hj).2
    simp at this
    linarith
  obtain ⟨Θ, K, hK, hKd, hfix, hdet, hout⟩ := D.exists_push_to_outerRegions
    (x := x) (fun C C' h => hsep C C' _ hhalf _ hhalf h) hxu hP
    fun C => ((hball _ hhalf).2 C).2
  have hfixed : ∀ z ∈ circleSet D.upper ∪ P, Θ z = z :=
    fun z hz => hfix z fun h => disjoint_left.1 hKd h hz
  -- small radii: near the centre nothing moves, near the end we are outside
  have hρev : ∀ C, ∀ᶠ z in 𝓝 (0 : ℂ), seed C z ∉ K := fun C =>
    ((hseed C).contMDiffOn.continuousOn.continuousAt
      (isOpen_ball.mem_nhds h01)).preimage_mem_nhds (hK.isOpen_compl.mem_nhds fun h =>
        disjoint_left.1 hKd h (Or.inl (mem_iUnion.2 ⟨_, hcentre C⟩)))
  have hηev : ∀ C, ∀ᶠ z in 𝓝 ((r / 2 : ℝ) : ℂ), Θ (seed C z) ∈ D.outerRegions := fun C =>
    (Θ.continuous.continuousAt.comp ((hseed C).contMDiffOn.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (hball _ hhalf).1))).preimage_mem_nhds
      (D.isOpen_outerRegions.mem_nhds (hout C))
  choose ρ₀ hρ₀ hρK using fun C => Metric.eventually_nhds_iff_ball.1 (hρev C)
  choose η₀ hη₀ hηo using fun C => Metric.eventually_nhds_iff_ball.1 (hηev C)
  set m : Fin n → ℝ := fun C => min (min (ρ₀ C) (η₀ C)) (r / 2) with hm
  have hm0 : ∀ C, 0 < m C := fun C => lt_min (lt_min (hρ₀ C) (hη₀ C)) (half_pos hr)
  -- the shift
  have hbase : ∀ C, IsDisc (Θ ∘ seed C) (ball 0 r) := fun C =>
    ((hseed C).mono isOpen_ball fun z hz => (hball z hz).1).comp_diffeomorph Θ hdet
  have hseg : ∀ C, ∀ u ∈ Icc (-(m C / 4)) (r / 2), ((u : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
    intro C u hu
    have hle : m C ≤ r / 2 := min_le_right _ _
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hu.1, hm0 C], by linarith [hu.2]⟩
  choose h hh hhO htr using fun C => FloerAnalysis.BP.exists_transverse_shear (hbase C)
    (hseg C) (c := D.lower) (fun l => (D.lower_isSmoothEmbedding l).contMDiff)
    (ρ := fun _ => 1) contDiff_const (fun l s u _ _ => Or.inl one_ne_zero)
    (show 0 < m C / 4 by linarith [hm0 C])
  set sh : Fin n → ℂ → ℂ := fun C => FloerAnalysis.BP.shear (fun _ => 1) (h C) with hsh
  have hshre : ∀ C z, (sh C z).re = z.re := fun C z => FloerAnalysis.BP.shear_re _ _ _
  refine ⟨fun C => Θ ∘ seed C ∘ sh C, fun C => sh C ⁻¹' ball 0 r, fun C C' hne => ?_,
    fun C => ⟨(hbase C).comp_shear (h C) contDiff_const, disjoint_left.2 ?_,
      fun z hz j => ?_, ?_⟩⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
    exact hne (hsep C' C _ hz' _ hz (Θ.injective he)).symm
  · rintro _ ⟨z, hz, rfl⟩ hzP
    have h2 : Θ (seed C (sh C z)) = seed C (sh C z) := Θ.injective (hfixed _ (Or.inr hzP))
    exact ((hball _ hz).2 C).2 (h2 ▸ (hzP : Θ (seed C (sh C z)) ∈ P))
  · rw [← hshre C z, ← hup C _ (hball _ hz).1 j]
    refine ⟨fun hj => ?_, fun hj => ?_⟩
    · have h2 : Θ (seed C (sh C z)) = seed C (sh C z) :=
        Θ.injective (hfixed _ (Or.inl (mem_iUnion.2 ⟨j, hj⟩)))
      exact h2 ▸ (hj : Θ (seed C (sh C z)) ∈ range (D.upper j))
    · show Θ (seed C (sh C z)) ∈ _
      rw [hfixed _ (Or.inl (mem_iUnion.2 ⟨j, hj⟩))]
      exact hj
  · have hle : m C ≤ r / 2 := min_le_right _ _
    have hlρ : m C ≤ ρ₀ C := (min_le_left _ _).trans (min_le_left _ _)
    have hlη : m C ≤ η₀ C := (min_le_left _ _).trans (min_le_right _ _)
    have hpos := hm0 C
    have hnear : ∀ u c : ℝ, |u - c| ≤ m C / 4 → sh C u ∈ ball ((c : ℝ) : ℂ) (m C) := fun u c hu => by
      rw [Metric.mem_ball, dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      simp only [Complex.sub_re, Complex.sub_im, hsh, FloerAnalysis.BP.shear_re,
        FloerAnalysis.BP.shear_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_add,
        mul_one]
      linarith [hh C]
    have hsmall : ∀ u ∈ Icc (-(m C / 4)) (m C / 4), sh C u ∈ ball (0 : ℂ) 1 ∧
        Θ (seed C (sh C u)) = seed C (sh C u) := fun u hu => by
      have h := hnear u 0 (by simpa using abs_le.2 ⟨hu.1, hu.2⟩)
      rw [Complex.ofReal_zero] at h
      exact ⟨(hball _ (ball_subset_ball (by linarith) h)).1,
        hfix _ (hρK C _ (ball_subset_ball hlρ h))⟩
    refine ⟨-(m C / 4), r / 2 - m C / 4, r / 2, m C / 4, by linarith, by linarith, by linarith,
      by linarith, hhO C, fun u hu hl => ?_, fun u hu => ?_, fun u hu => ?_,
      fun l s u hu e => htr C l s u hu e⟩
    · obtain ⟨h1, h2⟩ := hsmall u hu
      exact hlow C _ h1 (h2 ▸ hl)
    · exact ⟨sh C u, (hsmall u hu).1, by rw [hshre]; simp, (hsmall u hu).2⟩
    · exact hηo C _ (ball_subset_ball hlη (hnear u (r / 2) (abs_le.2
        ⟨by linarith [hu.1], by linarith [hu.2]⟩)))

end Sutured.BalancedDiagram

end
