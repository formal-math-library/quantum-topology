/-
The interpolated phases of a domain without outer part.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.Sutured.CappedDiagram.Basic
import Canon.Lemmas.Sutured.CountedSpinc.Bubble
import Canon.Lemmas.Sutured.CountedSpinc.Interpolation
import Canon.Lemmas.Sutured.CountedSpinc.Phase

/-!
# Phases of a domain

A domain of compact support whose boundary consists of arcs on the circles from `x` to `y` and
back, as that of a class without multiplicity in the outer regions, gives a family in
time of complex functions with zeros only at the points of one of the generators alone, positive
at those of `x`, negative at those of `y`, and one off the lower circles early, off the upper
circles late and off a compact set at all times.

## Main results

* `Sutured.BalancedDiagram.exists_isCompact_of_nonOuter`: the regions that do not reach the
  boundary have compact closure.
* `Sutured.CountedSpinc.exists_phaseFamily_of_jumps`.
-/

open Set Filter Topology Function HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy ComplexConjugate
open scoped Manifold ContDiff Real

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- The points off the circles in regions that do not reach the boundary lie in a compact set. -/
theorem BalancedDiagram.exists_isCompact_of_nonOuter :
    ∃ K : Set D.Surface, IsCompact K ∧
      ∀ u ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), u ∉ D.outerRegions → u ∈ K := by
  classical
  set C : Set D.Surface := Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper with hC
  obtain ⟨B, hB, -, hmeet⟩ := D.exists_finite_meetsEveryRegion
  set B₀ : Set D.Surface := {b | b ∈ B ∧ b ∉ C ∧ b ∉ D.outerRegions}
  refine ⟨⋃ b ∈ B₀, closure (connectedComponentIn Cᶜ b), ?_, fun u hu huo => ?_⟩
  · refine (hB.subset fun b hb => hb.1).isCompact_biUnion fun b hb => ?_
    set E := closure (D.inclusion '' connectedComponentIn Cᶜ b) with hE
    have hEr : E ⊆ range D.inclusion := by
      intro q hq
      rw [D.range_inclusion]
      refine ⟨((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).2 fun hqb =>
        hb.2.2 ⟨hb.2.1, q, hq, hqb⟩, ?_⟩
      refine closure_minimal ?_ (isClosed_eq D.isGradientLike.2.1.continuous continuous_const) hq
      rintro _ ⟨z, -, rfl⟩
      exact (D.range_inclusion.subset (mem_range_self z)).2
    have hpre : IsCompact (D.inclusion ⁻¹' E) := by
      rw [D.isEmbedding.isInducing.isCompact_iff, image_preimage_eq_of_subset hEr]
      exact isClosed_closure.isCompact
    exact hpre.of_isClosed_subset isClosed_closure
      (closure_minimal (fun z hz => subset_closure (mem_image_of_mem _ hz))
        (isClosed_closure.preimage D.isEmbedding.continuous))
  · have huC : u ∉ C := hu
    have huC' : u ∉ ⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k := by
      rw [iUnion_union_distrib]; exact hu
    obtain ⟨b, hb, hbu⟩ := hmeet u huC'
    have hbu' : b ∈ connectedComponentIn Cᶜ u := by
      rw [iUnion_union_distrib] at hbu; exact hbu
    have heq : connectedComponentIn Cᶜ u = connectedComponentIn Cᶜ b :=
      connectedComponentIn_eq hbu'
    refine mem_iUnion₂.2 ⟨b, ⟨hb, connectedComponentIn_subset _ _ hbu', fun hbo => huo ⟨huC, ?_⟩⟩,
      subset_closure ?_⟩
    · change (closure (D.inclusion '' connectedComponentIn Cᶜ u) ∩ _).Nonempty
      rw [heq]
      exact hbo.2
    · rw [← heq]
      exact mem_connectedComponentIn huC

namespace CountedSpinc

variable {D}

/-- The sign of a zero is that of the value of the orientation at the coordinates. -/
theorem exists_hasFDerivAt_of_band {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d : ℕ} {c : Fin d → Circle → S} {G : Fin d → ℝ × ℝ → S}
    (h : IsBandFamily c G) {s t : Fin d → ℝ} {k : Fin d} (hst : Circle.exp (s k) ≠ Circle.exp (t k)) :
    (∃ L : ℂ →L[ℝ] ℂ, 0 < L.det ∧
      HasFDerivAt (fun u => bandProd G s t ((chartAt ℂ (c k (Circle.exp (s k)))).symm u)) L
        (chartAt ℂ (c k (Circle.exp (s k))) (c k (Circle.exp (s k))))) ∧
    ∃ L : ℂ →L[ℝ] ℂ, L.det < 0 ∧
      HasFDerivAt (fun u => bandProd G s t ((chartAt ℂ (c k (Circle.exp (t k)))).symm u)) L
        (chartAt ℂ (c k (Circle.exp (t k))) (c k (Circle.exp (t k)))) := by
  have hne : ∀ m : ℤ, t k ≠ s k + m * (2 * π) := fun m e =>
    hst (Circle.exp_eq_exp.2 ⟨m, e⟩).symm
  have key : ∀ θ : ℝ, ∀ L₀ : ℝ × ℝ →L[ℝ] ℂ, HasFDerivAt (bandFactor (s k) (t k)) L₀ (θ, 0) →
      ∃ L : ℂ →L[ℝ] ℂ, ∃ a : ℝ, 0 < a ∧ L.det = a * signedArea (L₀ (1, 0)) (L₀ (0, 1)) ∧
        HasFDerivAt (fun u => bandProd G s t ((chartAt ℂ (c k (Circle.exp θ))).symm u)) L
          (chartAt ℂ (c k (Circle.exp θ)) (c k (Circle.exp θ))) := by
    intro θ L₀ hL₀
    obtain ⟨L, hL, a, ha, hdet⟩ := exists_hasFDerivAt_bandExtend (x₀ := (1 : ℂ)) (h.isBand k)
      (h.positive k) (fun y θ => bandFactor_periodic _ _ θ y) (p := (θ, 0)) (by simp) hL₀
    rw [h.core] at hL
    refine ⟨L, a, ha, (det_eq_area L).trans hdet, hL.congr_of_eventuallyEq ?_⟩
    set φ := chartAt ℂ (c k (Circle.exp θ))
    have hO : IsOpen (G k '' (univ ×ˢ Ioo (-1) 1)) :=
      (h.isBand k).isOpen_image (isOpen_univ.prod isOpen_Ioo) fun q hq => abs_lt.2 hq.2
    filter_upwards [(φ.tendsto_symm (mem_chart_source ℂ _)).eventually (hO.mem_nhds
      ⟨(θ, 0), ⟨mem_univ _, by norm_num⟩, h.core k θ⟩)] with u hu
    obtain ⟨r, hr, hru⟩ := hu
    rw [← hru, h.bandProd_apply s t (abs_lt.2 hr.2),
      bandExtend_apply (h.isBand k) (fun y θ => bandFactor_periodic _ _ θ y) (abs_lt.2 hr.2)]
  have harea : ∀ C : ℂ, signedArea ((C • positiveModel) (1, 0)) ((C • positiveModel) (0, 1)) =
      2 * Complex.normSq C := fun C => by
    simp [positiveModel, signedArea, Complex.normSq_apply]
    field_simp
  constructor
  · obtain ⟨C, hC, hd⟩ := hasFDerivAt_bandFactor_start hne 0
    simp only [Int.cast_zero, zero_mul, add_zero] at hd
    obtain ⟨L, a, ha, hdet, hL⟩ := key _ _ hd
    exact ⟨L, hdet ▸ mul_pos ha (by rw [harea]; exact mul_pos two_pos (Complex.normSq_pos.2 hC)), hL⟩
  · obtain ⟨C, hC, hd⟩ := hasFDerivAt_bandFactor_end hne 0
    simp only [Int.cast_zero, zero_mul, add_zero] at hd
    obtain ⟨L, a, ha, hdet, hL⟩ := key _ _ hd
    refine ⟨L, hdet ▸ mul_neg_of_pos_of_neg ha ?_, hL⟩
    have h2 := Complex.normSq_pos.2 hC
    simp [positiveModel, signedArea, Complex.normSq_apply] at h2 ⊢
    field_simp
    nlinarith [h2, Real.pi_pos]

/-- Changing the time does not change a zero. -/
theorem hasFDerivAt_time {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {A : ℝ × S → ℂ}
    {F : S → ℂ} {z : S} {t : ℝ} {I : Set ℝ} (hI : I ∈ 𝓝 t) (hA : ∀ r ∈ I, ∀ p, A (r, p) = F p)
    {L : ℂ →L[ℝ] ℂ} (hL : HasFDerivAt (fun u => F ((chartAt ℂ z).symm u)) L (chartAt ℂ z z)) :
    HasFDerivAt (fun u : ℝ × ℂ => A (u.1, (chartAt ℂ z).symm u.2))
      (L.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, chartAt ℂ z z) := by
  refine (hL.comp (t, chartAt ℂ z z) hasFDerivAt_snd).congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hI] with u hu
  exact hA _ hu _

/-- **Phases of a domain.**  Given corners from `x` to `y` and back on the circles and a function
on the regions of compact support with their jumps, and given open sets about the circles, there is
for every width a family of functions that are one off the first early, off the second late and
off one compact set always, with zeros only at the points of `x` or `y` alone, positive at those of
`x` and negative at those of `y`. -/
theorem exists_phaseFamily_of_jumps [Nonempty D.Surface] {x y : D.Generator} {n : D.Surface → ℤ}
    (hn : ∀ u ∈ ((⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k))ᶜ,
      ∀ w ∈ connectedComponentIn ((⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k))ᶜ u, n w = n u)
    {K₀ : Set D.Surface} (hK₀ : IsCompact K₀)
    (hnK : ∀ u ∈ ((⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k))ᶜ, u ∉ K₀ → n u = 0)
    {s t s' t' : Fin D.size → ℝ}
    (hsx : SymmetricProductSpace.mk (fun k => D.lower k (Circle.exp (s k))) = (x : D.SymProduct))
    (hty : SymmetricProductSpace.mk (fun k => D.lower k (Circle.exp (t k))) = (y : D.SymProduct))
    (hs'y : SymmetricProductSpace.mk (fun k => D.upper k (Circle.exp (s' k))) = (y : D.SymProduct))
    (ht'x : SymmetricProductSpace.mk (fun k => D.upper k (Circle.exp (t' k))) = (x : D.SymProduct))
    (hjA : ∀ k θ, (∀ j, D.lower k (Circle.exp θ) ∉ range (D.upper j)) →
      HasJump n (D.lower k) θ (crossCount θ (s k) (t k)))
    (hjB : ∀ k θ, (∀ j, D.upper k (Circle.exp θ) ∉ range (D.lower j)) →
      HasJump n (D.upper k) θ (crossCount θ (s' k) (t' k))) :
    ∃ p q : Fin D.size → D.Surface, SymmetricProductSpace.mk p = (x : D.SymProduct) ∧
      SymmetricProductSpace.mk q = (y : D.SymProduct) ∧
      (∀ k, p k ∈ range (D.lower k) ∧ q k ∈ range (D.lower k)) ∧
      ∀ UA UB : Set D.Surface, IsOpen UA → IsOpen UB → (∀ k, range (D.lower k) ⊆ UA) →
        (∀ k, range (D.upper k) ⊆ UB) → ∃ K, IsCompact K ∧ ∀ ε > (0 : ℝ),
          ∃ A : ℝ × D.Surface → ℂ, Continuous A ∧
            (∀ t z, A (t, z) = 0 ↔ ∃ k, p k ≠ q k ∧ (z = p k ∨ z = q k)) ∧
            (∀ t z, z ∉ K → A (t, z) = 1) ∧
            (∀ t z, t ≤ -ε → z ∉ UA → A (t, z) = 1) ∧ (∀ t z, ε ≤ t → z ∉ UB → A (t, z) = 1) ∧
            (∀ t z, t ≤ -ε → A (t, z) = A (-ε, z)) ∧ (∀ t z, ε ≤ t → A (t, z) = A (ε, z)) ∧
            ∀ k t, p k ≠ q k → ε < |t| →
              (∃ L : ℂ →L[ℝ] ℂ, 0 < L.det ∧ HasFDerivAt
                (fun u : ℝ × ℂ => A (u.1, (chartAt ℂ (p k)).symm u.2))
                (L.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, chartAt ℂ (p k) (p k))) ∧
              ∃ L : ℂ →L[ℝ] ℂ, L.det < 0 ∧ HasFDerivAt
                (fun u : ℝ × ℂ => A (u.1, (chartAt ℂ (q k)).symm u.2))
                (L.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, chartAt ℂ (q k) (q k)) := by
  classical
  have := D.t2Space_surface
  have := D.secondCountableTopology_surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  have ha := D.isCurveFamily_lower
  have hb := D.isCurveFamily_upper
  set p : Fin D.size → D.Surface := fun k => D.lower k (Circle.exp (s k)) with hp
  set q : Fin D.size → D.Surface := fun k => D.lower k (Circle.exp (t k)) with hq
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ p).1 (ht'x.trans hsx.symm)
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ q).1 (hs'y.trans hty.symm)
  have hpb : ∀ k, p k = D.upper (σ k) (Circle.exp (t' (σ k))) := fun k => congrFun hσ k
  have hqb : ∀ k, q k = D.upper (τ k) (Circle.exp (s' (τ k))) := fun k => congrFun hτ k
  have huniq : ∀ {c : Fin D.size → Circle → D.Surface}, CurveFamily.IsCurveFamily c →
      ∀ {i j : Fin D.size} {a b : Circle}, c i a = c j b → i = j ∧ a = b := fun hc i j a b e => by
    have hij : i = j := by
      by_contra h
      exact disjoint_left.1 (hc.disjoint h) ⟨a, rfl⟩ ⟨b, e.symm⟩
    subst hij
    exact ⟨rfl, hc.injective i e⟩
  have hshare : ∀ k, p k ≠ q k ↔ Circle.exp (s k) ≠ Circle.exp (t k) := fun k =>
    not_congr ((ha.injective k).eq_iff)
  have hσne : ∀ k, p k ≠ q k → Circle.exp (s' (σ k)) ≠ Circle.exp (t' (σ k)) := fun k hne e => by
    have h2 : p k = q (τ.symm (σ k)) := by rw [hpb, hqb, τ.apply_symm_apply, e]
    exact hne (h2.trans (congrArg q (huniq ha h2).1.symm))
  have hτne : ∀ k, p k ≠ q k → Circle.exp (s' (τ k)) ≠ Circle.exp (t' (τ k)) := fun k hne e => by
    have h2 : q k = p (σ.symm (τ k)) := by rw [hpb, hqb, σ.apply_symm_apply, e]
    exact hne ((congrArg p (huniq ha h2).1).trans h2.symm)
  refine ⟨p, q, hsx, hty, fun k => ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, fun UA UB hUA hUB hlA huB => ?_⟩
  -- the bands
  have hsm : ∀ {c : Fin D.size → Circle → D.Surface},
      (∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k)) →
      ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k) := fun h k => (h k).contMDiff
  have hbands : ∀ {c : Fin D.size → Circle → D.Surface}, CurveFamily.IsCurveFamily c →
      (∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k)) →
      ∀ {U : Set D.Surface}, IsOpen U → (∀ k, range (c k) ⊆ U) →
      ∃ G, IsBandFamily c G ∧ ∀ k (r : ℝ × ℝ), |r.2| < 1 → G k r ∈ U := by
    intro c hc he U hU hcU
    obtain ⟨G, h1, h2, h3, h4, h5⟩ := exists_positive_bands hc (hsm he) (fun k u => by
      rw [RegionIndex.curveVelocity_comp_exp (hc.contMDiff k)]
      exact hc.velocity_ne_zero k _) hU hcU
    exact ⟨G, ⟨h1, h2, h3, h5⟩, h4⟩
  obtain ⟨GA, hGA, hGAU⟩ := hbands ha D.lower_isSmoothEmbedding hUA hlA
  obtain ⟨GB, hGB, hGBU⟩ := hbands hb D.upper_isSmoothEmbedding hUB huB
  -- the zeros
  have hzA : ∀ z, bandProd GA s t z = 0 ↔ ∃ k, p k ≠ q k ∧ (z = p k ∨ z = q k) := fun z => by
    rw [hGA.bandProd_eq_zero_iff]
    exact exists_congr fun k => and_congr_left' (hshare k).symm
  have hzB : ∀ z, bandProd GB s' t' z = 0 ↔ ∃ k, p k ≠ q k ∧ (z = p k ∨ z = q k) := fun z => by
    rw [hGB.bandProd_eq_zero_iff]
    constructor
    · rintro ⟨j, hne, hz | hz⟩
      · refine ⟨τ.symm j, fun e => hne ?_, Or.inr (by rw [hqb, τ.apply_symm_apply, hz])⟩
        rw [hpb, hqb, τ.apply_symm_apply] at e
        obtain ⟨h1, h2⟩ := huniq hb e
        rw [h1] at h2
        exact h2.symm
      · refine ⟨σ.symm j, fun e => hne ?_, Or.inl (by rw [hpb, σ.apply_symm_apply, hz])⟩
        rw [hpb, hqb, σ.apply_symm_apply] at e
        obtain ⟨h1, h2⟩ := huniq hb e
        rw [← h1] at h2
        exact h2.symm
    · rintro ⟨k, hne, rfl | rfl⟩
      exacts [⟨σ k, hσne k hne, Or.inr (hpb k)⟩, ⟨τ k, hτne k hne, Or.inl (hqb k)⟩]
  -- the argument
  obtain ⟨N, hN, hNt, K₁, hK₁, hN0⟩ := exists_phase ha hb D.transverse hGA hGB (n := n) hn hK₀ hnK
    (s := s) (t := t) (s' := s') (t' := t') hjA hjB
  set mid : (Fin D.size → ℝ × ℝ → D.Surface) → Set D.Surface :=
    fun G => ⋃ k, G k '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2))
  refine ⟨K₁ ∪ (mid GA ∪ mid GB), hK₁.union
    ((isCompact_iUnion fun k => isCompact_middle (hGA.isBand k)).union
      (isCompact_iUnion fun k => isCompact_middle (hGB.isBand k))), fun ε hε => ?_⟩
  have hone : ∀ {c : Fin D.size → Circle → D.Surface} {G}, IsBandFamily c G → ∀ (s t : Fin D.size → ℝ),
      ∀ z ∉ mid G, bandProd G s t z = 1 := fun hG s t z hz => Finset.prod_eq_one fun k _ =>
    (bandExtend_eventuallyEq_const (hG.isBand k) (fun y θ => bandFactor_periodic _ _ θ y)
      (fun _ hr => bandFactor_eq_one hr) fun h => hz (mem_iUnion.2 ⟨k, h⟩)).eq_of_nhds
  obtain ⟨A, hAc, hA0, hAl, hAu, hA1⟩ := exists_interpolation (hGA.continuous_bandProd s t)
    (hGB.continuous_bandProd s' t') (fun z => (hzA z).trans (hzB z).symm) hN hNt
    (K := K₁ ∪ (mid GA ∪ mid GB)) (fun z hz => by
      simp only [mem_union, not_or] at hz
      exact ⟨hone hGA s t z hz.2.1, hone hGB s' t' z hz.2.2, hN0 z hz.1⟩) hε
  refine ⟨A, hAc, fun r z => (hA0 r z).trans (hzA z), hA1, fun r z hr hz => ?_, fun r z hr hz => ?_,
    fun r z hr => by rw [hAl r z hr, hAl (-ε) z le_rfl],
    fun r z hr => by rw [hAu r z hr, hAu ε z le_rfl], fun k r hne hr => ?_⟩
  · rw [hAl r z hr, (bandProd_of_forall_ne (G := GA) (q := z) (s := s) (t := t) fun l v hv e => hz (e ▸ hGAU l v hv)).1]
  · rw [hAu r z hr, (bandProd_of_forall_ne (G := GB) (q := z) (s := s') (t := t') fun l v hv e => hz (e ▸ hGBU l v hv)).1,
      map_one]
  rcases lt_abs.1 hr with hlate | hearly
  · have hI : Ioi ε ∈ 𝓝 r := Ioi_mem_nhds hlate
    have hconj : ∀ {F : D.Surface → ℂ} {z : D.Surface} {L : ℂ →L[ℝ] ℂ},
        HasFDerivAt (fun u => F ((chartAt ℂ z).symm u)) L (chartAt ℂ z z) →
        ∃ L' : ℂ →L[ℝ] ℂ, L'.det = -L.det ∧
          HasFDerivAt (fun u => conj (F ((chartAt ℂ z).symm u))) L' (chartAt ℂ z z) := fun {F z L} hL => by
      refine ⟨Complex.conjCLE.toContinuousLinearMap.comp L, ?_,
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp _ hL⟩
      show LinearMap.det (Complex.conjAe.toLinearMap ∘ₗ L.toLinearMap) = _
      rw [LinearMap.det_comp]
      rw [show LinearMap.det Complex.conjAe.toLinearMap = (-1 : ℝ) from Complex.det_conjAe]
      show _ = -LinearMap.det L.toLinearMap
      ring
    constructor
    · have hne' := hσne k hne
      obtain ⟨-, L, hL, hd⟩ := exists_hasFDerivAt_of_band hGB hne'
      rw [← hpb k] at hd
      obtain ⟨L', hL', hd'⟩ := hconj hd
      exact ⟨L', by linarith, hasFDerivAt_time hI (fun v hv z => hAu v z (le_of_lt hv)) hd'⟩
    · have hne' := hτne k hne
      obtain ⟨⟨L, hL, hd⟩, -⟩ := exists_hasFDerivAt_of_band hGB hne'
      rw [← hqb k] at hd
      obtain ⟨L', hL', hd'⟩ := hconj hd
      exact ⟨L', by linarith, hasFDerivAt_time hI (fun v hv z => hAu v z (le_of_lt hv)) hd'⟩
  · have hI : Iio (-ε) ∈ 𝓝 r := Iio_mem_nhds (by linarith)
    obtain ⟨⟨L, hL, hd⟩, L₂, hL₂, hd₂⟩ := exists_hasFDerivAt_of_band hGA ((hshare k).1 hne)
    exact ⟨⟨L, hL, hasFDerivAt_time hI (fun v hv z => hAl v z (le_of_lt hv)) hd⟩,
      L₂, hL₂, hasFDerivAt_time hI (fun v hv z => hAl v z (le_of_lt hv)) hd₂⟩

end CountedSpinc

end Sutured
