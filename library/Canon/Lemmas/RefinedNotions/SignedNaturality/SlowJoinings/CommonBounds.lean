/-
Common bounds for the discs of many joining families.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Bounds
import Canon.Lemmas.RefinedNotions.SignedNaturality.SlowJoinings.SlowMembers

/-!
# Common bounds for many joining families

Let one constant tame the structures of many families that join paths.  Then one constant bounds
the Dirichlet integrals of all their discs by multiplicities, and the discs in classes free of the
basepoints with bounded Dirichlet integrals have common bounds on all derivatives.

## Main results

* `RefinedNotions.SignedNaturality.exists_dirichletIntegral_le_mul_of_tamed`: the integrals.
* `RefinedNotions.SignedNaturality.exists_isBoundedSolution_of_tamed`: the derivatives.
-/

open Set Metric FloerAnalysis FloerAnalysis.Continuation HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : PointedDiagram} (A : AnalyticData D) {C₁ : ℝ}

/-- **The energy** of the discs of all families that are tamed with one constant. -/
theorem exists_energy_le_mul_of_tamed
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun x : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
    (hC₁ : 0 < C₁) :
    ∃ C : ℝ≥0, ∀ {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
      {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ},
      IsPathJoining K J₀ J₁ T → (∀ t, A.IsPath (K t)) →
      (∀ t, ∀ s ∈ Icc (0 : ℝ) 1, IsTamedWith A.toNearlySymmetricData C₁ (K t s)) →
      ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
        ∀ u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ, ∀ M : ℕ,
          (∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
            (range ∘ D.upper) z φ n → n ≤ (M : ℤ)) →
          energy G (ball 0 1) (diskExtension u) ≤ C * M := by
  obtain ⟨F, ⟨-, -, hV, hdiag, -, hT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨C, hC0, htame⟩ := exists_isTamedField_of_taming A.metric G hV hdiag hC₁
  obtain ⟨L, hL⟩ := exists_energy_le_of_counts (g := A.metric) G hg
  lift C to ℝ≥0 using hC0.le
  refine ⟨C * L, fun {K J₀ J₁ T} h hK hC x y φ u hu M hM => ?_⟩
  have hfin : energy G (ball 0 1) (diskExtension u) ≠ ⊤ :=
    EN.energy_ball_ne_top (G := G) (isSmoothUpToBoundary_and_hasExponentialEnds A h hK hu).1
      (isSmoothUpToBoundary_and_hasExponentialEnds A h hK hu).2
  obtain ⟨-, hW, hφ, hsm, heq⟩ := hu
  have hcount : {z ∈ ball (0 : ℂ) 1 |
      ¬ (SymmetricProductSpace.points (diskExtension u z)).Nodup}.Countable :=
    countable_diagonalPreimage hV hdiag isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hsm
      (fun z hz hzV => (heq z hz).trans
        ((hK _).2.1 _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ hzV _))
      (exists_nodup_of_disjoint hdiag hT hW)
  rw [ENNReal.coe_mul]
  refine hL A.nearDiagonal C (fun z => K (stripTime z) (stripCoordinate z)) (ball 0 1)
    (diskExtension u) isOpen_ball hsm (fun z hz => ?_) heq hcount hfin
    (⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k)
    (isChartNull_iUnion fun k => (isChartNull_range (D.lower_isSmoothEmbedding k).contMDiff).union
      (isChartNull_range (D.upper_isSmoothEmbedding k).contMDiff))
    (fun w hw => isCompact_setOf_mem_points hW hw) M fun w hw S ε hS hε => ?_
  · have hs := MultiplicityPositive.stripCoordinate_mem_Icc hz
    exact ⟨htame _ fun p hp v w hvw => hC _ _ hs p hp v w hvw, (hK _).2.1 _ hs⟩
  · exact hasClassMultiplicity_le (fun k => (D.isClosed_circles k).1)
      (fun k => (D.isClosed_circles k).2) A.meetsEveryRegion hM hw
      ⟨u, hW, hφ, hasMultiplicity_sum_sign hW hw hS hε⟩

/-- **The Dirichlet integrals** of the discs of all families that are tamed with one constant. -/
theorem exists_dirichletIntegral_le_mul_of_tamed (hC₁ : 0 < C₁) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e) :
    ∃ C : ℝ≥0, ∀ {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
      {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ},
      IsPathJoining K J₀ J₁ T → (∀ t, A.IsPath (K t)) →
      (∀ t, ∀ s ∈ Icc (0 : ℝ) 1, IsTamedWith A.toNearlySymmetricData C₁ (K t s)) →
      ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
        ∀ u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ, ∀ M : ℕ,
          (∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
            (range ∘ D.upper) z φ n → n ≤ (M : ℤ)) →
          dirichletIntegral (e ∘ stripForm u) univ ≤ ENNReal.ofReal ((C * M : ℝ≥0) : ℝ) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨C, hC⟩ := exists_energy_le_mul_of_tamed A G hC₁
  obtain ⟨C', hC'⟩ := exists_forall_dirichletIntegral_stripForm_le G he isCompact_univ
  refine ⟨C' * C, fun {K J₀ J₁ T} h hK htame x y φ u hu M hM => ?_⟩
  obtain ⟨-, -, -, hsm, -⟩ := id hu
  refine (hC' u (diskExtension u) (fun _ _ => rfl) (mapsTo_univ _ _)
    fun z hz => ((hsm.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt
      (by simp)).mdifferentiableWithinAt).trans ?_
  rw [ENNReal.ofReal_coe_nnreal, mul_assoc]
  push_cast
  gcongr
  exact hC h hK htame x y φ u hu M hM

/-- **Common bounds on all derivatives** of the discs of families that are tamed with one constant
and have common bounds, in classes free of the basepoints and with bounded Dirichlet integrals. -/
theorem exists_isBoundedSolution_of_tamed (hC₁ : 0 < C₁) {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (Tg : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    {ι : Type*}
    {K : ι → ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {J₀ J₁ : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {T : ι → ℝ} (h : ∀ i, IsPathJoining (K i) (J₀ i) (J₁ i) (T i)) (hK : ∀ i t, A.IsPath (K i t))
    (htame : ∀ i t, ∀ s ∈ Icc (0 : ℝ) 1, IsTamedWith A.toNearlySymmetricData C₁ (K i t s))
    (hfam : IsStructureFamily (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      fun i => pointFamily (K i)) {x y : ι → D.Generator}
    {φ : ∀ i, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x i).1 (y i).1}
    (hfree : ∀ i, IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w (φ i))
    {u : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ i, u i ∈ discs (K i) (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x i).1 (y i).1 (φ i))
    {B : ℝ} (hB : ∀ i, dirichletIntegral (e ∘ stripForm (u i)) univ ≤ ENNReal.ofReal B) :
    ∃ C : ℕ → ℝ, ∀ i, IsBoundedSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e
      (pointFamily (K i)) B C (stripForm (u i)) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨F, ⟨-, -, hVo, -, hBV, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨W₀, hWo, hwW, -, havoid⟩ := exists_avoid_basepoints_of_field
    (a := range ∘ D.lower) (b := range ∘ D.upper) (fun k => (D.isClosed_circles k).1)
    (fun k => (D.isClosed_circles k).2) (w := D.w)
    (fun i hi => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hi
      exact hj.elim (D.w_notMem_circle i j).1 (D.w_notMem_circle i j).2)
    hVo fun i q ⟨j, hj⟩ => hBV ⟨q, ⟨j, hj ▸ A.w_mem i⟩, rfl⟩
  have hsol := fun i => isStripSolution_stripForm A (h i) (hK i) (hu i)
  obtain ⟨C, hC⟩ := exists_deriv_bounds_on_strip Tg hfam hsol fun η hη => by
    obtain ⟨r, hr, hmain⟩ := A.exists_small_energy hWo hwW Tg.contMDiff hC₁ one_pos hη
    refine ⟨r, hr, fun i z hz s hs _ => ?_⟩
    obtain ⟨-, hW, hφ, hsm, heq⟩ := id (hu i)
    have heq' : ∀ w ∈ (univ : Set (ℝ × ℝ)) ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
        planeVel (stripForm (u i)) w (0, 1) =
          K i w.2 w.1 (stripForm (u i) w) (planeVel (stripForm (u i)) w (1, 0)) := fun w hw =>
      eq_apply_of_add_apply_eq_zero (K i w.2 w.1 (stripForm (u i) w))
        (((h i).isPath w.2).1 w.1 (Ioo_subset_Icc_self hw.2.1) _) ((hsol i).equation w hw)
    refine hmain isOpen_univ ?_ ⟨(0, 0), mem_univ _, Or.inl rfl⟩ (hsol i).contMDiffOn ?_
      (hsol i).edge_zero (hsol i).edge_one (fun w hw hwV => ?_) (fun w hw => ?_) z hz
      (subset_univ _) s hs
    · rw [univ_inter]
      exact ((convex_Ioo (0 : ℝ) 1).prod convex_univ).isPreconnected
    · rintro w ⟨-, hw⟩ p hp
      obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective (stripForm (u i) w)
      obtain ⟨j, rfl⟩ : ∃ j, q j = p := SymmetricProductSpace.mem_points_mk.1 (hq ▸ hp)
      have hre : ((w.1 : ℂ) + w.2 * Complex.I).re ∈ Icc (0 : ℝ) 1 := by simpa using hw.1
      have hball := StripDisc.stripMap_mem_closedBall hre
      rw [stripForm, StripDisc.diskExtension_apply hball] at hq
      exact havoid (fun ζ => K i (stripTime ζ) (stripCoordinate ζ))
        (fun ζ hζ => (hK i _).2.1 _ (MultiplicityPositive.stripCoordinate_mem_Icc hζ))
        _ _ (φ i) (hfree i) (u i) hW hφ hsm (fun ζ hζ _ => heq ζ hζ) ⟨_, hball⟩ q hq j
    · rw [heq' w hw]
      exact (hK i w.2).2.1 w.1 (Ioo_subset_Icc_self hw.2.1) _ hwV _
    · exact isTamedAt_of_equation
        (fun p hp a b hab => (htame i w.2 w.1 (Ioo_subset_Icc_self hw.2.1) p hp a b hab).2)
        (heq' w hw)
  exact ⟨C, fun i => ⟨hsol i, hB i, fun k => hC i k⟩⟩

end RefinedNotions.SignedNaturality
