/-
Nearly symmetric paths on Heegaard diagrams of any genus.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.Diagram.GenusTwoSlide
import Canon.Lemmas.FloerAnalysis.TR.NearlySymmetricFamily

/-!
# Nearly symmetric paths on Heegaard diagrams

On a pointed Heegaard diagram of any genus the paths of nearly symmetric structures are open among
the smooth paths of almost complex structures that are the complex structure on the open set `V`.
Such a path can be changed at any time and any point off the closure of `V`, as little as one likes.
So the paths that differ from a given structure there are dense.

## Main results

* `Supplements.NearlySymmetricPaths.exists_perturbation`: the changed paths.
* `Supplements.NearlySymmetricPaths.dense_setOf_ne`: density.
* `Supplements.NearlySymmetricPaths.isOpen_setOf_mem`: openness.
* `Supplements.NearlySymmetricPaths.exists_genus_two`: the standard diagram of genus two.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis

noncomputable section

namespace Supplements.NearlySymmetricPaths

variable {D : PointedDiagram} (A : NearlySymmetricData D)

/-- The paths of nearly symmetric structures for the circles of the diagram and the data. -/
abbrev pathsOf : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) :=
  nearlySymmetricPaths SymmetricProductSpace.mk A.nearDiagonal A.metric
    {F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal A.metric F}

/-- A nearly symmetric path can be changed at any time `s₀` and point `x₀` off the closure of `V`:
it is the value at `0` of a family of nearly symmetric paths that is continuous there, does not
change the structures at other times, and changes the one at `s₀` and `x₀`. -/
theorem exists_perturbation (J : A.PathsOf) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    {x₀ : SymmetricProductSpace D.Surface D.d} (hx₀ : x₀ ∉ closure A.nearDiagonal) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ F : ℝ → A.PathsOf, F 0 = J ∧ ContinuousAt F 0 ∧
      (∀ᶠ t in 𝓝 0, ∀ s, δ ≤ |s - s₀| → (F t).1 s = J.1 s) ∧
      ∀ᶠ t in 𝓝[≠] 0, (F t).1 s₀ x₀ ≠ J.1 s₀ x₀ := by
  set c := extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀ with hc
  have hp : (s₀, c x₀) ∈ Icc (0 : ℝ) 1 ×ˢ c.target := ⟨hs₀, mem_extChartAt_target x₀⟩
  set v : Fin D.d → ℂ := fun _ => 1
  have hv : v ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, D.d_pos⟩)
  obtain ⟨L, hL⟩ := exists_commutator_eq (j := (J.1 s₀ x₀ : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)))
    (J.2.1.1 s₀ hs₀ x₀) hv v
  have hopen : IsOpen (c.target ∩ c.symm ⁻¹' (closure A.nearDiagonal)ᶜ) :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
      isClosed_closure.isOpen_compl
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_univ.prod hopen).mem_nhds (show (s₀, c x₀) ∈ univ ×ˢ _ from
      ⟨mem_univ _, mem_extChartAt_target x₀, by
        rw [mem_preimage, c.left_inv (mem_extChartAt_source x₀)]; exact hx₀⟩))
  let χ : ContDiffBump (s₀, c x₀) := ⟨min r δ / 2, min r δ, half_pos (lt_min hr hδ),
    half_lt_self (lt_min hr hδ)⟩
  have hsup : tsupport χ ⊆ univ ×ˢ (c.target ∩ c.symm ⁻¹' (closure A.nearDiagonal)ᶜ) := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_closedBall (min_le_left r δ)).trans hball
  set Y : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    chartEndomorphism x₀ (⇑χ) L with hYdef
  have hY : A.IsDirection Y := by
    refine ⟨contDiffOn_coefficients_chartEndomorphism χ.contDiff χ.hasCompactSupport
      (hsup.trans (prod_mono_right inter_subset_left)) L, fun s x hx =>
      chartEndomorphism_eq_zero fun hxs => ?_⟩
    by_contra hne
    have h := (hsup (subset_tsupport _ hne)).2.2
    rw [mem_preimage, c.left_inv (by rwa [hc, extChartAt_source])] at h
    exact h (subset_closure hx)
  obtain ⟨U, F, hU, h0, hF0, hFc, -, hfix, hder⟩ := A.exists_family J (Y := fun _ : Fin 1 => Y)
    fun _ => hY
  set a : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with ha
  have hlim : Tendsto (fun t : ℝ => t • a) (𝓝 0) (𝓝 0) := by
    have h : Continuous fun t : ℝ => t • a := continuous_id.smul continuous_const
    simpa using h.tendsto 0
  refine ⟨fun t => F (t • a), (congrArg F (zero_smul ℝ a)).trans hF0, ?_, ?_, ?_⟩
  · refine ContinuousAt.comp (g := F) (f := fun t : ℝ => t • a) (by rwa [zero_smul]) ?_
    rw [ContinuousAt, zero_smul]
    exact hlim
  · filter_upwards [hlim.eventually (hU.mem_nhds h0)] with t ht s hs
    funext x
    refine hfix _ ht s x fun _ => chartEndomorphism_eq_zero fun _ => χ.zero_of_le_dist ?_
    exact (min_le_right r δ).trans (hs.trans (le_max_left |s - s₀| _))
  · have h := (hder x₀ _ hp a).eventually_ne (c := coefficients J.1 x₀ (s₀, c x₀)) ?_
    · filter_upwards [h] with t ht he
      exact ht ((coefficients_self _ s₀ x₀).trans (he.trans (coefficients_self _ s₀ x₀).symm))
    · have hYL : coefficients Y x₀ (s₀, c x₀) = L := by
        rw [hYdef, coefficients_chartEndomorphism_self (mem_extChartAt_target x₀),
          χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le), one_smul]
      have hJ : coefficients J.1 x₀ (s₀, c x₀) = (J.1 s₀ x₀ : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) :=
        coefficients_self J.1 s₀ x₀
      rw [Fin.sum_univ_one, hYL, hJ, ha, PiLp.single_apply, if_pos rfl, one_smul]
      exact fun h0 => hv (hL.symm.trans (DFunLike.congr_fun h0 v))

/-- At a time and a point off the closure of `V` the nearly symmetric paths whose structure there
differs from a given one are dense. -/
theorem dense_setOf_ne {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    {x₀ : SymmetricProductSpace D.Surface D.d} (hx₀ : x₀ ∉ closure A.nearDiagonal)
    (L : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) :
    Dense {J : pathsOf A | (J.1 s₀ x₀ : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) ≠ L} := by
  rw [pathsOf, A.nearlySymmetricPaths_eq]
  intro J
  by_cases hJ : (J.1 s₀ x₀ : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) = L
  · obtain ⟨F, hF0, hFc, -, hF⟩ := exists_perturbation A J hs₀ hx₀ one_pos
    refine mem_closure_of_tendsto (b := 𝓝[≠] 0) (f := F) ?_
      (hF.mono fun t ht h => ht (h.trans hJ.symm))
    exact hF0 ▸ hFc.tendsto.mono_left nhdsWithin_le_nhds
  · exact subset_closure hJ

/-- Some nearly symmetric path starts at the complex structure and ends at a structure that differs
from it at a given point off the closure of `V`. -/
theorem exists_mem_ne {x₀ : SymmetricProductSpace D.Surface D.d}
    (hx₀ : x₀ ∉ closure A.nearDiagonal) :
    ∃ J ∈ pathsOf A, J 0 = complexStructure (SymmetricProductSpace D.Surface D.d) ∧
      J 1 x₀ ≠ complexStructure (SymmetricProductSpace D.Surface D.d) x₀ := by
  rw [pathsOf, A.nearlySymmetricPaths_eq]
  obtain ⟨F, -, -, hFs, hF⟩ := exists_perturbation A
    ⟨_, ComplexStructurePath.isNearlySymmetricPathFor_smul_I A.isData.2.2.2.1 A.metric⟩
    (right_mem_Icc.2 zero_le_one) hx₀ one_pos
  obtain ⟨t, ht, hs⟩ := (hF.and (hFs.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨(F t).1, (F t).2, hs 0 (by norm_num), ht⟩

/-- The nearly symmetric paths are open among the smooth paths of almost complex structures that are
the complex structure on `V`. -/
theorem isOpen_setOf_mem :
    IsOpen {J : {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
        IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) J ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ A.nearDiagonal,
          ∀ v : Fin D.d → ℂ, J s x v = Complex.I • v} | J.1 ∈ pathsOf A} := by
  rw [pathsOf, A.nearlySymmetricPaths_eq]
  refine isOpen_iff_mem_nhds.2 fun J hJ => preimage_coe_mem_nhds_subtype.2 ?_
  have h := eventually_isNearlySymmetricPathFor A.isOpen_nearDiagonal A.diagonal_subset hJ
  rwa [show PathSpace.smoothPaths (Fin D.d → ℂ) (structureValues A.nearDiagonal) = {J | _} from
    Set.ext fun _ => mem_smoothPaths_iff] at h

/-- **Genus two.** The standard diagram of genus two of the three-sphere has two lower and two upper
circles, which meet in pairs in one point, so that the tori meet in one point `x`. There are data
with a marked point in every region for which some path of nearly symmetric structures starts at the
complex structure of the symmetric square and ends at a structure that differs from it at `x`. -/
theorem exists_genus_two :
    ∃ (D : PointedDiagram) (A : AnalyticData D) (x : D.Generator), D.genus = 2 ∧ D.k = 1 ∧ D.d = 2 ∧
      (∀ i j, (range (D.lower i) ∩ range (D.upper j)).ncard = if i = j then 1 else 0) ∧
      ∃ J ∈ pathsOf A.toNearlySymmetricData,
        J 0 = complexStructure (SymmetricProductSpace D.Surface D.d) ∧
          J 1 x.1 ≠ complexStructure (SymmetricProductSpace D.Surface D.d) x.1 := by
  obtain ⟨A⟩ := Diag.nonempty_analyticData GenusTwoSlide.diagram
  have hp : ∀ i, (range (GenusTwoSlide.diagram.lower i) ∩
      range (GenusTwoSlide.diagram.upper i)).Nonempty := fun i =>
    nonempty_of_ncard_ne_zero (by rw [GenusTwoSlide.ncard_inter, if_pos rfl]; exact one_ne_zero)
  choose p hp using hp
  refine ⟨GenusTwoSlide.diagram, A, ⟨SymmetricProductSpace.mk p, ⟨p, fun i => (hp i).1, rfl⟩,
    ⟨p, fun i => (hp i).2, rfl⟩⟩, rfl, rfl, rfl, GenusTwoSlide.ncard_inter,
    exists_mem_ne A.toNearlySymmetricData ?_⟩
  exact fun h => disjoint_left.1 A.disjoint_closure h (Or.inl ⟨p, fun i => (hp i).1, rfl⟩)

end Supplements.NearlySymmetricPaths

end
