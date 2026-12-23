/-
Open parts of an orbifold whose complement has codimension two.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CovariantDivergence
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Integral
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Recentre
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.SmoothSection
import Canon.Lemmas.WebFoams.Perturbations.SlightMap

/-!
# Parts of an orbifold with complement of codimension two

Let the complement of a part of an orbifold have codimension at least two.  The part is connected if
the orbifold is.  Sections over the part whose covariant derivative is a one-form on the orbifold
extend to the orbifold, so coclosed one-forms on a closed orbifold which are exact over the part
vanish.

## Main results

* `FurtherProofs.Orbifold.isPreconnected_of_isSlight`: connectedness.
* `FurtherProofs.Orbifold.MetricBundle.exists_gradient_eq_of_isSlight`: sections.
* `FurtherProofs.Orbifold.QuaternionBundle.eq_zero_of_isSlight`: coclosed forms.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold Filter MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {D : Set X}

/-- **Sets of codimension two do not separate** a connected orbifold. -/
theorem isPreconnected_of_isSlight [LocallyConnectedSpace H] [PreconnectedSpace X]
    (hD : IsSlight I (proj ⁻¹' D : Set (Cover I X))ᶜ) : IsPreconnected D := by
  have := ChartedSpace.locallyConnectedSpace H (Cover I X)
  have h := (isPreconnected_univ (α := X)).sdiff_of_forall_exists_nhds (Z := Dᶜ) fun x _ U hU => by
    obtain ⟨O, ⟨hO, hxO, hOc⟩, hOU⟩ := (locallyConnectedSpace_iff_hasBasis_isOpen_isConnected.1 this
      (lift x : Cover I X)).mem_iff.1 (continuous_proj.continuousAt.preimage_mem_nhds
        (by rwa [proj_lift]))
    have h1 : (proj '' O ∩ univ) \ Dᶜ = proj '' (O \ (proj ⁻¹' D)ᶜ) := by
      rw [inter_univ, ← preimage_compl, image_sdiff_preimage]
    refine ⟨proj '' O, ?_, image_subset_iff.2 hOU, ?_, ?_⟩
    · have h3 := isOpenMap_proj.image_mem_nhds (hO.mem_nhds hxO)
      rwa [proj_lift] at h3
    · rw [h1]
      exact (hD.isPreconnected_diff hO hOc.isPreconnected).image _ continuous_proj.continuousOn
    · rw [h1]
      exact (hD.dense_compl.inter_open_nonempty _ hO ⟨_, hxO⟩).image _
  rwa [← compl_eq_univ_sdiff, compl_compl] at h

/-- **Sections with a given gradient** over a part with complement of codimension two. -/
theorem MetricBundle.exists_gradient_eq_of_isSlight {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    (hD : IsSlight I (proj ⁻¹' D : Set (Cover I X))ᶜ) {b : X → PiLp 2 fun _ : Fin n => V}
    (hb : F.forms.IsSmooth b) {f : X → V} (hf : ∀ x ∈ D, F.IsDiffAt f x ∧ F.gradient f x = b x) :
    ∃ g, F.IsSmooth g ∧ F.gradient g = b ∧ EqOn g f D := by
  have hm {y : Cover I X} (hy : y ∉ (proj ⁻¹' D)ᶜ) : proj y ∈ D := not_not.1 hy
  obtain ⟨g, hg, hgf⟩ := hD.exists_gradient_eq (F := F.cover) (b := b ∘ proj) (f := f ∘ proj)
    isOpen_univ hb fun y _ hy => by
      obtain ⟨h1, h2⟩ := hf _ (hm hy)
      exact ⟨h1.cover, PiLp.ext fun i => (h1.deriv_proj i).trans
        (congrArg (fun v : PiLp 2 fun _ : Fin n => V => v i) h2)⟩
  have hgf' {y : Cover I X} (hy : proj y ∈ D) : g y = f (proj y) :=
    hgf y (mem_univ y) (not_not.2 hy)
  obtain ⟨u, hu, rfl⟩ := MetricBundle.exists_isSmooth_of_dense (F := F) hD.dense_compl
    (InstantonKnot.MetricBundle.isSmooth_iff.2 fun y => (hg y (mem_univ y)).1) fun w hw z hz => by
      have hw' : proj w ∈ D := hm hw
      rw [hgf' hw', hgf' (hz ▸ hw'), hz]
  refine ⟨u, hu, (isOpenQuotientMap_proj I X).surjective.injective_comp_right ?_, fun x hx => ?_⟩
  · show F.gradient u ∘ proj = b ∘ proj
    rw [hu.gradient_comp_proj]
    exact funext fun y => (hg y (mem_univ y)).2
  · rw [← proj_lift (I := I) x] at hx ⊢
    exact hgf' hx

/-- **Coclosed forms which are exact over a part with complement of codimension two** vanish. -/
theorem QuaternionBundle.eq_zero_of_isSlight [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [BorelSpace X] [T2Space X] [CompactSpace X] {F : QuaternionBundle T}
    {A b : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hD : IsSlight I (proj ⁻¹' D : Set (Cover I X))ᶜ)
    (hA : F.forms.IsSmooth A) (hb : F.forms.IsSmooth b) (h0 : F.covDivergence A b = 0)
    {f : X → ℍ[ℝ]} (hf : ∀ x ∈ D, F.IsSmoothAt f x) (hd : EqOn (F.covForm A f) b D) : b = 0 := by
  obtain ⟨g, hg, hgb, -⟩ := MetricBundle.exists_gradient_eq_of_isSlight
    (F := (F.recentre hA).toMetricBundle) hD hb (f := f) fun x hx => ⟨(hf x hx).isDiffAt, by
      rw [QuaternionBundle.gradient_recentre]
      exact hd hx⟩
  have h1 := (F.recentre hA).toMetricBundle.integral_inner_divergence hg hb
    (.inl (.of_compactSpace g))
  have h2 (x : X) : (F.recentre hA).divergence b x = 0 :=
    (QuaternionBundle.divergence_recentre hA b x).trans (congrFun h0 x)
  simp only [h2, inner_zero_right, integral_zero, hgb] at h1
  have h3 : ⟪SmoothSection.mk F.forms b hb, SmoothSection.mk F.forms b hb⟫ = 0 := by
    rw [SmoothSection.inner_def]
    exact neg_eq_zero.1 h1.symm
  exact congrArg DFunLike.coe (inner_self_eq_zero (𝕜 := ℝ).1 h3)

end FurtherProofs.Orbifold
