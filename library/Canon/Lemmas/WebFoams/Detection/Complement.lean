/-
Open parts of an orbifold whose complement has codimension two.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.DensePart
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CovariantDivergence
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Integral
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Recentre
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.SmoothSection
import Canon.Lemmas.WebFoams.Detection.Extension

/-!
# Parts of an orbifold whose complement has codimension two

Let the complement of a part of an orbifold have codimension two.  The part is connected if the
orbifold is, gauge transformations over the part between connections over the orbifold extend to the
orbifold, and on a closed orbifold coclosed one-forms which are exact over the part vanish.

## Main results

* `FurtherProofs.Orbifold.isPreconnected_of_isSlight`: connectedness.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_mem_gaugeGroup_of_isSlight`: gauge
  transformations.
* `FurtherProofs.Orbifold.QuaternionBundle.eq_zero_of_isSlight`: coclosed forms.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {D : Set X}

/-- Parts with slight complement are open. -/
theorem isOpen_of_isSlight (hD : IsSlight I (proj ⁻¹' D : Set (Cover I X))ᶜ) : IsOpen D :=
  (isOpenQuotientMap_proj I X).isQuotientMap.isOpen_preimage.1 (isClosed_compl_iff.1 hD.isClosed)

variable [I.Boundaryless]

private theorem dense_of_isSlight (hD : IsSlight I (proj ⁻¹' D : Set (Cover I X))ᶜ) :
    Dense (proj ⁻¹' D : Set (Cover I X)) :=
  compl_compl (proj ⁻¹' D : Set (Cover I X)) ▸ hD.dense_compl

/-- **Slight sets do not separate** a connected orbifold. -/
theorem isPreconnected_of_isSlight [LocallyConnectedSpace H] [PreconnectedSpace X]
    (hD : IsSlight I (proj ⁻¹' D : Set (Cover I X))ᶜ) : IsPreconnected D :=
  isPreconnected_of_dense (isOpen_of_isSlight hD) (dense_of_isSlight hD) fun O hO hOc => by
    simpa only [sdiff_compl] using hD.isPreconnected_diff hO hOc

namespace QuaternionBundle

variable {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {A B C : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f : X → ℍ[ℝ]}

/-- **Solutions of linear equations of first order** over a part with slight complement extend. -/
theorem exists_isSmooth_of_isSlight (hD : IsSlight I (proj ⁻¹' D : Set (Cover I X))ᶜ)
    (hA : F.forms.IsSmooth A) (hB : F.forms.IsSmooth B) (hC : F.forms.IsSmooth C)
    (hf : ∀ x ∈ D, F.IsSmoothAt f x)
    (h : ∀ i, ∀ x ∈ D, F.deriv i f x = f x * B x i - A x i * f x + C x i) :
    ∃ u, F.IsSmooth u ∧ EqOn u f D ∧
      ∀ i, ∀ x ∈ D, F.deriv i u x = u x * B x i - A x i * u x + C x i := by
  have hm {y : Cover I X} (hy : y ∉ (proj ⁻¹' D)ᶜ) : proj y ∈ D := not_not.1 hy
  obtain ⟨g, hg, hgf⟩ := hD.exists_isSmooth_of_deriv_eq (F := F.onCover) (A := A ∘ proj)
    (B := B ∘ proj) (C := C ∘ proj) (f := f ∘ proj) hA hB hC
    (fun y hy => MetricBundle.isSmoothAt_proj.1 (hf _ (hm hy)))
    fun i y hy => ((hf _ (hm hy)).isDiffAt.deriv_proj i).trans (h i _ (hm hy))
  obtain ⟨u, hu, huf⟩ := MetricBundle.exists_isSmooth_eqOn (F := F.toMetricBundle)
    (dense_of_isSlight hD) hg fun y hy => hgf (not_not.2 hy)
  refine ⟨u, hu, huf, fun i x hx => ?_⟩
  rw [MetricBundle.deriv_congr_of_eventuallyEq (huf.eventuallyEq_of_mem
    ((isOpen_of_isSlight hD).mem_nhds hx)), huf hx]
  exact h i x hx

/-- **Gauge transformations over a part with slight complement** between connections over the
orbifold extend to the orbifold. -/
theorem exists_mem_gaugeGroup_of_isSlight (hD : IsSlight I (proj ⁻¹' D : Set (Cover I X))ᶜ)
    (hA : F.IsConnection A) (hB : F.IsConnection B) (hf : ∀ x ∈ D, F.IsSmoothAt f x)
    (h1 : ∀ x ∈ D, ‖f x‖ = 1) (h : ∀ i, ∀ x ∈ D, F.deriv i f x = f x * B x i - A x i * f x) :
    ∃ u ∈ F.gaugeGroup, EqOn u f D ∧ F.gaugeTransform u A = B := by
  obtain ⟨u, hu, huf, h2⟩ := exists_isSmooth_of_isSlight hD hA.1 hB.1
    (C := 0) MetricBundle.isSmooth_zero hf (by simpa using h)
  obtain ⟨h3, h4⟩ := mem_gaugeGroup_of_dense (dense_of_isSlight hD) hA hB hu
    (fun x hx => huf hx ▸ h1 x hx) (by simpa using h2)
  exact ⟨u, h3, huf, h4⟩

/-- **Coclosed forms which are exact over a part with slight complement** vanish. -/
theorem eq_zero_of_isSlight [CompactSpace X] [T2Space X] [MeasurableSpace E] [BorelSpace E]
    (hD : IsSlight I (proj ⁻¹' D : Set (Cover I X))ᶜ) (hA : F.forms.IsSmooth A)
    (hB : F.forms.IsSmooth B) (h0 : F.covDivergence A B = 0) (hf : ∀ x ∈ D, F.IsSmoothAt f x)
    (hd : EqOn (F.covForm A f) B D) : B = 0 := by
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  obtain ⟨u, hu, -, h1⟩ := exists_isSmooth_of_isSlight hD hA hA hB hf fun i x hx => by
    have h1 : F.deriv i f x + ⁅A x i, f x⁆ = B x i :=
      congrArg (fun v : PiLp 2 fun _ : Fin n => ℍ[ℝ] => v i) (hd hx)
    rw [← h1, Ring.lie_def]
    abel
  -- the form is the derivative of a smooth section
  have h2 : (F.recentre hA).gradient u = B := by
    refine (isOpenQuotientMap_proj I X).surjective.injective_comp_right
      (InstantonKnot.MetricBundle.IsSmooth.eq_of_dense
        (MetricBundle.isSmooth_gradient (F := (F.recentre hA).toMetricBundle) hu) hB
          (dense_of_isSlight hD) fun y hy => PiLp.ext fun i => ?_)
    have h3 : (F.recentre hA).gradient u (proj y) i = F.deriv i u (proj y) +
      ⁅A (proj y) i, u (proj y)⁆ := deriv_recentre hA i u (proj y)
    refine h3.trans ?_
    rw [h1 i _ hy, Ring.lie_def]
    show _ = B (proj y) i
    abel
  have h3 : (F.recentre hA).divergence B = 0 := funext fun x =>
    (divergence_recentre hA B x).trans (congrFun h0 x)
  have h4 := MetricBundle.integral_inner_divergence (F.recentre hA).toMetricBundle hu hB
    (.inl (.of_compactSpace u))
  rw [h2, h3] at h4
  have h5 : ⟪SmoothSection.mk F.forms B hB, SmoothSection.mk F.forms B hB⟫ = 0 := by
    rw [SmoothSection.inner_def]
    simpa using h4.symm
  exact congrArg (fun b : SmoothSection F.forms => (b : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]))
    (inner_self_eq_zero (𝕜 := ℝ).1 h5)

end QuaternionBundle

end FurtherProofs.Orbifold
