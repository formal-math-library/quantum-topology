/-
Orientation behaviour of the inversion in the unit sphere, and orientations of the model space
pulled back along ball charts.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.Orientation.Neg
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Orientation and the inversion in the unit sphere

* `Manifold.Orientation.PreservesAt.neg`: reversing both orientations keeps a map orientation
  preserving at a point.
* `Manifold.Orientation.preservesAt_neg_inversion`: the inversion in the unit sphere of a
  finite-dimensional inner product space reverses orientation at every point but the centre.
* `Manifold.Orientation.PreservesAt.comp_inversion`: composing with the inversion turns a map
  that preserves orientation into one that reverses it.
* `Manifold.Orientation.PreservesAt.not_eventuallyEq_comp_inversion`: two maps preserving
  orientation are not related by the inversion.
* `Manifold.Orientation.exists_ofModel_preserves`: a local diffeomorphism from the model vector
  space into an oriented manifold preserves orientation for one of the two orientations of the
  vector space.
* `Manifold.Orientation.reverses_of_eq_comp_inversion`: if two ball charts are matched by the
  inversion and one preserves orientation, then the other reverses it.
* `Manifold.Orientation.not_forall_eq_comp_inversion`,
  `Manifold.Orientation.not_forall_eq_of_reverses`:
  sign rules for two charts followed by orientation preserving maps into a third manifold.
-/

open scoped Manifold ContDiff Topology
open Module

noncomputable section

namespace Manifold

section Neg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- Reversing both orientations does not change whether a map preserves orientation at a
point. -/
theorem Orientation.PreservesAt.neg {o : Orientation I M} {o' : Orientation I' M'} {f : M → M'}
    {x : M} (h : o.PreservesAt o' f x) : (-o).PreservesAt (-o') f x :=
  Orientation.preservesAt_neg_neg_iff.2 h

/-- A map reverses orientation at a point, from the reversed source orientation, exactly when
it preserves the given orientations. -/
theorem Orientation.preservesAt_neg_left_iff {o : Orientation I M} {o' : Orientation I' M'}
    {f : M → M'} {x : M} : (-o).PreservesAt o' f x ↔ o.PreservesAt (-o') f x := by
  rw [← Orientation.preservesAt_neg_neg_iff (o := o), Orientation.neg_neg]

/-- The reversed constant orientation of the model space is the constant orientation given by
the reversed orientation of the model vector space. -/
theorem Orientation.neg_ofModel (oE : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    -(Orientation.ofModel I oE) = Orientation.ofModel I (-oE) :=
  Orientation.ext fun _ => rfl

end Neg

section Inversion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The reflection in the hyperplane orthogonal to a non-zero vector, rescaled by a positive
factor, reverses every orientation. -/
theorem Orientation.map_smul_reflection_eq_neg {x : E} (hx : x ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (hc' : 0 < c) (w : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    _root_.Orientation.map (Fin (finrank ℝ E))
      ((LinearEquiv.smulOfNeZero ℝ E c hc).trans
        ((ℝ ∙ x)ᗮ.reflection).toLinearEquiv) w = -w := by
  rw [_root_.Orientation.map_eq_neg_iff_det_neg _ _ (by simp)]
  have h1 : (((LinearEquiv.smulOfNeZero ℝ E c hc).trans
      ((ℝ ∙ x)ᗮ.reflection).toLinearEquiv : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) =
      c • ((ℝ ∙ x)ᗮ.reflection).toLinearMap := by
    ext v
    simp
  rw [h1, LinearMap.det_smul, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton hx]
  have : 0 < c ^ finrank ℝ E := pow_pos hc' _
  linarith

/-- The inversion in the unit sphere reverses orientation at every point other than the
centre: its differential is a positive multiple of a reflection in a hyperplane. -/
theorem Orientation.preservesAt_neg_inversion (oE : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    {x : E} (hx : x ≠ 0) :
    (Orientation.ofModel 𝓘(ℝ, E) oE).PreservesAt (-(Orientation.ofModel 𝓘(ℝ, E) oE))
      (EuclideanGeometry.inversion (0 : E) 1) x := by
  have hd := EuclideanGeometry.hasFDerivAt_inversion (c := (0 : E)) (R := 1) hx
  have hc : (0 : ℝ) < (1 / dist x 0) ^ 2 := by
    have : 0 < dist x 0 := dist_pos.2 hx
    positivity
  have hx' : x - 0 ≠ 0 := by simpa using hx
  refine ⟨(LinearEquiv.smulOfNeZero ℝ E ((1 / dist x 0) ^ 2) hc.ne').trans
    ((ℝ ∙ (x - 0))ᗮ.reflection).toLinearEquiv, fun v => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv, hd.fderiv]
    have key : ∀ u : E, ((LinearEquiv.smulOfNeZero ℝ E ((1 / dist x 0) ^ 2) hc.ne').trans
        ((ℝ ∙ (x - 0))ᗮ.reflection).toLinearEquiv) u =
        ((1 / dist x 0) ^ 2 • ((ℝ ∙ (x - 0))ᗮ.reflection : E →L[ℝ] E)) u := by
      intro u
      simp
    exact key v
  · refine (Orientation.reindex_finCongr_self _ _).trans ?_
    exact Orientation.map_smul_reflection_eq_neg hx' hc.ne' hc oE

omit [FiniteDimensional ℝ E] in
/-- The inversion in the unit sphere is differentiable away from the centre. -/
theorem mdifferentiableAt_inversion {x : E} (hx : x ≠ 0) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (EuclideanGeometry.inversion (0 : E) 1) x :=
  (EuclideanGeometry.hasFDerivAt_inversion (c := (0 : E)) (R := 1)
    hx).differentiableAt.mdifferentiableAt

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- If `g` preserves orientation at the image of `x ≠ 0` under the inversion in the unit sphere,
then `g` composed with the inversion reverses orientation at `x`. -/
theorem Orientation.PreservesAt.comp_inversion {oE : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {o : Orientation I M} {g : E → M} {x : E} (hx : x ≠ 0)
    (hg : (Orientation.ofModel 𝓘(ℝ, E) oE).PreservesAt o g (EuclideanGeometry.inversion 0 1 x))
    (hgd : MDifferentiableAt 𝓘(ℝ, E) I g (EuclideanGeometry.inversion 0 1 x)) :
    (Orientation.ofModel 𝓘(ℝ, E) oE).PreservesAt (-o)
      (g ∘ EuclideanGeometry.inversion (0 : E) 1) x :=
  Orientation.PreservesAt.comp hg.neg (Orientation.preservesAt_neg_inversion oE hx) hgd
    (mdifferentiableAt_inversion hx)

/-- A map that preserves orientation at `x ≠ 0` does not agree near `x` with the composite of
the inversion in the unit sphere and a map preserving orientation at the image of `x`. -/
theorem Orientation.PreservesAt.not_eventuallyEq_comp_inversion
    {oE : _root_.Orientation ℝ E (Fin (finrank ℝ E))} {o : Orientation I M} {f g : E → M} {x : E}
    (hx : x ≠ 0) (hf : (Orientation.ofModel 𝓘(ℝ, E) oE).PreservesAt o f x)
    (hg : (Orientation.ofModel 𝓘(ℝ, E) oE).PreservesAt o g (EuclideanGeometry.inversion 0 1 x))
    (hgd : MDifferentiableAt 𝓘(ℝ, E) I g (EuclideanGeometry.inversion 0 1 x)) :
    ¬ f =ᶠ[𝓝 x] g ∘ EuclideanGeometry.inversion (0 : E) 1 := fun h =>
  hf.not_neg ((hg.comp_inversion hx hgd).congr_of_eventuallyEq h.symm)

/-- A local diffeomorphism from the model vector space into an oriented manifold preserves
orientation for a suitable orientation of the vector space, because the vector space is
connected. -/
theorem Orientation.exists_ofModel_preserves {f : E → M} {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (hf : IsLocalDiffeomorph 𝓘(ℝ, E) I n f) (o : Orientation I M) :
    ∃ oE : _root_.Orientation ℝ E (Fin (finrank ℝ E)),
      (Orientation.ofModel 𝓘(ℝ, E) oE).Preserves o f := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have hbij : ∀ x, Function.Bijective (mfderiv 𝓘(ℝ, E) I f x) := fun x =>
    ((hf x).mfderivToContinuousLinearEquiv hn0).bijective
  have hsmooth : ContMDiffOn 𝓘(ℝ, E) I 1 f Set.univ := (hf.contMDiff.of_le hn).contMDiffOn
  have key : ∀ w : _root_.Orientation ℝ E (Fin (finrank ℝ E)),
      (Orientation.ofModel 𝓘(ℝ, E) w).PreservesAt o f 0 →
        (Orientation.ofModel 𝓘(ℝ, E) w).Preserves o f := fun w h x =>
    Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ isPreconnected_univ
      hsmooth (fun y _ => hbij y) (Set.mem_univ 0) h (Set.mem_univ x)
  let w₀ : _root_.Orientation ℝ E (Fin (finrank ℝ E)) := (finBasis ℝ E).orientation
  rcases Orientation.preservesAt_or_neg (Orientation.ofModel 𝓘(ℝ, E) w₀) o (hbij 0) with h | h
  · exact ⟨w₀, key w₀ h⟩
  · refine ⟨-w₀, key (-w₀) ?_⟩
    rw [← Orientation.neg_ofModel]
    exact Orientation.preservesAt_neg_left_iff.2 h

/-- Two ball charts matched by the inversion in the unit sphere have opposite orientation
behaviour: if `i₁ x = i₂ (x / ‖x‖²)` for `x ≠ 0`, the map `i₁` preserves orientation and `i₂` is
a local diffeomorphism, then `i₂` reverses orientation. -/
theorem Orientation.reverses_of_eq_comp_inversion [Nontrivial E] {i₁ i₂ : E → M}
    {n : WithTop ℕ∞} (hn : 1 ≤ n) (h₁ : IsLocalDiffeomorph 𝓘(ℝ, E) I n i₁)
    (h₂ : IsLocalDiffeomorph 𝓘(ℝ, E) I n i₂)
    (h : ∀ x : E, x ≠ 0 → i₁ x = i₂ (EuclideanGeometry.inversion 0 1 x))
    {oE : _root_.Orientation ℝ E (Fin (finrank ℝ E))} {o : Orientation I M}
    (ho : (Orientation.ofModel 𝓘(ℝ, E) oE).Preserves o i₁) :
    (Orientation.ofModel 𝓘(ℝ, E) oE).Reverses o i₂ := by
  have hne : ∀ y : E, y ≠ 0 → (Orientation.ofModel 𝓘(ℝ, E) oE).PreservesAt (-o) i₂ y := by
    intro y hy
    have hy' : EuclideanGeometry.inversion (0 : E) 1 y ≠ 0 := by
      simpa [EuclideanGeometry.inversion_eq_center'] using hy
    have h3 : (Orientation.ofModel 𝓘(ℝ, E) oE).PreservesAt (-o)
        (i₁ ∘ EuclideanGeometry.inversion (0 : E) 1) y :=
      Orientation.PreservesAt.comp_inversion hy (ho _)
        (((h₁ _).contMDiffAt.of_le hn).mdifferentiableAt one_ne_zero)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
    have hz' : EuclideanGeometry.inversion (0 : E) 1 z ≠ 0 := by
      simpa [EuclideanGeometry.inversion_eq_center'] using hz
    simp only [Function.comp_apply]
    rw [h _ hz', EuclideanGeometry.inversion_inversion _ one_ne_zero]
  intro y
  by_cases hy : y = 0
  · subst hy
    refine Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt hn (h₂ 0) ?_
    have hd : Dense ({0}ᶜ : Set E) := dense_compl_singleton 0
    exact closure_mono (fun z hz => hne z hz) (hd 0)
  · exact hne y hy

end Inversion

section Gluing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I 1 P]

omit [FiniteDimensional ℝ E] in
/-- A chart followed by a map which is a local diffeomorphism and preserves orientation away
from the centre of the chart: the composite preserves orientation away from the origin. -/
theorem Orientation.preservesAt_comp_chart {n : WithTop ℕ∞} (hn : 1 ≤ n) {i : E → M} {j : M → P}
    (hi : IsLocalDiffeomorph 𝓘(ℝ, E) I n i) (hinj : Function.Injective i)
    (hj : IsLocalDiffeomorphOn I I n j {i 0}ᶜ)
    {oE : _root_.Orientation ℝ E (Fin (finrank ℝ E))} {oM : Orientation I M}
    {oP : Orientation I P} (hio : (Orientation.ofModel 𝓘(ℝ, E) oE).Preserves oM i)
    (hjo : ∀ x, x ≠ i 0 → oM.PreservesAt oP j x) {x : E} (hx : x ≠ 0) :
    (Orientation.ofModel 𝓘(ℝ, E) oE).PreservesAt oP (j ∘ i) x ∧
      MDifferentiableAt 𝓘(ℝ, E) I (j ∘ i) x := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have hne : i x ≠ i 0 := fun h => hx (hinj h)
  have hjd : MDifferentiableAt I I j (i x) := (hj ⟨i x, hne⟩).mdifferentiableAt hn0
  have hid : MDifferentiableAt 𝓘(ℝ, E) I i x := (hi x).mdifferentiableAt hn0
  exact ⟨Orientation.PreservesAt.comp (hjo (i x) hne) (hio x) hjd hid, hjd.comp x hid⟩

/-- Sign rule for gluing by the inversion: two charts that both preserve orientation, followed
by maps that both preserve orientation away from the centres, cannot be matched by the inversion
in the unit sphere. -/
theorem Orientation.not_forall_eq_comp_inversion [Nontrivial E] {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {i₁ : E → M} {i₂ : E → N} {j₁ : M → P} {j₂ : N → P}
    (h₁ : IsLocalDiffeomorph 𝓘(ℝ, E) I n i₁) (hinj₁ : Function.Injective i₁)
    (h₂ : IsLocalDiffeomorph 𝓘(ℝ, E) I n i₂) (hinj₂ : Function.Injective i₂)
    (hj₁ : IsLocalDiffeomorphOn I I n j₁ {i₁ 0}ᶜ) (hj₂ : IsLocalDiffeomorphOn I I n j₂ {i₂ 0}ᶜ)
    {oE : _root_.Orientation ℝ E (Fin (finrank ℝ E))} {oM : Orientation I M}
    {oN : Orientation I N} {oP : Orientation I P}
    (ho₁ : (Orientation.ofModel 𝓘(ℝ, E) oE).Preserves oM i₁)
    (ho₂ : (Orientation.ofModel 𝓘(ℝ, E) oE).Preserves oN i₂)
    (hjo₁ : ∀ x, x ≠ i₁ 0 → oM.PreservesAt oP j₁ x)
    (hjo₂ : ∀ y, y ≠ i₂ 0 → oN.PreservesAt oP j₂ y) :
    ¬ ∀ x : E, x ≠ 0 → j₁ (i₁ x) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 x)) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hx' : EuclideanGeometry.inversion (0 : E) 1 x ≠ 0 := by
    simpa [EuclideanGeometry.inversion_eq_center'] using hx
  have hf := Orientation.preservesAt_comp_chart hn h₁ hinj₁ hj₁ ho₁ hjo₁ hx
  have hg := Orientation.preservesAt_comp_chart hn h₂ hinj₂ hj₂ ho₂ hjo₂ hx'
  refine hf.1.not_eventuallyEq_comp_inversion hx hg.1 hg.2 ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hx] with z hz
  exact h z hz

omit [FiniteDimensional ℝ E] in
/-- Sign rule for gluing by the identity: if the first chart preserves and the second reverses
orientation, and both are followed by maps preserving orientation away from the centres, the
two composites cannot agree away from the origin. -/
theorem Orientation.not_forall_eq_of_reverses [Nontrivial E] {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {i₁ : E → M} {i₂ : E → N} {j₁ : M → P} {j₂ : N → P}
    (h₁ : IsLocalDiffeomorph 𝓘(ℝ, E) I n i₁) (hinj₁ : Function.Injective i₁)
    (h₂ : IsLocalDiffeomorph 𝓘(ℝ, E) I n i₂) (hinj₂ : Function.Injective i₂)
    (hj₁ : IsLocalDiffeomorphOn I I n j₁ {i₁ 0}ᶜ) (hj₂ : IsLocalDiffeomorphOn I I n j₂ {i₂ 0}ᶜ)
    {oE : _root_.Orientation ℝ E (Fin (finrank ℝ E))} {oM : Orientation I M}
    {oN : Orientation I N} {oP : Orientation I P}
    (ho₁ : (Orientation.ofModel 𝓘(ℝ, E) oE).Preserves oM i₁)
    (ho₂ : (Orientation.ofModel 𝓘(ℝ, E) oE).Reverses oN i₂)
    (hjo₁ : ∀ x, x ≠ i₁ 0 → oM.PreservesAt oP j₁ x)
    (hjo₂ : ∀ y, y ≠ i₂ 0 → oN.PreservesAt oP j₂ y) :
    ¬ ∀ x : E, x ≠ 0 → j₁ (i₁ x) = j₂ (i₂ x) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hf := Orientation.preservesAt_comp_chart hn h₁ hinj₁ hj₁ ho₁ hjo₁ hx
  have hg := Orientation.preservesAt_comp_chart (oM := -oN) (oP := -oP) hn h₂ hinj₂ hj₂ ho₂
    (fun y hy => (hjo₂ y hy).neg) hx
  refine hf.1.not_neg (hg.1.congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_compl_singleton.mem_nhds hx] with z hz
  exact (h z hz).symm

end Gluing

end Manifold
