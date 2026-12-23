/-
Almost every pushoff in a tube is transverse to a given map.
-/
import Canon.Lemmas.Manifold.TubeIntersection.Count
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Generic pushoffs

Let `G : B × EA → N` be a local diffeomorphism.  The parameters `v` for which a map misses
transversality with the pushoff `G (·, v)` over compact sets are, sheet by sheet, critical values
of the fibre coordinate, hence a null set; so are those for which the pushoff meets the image of
a null set.

## Main results

* `Manifold.measure_setOf_singular_pushoff_eq_zero`: the null set in one parametrisation.
* `Manifold.exists_null_forall_transverse`: transversality outside a null set.
-/

open Set Filter Module Metric Function MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]

omit [FiniteDimensional ℝ EA] in
/-- The inverse of a chart of a manifold without boundary has bijective differentials. -/
theorem bijective_mfderiv_extChartAt_symm [IA.Boundaryless] (a : A) {x : EA}
    (hx : x ∈ (extChartAt IA a).target) :
    Bijective (mfderiv 𝓘(ℝ, EA) IA (extChartAt IA a).symm x) := by
  have h := (isInvertible_mfderivWithin_extChartAt_symm (I := IA) hx).bijective
  rwa [IA.range_eq_univ, mfderivWithin_univ] at h

omit [FiniteDimensional ℝ EA] [IsManifold IA ∞ A] [FiniteDimensional ℝ EB] [IsManifold IB ∞ B]
  [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] in
/-- Transversality at a pair does not depend on a parametrisation of the first manifold. -/
theorem surjective_sumDeriv_comp_iff {f : A → N} {g : B → N} {ψ : EA → A} {x : EA} {b : B}
    (hf : MDifferentiableAt IA IN f (ψ x)) (hψ : MDifferentiableAt 𝓘(ℝ, EA) IA ψ x)
    (hψb : Bijective (mfderiv 𝓘(ℝ, EA) IA ψ x)) :
    Surjective (sumDeriv 𝓘(ℝ, EA) IB IN (fun z => f (ψ z)) g x b) ↔
      Surjective (sumDeriv IA IB IN f g (ψ x) b) := by
  have h : ∀ u w, sumDeriv 𝓘(ℝ, EA) IB IN (fun z => f (ψ z)) g x b (u, w) =
      sumDeriv IA IB IN f g (ψ x) b (mfderiv 𝓘(ℝ, EA) IA ψ x u, w) := fun u w => by
    refine (sumDeriv_apply _ _ _ _ _ _).trans (Eq.trans ?_ (sumDeriv_apply _ _ _ _ _ _).symm)
    exact congrArg (fun z : EN => z + (show EN from mfderiv IB IN g b w))
      (DFunLike.congr_fun (mfderiv_comp x hf hψ) u)
  refine ⟨fun hs w => ?_, fun hs w => ?_⟩
  · obtain ⟨⟨u, w'⟩, hu⟩ := hs w
    exact ⟨_, (h u w').symm.trans hu⟩
  · obtain ⟨⟨u, w'⟩, hu⟩ := hs w
    obtain ⟨u', hu'⟩ := hψb.2 u
    exact ⟨(u', w'), (h u' w').trans (by rw [hu']; exact hu)⟩

/-- The differentials at a pair of a sheet span as soon as the Jacobian determinant of the fibre
coordinate is not zero. -/
theorem surjective_sumDeriv_of_det_ne_zero (oB : Orientation IB B) (oN : Orientation IN N)
    {G : B × EA → N} (hG : IsLocalDiffeomorph (IB.prod 𝓘(ℝ, EA)) IN ∞ G) {g : EA → N}
    {t : N → B × EA} {x : EA} {b : B} {v : EA} (htx : t (g x) = (b, v))
    (hGt : (fun y => G (t y)) =ᶠ[𝓝 (g x)] id)
    (ht : MDifferentiableAt IN (IB.prod 𝓘(ℝ, EA)) t (g x))
    (hg : MDifferentiableAt 𝓘(ℝ, EA) IN g x)
    (hdet : (fderiv ℝ (fun z => (t (g z)).2) x).det ≠ 0) :
    Surjective (sumDeriv 𝓘(ℝ, EA) IB IN g (fun b => G (b, v)) x b) := by
  let oE : Orientation 𝓘(ℝ, EA) EA := Orientation.ofModel _ (finBasis ℝ EA).orientation
  refine (surjective_sumDeriv_iff_intersectionSign_ne_zero oE oB oN
    (g := fun b => G (b, v)) (finrank_add_finrank_of_tube hG b) ?_).2 ?_
  · exact (hGt.eq_of_nhds).symm.trans (congrArg G htx)
  rw [show x = id x from rfl, intersectionSign_pushoff_eq (f := g) (ψ := id) (s := t) htx hGt
    (hG.mdifferentiable (by simp) _) (hG.bijective_mfderiv _) ht hg mdifferentiableAt_id
    (by rw [mfderiv_id]; exact Function.bijective_id)]
  refine mul_ne_zero (pushoffSign_ne_zero _) ?_
  rcases (show (fderiv ℝ (fun z => (t (g (id z))).2) x).det ≠ 0 from hdet).lt_or_gt with h | h
  · rw [sign_neg h]; decide
  · rw [sign_pos h]; decide

variable [MeasurableSpace EA] [BorelSpace EA] (μ : Measure EA) [μ.IsAddHaarMeasure]

/-- **Bad parameters in one parametrisation**: the parameters of the closed ball for which the
pushoff, over a compact set, meets `g` at a point of a null set or not transversally form a null
set. -/
theorem measure_setOf_singular_pushoff_eq_zero (oB : Orientation IB B) (oN : Orientation IN N)
    {G : B × EA → N} (hG : IsLocalDiffeomorph (IB.prod 𝓘(ℝ, EA)) IN ∞ G) {V : Set EA}
    (hV : IsOpen V) {g : EA → N} (hg : ContMDiffOn 𝓘(ℝ, EA) IN ∞ g V) {Z : Set EA} (hZ : μ Z = 0)
    {LB : Set B} (hLB : IsCompact LB) (δ : ℝ) :
    μ {v | ‖v‖ ≤ δ ∧ ∃ x ∈ V, ∃ b ∈ LB, g x = G (b, v) ∧
      (x ∈ Z ∨ ¬ Surjective (sumDeriv 𝓘(ℝ, EA) IB IN g (fun b => G (b, v)) x b))} = 0 := by
  let W : B × EA → PartialDiffeomorph IN (IB.prod 𝓘(ℝ, EA)) N (B × EA) ∞ := fun q =>
    (hG q).localInverse
  obtain ⟨P, -, hP⟩ := (hLB.prod (isCompact_closedBall (0 : EA) δ)).elim_nhds_subcover
    (fun q => (W q).target) fun q _ => (W q).open_target.mem_nhds (hG q).localInverse_mem_target
  let F : B × EA → EA → EA := fun q x => (W q (g x)).2
  let S : B × EA → Set EA := fun q => V ∩ g ⁻¹' (W q).source
  have hS : ∀ q, IsOpen (S q) := fun q => hg.continuousOn.isOpen_inter_preimage hV (W q).open_source
  have hF : ∀ q, ContDiffOn ℝ ∞ (F q) (S q) := fun q => contMDiffOn_iff_contDiffOn.1
    (contMDiff_snd.comp_contMDiffOn (((W q).contMDiffOn).comp (hg.mono inter_subset_left)
      fun x hx => hx.2))
  refine measure_mono_null (t := ⋃ q ∈ P, F q '' (S q ∩ Z) ∪
    F q '' {x ∈ S q | (fderiv ℝ (F q) x).det = 0}) ?_
    ((measure_biUnion_null_iff P.countable_toSet).2 fun q _ => measure_union_null ?_ ?_)
  · rintro v ⟨hv, x, hxV, b, hb, hab, hbad⟩
    obtain ⟨q, hq, hqv⟩ := mem_iUnion₂.1
      (hP (show (b, v) ∈ LB ×ˢ closedBall 0 δ from ⟨hb, mem_closedBall_zero_iff.2 hv⟩))
    have hsrc : g x ∈ (W q).source := by
      have h := (W q).map_target hqv
      have e : (W q).toPartialEquiv.symm (b, v) = G (b, v) :=
        (((hG q).choose_spec.2) hqv).symm
      rw [hab, ← e]
      exact h
    have htx : W q (g x) = (b, v) := hab ▸ (hG q).localInverse_left_inv hqv
    refine mem_iUnion₂.2 ⟨q, hq, ?_⟩
    have hFx : F q x = v := congrArg Prod.snd htx
    rcases hbad with hxZ | hns
    · exact Or.inl ⟨x, ⟨⟨hxV, hsrc⟩, hxZ⟩, hFx⟩
    · refine Or.inr ⟨x, ⟨⟨hxV, hsrc⟩, ?_⟩, hFx⟩
      by_contra hdet
      exact hns (surjective_sumDeriv_of_det_ne_zero oB oN hG htx
        (Filter.eventuallyEq_of_mem ((W q).open_source.mem_nhds hsrc)
          fun z hz => (hG q).localInverse_right_inv hz)
        ((W q).mdifferentiableAt (by simp) hsrc)
        ((hg.contMDiffAt (hV.mem_nhds hxV)).mdifferentiableAt (by simp)) hdet)
  · exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
      ((hF q).differentiableOn (by simp) |>.mono inter_subset_left)
      (measure_mono_null inter_subset_right hZ)
  · exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (fun x hx =>
      (((hF q).contDiffAt ((hS q).mem_nhds hx.1)).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt) fun x hx => hx.2

/-- **Generic pushoffs are transverse**: outside a null set every parameter of the closed ball,
with pairs in given compact sets only, gives a pushoff transverse to `f`. -/
theorem exists_null_forall_transverse [IA.Boundaryless] (oB : Orientation IB B)
    (oN : Orientation IN N) {G : B × EA → N}
    (hG : IsLocalDiffeomorph (IB.prod 𝓘(ℝ, EA)) IN ∞ G) {f : A → N} (hf : ContMDiff IA IN ∞ f)
    {LA : Set A} {LB : Set B} (hLA : IsCompact LA) (hLB : IsCompact LB) (δ : ℝ) :
    ∃ Z : Set EA, μ Z = 0 ∧ ∀ v, ‖v‖ ≤ δ → v ∉ Z →
      (∀ a b, f a = G (b, v) → a ∈ LA ∧ b ∈ LB) → Transverse IA IB IN f fun b => G (b, v) := by
  obtain ⟨t, -, ht⟩ := hLA.elim_nhds_subcover (fun a => (extChartAt IA a).source)
    fun a _ => extChartAt_source_mem_nhds a
  have hg : ∀ a, ContMDiffOn 𝓘(ℝ, EA) IN ∞ (fun z => f ((extChartAt IA a).symm z))
      (extChartAt IA a).target := fun a => hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm a)
  refine ⟨⋃ a ∈ t, {v | ‖v‖ ≤ δ ∧ ∃ x ∈ (extChartAt IA a).target, ∃ b ∈ LB,
      f ((extChartAt IA a).symm x) = G (b, v) ∧ (x ∈ (∅ : Set EA) ∨ ¬ Surjective
        (sumDeriv 𝓘(ℝ, EA) IB IN (fun z => f ((extChartAt IA a).symm z))
          (fun b => G (b, v)) x b))},
    (measure_biUnion_null_iff t.countable_toSet).2 fun a _ =>
      measure_setOf_singular_pushoff_eq_zero μ oB oN hG (isOpen_extChartAt_target a) (hg a)
        (measure_empty) hLB δ, fun v hv hvZ hL a b hab => ?_⟩
  obtain ⟨a₀, ha₀, ha⟩ := mem_iUnion₂.1 (ht (hL a b hab).1)
  by_contra hns
  set x := extChartAt IA a₀ a
  have hx : x ∈ (extChartAt IA a₀).target := (extChartAt IA a₀).map_source ha
  have hxa : (extChartAt IA a₀).symm x = a := (extChartAt IA a₀).left_inv ha
  refine hvZ (mem_iUnion₂.2 ⟨a₀, ha₀, hv, x, hx, b, (hL a b hab).2, by rw [hxa]; exact hab,
    Or.inr fun hs => hns ?_⟩)
  rw [← hxa]
  exact (surjective_sumDeriv_comp_iff (hf.mdifferentiableAt (by simp))
    (((contMDiffOn_extChartAt_symm a₀).contMDiffAt
      ((isOpen_extChartAt_target a₀).mem_nhds hx)).mdifferentiableAt (n := ∞) (by simp))
    (bijective_mfderiv_extChartAt_symm a₀ hx)).1 hs

end Manifold
