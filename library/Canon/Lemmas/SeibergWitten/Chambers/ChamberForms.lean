/-
The positive chamber through any closed two-form that induces the orientation.
-/
import Canon.Lemmas.SeibergWitten.Chambers.Wall

/-!
# The positive chamber and the forms that induce the orientation

On a closed three-manifold with first Betti number one the positive chamber is the component of the
space of restricted perturbations which contains `η₀ + μ`, for any point `η₀` of the wall and any
closed two-form `μ` that induces the orientation of the second cohomology.

## Main results

* `SeibergWitten.Chambers.chamber_one_eq_positiveChamber`: the chamber depends on the orientation
  alone.
* `SeibergWitten.isChamberInvariant_iff_forall_sameComponent`: the invariant in these terms.
-/

universe u

open Set AlgebraicTopology Manifold Manifold.FrameHodge Module
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}

/-- **The positive chamber depends on the orientation alone**: it is the component which contains
`η₀ + μ`, for every point `η₀` of the wall and every closed two-form `μ` whose class is Poincaré
dual to a positive multiple of `t`. -/
theorem Chambers.chamber_one_eq_positiveChamber {e : Fin 3 → (x : M) → TangentSpace I x}
    {u : (x : M) → TangentSpace I x} {k : ℕ}
    {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    (hb : bettiNumber 1 M = 1) (ht : ¬ IsOfFinAddOrder t) (o : Manifold.Orientation I M)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {μ η₀ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {r : ℝ} (hr : 0 < r)
    (hμ : μ ∈ closedTwoForms he k) (hd : IsPeriodDual I o μ r t) (hη₀ : η₀ ∈ closedTwoForms he k)
    (hw : η₀ ∉ restrictedPerturbations he u k) :
    chamber he u k μ η₀ 1 = IsChamberInvariant.positiveChamber o he u k t := by
  obtain ⟨L⟩ := nonempty_chamberLine he hb ht
  have hα : (0 : ℝ) < L.cls t := by exact_mod_cast L.cls_pos
  have h0 : wallCoord he u η₀ L.form = 0 :=
    not_not.1 ((not_congr (mem_restrictedPerturbations_iff hu hu0 L hη₀)).1 hw)
  have hval : wallCoord he u (η₀ + μ) L.form = -(r * L.cls t) := by
    have h1 := wallCoord_combination hu hu0 L hη₀ hη₀ hμ (a := 1) (b := 0) (c := 1) (by ring)
    rw [one_smul, zero_smul, add_zero, one_smul, h0,
      integral_form_mul_of_isPeriodDual L o ho hμ hd] at h1
    linarith [h1]
  have hημ : η₀ + μ ∈ closedTwoForms he k := by
    simpa using smul_add_smul_mem_closedTwoForms 1 1 hη₀ hμ
  have hres : η₀ + μ ∈ restrictedPerturbations he u k := by
    rw [mem_restrictedPerturbations_iff hu hu0 L hημ, hval]
    exact neg_ne_zero.2 (mul_pos hr hα).ne'
  ext η
  constructor
  · exact fun hη => ⟨μ, η₀, r, hr, hμ, hd, hη⟩
  · intro hη
    obtain ⟨hη, hneg⟩ := (mem_positiveChamber_iff hu hu0 L o ho).1 hη
    refine ⟨hη₀, hw, hres, (mem_restrictedPerturbations_iff hu hu0 L hη).2 hneg.ne,
      iff_of_true ((sameComponent_iff hu hu0 L _ _).2 ⟨hημ, hη, ?_⟩) rfl⟩
    rw [hval]
    exact mul_pos_of_neg_of_neg (neg_neg_iff_pos.2 (mul_pos hr hα)) hneg

/-- **The Seiberg–Witten invariant of a chamber.**  On a closed connected oriented three-manifold
the integer `n` is the invariant of the spin-c structure `ε` for the orientation of the second
cohomology given by `t` if and only if the first Betti number is one, `t` has infinite order and
`n` is the count of monopoles for some metric and some suitable perturbation `η` which lies, for
every closed two-form `μ` that induces the orientation and every point `η₀` of the wall, in the
component of the space of restricted perturbations which contains `η₀ + μ`. -/
theorem isChamberInvariant_iff_forall_sameComponent {o : Manifold.Orientation I M}
    {ε : SmoothEulerStructure I M} {n : ℤ} :
    IsChamberInvariant o ε t n ↔ bettiNumber 1 M = 1 ∧ ¬ IsOfFinAddOrder t ∧
      ∃ (g : Bundle.ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3))
          (fun x : M => TangentSpace I x))
        (e : Fin 3 → (x : M) → TangentSpace I x)
        (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
        (u : (x : M) → TangentSpace I x) (hu : SmoothEulerStructure.IsRelativeVectorField I u)
        (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
        (∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) ∧
        (∀ x, ((he.toBasisAt (mem_univ x)).reindex
          (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
        ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
          (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧
        SmoothEulerStructure.mk u hu = ε ∧
        (∀ k, ∀ μ ∈ closedTwoForms he k, ∀ r > 0, IsPeriodDual I o μ r t →
          ∀ η₀ ∈ closedTwoForms he k, η₀ ∉ restrictedPerturbations he u k →
            chamber.SameComponent he u k (η₀ + μ) η) ∧
        (∀ k, IsSuitable he u k η) ∧ IsMonopoleCount he u η n := by
  constructor
  · rintro ⟨-, ⟨hb, ht⟩, η, g, e, he, u, hu, hg, ho, hus, hε, hη, hs, hn⟩
    refine ⟨hb, ht, g, e, he, u, hu, η, hg, ho, hus, hε, fun k μ hμ r hr hd η₀ hη₀ hw => ?_, hs, hn⟩
    have h := hη k
    rw [← Chambers.chamber_one_eq_positiveChamber hus hu.2.1 hb ht o ho hr hμ hd hη₀ hw] at h
    exact h.2.2.2.2.2 rfl
  · rintro ⟨hb, ht, g, e, he, u, hu, η, hg, ho, hus, hε, hη, hs, hn⟩
    refine ⟨inferInstance, ⟨hb, ht⟩, η, g, e, he, u, hu, hg, ho, hus, hε, fun k => ?_, hs, hn⟩
    obtain ⟨L⟩ := nonempty_chamberLine he hb ht
    have hN := Chambers.integral_sum_sq_pos L
    have hηk : η ∈ closedTwoForms he k := (hs k).1.1
    have hζ := Chambers.frameTwoForm_mem_closedTwoForms L.harmonic k
    obtain ⟨c, hc⟩ := exists_gt (wallCoord he u η L.form / ∫ x, ∑ i, L.form x i * L.form x i
      ∂frameVolume e)
    have hmem : η + c • frameTwoForm he L.form ∈ IsChamberInvariant.positiveChamber o he u k t := by
      refine (Chambers.mem_positiveChamber_iff hus hu.2.1 L o ho).2 ⟨by
        simpa using smul_add_smul_mem_closedTwoForms 1 c hηk hζ, ?_⟩
      have h1 := Chambers.wallCoord_combination hus hu.2.1 L hηk hηk hζ (a := 1) (b := 0) (c := c)
        (by ring)
      simp only [one_smul, zero_smul, add_zero, frameTwoForm_apply_succ] at h1
      rw [h1]
      linarith [(div_lt_iff₀ hN).1 hc]
    obtain ⟨μ, η₀, r, hr, hμ, hd, hη₀, hw, hres, -, -⟩ := hmem
    exact ⟨μ, η₀, r, hr, hμ, hd, hη₀, hw, hres, (hs k).1,
      iff_of_true (hη k μ hμ r hr hd η₀ hη₀ hw) rfl⟩

end SeibergWitten

end
