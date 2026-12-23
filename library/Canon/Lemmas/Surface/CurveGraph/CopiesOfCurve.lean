/-
Copies of an essential curve in disjoint copies of a surface.
-/
import Canon.Surface.CurveGraph
import Canon.Lemmas.Surface.Curve
import Mathlib.Analysis.Convex.PathConnected

/-!
# Copies of an essential curve

If `ι` is discrete, each copy `{n} × C` of an essential curve `C` of `X` is an essential curve of
`ι × X`, and the copies in different factors are disjoint and not isotopic.  So for an infinite
`ι` there are infinite families of disjoint, pairwise non-isotopic essential curves.
-/

open Set Topology

namespace Surface

variable {ι X : Type*} [TopologicalSpace ι] [DiscreteTopology ι] [TopologicalSpace X]

/-- The inclusion of one copy into `ι × X` is a closed embedding. -/
theorem isClosedEmbedding_prodMk_discrete (n : ι) :
    IsClosedEmbedding (Prod.mk n : X → ι × X) := by
  refine ⟨isEmbedding_prodMkRight n, ?_⟩
  have : range (Prod.mk n : X → ι × X) = Prod.fst ⁻¹' {n} := by
    ext ⟨a, b⟩; simp [eq_comm]
  rw [this]
  exact (isClosed_discrete _).preimage continuous_fst

/-- A map from a preconnected space into `ι × X` stays in one copy. -/
theorem fst_eq_of_preconnected {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    {p : Z → ι × X} (hp : Continuous p) (a b : Z) : (p a).1 = (p b).1 :=
  PreconnectedSpace.constant inferInstance (continuous_fst.comp hp) (x := a) (y := b)

/-- A copy of an essential curve is essential. -/
theorem IsEssentialCurve.image_prodMk {C : Set X} (hC : IsEssentialCurve C) (n : ι) :
    IsEssentialCurve (Prod.mk n '' C) := by
  have hj := isClosedEmbedding_prodMk_discrete (X := X) n
  refine ⟨hC.1.image hj.isEmbedding, ?_, ?_⟩
  · rintro ⟨f, hf, hCf⟩
    have : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
      Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
    have h1 : (⟨1, by simp⟩ : Metric.closedBall (0 : ℂ) 1) ∈
        {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by simp
    obtain ⟨c, -, hc⟩ := hCf ▸ mem_image_of_mem f h1
    have hn : ∀ z, (f z).1 = n := fun z =>
      (fst_eq_of_preconnected hf.continuous z ⟨1, by simp⟩).trans (by rw [← hc])
    have hfg : f = Prod.mk n ∘ (fun z => (f z).2) := funext fun z => Prod.ext (hn z) rfl
    refine hC.2.1 ⟨fun z => (f z).2, hj.isEmbedding.of_comp_iff.1 (hfg ▸ hf),
      hj.injective.image_injective ?_⟩
    rw [← image_comp, ← hfg, hCf]
  · rintro ⟨f, hf, hCf⟩
    have hn : ∀ z, (f z).1 = n := by
      rintro ⟨z, hz, hz0⟩
      have hp : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
      let c : unitInterval → ℝ := fun t => (1 - (t : ℝ)) + (t : ℝ) / ‖z‖
      have hc : ∀ t, 0 < c t ∧ c t * ‖z‖ ≤ 1 := fun t => by
        have h0 := t.2.1
        have h1 := t.2.2
        have he : c t * ‖z‖ = (1 - (t : ℝ)) * ‖z‖ + (t : ℝ) := by simp only [c]; field_simp
        refine ⟨pos_of_mul_pos_left ?_ hp.le, ?_⟩ <;> rw [he] <;> nlinarith
      let p : unitInterval → ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) := fun t =>
        ⟨(c t : ℂ) * z, mem_closedBall_zero_iff.2 (by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc t).1.le]; exact (hc t).2),
          mul_ne_zero (Complex.ofReal_ne_zero.2 (hc t).1.ne') hz0⟩
      have hpc : Continuous p := by fun_prop
      have hp0 : p 0 = ⟨z, hz, hz0⟩ := Subtype.ext (by simp [p, c])
      have hp1 : p 1 ∈ {w : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) | ‖(w : ℂ)‖ = 1} := by
        show ‖(c 1 : ℂ) * z‖ = 1
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc 1).1.le]
        simp [c, hp.ne']
      obtain ⟨x, -, hx⟩ := hCf ▸ mem_image_of_mem f hp1
      exact hp0 ▸ ((fst_eq_of_preconnected (hf.continuous.comp hpc) 0 1).trans
        (by rw [Function.comp_apply, ← hx]))
    have hfg : f = Prod.mk n ∘ (fun z => (f z).2) := funext fun z => Prod.ext (hn z) rfl
    refine hC.2.2 ⟨fun z => (f z).2, hj.of_comp_iff.1 (hfg ▸ hf),
      hj.injective.image_injective ?_⟩
    rw [← image_comp, ← hfg, hCf]

omit [TopologicalSpace ι] [DiscreteTopology ι] [TopologicalSpace X] in
/-- Copies of a curve in different factors are disjoint. -/
theorem disjoint_image_prodMk (C D : Set X) {n m : ι} (h : n ≠ m) :
    Disjoint (Prod.mk n '' C) (Prod.mk m '' D) := by
  rw [disjoint_left]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, hb⟩
  exact h (congrArg Prod.fst hb).symm

/-- Copies of non-empty sets in different factors are not isotopic. -/
theorem not_isotopicB_image_prodMk {C D : Set X} (hD : D.Nonempty) {n m : ι} (h : n ≠ m) :
    ¬ IsotopicB (Prod.mk n '' C) (Prod.mk m '' D) := by
  rintro ⟨F, hFc, -, hF0, hF1⟩
  obtain ⟨d, hd⟩ := hD
  obtain ⟨⟨x, a, ha, rfl⟩, hx⟩ := hF1.symm.subset (mem_image_of_mem (Prod.mk m) hd)
  have := fst_eq_of_preconnected (Z := unitInterval)
    (p := fun t => F (t, ⟨(n, a), a, ha, rfl⟩)) (by fun_prop) 0 1
  dsimp only at this hx
  rw [hF0, hx] at this
  exact h this

/-- The copies of one essential curve in infinitely many factors satisfy every clause of an
essential multicurve but finiteness. -/
theorem IsEssentialCurve.copies [Infinite ι] {C : Set X} (hC : IsEssentialCurve C) :
    let 𝒞 := range fun n : ι => Prod.mk n '' C
    𝒞.Nonempty ∧ ¬ 𝒞.Finite ∧ (∀ D ∈ 𝒞, IsEssentialCurve D) ∧
      𝒞.Pairwise fun D E => Disjoint D E ∧ ¬ IsotopicB D E := by
  obtain ⟨γ, -, hγ⟩ := hC.1
  have hne : C.Nonempty := hγ ▸ range_nonempty γ
  have hinj : Function.Injective fun n : ι => Prod.mk n '' C := fun n m h => by
    by_contra hnm
    obtain ⟨x, hx⟩ := hne
    exact disjoint_left.1 (disjoint_image_prodMk C C hnm) (mem_image_of_mem _ hx)
      ((show Prod.mk n '' C = Prod.mk m '' C from h) ▸ mem_image_of_mem _ hx)
  refine ⟨range_nonempty _, infinite_range_of_injective hinj, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hC.image_prodMk n
  · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ hne'
    have hnm : n ≠ m := fun e => hne' (e ▸ rfl)
    exact ⟨disjoint_image_prodMk C C hnm, not_isotopicB_image_prodMk hne hnm⟩

end Surface
