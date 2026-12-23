import Canon.Lemmas.HandleCalculus.Proofs.Diagram.CircleCurves
import Canon.Lemmas.Links3.Proofs.Surface.MaximalCutSystem
import Canon.Published3.Surface.StandardPair
import Canon.Trisection.Proofs.Standard.Symmetric

/-!
# Systems of curves in standard position

Two systems of curves in standard position have partners that coincide or cross once, while other
curves miss each other.  In the proofs on trisections the curves are periodic, the partner of a
curve has its number, and the curves of one system are not asked to be disjoint.  The official
systems are disjoint and numbered in any way.

## Main results

* `Published3.Links.StandardPairs.crossOnce_iff`: curves that cross once.
* `Published3.Links.StandardPairs.isStandardPair_iff`: systems in standard position.
-/

open Set Canon
open scoped Manifold ContDiff Real

namespace Published3.Links.StandardPairs

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- Curves whose maps of the circle have independent velocities at some angles span the tangent
plane there. -/
theorem span_velocity {γ δ : SimpleClosedCurve (𝓡 2) F} {s t : ℝ}
    (h : LinearIndependent ℝ ![Trisection.velocity (circleOfCurve γ) (2 * π * s),
      Trisection.velocity (circleOfCurve δ) (2 * π * t)]) :
    Submodule.span ℝ {γ.velocity s, δ.velocity t} = ⊤ := by
  have hπ : 2 * π ≠ 0 := by positivity
  have hspan := h.span_eq_top_of_card_eq_finrank (by simp)
  rw [HandleCalculus.velocity_eq_smul (circleOfCurve_exp γ),
    HandleCalculus.velocity_eq_smul (circleOfCurve_exp δ), mul_div_cancel_left₀ _ hπ,
    mul_div_cancel_left₀ _ hπ, Matrix.range_cons_cons_empty] at hspan
  rw [eq_top_iff, ← hspan, Submodule.span_le, insert_subset_iff, singleton_subset_iff]
  exact ⟨Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert _ _)),
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert_of_mem _ rfl))⟩

/-- **Curves that cross once** do so as maps of the circle. -/
theorem crossOnce_iff {γ δ : SimpleClosedCurve (𝓡 2) F} :
    CrossOnce (circleOfCurve γ) (circleOfCurve δ) ↔ γ.MeetsOnce δ := by
  have hπ : 2 * π ≠ 0 := by positivity
  rw [CrossOnce, range_circleOfCurve, range_circleOfCurve]
  constructor
  · rintro ⟨s, t, hst, hr, hli⟩
    obtain ⟨s, rfl⟩ : ∃ s', 2 * π * s' = s := ⟨s / (2 * π), mul_div_cancel₀ _ hπ⟩
    obtain ⟨t, rfl⟩ : ∃ t', 2 * π * t' = t := ⟨t / (2 * π), mul_div_cancel₀ _ hπ⟩
    rw [circleOfCurve_exp] at hr
    rw [circleOfCurve_exp, circleOfCurve_exp] at hst
    refine ⟨fun s' t' h => ?_, by rw [hr, ncard_singleton]⟩
    have hp : γ s' = γ s := hr.le ⟨mem_range_self s', h ▸ mem_range_self t'⟩
    obtain ⟨m, rfl⟩ := γ.injective_mod _ _ hp.symm
    obtain ⟨n, rfl⟩ := δ.injective_mod _ _ (hst.symm.trans (hp.symm.trans h))
    rw [γ.velocity_add_int, δ.velocity_add_int]
    exact span_velocity hli
  · rintro ⟨ht, hc⟩
    obtain ⟨p, hp⟩ := ncard_eq_one.1 hc
    obtain ⟨⟨s, hs⟩, ⟨t, ht'⟩⟩ := hp.ge (mem_singleton p)
    have hst : circleOfCurve γ (Circle.exp (2 * π * s)) =
        circleOfCurve δ (Circle.exp (2 * π * t)) := by
      rw [circleOfCurve_exp, circleOfCurve_exp]
      exact hs.trans ht'.symm
    refine ⟨2 * π * s, 2 * π * t, hst, ?_,
      HandleCalculus.linearIndependent_velocity_of_isTransverse ht (circleOfCurve_exp γ)
        (circleOfCurve_exp δ) hst⟩
    rw [hp, circleOfCurve_exp]
    exact congrArg _ hs.symm

/-- Curves that meet once have different points. -/
theorem range_ne_of_meetsOnce {γ δ : SimpleClosedCurve (𝓡 2) F} (h : γ.MeetsOnce δ) :
    γ.range ≠ δ.range := fun e => by
  have h1 := h.2
  rw [← e, inter_self] at h1
  obtain ⟨p, hp⟩ := ncard_eq_one.1 h1
  obtain ⟨n, hn⟩ := γ.injective_mod 0 (1 / 2)
    ((hp.le (mem_range_self _)).trans (hp.le (mem_range_self _)).symm)
  have h2 : (2 * n : ℤ) = 1 := by
    have : (2 * n : ℝ) = 1 := by linarith
    exact_mod_cast this
  omega

variable [IsManifold (𝓡 2) ∞ F] [T2Space F] {g k : ℕ} {x y : Fin g → SimpleClosedCurve (𝓡 2) F}

/-- Periodic curves form a multicurve as maps of the circle exactly when they are disjoint. -/
theorem isMulticurve_iff : IsMulticurve ∞ (𝓡 2) (fun i => circleOfCurve (x i)) ↔
    Pairwise fun i j => Disjoint (x i).range (x j).range := by
  simp only [IsMulticurve, range_circleOfCurve, isSmoothEmbedding_circleOfCurve, implies_true,
    true_and]

/-- **Systems in standard position** are disjoint systems of curves that are in standard position in
the sense of the proofs when the second system is numbered by the partners of the first one. -/
theorem isStandardPair_iff :
    IsStandardPair k (fun i => circleOfCurve (x i)) (fun i => circleOfCurve (y i)) ↔
      (Pairwise fun i j => Disjoint (x i).range (x j).range) ∧
        (Pairwise fun i j => Disjoint (y i).range (y j).range) ∧
        ∃ e : Fin g ≃ Fin g, HandleCalculus.Standard.IsPattern k x (y ∘ e) := by
  classical
  constructor
  · rintro ⟨hx, hy, e, hk, hc, hd⟩
    simp only [range_circleOfCurve] at hk hc hd
    refine ⟨isMulticurve_iff.1 hx, isMulticurve_iff.1 hy, e,
      Finset.univ.filter fun i => (x i).range = (y (e i)).range, ?_, fun i hi => ?_,
      fun i hi => ?_, fun i j hij => hd i (e j) (e.injective.ne hij.symm)⟩
    · rw [← hk, ← ncard_coe_finset]
      simp
    · exact (Finset.mem_filter.1 hi).2
    · exact crossOnce_iff.1 (hc i fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩))
  · rintro ⟨hx, hy, e, s, rfl, he, hm, hd⟩
    have hs : ∀ i, (x i).range = (y (e i)).range ↔ i ∈ s := fun i =>
      ⟨fun h => by_contra fun hi => range_ne_of_meetsOnce (hm i hi) h, he i⟩
    refine ⟨isMulticurve_iff.2 hx, isMulticurve_iff.2 hy, e, ?_, fun i hi => ?_, fun i j hij => ?_⟩
    · simp only [range_circleOfCurve, hs]
      exact ncard_coe_finset s
    · rw [range_circleOfCurve, range_circleOfCurve, ne_eq, hs] at hi
      exact crossOnce_iff.2 (hm i hi)
    · rw [range_circleOfCurve, range_circleOfCurve, ← e.apply_symm_apply j]
      exact hd i _ fun h => hij (e.symm_apply_eq.1 h.symm)

end Published3.Links.StandardPairs
