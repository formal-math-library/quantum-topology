import Canon.Lemmas.Port.Topology.SphereDegree
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Invariance of dimension and of the boundary

A point of the boundary hyperplane of a half-space has no neighbourhood homeomorphic to an open
subset of `ℝⁿ`, and non-empty open subsets of spaces of different dimensions are not homeomorphic.
-/

noncomputable section

open Metric Set Filter
open scoped Topology unitInterval

namespace Port

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Type*} [TopologicalSpace X]

/-- If a chart sends a neighbourhood `A` of `p` into a vector space, then on `A` without `p` the
chart, moved to vanish at `p`, is not null-homotopic as a map into the punctured space. -/
lemma not_nullhomotopic_chart_sub (e : OpenPartialHomeomorph X F) {p : X} {A : Set X}
    (hA : A ∈ 𝓝 p) (hAs : A ⊆ e.source) (ψ : C({x : X // x ∈ A ∧ x ≠ p}, {v : F // v ≠ 0}))
    (hψ : ∀ x, (ψ x : F) = e x - e p) : ¬ ψ.Nullhomotopic := by
  rintro ⟨c, hc⟩
  have hp : p ∈ e.source := hAs (mem_of_mem_nhds hA)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (e.image_mem_nhds hp hA)
  have hk : ∀ u : sphere (0 : F) 1, ∃ x ∈ A, e x = e p + r • (u : F) := fun u ↦ by
    obtain ⟨x, hx, hxe⟩ := hball (show e p + r • (u : F) ∈ closedBall (e p) r by
      simp [norm_smul, abs_of_pos hr])
    exact ⟨x, hx, hxe⟩
  have hmem : ∀ u : sphere (0 : F) 1, e.symm (e p + r • (u : F)) ∈ A ∧
      e.symm (e p + r • (u : F)) ≠ p ∧ e (e.symm (e p + r • (u : F))) = e p + r • (u : F) := by
    intro u
    obtain ⟨x, hx, hxe⟩ := hk u
    rw [← hxe, e.left_inv (hAs hx)]
    refine ⟨hx, fun h ↦ ?_, rfl⟩
    rw [h] at hxe
    exact smul_ne_zero hr.ne' (ne_of_mem_sphere u.2 one_ne_zero) (left_eq_add.1 hxe)
  let k : C(sphere (0 : F) 1, {x : X // x ∈ A ∧ x ≠ p}) :=
    ⟨fun u ↦ ⟨_, (hmem u).1, (hmem u).2.1⟩, Continuous.subtype_mk
      (e.continuousOn_symm.comp_continuous (by fun_prop) fun u ↦ by
        obtain ⟨x, hx, hxe⟩ := hk u
        exact hxe ▸ e.map_source (hAs hx)) _⟩
  let i : C(sphere (0 : F) 1, {v : F // v ≠ 0}) :=
    ⟨fun u ↦ ⟨u, ne_of_mem_sphere u.2 one_ne_zero⟩, continuous_subtype_val.subtype_mk _⟩
  have h1 : i.Homotopic (ψ.comp k) := homotopic_smul_of_pos i _ (fun _ ↦ r) (fun _ ↦ hr) fun u ↦ by
    simp [hψ, k, (hmem u).2.2, i]
  exact not_homotopic_const_of_coe_eq i (fun _ ↦ rfl) c
    (h1.trans (by simpa using hc.comp (ContinuousMap.Homotopic.refl k)))

/-- A point with an open neighbourhood homeomorphic to an open set of `ℝⁿ` has no neighbourhood
inside it that becomes contractible without the point. -/
lemma not_contractibleSpace_punctured (e : OpenPartialHomeomorph X F) {p : X} {A : Set X}
    (hA : A ∈ 𝓝 p) (hAs : A ⊆ e.source) : ¬ ContractibleSpace {x : X // x ∈ A ∧ x ≠ p} := by
  intro h
  have hp : p ∈ e.source := hAs (mem_of_mem_nhds hA)
  let ψ : C({x : X // x ∈ A ∧ x ≠ p}, {v : F // v ≠ 0}) :=
    ⟨fun x ↦ ⟨e x - e p, sub_ne_zero.2 fun h ↦ x.2.2 (e.injOn (hAs x.2.1) hp h)⟩,
      Continuous.subtype_mk ((e.continuousOn.comp_continuous continuous_subtype_val
        fun x ↦ hAs x.2.1).sub continuous_const) _⟩
  obtain ⟨c, hc⟩ := id_nullhomotopic {x : X // x ∈ A ∧ x ≠ p}
  exact not_nullhomotopic_chart_sub e hA hAs ψ (fun _ ↦ rfl)
    ⟨ψ c, by simpa using (ContinuousMap.Homotopic.refl ψ).comp hc⟩

/-- A point of the boundary hyperplane of the half-space has no open neighbourhood homeomorphic
to an open subset of `ℝⁿ`. -/
theorem notMem_source_of_apply_zero_eq_zero {n : ℕ} [NeZero n]
    (e : OpenPartialHomeomorph (EuclideanHalfSpace n) (EuclideanSpace ℝ (Fin n)))
    {p : EuclideanHalfSpace n} (hp : p.val 0 = 0) : p ∉ e.source := by
  intro hps
  obtain ⟨V, hV, hVs⟩ : ∃ V ∈ 𝓝 p.val, Subtype.val ⁻¹' V ⊆ e.source :=
    mem_nhds_subtype _ p e.source |>.1 (e.open_source.mem_nhds hps)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
  let A : Set (EuclideanHalfSpace n) := Subtype.val ⁻¹' ball p.val ε
  have hA : A ∈ 𝓝 p := continuous_subtype_val.continuousAt (ball_mem_nhds _ hε)
  refine not_contractibleSpace_punctured e hA ((preimage_mono hball).trans hVs) ?_
  let T : Set (EuclideanSpace ℝ (Fin n)) := {x | x ∈ ball p.val ε ∧ 0 ≤ x 0 ∧ x ≠ p.val}
  let h : {x : EuclideanHalfSpace n // x ∈ A ∧ x ≠ p} ≃ₜ T :=
    { toFun := fun x ↦ ⟨x.1.1, x.2.1, x.1.2, fun hx ↦ x.2.2 (Subtype.ext hx)⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.2.1⟩, x.2.1, fun hx ↦ x.2.2.2 (congrArg Subtype.val hx)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  set c : EuclideanSpace ℝ (Fin n) := p.val + EuclideanSpace.single (0 : Fin n) (ε / 2) with hc
  have hc0 : c 0 = ε / 2 := by simp [hc, hp]
  have hcT : c ∈ T := by
    refine ⟨?_, by rw [hc0]; positivity, fun h ↦ ?_⟩
    · simp [hc, abs_of_pos hε, half_lt_self hε]
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v 0) h
      simp only [hc0, hp] at this
      linarith
  have hT : StarConvex ℝ c T := by
    intro x hx a b ha hb hab
    refine ⟨convex_ball _ _ hcT.1 hx.1 ha hb hab, ?_, fun h ↦ ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have := mul_nonneg ha hcT.2.1
      have := mul_nonneg hb hx.2.1
      linarith
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v 0) h
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc0, hp] at h0
      have ha0 : a = 0 := by nlinarith [mul_nonneg hb hx.2.1]
      subst ha0
      rw [zero_add] at hab
      subst hab
      exact hx.2.2 (by simpa using h)
  have := hT.contractibleSpace ⟨c, hcT⟩
  exact h.contractibleSpace

end Port
