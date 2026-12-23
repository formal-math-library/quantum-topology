import Canon.Lemmas.StatementNotions.PLPolytope.Ball

/-!
# Cutting polytopes by hyperplanes

A hyperplane that meets the interior of a polytope cuts it into two polytopes of the same dimension
along a polytope of one dimension less.

## Main results

* `PLBlob.vectorSpan_inter_halfSpace`: the dimension of the two parts.
* `PLBlob.finrank_vectorSpan_inter_hyperplane`: the dimension of the cut.
-/

open Filter Set Topology

noncomputable section

namespace PLBlob

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Set V} {l : V →ᵃ[ℝ] ℝ} {x y : V}

/-- A half-space that contains a point of a convex set in its interior cuts out a part of the same
dimension. -/
theorem vectorSpan_inter_halfSpace (hP : Convex ℝ P) (hx : x ∈ P) (hlx : 0 < l x) :
    vectorSpan ℝ (P ∩ {x | 0 ≤ l x}) = vectorSpan ℝ P := by
  refine (vectorSpan_mono ℝ inter_subset_left).antisymm ?_
  rw [vectorSpan_eq_span_vsub_set_right ℝ hx, Submodule.span_le]
  rintro _ ⟨y, hy, rfl⟩
  have h0 : 0 < l x + |l y| := by positivity
  have ht0 : 0 < l x / (l x + |l y|) := by positivity
  have ht1 : l x / (l x + |l y|) ≤ 1 := by
    rw [div_le_one h0]
    linarith [abs_nonneg (l y)]
  have hxy : x + (l x / (l x + |l y|)) • (y - x) ∈ P ∩ {x | 0 ≤ l x} := by
    refine ⟨hP.add_smul_sub_mem hx hy ⟨ht0.le, ht1⟩, ?_⟩
    rw [mem_ofPred_eq, affineMap_add_smul, ← vsub_eq_sub, AffineMap.linearMap_vsub, vsub_eq_sub,
      ← mul_nonneg_iff_of_pos_right h0]
    have := neg_abs_le (l y)
    field_simp
    nlinarith
  have := vsub_mem_vectorSpan ℝ hxy ⟨hx, hlx.le⟩
  rw [vsub_eq_sub, add_sub_cancel_left] at this
  exact (Submodule.smul_mem_iff _ ht0.ne').1 this

/-- A hyperplane between two points of a convex set cuts out a part of one dimension less. -/
theorem finrank_vectorSpan_inter_hyperplane [FiniteDimensional ℝ V] (hP : Convex ℝ P) (hx : x ∈ P)
    (hlx : 0 < l x) (hy : y ∈ P) (hly : l y < 0) :
    Module.finrank ℝ (vectorSpan ℝ (P ∩ {x | l x = 0})) + 1 =
      Module.finrank ℝ (vectorSpan ℝ P) := by
  have hd : 0 < l x - l y := by linarith
  have hxy : l.linear (x - y) = l x - l y := by rw [← vsub_eq_sub, l.linearMap_vsub, vsub_eq_sub]
  -- the point of the hyperplane between `x` and `y`
  let a : ℝ := l x / (l x - l y)
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := by rw [div_lt_one hd]; linarith
  have ho : a • y + (1 - a) • x ∈ P ∩ {x | l x = 0} := by
    refine ⟨hP hy hx ha0.le (by linarith) (by ring), ?_⟩
    rw [mem_ofPred_eq, Convex.combo_affine_apply (by ring)]
    simp only [smul_eq_mul, a]
    field_simp
    ring
  have key : vectorSpan ℝ P = vectorSpan ℝ (P ∩ {x | l x = 0}) ⊔ ℝ ∙ (x - y) := by
    refine le_antisymm ?_ (sup_le (vectorSpan_mono ℝ inter_subset_left)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (vsub_mem_vectorSpan ℝ hx hy)))
    rw [vectorSpan_eq_span_vsub_set_right ℝ ho.1, Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    let c : ℝ := l z / (l x - l y)
    have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ a + t * c ∧ 0 ≤ 1 - a - t * c := by
      refine nhdsWithin_le_nhds (Eventually.and ?_ ?_)
      · exact (Continuous.tendsto' (by fun_prop) 0 a (by simp)).eventually_const_le ha0
      · exact (Continuous.tendsto' (by fun_prop) 0 (1 - a) (by simp)).eventually_const_le
          (sub_pos.2 ha1)
    obtain ⟨t, ⟨h1, h2⟩, ht : 0 < t⟩ := (h.and self_mem_nhdsWithin).exists
    have hp : (1 + t)⁻¹ • ((a + t * c) • y + (1 - a - t * c) • x) + (t / (1 + t)) • z ∈
        P ∩ {x | l x = 0} := by
      refine ⟨hP (hP hy hx h1 h2 (by ring)) hz (by positivity) (by positivity) (by field_simp), ?_⟩
      rw [mem_ofPred_eq, Convex.combo_affine_apply (by field_simp),
        Convex.combo_affine_apply (by ring)]
      simp only [smul_eq_mul, a, c]
      field_simp
      ring
    rw [SetLike.mem_coe]
    convert Submodule.add_mem_sup (Submodule.smul_mem _ ((1 + t) / t)
      (vsub_mem_vectorSpan ℝ hp ho)) (Submodule.smul_mem _ c
        (Submodule.mem_span_singleton_self (x - y))) using 1
    simp only [vsub_eq_sub]
    match_scalars <;> field_simp <;> ring
  have hS : vectorSpan ℝ (P ∩ {x | l x = 0}) ≤ LinearMap.ker l.linear := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, hp, q, hq, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, l.linearMap_vsub, hp.2, hq.2, vsub_self]
  have hne : x - y ∉ vectorSpan ℝ (P ∩ {x | l x = 0}) := fun h => by
    rw [LinearMap.mem_ker.1 (hS h)] at hxy
    linarith
  rw [key, Submodule.finrank_sup_span_singleton hne]

end PLBlob

end
