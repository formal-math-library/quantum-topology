import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.StraightSimplex
import Canon.Other.Proofs.Manifold.FundamentalCycle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The local orientation classes of an oriented manifold

The straight simplices in the chart at a point with a given orientation have one class modulo the
chains missing the point.
-/

noncomputable section

open Module Set Filter
open scoped Manifold Topology

namespace Canon

section

variable {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M]

/-- The inverse of the chart at `x` on a subset of its target. -/
def chartInverse (x : M) {V : Set E}
    (hV : V ⊆ (extChartAt I x).target) : C(V, M) :=
  ⟨fun z ↦ (extChartAt I x).symm z,
    (continuousOn_extChartAt_symm x).comp_continuous continuous_subtype_val fun z ↦ hV z.2⟩

omit [FiniteDimensional ℝ E] in
theorem mapsTo_chartInverse {x y : M} {V : Set E}
    (hV : V ⊆ (extChartAt I x).target) {q : V}
    (hq : (q : E) = extChartAt I x y) :
    MapsTo (chartInverse x hV) ({q}ᶜ : Set V) ({y}ᶜ : Set M) := fun z hz h ↦
  hz (Subtype.ext (by
    rw [hq, ← (extChartAt I x).right_inv (hV z.2)]
    exact congrArg _ h))

variable [IsManifold I 1 M] {o : ManifoldOrientation I M}

theorem exists_basis_isPositiveFrame (a : Orientation ℝ E
    (Fin (finrank ℝ E)))
    (h : finrank ℝ E = m + 1) :
    ∃ (b : Basis (Fin (m + 1)) ℝ E) (ε : ℝ), ε ≠ 0 ∧
      ∀ w : Fin (m + 1) → E,
        (IsPositiveFrame a (fun k ↦ w (Fin.cast h k)) ↔ 0 < ε * b.det w) ∧
          (IsPositiveFrame (-a) (fun k ↦ w (Fin.cast h k)) ↔ ε * b.det w < 0) := by
  induction a using Module.Ray.ind with | h f hf =>
  let b := (finBasis ℝ E).reindex (finCongr h)
  let f' := f.domDomCongr (finCongr h)
  have hf' : f' b ≠ 0 := by
    rw [Ne, AlternatingMap.map_basis_eq_zero_iff]
    exact fun h0 ↦ hf (AlternatingMap.ext fun v ↦ by
      simpa [f', Function.comp_def] using DFunLike.congr_fun h0 fun k ↦ v (Fin.cast h.symm k))
  refine ⟨b, f' b, hf', fun w ↦ ?_⟩
  have e : f (fun k ↦ w (Fin.cast h k)) = f' b * b.det w := by
    rw [show f (fun k ↦ w (Fin.cast h k)) = f' w from rfl, f'.eq_smul_basis_det b]
    simp [Basis.det_self]
  rw [isPositiveFrame_rayOfNeZero, isPositiveFrame_neg_rayOfNeZero, e]
  exact ⟨Iff.rfl, Iff.rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
/-- A straight simplex in the chart at `x` is, modulo the chains missing an inner point `y`, one
inside any given ball around that point, with edges scaled by a positive factor. -/
theorem exists_isNullAway_shrink {x y : M}
    {σ : SingularSimplex M (m + 1)}
    {v : Fin (m + 2) → E}
    (hv : convexHull ℝ (range v) ⊆ (extChartAt I x).target)
    (hσ : ∀ t, σ t = (extChartAt I x).symm (straightSimplex v t))
    (hind : LinearIndependent ℝ (simplexEdges v)) {t₀ : stdSimplex ℝ (Fin (m + 2))}
    (ht₀ : ∀ k, 0 < t₀ k) (hp : straightSimplex v t₀ = extChartAt I x y) {ρ : ℝ}
    (hρ : 0 < ρ)
    (hB : Metric.ball (extChartAt I x y) ρ ⊆ (extChartAt I x).target) :
    ∃ c : ℝ, 0 < c ∧ ∃ (w : Fin (m + 2) → E)
      (hw : ∀ k, w k ∈ Metric.ball (extChartAt I x y) ρ),
      simplexEdges w = (fun k ↦ c • simplexEdges v k) ∧
        straightSimplex w t₀ = extChartAt I x y ∧
        IsNullAway {y} (σ.toChain - pushChain (chartInverse x hB) _
          (straightSimplexIn (convex_ball _ _) w hw).toChain) := by
  set q := extChartAt I x y
  obtain ⟨C, hC⟩ := (finite_range fun k ↦ ‖v k - q‖).bddAbove
  let c := min 1 (ρ / (|C| + 1))
  have hc : 0 < c := lt_min one_pos (by positivity)
  have hmem : ∀ k, q + c • (v k - q) ∈ Metric.ball q ρ := fun k ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc]
    calc c * ‖v k - q‖ ≤ ρ / (|C| + 1) * |C| :=
          mul_le_mul (min_le_right _ _) ((hC ⟨k, rfl⟩).trans (le_abs_self C)) (norm_nonneg _)
            (by positivity)
      _ < ρ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  refine ⟨c, hc, fun k ↦ q + c • (v k - q), hmem, funext fun k ↦ ?_, ?_, ?_⟩
  · simp [simplexEdges, smul_sub]
  · rw [straightSimplex_homothety, hp, sub_self, smul_zero, add_zero]
  let V := convexHull ℝ (range v)
  have hV : Convex ℝ V := convex_convexHull ℝ _
  have hvV : ∀ k, v k ∈ V := fun k ↦ subset_convexHull ℝ _ (mem_range_self k)
  have hqV : q ∈ V := hp ▸ straightSimplex_mem hV hvV t₀
  have hv' : ∀ k, q + c • (v k - q) ∈ V := fun k ↦ by
    have := hV hqV (hvV k) (sub_nonneg.2 (min_le_left 1 (ρ / (|C| + 1)))) hc.le (sub_add_cancel 1 c)
    convert this using 1
    rw [sub_smul, one_smul, smul_sub]
    abel
  have h := (isNullAway_homothety hV (p := ⟨q, hqV⟩) hvV hind ht₀ hp hc (min_le_left _ _)
    hv').pushChain (chartInverse x hv) (mapsTo_chartInverse hv rfl)
  rw [map_sub, pushChain_toChain, pushChain_toChain] at h
  convert h using 1
  rw [pushChain_toChain]
  exact congrArg₂ (fun a b ↦ SingularSimplex.toChain a - SingularSimplex.toChain b)
    (ContinuousMap.ext fun t ↦ (hσ t)) (ContinuousMap.ext fun t ↦ rfl)

/-- The local orientation simplices at a point inside the chart have one class. -/
theorem IsLocalOrientationSimplex.isNullAway_sub' {x : M}
    (hx : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x)) {σ σ' : SingularSimplex M (m + 1)}
    {s s' : ℤ} (h : IsLocalOrientationSimplex o x σ s)
    (h' : IsLocalOrientationSimplex o x σ' s') :
    IsNullAway {x} (s • σ.toChain - s' • σ'.toChain) := by
  obtain ⟨hE, v, hv, ⟨t, ht, hp⟩, hσ, hs⟩ := h
  obtain ⟨_, w, hw, ⟨t', ht', hp'⟩, hσ', hs'⟩ := h'
  obtain ⟨b, ε, hε, hsign⟩ := exists_basis_isPositiveFrame (o.orient x) hE
  obtain ⟨ρ, hρ, hB⟩ := Metric.mem_nhds_iff.1 hx
  have hv0 : b.det (simplexEdges v) ≠ 0 := fun h0 ↦ by
    rcases hs with ⟨-, h1⟩ | ⟨-, h1⟩
    · simpa [h0] using (hsign (simplexEdges v)).1.1 h1
    · simpa [h0] using (hsign (simplexEdges v)).2.1 h1
  have hw0 : b.det (simplexEdges w) ≠ 0 := fun h0 ↦ by
    rcases hs' with ⟨-, h1⟩ | ⟨-, h1⟩
    · simpa [h0] using (hsign (simplexEdges w)).1.1 h1
    · simpa [h0] using (hsign (simplexEdges w)).2.1 h1
  obtain ⟨c, hc, v₁, hv₁, hev, hpv, hσv⟩ := exists_isNullAway_shrink hv
    hσ (linearIndependent_of_det_ne_zero b hv0) ht hp hρ hB
  obtain ⟨c', hc', w₁, hw₁, hew, hpw, hσw⟩ := exists_isNullAway_shrink
    hw hσ' (linearIndependent_of_det_ne_zero b hw0) ht' hp' hρ hB
  have hdet : ∀ (r : ℝ) (u : Fin (m + 2) → E),
      b.det (fun k ↦ r • simplexEdges u k) = r ^ (m + 1) * b.det (simplexEdges u) := fun r u ↦ by
    simpa using b.det.toMultilinearMap.map_smul_univ (fun _ ↦ r) (simplexEdges u)
  have hd : b.det (simplexEdges v₁) * b.det (simplexEdges w₁) =
      (c * c') ^ (m + 1) * (b.det (simplexEdges v) * b.det (simplexEdges w)) := by
    rw [hev, hew, hdet, hdet, mul_pow]; ring
  have hcc : (0 : ℝ) < (c * c') ^ (m + 1) := by positivity
  have hind : LinearIndependent ℝ (simplexEdges v₁) :=
    linearIndependent_of_det_ne_zero b (by rw [hev, hdet]; positivity)
  let p : Metric.ball (extChartAt I x x) ρ := ⟨_, Metric.mem_ball_self hρ⟩
  have hnhds := Metric.ball_mem_nhds (extChartAt I x x) hρ
  have hpush {z : singularChains _ (m + 1)} (hz : IsNullAway {p} z) :=
    hz.pushChain (chartInverse x hB) (mapsTo_chartInverse hB rfl)
  have hsq : 0 < ε * ε := mul_self_pos.2 hε
  rcases hs with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases hs' with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  all_goals
    first
      | have h1' := (hsign (simplexEdges v)).1.1 h1
      | have h1' := (hsign (simplexEdges v)).2.1 h1
    first
      | have h2' := (hsign (simplexEdges w)).1.1 h2
      | have h2' := (hsign (simplexEdges w)).2.1 h2
  -- equal signs
  case inl.inl | inr.inr =>
    have hpos : 0 < b.det (simplexEdges v₁) * b.det (simplexEdges w₁) := by
      rw [hd]; exact mul_pos hcc (by nlinarith)
    have h := hpush (isNullAway_straight b (convex_ball _ _) hnhds hv₁ hw₁ hpos ht ht' hpv hpw)
    rw [map_sub] at h
    have := (hσv.sub hσw).add h
    first
      | (convert this using 1; simp only [one_smul]; abel1)
      | (convert this.neg using 1; simp only [neg_one_zsmul]; abel1)
  -- opposite signs
  all_goals
    have hneg : 0 < b.det (simplexEdges (v₁ ∘ Equiv.swap 0 1)) * b.det (simplexEdges w₁) := by
      rw [det_simplexEdges_swap, neg_mul, hd, ← mul_neg]; exact mul_pos hcc (by nlinarith)
    have hts : straightSimplex (v₁ ∘ Equiv.swap 0 1) (stdSimplex.map (Equiv.swap 0 1) t) =
        extChartAt I x x := by
      rw [straightSimplex_comp, ← hpv]
      congr 1
      ext k
      simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.filter_eq',
        ← Equiv.eq_symm_apply]
    have h := hpush ((isNullAway_swap (convex_ball _ _) hv₁ hind ht hpv).sub
      (isNullAway_straight b (convex_ball _ _) hnhds (v := v₁ ∘ Equiv.swap 0 1) (fun _ ↦ hv₁ _)
        hw₁ hneg
        (fun k ↦ by
          simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.filter_eq',
            ← Equiv.eq_symm_apply, ht]) ht' hts hpw))
    rw [map_sub, map_add, map_sub] at h
    have := (hσv.add hσw).add h
    first
      | (convert this using 1; simp only [one_smul, neg_one_zsmul]; abel1)
      | (convert this.neg using 1; simp only [neg_one_zsmul]; abel1)

/-- The chain represents the local orientation class at the point. -/
def HasLocalOrientationClass (o : ManifoldOrientation I M) (x : M) {n : ℕ}
    (c : singularChains M n) : Prop :=
  ∃ (σ : SingularSimplex M n) (s : ℤ),
    IsLocalOrientationSimplex o x σ s ∧ IsNullAway {x} (c - s • σ.toChain)

theorem HasLocalOrientationClass.congr {x : M} {n : ℕ} {c c' : singularChains M n}
    (h : HasLocalOrientationClass o x c) (h' : IsNullAway {x} (c' - c)) :
    HasLocalOrientationClass o x c' := by
  obtain ⟨σ, s, hσ, hc⟩ := h
  refine ⟨σ, s, hσ, ?_⟩
  convert h'.add hc using 1
  abel

/-- At an interior point the local class is unique. -/
theorem HasLocalOrientationClass.isNullAway_sub {x : M} {m : ℕ} (hx : I.IsInteriorPoint x)
    {c c' : singularChains M (m + 1)} (h : HasLocalOrientationClass o x c)
    (h' : HasLocalOrientationClass o x c') : IsNullAway {x} (c - c') := by
  obtain ⟨σ, s, hσ, hc⟩ := h
  obtain ⟨σ', s', hσ', hc'⟩ := h'
  have ht : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
    mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hx)
  convert (hc.sub hc').add (hσ.isNullAway_sub' ht hσ') using 1
  abel

end

section

variable {m : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) 1 M]
  {o : ManifoldOrientation (𝓡 (m + 1)) M}

/-- The local orientation simplices at a point have one class. -/
theorem IsLocalOrientationSimplex.isNullAway_sub {x : M} {σ σ' : SingularSimplex M (m + 1)}
    {s s' : ℤ} (h : IsLocalOrientationSimplex o x σ s)
    (h' : IsLocalOrientationSimplex o x σ' s') :
    IsNullAway {x} (s • σ.toChain - s' • σ'.toChain) :=
  h.isNullAway_sub' (extChartAt_target_mem_nhds x) h'

end

end Canon
end
