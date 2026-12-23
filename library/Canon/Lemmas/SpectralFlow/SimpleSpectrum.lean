/-
Generic simplicity of the spectrum in linear families of elliptic operators.
-/
import Canon.Lemmas.SpectralFlow.RegularScale.Solve
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Topology.Baire.Lemmas

/-!
# Generic simple spectra

Let symmetric elliptic operators depend linearly and continuously on a parameter in a Banach space
and commute with a skew map `J`.  An eigenvalue which vanishes, or whose eigenspace is more than the
span of `v` and `J v`, moves or splits under a small change of the parameter, if the terms of first
order are rich enough.  So there are none for generic parameters.

## Main results

* `SpectralFlow.RegularOperator.exists_eigenvalue_near`: approximate eigenvectors.
* `SpectralFlow.SolvableOperator.exists_eigenvalue_line`: eigenvalues to first order.
* `SpectralFlow.exists_isGδ_simple`: generic parameters.
-/

open Module Filter Topology Set
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- An approximate eigenvector of a regular operator gives an eigenvalue nearby. -/
theorem RegularOperator.exists_eigenvalue_near {T : End ℝ S} (hT : RegularOperator T) {μ r : ℝ}
    {v : S} (hv : v ≠ 0) (h : ‖T v - μ • v‖ ≤ r * ‖v‖) :
    ∃ ν, |ν - μ| ≤ r ∧ ∃ w, w ≠ 0 ∧ T w = ν • w := by
  by_contra! hne
  obtain ⟨m, hm, -, hb⟩ := hT.exists_lt_norm_sub_of_orthogonal μ r
  have h0 : spectralSubspace (T.toPMap ⊤) (Icc (μ - r) (μ + r)) = ⊥ := by
    refine iSup₂_eq_bot.2 fun ν hν => (Submodule.eq_bot_iff _).2 fun w hw => ?_
    by_contra hw0
    exact hne ν (abs_le.2 ⟨by linarith [hν.1], by linarith [hν.2]⟩) w hw0
      (mem_eigenspace_toPMap_iff.1 hw)
  have h1 := hb v (by rw [h0, Submodule.bot_orthogonal_eq_top]; trivial)
  exact hm.not_ge (le_of_mul_le_mul_right (h1.trans h) (norm_pos_iff.2 hv))

/-- **Eigenvalues to first order.**  Let `v` be an eigenvector of `T` and of the term `K` restricted
to the eigenspace.  Then `T + t K` has an eigenvalue near the sum of the eigenvalues. -/
theorem SolvableOperator.exists_eigenvalue_line {T K : End ℝ S} (hT : SolvableOperator T)
    (hK : ∀ t : ℝ, RegularOperator (T + t • K)) {μ β : ℝ} {v : S} (hv : v ≠ 0)
    (hTv : T v = μ • v) (hKv : ∀ w, T w = μ • w → ⟪K v - β • v, w⟫ = 0) :
    ∃ C : ℝ, ∀ t : ℝ, ∃ ν, |ν - (μ + t * β)| ≤ C * t ^ 2 ∧ ∃ w, w ≠ 0 ∧ (T + t • K) w = ν • w := by
  obtain ⟨u, hu, hu'⟩ := hT.exists_apply_sub_eq μ (f := -(K v - β • v)) fun w hw => by
    rw [inner_neg_left, hKv w hw, neg_zero]
  refine ⟨‖K u - β • u‖ / ‖v‖, fun t => ?_⟩
  have hv' := norm_pos_iff.2 hv
  have hn : ‖v‖ ≤ ‖v + t • u‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm, hu' v hTv]
    nlinarith [sq_nonneg ‖t • u‖]
  refine (hK t).exists_eigenvalue_near (v := v + t • u) (norm_pos_iff.1 (hv'.trans_le hn)) ?_
  have h1 : (T + t • K) (v + t • u) - (μ + t * β) • (v + t • u) = t ^ 2 • (K u - β • u) := by
    have h2 : T u = μ • u - (K v - β • v) := (sub_eq_iff_eq_add.1 hu).trans (by abel)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, hTv, h2]
    module
  rw [h1, norm_smul, Real.norm_eq_abs, abs_pow, sq_abs, div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ hv']
  nlinarith [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ t ^ 2 * ‖K u - β • u‖)]

/-- A symmetric operator whose restriction to a finite-dimensional subspace has a single eigenvalue
is a multiple of the inner product there. -/
theorem inner_apply_eq_of_forall_eigenvalue {K : End ℝ S} (hK : K.IsSymmetric) (W : Submodule ℝ S)
    [FiniteDimensional ℝ W] {β : ℝ}
    (h : ∀ γ, ∀ x ∈ W, x ≠ 0 → (∀ z ∈ W, ⟪K x - γ • x, z⟫ = 0) → γ = β) {v w : S} (hv : v ∈ W)
    (hw : w ∈ W) : ⟪K v, w⟫ = β * ⟪v, w⟫ := by
  set A : End ℝ W := W.orthogonalProjectionOnto.toLinearMap ∘ₗ K ∘ₗ W.subtype with hA
  have h1 (x z : W) : ⟪A x, z⟫ = ⟪K x, (z : S)⟫ := by simp [hA]
  have hs : A.IsSymmetric := fun x z => by
    rw [h1, real_inner_comm (A z), h1, hK, real_inner_comm]
  have h2 : A = β • LinearMap.id := (hs.eigenvectorBasis rfl).toBasis.ext fun i => by
    rw [OrthonormalBasis.coe_toBasis, hs.apply_eigenvectorBasis]
    congr 1
    refine h _ _ (hs.eigenvectorBasis rfl i).2 (fun h0 => ?_) fun z hz => ?_
    · exact (hs.eigenvectorBasis rfl).orthonormal.ne_zero i (Subtype.ext h0)
    · have h3 := h1 (hs.eigenvectorBasis rfl i) ⟨z, hz⟩
      rw [hs.apply_eigenvectorBasis, real_inner_smul_left] at h3
      rw [inner_sub_left, real_inner_smul_left, ← h3]
      exact sub_self _
  have h3 := h1 ⟨v, hv⟩ ⟨w, hw⟩
  rw [h2] at h3
  simpa [real_inner_smul_left] using h3.symm

/-- The eigenvalues of an operator, together with zero. -/
private def eigenvaluesZero (A : End ℝ S) : Set ℝ :=
  {μ | μ = 0 ∨ ∃ v, v ≠ 0 ∧ A v = μ • v}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T J : End ℝ S}
  {B : E →ₗ[ℝ] End ℝ S} (hT : ∀ ε, SolvableOperator (T + B ε))
include hT

/-- Two eigenvalues in an open set persist. -/
private theorem eventually_nontrivial (hB : ∀ v, ∃ C : ℝ, ∀ ε, ‖B ε v‖ ≤ C * ‖ε‖) {ε₁ : E}
    {U : Set ℝ} (hU : IsOpen U) (h : (eigenvaluesZero (T + B ε₁) ∩ U).Nontrivial) :
    ∀ᶠ ε in 𝓝 ε₁, (eigenvaluesZero (T + B ε) ∩ U).Nontrivial := by
  have h1 : ∀ ν ∈ eigenvaluesZero (T + B ε₁), ∀ V ∈ 𝓝 ν,
      ∀ᶠ ε in 𝓝 ε₁, (eigenvaluesZero (T + B ε) ∩ V).Nonempty := by
    rintro ν (rfl | ⟨v, hv, hv'⟩) V hV
    · exact .of_forall fun ε => ⟨0, .inl rfl, mem_of_mem_nhds hV⟩
    obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hV
    obtain ⟨C, hC⟩ := hB v
    have h2 : Continuous fun ε => C * ‖ε - ε₁‖ := by fun_prop
    have h3 : ∀ᶠ ε in 𝓝 ε₁, C * ‖ε - ε₁‖ ≤ r * ‖v‖ :=
      (h2.tendsto ε₁).eventually_le_const (by simpa using mul_pos hr (norm_pos_iff.2 hv))
    filter_upwards [h3] with ε hε
    have h4 : (T + B ε) v - ν • v = B (ε - ε₁) v := by
      rw [← hv', map_sub]
      simp only [LinearMap.add_apply, LinearMap.sub_apply]
      abel
    obtain ⟨ν', hν, w, hw⟩ := (hT ε).toRegularOperator.exists_eigenvalue_near hv
      ((congrArg _ h4).trans_le ((hC _).trans hε))
    exact ⟨ν', .inr ⟨w, hw⟩, hrV (by rwa [Metric.mem_closedBall, Real.dist_eq])⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  obtain ⟨V, W, hV, hW, hVW⟩ := t2_separation_nhds hxy
  filter_upwards [h1 x hx.1 _ (inter_mem hV (hU.mem_nhds hx.2)),
    h1 y hy.1 _ (inter_mem hW (hU.mem_nhds hy.2))] with ε ⟨x', hx', hx1⟩ ⟨y', hy', hy1⟩
  exact ⟨x', ⟨hx', hx1.2⟩, y', ⟨hy', hy1.2⟩, hVW.ne_of_mem hx1.1 hy1.1⟩

/-- An eigenvalue splits along a term which is no multiple of the inner product on the eigenspace,
and the eigenvalue zero moves along a term which does not vanish there. -/
private theorem eventually_nontrivial_line {ε₀ δ : E} {μ : ℝ} {x y : S}
    (hx : (T + B ε₀) x = μ • x) (hy : (T + B ε₀) y = μ • y) (hxy : μ = 0 ∨ ⟪x, y⟫ = 0)
    (hδ : ⟪B δ x, y⟫ ≠ 0) {U : Set ℝ} (hU : U ∈ 𝓝 μ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (eigenvaluesZero (T + B (ε₀ + t • δ)) ∩ U).Nontrivial := by
  have := (hT ε₀).toRegularOperator.finiteDimensional_ker_sub μ
  have hsym : (B δ).IsSymmetric := fun a b => by
    have e1 := (hT δ).isSymmetric a b
    have e2 := (hT 0).isSymmetric a b
    simp only [map_zero, add_zero, LinearMap.add_apply, inner_add_left, inner_add_right] at e1 e2
    linarith
  have hline (t : ℝ) : T + B (ε₀ + t • δ) = T + B ε₀ + t • B δ := by
    rw [map_add, map_smul, add_assoc]
  -- the branches of the eigenvalue
  have hval (β : ℝ) (hβ : ⟪B δ x, y⟫ ≠ β * ⟪x, y⟫) : ∃ γ, γ ≠ β ∧ ∃ C : ℝ, ∃ ν : ℝ → ℝ, ∀ t,
      |ν t - (μ + t * γ)| ≤ C * t ^ 2 ∧ ν t ∈ eigenvaluesZero (T + B (ε₀ + t • δ)) := by
    by_contra! hne
    refine hβ (inner_apply_eq_of_forall_eigenvalue hsym
      (LinearMap.ker (T + B ε₀ - μ • LinearMap.id)) (fun γ z hz hz0 hzW => ?_)
        (mem_ker_sub_smul_iff.2 hx) (mem_ker_sub_smul_iff.2 hy))
    by_contra hγ
    obtain ⟨C, hC⟩ := (hT ε₀).exists_eigenvalue_line (K := B δ) (fun t => by
      rw [← hline]
      exact (hT _).toRegularOperator) hz0 (mem_ker_sub_smul_iff.1 hz) fun w hw =>
        hzW w (mem_ker_sub_smul_iff.2 hw)
    choose ν hν w hw using hC
    obtain ⟨t, ht⟩ := hne γ hγ C ν
    exact ht (hν t) (.inr ⟨w t, by rw [hline]; exact hw t⟩)
  obtain ⟨γ₁, γ₂, hγ, ⟨C₁, ν₁, h₁⟩, C₂, ν₂, h₂⟩ : ∃ γ₁ γ₂ : ℝ, γ₁ ≠ γ₂ ∧
      (∃ C : ℝ, ∃ ν : ℝ → ℝ, ∀ t, |ν t - (μ + t * γ₁)| ≤ C * t ^ 2 ∧
        ν t ∈ eigenvaluesZero (T + B (ε₀ + t • δ))) ∧
      ∃ C : ℝ, ∃ ν : ℝ → ℝ, ∀ t, |ν t - (μ + t * γ₂)| ≤ C * t ^ 2 ∧
        ν t ∈ eigenvaluesZero (T + B (ε₀ + t • δ)) := by
    obtain ⟨γ, hγ, h⟩ := hval 0 (by rwa [zero_mul])
    rcases hxy with rfl | hxy
    · exact ⟨γ, 0, hγ, h, 0, fun _ => 0, fun t => ⟨by simp, .inl rfl⟩⟩
    · obtain ⟨γ', hγ', h'⟩ := hval γ (by rwa [hxy, mul_zero])
      exact ⟨γ', γ, hγ', h', h⟩
  have hlim {γ C : ℝ} {ν : ℝ → ℝ} (h : ∀ t, |ν t - (μ + t * γ)| ≤ C * t ^ 2) :
      Tendsto ν (𝓝 0) (𝓝 μ) := by
    have e1 : Continuous fun t : ℝ => μ + t * γ := by fun_prop
    have e2 : Continuous fun t : ℝ => C * t ^ 2 := by fun_prop
    simpa using (squeeze_zero_norm h (by simpa using e2.tendsto 0)).add (e1.tendsto 0)
  have e1 : Continuous fun t : ℝ => (C₁ + C₂) * t := by fun_prop
  have e2 : ∀ᶠ t in 𝓝 (0 : ℝ), (C₁ + C₂) * t < |γ₁ - γ₂| :=
    (e1.tendsto 0).eventually_lt_const (by simpa [sub_eq_zero] using hγ)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds e2,
    nhdsWithin_le_nhds (hlim (fun t => (h₁ t).1) hU),
    nhdsWithin_le_nhds (hlim (fun t => (h₂ t).1) hU)] with t ht ht' hU₁ hU₂
  refine ⟨ν₁ t, ⟨(h₁ t).2, hU₁⟩, ν₂ t, ⟨(h₂ t).2, hU₂⟩, fun heq => ?_⟩
  have e3 := abs_le.1 (h₁ t).1
  have e4 := abs_le.1 (h₂ t).1
  have e5 : |γ₁ - γ₂| * t ≤ (C₁ + C₂) * t * t := by
    rw [← abs_of_pos (mem_Ioi.1 ht), ← abs_mul, abs_le, abs_of_pos (mem_Ioi.1 ht)]
    constructor <;> linarith [e3.1, e3.2, e4.1, e4.2]
  exact absurd (le_of_mul_le_mul_right e5 ht) (not_le.2 ht')

/-- **Generic simple spectra.**  Let the solvable operators `T + B ε` depend continuously on `ε` and
commute with `J`, where `J v` is orthogonal to `v`.  At `v` let the terms `B ε` see all vectors
except the multiples of `J v`.  Then for generic `ε` zero is no eigenvalue and the eigenspaces are
spanned by `v` and `J v`. -/
theorem exists_isGδ_simple [CompleteSpace E] (hB : ∀ v, ∃ C : ℝ, ∀ ε, ‖B ε v‖ ≤ C * ‖ε‖)
    (hJ : ∀ v, ⟪J v, v⟫ = 0) (hJT : ∀ ε v, (T + B ε) (J v) = J ((T + B ε) v))
    (hQ : ∀ v w, v ≠ 0 → (∀ ε, ⟪B ε v, w⟫ = 0) → ∃ s : ℝ, w = s • J v) :
    ∃ G : Set E, IsGδ G ∧ Dense G ∧ ∀ ε ∈ G, ∀ (μ : ℝ) (v w : S), v ≠ 0 →
      (T + B ε) v = μ • v → (T + B ε) w = μ • w → μ ≠ 0 ∧ ∃ a b : ℝ, w = a • v + b • J v := by
  have h1 (ε₀ : E) (μ : ℝ) (v w : S) (hv : v ≠ 0) (hv' : (T + B ε₀) v = μ • v)
      (hw' : (T + B ε₀) w = μ • w) (hbad : ¬(μ ≠ 0 ∧ ∃ a b : ℝ, w = a • v + b • J v)) :
      ∃ δ x y, (T + B ε₀) x = μ • x ∧ (T + B ε₀) y = μ • y ∧ (μ = 0 ∨ ⟪x, y⟫ = 0) ∧
        ⟪B δ x, y⟫ ≠ 0 := by
    by_contra! hne
    refine hbad ⟨?_, ?_⟩
    · rintro rfl
      obtain ⟨s, hs⟩ := hQ v v hv fun ε => hne ε v v hv' hv' (.inl rfl)
      refine hv ((inner_self_eq_zero (𝕜 := ℝ)).1 ?_)
      nth_rewrite 1 [hs]
      rw [real_inner_smul_left, hJ, mul_zero]
    · have := FiniteDimensional.span_of_finite ℝ (toFinite {v, J v})
      obtain ⟨p, hp, y, hy, rfl⟩ := (Submodule.span ℝ {v, J v}).exists_add_mem_mem_orthogonal w
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hp
      have h2 := (Submodule.mem_orthogonal _ _).1 hy
      have h3 : (T + B ε₀) y = μ • y := by
        have h4 : (T + B ε₀) (a • v + b • J v) = μ • (a • v + b • J v) := by
          rw [map_add, map_smul, map_smul, hJT, hv', map_smul, smul_add, smul_comm a, smul_comm b]
        rw [map_add, h4, smul_add μ _ y] at hw'
        exact add_left_cancel hw'
      obtain ⟨s, hs⟩ := hQ v y hv fun ε => hne ε v y hv' h3
        (.inr (h2 v (Submodule.subset_span (by simp))))
      have h5 : y = 0 := (inner_self_eq_zero (𝕜 := ℝ)).1 (by
        nth_rewrite 1 [hs]
        rw [real_inner_smul_left, h2 (J v) (Submodule.subset_span (by simp)), mul_zero])
      exact ⟨a, b, by rw [h5, add_zero]⟩
  -- parameters with a bad eigenvalue which is alone between two rational numbers
  set Z : ℚ × ℚ → Set E := fun p => {ε |
    ¬(eigenvaluesZero (T + B ε) ∩ Ioo (p.1 : ℝ) p.2).Nontrivial ∧
    ∃ μ ∈ Ioo (p.1 : ℝ) p.2, ∃ v w, v ≠ 0 ∧ (T + B ε) v = μ • v ∧ (T + B ε) w = μ • w ∧
      ¬(μ ≠ 0 ∧ ∃ a b : ℝ, w = a • v + b • J v)}
  have h2 (p : ℚ × ℚ) : IsNowhereDense (Z p) := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨ε₀, hε₀, -, μ, hμ, v, w, hv, hv', hw', hbad⟩ := mem_closure_iff_nhds.1
      (interior_subset hx) _ (isOpen_interior.mem_nhds hx)
    obtain ⟨δ, x, y, hx, hy, hxy, hδ⟩ := h1 ε₀ μ v w hv hv' hw' hbad
    have e1 : Continuous fun t : ℝ => ε₀ + t • δ := by fun_prop
    have e2 := e1.tendsto 0 (by
      rw [zero_smul, add_zero]
      exact isOpen_interior.mem_nhds hε₀)
    obtain ⟨t, ht, ht'⟩ := ((eventually_nontrivial_line hT hx hy hxy hδ
      (isOpen_Ioo.mem_nhds hμ)).and (nhdsWithin_le_nhds e2)).exists
    obtain ⟨ε, hε, hε'⟩ := mem_closure_iff_nhds.1 (interior_subset ht') _
      (eventually_nontrivial hT hB isOpen_Ioo ht)
    exact hε'.1 hε
  obtain ⟨G, hG, hGδ, hGd⟩ := mem_residual.1 (isMeagre_iUnion fun p => (h2 p).isMeagre)
  refine ⟨G, hGδ, hGd, fun ε hε μ v w hv hv' hw' => ?_⟩
  by_contra hbad
  have := (hT ε).toRegularOperator.finiteDimensional_spectralSubspace (μ - 1) (μ + 1)
  have h3 := ((finite_setOf_eigenspace_ne_bot ((T + B ε).toPMap ⊤) (Icc (μ - 1) (μ + 1))).insert
    0).sdiff (t := {μ})
  obtain ⟨l, r, hμ, hs⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (inter_mem (h3.isClosed.isOpen_compl.mem_nhds (x := μ) (by simp))
      (Icc_mem_nhds (sub_one_lt μ) (lt_add_one μ)))
  obtain ⟨p, hp, hpμ⟩ := exists_rat_btwn hμ.1
  obtain ⟨q, hqμ, hq⟩ := exists_rat_btwn hμ.2
  refine hG hε (mem_iUnion.2 ⟨(p, q), fun hn => ?_, μ, ⟨hpμ, hqμ⟩, v, w, hv, hv', hw', hbad⟩)
  obtain ⟨ν, hν, hνμ⟩ := hn.exists_ne μ
  have h4 := hs ⟨hp.trans hν.2.1, hν.2.2.trans hq⟩
  refine h4.1 ⟨?_, hνμ⟩
  rcases hν.1 with h | ⟨z, hz, hz'⟩
  · exact .inl h
  · exact .inr ⟨h4.2, fun h0 => hz ((Submodule.eq_bot_iff _).1 h0 z
      (mem_eigenspace_toPMap_iff.2 hz'))⟩

end SpectralFlow
