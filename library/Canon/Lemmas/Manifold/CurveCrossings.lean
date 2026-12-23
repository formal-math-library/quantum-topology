/-
Crossings of immersed closed curves in a manifold: transversal double points are isolated, and a
generic family of closed curves has finitely many of them.
-/
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Double points of immersed curves

A family of closed curves in a manifold is generic when every curve is immersed and two branches
through a common point are transversal.  This file proves the local facts behind the finiteness
of the crossings of such a family, in any manifold (boundary and corners allowed, any dimension):

* `HasStrictFDerivAt.exists_nhds_injOn`: a map with injective strict derivative at a point of a
  finite-dimensional space is injective near that point.
* `Manifold.exists_nhds_injOn_of_mfderiv_ne_zero`: a curve is injective near a parameter where its
  differential does not vanish.
* `Manifold.exists_nhds_eq_of_transversal`: two curves that meet with linearly independent tangent
  vectors do not meet again nearby.
* `Manifold.finite_crossings`, `Manifold.finite_crossingParams`: a finite family of periodic
  immersed curves with transversal double points has finitely many double points.
* `Manifold.finite_crossingParams_of_deriv`: the same for curves in a normed space, with `deriv`.

A point of the `i`-th circle is a parameter `s` modulo the period `T`; two parameter points
`(i, s)`, `(j, t)` are the same point of the circles when `i = j` and `s - t` is an integer
multiple of `T`.
-/

open Set Filter Function
open scoped Topology NNReal Manifold ContDiff

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map from a finite-dimensional real normed space whose strict derivative at `a` is injective
is injective on a neighbourhood of `a`. -/
theorem HasStrictFDerivAt.exists_nhds_injOn {f : E → F} {f' : E →L[ℝ] F} {a : E}
    (hf : HasStrictFDerivAt f f' a) (hinj : Injective f') : ∃ U ∈ 𝓝 a, InjOn f U := by
  obtain ⟨K, hK0, hK⟩ := (f' : E →ₗ[ℝ] F).injective_iff_antilipschitz.mp hinj
  have hc : (0 : ℝ) < (K : ℝ)⁻¹ / 2 := by positivity
  have h1 := hf.isLittleO.def hc
  rw [nhds_prod_eq] at h1
  obtain ⟨U, hU, hUU⟩ := (Filter.eventually_prod_self_iff
    (r := fun x y => ‖f x - f y - f' (x - y)‖ ≤ (K : ℝ)⁻¹ / 2 * ‖x - y‖)).mp h1
  refine ⟨U, hU, fun x hx y hy hxy => ?_⟩
  have h2 := hUU x hx y hy
  simp only [hxy, sub_self, zero_sub, norm_neg] at h2
  have h3 : ‖x - y‖ ≤ K * ‖f' (x - y)‖ := by
    have := hK.le_mul_dist x y
    simpa [dist_eq_norm, ← map_sub] using this
  have h4 : ‖x - y‖ ≤ ‖x - y‖ / 2 := by
    calc ‖x - y‖ ≤ K * ‖f' (x - y)‖ := h3
      _ ≤ K * ((K : ℝ)⁻¹ / 2 * ‖x - y‖) := by gcongr
      _ = ‖x - y‖ / 2 := by
        have : (K : ℝ) ≠ 0 := by exact_mod_cast hK0.ne'
        field_simp
  have h5 : ‖x - y‖ = 0 := by
    have := norm_nonneg (x - y)
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp h5)

end Normed

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A curve `γ : ℝ → M` that is `C¹` at `s₀`, read in the preferred chart at the point
`p = γ s₀`, is a `C¹` curve in the model vector space near `s₀`. -/
theorem contDiffAt_extChartAt_comp_curve {γ : ℝ → M} {s₀ : ℝ} {p : M} (hp : γ s₀ = p)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ s₀) : ContDiffAt ℝ 1 (extChartAt I p ∘ γ) s₀ := by
  subst hp
  have h := (contMDiffAt_iff.mp hγ).2
  rw [extChartAt_self_eq, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
  exact h

/-- The differential of a curve `γ : ℝ → M` at `s₀` is the Fréchet derivative of the curve read
in the preferred chart at the point `p = γ s₀`. -/
theorem mfderiv_curve_eq_fderiv {γ : ℝ → M} {s₀ : ℝ} {p : M} (hp : γ s₀ = p)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s₀) :
    (mfderiv 𝓘(ℝ, ℝ) I γ s₀ : ℝ →L[ℝ] E) = fderiv ℝ (extChartAt I p ∘ γ) s₀ := by
  subst hp
  rw [hγ.mfderiv]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, modelWithCornersSelf_coe, range_id,
    fderivWithin_univ, PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id]
  rfl

/-- A non-zero continuous linear map from the real line is injective. -/
theorem clm_real_injective_of_ne_zero {f : ℝ →L[ℝ] E} (h : f ≠ 0) : Injective f := by
  have h1 : f 1 ≠ 0 := by
    intro h0
    apply h
    ext
    simpa using h0
  intro x y hxy
  have h2 : (x - y) • f 1 = 0 := by
    rw [← map_smul, smul_eq_mul, mul_one, map_sub, hxy, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact sub_eq_zero.mp h3
  · exact absurd h3 h1

/-- An immersed curve is locally injective: if the curve `γ : ℝ → M` is `C¹` at `s₀` and its
differential at `s₀` is not zero, then `γ` is injective on a neighbourhood of `s₀`. -/
theorem exists_nhds_injOn_of_mfderiv_ne_zero {γ : ℝ → M} {s₀ : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ s₀) (h : mfderiv 𝓘(ℝ, ℝ) I γ s₀ ≠ 0) :
    ∃ U ∈ 𝓝 s₀, InjOn γ U := by
  have h1 := contDiffAt_extChartAt_comp_curve rfl hγ
  have h2 := h1.hasStrictFDerivAt one_ne_zero
  have h3 := mfderiv_curve_eq_fderiv rfl (hγ.mdifferentiableAt one_ne_zero)
  have hinj : Injective (fderiv ℝ (extChartAt I (γ s₀) ∘ γ) s₀) := by
    rw [← h3]
    exact clm_real_injective_of_ne_zero h
  obtain ⟨U, hU, hinjU⟩ := h2.exists_nhds_injOn hinj
  exact ⟨U, hU, fun x hx y hy hxy => hinjU hx hy (by simp [hxy])⟩

/-- Transversal intersections are isolated: if two curves `γ`, `δ : ℝ → M`, `C¹` at `s₀` and `t₀`,
meet there (`γ s₀ = δ t₀`) with linearly independent tangent vectors, then for `s` near `s₀` and
`t` near `t₀` the equality `γ s = δ t` holds only at `(s₀, t₀)`.  The tangent vectors are the
values of the differentials at `1`, read in the model vector space `E`. -/
theorem exists_nhds_eq_of_transversal {γ δ : ℝ → M} {s₀ t₀ : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ s₀) (hδ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 δ t₀)
    (h : γ s₀ = δ t₀)
    (hli : LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) I γ s₀ (1 : ℝ) : E), (mfderiv 𝓘(ℝ, ℝ) I δ t₀ (1 : ℝ) : E)]) :
    ∃ U ∈ 𝓝 s₀, ∃ V ∈ 𝓝 t₀, ∀ s ∈ U, ∀ t ∈ V, γ s = δ t → s = s₀ ∧ t = t₀ := by
  set p := γ s₀ with hp
  have h1 := (contDiffAt_extChartAt_comp_curve hp.symm hγ).hasStrictFDerivAt one_ne_zero
  have h2 := (contDiffAt_extChartAt_comp_curve h.symm hδ).hasStrictFDerivAt one_ne_zero
  have e1 := mfderiv_curve_eq_fderiv hp.symm (hγ.mdifferentiableAt one_ne_zero)
  have e2 := mfderiv_curve_eq_fderiv h.symm (hδ.mdifferentiableAt one_ne_zero)
  rw [← e1] at h1
  rw [← e2] at h2
  set A : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I γ s₀ with hA
  set B : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I δ t₀ with hB
  have h3 : HasStrictFDerivAt
      (fun q : ℝ × ℝ => (extChartAt I p ∘ γ) q.1 - (extChartAt I p ∘ δ) q.2)
      (A.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) - B.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
      (s₀, t₀) :=
    (h1.comp (s₀, t₀) hasStrictFDerivAt_fst).sub (h2.comp (s₀, t₀) hasStrictFDerivAt_snd)
  have hinj : Injective (A.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) -
      B.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, w⟩ huw
    have h4 : u • A 1 + (-w) • B 1 = 0 := by
      have : A u - B w = 0 := by simpa using huw
      rw [← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_one, map_neg]
      rw [← sub_eq_add_neg]
      exact this
    have h5 := LinearIndependent.pair_iff.mp hli u (-w) h4
    ext
    · exact h5.1
    · simpa using h5.2
  obtain ⟨W, hW, hinjW⟩ := h3.exists_nhds_injOn hinj
  rw [nhds_prod_eq] at hW
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hW
  refine ⟨U, hU, V, hV, fun s hs t ht hst => ?_⟩
  have h6 : ((s, t) : ℝ × ℝ) = (s₀, t₀) := by
    apply hinjW (hUV (mk_mem_prod hs ht))
      (hUV (mk_mem_prod (mem_of_mem_nhds hU) (mem_of_mem_nhds hV)))
    simp only [Function.comp_apply, hst, sub_self]
    rw [← h, sub_self]
  exact ⟨congrArg Prod.fst h6, congrArg Prod.snd h6⟩

/-- Two immersed curves `γ`, `δ` in a Hausdorff manifold meet in finitely many pairs of parameters
of a compact square, provided they meet transversally.  The proposition `same` records whether the
two curves are one and the same `T`-periodic closed curve; in that case the pairs `(s, t)` with
`s - t` an integer multiple of `T` are the same point of the circle and are not counted. -/
theorem finite_crossings_pair [T2Space M] {T : ℝ} {γ δ : ℝ → M} (same : Prop)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (hδ : ContMDiff 𝓘(ℝ, ℝ) I 1 δ)
    (hper : same → γ = δ ∧ Periodic γ T)
    (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0)
    (htrans : ∀ s t, γ s = δ t → ¬ (same ∧ ∃ k : ℤ, s - t = k * T) →
      LinearIndependent ℝ
        ![(mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) : E), (mfderiv 𝓘(ℝ, ℝ) I δ t (1 : ℝ) : E)])
    (a b : ℝ) :
    {q : ℝ × ℝ | q.1 ∈ Icc a b ∧ q.2 ∈ Icc a b ∧ γ q.1 = δ q.2 ∧
      ¬ (same ∧ ∃ k : ℤ, q.1 - q.2 = k * T)}.Finite := by
  set D : Set (ℝ × ℝ) := {q : ℝ × ℝ | γ q.1 = δ q.2 ∧ ¬ (same ∧ ∃ k : ℤ, q.1 - q.2 = k * T)}
    with hD
  have hloc : ∀ q : ℝ × ℝ, ∃ W ∈ 𝓝 q, (W ∩ D).Finite := by
    rintro ⟨s₀, t₀⟩
    by_cases heq : γ s₀ = δ t₀
    · by_cases hsame : same ∧ ∃ k : ℤ, s₀ - t₀ = k * T
      · obtain ⟨hs, k, hk⟩ := hsame
        obtain ⟨rfl, hp⟩ := hper hs
        obtain ⟨U, hU, hinj⟩ := exists_nhds_injOn_of_mfderiv_ne_zero (hγ s₀) (himm s₀)
        have hcont : Continuous fun q : ℝ × ℝ => q.2 + k * T := by fun_prop
        have hW : (Prod.fst ⁻¹' U) ∩ ((fun q : ℝ × ℝ => q.2 + k * T) ⁻¹' U) ∈ 𝓝 (s₀, t₀) := by
          refine inter_mem (continuous_fst.continuousAt.preimage_mem_nhds hU) ?_
          refine hcont.continuousAt.preimage_mem_nhds ?_
          have : t₀ + k * T = s₀ := by linarith
          simpa [this] using hU
        refine ⟨_, hW, ?_⟩
        convert Set.finite_empty
        rw [Set.eq_empty_iff_forall_notMem]
        rintro ⟨s, t⟩ ⟨⟨hsU, htU⟩, hst, hns⟩
        apply hns
        refine ⟨hs, k, ?_⟩
        have h1 : γ (t + k * T) = γ t := hp.int_mul k t
        have h2 : s = t + k * T := hinj hsU htU (by rw [h1]; exact hst)
        simp only at h2 ⊢
        linarith
      · obtain ⟨U, hU, V, hV, hUV⟩ := exists_nhds_eq_of_transversal (hγ s₀) (hδ t₀) heq
          (htrans s₀ t₀ heq hsame)
        refine ⟨U ×ˢ V, prod_mem_nhds hU hV, (Set.finite_singleton (s₀, t₀)).subset ?_⟩
        rintro ⟨s, t⟩ ⟨⟨hsU, htV⟩, hst, -⟩
        obtain ⟨rfl, rfl⟩ := hUV s hsU t htV hst
        rfl
    · have hopen : IsOpen {q : ℝ × ℝ | γ q.1 ≠ δ q.2} :=
        isOpen_ne_fun (hγ.continuous.comp continuous_fst) (hδ.continuous.comp continuous_snd)
      refine ⟨_, hopen.mem_nhds heq, ?_⟩
      convert Set.finite_empty
      rw [Set.eq_empty_iff_forall_notMem]
      rintro ⟨s, t⟩ ⟨hne, hst, -⟩
      exact hne hst
  choose W hW hfin using hloc
  have hK : IsCompact (Icc a b ×ˢ Icc a b : Set (ℝ × ℝ)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨F, -, hF⟩ := hK.elim_nhds_subcover W (fun q _ => hW q)
  refine ((Set.Finite.biUnion F.finite_toSet fun q _ => hfin q)).subset ?_
  rintro ⟨s, t⟩ ⟨hs, ht, hst, hns⟩
  obtain ⟨q, hq, hqW⟩ := mem_iUnion₂.mp (hF (mk_mem_prod hs ht))
  exact mem_iUnion₂.mpr ⟨q, hq, hqW, hst, hns⟩

/-- A finite family `γ i` of `T`-periodic immersed `C^n` curves (`n ≠ 0`) in a Hausdorff manifold,
any two branches of which meet transversally, has finitely many double points with both parameters
in a given segment: the pairs of parameter points `(i, s)`, `(j, t)`, not the same point of the
circles, with `γ i s = γ j t` and `s`, `t` between `a` and `b`, form a finite set. -/
theorem finite_crossings {ι : Type*} [Finite ι] [T2Space M] {T : ℝ} {n : WithTop ℕ∞}
    (hn : n ≠ 0) (γ : ι → ℝ → M)
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I n (γ i)) (hper : ∀ i, Periodic (γ i) T)
    (himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ i) t ≠ 0)
    (htrans : ∀ i j s t, γ i s = γ j t → ¬ (i = j ∧ ∃ k : ℤ, s - t = k * T) →
      LinearIndependent ℝ
        ![(mfderiv 𝓘(ℝ, ℝ) I (γ i) s (1 : ℝ) : E), (mfderiv 𝓘(ℝ, ℝ) I (γ j) t (1 : ℝ) : E)])
    (a b : ℝ) :
    {x : (ι × ℝ) × (ι × ℝ) | x.1.2 ∈ Icc a b ∧ x.2.2 ∈ Icc a b ∧ γ x.1.1 x.1.2 = γ x.2.1 x.2.2 ∧
      ¬ (x.1.1 = x.2.1 ∧ ∃ k : ℤ, x.1.2 - x.2.2 = k * T)}.Finite := by
  have h1 : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I 1 (γ i) := fun i =>
    (hγ i).of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)
  have hpair : ∀ p : ι × ι, {q : ℝ × ℝ | q.1 ∈ Icc a b ∧ q.2 ∈ Icc a b ∧ γ p.1 q.1 = γ p.2 q.2 ∧
      ¬ (p.1 = p.2 ∧ ∃ k : ℤ, q.1 - q.2 = k * T)}.Finite := by
    rintro ⟨i, j⟩
    refine finite_crossings_pair (i = j) (h1 i) (h1 j) ?_ (himm i) (htrans i j) a b
    rintro rfl
    exact ⟨rfl, hper i⟩
  refine (Set.finite_iUnion fun p : ι × ι =>
    (hpair p).image fun q : ℝ × ℝ => ((p.1, q.1), (p.2, q.2))).subset ?_
  rintro ⟨⟨i, s⟩, ⟨j, t⟩⟩ ⟨hs, ht, hst, hns⟩
  exact mem_iUnion.mpr ⟨(i, j), (s, t), ⟨hs, ht, hst, hns⟩, rfl⟩

/-- A finite family `γ i` of immersed `C^n` curves (`n ≠ 0`) of period `T > 0` in a Hausdorff
manifold, any two branches of which meet transversally, has finitely many crossing parameters:
the parameter points `(i, s)` with `0 ≤ s < T` through whose image a second branch passes (there
is a parameter point `(j, t)`, not the same point of the circles, with `γ i s = γ j t`) form a
finite set. -/
theorem finite_crossingParams {ι : Type*} [Finite ι] [T2Space M] {T : ℝ} (hT : 0 < T)
    {n : WithTop ℕ∞} (hn : n ≠ 0) (γ : ι → ℝ → M)
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I n (γ i)) (hper : ∀ i, Periodic (γ i) T)
    (himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ i) t ≠ 0)
    (htrans : ∀ i j s t, γ i s = γ j t → ¬ (i = j ∧ ∃ k : ℤ, s - t = k * T) →
      LinearIndependent ℝ
        ![(mfderiv 𝓘(ℝ, ℝ) I (γ i) s (1 : ℝ) : E), (mfderiv 𝓘(ℝ, ℝ) I (γ j) t (1 : ℝ) : E)]) :
    {x : ι × ℝ | x.2 ∈ Ico 0 T ∧
      ∃ j t, γ x.1 x.2 = γ j t ∧ ¬ (x.1 = j ∧ ∃ k : ℤ, x.2 - t = k * T)}.Finite := by
  refine ((finite_crossings hn γ hγ hper himm htrans 0 T).image Prod.fst).subset ?_
  rintro ⟨i, s⟩ ⟨hs, j, t, hst, hns⟩
  have hmem : toIcoMod hT 0 t ∈ Ico 0 T := by
    have := toIcoMod_mem_Ico hT 0 t
    rwa [zero_add] at this
  have h1 : toIcoMod hT 0 t = t - toIcoDiv hT 0 t • T := (self_sub_toIcoDiv_zsmul hT 0 t).symm
  refine ⟨((i, s), (j, toIcoMod hT 0 t)), ⟨Ico_subset_Icc_self hs,
    Ico_subset_Icc_self hmem, ?_, ?_⟩, rfl⟩
  · have h2 : γ j (t - toIcoDiv hT 0 t • T) = γ j t :=
      (hper j).sub_zsmul_eq (toIcoDiv hT 0 t) (x := t)
    simp only
    rw [h1, h2]
    exact hst
  · rintro ⟨hij, k, hk⟩
    apply hns
    refine ⟨hij, k - toIcoDiv hT 0 t, ?_⟩
    simp only at hk ⊢
    rw [h1] at hk
    push_cast
    rw [zsmul_eq_mul] at hk
    linarith

/-- The crossing parameters of a generic family of closed curves in a normed space, with the
tangent vectors written as `deriv`: a finite family `γ i` of `C^n` curves (`n ≠ 0`) of period
`T > 0` with nowhere vanishing derivative, any two branches of which have linearly independent
tangent vectors where they meet, has finitely many parameter points `(i, s)`, `0 ≤ s < T`,
through whose image a second branch passes. -/
theorem finite_crossingParams_of_deriv {ι : Type*} [Finite ι] {T : ℝ} (hT : 0 < T)
    {n : WithTop ℕ∞} (hn : n ≠ 0) (γ : ι → ℝ → E)
    (hγ : ∀ i, ContDiff ℝ n (γ i)) (hper : ∀ i, Periodic (γ i) T)
    (himm : ∀ i t, deriv (γ i) t ≠ 0)
    (htrans : ∀ i j s t, γ i s = γ j t → ¬ (i = j ∧ ∃ k : ℤ, s - t = k * T) →
      LinearIndependent ℝ ![deriv (γ i) s, deriv (γ j) t]) :
    {x : ι × ℝ | x.2 ∈ Ico 0 T ∧
      ∃ j t, γ x.1 x.2 = γ j t ∧ ¬ (x.1 = j ∧ ∃ k : ℤ, x.2 - t = k * T)}.Finite := by
  have hd : ∀ i t, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (γ i) t (1 : ℝ) : E) = deriv (γ i) t := by
    intro i t
    rw [mfderiv_eq_fderiv]
    rfl
  refine finite_crossingParams (I := 𝓘(ℝ, E)) hT hn γ
    (fun i => contMDiff_iff_contDiff.mpr (hγ i)) hper ?_ ?_
  · intro i t h0
    apply himm i t
    rw [← hd i t, h0]
    rfl
  · intro i j s t hst hns
    rw [hd i s, hd j t]
    exact htrans i j s t hst hns

end Manifold
