import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.LocalClass
import Canon.Other.Proofs.Lemmas.Topology.HomologicalLogarithm
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The local orientation classes of surfaces are indivisible

The boundary of a straight triangle winds once about each of its inner points, while the winding
of any cycle is an integer. So a local orientation simplex of a surface is no proper multiple of
a cycle modulo the chains missing its point.
-/

noncomputable section

open Module Set
open scoped Manifold Topology Real ComplexConjugate

namespace Canon

section Winding

variable {X : Type} [TopologicalSpace X] (a : C(X, {z : ℂ // z ≠ 0}))

/-- The winding of a one-cycle is a multiple of `2 π i`. -/
theorem exists_int_logWinding_eq {z : singularChains X 1} (hz : singularBoundary X 0 z = 0) :
    ∃ n : ℤ, logWinding a z = n * (2 * π * Complex.I) := by
  let P : AddSubgroup ℂ := AddSubgroup.zmultiples (2 * π * Complex.I)
  let ψ : singularChains X 0 →+ ℂ ⧸ P := evalChain fun τ ↦
    ((Complex.log (a (τ (stdSimplex.vertex 0)) : ℂ) : ℂ) : ℂ ⧸ P)
  have h : (QuotientAddGroup.mk' P).comp (logWinding a) = ψ.comp (singularBoundary X 0) :=
    singularChains_addHom_ext fun τ ↦ by
      have hv : ∀ i, ((simplexLog a τ (simplexVertex i) : ℂ) : ℂ ⧸ P) =
          ((Complex.log (a (τ (simplexVertex i)) : ℂ) : ℂ) : ℂ ⧸ P) := fun i ↦ by
        rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
        obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
          ((exp_simplexLog a τ (simplexVertex i)).trans (Complex.exp_log (a _).2).symm)
        exact ⟨n, by rw [hn, zsmul_eq_mul]; ring⟩
      simp only [AddMonoidHom.comp_apply, logWinding, evalChain_toChain, logIncrement,
        QuotientAddGroup.mk'_apply, QuotientAddGroup.mk_sub, hv, singularBoundary_toChain, ψ]
      simp [SingularSimplex.face, simplexVertex, stdSimplex.map_vertex, sub_eq_add_neg]
  have h0 := DFunLike.congr_fun h z
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hz, map_zero, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h0
  obtain ⟨n, hn⟩ := h0
  exact ⟨n, by rw [← hn, zsmul_eq_mul]⟩

/-- A simplex with values on a segment missing the origin has the logarithm of the quotient of
the end values as increment. -/
theorem logWinding_segment {τ : SingularSimplex X 1} {A B : ℂ} (hA : A ≠ 0)
    (hAB : (B / A).im ≠ 0) (hτ : ∀ t, (a (τ t) : ℂ) = (t 0 : ℂ) * A + (t 1 : ℂ) * B) :
    logWinding a τ.toChain = Complex.log (B / A) := by
  have hs : ∀ t : stdSimplex ℝ (Fin 2),
      (t 0 : ℂ) + (t 1 : ℂ) * (B / A) ∈ Complex.slitPlane := fun t ↦ by
    rcases eq_or_ne (t 1) 0 with h | h
    · have h0 : t 0 = 1 := by
        have := stdSimplex.add_eq_one t
        linarith
      simp [h, h0]
    · refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
      simp [h, hAB]
  have hc : ∀ i, Continuous fun t : stdSimplex ℝ (Fin 2) ↦ (t i : ℂ) := fun i ↦
    Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtype_val)
  have hcont : Continuous fun t : stdSimplex ℝ (Fin 2) ↦
      Complex.log A + Complex.log ((t 0 : ℂ) + (t 1 : ℂ) * (B / A)) :=
    continuous_const.add (((hc 0).add ((hc 1).mul continuous_const)).clog hs)
  rw [logWinding, evalChain_toChain, logIncrement_eq a τ ⟨_, hcont⟩ fun t ↦ ?_]
  · simp [simplexVertex]
  · show Complex.exp (_ + _) = _
    rw [Complex.exp_add, Complex.exp_log hA,
      Complex.exp_log (Complex.slitPlane_ne_zero (hs t)), hτ]
    field_simp

end Winding

/-- The turns along the sides of a triangle about an inner point add up to one full turn. -/
theorem natAbs_eq_one_of_triangle {v : Fin 3 → ℂ} {t : Fin 3 → ℝ} (ht : ∀ k, 0 < t k)
    (hsum : ∑ k, (t k : ℂ) * v k = 0) (hind : (conj (v 1 - v 0) * (v 2 - v 0)).im ≠ 0) :
    (v 0 ≠ 0 ∧ (v 1 / v 0).im ≠ 0) ∧ (v 1 ≠ 0 ∧ (v 2 / v 1).im ≠ 0) ∧
      (v 2 / v 0).im ≠ 0 ∧ ∀ n : ℤ, Complex.log (v 2 / v 1) - Complex.log (v 2 / v 0) +
        Complex.log (v 1 / v 0) = n * (2 * π * Complex.I) → n.natAbs = 1 := by
  rw [Fin.sum_univ_three] at hsum
  set A := v 0
  set B := v 1
  set C := v 2
  set X := (conj A * B).im
  set Y := (conj B * C).im
  set Z := (conj C * A).im
  have hd : (conj (B - A) * (C - A)).im = X + Y + Z := by
    simp [X, Y, Z, Complex.mul_im]
    ring
  have hre := congrArg Complex.re hsum
  have him := congrArg Complex.im hsum
  simp at hre him
  have e1 : t 1 * X = t 2 * Z := by
    simp [X, Z, Complex.mul_im]
    linear_combination A.re * him - A.im * hre
  have e2 : t 2 * Y = t 0 * X := by
    simp [X, Y, Complex.mul_im]
    linear_combination B.re * him - B.im * hre
  have hX : X ≠ 0 := fun h ↦ by
    have hZ : Z = 0 := by
      have : t 2 * Z = 0 := by rw [← e1, h, mul_zero]
      exact (mul_eq_zero.1 this).resolve_left (ht 2).ne'
    have hY : Y = 0 := by
      have : t 2 * Y = 0 := by rw [e2, h, mul_zero]
      exact (mul_eq_zero.1 this).resolve_left (ht 2).ne'
    exact hind (by rw [hd, h, hY, hZ]; ring)
  have hsign : (0 < X ∧ 0 < Y ∧ 0 < Z) ∨ (X < 0 ∧ Y < 0 ∧ Z < 0) := by
    rcases hX.lt_or_gt with h | h
    · exact Or.inr ⟨h, by nlinarith [ht 0, ht 2], by nlinarith [ht 1, ht 2]⟩
    · exact Or.inl ⟨h, by nlinarith [ht 0, ht 2], by nlinarith [ht 1, ht 2]⟩
  have hdiv : ∀ {P Q : ℂ}, (conj P * Q).im ≠ 0 →
      P ≠ 0 ∧ 0 < Complex.normSq P ∧ (Q / P).im * Complex.normSq P = (conj P * Q).im :=
    fun {P Q} h ↦ by
      have hP : P ≠ 0 := fun h0 ↦ h (by simp [h0])
      refine ⟨hP, Complex.normSq_pos.2 hP, ?_⟩
      have := (Complex.normSq_pos.2 hP).ne'
      simp [Complex.div_im, Complex.mul_im]
      field_simp
      ring
  obtain ⟨hA, nA, dA⟩ := hdiv (P := A) (Q := B) hX
  obtain ⟨hB, nB, dB⟩ := hdiv (P := B) (Q := C) (by rcases hsign with h | h <;> linarith [h.2.1])
  obtain ⟨hC, nC, dC⟩ := hdiv (P := C) (Q := A) (by rcases hsign with h | h <;> linarith [h.2.2])
  have hZY : (B / A).im ≠ 0 ∧ (C / B).im ≠ 0 ∧ (A / C).im ≠ 0 := by
    rcases hsign with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      exact ⟨fun h ↦ by rw [h, zero_mul] at dA; linarith,
        fun h ↦ by rw [h, zero_mul] at dB; linarith,
        fun h ↦ by rw [h, zero_mul] at dC; linarith⟩
  have hCA : (C / A).im ≠ 0 := fun h ↦ hZY.2.2 (by
    rw [← inv_div, Complex.inv_im, h, neg_zero, zero_div])
  refine ⟨⟨hA, hZY.1⟩, ⟨hB, hZY.2.1⟩, hCA, fun n hn ↦ ?_⟩
  have harg : (C / A).arg ≠ π := fun h ↦ hCA (Complex.arg_eq_pi_iff.1 h).2
  have hlog : Complex.log (A / C) = -Complex.log (C / A) := by
    rw [← inv_div, Complex.log_inv _ harg]
  rw [sub_eq_add_neg, ← hlog] at hn
  have hi : (C / B).arg + (A / C).arg + (B / A).arg = n * (2 * π) := by
    simpa [Complex.log_im] using congrArg Complex.im hn
  have hπ := Real.pi_pos
  rcases hsign with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have hp : ∀ {w : ℂ}, 0 < w.im → 0 < w.arg ∧ w.arg < π := fun {w} h ↦
      ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h.le) fun h0 ↦
          h.ne' (Complex.arg_eq_zero_iff.1 h0.symm).2,
        lt_of_le_of_ne (Complex.arg_le_pi w) fun h0 ↦ h.ne' (Complex.arg_eq_pi_iff.1 h0).2⟩
    have a1 := hp (pos_of_mul_pos_left (h1.trans_eq dA.symm) nA.le)
    have a2 := hp (pos_of_mul_pos_left (h2.trans_eq dB.symm) nB.le)
    have a3 := hp (pos_of_mul_pos_left (h3.trans_eq dC.symm) nC.le)
    have l1 : (0 : ℝ) < n := pos_of_mul_pos_left (b := 2 * π)
      (by linarith only [hi, a1, a2, a3]) (by linarith)
    have l2 : (n : ℝ) * π < 2 * π := by linarith only [hi, a1, a2, a3, hπ]
    have l1' : 0 < n := by exact_mod_cast l1
    have l2' : n < 2 := by exact_mod_cast lt_of_mul_lt_mul_right l2 hπ.le
    omega
  · have hp : ∀ {w : ℂ}, w.im < 0 → w.arg < 0 ∧ -π < w.arg := fun {w} h ↦
      ⟨Complex.arg_neg_iff.2 h, Complex.neg_pi_lt_arg w⟩
    have a1 := hp (neg_of_mul_neg_left (dA.trans_lt h1) nA.le)
    have a2 := hp (neg_of_mul_neg_left (dB.trans_lt h2) nB.le)
    have a3 := hp (neg_of_mul_neg_left (dC.trans_lt h3) nC.le)
    have l1 : (n : ℝ) < 0 := neg_of_mul_neg_left (b := 2 * π)
      (by linarith only [hi, a1, a2, a3]) (by linarith)
    have l2 : (-2 : ℝ) * π < n * π := by linarith only [hi, a1, a2, a3, hπ]
    have l1' : n < 0 := by exact_mod_cast l1
    have l2' : (-2 : ℤ) < n := by exact_mod_cast lt_of_mul_lt_mul_right l2 hπ.le
    omega

section Divisibility

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace H F]
  {I : ModelWithCorners ℝ E H} [IsManifold I 1 F] {o : ManifoldOrientation I F}

/-- On a surface the local orientation class at a point is no proper multiple of the class of a
cycle away from the point. -/
theorem natAbs_eq_one_of_isNullAway (hE : finrank ℝ E = 2) {q : F} {c y : singularChains F 2}
    (hc : HasLocalOrientationClass o q c) (hy : IsCycleAway {q} y) {k : ℤ}
    (h : IsNullAway {q} (c - k • y)) : k.natAbs = 1 := by
  obtain ⟨σ, s, hσl, hcσ⟩ := hc
  have hsk : IsNullAway {q} (s • σ.toChain - k • y) := by
    have := h.sub hcσ
    rwa [sub_sub_sub_cancel_left] at this
  obtain ⟨hE', v, hv, ⟨t, ht, hp⟩, hσ, hs⟩ := hσl
  set φ := extChartAt I q with hφ
  have hind : LinearIndependent ℝ (simplexEdges v) := by
    obtain ⟨b, ε, -, hsign⟩ := exists_basis_isPositiveFrame (m := 1) (o.orient q) hE'
    refine linearIndependent_of_det_ne_zero b fun h0 ↦ ?_
    rcases hs with ⟨-, h1⟩ | ⟨-, h1⟩
    · simpa [h0] using (hsign (simplexEdges v)).1.1 h1
    · simpa [h0] using (hsign (simplexEdges v)).2.1 h1
  have hs1 : s.natAbs = 1 := by rcases hs with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  let L : E ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq (by rw [hE, Complex.finrank_real_complex])
  let U : Set F := φ.source
  have hqU : q ∈ U := mem_extChartAt_source q
  have hU : IsOpen U := isOpen_extChartAt_source q
  let P : Set U := {u | (u : F) ≠ q}
  let a : C(P, {z : ℂ // z ≠ 0}) :=
    ⟨fun u ↦ ⟨L (φ u.1.1 - φ q), fun h0 ↦ u.2 (φ.injOn u.1.2 hqU
      (sub_eq_zero.1 (L.map_eq_zero_iff.1 h0)))⟩,
      (L.continuous.comp (((continuousOn_extChartAt q).comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun u ↦ u.1.2).sub
          continuous_const)).subtype_mk _⟩
  have hmem : ∀ x : stdSimplex ℝ (Fin 3), straightSimplex v x ∈ φ.target := fun x ↦
    hv (straightSimplex_mem (convex_convexHull ℝ _)
      (fun k ↦ subset_convexHull ℝ _ (mem_range_self k)) x)
  have hσU : ∀ x, σ x ∈ U := fun x ↦ by
    rw [hσ]; exact φ.map_target (hmem x)
  let σ' : SingularSimplex U 2 := ⟨fun x ↦ ⟨σ x, hσU x⟩, σ.continuous.subtype_mk _⟩
  have hφσ : ∀ x, φ (σ x) = straightSimplex v x := fun x ↦ by
    rw [hσ]; exact φ.right_inv (hmem x)
  have hface : ∀ i, range (σ'.face i) ⊆ P := by
    rintro i _ ⟨x, rfl⟩
    intro h0
    refine straightSimplex_ne_of_interior hind ht (t := stdSimplex.map i.succAbove x) ?_ ?_
    · exact ⟨i, by
        simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]⟩
    · rw [← hφσ]
      exact (congrArg φ h0).trans hp.symm
  let f : Fin 3 → SingularSimplex P 1 := fun i ↦
    ⟨fun x ↦ ⟨σ'.face i x, hface i ⟨x, rfl⟩⟩, (σ'.face i).continuous.subtype_mk _⟩
  let b := ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • (f i).toChain
  have hb : pushChain (subtypeInclusion P) 1 b = singularBoundary U 1 σ'.toChain := by
    rw [singularBoundary_toChain]
    simp only [b, map_sum, map_zsmul, pushChain_toChain]
    rfl
  -- the winding of the boundary of the triangle
  let w : Fin 3 → ℂ := fun i ↦ L (v i - φ q)
  have hsum : ∑ i, (t i : ℂ) * w i = 0 := by
    have : ∑ i, t i • (v i - φ q) = 0 := by
      rw [Finset.sum_congr rfl fun i _ ↦ smul_sub _ _ _, Finset.sum_sub_distrib, ← Finset.sum_smul,
        stdSimplex.sum_eq_one, one_smul, hp, sub_self]
    have := congrArg L this
    simpa [w, Complex.real_smul] using this
  have hdet : (conj (w 1 - w 0) * (w 2 - w 0)).im ≠ 0 := fun h0 ↦ by
    have e : ∀ i : Fin 2, w i.succ - w 0 = L (simplexEdges v i) := fun i ↦ by
      simp [w, simplexEdges, map_sub]
    have e0 := e 0
    have e1 := e 1
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at e0 e1
    rw [e0, e1] at h0
    set u := L (simplexEdges v 0)
    set u' := L (simplexEdges v 1)
    have hu : u ≠ 0 := fun hu ↦ hind.ne_zero 0 (L.map_eq_zero_iff.1 hu)
    have hn := Complex.normSq_pos.2 hu
    have hr : ((conj u * u').re / Complex.normSq u) • u = u' := by
      have hc : ((conj u * u').re : ℂ) = conj u * u' := Complex.ext (by simp) (by simp [h0])
      rw [Complex.real_smul, Complex.ofReal_div, hc, Complex.normSq_eq_conj_mul_self]
      have : conj u ≠ 0 := by simpa using hu
      field_simp
    have := LinearIndependent.eq_zero_of_pair (x := simplexEdges v 0) (y := simplexEdges v 1)
      (s := (conj u * u').re / Complex.normSq u) (t := -1) ?_ ?_
    · norm_num at this
    · convert hind using 1
      funext i
      fin_cases i <;> rfl
    · apply L.injective
      rw [map_add, map_smul, map_smul, map_zero, hr]
      simp [u']
  obtain ⟨⟨h0, h10⟩, ⟨h1, h21⟩, h20, hn⟩ := natAbs_eq_one_of_triangle ht hsum hdet
  have haf : ∀ i x, (a (f i x) : ℂ) =
      (x 0 : ℂ) * w (i.succAbove 0) + (x 1 : ℂ) * w (i.succAbove 1) := fun i x ↦ by
    show L (φ (σ (stdSimplex.map i.succAbove x)) - φ q) = _
    rw [hφσ, ← straightSimplex_comp v i.succAbove, straightSimplex_apply, Fin.sum_univ_two,
      Function.comp_apply, Function.comp_apply]
    have hx := stdSimplex.add_eq_one x
    rw [show (x 0 • v (i.succAbove 0) + x 1 • v (i.succAbove 1)) - φ q =
        x 0 • (v (i.succAbove 0) - φ q) + x 1 • (v (i.succAbove 1) - φ q) by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hx, one_smul]]
    simp [w, map_add, map_smul, Complex.real_smul]
  have hW : logWinding a b = Complex.log (w 2 / w 1) - Complex.log (w 2 / w 0) +
      Complex.log (w 1 / w 0) := by
    simp only [b, Fin.sum_univ_three, map_add, map_zsmul]
    rw [logWinding_segment a h1 h21 fun x ↦ by simpa using haf 0 x,
      logWinding_segment a h0 h20 fun x ↦ by simpa [Fin.succAbove, Fin.lt_def] using haf 1 x,
      logWinding_segment a h0 h10 fun x ↦ by simpa [Fin.succAbove, Fin.lt_def] using haf 2 x]
    simp [sub_eq_add_neg]
  -- both classes inside the chart
  obtain ⟨y', hy'c, hy'⟩ := exists_pushChain_isNullAway_sub (U := U) isClosed_singleton
    (singleton_subset_iff.2 (by rwa [hU.interior_eq])) hy
  have hPc : P ⊆ ((Subtype.val : U → F) ⁻¹' {q})ᶜ := fun u hu ↦ hu
  have hbd : singularBoundary U 1 σ'.toChain ∈ chainsWithin P 1 := by
    rw [← hb]
    exact pushChain_mem _ (fun u ↦ u.2) b
  have hz : IsCycleAway ((Subtype.val : U → F) ⁻¹' {q}) (s • σ'.toChain - k • y') := by
    rw [isCycleAway_succ, map_sub, map_zsmul, map_zsmul]
    exact sub_mem (zsmul_mem (chainsWithin_mono hPc hbd) _)
      (zsmul_mem (isCycleAway_succ.1 hy'c) _)
  obtain ⟨d, hd⟩ := IsNullAway.of_pushChain isClosed_singleton
    (singleton_subset_iff.2 (by rwa [hU.interior_eq])) hz (by
      rw [map_sub, map_zsmul, map_zsmul, pushChain_toChain]
      obtain ⟨e, he⟩ := hy'
      obtain ⟨g, hg⟩ := hsk
      refine ⟨g + k • e, ?_⟩
      have := add_mem hg (zsmul_mem he k)
      rw [map_add, map_zsmul]
      convert this using 1
      rw [zsmul_sub, zsmul_sub]
      show s • σ.toChain - _ - _ = _
      abel)
  have hy'b : singularBoundary U 1 y' ∈ chainsWithin P 1 :=
    chainsWithin_mono (fun u hu ↦ hu) (isCycleAway_succ.1 hy'c)
  obtain ⟨r, hr⟩ : ∃ r, s • b - k • chainRestriction P 1 (singularBoundary U 1 y') =
      singularBoundary P 1 r := by
    refine ⟨chainRestriction P 2 (s • σ'.toChain - k • y' - singularBoundary U 2 d), ?_⟩
    refine pushChain_subtypeInclusion_injective _ ?_
    rw [pushChain_singularBoundary,
      pushChain_chainRestriction (A := P) (chainsWithin_mono (fun u hu ↦ hu) hd),
      map_sub, map_zsmul, map_zsmul, hb, pushChain_chainRestriction hy'b]
    simp only [map_sub, map_zsmul, singularBoundary_boundary, sub_zero]
  obtain ⟨m, hm⟩ := exists_int_logWinding_eq a
    (z := chainRestriction P 1 (singularBoundary U 1 y')) (by
      refine pushChain_subtypeInclusion_injective _ ?_
      rw [pushChain_singularBoundary, pushChain_chainRestriction hy'b,
        singularBoundary_boundary, map_zero])
  obtain ⟨n, hn'⟩ := exists_int_logWinding_eq a (z := b) (by
    refine pushChain_subtypeInclusion_injective _ ?_
    rw [pushChain_singularBoundary, hb, singularBoundary_boundary, map_zero])
  have hn1 := hn n (hW.symm.trans hn')
  have key := congrArg (logWinding a) hr
  rw [logWinding_boundary, map_sub, map_zsmul, map_zsmul, hm, hn', zsmul_eq_mul, zsmul_eq_mul,
    ← mul_assoc, ← mul_assoc, sub_eq_zero] at key
  have key' : s * n = k * m := by
    have : ((s : ℂ) * n) = k * m :=
      mul_right_cancel₀ (b := 2 * (π : ℂ) * Complex.I) (by simp [Real.pi_ne_zero])
        (by linear_combination key)
    exact_mod_cast this
  have := congrArg Int.natAbs key'
  rw [Int.natAbs_mul, Int.natAbs_mul, hs1, hn1, one_mul] at this
  exact Nat.eq_one_of_mul_eq_one_right this.symm

end Divisibility

end Canon

end
