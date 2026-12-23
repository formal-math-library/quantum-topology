import Canon.Lemmas.VonNeumann.ConjugateBimodule.Construction
import Canon.Lemmas.VonNeumann.AdjunctionTriangle

/-!
# The conjugate bimodule is adjoint

For an `M`-`N`-bimodule `X` with an expectation as in `IndexExpectation`, the counit is
`ξ ⊠ (ζ, w) ↦ E (ξ ∘ ζ⋆) w` and the adjoint of the unit is `(ξ, ·) ⊠ x ↦ ξ⋆ x`.  The first is a
contraction by the inequality of Schwarz and the second is bounded by the complete inequality.
The operators of the two triangle equations are adjoints of creation operators, and the vectors
`(ξ, ·)` are all the bounded vectors of the conjugate bimodule.

## Main results

* `VonNeumannAlgebra.Bimodule.IndexExpectation.nonempty_adjunction`: the conjugate bimodule is an
  adjoint.
* `VonNeumannAlgebra.Bimodule.IndexExpectation.isDualizable`: such a bimodule is dualizable.
* `VonNeumannAlgebra.Bimodule.isDualizable_of_expectation`: the same from an expectation.
-/

universe u

open CategoryTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace VonNeumannAlgebra

open StandardForm

variable {H K : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

namespace Bimodule.IndexExpectation

variable {X : Bimodule M N} (D : X.IndexExpectation) (S : StandardForm M) {T : StandardForm N}

/-- `conjVector` as a conjugate-linear map. -/
def conjVectorₗ : T.boundedVectors X →ₗ⋆[ℂ] S.boundedVectors (D.conjugate T S) where
  toFun := D.conjVector S
  map_add' ξ ζ := Subtype.ext (ContinuousLinearMap.ext fun w => D.vec_add S ξ ζ w)
  map_smul' c ξ := Subtype.ext (ContinuousLinearMap.ext fun w => D.vec_smul S c ξ w)

/-- `M` acts on `conjVector` through the left action on `X`. -/
theorem conjVector_comp_rep (ξ : T.boundedVectors X) (m : M.toStarSubalgebra) :
    (D.conjVector S ξ).1 ∘L S.rep m = (D.conjVector S (T.boundedVectorsComp (X.left (star m))
      (ConnesFusion.left_comp_right X (star m)) ξ)).1 := by
  refine ContinuousLinearMap.ext fun w => D.eq_of_inner_vec S fun ζ v => ?_
  rw [ContinuousLinearMap.comp_apply, conjVector_apply, conjVector_apply, inner_vec, inner_vec,
    D.pair_mul_left (ζ' := T.boundedVectorsComp (X.left (star m)) _ ξ) rfl, star_star, map_mul,
    mul_apply_eq_comp]

/-- The ranges of the vectors `conjVector` span a dense subspace. -/
theorem dense_span_conjVector :
    Dense (Submodule.span ℂ {y | ∃ η ∈ LinearMap.range (D.conjVectorₗ (T := T) S), ∃ v,
      (η : S.space →L[ℂ] (D.conjugate T S).space) v = y} : Set (D.conjugate T S).space) := by
  refine Dense.mono ?_ (D.denseRange_total T S)
  rintro _ ⟨f, rfl⟩
  rw [SetLike.mem_coe, total_eq_sum]
  exact Submodule.sum_mem _ fun ξ _ => Submodule.subset_span ⟨_, ⟨ξ, rfl⟩, f ξ, rfl⟩

/-- Every bounded vector of the conjugate bimodule is a pointwise limit of a bounded family of
vectors `conjVector`. -/
theorem exists_approx_conjVector (η : S.boundedVectors (D.conjugate T S)) :
    ∃ d : Finset S.space × ℕ → T.boundedVectors X,
      (∀ i, ‖(D.conjVector S (d i)).1‖ ≤ ‖η.1‖) ∧
        ∀ v, Tendsto (fun i => (D.conjVector S (d i)).1 v) atTop (𝓝 (η.1 v)) := by
  classical
  have hex : ∀ i : Finset S.space × ℕ, ∃ d : T.boundedVectors X,
      ‖(D.conjVector S d).1‖ ≤ ‖η.1‖ ∧
        ∀ v ∈ i.1, ‖(D.conjVector S d).1 v - η.1 v‖ < 1 / (i.2 + 1) := by
    intro i
    obtain ⟨n, θ, η', hθ, h1, h2⟩ := exists_sum_comp_adjoint_of_dense S (D.conjugate T S) _
      (D.dense_span_conjVector S) (fun v : i.1 => η.1 v)
      (show (0 : ℝ) < 1 / (i.2 + 1) by positivity)
    choose ζ hζ using hθ
    refine ⟨∑ k, T.boundedVectorsComp (X.left (star (innerN (η' k) η)))
      (ConnesFusion.left_comp_right X _) (ζ k), ?_⟩
    have he : (D.conjVectorₗ S (∑ k, T.boundedVectorsComp (X.left (star (innerN (η' k) η)))
        (ConnesFusion.left_comp_right X _) (ζ k))).1 =
        (∑ k, (θ k).1 ∘L ContinuousLinearMap.adjoint (η' k).1) ∘L η.1 := by
      rw [map_sum, AddSubmonoidClass.coe_finsetSum, ContinuousLinearMap.finsetSum_comp]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ContinuousLinearMap.comp_assoc, ← rep_innerN, ← hζ k]
      exact (D.conjVector_comp_rep S (ζ k) _).symm
    refine ⟨?_, fun v hv => ?_⟩
    · show ‖(D.conjVectorₗ S _).1‖ ≤ _
      rw [he]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) h1)
    · show ‖(D.conjVectorₗ S _).1 v - _‖ < _
      rw [he]
      exact h2 ⟨v, hv⟩
  choose d hd1 hd2 using hex
  refine ⟨d, hd1, fun v => Metric.tendsto_nhds.2 fun r hr => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
  filter_upwards [eventually_ge_atTop (({v} : Finset S.space), m)] with i hi
  rw [dist_eq_norm]
  refine (hd2 i v (hi.1 (Finset.mem_singleton_self v))).trans (lt_of_le_of_lt ?_ hm)
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact_mod_cast Nat.add_le_add_right hi.2 1

/-- Elementary tensors of limits of vectors `conjVector` are limits. -/
theorem tendsto_tmul_conjVector (YX : RelativeTensorProduct S (D.conjugate T S) X)
    {η : S.boundedVectors (D.conjugate T S)} {d : Finset S.space × ℕ → T.boundedVectors X}
    (hd : ∀ i, ‖(D.conjVector S (d i)).1‖ ≤ ‖η.1‖)
    (hlim : ∀ v, Tendsto (fun i => (D.conjVector S (d i)).1 v) atTop (𝓝 (η.1 v)))
    (x : X.space) :
    Tendsto (fun i => YX.tmul (D.conjVector S (d i)) x) atTop (𝓝 (YX.tmul η x)) := by
  refine tendsto_sub_nhds_zero_iff.1 ((YX.tendsto_tmul_zero
    (fun i => D.conjVector S (d i) - η) (r := 2 * ‖η.1‖) (fun i => ?_) (fun v => ?_) x).congr
      fun i => LinearMap.map_sub₂ YX.tmulₗ _ _ _)
  · exact (norm_sub_le _ _).trans (by linarith [hd i])
  · exact tendsto_sub_nhds_zero_iff.2 (hlim v)

/-- **The counit.** -/
theorem exists_counit (XY : RelativeTensorProduct T X (D.conjugate T S)) :
    ∃ r : XY.toBimodule ⟶ S.toBimodule, ∀ ξ : T.boundedVectors X,
      r.toCLM ∘L XY.creation ξ = ContinuousLinearMap.adjoint (D.conjVector S ξ).1 := by
  classical
  let e : (T.boundedVectors X × T.boundedVectors X →₀ S.space) →ₗ[ℂ] XY.toBimodule.space :=
    Finsupp.lsum ℂ fun p => XY.tmulₗ p.1 ∘ₗ D.vec S p.2
  let g : (T.boundedVectors X × T.boundedVectors X →₀ S.space) →ₗ[ℂ] S.space :=
    Finsupp.lsum ℂ fun p => (S.rep (D.pair p.1 p.2) : S.space →ₗ[ℂ] S.space)
  have hd : DenseRange e := by
    refine Dense.mono (s₁ := (Submodule.span ℂ (Set.range fun p : T.boundedVectors X ×
      (D.conjugate T S).space => XY.tmul p.1 p.2)).topologicalClosure) ?_ ?_ |>.of_closure
    · have hR : (LinearMap.range e).topologicalClosure.carrier = closure (Set.range e) := rfl
      rw [← hR]
      refine Submodule.topologicalClosure_minimal _ ?_
        (Submodule.isClosed_topologicalClosure _)
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨ξ, y⟩, rfl⟩
      show XY.creation ξ y ∈ (LinearMap.range e).topologicalClosure
      refine (D.denseRange_total T S).induction_on y
        ((Submodule.isClosed_topologicalClosure _).preimage (XY.creation ξ).continuous) fun f => ?_
      rw [total_eq_sum, map_sum]
      refine Submodule.sum_mem _ fun ζ _ => Submodule.le_topologicalClosure _
        ⟨Finsupp.single (ξ, ζ) (f ζ), ?_⟩
      exact Finsupp.lsum_single ℂ _ (ξ, ζ) (f ζ)
    · exact XY.dense_span.mono (Submodule.le_topologicalClosure _)
  have hg : ∀ f, ‖g f‖ ≤ 1 * ‖e f‖ := fun f => by
    rw [one_mul]
    simp only [e, g, Finsupp.lsum_apply, Finsupp.sum, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe]
    rw [← Finset.sum_coe_sort f.support fun p => S.rep (D.pair p.1 p.2) (f p),
      ← Finset.sum_coe_sort f.support fun p => XY.tmulₗ p.1 (D.vec S p.2 (f p))]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    refine (D.norm_sum_expect_sq_le S.rep (fun p : f.support => outer p.1.1 p.1.2)
      fun p => f p).trans_eq ?_
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex]
    simp only [sum_inner, inner_sum]
    refine congrArg Complex.re ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    show _ = ⟪XY.tmul p.1.1 (D.vec S p.1.2 (f p)), XY.tmul q.1.1 (D.vec S q.1.2 (f q))⟫_ℂ
    rw [XY.inner_tmul]
    refine Eq.trans ?_ (congrArg (fun z => ⟪D.vec S p.1.2 (f p), z⟫_ℂ)
      (D.leftRep_vec T S (innerN p.1.1 q.1.1) q.1.2 (f q))).symm
    rw [inner_vec]
    refine congrArg (fun a => ⟪f p, S.rep (D.expect a) (f q)⟫_ℂ) (Subtype.ext ?_)
    show star (p.1.1.1 ∘L ContinuousLinearMap.adjoint p.1.2.1) *
      (q.1.1.1 ∘L ContinuousLinearMap.adjoint q.1.2.1) = _
    rw [coe_outer, coe_starAct, ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.star_eq_adjoint (T.rep _), ← map_star, star_star, rep_innerN,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.mul_def]
    simp only [ContinuousLinearMap.comp_assoc]
  set R := g.extendOfNorm e
  have hR : ∀ ξ ζ w, R (XY.tmul ξ (D.vec S ζ w)) = S.rep (D.pair ξ ζ) w := fun ξ ζ w => by
    have h := LinearMap.extendOfNorm_eq hd ⟨1, hg⟩ (Finsupp.single (ξ, ζ) w)
    simp only [e, g, Finsupp.lsum_single] at h
    exact h
  have hext : ∀ {A B : XY.toBimodule.space →L[ℂ] S.space},
      (∀ ξ ζ w, A (XY.tmul ξ (D.vec S ζ w)) = B (XY.tmul ξ (D.vec S ζ w))) → A = B :=
    fun {A B} h => XY.ext_tmul fun ξ y => DFunLike.congr_fun
      (D.ext_vec S (A := A ∘L XY.creation ξ) (B := B ∘L XY.creation ξ) fun ζ w => h ξ ζ w) y
  refine ⟨⟨R, fun m => hext fun ξ ζ w => ?_, fun m => hext fun ξ ζ w => ?_⟩,
    fun ξ => D.ext_vec S fun ζ w => ?_⟩
  · show R (XY.toBimodule.left m (XY.tmul ξ (D.vec S ζ w))) =
      S.rep m (R (XY.tmul ξ (D.vec S ζ w)))
    rw [XY.left_tmul_comp, hR, hR]
    show S.rep (D.pair (T.boundedVectorsComp (X.left m) _ ξ) ζ) w =
      S.rep m (S.rep (D.pair ξ ζ) w)
    rw [D.pair_left_mul (ξ := ξ) (m := m) rfl, map_mul, mul_apply_eq_comp]
  · show R ((XY.toBimodule.right m).unop (XY.tmul ξ (D.vec S ζ w))) =
      (S.right m).unop (R (XY.tmul ξ (D.vec S ζ w)))
    rw [XY.tmul_right]
    show R (XY.tmul ξ ((D.rightRep T S m).unop (D.vec S ζ w))) =
      (S.right m).unop (R (XY.tmul ξ (D.vec S ζ w)))
    rw [rightRep_vec, hR, hR]
    exact DFunLike.congr_fun (S.toBimodule.left_right_comm _ m) w
  · show R (XY.tmul ξ (D.vec S ζ w)) = _
    rw [hR, ← D.innerN_conjVector S ξ ζ, rep_innerN]
    rfl

/-- **The unit**, through its adjoint. -/
theorem exists_adjointUnit (YX : RelativeTensorProduct S (D.conjugate T S) X) :
    ∃ q : YX.toBimodule ⟶ T.toBimodule, ∀ ξ : T.boundedVectors X,
      q.toCLM ∘L YX.creation (D.conjVector S ξ) = ContinuousLinearMap.adjoint ξ.1 := by
  classical
  let e : (T.boundedVectors X →₀ X.space) →ₗ[ℂ] YX.toBimodule.space :=
    Finsupp.lsum ℂ fun ξ => YX.tmulₗ (D.conjVector S ξ)
  let g : (T.boundedVectors X →₀ X.space) →ₗ[ℂ] T.space :=
    Finsupp.lsum ℂ fun ξ =>
      (ContinuousLinearMap.adjoint ξ.1 : X.space →ₗ[ℂ] T.space)
  have hd : DenseRange e := by
    refine Dense.mono (s₁ := (Submodule.span ℂ (Set.range fun p : S.boundedVectors
      (D.conjugate T S) × X.space => YX.tmul p.1 p.2)).topologicalClosure) ?_ ?_ |>.of_closure
    · have hR : (LinearMap.range e).topologicalClosure.carrier = closure (Set.range e) := rfl
      rw [← hR]
      refine Submodule.topologicalClosure_minimal _ ?_
        (Submodule.isClosed_topologicalClosure _)
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨η, x⟩, rfl⟩
      obtain ⟨d, hd, hlim⟩ := D.exists_approx_conjVector S η
      exact mem_closure_of_tendsto (D.tendsto_tmul_conjVector S YX hd hlim x)
        (Eventually.of_forall fun i =>
          ⟨Finsupp.single (d i) x, Finsupp.lsum_single ℂ _ (d i) x⟩)
    · exact YX.dense_span.mono (Submodule.le_topologicalClosure _)
  have hg : ∀ f, ‖g f‖ ≤ Real.sqrt D.const * ‖e f‖ := fun f => by
    simp only [e, g, Finsupp.lsum_apply, Finsupp.sum, ContinuousLinearMap.coe_coe]
    rw [← Finset.sum_coe_sort f.support fun ξ => ContinuousLinearMap.adjoint ξ.1 (f ξ),
      ← Finset.sum_coe_sort f.support fun ξ => YX.tmulₗ (D.conjVector S ξ) (f ξ)]
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt D.const_pos.le]
    refine (D.norm_sum_adjoint_sq_le (fun ξ : f.support => ξ.1) fun ξ => f ξ).trans_eq ?_
    congr 1
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex]
    simp only [sum_inner, inner_sum]
    refine congrArg Complex.re ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    show _ = ⟪YX.tmul (D.conjVector S p.1) (f p), YX.tmul (D.conjVector S q.1) (f q)⟫_ℂ
    rw [YX.inner_tmul, innerN_conjVector]
  set Q := g.extendOfNorm e
  have hQ : ∀ ξ x, Q (YX.tmul (D.conjVector S ξ) x) = ContinuousLinearMap.adjoint ξ.1 x :=
    fun ξ x => by
      have h := LinearMap.extendOfNorm_eq hd ⟨_, hg⟩ (Finsupp.single ξ x)
      simp only [e, g, Finsupp.lsum_single] at h
      exact h
  have hext : ∀ {A B : YX.toBimodule.space →L[ℂ] T.space},
      (∀ ξ x, A (YX.tmul (D.conjVector S ξ) x) = B (YX.tmul (D.conjVector S ξ) x)) → A = B :=
    fun {A B} h => DFunLike.coe_injective <| hd.equalizer A.continuous B.continuous <| funext
      fun f => by
        simp only [Function.comp_apply, e, Finsupp.lsum_apply, Finsupp.sum, map_sum]
        exact Finset.sum_congr rfl fun ξ _ => h ξ _
  refine ⟨⟨Q, fun n => hext fun ξ x => ?_, fun n => hext fun ξ x => ?_⟩,
    fun ξ => ContinuousLinearMap.ext fun x => hQ ξ x⟩
  · show Q (YX.toBimodule.left n (YX.tmul (D.conjVector S ξ) x)) =
      T.rep n (Q (YX.tmul (D.conjVector S ξ) x))
    rw [YX.left_tmul n (D.conjVector S ξ) (D.conjVector S (starAct n ξ)) x
      (ContinuousLinearMap.ext fun w => (D.leftRep_vec T S n ξ w).symm), hQ, hQ, coe_starAct,
      ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.star_eq_adjoint (T.rep _),
      ← map_star, star_star]
    rfl
  · show Q ((YX.toBimodule.right n).unop (YX.tmul (D.conjVector S ξ) x)) =
      (T.right n).unop (Q (YX.tmul (D.conjVector S ξ) x))
    rw [YX.tmul_right, hQ, hQ]
    exact DFunLike.congr_fun (adjoint_comp_right (X := T.toBimodule)
      (mem_boundedVectors.1 ξ.2) n) x

/-- The bounded vectors `conjVector` exhaust those of the conjugate bimodule: the inverse sends
`η` to the adjoint of the operator `x ↦ q (η ⊠ x)`. -/
theorem exists_eq_conjVector {YX : RelativeTensorProduct S (D.conjugate T S) X}
    {q : YX.toBimodule ⟶ T.toBimodule}
    (hq : ∀ ξ : T.boundedVectors X,
      q.toCLM ∘L YX.creation (D.conjVector S ξ) = ContinuousLinearMap.adjoint ξ.1)
    (η : S.boundedVectors (D.conjugate T S)) : ∃ ζ, D.conjVector S ζ = η := by
  have hc : ∀ y, (q.toCLM ∘L YX.creation η) ∘L (X.right y).unop =
      (T.right y).unop ∘L (q.toCLM ∘L YX.creation η) := fun y => by
    rw [ContinuousLinearMap.comp_assoc, YX.creation_comp_right, ← ContinuousLinearMap.comp_assoc,
      q.comp_right, ContinuousLinearMap.comp_assoc]
    rfl
  let ζ : T.boundedVectors X :=
    ⟨ContinuousLinearMap.adjoint (q.toCLM ∘L YX.creation η),
      mem_boundedVectors.2 fun y => adjoint_comp_right (X' := T.toBimodule) hc y⟩
  classical
  refine ⟨ζ, Subtype.ext (ContinuousLinearMap.ext fun v => D.eq_of_inner_vec S fun ξ w => ?_)⟩
  obtain ⟨d, hd, hlim⟩ := D.exists_approx_conjVector S η
  have hadj : ∀ x u, Tendsto (fun i => ⟪u, ContinuousLinearMap.adjoint (d i).1 x⟫_ℂ) atTop
      (𝓝 ⟪u, ContinuousLinearMap.adjoint ζ.1 x⟫_ℂ) := fun x u => by
    rw [ContinuousLinearMap.adjoint_adjoint]
    refine tendsto_const_nhds.inner ?_
    exact ((q.toCLM.continuous.tendsto _).comp (D.tendsto_tmul_conjVector S YX hd hlim x)).congr
      fun i => DFunLike.congr_fun (hq (d i)) x
  have hbd : ∀ i, ‖(d i).1‖ ≤ ‖q.toCLM‖ * ‖η.1‖ := fun i => by
    rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (d i).1, ← hq]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    refine (q.toCLM.le_opNorm _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((YX.norm_tmul_le _ x).trans
      (mul_le_mul_of_nonneg_right (hd i) (norm_nonneg x))) (norm_nonneg _)
  rw [conjVector_apply, inner_vec]
  refine tendsto_nhds_unique
    (D.tendsto_inner_rep_pair S ξ ζ (Eventually.of_forall hbd) hadj v w) ?_
  exact ((tendsto_const_nhds (x := D.vec S ξ w)).inner (hlim v)).congr fun i =>
    D.inner_vec S ξ (d i) w v

include D S in
/-- **The conjugate bimodule is an adjoint.** -/
theorem nonempty_adjunction (T : StandardForm N) :
    Nonempty (Adjunction S T X (D.conjugate T S)) := by
  obtain ⟨XY⟩ := T.nonempty_relativeTensorProduct X (D.conjugate T S)
  obtain ⟨YX⟩ := S.nonempty_relativeTensorProduct (D.conjugate T S) X
  obtain ⟨r, hr⟩ := D.exists_counit S XY
  obtain ⟨q, hq⟩ := D.exists_adjointUnit S YX
  refine ⟨.ofTriangle XY YX (Hom.adjoint q) r ?_ ?_⟩
  · intro ξ
    refine ⟨ContinuousLinearMap.adjoint (YX.creation (D.conjVector S ξ)), fun η m x hm => ?_,
      fun v => ?_⟩
    · have hm' : innerN (D.conjVector S ξ) η = m := S.rep_injective <|
        ContinuousLinearMap.ext fun w => by
          rw [hm w, rep_innerN, ← hr ξ]
          rfl
      rw [← hm', ← YX.adjoint_creation_comp]
      rfl
    · show ContinuousLinearMap.adjoint _ (ContinuousLinearMap.adjoint q.toCLM v) = _
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp, hq]
      exact DFunLike.congr_fun (ContinuousLinearMap.adjoint_adjoint _) v
  · intro η
    obtain ⟨ζ, rfl⟩ := D.exists_eq_conjVector S hq η
    refine ⟨ContinuousLinearMap.adjoint (XY.creation ζ), fun ξ n y hn => ?_, fun w => ?_⟩
    · have hn' : innerN ζ ξ = n := T.rep_injective <| ContinuousLinearMap.ext fun v => by
        rw [hn v, rep_innerN, ← hq ζ]
        show q.toCLM _ = (ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint q.toCLM)) _
        rw [ContinuousLinearMap.adjoint_adjoint]
        rfl
      rw [← hn', ← XY.adjoint_creation_comp]
      rfl
    · show ContinuousLinearMap.adjoint _ (ContinuousLinearMap.adjoint r.toCLM w) = _
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp, hr]
      exact DFunLike.congr_fun (ContinuousLinearMap.adjoint_adjoint _) w

include D S in
/-- **A bimodule with such an expectation is dualizable.** -/
theorem isDualizable (T : StandardForm N) : X.IsDualizable :=
  ⟨_, S, T, D.nonempty_adjunction S T⟩

end Bimodule.IndexExpectation

/-- **Finite index implies dualizable.** A bimodule is dualizable when the commutant of
the right action has a normal expectation onto the algebra of the left one with the complete
inequality of Pimsner and Popa. -/
theorem Bimodule.isDualizable_of_expectation (S : StandardForm M) (T : StandardForm N)
    (X : Bimodule M N)
    {E : (X.space →L[ℂ] X.space) → X.space →L[ℂ] X.space} {C : ℝ} (hC : 0 < C)
    (hE : Subfactor.IsExpectation X.leftImage X.rightCommutant E)
    (hEn : IsNormalMap fun a : X.rightCommutant.toStarSubalgebra => E a)
    (hb : ∀ (n : ℕ) (a : Fin n → X.space →L[ℂ] X.space), (∀ i, a i ∈ X.rightCommutant) →
      ∀ v : Fin n → X.space, ‖∑ i, a i (v i)‖ ^ 2 ≤
        C * (∑ i, ∑ j, ⟪v i, E (star (a i) * a j) (v j)⟫_ℂ).re) :
    X.IsDualizable :=
  (IndexExpectation.mk E C hC hE hEn hb).isDualizable S T

end VonNeumannAlgebra
