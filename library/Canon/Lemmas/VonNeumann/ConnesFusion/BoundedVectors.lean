import Canon.Lemmas.VonNeumann.ActionInstances
import Canon.Lemmas.VonNeumann.ConnesFusion.Form
import Canon.Lemmas.VonNeumann.SelfAdjointDensity
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Bounded vectors are dense

For a standard form of `N` and a bimodule `X` with right action of `N`, the ranges of the bounded
vectors span a dense subspace of `X`, and the identity of `X` is a strong limit of contractions
`∑ ξ ∘ η⋆` with `ξ`, `η` bounded vectors.

The density comes from normality.  On `L²(N) ⊕ X` the projection onto the part of `X` orthogonal
to all bounded vectors commutes with the commutant of the joint right action, so it is
approximated by self-adjoint elements `a` of that action; the bounded elements
`a² (1 + a²)⁻¹` then have a weak limit which kills `L²(N)`, hence is zero, and is one half on
that part.

## Main results

* `VonNeumannAlgebra.StandardForm.topologicalClosure_boundedRange_eq_top`: density.
* `VonNeumannAlgebra.StandardForm.exists_sum_comp_adjoint_of_dense`,
  `VonNeumannAlgebra.StandardForm.exists_sum_comp_adjoint`: approximation of the identity.
-/

universe u

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

attribute [local instance] opSort elementsStar elementsModule elementsAddCommMonoid elementsRing
  elementsSemiring elementsStarRing elementsAlgebra leftFunLike rightFunLike leftCoe rightCoe
  leftAlgHomClass rightAlgHomClass leftLinearMapClass rightLinearMapClass leftStarHomClass
  rightStarHomClass leftAddHomClass rightAddHomClass leftMulHomClass rightMulHomClass
  leftSMulHomClass rightSMulHomClass

/-- An element `1 + a⋆ a` of a C⋆-algebra is invertible. -/
theorem isUnit_one_add_star_mul_self {A : Type*} [CStarAlgebra A] (a : A) :
    IsUnit (1 + star a * a) := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  exact CStarAlgebra.isUnit_of_le (1 : A) (le_add_of_nonneg_right (star_mul_self_nonneg a))

/-- If `x = u + T (T u)` for a symmetric operator `T`, then the norms of `u`, `T u`, `T (T u)`
are at most that of `x`. -/
theorem norm_le_of_add_eq {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) {x u : E}
    (h : u + T (T u) = x) : ‖u‖ ≤ ‖x‖ ∧ ‖T u‖ ≤ ‖x‖ ∧ ‖T (T u)‖ ≤ ‖x‖ := by
  have h2 : (RCLike.re ⟪u, T (T u)⟫_ℂ : ℝ) = ‖T u‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    congr 1
    exact (hT.isSymmetric u (T u)).symm
  have hsq : ‖x‖ ^ 2 = ‖u‖ ^ 2 + 2 * ‖T u‖ ^ 2 + ‖T (T u)‖ ^ 2 := by
    rw [← h, norm_add_sq (𝕜 := ℂ), h2]
  have key : ∀ r : ℝ, 0 ≤ r → r ^ 2 ≤ ‖x‖ ^ 2 → r ≤ ‖x‖ := fun r hr hr2 =>
    (sq_le_sq₀ hr (norm_nonneg x)).1 hr2
  refine ⟨key _ (norm_nonneg _) ?_, key _ (norm_nonneg _) ?_, key _ (norm_nonneg _) ?_⟩ <;>
    nlinarith [sq_nonneg ‖T u‖, sq_nonneg ‖u‖, sq_nonneg ‖T (T u)‖]

namespace StandardForm

variable {H K : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
  (S : StandardForm N) (X : Bimodule M N)

/-- The closed subspace spanned by the ranges of the bounded vectors. -/
def boundedRange : Submodule ℂ X.space :=
  (Submodule.span ℂ {x | ∃ ξ : S.boundedVectors X, ∃ v, ξ.1 v = x}).topologicalClosure

/-- The closed span of the ranges is complete. -/
instance : CompleteSpace (S.boundedRange X) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

variable {S X}

/-- A bounded vector maps into the span of the ranges. -/
theorem apply_mem_boundedRange (ξ : S.boundedVectors X) (v : S.space) :
    ξ.1 v ∈ S.boundedRange X :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ξ, v, rfl⟩)

variable (S X)

/-- The right action on the Hilbert sum `L²(N) ⊕ X`. -/
def sumRight (y : N.toStarSubalgebra) :
    WithLp 2 (S.space × X.space) →L[ℂ] WithLp 2 (S.space × X.space) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ S.space X.space).symm.toContinuousLinearMap ∘L
    ((S.right y).unop.prodMap (X.right y).unop) ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℂ S.space X.space).toContinuousLinearMap

/-- The value of `sumRight`. -/
theorem sumRight_apply (y : N.toStarSubalgebra) (x : WithLp 2 (S.space × X.space)) :
    sumRight S X y x = WithLp.toLp 2 ((S.right y).unop x.fst, (X.right y).unop x.snd) := rfl

/-- `sumRight` reverses products. -/
theorem sumRight_mul (a b : N.toStarSubalgebra) :
    sumRight S X (a * b) = sumRight S X b * sumRight S X a :=
  ContinuousLinearMap.ext fun x => by
    simp only [sumRight_apply, mul_apply_eq_comp, map_mul, MulOpposite.unop_mul]
    rfl

/-- `sumRight` is additive. -/
theorem sumRight_add (a b : N.toStarSubalgebra) :
    sumRight S X (a + b) = sumRight S X a + sumRight S X b :=
  ContinuousLinearMap.ext fun x => by
    simp only [sumRight_apply, add_apply, map_add, MulOpposite.unop_add]
    rfl

/-- `sumRight` respects scalar multiples of one. -/
theorem sumRight_smul_one (c : ℂ) : sumRight S X (c • 1) = c • 1 :=
  ContinuousLinearMap.ext fun x => by
    simp only [sumRight_apply, map_smul, map_one, MulOpposite.unop_smul, MulOpposite.unop_one,
      smul_apply, one_apply_eq_self]
    rfl

/-- `sumRight` maps one to one. -/
theorem sumRight_one : sumRight S X 1 = 1 := by
  simpa using sumRight_smul_one S X 1

/-- The joint right action, as a `*`-algebra of operators on `L²(N) ⊕ X`. -/
def sumRightAlgebra : StarSubalgebra ℂ
    (WithLp 2 (S.space × X.space) →L[ℂ] WithLp 2 (S.space × X.space)) where
  carrier := Set.range (sumRight S X)
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨b * a, sumRight_mul S X b a⟩
  one_mem' := ⟨1, sumRight_one S X⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, sumRight_add S X a b⟩
  zero_mem' := ⟨(0 : ℂ) • (1 : N.toStarSubalgebra), by
    refine (sumRight_smul_one S X 0).trans (ContinuousLinearMap.ext fun x => ?_)
    rw [smul_apply]
    exact zero_smul ℂ _⟩
  algebraMap_mem' c := ⟨c • 1, by rw [sumRight_smul_one, Algebra.algebraMap_eq_smul_one]⟩
  star_mem' := by
    rintro _ ⟨a, rfl⟩
    refine ⟨star a, ?_⟩
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    simp only [WithLp.prod_inner_apply, sumRight_apply]
    congr 1
    · show ⟪(S.right (star a)).unop x.fst, y.fst⟫_ℂ = ⟪x.fst, (S.right a).unop y.fst⟫_ℂ
      rw [map_star, MulOpposite.unop_star, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
    · show ⟪(X.right (star a)).unop x.snd, y.snd⟫_ℂ = ⟪x.snd, (X.right a).unop y.snd⟫_ℂ
      rw [map_star, MulOpposite.unop_star, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]

/-- The projection of `L²(N) ⊕ X` onto the orthogonal complement in `X` of the bounded
vectors. -/
def defectProjection :
    WithLp 2 (S.space × X.space) →L[ℂ] WithLp 2 (S.space × X.space) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ S.space X.space).symm.toContinuousLinearMap ∘L
    ((0 : S.space →L[ℂ] S.space).prodMap (S.boundedRange X)ᗮ.starProjection) ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℂ S.space X.space).toContinuousLinearMap

/-- The value of `defectProjection`. -/
theorem defectProjection_apply (x : WithLp 2 (S.space × X.space)) :
    defectProjection S X x = WithLp.toLp 2 (0, (S.boundedRange X)ᗮ.starProjection x.snd) := rfl

/-- The defect projection is self-adjoint. -/
theorem isSelfAdjoint_defectProjection : IsSelfAdjoint (defectProjection S X) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, defectProjection_apply, WithLp.prod_inner_apply,
    inner_zero_left, inner_zero_right, zero_add]
  exact Submodule.inner_starProjection_left_eq_right _ _ _

/-- The defect projection lies in the bicommutant of the joint right action. -/
theorem defectProjection_mem :
    defectProjection S X ∈ Set.centralizer (Set.centralizer
      ((sumRightAlgebra S X) : Set (WithLp 2 (S.space × X.space) →L[ℂ] WithLp 2 (S.space × X.space)))) := by
  set W := S.boundedRange X
  let i₁ : S.space →L[ℂ] WithLp 2 (S.space × X.space) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ S.space X.space).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inl ℂ S.space X.space
  let i₂ : X.space →L[ℂ] WithLp 2 (S.space × X.space) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ S.space X.space).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℂ S.space X.space
  -- every operator commuting with the joint action moves `L²(N)` and `W` into `L²(N) ⊕ W`
  have key : ∀ C ∈ Set.centralizer
      ((sumRightAlgebra S X) : Set (WithLp 2 (S.space × X.space) →L[ℂ] WithLp 2 (S.space × X.space))),
      ∀ x : WithLp 2 (S.space × X.space), x.snd ∈ W → (C x).snd ∈ W := by
    intro C hC x hx
    have hcomm : ∀ y z, C (sumRight S X y z) = sumRight S X y (C z) := fun y z =>
      (DFunLike.congr_fun (Set.mem_centralizer_iff.1 hC _ ⟨y, rfl⟩) z).symm
    let C₁ : S.space →L[ℂ] X.space :=
      WithLp.sndL 2 ℂ S.space X.space ∘L C ∘L i₁
    let C₂ : X.space →L[ℂ] X.space :=
      WithLp.sndL 2 ℂ S.space X.space ∘L C ∘L i₂
    have hC₁ : C₁ ∈ S.boundedVectors X := mem_boundedVectors.2 fun y => by
      refine ContinuousLinearMap.ext fun v => ?_
      show (C (WithLp.toLp 2 ((S.right y).unop v, 0))).snd =
        (X.right y).unop (C (WithLp.toLp 2 (v, 0))).snd
      rw [show WithLp.toLp 2 ((S.right y).unop v, (0 : X.space)) =
        sumRight S X y (WithLp.toLp 2 (v, 0)) by simp [sumRight_apply], hcomm]
      rfl
    have hC₂ : ∀ y, C₂ ∘L (X.right y).unop = (X.right y).unop ∘L C₂ := fun y => by
      refine ContinuousLinearMap.ext fun v => ?_
      show (C (WithLp.toLp 2 (0, (X.right y).unop v))).snd =
        (X.right y).unop (C (WithLp.toLp 2 (0, v))).snd
      rw [show WithLp.toLp 2 ((0 : S.space), (X.right y).unop v) =
        sumRight S X y (WithLp.toLp 2 (0, v)) by simp [sumRight_apply], hcomm]
      rfl
    have hW : W ≤ W.comap C₂.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
        ((Submodule.isClosed_topologicalClosure _).preimage C₂.continuous)
      rintro _ ⟨ξ, v, rfl⟩
      exact apply_mem_boundedRange (S.boundedVectorsComp C₂ hC₂ ξ) v
    have hx' : x = i₁ x.fst + i₂ x.snd := by
      apply (WithLp.prodContinuousLinearEquiv 2 ℂ S.space X.space).injective
      simp [i₁, i₂]
      rfl
    rw [hx', map_add]
    show (C (i₁ x.fst)).snd + (C (i₂ x.snd)).snd ∈ W
    exact add_mem (apply_mem_boundedRange ⟨C₁, hC₁⟩ x.fst) (hW hx)
  intro C hC
  have hCs : star C ∈ Set.centralizer
      ((sumRightAlgebra S X) : Set (WithLp 2 (S.space × X.space) →L[ℂ] WithLp 2 (S.space × X.space))) :=
    Set.star_mem_centralizer' (fun a ha => star_mem ha) hC
  set p := defectProjection S X
  have hker : ∀ x, p x = 0 ↔ x.snd ∈ W := by
    intro x
    rw [defectProjection_apply]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h2 : Wᗮ.starProjection x.snd = 0 := congrArg WithLp.snd h
      rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal] at h2
      exact h2
    · rw [(Submodule.starProjection_apply_eq_zero_iff _).2
        (by rw [Submodule.orthogonal_orthogonal]; exact h)]
      rfl
  have hpp : ∀ x, p (p x) = p x := fun x => by
    simp only [p, defectProjection_apply]
    rw [show (WithLp.toLp 2 ((0 : S.space), Wᗮ.starProjection x.snd)).snd =
      Wᗮ.starProjection x.snd from rfl,
      Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)]
  have hinv : ∀ D, (∀ x : WithLp 2 (S.space × X.space), x.snd ∈ W → (D x).snd ∈ W) →
      p * D = p * D * p := by
    intro D hD
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [mul_apply_eq_comp]
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    exact (hker _).2 (hD _ ((hker _).1 (by rw [map_sub, hpp, sub_self])))
  have h1 := hinv C (key C hC)
  have h2 := congrArg star (hinv (star C) (key (star C) hCs))
  have hps : star p = p := (isSelfAdjoint_defectProjection S X).star_eq
  simp only [star_mul, star_star, hps] at h2
  show C * p = p * C
  rw [h2, h1, mul_assoc]

/-- **Density of bounded vectors.**  The ranges of the bounded vectors of a bimodule span a
dense subspace. -/
theorem topologicalClosure_boundedRange_eq_top : S.boundedRange X = ⊤ := by
  classical
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro w hw
  have := N.isClosed_toStarSubalgebra
  let δ : Finset S.space × ℕ → ℝ := fun i => 1 / (i.2 + 1)
  have hex : ∀ i : Finset S.space × ℕ, ∃ q : N.toStarSubalgebra, ‖(q : K →L[ℂ] K)‖ ≤ 1 ∧
      (∀ v ∈ i.1, ‖(S.right q).unop v‖ ≤ δ i) ∧
        ‖(2 : ℂ) • (X.right q).unop w - w‖ ≤ 2 * δ i := by
    intro i
    have hδ : 0 < δ i := by positivity
    obtain ⟨_, ⟨a, rfl⟩, hsa, ha⟩ := Bicommutant.exists_isSelfAdjoint_forall_norm_apply_sub_lt
      (ι := Option i.1) (sumRightAlgebra S X) (defectProjection_mem S X)
      (isSelfAdjoint_defectProjection S X)
      (fun o => o.elim (WithLp.toLp 2 ((0 : S.space), w))
        fun v => WithLp.toLp 2 ((v : S.space), (0 : X.space))) hδ
    set T := sumRight S X a
    have hTinj : ∀ b c, sumRight S X b = sumRight S X c → b = c := by
      intro b c h
      refine S.rep_injective.comp star_injective |>.eq_iff.1 ?_
      refine ContinuousLinearMap.ext fun v => S.J.injective ?_
      have h1 : ∀ y, S.J (S.rep (star y) v) = (S.right y).unop (S.J v) := fun y => by
        rw [S.right_apply, S.J_J]
      rw [Function.comp_apply, Function.comp_apply, h1, h1]
      exact congrArg WithLp.fst (DFunLike.congr_fun h (WithLp.toLp 2 (S.J v, (0 : X.space))))
    have has : star a = a := hTinj _ _ <| by
      refine Eq.trans ?_ hsa.star_eq
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
      intro x y
      simp only [T, WithLp.prod_inner_apply, sumRight_apply]
      exact congrArg₂ (· + ·)
        (by show ⟪(S.right (star a)).unop x.fst, y.fst⟫_ℂ = ⟪x.fst, (S.right a).unop y.fst⟫_ℂ
            rw [map_star, MulOpposite.unop_star, ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.adjoint_inner_left])
        (by show ⟪(X.right (star a)).unop x.snd, y.snd⟫_ℂ = ⟪x.snd, (X.right a).unop y.snd⟫_ℂ
            rw [map_star, MulOpposite.unop_star, ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.adjoint_inner_left])
    obtain ⟨b, hb⟩ := (isUnit_one_add_star_mul_self a).exists_left_inv
    obtain ⟨b', hb'⟩ := (isUnit_one_add_star_mul_self a).exists_right_inv
    obtain rfl : b = b' := left_inv_eq_right_inv hb hb'
    rw [has] at hb hb'
    have hcomm : a * b = b * a := by
      have hc : a * (1 + a * a) = (1 + a * a) * a := by noncomm_ring
      calc a * b = b * (1 + a * a) * (a * b) := by rw [hb, one_mul]
        _ = b * ((1 + a * a) * a) * b := by noncomm_ring
        _ = b * (a * (1 + a * a)) * b := by rw [hc]
        _ = b * a * ((1 + a * a) * b) := by noncomm_ring
        _ = b * a := by rw [hb', mul_one]
    set B := sumRight S X b
    have hTB : T * B = B * T := by
      simp only [T, B, ← sumRight_mul, hcomm]
    have hu : ∀ z, B z + T (T (B z)) = z := by
      intro z
      have h := congrArg (sumRight S X) hb
      rw [sumRight_mul, sumRight_add, sumRight_mul, sumRight_one, add_mul, one_mul] at h
      exact DFunLike.congr_fun h z
    have hqT : sumRight S X (a * a * b) = T * T * B := by
      rw [sumRight_mul, sumRight_mul, ← mul_assoc, ← hTB, mul_assoc T B, ← hTB, mul_assoc]
    have hTB' : ∀ z, T (B z) = B (T z) := fun z => DFunLike.congr_fun hTB z
    refine ⟨a * a * b, ?_, ?_, ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      rw [one_mul]
      refine (norm_le_of_add_eq (T := (a : K →L[ℂ] K)) (congrArg Subtype.val has)
        (u := (b : K →L[ℂ] K) x) ?_).2.2
      exact DFunLike.congr_fun (congrArg Subtype.val hb') x
    · intro v hv
      set x := WithLp.toLp 2 ((v : S.space), (0 : X.space))
      have hTx : ‖T x‖ < δ i := by
        have h := ha (some ⟨v, hv⟩)
        rw [Option.elim_some, defectProjection_apply] at h
        rw [show (WithLp.toLp 2 ((0 : S.space), (S.boundedRange X)ᗮ.starProjection
          (WithLp.toLp 2 ((v : S.space), (0 : X.space))).snd) :
            WithLp 2 (S.space × X.space)) = 0 by simp] at h
        rwa [zero_sub, norm_neg] at h
      have hq : ‖(sumRight S X (a * a * b)) x‖ ≤ δ i := by
        rw [hqT, mul_apply_eq_comp, mul_apply_eq_comp, hTB']
        exact (norm_le_of_add_eq hsa (hu (T x))).2.1.trans hTx.le
      refine le_trans ?_ hq
      rw [sumRight_apply, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        WithLp.prod_norm_sq_eq_of_L2]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · set x := WithLp.toLp 2 ((0 : S.space), w) with hx
      have hTx : ‖x - T x‖ < δ i := by
        have h := ha none
        rw [Option.elim_none, defectProjection_apply,
          show (WithLp.toLp 2 ((0 : S.space), w)).snd = w from rfl,
          Submodule.starProjection_eq_self_iff.2 hw] at h
        exact h
      have hTx' : ‖T x - x‖ ≤ δ i := by rw [norm_sub_rev]; exact hTx.le
      set Q := T (T (B x))
      have h1 : ‖Q - T (B x)‖ ≤ δ i := by
        have : Q - T (B x) = T (B (T x - x)) := by rw [map_sub, map_sub, ← hTB']
        rw [this]
        exact (norm_le_of_add_eq hsa (hu _)).2.1.trans hTx'
      have h2 : ‖T (B x) - B x‖ ≤ δ i := by
        rw [hTB', ← map_sub]
        exact (norm_le_of_add_eq hsa (hu _)).1.trans hTx'
      have h3 : ‖(2 : ℂ) • Q - x‖ ≤ 2 * δ i := by
        have : (2 : ℂ) • Q - x = (Q - T (B x)) + (T (B x) - B x) := by
          rw [two_smul, show Q = x - B x from eq_sub_of_add_eq' (hu x)]; abel
        rw [this]
        exact (norm_add_le _ _).trans (by linarith)
      refine le_trans ?_ h3
      rw [show Q = sumRight S X (a * a * b) x by rw [hqT]; rfl, sumRight_apply,
        ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      exact le_add_of_nonneg_left (sq_nonneg _)
  choose q hq1 hqS hqX using hex
  have hδ0 : ∀ r > 0, ∀ᶠ i in (atTop : Filter (Finset S.space × ℕ)), δ i < r := by
    intro r hr
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    filter_upwards [eventually_ge_atTop ((∅ : Finset S.space), n)] with i hi
    refine lt_of_le_of_lt ?_ hn
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast Nat.add_le_add_right hi.2 1
  let U := Ultrafilter.of (atTop : Filter (Finset S.space × ℕ))
  obtain ⟨z, -, hz⟩ := exists_tendsto_ultrafilter U q (Eventually.of_forall hq1)
  let ρS : N.toStarSubalgebra →ₗ[ℂ] (S.space →L[ℂ] S.space) :=
    (MulOpposite.opLinearEquiv ℂ).symm.toLinearMap ∘ₗ S.right.toAlgHom.toLinearMap
  let ρX : N.toStarSubalgebra →ₗ[ℂ] (X.space →L[ℂ] X.space) :=
    (MulOpposite.opLinearEquiv ℂ).symm.toLinearMap ∘ₗ X.right.toAlgHom.toLinearMap
  have hbd : ∀ᶠ i in (U : Filter _), ‖(q i : K →L[ℂ] K)‖ ≤ 1 := Eventually.of_forall hq1
  have hz0 : z = 0 := by
    have hzero : ∀ v, (S.right z).unop v = 0 := by
      intro v
      have h1 : Tendsto (fun i => (S.right (q i)).unop v) U (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro r hr
        refine Ultrafilter.of_le _ ?_
        filter_upwards [hδ0 r hr, eventually_ge_atTop (({v} : Finset S.space), 0)] with i hi hv
        rw [dist_zero_right]
        exact (hqS i v (hv.1 (Finset.mem_singleton_self v))).trans_lt hi
      refine ext_inner_left ℂ fun u => ?_
      refine tendsto_nhds_unique (IsNormalMap.tendsto ρS S.right_normal hbd hz v u)
        (?_ : Tendsto (fun i => ⟪u, ρS (q i) v⟫_ℂ) U (𝓝 ⟪u, (0 : S.space)⟫_ℂ))
      exact (tendsto_const_nhds (x := u)).inner h1
    refine S.rep_injective.comp star_injective |>.eq_iff.1 ?_
    refine ContinuousLinearMap.ext fun v => S.J.injective ?_
    have h1 := hzero (S.J v)
    rw [S.right_apply, S.J_J] at h1
    rw [Function.comp_apply, Function.comp_apply, h1, star_zero, map_zero]
    simp
  have hX : Tendsto (fun i => (2 : ℂ) • (X.right (q i)).unop w) U (𝓝 w) := by
    rw [Metric.tendsto_nhds]
    intro r hr
    refine Ultrafilter.of_le _ ?_
    filter_upwards [hδ0 (r / 2) (half_pos hr)] with i hi
    rw [dist_eq_norm]
    exact (hqX i).trans_lt (by linarith)
  have hlim : ⟪w, w⟫_ℂ = 0 := by
    refine tendsto_nhds_unique ((tendsto_const_nhds (x := w)).inner hX) ?_
    have h := (IsNormalMap.tendsto ρX X.right_normal hbd hz w w).const_mul (2 : ℂ)
    rw [hz0, map_zero, zero_apply, inner_zero_right, mul_zero] at h
    exact h.congr fun i => (inner_smul_right _ _ _).symm
  exact inner_self_eq_zero.1 hlim

/-- The sum of `ξ ∘ ξ⋆` over a finite family of bounded vectors is at least zero and commutes
with the right action. -/
theorem sum_comp_adjoint_nonneg {κ : Type*} [Fintype κ] (ξ : κ → S.boundedVectors X) :
    0 ≤ ∑ k, (ξ k).1 ∘L ContinuousLinearMap.adjoint (ξ k).1 ∧
      ∀ y, Commute (∑ k, (ξ k).1 ∘L ContinuousLinearMap.adjoint (ξ k).1) (X.right y).unop := by
  refine ⟨Finset.sum_nonneg fun k _ => ?_, fun y => Commute.sum_left _ _ _ fun k _ => ?_⟩
  · rw [ContinuousLinearMap.nonneg_iff_isPositive]
    exact ContinuousLinearMap.isPositive_self_comp_adjoint _
  · have h := congrArg (fun T => ContinuousLinearMap.adjoint T)
      (mem_boundedVectors.1 (ξ k).2 (star y))
    simp only [ContinuousLinearMap.adjoint_comp, adjoint_right, star_star] at h
    have h' := adjoint_right S.toBimodule (star y)
    rw [star_star] at h'
    rw [show ContinuousLinearMap.adjoint (S.right (star y)).unop = (S.right y).unop from h'] at h
    show ((ξ k).1 ∘L _) ∘L (X.right y).unop = (X.right y).unop ∘L ((ξ k).1 ∘L _)
    rw [ContinuousLinearMap.comp_assoc, ← h, ← ContinuousLinearMap.comp_assoc,
      mem_boundedVectors.1 (ξ k).2 y, ContinuousLinearMap.comp_assoc]

/-- **Approximation of the identity by a total space of bounded vectors.**  If a space `L` of
bounded vectors has ranges with dense span, then on finitely many vectors the identity is
approximated by contractions `∑ ξ ∘ η⋆` with `ξ` in `L` and `η` bounded vectors. -/
theorem exists_sum_comp_adjoint_of_dense (L : Submodule ℂ (S.boundedVectors X))
    (hL : Dense (Submodule.span ℂ {x | ∃ ξ ∈ L, ∃ v, (ξ : S.space →L[ℂ] X.space) v = x} :
      Set X.space))
    {ι : Type*} [Fintype ι] (u : ι → X.space) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (ξ η : Fin n → S.boundedVectors X), (∀ k, ξ k ∈ L) ∧
      ‖∑ k, (ξ k).1 ∘L ContinuousLinearMap.adjoint (η k).1‖ ≤ 1 ∧
        ∀ i, ‖(∑ k, (ξ k).1 ∘L ContinuousLinearMap.adjoint (η k).1) (u i) - u i‖ < ε := by
  classical
  have hu : ∀ i, ∃ (m : ℕ) (ξ : Fin m → S.boundedVectors X) (v : Fin m → S.space),
      (∀ k, ξ k ∈ L) ∧ ‖u i - ∑ k, (ξ k).1 (v k)‖ < ε / 4 := by
    intro i
    obtain ⟨y, hy, hyu⟩ := Metric.mem_closure_iff.1 (hL (u i)) (ε / 4) (by positivity)
    obtain ⟨m, c, g, rfl⟩ := Submodule.mem_span_set'.1 hy
    choose ξ hξL v hv using fun k => (g k).2
    refine ⟨m, fun k => c k • ξ k, v, fun k => L.smul_mem _ (hξL k), ?_⟩
    rw [dist_eq_norm] at hyu
    simpa [hv] using hyu
  choose m ξ₀ v₀ hξ₀ hv₀ using hu
  let n := Fintype.card (Σ i, Fin (m i))
  let e : Fin n ≃ Σ i, Fin (m i) := (Fintype.equivFin _).symm
  let ξ : Fin n → S.boundedVectors X := fun k => ξ₀ (e k).1 (e k).2
  obtain ⟨hA0, hAc⟩ := sum_comp_adjoint_nonneg S X ξ
  set A := ∑ k, (ξ k).1 ∘L ContinuousLinearMap.adjoint (ξ k).1 with hA
  obtain ⟨V, hV0, hV⟩ : ∃ V : ℝ, 0 ≤ V ∧ ∀ i, ∑ k, ‖v₀ i k‖ ≤ V :=
    ⟨∑ i, ∑ k, ‖v₀ i k‖, by positivity, fun i =>
      Finset.single_le_sum (f := fun i => ∑ k, ‖v₀ i k‖) (fun j _ => by positivity)
        (Finset.mem_univ i)⟩
  let c : ℝ := (ε / (4 * (V + 1))) ^ 2
  have hc : 0 < c := by positivity
  obtain ⟨B, hB⟩ : ∃ B, B = Ring.inverse (algebraMap ℝ (X.space →L[ℂ] X.space) c + A) :=
    ⟨_, rfl⟩
  have hpos : IsUnit (algebraMap ℝ (X.space →L[ℂ] X.space) c + A) :=
    CStarAlgebra.isUnit_of_le _ (le_add_of_nonneg_right hA0)
      (isStrictlyPositive_algebraMap hc)
  have hBA : B * (algebraMap ℝ _ c + A) = 1 := by rw [hB, Ring.inverse_mul_cancel _ hpos]
  have hAB : (algebraMap ℝ _ c + A) * B = 1 := by rw [hB, Ring.mul_inverse_cancel _ hpos]
  have hAsa : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA0
  have hBsa : star B = B := by
    rw [hB, ← Ring.inverse_star]
    congr 1
    exact ((IsSelfAdjoint.algebraMap _ (.all c)).add hAsa).star_eq
  have hBy : ∀ y, B ∘L (X.right y).unop = (X.right y).unop ∘L B := by
    intro y
    have h : Commute (algebraMap ℝ _ c + A) (X.right y).unop :=
      Commute.add_left (Algebra.commutes c _) (hAc y)
    show B * _ = _ * B
    calc B * (X.right y).unop = B * (X.right y).unop * ((algebraMap ℝ _ c + A) * B) := by
          rw [hAB, mul_one]
      _ = B * (algebraMap ℝ _ c + A) * ((X.right y).unop * B) := by
          simp only [← mul_assoc, mul_assoc B (X.right y).unop, ← h.eq]
      _ = (X.right y).unop * B := by rw [hBA, one_mul]
  have hsum : (∑ k, (ξ k).1 ∘L ContinuousLinearMap.adjoint
      (S.boundedVectorsComp B hBy (ξ k)).1) = A * B := by
    rw [hA, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coe_boundedVectorsComp, ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.star_eq_adjoint B, hBsa, ← ContinuousLinearMap.comp_assoc]
    rfl
  have hsq : ∀ w, (c • B w + A (B w) = w) ∧ ‖A (B w)‖ ≤ ‖w‖ ∧ c * ‖B w‖ ≤ ‖w‖ ∧
      2 * c * (RCLike.re ⟪B w, A (B w)⟫_ℂ) ≤ ‖w‖ ^ 2 := by
    intro w
    have h : c • B w + A (B w) = w := by
      simpa [Algebra.algebraMap_eq_smul_one] using DFunLike.congr_fun hAB w
    have hre : 0 ≤ (RCLike.re ⟪B w, A (B w)⟫_ℂ : ℝ) :=
      ((ContinuousLinearMap.nonneg_iff_isPositive _).1 hA0).re_inner_nonneg_right _
    have h2 : ‖w‖ ^ 2 = (c * ‖B w‖) ^ 2 + 2 * c * RCLike.re ⟪B w, A (B w)⟫_ℂ +
        ‖A (B w)‖ ^ 2 := by
      conv_lhs => rw [← h]
      rw [norm_add_sq (𝕜 := ℂ), norm_smul, Real.norm_of_nonneg hc.le, ← Complex.coe_smul,
        inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul,
        RCLike.re_to_complex]
      ring
    refine ⟨h, ?_, ?_, ?_⟩
    · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith)
    · exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖A (B w)‖])
    · nlinarith [sq_nonneg ‖A (B w)‖, sq_nonneg (c * ‖B w‖)]
  have hξ : ∀ k x, ‖c • B ((ξ k).1 x)‖ ≤ Real.sqrt c * ‖x‖ := by
    intro k x
    set z := c • B ((ξ k).1 x) with hz
    have hadj : ‖ContinuousLinearMap.adjoint (ξ k).1 (c • B z)‖ ^ 2 ≤ c * ‖z‖ ^ 2 := by
      have h1 : ‖ContinuousLinearMap.adjoint (ξ k).1 (B z)‖ ^ 2 ≤
          RCLike.re ⟪B z, A (B z)⟫_ℂ := by
        rw [hA, sum_apply, inner_sum, map_sum]
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum
          (f := fun j => RCLike.re ⟪B z, ((ξ j).1 ∘L ContinuousLinearMap.adjoint (ξ j).1) (B z)⟫_ℂ)
          (fun j _ => ?_) (Finset.mem_univ k))
        · rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
            inner_self_eq_norm_sq]
        · rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
            inner_self_eq_norm_sq]
          positivity
      rw [← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le,
        mul_pow]
      nlinarith [(hsq z).2.2.2, sq_nonneg ‖z‖]
    have hzz : ‖z‖ ^ 2 ≤ ‖x‖ * ‖ContinuousLinearMap.adjoint (ξ k).1 (c • B z)‖ := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      refine le_trans (le_of_eq ?_) ((RCLike.re_le_norm (K := ℂ) _).trans
        (norm_inner_le_norm (𝕜 := ℂ) x (ContinuousLinearMap.adjoint (ξ k).1 (c • B z))))
      congr 1
      rw [ContinuousLinearMap.adjoint_inner_right]
      conv_lhs => rw [hz]
      rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
      rw [← ContinuousLinearMap.adjoint_inner_right B, ← ContinuousLinearMap.star_eq_adjoint,
        hBsa]
      simp only [hz, ← Complex.coe_smul, map_smul, inner_smul_right]
    have hle : ‖ContinuousLinearMap.adjoint (ξ k).1 (c • B z)‖ ≤ Real.sqrt c * ‖z‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt hc.le]
      exact hadj
    rcases eq_or_lt_of_le (norm_nonneg z) with h0 | h0
    · rw [← h0]; positivity
    · nlinarith [mul_le_mul_of_nonneg_left hle (norm_nonneg x)]
  refine ⟨n, ξ, fun k => S.boundedVectorsComp B hBy (ξ k), fun k => hξ₀ _ _, ?_, fun i => ?_⟩
  · rw [hsum]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
    rw [one_mul]
    exact (hsq w).2.1
  · rw [hsum, norm_sub_rev, mul_apply_eq_comp,
      sub_eq_of_eq_add (hsq (u i)).1.symm, ← Complex.coe_smul]
    set y := ∑ k, (ξ₀ i k).1 (v₀ i k)
    calc ‖(c : ℂ) • B (u i)‖ = ‖(c : ℂ) • B (u i - y) + ∑ k, c • B ((ξ₀ i k).1 (v₀ i k))‖ := by
          congr 1
          rw [map_sub, smul_sub]
          simp only [y, map_sum, Finset.smul_sum, Complex.coe_smul, sub_add_cancel]
      _ ≤ ‖u i - y‖ + ∑ k, Real.sqrt c * ‖v₀ i k‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)))
          · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
            exact (hsq _).2.2.1
          · have := hξ (e.symm ⟨i, k⟩) (v₀ i k)
            simp only [ξ] at this
            rw [e.apply_symm_apply] at this
            exact this
      _ ≤ ‖u i - y‖ + Real.sqrt c * V := by
          rw [← Finset.mul_sum]
          exact add_le_add_right (mul_le_mul_of_nonneg_left (hV i) (Real.sqrt_nonneg c)) _
      _ < ε := by
          have h1 : Real.sqrt c * V ≤ ε / 4 := by
            rw [Real.sqrt_sq (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith
          linarith [hv₀ i]

/-- **Approximation of the identity.**  On finitely many vectors the identity of a bimodule is
approximated by contractions `∑ ξ ∘ η⋆` with bounded vectors `ξ`, `η`. -/
theorem exists_sum_comp_adjoint {ι : Type*} [Fintype ι] (u : ι → X.space) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (n : ℕ) (ξ η : Fin n → S.boundedVectors X),
      ‖∑ k, (ξ k).1 ∘L ContinuousLinearMap.adjoint (η k).1‖ ≤ 1 ∧
        ∀ i, ‖(∑ k, (ξ k).1 ∘L ContinuousLinearMap.adjoint (η k).1) (u i) - u i‖ < ε := by
  obtain ⟨n, ξ, η, -, h⟩ := exists_sum_comp_adjoint_of_dense S X ⊤
    (Submodule.dense_iff_topologicalClosure_eq_top.2 (by
      simpa [boundedRange] using topologicalClosure_boundedRange_eq_top S X)) u hε
  exact ⟨n, ξ, η, h⟩

end StandardForm

end VonNeumannAlgebra
