/-
Tangles of circles with the same oriented image are reparametrisations of each other, and have
the same Gauss linking integrals.
-/
import Canon.Lemmas.TangleSkeleton.Connected
import Canon.Lemmas.Analysis.GaussLinking.Similarity
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Tangles of circles with the same oriented image

Two tangles without arcs, of any two skeletons, that have the same oriented image have the same
circles up to their numbering and up to changes of parameter: the `i`-th circle of the first is
the `σ i`-th circle of the second run through by `t ↦ Circle.exp (θ t)`, for a bijection `σ` and
smooth maps `θ` of the line with `θ (t + 2π) = θ t + 2π`.  The change of parameter is the lift,
through the covering of the circle by the line, of the homeomorphism between the two
parametrisations; it is smooth because the second parametrisation is an immersion, and it
advances by one period over a period because the two parametrisations run in the same direction
and are injective.

Hence the sum of the Gauss linking integrals of the ordered pairs of distinct circles of a
tangle without arcs depends only on its oriented image.

## Main statements

* `CurveReparam.contDiff_of_eq_comp`: a continuous change of parameter onto an immersed curve is
  smooth.
* `CurveReparam.exists_reparam`: the change of parameter between two parametrisations of one
  oriented closed curve.
* `Tangle.exists_reparam_of_orientedImage_eq`: tangles without arcs with the same oriented image
  are reparametrisations of each other.
* `Tangle.sum_linkingIntegral_eq_of_orientedImage_eq`: they have the same total linking.
* `Tangle.sum_linkingIntegral_of_isotopic_hopfLink`, `Tangle.sum_linkingIntegral_hopfPair`,
  `Tangle.sum_linkingIntegral_unlinkPair`: the values `-8π` on two linked circles and `0` on
  two unlinked circles.
-/

open Set Function Real
open scoped ContDiff Topology

namespace CurveReparam

/-- A continuous change of parameter onto an immersed curve is smooth: near each point it is a
coordinate of the curve followed by the local inverse of a coordinate of the immersion. -/
theorem contDiff_of_eq_comp {c d : ℝ → EuclideanSpace ℝ (Fin 3)} {θ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) (hd' : ∀ u, deriv d u ≠ 0) (hθ : Continuous θ)
    (h : ∀ t, c t = d (θ t)) : ContDiff ℝ ∞ θ := by
  refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
  obtain ⟨k, hk⟩ : ∃ k, deriv d (θ t₀) k ≠ 0 := by
    by_contra hall
    exact hd' (θ t₀) (by ext i; exact by_contra fun hi => hall ⟨i, hi⟩)
  have hg' : HasDerivAt (fun u => d u k) (deriv d (θ t₀) k) (θ t₀) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt _
      (hd.differentiable (by simp)).differentiableAt.hasDerivAt
  have hf : ContDiffAt ℝ ∞ (fun u => d u k) (θ t₀) := (contDiff_euclidean.1 hd k).contDiffAt
  have hf' : HasFDerivAt (fun u => d u k)
      ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv d (θ t₀) k) hk) : ℝ ≃L[ℝ] ℝ) :
        ℝ →L[ℝ] ℝ) (θ t₀) :=
    hg'.hasFDerivAt_equiv hk
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h1 : ContDiffAt ℝ ∞ (ContDiffAt.localInverse hf hf' hn) (d (θ t₀) k) :=
    ContDiffAt.to_localInverse hf hf' hn
  have h2 : ∀ᶠ u in 𝓝 (θ t₀), ContDiffAt.localInverse hf hf' hn (d u k) = u :=
    (ContDiffAt.hasStrictFDerivAt' hf hf' hn).eventually_left_inverse
  rw [← h t₀] at h1
  refine (h1.comp t₀ (contDiff_euclidean.1 hc k).contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hθ.continuousAt.eventually h2] with t ht
  show θ t = ContDiffAt.localInverse hf hf' hn (c t k)
  rw [h t]
  exact ht.symm

/-- The velocity of a closed curve given on the circle has the period of `Circle.exp`. -/
theorem deriv_eq_of_exp_eq {D : Circle → EuclideanSpace ℝ (Fin 3)} {a b : ℝ}
    (h : Circle.exp a = Circle.exp b) :
    deriv (fun t => D (Circle.exp t)) a = deriv (fun t => D (Circle.exp t)) b := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have e : (fun t : ℝ => D (Circle.exp t)) = fun t => D (Circle.exp (t + m * (2 * π))) := by
    funext t
    exact congrArg D (Circle.exp_eq_exp.2 ⟨-m, by push_cast; ring⟩)
  rw [hm]
  conv_rhs => rw [e]
  exact (deriv_comp_add_const (fun t => D (Circle.exp t)) (m * (2 * π)) b).symm

/-- **The change of parameter between two parametrisations of one oriented closed curve.** Let
`C` and `D` be injective maps of the circle into space that are smooth immersions in the angle,
and let every point of `C`, with its unit tangent, be a point of `D` with its unit tangent. Then
`C (Circle.exp t) = D (Circle.exp (θ t))` for a smooth map `θ` of the line that advances by `2π`
over a period. -/
theorem exists_reparam {C D : Circle → EuclideanSpace ℝ (Fin 3)}
    (hC : ContDiff ℝ ∞ fun t => C (Circle.exp t)) (hD : ContDiff ℝ ∞ fun t => D (Circle.exp t))
    (hD' : ∀ t, deriv (fun t => D (Circle.exp t)) t ≠ 0) (hCi : Injective C) (hDi : Injective D)
    (h : ∀ t, ∃ u, Tangle.unitTangent (fun t => C (Circle.exp t)) t =
      Tangle.unitTangent (fun t => D (Circle.exp t)) u) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, θ (t + 2 * π) = θ t + 2 * π) ∧
      ∀ t, C (Circle.exp t) = D (Circle.exp (θ t)) := by
  have hDc : Continuous D :=
    (isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous
      Circle.exp_surjective).continuous_iff.2 hD.continuous
  have hemb := hDc.isClosedEmbedding hDi
  choose u hu using h
  have hu1 : ∀ t, C (Circle.exp t) = D (Circle.exp (u t)) := fun t => congrArg Prod.fst (hu t)
  have hψ : Continuous fun t => Circle.exp (u t) := by
    refine hemb.isEmbedding.continuous_iff.2 ?_
    have e : (D ∘ fun t => Circle.exp (u t)) = fun t => C (Circle.exp t) :=
      funext fun t => (hu1 t).symm
    rw [e]
    exact hC.continuous
  obtain ⟨Θ, ⟨hΘ0, hΘ⟩, huniq⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun t => Circle.exp (u t), hψ⟩ : C(ℝ, Circle)) 0 (u 0) rfl
  have hΘ' : ∀ t, Circle.exp (Θ t) = Circle.exp (u t) := fun t => congrFun hΘ t
  have hcd : ∀ t, C (Circle.exp t) = D (Circle.exp (Θ t)) := fun t => by rw [hΘ' t, hu1 t]
  have hsm : ContDiff ℝ ∞ Θ := contDiff_of_eq_comp hC hD hD' Θ.continuous hcd
  -- the change of parameter is increasing
  have hpos : ∀ t, 0 < deriv Θ t := by
    intro t
    have hv := hD' (Θ t)
    have hchain : deriv (fun t => C (Circle.exp t)) t =
        deriv Θ t • deriv (fun t => D (Circle.exp t)) (Θ t) := by
      have e : (fun t => C (Circle.exp t)) = (fun t => D (Circle.exp t)) ∘ Θ := funext hcd
      rw [e]
      exact (((hD.differentiable (by simp)).differentiableAt.hasDerivAt).scomp t
        ((hsm.differentiable (by simp)).differentiableAt.hasDerivAt)).deriv
    have ht : ‖deriv (fun t => C (Circle.exp t)) t‖⁻¹ • deriv (fun t => C (Circle.exp t)) t =
        ‖deriv (fun t => D (Circle.exp t)) (Θ t)‖⁻¹ •
          deriv (fun t => D (Circle.exp t)) (Θ t) := by
      have := congrArg Prod.snd (hu t)
      rw [deriv_eq_of_exp_eq (hΘ' t)]
      exact this
    rw [hchain, smul_smul] at ht
    have hmul := smul_left_injective ℝ hv ht
    have hinv : 0 < ‖deriv (fun t => D (Circle.exp t)) (Θ t)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv)
    have hnn : 0 ≤ ‖deriv Θ t • deriv (fun t => D (Circle.exp t)) (Θ t)‖⁻¹ :=
      inv_nonneg.2 (norm_nonneg _)
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos hnn (not_lt.1 hneg)
    rw [hmul] at this
    exact absurd hinv (not_lt.2 this)
  have hmono : StrictMono Θ := strictMono_of_deriv_pos hpos
  -- the change of parameter advances by a multiple of the period
  have hper : ∀ t, Circle.exp (u (t + 2 * π)) = Circle.exp (u t) := by
    intro t
    apply hDi
    rw [← hu1, ← hu1, Circle.exp_add_two_pi]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Θ (2 * π) = Θ 0 + m * (2 * π) := by
    apply Circle.exp_eq_exp.1
    rw [hΘ', hΘ']
    have := hper 0
    rwa [zero_add] at this
  have hshift : ∀ t, Θ (t + 2 * π) = Θ t + m * (2 * π) := by
    have hcont : Continuous fun t => Θ (t + 2 * π) - m * (2 * π) :=
      (Θ.continuous.comp (continuous_id.add continuous_const)).sub continuous_const
    have e := huniq ⟨fun t => Θ (t + 2 * π) - m * (2 * π), hcont⟩ ⟨by
      show Θ (0 + 2 * π) - m * (2 * π) = u 0
      rw [zero_add, hm, add_sub_cancel_right, hΘ0], by
      funext t
      show Circle.exp (Θ (t + 2 * π) - m * (2 * π)) = Circle.exp (u t)
      rw [← hper t, ← hΘ' (t + 2 * π)]
      exact Circle.exp_eq_exp.2 ⟨-m, by push_cast; ring⟩⟩
    intro t
    have := congrArg (fun F : C(ℝ, ℝ) => F t) e
    simp only [ContinuousMap.coe_mk] at this
    linarith
  -- it advances by exactly one period
  have hm1 : m = 1 := by
    have h2π : (0 : ℝ) < 2 * π := by positivity
    have hlt : Θ 0 < Θ (2 * π) := hmono h2π
    rw [hm] at hlt
    have hm0 : (0 : ℝ) < m := by
      by_contra hle
      nlinarith [not_lt.1 hle]
    have hm0' : 0 < m := by exact_mod_cast hm0
    by_contra hne
    have hm2 : (2 : ℝ) ≤ m := by
      have : 2 ≤ m := by omega
      exact_mod_cast this
    obtain ⟨t₁, ht₁, ht₁'⟩ : ∃ t₁ ∈ Ioo 0 (2 * π), Θ t₁ = Θ 0 + 2 * π := by
      have hivt := intermediate_value_Ioo h2π.le Θ.continuous.continuousOn
      have hmem : Θ 0 + 2 * π ∈ Ioo (Θ 0) (Θ (2 * π)) := by
        rw [hm]
        constructor <;> nlinarith
      exact hivt hmem
    have he : Circle.exp t₁ = Circle.exp 0 := by
      apply hCi
      rw [hcd, hcd, ht₁', Circle.exp_add_two_pi]
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 he
    rw [zero_add] at hk
    have hk0 : (0 : ℝ) < k := by
      have := ht₁.1
      rw [hk] at this
      by_contra hle
      nlinarith [not_lt.1 hle]
    have hk1 : (k : ℝ) < 1 := by
      have := ht₁.2
      rw [hk] at this
      by_contra hle
      nlinarith [not_lt.1 hle]
    have hk0' : 0 < k := by exact_mod_cast hk0
    have hk1' : k < 1 := by exact_mod_cast hk1
    omega
  refine ⟨Θ, hsm, fun t => ?_, hcd⟩
  rw [hshift t, hm1]
  push_cast
  ring

end CurveReparam

namespace Knot

/-- The Gauss linking integral of two disjoint closed curves does not change when each of them
is run through a change of parameter that advances by one period over a period. -/
theorem linkingIntegral_comp_comp {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ContDiff ℝ 2 c₁) (h₂ : ContDiff ℝ 2 c₂) (hp₁ : Function.Periodic c₁ (2 * π))
    (hp₂ : Function.Periodic c₂ (2 * π)) (hne : ∀ s t, c₁ s ≠ c₂ t) {θ₁ θ₂ : ℝ → ℝ}
    (hθ₁ : ContDiff ℝ 2 θ₁) (hθ₂ : ContDiff ℝ 2 θ₂)
    (hd₁ : ∀ t, θ₁ (t + 2 * π) = θ₁ t + 2 * π) (hd₂ : ∀ t, θ₂ (t + 2 * π) = θ₂ t + 2 * π) :
    linkingIntegral (fun t => c₁ (θ₁ t)) (fun t => c₂ (θ₂ t)) = linkingIntegral c₁ c₂ :=
  GaussLinking.gaussLinking_comp_reparam (c₁ := fun s => coords3 (c₁ s))
    (c₂ := fun t => coords3 (c₂ t)) (φ₁ := θ₁) (φ₂ := θ₂) (T := 2 * π) (coords3.contDiff.comp h₁)
    (coords3.contDiff.comp h₂) (fun s => congrArg coords3 (hp₁ s))
    (fun t => congrArg coords3 (hp₂ t)) (fun s t h => hne s t (coords3_injective h)) hθ₁ hθ₂
    hd₁ hd₂

end Knot

namespace Tangle

variable {X X' : TangleSkeleton}

/-- A point of a circle of a tangle, with its unit tangent, lies in the oriented image. -/
theorem unitTangent_circ_mem (T : Tangle X) (i : Fin X.circles) (t : ℝ) :
    unitTangent (fun t => T.circ i (Circle.exp t)) t ∈ T.orientedImage :=
  Or.inl (mem_iUnion.2 ⟨i, mem_range_self t⟩)

/-- The oriented image of a tangle without arcs consists of the points of its circles with
their unit tangents. -/
theorem exists_circ_of_mem_orientedImage (T : Tangle X) (hX : X.arcs = 0)
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} (hq : q ∈ T.orientedImage) :
    ∃ i u, unitTangent (fun t => T.circ i (Circle.exp t)) u = q := by
  rcases hq with hq | hq
  · obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hq
    exact ⟨i, u, rfl⟩
  · obtain ⟨j, -⟩ := mem_iUnion.1 hq
    exact absurd j.isLt (by omega)

/-- The circles of a tangle are injective maps of the circle. -/
theorem injective_circ (T : Tangle X) (i : Fin X.circles) : Injective (T.circ i) := fun z w h =>
  (Prod.mk.inj (Sum.inl.inj (T.injective (a₁ := Sum.inl (i, z)) (a₂ := Sum.inl (i, w)) h))).2

/-- Two circles of a tangle that meet are the same circle. -/
theorem eq_of_circ_eq (T : Tangle X) {i j : Fin X.circles} {z w : Circle}
    (h : T.circ i z = T.circ j w) : i = j :=
  (Prod.mk.inj (Sum.inl.inj (T.injective (a₁ := Sum.inl (i, z)) (a₂ := Sum.inl (j, w)) h))).1

/-- Each circle of a tangle whose oriented image lies in that of a tangle without arcs lies on
one circle of the latter: the line is connected, and the parameters of the points on each
circle of the second tangle form a closed set. -/
theorem exists_circ_subset {T : Tangle X} {T' : Tangle X'} (hX' : X'.arcs = 0)
    (h : T.orientedImage ⊆ T'.orientedImage) (i : Fin X.circles) :
    ∃ j, ∀ z, ∃ w, T.circ i z = T'.circ j w := by
  have hex : ∀ t : ℝ, ∃ j w, T.circ i (Circle.exp t) = T'.circ j w := by
    intro t
    obtain ⟨j, u, hu⟩ := T'.exists_circ_of_mem_orientedImage hX' (h (T.unitTangent_circ_mem i t))
    exact ⟨j, Circle.exp u, (congrArg Prod.fst hu).symm⟩
  have hclosed : ∀ j, IsClosed {t : ℝ | T.circ i (Circle.exp t) ∈ range (T'.circ j)} := fun j =>
    (isCompact_range (T'.continuous_circ j)).isClosed.preimage
      ((T.continuous_circ i).comp Circle.exp.continuous)
  obtain ⟨j₀, w₀, hw₀⟩ := hex 0
  have hcompl : {t : ℝ | T.circ i (Circle.exp t) ∈ range (T'.circ j₀)}ᶜ =
      ⋃ j ∈ {j | j ≠ j₀}, {t : ℝ | T.circ i (Circle.exp t) ∈ range (T'.circ j)} := by
    ext t
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · intro ht
      obtain ⟨j, w, hw⟩ := hex t
      exact ⟨j, fun e => ht (e ▸ ⟨w, hw.symm⟩), w, hw.symm⟩
    · rintro ⟨j, hj, w, hw⟩ ⟨w', hw'⟩
      exact hj (T'.eq_of_circ_eq (hw.trans hw'.symm))
  have hclopen : IsClopen {t : ℝ | T.circ i (Circle.exp t) ∈ range (T'.circ j₀)} :=
    ⟨hclosed j₀, by
      rw [← isClosed_compl_iff, hcompl]
      exact (Set.toFinite _).isClosed_biUnion fun j _ => hclosed j⟩
  have huniv := hclopen.eq_univ ⟨0, w₀, hw₀.symm⟩
  refine ⟨j₀, fun z => ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  obtain ⟨w, hw⟩ : T.circ i (Circle.exp t) ∈ range (T'.circ j₀) := by
    have : t ∈ {t : ℝ | T.circ i (Circle.exp t) ∈ range (T'.circ j₀)} := huniv ▸ mem_univ t
    exact this
  exact ⟨w, hw.symm⟩

/-- **Tangles without arcs with the same oriented image are reparametrisations of each other**:
the circles correspond by a bijection, and each circle of the first is the corresponding circle
of the second run through a smooth change of parameter that advances by `2π` over a period. -/
theorem exists_reparam_of_orientedImage_eq {T : Tangle X} {T' : Tangle X'} (hX : X.arcs = 0)
    (hX' : X'.arcs = 0) (h : T.orientedImage = T'.orientedImage) :
    ∃ σ : Fin X.circles ≃ Fin X'.circles, ∀ i, ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
      (∀ t, θ (t + 2 * π) = θ t + 2 * π) ∧
      ∀ t, T.circ i (Circle.exp t) = T'.circ (σ i) (Circle.exp (θ t)) := by
  choose σ hσ using exists_circ_subset (T := T) (T' := T') hX' h.subset
  choose τ hτ using exists_circ_subset (T := T') (T' := T) hX h.superset
  have hl : LeftInverse τ σ := fun i => by
    obtain ⟨w, hw⟩ := hσ i 1
    obtain ⟨w', hw'⟩ := hτ (σ i) w
    exact (T.eq_of_circ_eq (hw.trans hw')).symm
  have hr : RightInverse τ σ := fun j => by
    obtain ⟨w, hw⟩ := hτ j 1
    obtain ⟨w', hw'⟩ := hσ (τ j) w
    exact (T'.eq_of_circ_eq (hw.trans hw')).symm
  refine ⟨⟨σ, τ, hl, hr⟩, fun i => ?_⟩
  refine CurveReparam.exists_reparam (T.circ_contDiff i) (T'.circ_contDiff (σ i))
    (T'.circ_deriv_ne_zero (σ i)) (T.injective_circ i) (T'.injective_circ (σ i)) fun t => ?_
  obtain ⟨j, u, hu⟩ :=
    T'.exists_circ_of_mem_orientedImage hX' (h ▸ T.unitTangent_circ_mem i t)
  obtain ⟨w, hw⟩ := hσ i (Circle.exp t)
  have hj : j = σ i := T'.eq_of_circ_eq ((congrArg Prod.fst hu).trans hw)
  subst hj
  exact ⟨u, hu.symm⟩

/-- **The total linking of the circles depends only on the oriented image**: tangles without
arcs, of any two skeletons, that have the same oriented image have the same sum of the Gauss
linking integrals of the ordered pairs of distinct circles. -/
theorem sum_linkingIntegral_eq_of_orientedImage_eq {T : Tangle X} {T' : Tangle X'}
    (hX : X.arcs = 0) (hX' : X'.arcs = 0) (h : T.orientedImage = T'.orientedImage) :
    (∑ i, ∑ j, if i = j then 0 else Knot.linkingIntegral (T.circleLink i) (T.circleLink j)) =
      ∑ i, ∑ j, if i = j then 0 else Knot.linkingIntegral (T'.circleLink i) (T'.circleLink j) := by
  obtain ⟨σ, hσ⟩ := exists_reparam_of_orientedImage_eq hX hX' h
  choose θ hθ hθp hθe using hσ
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · rw [if_pos hij, if_pos (congrArg σ hij)]
  · rw [if_neg hij, if_neg fun e => hij (σ.injective e)]
    have e1 : (T.circleLink i : ℝ → EuclideanSpace ℝ (Fin 3)) =
        fun t => T'.circleLink (σ i) (θ i t) := funext (hθe i)
    have e2 : (T.circleLink j : ℝ → EuclideanSpace ℝ (Fin 3)) =
        fun t => T'.circleLink (σ j) (θ j t) := funext (hθe j)
    rw [e1, e2]
    exact Knot.linkingIntegral_comp_comp ((T'.circ_contDiff (σ i)).of_le (by norm_cast))
      ((T'.circ_contDiff (σ j)).of_le (by norm_cast))
      (fun t => congrArg (T'.circ (σ i)) (Circle.exp_add_two_pi t))
      (fun t => congrArg (T'.circ (σ j)) (Circle.exp_add_two_pi t))
      (fun s t e => hij (σ.injective (T'.eq_of_circ_eq e)))
      ((hθ i).of_le (by norm_cast)) ((hθ j).of_le (by norm_cast)) (hθp i) (hθp j)

/-- Tangles on one skeleton whose circles form isotopic links have the same sum of the Gauss
linking integrals of the ordered pairs of distinct circles. -/
theorem sum_linkingIntegral_eq_of_isotopic {T T' : Tangle X}
    (h : T.circleLink.IsotopicB T'.circleLink) :
    (∑ i, ∑ j, if i = j then 0 else Knot.linkingIntegral (T.circleLink i) (T.circleLink j)) =
      ∑ i, ∑ j, if i = j then 0 else Knot.linkingIntegral (T'.circleLink i) (T'.circleLink j) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij]
  · rw [if_neg hij, if_neg hij, h.linkingIntegral_eq hij]

/-- A tangle of two circles that form a link isotopic to the Hopf link has the total linking
`-8π`: each of the two ordered pairs has the Gauss linking integral `-4π` of the Hopf link. -/
theorem sum_linkingIntegral_of_isotopic_hopfLink {T : Tangle (TangleSkeleton.ofCircles 2)}
    (h : T.circleLink.IsotopicB Knot.hopfLink) :
    (∑ i, ∑ j, if i = j then 0 else
      Knot.linkingIntegral (T.circleLink i) (T.circleLink j)) = -(8 * π) := by
  have key : ∀ i j : Fin 2, (if i = j then 0 else
      Knot.linkingIntegral (T.circleLink i) (T.circleLink j)) =
      if i = j then 0 else -(4 * π) := by
    intro i j
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij]
    · rw [if_neg hij, if_neg hij]
      exact (h.linkingIntegral_eq hij).trans (Knot.linkingIntegral_hopfLink hij)
  calc _ = ∑ i : Fin 2, ∑ j : Fin 2, (if i = j then (0 : ℝ) else -(4 * π)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j
    _ = -(8 * π) := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, if_pos rfl, if_pos rfl,
        if_neg (by decide), if_neg (by decide)]
      ring

/-- The two linked circles `hopfPair` have the total linking `-8π`. -/
theorem sum_linkingIntegral_hopfPair :
    (∑ i, ∑ j, if i = j then 0 else
      Knot.linkingIntegral (hopfPair.circleLink i) (hopfPair.circleLink j)) = -(8 * π) := by
  refine sum_linkingIntegral_of_isotopic_hopfLink ?_
  rw [hopfPair, circleLink_ofLink]
  exact Knot.hopfLink.homothety_isotopic (by norm_num) _

/-- The two unlinked circles `unlinkPair` have the total linking `0`. -/
theorem sum_linkingIntegral_unlinkPair :
    (∑ i, ∑ j, if i = j then 0 else
      Knot.linkingIntegral (unlinkPair.circleLink i) (unlinkPair.circleLink j)) = 0 := by
  have e : unlinkPair.circleLink = (Knot.unlink 2).homothety (1 / 2) (by norm_num) !₂[1, 0, 1] :=
    circleLink_ofLink _ _ _ _ _ _
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : i = j
  · rw [if_pos hij]
  · rw [if_neg hij, e]
    exact (((Knot.unlink 2).homothety_isotopic (by norm_num) _).linkingIntegral_eq hij).trans
      (Knot.linkingIntegral_unlink 2 i j)

end Tangle
