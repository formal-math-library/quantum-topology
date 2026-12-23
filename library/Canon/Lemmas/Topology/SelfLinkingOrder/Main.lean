/-
The self-linking integral is an invariant of order at most one.
-/
import Canon.Lemmas.Topology.SelfLinkingOrder.Resolution
import Canon.Lemmas.Topology.SelfLinkingOrder.Coherent
import Canon.Lemmas.Topology.SelfLinkingOrder.Curve

/-!
# The self-linking integral has order at most one

`SelfLinkingOrder.sum_limPushLinking_eq_zero`: let `K` be a singular framed knot with at least two
singularities (double points and zeros of the framing), and for every set `N` of double points and
every set `W` of zeros let `L N W`, framed by `fr N W`, be a resolution of `K` that is negative
exactly at the double points of `N` and positive exactly at the zeros of `W`.  Then the alternating
sum over all `N`, `W` of the limiting self-linking integrals of the resolutions vanishes.

The proof replaces the resolutions by a coherent family of small displacements of `K`
(`exists_coherent_displacements`), which has the same self-linking integrals
(`exists_knot_limPushLinking_eq`).  For that family the alternating sum of the Gauss integrands
vanishes unless the two parameters are near two different singular points, a set of parameters of
small measure on which the integrands are bounded; as the sum of the integrals is an integer
multiple of `4π`, it vanishes (`sum_gaussLinking_eq_zero`).
-/

open Set Function Filter Real GaussLinking ParametrizedKnot MeasureTheory
open scoped ContDiff InnerProductSpace Topology

noncomputable section

namespace SelfLinkingOrder

/-- A small multiple of a bounded vector is small. -/
theorem norm_smul_le_of_le_div {x C D : ℝ} (hx : 0 < x) (hxle : x ≤ D / (C + 1)) (hC : 0 ≤ C)
    (hD : 0 ≤ D) {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ≤ C) : ‖x • v‖ ≤ D := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx]
  calc x * ‖v‖ ≤ D / (C + 1) * C := mul_le_mul hxle hv (norm_nonneg _) (by positivity)
    _ ≤ D := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith

/-- The map `t ↦ e^{2πit}` is injective on a period. -/
theorem injOn_exp_two_pi_mul : InjOn (fun t : ℝ => Circle.exp (2 * π * t)) (Ioc (0 : ℝ) 1) := by
  intro t ht t' ht' h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hpi : (2 * π) ≠ 0 := by positivity
  have h1 : t = t' + m := by
    have : 2 * π * t = 2 * π * (t' + m) := by linarith
    exact mul_left_cancel₀ hpi this
  have h2 : |(m : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
  have h3 : m = 0 := by
    have : |m| < 1 := by exact_mod_cast h2
    exact Int.abs_lt_one_iff.1 this
  rw [h1, h3]
  simp

/-- **The self-linking integral has order at most one.**  Let `K` be a singular framed knot whose
double points form the finite set `doubles` and whose framing zeros form the finite set `zeros`,
with at least two singularities in all.  For every `N ⊆ doubles` and `W ⊆ zeros` let `L N W` be a
knot with a normal field `fr N W` such that the curves `K + s • (L N W - K)`, `0 < s ≤ 1`, are
injective with nowhere tangent fields `σ + s • (fr N W - σ)`, such that `L N W` is negative exactly
at the double points of `N` (the determinant of the two velocities of `K` and the difference of the
two branches of `L N W` is negative there, positive at the others), and such that `fr N W` is
positive exactly at the zeros of `W`.  Then the alternating sum of the limiting linking integrals
of the knots `L N W` with their push-offs along `fr N W` is zero. -/
theorem sum_limPushLinking_eq_zero (K : SingularFramedKnot)
    {doubles : Finset (EuclideanSpace ℝ (Fin 3))}
    {zeros : Finset Circle} (hd : (doubles : Set (EuclideanSpace ℝ (Fin 3))) = K.doublePoints)
    (hz : (zeros : Set Circle) = {z | K.frame.toFun z = 0})
    (L : Finset (EuclideanSpace ℝ (Fin 3)) → Finset Circle → ParametrizedKnot)
    (fr : Finset (EuclideanSpace ℝ (Fin 3)) → Finset Circle → Circle → EuclideanSpace ℝ (Fin 3))
    (hfr : ∀ N W, ContDiff ℝ ∞ fun t => fr N W (Circle.exp t))
    (hfrn : ∀ N W t,
      ⟪fr N W (Circle.exp t), deriv (fun t => (L N W).toFun (Circle.exp t)) t⟫_ℝ = 0)
    (hres : ∀ N ⊆ doubles, ∀ W ⊆ zeros, ∀ s ∈ Ioc (0 : ℝ) 1,
      Injective (fun z => K.toFun z + s • ((L N W).toFun z - K.toFun z)) ∧
      ∀ t, LinearIndependent ℝ
        ![deriv (fun t => K.toFun (Circle.exp t) +
            s • ((L N W).toFun (Circle.exp t) - K.toFun (Circle.exp t))) t,
          K.frame.toFun (Circle.exp t) +
            s • (fr N W (Circle.exp t) - K.frame.toFun (Circle.exp t))])
    (hdbl : ∀ N ⊆ doubles, ∀ W ⊆ zeros, ∀ a b, Circle.exp a ≠ Circle.exp b →
      K.toFun (Circle.exp a) = K.toFun (Circle.exp b) →
      (K.toFun (Circle.exp a) ∈ N → det3E (deriv (fun t => K.toFun (Circle.exp t)) a)
        (deriv (fun t => K.toFun (Circle.exp t)) b)
        ((L N W).toFun (Circle.exp a) - (L N W).toFun (Circle.exp b)) < 0) ∧
      (K.toFun (Circle.exp a) ∉ N → 0 < det3E (deriv (fun t => K.toFun (Circle.exp t)) a)
        (deriv (fun t => K.toFun (Circle.exp t)) b)
        ((L N W).toFun (Circle.exp a) - (L N W).toFun (Circle.exp b))))
    (hzero : ∀ N ⊆ doubles, ∀ W ⊆ zeros, ∀ t, K.frame.toFun (Circle.exp t) = 0 →
      (Circle.exp t ∈ W → 0 < det3E (deriv (fun t => K.toFun (Circle.exp t)) t)
        (deriv (fun t => K.frame.toFun (Circle.exp t)) t) (fr N W (Circle.exp t))) ∧
      (Circle.exp t ∉ W → det3E (deriv (fun t => K.toFun (Circle.exp t)) t)
        (deriv (fun t => K.frame.toFun (Circle.exp t)) t) (fr N W (Circle.exp t)) < 0))
    (hcard : 1 < doubles.card + zeros.card) :
    ∑ N ∈ doubles.powerset, ∑ W ∈ zeros.powerset,
      (-1 : ℝ) ^ (N.card + W.card) * (L N W).limPushLinking (fr N W) = 0 := by
  classical
  -- the singular points and their distances
  set P : Finset (EuclideanSpace ℝ (Fin 3)) := doubles ∪ zeros.image K.toFun with hP
  obtain ⟨dm, hdm, hsep⟩ : ∃ dm > 0, ∀ p ∈ P, ∀ q ∈ P, p ≠ q → dm ≤ dist p q := by
    obtain ⟨δ, hδ, hle⟩ := exists_pos_forall_le_of_finset ((P ×ˢ P).filter fun x => x.1 ≠ x.2)
      (fun x => dist x.1 x.2) (fun x hx => dist_pos.2 (Finset.mem_filter.1 hx).2)
    exact ⟨δ, hδ, fun p hp q hq hpq =>
      hle (p, q) (Finset.mem_filter.2 ⟨Finset.mk_mem_product hp hq, hpq⟩)⟩
  have hPd : ∀ p ∈ doubles, p ∈ P := fun p hp => Finset.mem_union_left _ hp
  have hPz : ∀ w ∈ zeros, K.toFun w ∈ P := fun w hw =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
  obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ : ∃ p₁ ∈ P, ∃ p₂ ∈ P, p₁ ≠ p₂ := by
    by_cases h1 : 1 < doubles.card
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h1
      exact ⟨a, hPd a ha, b, hPd b hb, hab⟩
    · by_cases h2 : 1 < zeros.card
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
        exact ⟨_, hPz a ha, _, hPz b hb, fun h => hab (toFun_injOn_zeros K hd hz ha h)⟩
      · obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < doubles.card)
        obtain ⟨w, hw⟩ := Finset.card_pos.1 (by omega : 0 < zeros.card)
        exact ⟨p, hPd p hp, _, hPz w hw, fun h => toFun_notMem_doubles K hd hz hw (h ▸ hp)⟩
  -- a bound for the velocity of `K`
  obtain ⟨Vκ, hVκ0, hVκ⟩ := exists_forall_norm_le
    (f := deriv fun t => K.toFun (Circle.exp t))
    (contDiff_infty_iff_deriv.1 K.contDiff').2.continuous
    (fun t t' h => deriv_exp_congr K.toFun h)
  -- the constants
  set A : Finset (Finset (EuclideanSpace ℝ (Fin 3)) × Finset Circle) :=
    doubles.powerset ×ˢ zeros.powerset with hA
  have hAmem : ∀ T : Finset (EuclideanSpace ℝ (Fin 3)) × Finset Circle,
      T ∈ A ↔ T.1 ⊆ doubles ∧ T.2 ⊆ zeros := fun T => by
    rw [hA, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
  set B : ℝ := 6 * (2 * π * (Vκ + 1)) * (2 * π * (Vκ + 1 + 1)) / (dm / 2) ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  set c : ℝ := A.card * B with hc
  have hc0 : 0 ≤ c := by positivity
  -- the radius of the balls around the singular points
  obtain ⟨r, hr, hrdm, hvol⟩ := exists_pos_volume_preimage_lt
    (f := fun t : ℝ => K.toFun (Circle.exp (2 * π * t)))
    (K.contDiff'.continuous.comp (continuous_const.mul continuous_id)) P
    (fun p _ => Set.Finite.of_finite_image
      ((finite_fibre K.toSingularKnot p).subset (by
        rintro _ ⟨t, ht, rfl⟩
        exact ht.2))
      (injOn_exp_two_pi_mul.mono fun t ht => ht.1))
    (δ := min 1 (π / (c + 1))) (r₀ := dm / 16) (by positivity) (by positivity)
  set S : Set ℝ := Ioc (0 : ℝ) 1 ∩
    ⋃ p ∈ P, (fun t : ℝ => K.toFun (Circle.exp (2 * π * t))) ⁻¹' Metric.closedBall p r with hS
  have hsmall : A.card * B * volume.real S ^ 2 < 4 * π := by
    have hv0 : 0 ≤ volume.real S := measureReal_nonneg
    have hv1 : volume.real S < 1 := hvol.trans_le (min_le_left _ _)
    have hv2 : volume.real S < π / (c + 1) := hvol.trans_le (min_le_right _ _)
    have h1 : volume.real S ^ 2 ≤ volume.real S := by nlinarith
    have h2 : c * volume.real S ≤ c * (π / (c + 1)) := mul_le_mul_of_nonneg_left hv2.le hc0
    have h3 : c * (π / (c + 1)) ≤ π := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [pi_pos]
    calc A.card * B * volume.real S ^ 2 ≤ c * volume.real S :=
          mul_le_mul_of_nonneg_left h1 hc0
      _ ≤ π := h2.trans h3
      _ < 4 * π := by linarith [pi_pos]
  have hr16 : r ≤ dm / 16 := hrdm
  -- the coherent displacements
  obtain ⟨e, ge, hes, hges, htogN, htogW, hsign⟩ := exists_coherent_displacements K hd hz L fr hfr
    hdbl hzero hr
    (fun p hp q hq hpq => (by linarith : r ≤ dm).trans (hsep p (hPd p hp) q (hPd q hq) hpq))
    (fun p hp w hw => (by linarith : r ≤ dm).trans (hsep p (hPd p hp) _ (hPz w hw)
      fun h => toFun_notMem_doubles K hd hz hw (h ▸ hp)))
    (fun w hw w' hw' hww => (by linarith : r ≤ dm).trans (hsep _ (hPz w hw) _ (hPz w' hw')
      fun h => hww (toFun_injOn_zeros K hd hz hw h)))
  -- the size of the displacements
  have hs₀ : ∀ T ∈ A, ∃ s₀ > 0, ∀ s ∈ Ioc (0 : ℝ) s₀, ∀ u ∈ Icc (0 : ℝ) 1,
      Injective (fun z => K.toFun z +
        s • ((1 - u) • ((L T.1 T.2).toFun z - K.toFun z) + u • e T.1 T.2 z)) ∧
      ∀ t, LinearIndependent ℝ
        ![deriv (fun t => K.toFun (Circle.exp t) +
            s • ((1 - u) • ((L T.1 T.2).toFun (Circle.exp t) - K.toFun (Circle.exp t)) +
              u • e T.1 T.2 (Circle.exp t))) t,
          K.frame.toFun (Circle.exp t) +
            s • ((1 - u) • (fr T.1 T.2 (Circle.exp t) - K.frame.toFun (Circle.exp t)) +
              u • ge T.1 T.2 (Circle.exp t))] := fun T hT =>
    exists_pos_forall_mix K (d₀ := fun z => (L T.1 T.2).toFun z - K.toFun z) (d₁ := e T.1 T.2)
      (g₀ := fun z => fr T.1 T.2 z - K.frame.toFun z) (g₁ := ge T.1 T.2)
      ((L T.1 T.2).contDiff'.sub K.contDiff') (hes _ _) ((hfr _ _).sub K.frame.contDiff')
      (hges _ _) (hsign T.1 ((hAmem T).1 hT).1 T.2 ((hAmem T).1 hT).2).1
      (hsign T.1 ((hAmem T).1 hT).1 T.2 ((hAmem T).1 hT).2).2
  choose! s₀ hs₀pos hs₀ using hs₀
  have hCe : ∀ T : Finset (EuclideanSpace ℝ (Fin 3)) × Finset Circle, ∃ C, 0 ≤ C ∧
      ∀ t, ‖e T.1 T.2 (Circle.exp t)‖ ≤ C := fun T =>
    exists_forall_norm_le (hes _ _).continuous fun t t' h => by rw [h]
  choose Ce hCe0 hCe using hCe
  have hCe' : ∀ T : Finset (EuclideanSpace ℝ (Fin 3)) × Finset Circle, ∃ C, 0 ≤ C ∧
      ∀ t, ‖deriv (fun t => e T.1 T.2 (Circle.exp t)) t‖ ≤ C := fun T =>
    exists_forall_norm_le (contDiff_infty_iff_deriv.1 (hes _ _)).2.continuous
      fun t t' h => deriv_exp_congr _ h
  choose Ce' hCe'0 hCe' using hCe'
  obtain ⟨s, hs, hsle⟩ := exists_pos_forall_le_of_finset A
    (fun T => min (min (s₀ T) 1) (min (dm / 8 / (Ce T + 1)) (1 / (Ce' T + 1))))
    (fun T hT => lt_min (lt_min (hs₀pos T hT) one_pos)
      (lt_min (div_pos (by positivity) (by linarith [hCe0 T]))
        (div_pos one_pos (by linarith [hCe'0 T]))))
  have hT₀ : ((∅ : Finset (EuclideanSpace ℝ (Fin 3))), (∅ : Finset Circle)) ∈ A :=
    (hAmem _).2 ⟨Finset.empty_subset _, Finset.empty_subset _⟩
  have hs1 : s ≤ 1 := (hsle _ hT₀).trans ((min_le_left _ _).trans (min_le_right _ _))
  -- the knots of the coherent family
  have hM : ∀ T ∈ A, ∃ M : ParametrizedKnot,
      (∀ z, M.toFun z = K.toFun z + s • e T.1 T.2 z) ∧
      (∀ t, LinearIndependent ℝ ![deriv (fun t => M.toFun (Circle.exp t)) t,
        K.frame.toFun (Circle.exp t) + s • ge T.1 T.2 (Circle.exp t)]) ∧
      (L T.1 T.2).limPushLinking (fr T.1 T.2) =
        M.limPushLinking (normalPart M.toFun fun z => K.frame.toFun z + s • ge T.1 T.2 z) :=
    fun T hT => exists_knot_limPushLinking_eq K (L T.1 T.2) (hfr _ _) (hfrn _ _) (hes _ _)
      (hges _ _) (hres T.1 ((hAmem T).1 hT).1 T.2 ((hAmem T).1 hT).2) ⟨hs, hs1⟩
      (hs₀ T hT s ⟨hs, (hsle T hT).trans ((min_le_left _ _).trans (min_le_left _ _))⟩)
  have : Nonempty ParametrizedKnot := ⟨L ∅ ∅⟩
  choose! M hMf hMli hMeq using hM
  -- the framings of the coherent family
  set φ : Finset (EuclideanSpace ℝ (Fin 3)) × Finset Circle → Circle → EuclideanSpace ℝ (Fin 3) :=
    fun T z => K.frame.toFun z + s • ge T.1 T.2 z with hφ
  set ν : Finset (EuclideanSpace ℝ (Fin 3)) × Finset Circle → Circle → EuclideanSpace ℝ (Fin 3) :=
    fun T => normalPart (M T).toFun (φ T) with hν
  have hφs : ∀ T, ContDiff ℝ ∞ fun t => φ T (Circle.exp t) := fun T =>
    K.frame.contDiff'.add ((hges _ _).const_smul s)
  have hνs : ∀ T, ContDiff ℝ ∞ fun t => ν T (Circle.exp t) := fun T =>
    contDiff_normalPart (M T).contDiff' (hφs T) (M T).deriv_ne_zero'
  have hνn : ∀ T t, ⟪ν T (Circle.exp t), deriv (fun t => (M T).toFun (Circle.exp t)) t⟫_ℝ = 0 :=
    fun T t => inner_normalPart _ _ ((M T).deriv_ne_zero' t)
  have hν0 : ∀ T ∈ A, ∀ z, ν T z ≠ 0 := fun T hT z =>
    normalPart_ne_zero (c := (M T).toFun) (φ := φ T) (hMli T hT) z
  have hCν : ∀ T : Finset (EuclideanSpace ℝ (Fin 3)) × Finset Circle, ∃ C, 0 ≤ C ∧
      ∀ t, ‖ν T (Circle.exp t)‖ ≤ C := fun T =>
    exists_forall_norm_le (hνs T).continuous fun t t' h => by rw [h]
  choose Cν hCν0 hCν using hCν
  have hCν' : ∀ T : Finset (EuclideanSpace ℝ (Fin 3)) × Finset Circle, ∃ C, 0 ≤ C ∧
      ∀ t, ‖deriv (fun t => ν T (Circle.exp t)) t‖ ≤ C := fun T =>
    exists_forall_norm_le (contDiff_infty_iff_deriv.1 (hνs T)).2.continuous
      fun t t' h => deriv_exp_congr _ h
  choose Cν' hCν'0 hCν' using hCν'
  -- the pushing distance
  have hε₀ : ∀ T ∈ A, ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      (∀ a b, (M T).curve a ≠ (M T).curve b + ε • circleField (ν T) b) ∧
      (M T).pushLinking (ν T) ε = (M T).limPushLinking (ν T) := fun T hT =>
    exists_pos_forall_pushLinking (M T) (hνs T) (hνn T) (hν0 T hT)
  choose! ε₀ hε₀pos hε₀ using hε₀
  obtain ⟨ε, hε, hεle⟩ := exists_pos_forall_le_of_finset A
    (fun T => min (ε₀ T) (min (dm / 8 / (Cν T + 1)) (1 / (Cν' T + 1))))
    (fun T hT => lt_min (hε₀pos T hT)
      (lt_min (div_pos (by positivity) (by linarith [hCν0 T]))
        (div_pos one_pos (by linarith [hCν'0 T]))))
  have hεmem : ∀ T ∈ A, ε ∈ Ioc (0 : ℝ) (ε₀ T) := fun T hT =>
    ⟨hε, (hεle T hT).trans (min_le_left _ _)⟩
  -- the alternating sum in terms of the coherent family
  have hsum : ∑ N ∈ doubles.powerset, ∑ W ∈ zeros.powerset,
      (-1 : ℝ) ^ (N.card + W.card) * (L N W).limPushLinking (fr N W) =
      ∑ T ∈ A, (-1 : ℝ) ^ (T.1.card + T.2.card) *
        gaussLinking 1 (M T).curve (fun t => (M T).curve t + ε • circleField (ν T) t) := by
    rw [hA, Finset.sum_product' (f := fun N W => (-1 : ℝ) ^ (N.card + W.card) *
      gaussLinking 1 (M (N, W)).curve
        (fun t => (M (N, W)).curve t + ε • circleField (ν (N, W)) t))]
    refine Finset.sum_congr rfl fun N hN => Finset.sum_congr rfl fun W hW => ?_
    have hT : (N, W) ∈ A := Finset.mk_mem_product hN hW
    rw [hMeq (N, W) hT, ← (hε₀ (N, W) hT ε (hεmem _ hT)).2]
    rfl
  rw [hsum]
  -- bounds along the coherent family
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := by norm_cast
  have hMV : ∀ T ∈ A, ∀ θ, ‖deriv (fun θ => (M T).toFun (Circle.exp θ)) θ‖ ≤ Vκ + 1 := by
    intro T hT θ
    have hfun : (fun θ => (M T).toFun (Circle.exp θ)) =
        fun θ => K.toFun (Circle.exp θ) + s • e T.1 T.2 (Circle.exp θ) :=
      funext fun θ => hMf T hT _
    have hd : deriv (fun θ => K.toFun (Circle.exp θ) + s • e T.1 T.2 (Circle.exp θ)) θ =
        deriv (fun t => K.toFun (Circle.exp t)) θ +
          s • deriv (fun t => e T.1 T.2 (Circle.exp t)) θ :=
      (((contDiff_infty_iff_deriv.1 K.contDiff').1 θ).hasDerivAt.add
        (((contDiff_infty_iff_deriv.1 (hes T.1 T.2)).1 θ).hasDerivAt.const_smul s)).deriv
    rw [hfun, hd]
    exact (norm_add_le _ _).trans (add_le_add (hVκ θ) (norm_smul_le_of_le_div hs
      ((hsle T hT).trans ((min_le_right _ _).trans (min_le_right _ _))) (hCe'0 T) zero_le_one
      (hCe' T θ)))
  have hse : ∀ T ∈ A, ∀ z, ‖s • e T.1 T.2 z‖ ≤ dm / 8 := by
    intro T hT z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact norm_smul_le_of_le_div hs
      ((hsle T hT).trans ((min_le_right _ _).trans (min_le_left _ _))) (hCe0 T) (by positivity)
      (hCe T t)
  have hεν : ∀ T ∈ A, ∀ z, ‖ε • ν T z‖ ≤ dm / 8 := by
    intro T hT z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact norm_smul_le_of_le_div hε
      ((hεle T hT).trans ((min_le_right _ _).trans (min_le_left _ _))) (hCν0 T) (by positivity)
      (hCν T t)
  have hεν' : ∀ T ∈ A, ∀ θ, ‖ε • deriv (fun θ => ν T (Circle.exp θ)) θ‖ ≤ 1 := fun T hT θ =>
    norm_smul_le_of_le_div hε ((hεle T hT).trans ((min_le_right _ _).trans (min_le_right _ _)))
      (hCν'0 T) zero_le_one (hCν' T θ)
  -- the integrands
  set h : Finset (EuclideanSpace ℝ (Fin 3)) × Finset Circle → ℝ → ℝ → ℝ := fun T a b =>
    gaussIntegrand (deriv (M T).curve a)
      (deriv (fun t => (M T).curve t + ε • circleField (ν T) t) b)
      ((M T).curve a - ((M T).curve b + ε • circleField (ν T) b)) with hh
  refine sum_gaussLinking_eq_zero A (fun T => (-1 : ℝ) ^ (T.1.card + T.2.card))
    (fun T _ => neg_one_pow_eq_or ℝ _) (fun T => (M T).curve)
    (fun T t => (M T).curve t + ε • circleField (ν T) t)
    (fun T _ => (contDiff_curve (M T)).of_le h1le)
    (fun T _ => ((contDiff_curve (M T)).add
      ((contDiff_circleField (hνs T)).const_smul ε)).of_le h1le)
    (fun T _ t => (M T).curve_add_one t)
    (fun T _ t => by simp only [(M T).curve_add_one t, circleField_add_one (ν T) t])
    (fun T hT a b => (hε₀ T hT ε (hεmem T hT)).1 a b)
    (S := S) inter_subset_left hB0 ?_ hsmall
  intro a ha b hb
  show (∑ T ∈ A, (-1 : ℝ) ^ (T.1.card + T.2.card) * h T a b = 0) ∨
    (a ∈ S ∧ b ∈ S ∧ ∀ T ∈ A, |h T a b| ≤ B)
  by_cases hq : ∃ q ∈ P, r < dist (K.toFun (Circle.exp (2 * π * a))) q ∧
      r < dist (K.toFun (Circle.exp (2 * π * b))) q
  · -- a singular point far from both parameters: the integrands cancel in pairs
    left
    obtain ⟨q, hqP, hqa, hqb⟩ := hq
    have hO : IsOpen {θ : ℝ | r < dist (K.toFun (Circle.exp θ)) q} :=
      isOpen_lt continuous_const (K.contDiff'.continuous.dist continuous_const)
    rcases Finset.mem_union.1 hqP with hqd | hqz
    · have key : ∀ N ⊆ doubles.erase q, ∀ W ∈ zeros.powerset,
          h (insert q N, W) a b = h (N, W) a b := by
        intro N hN W hW
        have hN' : N ⊆ doubles := hN.trans (Finset.erase_subset _ _)
        have hqN : q ∉ N := fun h' => Finset.notMem_erase q doubles (hN h')
        have hT : (N, W) ∈ A := (hAmem _).2 ⟨hN', Finset.mem_powerset.1 hW⟩
        have hT' : (insert q N, W) ∈ A :=
          (hAmem _).2 ⟨Finset.insert_subset hqd hN', Finset.mem_powerset.1 hW⟩
        exact gaussIntegrand_congr_of_eqOn (M := M (N, W)) (M' := M (insert q N, W))
          (φ := φ (N, W)) (φ' := φ (insert q N, W)) hO
          (fun θ hθ => by
            rw [hMf _ hT', hMf _ hT]
            exact congrArg (fun v => K.toFun (Circle.exp θ) + s • v)
              (htogN N W q hqN _ (le_of_lt hθ)).1)
          (fun θ hθ => congrArg (fun v => K.frame.toFun (Circle.exp θ) + s • v)
            (htogN N W q hqN _ (le_of_lt hθ)).2) hqa hqb ε
      rw [hA, Finset.sum_product'
        (f := fun N W => (-1 : ℝ) ^ (N.card + W.card) * h (N, W) a b)]
      have hre : ∀ N ∈ doubles.powerset,
          ∑ W ∈ zeros.powerset, (-1 : ℝ) ^ (N.card + W.card) * h (N, W) a b =
            (-1 : ℝ) ^ N.card * ∑ W ∈ zeros.powerset, (-1 : ℝ) ^ W.card * h (N, W) a b :=
        fun N _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun W _ => by rw [pow_add, mul_assoc]
      rw [Finset.sum_congr rfl hre]
      exact sum_powerset_neg_one_pow_card_mul_eq_zero hqd _ fun N hN =>
        Finset.sum_congr rfl fun W hW => by rw [key N hN W hW]
    · obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.1 hqz
      have key : ∀ W ⊆ zeros.erase w₀, ∀ N ∈ doubles.powerset,
          h (N, insert w₀ W) a b = h (N, W) a b := by
        intro W hW N hN
        have hW' : W ⊆ zeros := hW.trans (Finset.erase_subset _ _)
        have hwW : w₀ ∉ W := fun h' => Finset.notMem_erase w₀ zeros (hW h')
        have hT : (N, W) ∈ A := (hAmem _).2 ⟨Finset.mem_powerset.1 hN, hW'⟩
        have hT' : (N, insert w₀ W) ∈ A :=
          (hAmem _).2 ⟨Finset.mem_powerset.1 hN, Finset.insert_subset hw₀ hW'⟩
        exact gaussIntegrand_congr_of_eqOn (M := M (N, W)) (M' := M (N, insert w₀ W))
          (φ := φ (N, W)) (φ' := φ (N, insert w₀ W)) hO
          (fun θ hθ => by
            rw [hMf _ hT', hMf _ hT]
            exact congrArg (fun v => K.toFun (Circle.exp θ) + s • v)
              (htogW N W w₀ hwW _ (le_of_lt hθ)).1)
          (fun θ hθ => congrArg (fun v => K.frame.toFun (Circle.exp θ) + s • v)
            (htogW N W w₀ hwW _ (le_of_lt hθ)).2) hqa hqb ε
      rw [hA, Finset.sum_product'
        (f := fun N W => (-1 : ℝ) ^ (N.card + W.card) * h (N, W) a b), Finset.sum_comm]
      have hre : ∀ W ∈ zeros.powerset,
          ∑ N ∈ doubles.powerset, (-1 : ℝ) ^ (N.card + W.card) * h (N, W) a b =
            (-1 : ℝ) ^ W.card * ∑ N ∈ doubles.powerset, (-1 : ℝ) ^ N.card * h (N, W) a b :=
        fun W _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun N _ => by
            rw [pow_add]
            ring
      rw [Finset.sum_congr rfl hre]
      exact sum_powerset_neg_one_pow_card_mul_eq_zero hw₀ _ fun W hW =>
        Finset.sum_congr rfl fun N hN => by rw [key W hW N hN]
  · -- the two parameters are near two different singular points: the integrands are bounded
    right
    push Not at hq
    have hfar : ∀ q ∈ P, ∀ q' ∈ P, q ≠ q' → ∀ v : EuclideanSpace ℝ (Fin 3), dist v q ≤ r →
        r < dist v q' := by
      intro q hq' q' hq'' hne v hv
      by_contra hcon
      push Not at hcon
      have h1 := hsep q hq' q' hq'' hne
      have h2 := dist_triangle_left q q' v
      linarith
    obtain ⟨q, hqP, q', hq'P, hqq', hxq, hyq'⟩ : ∃ q ∈ P, ∃ q' ∈ P, q ≠ q' ∧
        dist (K.toFun (Circle.exp (2 * π * a))) q ≤ r ∧
        dist (K.toFun (Circle.exp (2 * π * b))) q' ≤ r := by
      by_cases h1 : dist (K.toFun (Circle.exp (2 * π * a))) p₁ ≤ r
      · exact ⟨p₁, hp₁, p₂, hp₂, hp₁₂, h1, hq p₂ hp₂ (hfar p₁ hp₁ p₂ hp₂ hp₁₂ _ h1)⟩
      · push Not at h1
        have h2 := hq p₁ hp₁ h1
        by_cases h3 : dist (K.toFun (Circle.exp (2 * π * a))) p₂ ≤ r
        · exact ⟨p₂, hp₂, p₁, hp₁, hp₁₂.symm, h3, h2⟩
        · push Not at h3
          exact absurd (hq p₂ hp₂ h3) (not_le.2 (hfar p₁ hp₁ p₂ hp₂ hp₁₂ _ h2))
    refine ⟨⟨ha, mem_iUnion₂.2 ⟨q, hqP, Metric.mem_closedBall.2 hxq⟩⟩,
      ⟨hb, mem_iUnion₂.2 ⟨q', hq'P, Metric.mem_closedBall.2 hyq'⟩⟩, fun T hT => ?_⟩
    have hxy : dm - 2 * r ≤
        dist (K.toFun (Circle.exp (2 * π * a))) (K.toFun (Circle.exp (2 * π * b))) := by
      have h1 := hsep q hqP q' hq'P hqq'
      have h2 := dist_triangle4 q (K.toFun (Circle.exp (2 * π * a)))
        (K.toFun (Circle.exp (2 * π * b))) q'
      rw [dist_comm q (K.toFun (Circle.exp (2 * π * a)))] at h2
      linarith
    have hdist : dm / 2 ≤ ‖(M T).toFun (Circle.exp (2 * π * a)) -
        ((M T).toFun (Circle.exp (2 * π * b)) + ε • ν T (Circle.exp (2 * π * b)))‖ := by
      rw [hMf T hT, hMf T hT]
      have e1 : K.toFun (Circle.exp (2 * π * a)) + s • e T.1 T.2 (Circle.exp (2 * π * a)) -
          (K.toFun (Circle.exp (2 * π * b)) + s • e T.1 T.2 (Circle.exp (2 * π * b)) +
            ε • ν T (Circle.exp (2 * π * b))) =
          (K.toFun (Circle.exp (2 * π * a)) - K.toFun (Circle.exp (2 * π * b))) -
          (s • e T.1 T.2 (Circle.exp (2 * π * b)) + ε • ν T (Circle.exp (2 * π * b)) -
            s • e T.1 T.2 (Circle.exp (2 * π * a))) := by abel
      rw [e1]
      have h1 := norm_sub_norm_le
        (K.toFun (Circle.exp (2 * π * a)) - K.toFun (Circle.exp (2 * π * b)))
        (s • e T.1 T.2 (Circle.exp (2 * π * b)) + ε • ν T (Circle.exp (2 * π * b)) -
          s • e T.1 T.2 (Circle.exp (2 * π * a)))
      have h2 : ‖s • e T.1 T.2 (Circle.exp (2 * π * b)) + ε • ν T (Circle.exp (2 * π * b)) -
          s • e T.1 T.2 (Circle.exp (2 * π * a))‖ ≤ dm / 8 + dm / 8 + dm / 8 :=
        (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (hse T hT _) (hεν T hT _))) (hse T hT _))
      rw [← dist_eq_norm] at h1
      linarith
    exact abs_gaussIntegrand_curve_le (M T) (hνs T) (hMV T hT) (hεν' T hT) (by positivity) hdist

end SelfLinkingOrder
