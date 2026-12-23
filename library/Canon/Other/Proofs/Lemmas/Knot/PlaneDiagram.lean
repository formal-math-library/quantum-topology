import Canon.Other.Proofs.Knot.Diagram.Plane
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Crossings of a plane diagram

The double points of a plane diagram are isolated, hence finitely many, and every plane diagram
is the projection of a link: lift the branches passing under to height zero and the others above.
-/

noncomputable section

open Set Filter Topology

namespace Canon

namespace PlaneDiagram

variable (D : PlaneDiagram)

/-- The mean value theorem with end points in either order. -/
lemma exists_slope {g : ℝ → ℝ} (hg : Differentiable ℝ g) (a s : ℝ) :
    ∃ u ∈ uIcc a s, g s - g a = deriv g u * (s - a) := by
  rcases lt_trichotomy a s with h | rfl | h
  · obtain ⟨u, hu, he⟩ := exists_deriv_eq_slope g h hg.continuous.continuousOn hg.differentiableOn
    exact ⟨u, Ioo_subset_Icc_self.trans Icc_subset_uIcc hu, by
      rw [he, div_mul_cancel₀]; linarith⟩
  · exact ⟨a, left_mem_uIcc, by simp⟩
  · obtain ⟨u, hu, he⟩ := exists_deriv_eq_slope g h hg.continuous.continuousOn hg.differentiableOn
    exact ⟨u, Ioo_subset_Icc_self.trans Icc_subset_uIcc' hu, by
      rw [he]; field_simp [show a - s ≠ 0 by linarith]; ring⟩

lemma differentiable_curve (i : Fin D.numComponents) : Differentiable ℝ (D.curve i) :=
  (D.smooth i).differentiable (by simp)

lemma continuous_deriv_curve (i : Fin D.numComponents) : Continuous (deriv (D.curve i)) :=
  (D.smooth i).continuous_deriv (by simp)

lemma hasDerivAt_fst (i : Fin D.numComponents) (t : ℝ) :
    HasDerivAt (fun u => (D.curve i u).1) (deriv (D.curve i) t).1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    (D.differentiable_curve i t).hasDerivAt

lemma hasDerivAt_snd (i : Fin D.numComponents) (t : ℝ) :
    HasDerivAt (fun u => (D.curve i u).2) (deriv (D.curve i) t).2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    (D.differentiable_curve i t).hasDerivAt

/-- An immersed curve is injective near each parameter. -/
lemma eventually_injective (i : Fin D.numComponents) (a : ℝ) :
    ∃ δ > 0, InjOn (D.curve i) (Metric.ball a δ) := by
  have key : ∀ g : ℝ → ℝ, ∀ g' : ℝ → ℝ, (∀ t, HasDerivAt g (g' t) t) → Continuous g' → g' a ≠ 0 →
      ∃ δ > 0, InjOn g (Metric.ball a δ) := by
    intro g g' hg hc h0
    obtain ⟨δ, hδ, hne⟩ := Metric.eventually_nhds_iff_ball.1
      (hc.continuousAt.eventually_ne h0 : ∀ᶠ u in 𝓝 a, g' u ≠ 0)
    refine ⟨δ, hδ, fun s hs t ht hst => ?_⟩
    obtain ⟨u, hu, he⟩ := exists_slope (fun t => (hg t).differentiableAt) s t
    have hub : u ∈ Metric.ball a δ := (convex_ball a δ).ordConnected.uIcc_subset hs ht hu
    rw [(hg u).deriv, hst, sub_self, eq_comm, mul_eq_zero] at he
    linarith [he.resolve_left (hne u hub)]
  by_cases h1 : (deriv (D.curve i) a).1 = 0
  · have h2 : (deriv (D.curve i) a).2 ≠ 0 := fun h2 => D.deriv_ne_zero i a (Prod.ext h1 h2)
    obtain ⟨δ, hδ, hi⟩ := key _ _ (D.hasDerivAt_snd i) (D.continuous_deriv_curve i).snd h2
    exact ⟨δ, hδ, fun s hs t ht h => hi hs ht (congrArg Prod.snd h)⟩
  · obtain ⟨δ, hδ, hi⟩ := key _ _ (D.hasDerivAt_fst i) (D.continuous_deriv_curve i).fst h1
    exact ⟨δ, hδ, fun s hs t ht h => hi hs ht (congrArg Prod.fst h)⟩

/-- Near a transversal meeting two branches meet only there. -/
lemma eventually_meet_once (i j : Fin D.numComponents) (a b : ℝ)
    (hab : D.curve i a = D.curve j b)
    (hdet : Link.planeCross (deriv (D.curve i) a) (deriv (D.curve j) b) ≠ 0) :
    ∃ δ > 0, ∀ s ∈ Metric.ball a δ, ∀ t ∈ Metric.ball b δ,
      D.curve i s = D.curve j t → s = a ∧ t = b := by
  have hdet' : (deriv (D.curve i) a).1 * (deriv (D.curve j) b).2 -
      (deriv (D.curve i) a).2 * (deriv (D.curve j) b).1 ≠ 0 := hdet
  have hF : Continuous fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      (deriv (D.curve i) w.1.1).1 * (deriv (D.curve j) w.2.2).2 -
        (deriv (D.curve i) w.1.2).2 * (deriv (D.curve j) w.2.1).1 :=
    (((D.continuous_deriv_curve i).comp continuous_fst.fst).fst.mul
      ((D.continuous_deriv_curve j).comp continuous_snd.snd).snd).sub
      (((D.continuous_deriv_curve i).comp continuous_fst.snd).snd.mul
        ((D.continuous_deriv_curve j).comp continuous_snd.fst).fst)
  obtain ⟨δ, hδ, hne⟩ := Metric.eventually_nhds_iff_ball.1
    ((hF.continuousAt (x := ((a, a), (b, b)))).eventually_ne hdet')
  refine ⟨δ, hδ, fun s hs t ht hst => ?_⟩
  obtain ⟨u₁, hu₁, e₁⟩ := exists_slope (fun u => (D.hasDerivAt_fst i u).differentiableAt) a s
  obtain ⟨u₂, hu₂, e₂⟩ := exists_slope (fun u => (D.hasDerivAt_snd i u).differentiableAt) a s
  obtain ⟨v₁, hv₁, f₁⟩ := exists_slope (fun u => (D.hasDerivAt_fst j u).differentiableAt) b t
  obtain ⟨v₂, hv₂, f₂⟩ := exists_slope (fun u => (D.hasDerivAt_snd j u).differentiableAt) b t
  rw [(D.hasDerivAt_fst i u₁).deriv] at e₁
  rw [(D.hasDerivAt_snd i u₂).deriv] at e₂
  rw [(D.hasDerivAt_fst j v₁).deriv] at f₁
  rw [(D.hasDerivAt_snd j v₂).deriv] at f₂
  have hsub : ∀ {c x u : ℝ}, x ∈ Metric.ball c δ → u ∈ uIcc c x → u ∈ Metric.ball c δ :=
    fun hx hu => (convex_ball _ δ).ordConnected.uIcc_subset (Metric.mem_ball_self hδ) hx hu
  have hm : ((u₁, u₂), (v₁, v₂)) ∈ Metric.ball ((a, a), (b, b)) δ := by
    rw [← ball_prod_same, ← ball_prod_same, ← ball_prod_same]
    exact ⟨⟨hsub hs hu₁, hsub hs hu₂⟩, hsub ht hv₁, hsub ht hv₂⟩
  have h0 := hne _ hm
  rw [hst, hab] at e₁ e₂
  dsimp only at h0 e₁ e₂
  have ha : ((deriv (D.curve i) u₁).1 * (deriv (D.curve j) v₂).2 -
      (deriv (D.curve i) u₂).2 * (deriv (D.curve j) v₁).1) * (s - a) = 0 := by
    linear_combination (deriv (D.curve j) v₂).2 * (f₁ - e₁) -
      (deriv (D.curve j) v₁).1 * (f₂ - e₂)
  have hb : ((deriv (D.curve i) u₁).1 * (deriv (D.curve j) v₂).2 -
      (deriv (D.curve i) u₂).2 * (deriv (D.curve j) v₁).1) * (t - b) = 0 := by
    linear_combination (deriv (D.curve i) u₂).2 * (f₁ - e₁) -
      (deriv (D.curve i) u₁).1 * (f₂ - e₂)
  exact ⟨by linarith [(mul_eq_zero.1 ha).resolve_left h0],
    by linarith [(mul_eq_zero.1 hb).resolve_left h0]⟩

/-- Pairs of parameters in the unit interval at which two branches cross. -/
def meetingPairs (i j : Fin D.numComponents) : Set (ℝ × ℝ) :=
  {st | st ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ D.curve i st.1 = D.curve j st.2 ∧
    ¬ SameParam (i, st.1) (j, st.2)}

lemma curve_add_int (i : Fin D.numComponents) (t : ℝ) (k : ℤ) :
    D.curve i (t + k) = D.curve i t := by
  simpa using (D.periodic i).int_mul k t

lemma finite_meetingPairs (i j : Fin D.numComponents) : (D.meetingPairs i j).Finite := by
  by_contra hinf
  obtain ⟨⟨a, b⟩, -, hacc⟩ := (Set.not_finite.1 hinf).exists_accPt_of_subset_isCompact
    (isCompact_Icc.prod isCompact_Icc) (fun st hst => hst.1)
  have hcl : (a, b) ∈ closure (D.meetingPairs i j) :=
    mem_closure_iff_clusterPt.2 hacc.clusterPt
  have hab : D.curve i a = D.curve j b :=
    (closure_minimal (fun st (hst : st ∈ D.meetingPairs i j) => hst.2.1)
      (isClosed_eq ((D.smooth i).continuous.comp continuous_fst)
        ((D.smooth j).continuous.comp continuous_snd))) hcl
  by_cases hsame : SameParam (i, a) (j, b)
  · obtain ⟨hij, k, hk⟩ := hsame
    simp only at hij hk
    subst hij
    obtain ⟨δ, hδ, hinj⟩ := D.eventually_injective i a
    obtain ⟨⟨s, t⟩, ⟨hst, hmem⟩, -⟩ := accPt_iff_nhds.1 hacc _
      (Metric.ball_mem_nhds (a, b) hδ)
    rw [← ball_prod_same] at hst
    obtain ⟨hs, ht⟩ := hst
    refine hmem.2.2 ⟨rfl, k, ?_⟩
    have : s = t - k := hinj hs (by
      simp only [Metric.mem_ball, Real.dist_eq] at ht ⊢
      rw [hk] at ht
      rwa [show t - (k : ℝ) - a = t - (a + k) by ring]) (by
      rw [hmem.2.1, ← D.curve_add_int i (t - k) k, sub_add_cancel])
    show t = s + k
    linarith
  · obtain ⟨δ, hδ, honce⟩ := D.eventually_meet_once i j a b hab
      (D.transverse (i, a) (j, b) hab hsame)
    obtain ⟨⟨s, t⟩, ⟨hst, hmem⟩, hne⟩ := accPt_iff_nhds.1 hacc _
      (Metric.ball_mem_nhds (a, b) hδ)
    rw [← ball_prod_same] at hst
    obtain ⟨rfl, rfl⟩ := honce s hst.1 t hst.2 hmem.2.1
    exact hne rfl

lemma curve_fract (i : Fin D.numComponents) (t : ℝ) :
    D.curve i (Int.fract t) = D.curve i t := by
  rw [← D.curve_add_int i (Int.fract t) ⌊t⌋, Int.fract_add_floor]

lemma sameParam_fract (p : Fin D.numComponents × ℝ) : SameParam (p.1, Int.fract p.2) p :=
  ⟨rfl, ⌊p.2⌋, (Int.fract_add_floor p.2).symm⟩

lemma not_sameParam_fract {p q : Fin D.numComponents × ℝ} (h : ¬ SameParam p q) :
    ¬ SameParam (p.1, Int.fract p.2) (q.1, Int.fract q.2) := fun h' =>
  h ((D.sameParam_fract p).symm.trans (h'.trans (D.sameParam_fract q)))

lemma mem_meetingPairs {p q : Fin D.numComponents × ℝ} (h : D.curve p.1 p.2 = D.curve q.1 q.2)
    (hne : ¬ SameParam p q) : (Int.fract p.2, Int.fract q.2) ∈ D.meetingPairs p.1 q.1 :=
  ⟨⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    by simp only [curve_fract, h], D.not_sameParam_fract hne⟩

/-- The crossings of a plane diagram are finite in number. -/
theorem finite_crossings : D.crossings.Finite := by
  refine Finite.subset (Set.finite_iUnion fun i : Fin D.numComponents =>
    Set.finite_iUnion fun j : Fin D.numComponents =>
      (D.finite_meetingPairs i j).image fun st => D.curve i st.1) ?_
  rintro x ⟨p, q, rfl, hq, hne⟩
  simp only [mem_iUnion, mem_image]
  exact ⟨p.1, q.1, _, D.mem_meetingPairs hq.symm hne, D.curve_fract p.1 p.2⟩

/-- The parameters in `[0, 1)` of the under branches of a component. -/
def underParams (i : Fin D.numComponents) : Set ℝ :=
  {t | t ∈ Ico (0 : ℝ) 1 ∧ ¬ D.IsOver i t ∧
    ∃ q : Fin D.numComponents × ℝ, D.curve i t = D.curve q.1 q.2 ∧ ¬ SameParam (i, t) q}

lemma finite_underParams (i : Fin D.numComponents) : (D.underParams i).Finite := by
  refine Finite.subset (Set.finite_iUnion fun j : Fin D.numComponents =>
    (D.finite_meetingPairs i j).image Prod.fst) ?_
  rintro t ⟨ht, -, q, hq, hne⟩
  simp only [mem_iUnion, mem_image]
  refine ⟨q.1, _, D.mem_meetingPairs hq hne, Int.fract_eq_self.2 ⟨ht.1, ht.2⟩⟩

lemma isOver_congr {p q : Fin D.numComponents × ℝ} (h : SameParam p q) :
    D.IsOver p.1 p.2 ↔ D.IsOver q.1 q.2 := by
  obtain ⟨h₁, k, hk⟩ := h
  have he : D.curve p.1 p.2 = D.curve q.1 q.2 := by rw [← h₁, hk, curve_add_int]
  have hs : SameParam p q := ⟨h₁, k, hk⟩
  constructor
  · intro hp
    obtain ⟨r, hr, hne⟩ := D.over_double p hp
    have hne' : ¬ SameParam q r := fun h' => hne (hs.trans h')
    exact (D.over_iff q r (he.symm.trans hr) hne').2 ((D.over_iff p r hr hne).1 hp)
  · intro hp
    obtain ⟨r, hr, hne⟩ := D.over_double q hp
    have hne' : ¬ SameParam p r := fun h' => hne (hs.symm.trans h')
    exact (D.over_iff p r (he.trans hr) hne').2 ((D.over_iff q r hr hne).1 hp)

/-- A smooth periodic height, zero at the under branches and positive elsewhere. -/
def height (i : Fin D.numComponents) (t : ℝ) : ℝ :=
  ∏ u ∈ (D.finite_underParams i).toFinset, Real.sin (Real.pi * (t - u)) ^ 2

lemma contDiff_height (i : Fin D.numComponents) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (D.height i) := by
  unfold height
  exact contDiff_prod fun u _ => by fun_prop

lemma periodic_height (i : Fin D.numComponents) : Function.Periodic (D.height i) 1 := by
  intro t
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [show Real.pi * (t + 1 - u) = Real.pi * (t - u) + Real.pi by ring, Real.sin_add_pi, neg_sq]

lemma height_lt {p q : Fin D.numComponents × ℝ} (h : D.curve p.1 p.2 = D.curve q.1 q.2)
    (hne : ¬ SameParam p q) (hp : D.IsOver p.1 p.2) :
    D.height q.1 q.2 < D.height p.1 p.2 := by
  have hz : D.height q.1 q.2 = 0 := by
    refine Finset.prod_eq_zero (i := Int.fract q.2) ?_ ?_
    · rw [Set.Finite.mem_toFinset]
      refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, (p.1, Int.fract p.2), ?_, ?_⟩
      · rw [D.isOver_congr (D.sameParam_fract q)]
        exact fun hq => (D.over_iff p q h hne).1 hp hq
      · simp only [curve_fract, h]
      · exact fun h' => D.not_sameParam_fract hne h'.symm
    · rw [Int.self_sub_fract, mul_comm, Real.sin_int_mul_pi]
      norm_num
  rw [hz]
  refine Finset.prod_pos fun u hu => lt_of_le_of_ne (sq_nonneg _) fun h0 => ?_
  rw [Set.Finite.mem_toFinset] at hu
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 h0.symm)
  have hpu : SameParam (p.1, u) p := ⟨rfl, k, by
    have : (k : ℝ) = p.2 - u := mul_right_cancel₀ Real.pi_ne_zero (by rw [hk]; ring)
    show p.2 = u + k
    linarith⟩
  exact hu.2.1 ((D.isOver_congr hpu).2 hp)

/-- The link obtained by lifting a diagram by the height. -/
def toLink : Link where
  numComponents := D.numComponents
  curve i t := !₂[(D.curve i t).1, (D.curve i t).2, D.height i t]
  smooth i := by
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    · simpa using (D.smooth i).fst
    · simpa using (D.smooth i).snd
    · simpa using D.contDiff_height i
  periodic i t := by simp [D.periodic i t, D.periodic_height i t]
  deriv_ne_zero i t h0 := by
    have hcd : ContDiff ℝ 1 fun u => !₂[(D.curve i u).1, (D.curve i u).2, D.height i u] := by
      refine contDiff_euclidean.2 fun j => ?_
      fin_cases j
      · simpa using (D.smooth i).fst.of_le (by simp)
      · simpa using (D.smooth i).snd.of_le (by simp)
      · simpa using (D.contDiff_height i).of_le (by simp)
    have hd := (hcd.differentiable one_ne_zero t).hasDerivAt
    rw [h0] at hd
    have e0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd).unique
      (show HasDerivAt _ _ t from D.hasDerivAt_fst i t)
    have e1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd).unique
      (show HasDerivAt _ _ t from D.hasDerivAt_snd i t)
    exact D.deriv_ne_zero i t (Prod.ext (by simpa using e0.symm) (by simpa using e1.symm))
  eq_imp i j s t hst := by
    by_contra hne
    have hne' : ¬ SameParam (i, s) (j, t) := hne
    have h0 : (D.curve i s).1 = (D.curve j t).1 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hst
    have h1 : (D.curve i s).2 = (D.curve j t).2 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hst
    have h2 : D.height i s = D.height j t := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hst
    have he : D.curve i s = D.curve j t := Prod.ext h0 h1
    by_cases ho : D.IsOver i s
    · exact (D.height_lt (p := (i, s)) (q := (j, t)) he hne' ho).ne h2.symm
    · have ho' : D.IsOver j t := by
        by_contra h'
        exact ho ((D.over_iff (i, s) (j, t) he hne').2 h')
      exact (D.height_lt (p := (j, t)) (q := (i, s)) he.symm (fun h => hne' h.symm) ho').ne h2

/-- Every plane diagram is the projection of a link. -/
theorem isProjectionOf_toLink : D.IsProjectionOf D.toLink := by
  refine ⟨Equiv.refl _, fun _ => .id, fun i t => by
    simp [toLink, Link.shadow, CircleReparam.id]; rfl, fun p q h hne => ?_⟩
  simp only [toLink, CircleReparam.id, PiLp.toLp_apply, Matrix.cons_val]
  constructor
  · exact D.height_lt h hne
  · intro hlt
    by_contra hp
    have hq : D.IsOver q.1 q.2 := by
      by_contra h'
      exact hp ((D.over_iff p q h hne).2 h')
    exact (D.height_lt h.symm (fun h' => hne h'.symm) hq).asymm hlt

/-- Every plane diagram presents some link. -/
theorem exists_presents : ∃ L : Link, D.Presents L :=
  ⟨D.toLink, D.toLink, D.toLink.isIsotopic_refl, D.isProjectionOf_toLink⟩

end PlaneDiagram

end Canon
