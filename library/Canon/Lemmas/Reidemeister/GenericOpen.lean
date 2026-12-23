/-
General position of a family of closed plane curves is an open condition on the parameters of the
family.
-/
import Canon.Lemmas.Reidemeister.Stability
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# General position is an open condition

A finite family of closed curves `x ↦ h i (a, x)` of period `T` depends on a parameter `a` of a
normed space, the maps `h i` being of class `C¹` jointly.  This file shows that the properties of
being embedded with disjoint images, and for plane curves of being in general position (immersed,
with transversal double points and without triple points), hold for all parameters near a
parameter at which they hold.  Both statements are also proved for the restriction of the curves
to closed sets of points of the circles, which is what is needed near a parameter at which the
family degenerates at one point only.

The proofs use the slope of a curve between two of its points, extended to equal points by the
derivative (`dslope`): for a family of class `C¹` it is jointly continuous in the parameter and
the two points, and a double point is a zero of it.

## Main definitions and results

* `Reidemeister.continuous_dslope_of_contDiff`: joint continuity of the extended slope.
* `Reidemeister.eventually_forall_not_of_periodic`: a closed periodic condition that fails for all
  points of the circles at one parameter fails for all points of the circles at nearby parameters.
* `Reidemeister.eventually_injective_on`: being embedded is an open condition.
* `Reidemeister.IsGenericOn`: general position on sets of points of the circles.
* `Reidemeister.eventually_isGenericOn`, `Reidemeister.eventually_isGeneric`: general position is
  an open condition.
* `Reidemeister.eventually_forall_dist_lt`: nearby parameters give uniformly close curves.
-/

open scoped ContDiff Topology
open Set Filter
open Diagram (planeDet)

noncomputable section

namespace Reidemeister

section Family

variable {A V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- The derivative in the last variable of a differentiable function of a parameter and a real
variable is its derivative applied to the vector `(0, 1)`. -/
theorem deriv_curve_eq_fderiv {h : A × ℝ → V} (hh : ContDiff ℝ 1 h) (a : A) (τ : ℝ) :
    deriv (fun x => h (a, x)) τ = fderiv ℝ h (a, τ) (0, 1) := by
  have h1 : HasFDerivAt h (fderiv ℝ h (a, τ)) (a, τ) :=
    ((hh.differentiable (by simp)) (a, τ)).hasFDerivAt
  have h2 : HasDerivAt (fun x : ℝ => (a, x)) ((0 : A), (1 : ℝ)) τ :=
    (hasDerivAt_const τ a).prodMk (hasDerivAt_id τ)
  exact (h1.comp_hasDerivAt τ h2).deriv

/-- The derivative in the last variable of a continuously differentiable function of a parameter
and a real variable is jointly continuous. -/
theorem continuous_deriv_curve {h : A × ℝ → V} (hh : ContDiff ℝ 1 h) :
    Continuous fun z : A × ℝ => deriv (fun x => h (z.1, x)) z.2 := by
  have : (fun z : A × ℝ => deriv (fun x => h (z.1, x)) z.2) = fun z => fderiv ℝ h z (0, 1) := by
    funext z
    exact deriv_curve_eq_fderiv hh z.1 z.2
  rw [this]
  exact (hh.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The slope of a continuously differentiable curve between two points, extended to equal points
by the derivative, is the mean value of the derivative over the segment between the points. -/
theorem dslope_eq_integral_deriv [CompleteSpace V] {f : ℝ → V} (hf : ContDiff ℝ 1 f) (τ σ : ℝ) :
    dslope f τ σ = ∫ r in (0 : ℝ)..1, deriv f (τ + r * (σ - τ)) := by
  by_cases hne : σ = τ
  · subst hne
    simp [intervalIntegral.integral_const]
  · have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => f (τ + r * (σ - τ)))
        ((σ - τ) • deriv f (τ + r * (σ - τ))) r := by
      intro r
      have h1 : HasDerivAt f (deriv f (τ + r * (σ - τ))) (τ + r * (σ - τ)) :=
        ((hf.differentiable (by simp)) _).hasDerivAt
      have h2 : HasDerivAt (fun r : ℝ => τ + r * (σ - τ)) (σ - τ) r := by
        simpa using ((hasDerivAt_id r).mul_const (σ - τ)).const_add τ
      exact h1.scomp r h2
    have hcont : Continuous fun r : ℝ => (σ - τ) • deriv f (τ + r * (σ - τ)) :=
      continuous_const.smul ((hf.continuous_deriv (by simp)).comp (by fun_prop))
    have key := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun r _ => hd r) (hcont.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_smul] at key
    have h1 := sub_smul_dslope f τ σ
    refine smul_right_injective V (sub_ne_zero.2 hne) ?_
    simp only
    rw [h1, key]
    simp

/-- The slope of a continuously differentiable family of curves between two points of a curve,
extended to equal points by the derivative, is jointly continuous in the parameter of the family
and the two points. -/
theorem continuous_dslope_of_contDiff [CompleteSpace V] {h : A × ℝ → V} (hh : ContDiff ℝ 1 h) :
    Continuous fun z : A × ℝ × ℝ => dslope (fun x => h (z.1, x)) z.2.1 z.2.2 := by
  have : (fun z : A × ℝ × ℝ => dslope (fun x => h (z.1, x)) z.2.1 z.2.2) = fun z =>
      ∫ r in (0 : ℝ)..1, deriv (fun x => h (z.1, x)) (z.2.1 + r * (z.2.2 - z.2.1)) := by
    funext z
    exact dslope_eq_integral_deriv (hh.comp (by fun_prop)) _ _
  rw [this]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  exact (continuous_deriv_curve hh).comp
    (by fun_prop :
      Continuous fun p : (A × ℝ × ℝ) × ℝ => (p.1.1, p.1.2.1 + p.2 * (p.1.2.2 - p.1.2.1)))

/-- The extended slope of a periodic curve does not change when both points are translated by a
multiple of the period. -/
theorem dslope_sub_int_mul {f : ℝ → V} {T : ℝ} (hf : Function.Periodic f T) (τ σ : ℝ) (m : ℤ) :
    dslope f (τ - m * T) (σ - m * T) = dslope f τ σ := by
  by_cases hne : σ = τ
  · subst hne
    rw [dslope_same, dslope_same]
    exact (periodic_deriv hf).sub_int_mul_eq m
  · have hne' : σ - m * T ≠ τ - m * T := fun h' => hne (by linarith)
    rw [dslope_of_ne _ hne, dslope_of_ne _ hne', slope, slope, hf.sub_int_mul_eq,
      hf.sub_int_mul_eq, sub_sub_sub_cancel_right]

/-- A closed condition on a point of a space and three real parameters that is invariant under
the translations of each parameter by the multiples of a period, and that fails for all values of
the parameters at one point of the space, fails for all values of the parameters at all nearby
points. -/
theorem eventually_forall_not_of_periodic {X : Type*} [TopologicalSpace X] {T : ℝ} (hT : 0 < T)
    {P : X → ℝ → ℝ → ℝ → Prop}
    (hP : IsClosed {p : X × ℝ × ℝ × ℝ | P p.1 p.2.1 p.2.2.1 p.2.2.2})
    (h1 : ∀ x τ σ υ (m : ℤ), P x τ σ υ → P x (τ - m * T) σ υ)
    (h2 : ∀ x τ σ υ (m : ℤ), P x τ σ υ → P x τ (σ - m * T) υ)
    (h3 : ∀ x τ σ υ (m : ℤ), P x τ σ υ → P x τ σ (υ - m * T))
    {x₀ : X} (h : ∀ τ σ υ, ¬ P x₀ τ σ υ) : ∀ᶠ x in 𝓝 x₀, ∀ τ σ υ, ¬ P x τ σ υ := by
  have hK : IsCompact (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have key : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T,
      (x, y) ∉ {p : X × ℝ × ℝ × ℝ | P p.1 p.2.1 p.2.2.1 p.2.2.2} :=
    hK.eventually_forall_of_forall_eventually fun y _ =>
      hP.isOpen_compl.eventually_mem (h y.1 y.2.1 y.2.2)
  filter_upwards [key] with x hx τ σ υ hbad
  obtain ⟨k, hk⟩ := exists_int_sub_mem_Ico hT τ
  obtain ⟨l, hl⟩ := exists_int_sub_mem_Ico hT σ
  obtain ⟨m, hm⟩ := exists_int_sub_mem_Ico hT υ
  exact hx (τ - k * T, σ - l * T, υ - m * T)
    ⟨Ico_subset_Icc_self hk, Ico_subset_Icc_self hl, Ico_subset_Icc_self hm⟩
    (h3 _ _ _ _ m (h2 _ _ _ _ l (h1 _ _ _ _ k hbad)))

/-- A double point of a family of periodic curves whose two parameter points are not the same
point of the circles consists of two parameter points at distance at least `r`, if the extended
slopes of the first curve from the first parameter over all steps of length at most `r` are not
zero. -/
theorem farApart_of_forall_dslope_ne_zero {ι : Type*} {f : ι → ℝ → V} {T r : ℝ}
    (hper : ∀ i, Function.Periodic (f i) T) {i j : ι} {σ τ : ℝ}
    (hloc : ∀ d, |d| ≤ r → dslope (f i) σ (σ + d) ≠ 0) (heq : f i σ = f j τ)
    (hns : ¬ SameParam T i j σ τ) : FarApart T r i j σ τ := by
  by_cases hij : i = j
  · subst hij
    refine Or.inr fun k => ?_
    by_contra hlt
    rw [not_le] at hlt
    have hd : |τ + k * T - σ| ≤ r := by
      rw [← abs_neg]
      have : -(τ + k * T - σ) = σ - τ - k * T := by ring
      rw [this]
      exact hlt.le
    have hne : τ + k * T - σ ≠ 0 := fun h0 => hns ⟨rfl, k, by linarith⟩
    have h3 := hloc (τ + k * T - σ) hd
    have h4 := sub_smul_dslope (f i) σ (σ + (τ + k * T - σ))
    have h5 : f i (σ + (τ + k * T - σ)) = f i σ := by
      rw [show σ + (τ + k * T - σ) = τ + k * T by ring, (hper i).int_mul k τ]
      exact heq.symm
    rw [h5, sub_self, add_sub_cancel_left, smul_eq_zero] at h4
    exact h4.elim hne h3
  · exact Or.inl hij

/-- A finite family of curves depending on a parameter, of class `C¹` jointly and periodic, whose
velocity at the value `a₀` of the parameter does not vanish on a closed set of points of the
circles, has nonzero extended slopes over all short steps from the points of this set, uniformly
for the parameters near `a₀`. -/
theorem exists_pos_eventually_dslope_ne_zero [CompleteSpace V] {ι : Type*} [Finite ι] {T : ℝ}
    (hT : 0 < T) {h : ι → A × ℝ → V} (hh : ∀ i, ContDiff ℝ 1 (h i))
    (hper : ∀ i a, Function.Periodic (fun x => h i (a, x)) T) {R : ι → Set ℝ}
    (hR : ∀ i, IsClosed (R i)) (hRper : ∀ i τ (m : ℤ), τ ∈ R i → τ - m * T ∈ R i) {a₀ : A}
    (himm : ∀ i, ∀ τ ∈ R i, deriv (fun x => h i (a₀, x)) τ ≠ 0) :
    ∃ r > 0, ∀ᶠ a in 𝓝 a₀, ∀ i, ∀ τ ∈ R i, ∀ d, |d| ≤ r →
      dslope (fun x => h i (a, x)) τ (τ + d) ≠ 0 := by
  have key : ∀ i, ∀ᶠ x in 𝓝 (a₀, (0 : ℝ)), ∀ τ σ υ : ℝ,
      ¬ (τ ∈ R i ∧ dslope (fun y => h i (x.1, y)) τ (τ + x.2) = 0) := by
    intro i
    refine eventually_forall_not_of_periodic hT
      (P := fun (x : A × ℝ) τ _ _ => τ ∈ R i ∧ dslope (fun y => h i (x.1, y)) τ (τ + x.2) = 0)
      ?_ ?_ (fun _ _ _ _ _ hP => hP) (fun _ _ _ _ _ hP => hP) ?_
    · refine ((hR i).preimage (f := fun p : (A × ℝ) × ℝ × ℝ × ℝ => p.2.1) (by fun_prop)).inter ?_
      refine isClosed_eq ?_ continuous_const
      exact (continuous_dslope_of_contDiff (hh i)).comp
        (by fun_prop : Continuous fun p : (A × ℝ) × ℝ × ℝ × ℝ => (p.1.1, p.2.1, p.2.1 + p.1.2))
    · rintro x τ σ υ m ⟨h1, h2⟩
      refine ⟨hRper i τ m h1, ?_⟩
      have := dslope_sub_int_mul (hper i x.1) τ (τ + x.2) m
      rw [show τ + x.2 - m * T = τ - m * T + x.2 by ring] at this
      rw [this]
      exact h2
    · rintro τ σ υ ⟨h1, h2⟩
      simp only [add_zero, dslope_same] at h2
      exact himm i τ h1 h2
  have key' := eventually_all.2 key
  rw [nhds_prod_eq, eventually_prod_iff] at key'
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := key'
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.1 hpb
  refine ⟨r / 2, half_pos hr, ?_⟩
  filter_upwards [hpa] with a ha i τ hτ d hd h0
  have hb : pb d := hrb (by rw [Real.dist_eq, sub_zero]; linarith)
  exact hab ha hb i τ 0 0 ⟨hτ, h0⟩

/-- Being a family of embedded closed curves with pairwise disjoint images is an open condition
on the parameter of a family of class `C¹`, also when restricted to a closed set of points of the
circles.  If for the value `a₀` of the parameter the velocities do not vanish at the points of the
closed sets `R i` and two points of these sets with the same image are the same point of the
circles, the same holds for all values of the parameter near `a₀`. -/
theorem eventually_injective_on [CompleteSpace V] {ι : Type*} [Finite ι] {T : ℝ} (hT : 0 < T)
    {h : ι → A × ℝ → V} (hh : ∀ i, ContDiff ℝ 1 (h i))
    (hper : ∀ i a, Function.Periodic (fun x => h i (a, x)) T) {R : ι → Set ℝ}
    (hR : ∀ i, IsClosed (R i)) (hRper : ∀ i τ (m : ℤ), τ ∈ R i → τ - m * T ∈ R i) {a₀ : A}
    (hderiv : ∀ i, ∀ τ ∈ R i, deriv (fun x => h i (a₀, x)) τ ≠ 0)
    (hinj : ∀ i j, ∀ σ ∈ R i, ∀ τ ∈ R j, h i (a₀, σ) = h j (a₀, τ) →
      SameParam T i j σ τ) :
    ∀ᶠ a in 𝓝 a₀, (∀ i, ∀ τ ∈ R i, deriv (fun x => h i (a, x)) τ ≠ 0) ∧
      ∀ i j, ∀ σ ∈ R i, ∀ τ ∈ R j, h i (a, σ) = h j (a, τ) →
        SameParam T i j σ τ := by
  obtain ⟨r, hr, hloc⟩ := exists_pos_eventually_dslope_ne_zero hT hh hper hR hRper hderiv
  have hfar : ∀ i j, ∀ᶠ a in 𝓝 a₀, ∀ σ τ υ : ℝ,
      ¬ (σ ∈ R i ∧ τ ∈ R j ∧ h i (a, σ) = h j (a, τ) ∧ FarApart T r i j σ τ) := by
    intro i j
    refine eventually_forall_not_of_periodic hT
      (P := fun a σ τ _ => σ ∈ R i ∧ τ ∈ R j ∧ h i (a, σ) = h j (a, τ) ∧
        FarApart T r i j σ τ) ?_ ?_ ?_ (fun _ _ _ _ _ hP => hP) ?_
    · refine ((hR i).preimage (f := fun p : A × ℝ × ℝ × ℝ => p.2.1) (by fun_prop)).inter
        (((hR j).preimage (f := fun p : A × ℝ × ℝ × ℝ => p.2.2.1) (by fun_prop)).inter
        ((isClosed_eq ?_ ?_).inter ((isClosed_setOf_farApart T r i j).preimage
          (f := fun p : A × ℝ × ℝ × ℝ => (p.2.1, p.2.2.1)) (by fun_prop))))
      · exact (hh i).continuous.comp
          (by fun_prop : Continuous fun p : A × ℝ × ℝ × ℝ => (p.1, p.2.1))
      · exact (hh j).continuous.comp
          (by fun_prop : Continuous fun p : A × ℝ × ℝ × ℝ => (p.1, p.2.2.1))
    · rintro a σ τ υ m ⟨h1, h2, h3, h4⟩
      refine ⟨hRper i σ m h1, h2, ((hper i a).sub_int_mul_eq m).trans h3, ?_⟩
      simpa using h4.sub_int_mul m 0
    · rintro a σ τ υ m ⟨h1, h2, h3, h4⟩
      refine ⟨h1, hRper j τ m h2, h3.trans ((hper j a).sub_int_mul_eq m).symm, ?_⟩
      simpa using h4.sub_int_mul 0 m
    · rintro σ τ υ ⟨h1, h2, h3, h4⟩
      exact h4.not_sameParam hr (hinj i j σ h1 τ h2 h3)
  have hfar' := eventually_all.2 fun i => eventually_all.2 (hfar i)
  filter_upwards [hloc, hfar'] with a ha1 ha2
  refine ⟨fun i τ hτ => ?_, fun i j σ hσ τ hτ hst => ?_⟩
  · have := ha1 i τ hτ 0 (by simpa using hr.le)
    rwa [add_zero, dslope_same] at this
  · by_contra hns
    exact ha2 i j σ τ 0 ⟨hσ, hτ, hst, farApart_of_forall_dslope_ne_zero
      (f := fun i x => h i (a, x)) (fun i => hper i a) (ha1 i σ hσ) hst hns⟩

/-- The determinant of two continuous families of vectors of the plane is continuous. -/
theorem continuous_planeDet_comp {X : Type*} [TopologicalSpace X]
    {f g : X → EuclideanSpace ℝ (Fin 2)} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => planeDet (f x) (g x) := by
  unfold planeDet
  fun_prop

/-- A family of closed plane curves `p i` of period `T` is in general position on the sets `R i`
of parameters: the tangent vectors do not vanish at the points of these sets, two points of these
sets that are different points of the circles and have the same image have linearly independent
tangent vectors, and no three different points of these sets have the same image.  For the full
sets this is the general position `Reidemeister.IsGeneric` of periodic curves of class `C¹`. -/
structure IsGenericOn {ι : Type*} (T : ℝ) (p : ι → ℝ → EuclideanSpace ℝ (Fin 2))
    (R : ι → Set ℝ) : Prop where
  /-- The tangent vector does not vanish at the points of the sets. -/
  deriv_ne_zero : ∀ i, ∀ t ∈ R i, deriv (p i) t ≠ 0
  /-- Double points formed by points of the sets are transversal. -/
  transversal : ∀ i j, ∀ s ∈ R i, ∀ t ∈ R j, p i s = p j t → ¬ SameParam T i j s t →
    planeDet (deriv (p i) s) (deriv (p j) t) ≠ 0
  /-- No three different points of the sets have the same image. -/
  no_triple : ∀ i j k, ∀ s ∈ R i, ∀ t ∈ R j, ∀ u ∈ R k, p i s = p j t → p j t = p k u →
    SameParam T i j s t ∨ SameParam T j k t u ∨ SameParam T i k s u

/-- General position on sets of parameters is inherited by smaller sets. -/
theorem IsGenericOn.mono {ι : Type*} {T : ℝ} {p : ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    {R R' : ι → Set ℝ} (h : IsGenericOn T p R) (hR : ∀ i, R' i ⊆ R i) : IsGenericOn T p R' :=
  ⟨fun i t ht => h.deriv_ne_zero i t (hR i ht),
    fun i j s hs t ht => h.transversal i j s (hR i hs) t (hR j ht),
    fun i j k s hs t ht u hu => h.no_triple i j k s (hR i hs) t (hR j ht) u (hR k hu)⟩

/-- A family of closed plane curves in general position is in general position on all sets of
parameters. -/
theorem IsGeneric.isGenericOn {ι : Type*} {T : ℝ} {p : ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsGeneric T p) (R : ι → Set ℝ) : IsGenericOn T p R :=
  ⟨fun i t _ => h.deriv_ne_zero i t, fun i j s _ t _ hst hns => h.transversal i j s t ⟨hst, hns⟩,
    fun i j k s _ t _ u _ => h.no_triple i j k s t u⟩

/-- A family of periodic plane curves of class `C¹` is in general position if and only if it is
in general position on the full sets of parameters. -/
theorem isGeneric_iff_isGenericOn_univ {ι : Type*} {T : ℝ} (hT : 0 < T)
    {p : ι → ℝ → EuclideanSpace ℝ (Fin 2)} (hp : ∀ i, ContDiff ℝ 1 (p i))
    (hper : ∀ i, Function.Periodic (p i) T) :
    IsGeneric T p ↔ IsGenericOn T p fun _ => univ :=
  ⟨fun h => h.isGenericOn _, fun h => ⟨hT, hp, hper, fun i t => h.deriv_ne_zero i t (mem_univ _),
    fun i j s t hst => h.transversal i j s (mem_univ _) t (mem_univ _) hst.1 hst.2,
    fun i j k s t u => h.no_triple i j k s (mem_univ _) t (mem_univ _) u (mem_univ _)⟩⟩

/-- General position on closed sets of points of the circles is an open condition on the
parameter of a family of closed plane curves of class `C¹`: if the curves of the parameter `a₀`
are in general position on the closed sets `R i`, so are the curves of all parameters near
`a₀`. -/
theorem eventually_isGenericOn {ι : Type*} [Finite ι] {T : ℝ} (hT : 0 < T)
    {g : ι → A × ℝ → EuclideanSpace ℝ (Fin 2)} (hg : ∀ i, ContDiff ℝ 1 (g i))
    (hper : ∀ i a, Function.Periodic (fun x => g i (a, x)) T) {R : ι → Set ℝ}
    (hR : ∀ i, IsClosed (R i)) (hRper : ∀ i τ (m : ℤ), τ ∈ R i → τ - m * T ∈ R i) {a₀ : A}
    (h₀ : IsGenericOn T (fun i x => g i (a₀, x)) R) :
    ∀ᶠ a in 𝓝 a₀, IsGenericOn T (fun i x => g i (a, x)) R := by
  have himm := h₀.deriv_ne_zero
  have htrans := h₀.transversal
  have htriple := h₀.no_triple
  obtain ⟨r, hr, hloc⟩ := exists_pos_eventually_dslope_ne_zero hT hg hper hR hRper himm
  have hval : ∀ i, Continuous fun p : A × ℝ × ℝ × ℝ => g i (p.1, p.2.1) := fun i =>
    (hg i).continuous.comp (by fun_prop)
  have hval2 : ∀ i, Continuous fun p : A × ℝ × ℝ × ℝ => g i (p.1, p.2.2.1) := fun i =>
    (hg i).continuous.comp (by fun_prop)
  have hval3 : ∀ i, Continuous fun p : A × ℝ × ℝ × ℝ => g i (p.1, p.2.2.2) := fun i =>
    (hg i).continuous.comp (by fun_prop)
  have hder : ∀ i, Continuous fun p : A × ℝ × ℝ × ℝ => deriv (fun x => g i (p.1, x)) p.2.1 :=
    fun i => (continuous_deriv_curve (hg i)).comp
      (by fun_prop : Continuous fun p : A × ℝ × ℝ × ℝ => (p.1, p.2.1))
  have hder2 : ∀ i, Continuous fun p : A × ℝ × ℝ × ℝ => deriv (fun x => g i (p.1, x)) p.2.2.1 :=
    fun i => (continuous_deriv_curve (hg i)).comp
      (by fun_prop : Continuous fun p : A × ℝ × ℝ × ℝ => (p.1, p.2.2.1))
  have hdper : ∀ i a, Function.Periodic (deriv fun x => g i (a, x)) T := fun i a =>
    periodic_deriv (hper i a)
  have hpair : ∀ i j, ∀ᶠ a in 𝓝 a₀, ∀ σ τ υ : ℝ, ¬ (σ ∈ R i ∧ τ ∈ R j ∧
      g i (a, σ) = g j (a, τ) ∧
      planeDet (deriv (fun x => g i (a, x)) σ) (deriv (fun x => g j (a, x)) τ) = 0 ∧
      FarApart T r i j σ τ) := by
    intro i j
    refine eventually_forall_not_of_periodic hT
      (P := fun a σ τ _ => σ ∈ R i ∧ τ ∈ R j ∧ g i (a, σ) = g j (a, τ) ∧
        planeDet (deriv (fun x => g i (a, x)) σ) (deriv (fun x => g j (a, x)) τ) = 0 ∧
        FarApart T r i j σ τ) ?_ ?_ ?_ (fun _ _ _ _ _ hP => hP) ?_
    · refine ((hR i).preimage (f := fun p : A × ℝ × ℝ × ℝ => p.2.1) (by fun_prop)).inter
        (((hR j).preimage (f := fun p : A × ℝ × ℝ × ℝ => p.2.2.1) (by fun_prop)).inter
        ((isClosed_eq (hval i) (hval2 j)).inter
        ((isClosed_eq (continuous_planeDet_comp (hder i) (hder2 j)) continuous_const).inter
        ((isClosed_setOf_farApart T r i j).preimage
          (f := fun p : A × ℝ × ℝ × ℝ => (p.2.1, p.2.2.1)) (by fun_prop)))))
    · rintro a σ τ υ m ⟨h1, h2, h3, h4, h5⟩
      refine ⟨hRper i σ m h1, h2, ((hper i a).sub_int_mul_eq m).trans h3, ?_, ?_⟩
      · rw [(hdper i a).sub_int_mul_eq m]
        exact h4
      · simpa using h5.sub_int_mul m 0
    · rintro a σ τ υ m ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, hRper j τ m h2, h3.trans ((hper j a).sub_int_mul_eq m).symm, ?_, ?_⟩
      · rw [(hdper j a).sub_int_mul_eq m]
        exact h4
      · simpa using h5.sub_int_mul 0 m
    · rintro σ τ υ ⟨h1, h2, h3, h4, h5⟩
      exact htrans i j σ h1 τ h2 h3 (h5.not_sameParam hr) h4
  have htrip : ∀ i j k, ∀ᶠ a in 𝓝 a₀, ∀ σ τ υ : ℝ, ¬ (σ ∈ R i ∧ τ ∈ R j ∧ υ ∈ R k ∧
      g i (a, σ) = g j (a, τ) ∧ g j (a, τ) = g k (a, υ) ∧ FarApart T r i j σ τ ∧
      FarApart T r j k τ υ ∧ FarApart T r i k σ υ) := by
    intro i j k
    refine eventually_forall_not_of_periodic hT
      (P := fun a σ τ υ => σ ∈ R i ∧ τ ∈ R j ∧ υ ∈ R k ∧
        g i (a, σ) = g j (a, τ) ∧ g j (a, τ) = g k (a, υ) ∧ FarApart T r i j σ τ ∧
        FarApart T r j k τ υ ∧ FarApart T r i k σ υ) ?_ ?_ ?_ ?_ ?_
    · refine ((hR i).preimage (f := fun p : A × ℝ × ℝ × ℝ => p.2.1) (by fun_prop)).inter
        (((hR j).preimage (f := fun p : A × ℝ × ℝ × ℝ => p.2.2.1) (by fun_prop)).inter
        (((hR k).preimage (f := fun p : A × ℝ × ℝ × ℝ => p.2.2.2) (by fun_prop)).inter
        ((isClosed_eq (hval i) (hval2 j)).inter
        ((isClosed_eq (hval2 j) (hval3 k)).inter
        (((isClosed_setOf_farApart T r i j).preimage
          (f := fun p : A × ℝ × ℝ × ℝ => (p.2.1, p.2.2.1)) (by fun_prop)).inter
        (((isClosed_setOf_farApart T r j k).preimage
          (f := fun p : A × ℝ × ℝ × ℝ => (p.2.2.1, p.2.2.2)) (by fun_prop)).inter
        ((isClosed_setOf_farApart T r i k).preimage
          (f := fun p : A × ℝ × ℝ × ℝ => (p.2.1, p.2.2.2)) (by fun_prop))))))))
    · rintro a σ τ υ m ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      refine ⟨hRper i σ m h1, h2, h3, ((hper i a).sub_int_mul_eq m).trans h4, h5, ?_, h7, ?_⟩
      · simpa using h6.sub_int_mul m 0
      · simpa using h8.sub_int_mul m 0
    · rintro a σ τ υ m ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      refine ⟨h1, hRper j τ m h2, h3, h4.trans ((hper j a).sub_int_mul_eq m).symm,
        ((hper j a).sub_int_mul_eq m).trans h5, ?_, ?_, h8⟩
      · simpa using h6.sub_int_mul 0 m
      · simpa using h7.sub_int_mul m 0
    · rintro a σ τ υ m ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      refine ⟨h1, h2, hRper k υ m h3, h4, h5.trans ((hper k a).sub_int_mul_eq m).symm, h6, ?_, ?_⟩
      · simpa using h7.sub_int_mul 0 m
      · simpa using h8.sub_int_mul 0 m
    · rintro σ τ υ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      rcases htriple i j k σ h1 τ h2 υ h3 h4 h5 with h | h | h
      · exact h6.not_sameParam hr h
      · exact h7.not_sameParam hr h
      · exact h8.not_sameParam hr h
  have hpair' := eventually_all.2 fun i => eventually_all.2 (hpair i)
  have htrip' := eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 (htrip i j)
  filter_upwards [hloc, hpair', htrip'] with a ha1 ha2 ha3
  have hfar : ∀ i j, ∀ σ ∈ R i, ∀ τ, g i (a, σ) = g j (a, τ) →
      ¬ SameParam T i j σ τ → FarApart T r i j σ τ :=
    fun i j σ hσ τ hst hns => farApart_of_forall_dslope_ne_zero
      (f := fun i x => g i (a, x)) (fun i => hper i a) (ha1 i σ hσ) hst hns
  refine ⟨fun i τ hτ => ?_, fun i j σ hσ τ hτ hst hns h0 => ?_,
    fun i j k σ hσ τ hτ υ hυ h1 h2 => ?_⟩
  · have := ha1 i τ hτ 0 (by simpa using hr.le)
    rwa [add_zero, dslope_same] at this
  · exact ha2 i j σ τ 0 ⟨hσ, hτ, hst, h0, hfar i j σ hσ τ hst hns⟩
  · by_contra hcon
    rw [not_or, not_or] at hcon
    exact ha3 i j k σ τ υ ⟨hσ, hτ, hυ, h1, h2, hfar i j σ hσ τ h1 hcon.1,
      hfar j k τ hτ υ h2 hcon.2.1, hfar i k σ hσ υ (h1.trans h2) hcon.2.2⟩

/-- General position is an open condition on the parameter of a family of closed plane curves of
class `C¹`: if the curves of the parameter `a₀` are in general position, so are the curves of all
parameters near `a₀`. -/
theorem eventually_isGeneric {ι : Type*} [Finite ι] {T : ℝ}
    {g : ι → A × ℝ → EuclideanSpace ℝ (Fin 2)} (hg : ∀ i, ContDiff ℝ 1 (g i))
    (hper : ∀ i a, Function.Periodic (fun x => g i (a, x)) T) {a₀ : A}
    (h₀ : IsGeneric T fun i x => g i (a₀, x)) :
    ∀ᶠ a in 𝓝 a₀, IsGeneric T fun i x => g i (a, x) := by
  have hc : ∀ a i, ContDiff ℝ 1 fun x => g i (a, x) := fun a i => (hg i).comp (by fun_prop)
  filter_upwards [eventually_isGenericOn h₀.period_pos hg hper (R := fun _ => univ)
    (fun _ => isClosed_univ) (fun _ _ _ _ => mem_univ _) (h₀.isGenericOn _)] with a ha
  exact (isGeneric_iff_isGenericOn_univ h₀.period_pos (hc a) fun i => hper i a).2 ha

end Family

/-- A continuous family of periodic curves is uniformly close to the curve of the value `a₀` of
the parameter, for all values of the parameter near `a₀`. -/
theorem eventually_forall_dist_lt {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {T : ℝ} (hT : 0 < T) {h : X × ℝ → Y} (hh : Continuous h)
    (hper : ∀ a, Function.Periodic (fun x => h (a, x)) T) (a₀ : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 a₀, ∀ τ, dist (h (a, τ)) (h (a₀, τ)) < ε := by
  have key : ∀ᶠ a in 𝓝 a₀, ∀ τ σ υ : ℝ, ¬ (ε ≤ dist (h (a, τ)) (h (a₀, τ))) := by
    refine eventually_forall_not_of_periodic hT
      (P := fun a τ _ _ => ε ≤ dist (h (a, τ)) (h (a₀, τ))) ?_ ?_
      (fun _ _ _ _ _ hP => hP) (fun _ _ _ _ _ hP => hP) ?_
    · refine isClosed_le continuous_const (Continuous.dist ?_ ?_)
      · exact hh.comp (by fun_prop : Continuous fun p : X × ℝ × ℝ × ℝ => (p.1, p.2.1))
      · exact hh.comp (by fun_prop : Continuous fun p : X × ℝ × ℝ × ℝ => (a₀, p.2.1))
    · intro a τ σ υ m hP
      have e1 : h (a, τ - m * T) = h (a, τ) := (hper a).sub_int_mul_eq m
      have e2 : h (a₀, τ - m * T) = h (a₀, τ) := (hper a₀).sub_int_mul_eq m
      rw [e1, e2]
      exact hP
    · intro τ σ υ hP
      rw [dist_self] at hP
      exact absurd hP (not_le.2 hε)
  filter_upwards [key] with a ha τ
  exact not_le.1 (ha τ 0 0)

end Reidemeister
