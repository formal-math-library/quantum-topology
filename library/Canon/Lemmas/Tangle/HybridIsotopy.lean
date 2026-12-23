import Canon.Lemmas.Reidemeister.GenericOpen
import Canon.Lemmas.Tangle.EventChain
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

section

/-
Embeddedness and general position are open conditions on the parameter of a family of curves
whose components are arcs and closed curves.
-/

/-!
# Open conditions for families of arcs and closed curves

A finite family of curves `x ↦ h i (a, x)` depends on a parameter `a` of a normed space, the maps
`h i` being of class `C¹` jointly.  Each component has its own period `T i`: a closed curve has a
positive period, and an arc, which is not periodic, has the period `0`, for which periodicity is
no condition and two parameters are the same point only if they are equal.  The curves are
considered on closed sets `R i` of parameters that are invariant under the translations by the
multiples of the period and are the translates of the points of compact sets `K i`; for an arc
`R i` is a compact set itself.

This file shows, in the manner of `Canon.Lemmas.Reidemeister.GenericOpen`, which treats closed
curves of one period, that the following properties hold for all parameters near a parameter at
which they hold: being immersed and injective on the sets `R i`, and for curves in a space with a
bilinear form `B` being in general position on the sets `R i` (immersed, with double points at
which `B` does not vanish on the two velocities, and without triple points).

## Main definitions and results

* `Reidemeister.eventually_forall_not_of_isCompact`: a closed condition on a parameter and a
  point that can be moved into a compact set, and that fails for all points at one parameter,
  fails for all points at nearby parameters.
* `Reidemeister.eventually_injective_mixed`: being immersed and injective is an open condition.
* `Reidemeister.IsGenericWith`, `Reidemeister.eventually_isGenericWith`: general position is an
  open condition.
* `Reidemeister.eventually_forall_dist_lt_of_isCompact`: nearby parameters give curves that are
  uniformly close on a compact set.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Reidemeister

/-- A closed condition on a point of a space `X` and a point of a space `Y` such that every point
of `Y` satisfying it can be replaced by one in a fixed compact set, and that fails for all points
of `Y` at one point of `X`, fails for all points of `Y` at all nearby points of `X`. -/
theorem eventually_forall_not_of_isCompact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {P : X → Y → Prop} (hP : IsClosed {p : X × Y | P p.1 p.2})
    {K : Set Y} (hK : IsCompact K) (hred : ∀ x y, P x y → ∃ y' ∈ K, P x y') {x₀ : X}
    (h : ∀ y, ¬ P x₀ y) : ∀ᶠ x in 𝓝 x₀, ∀ y, ¬ P x y := by
  have key : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ K, (x, y) ∉ {p : X × Y | P p.1 p.2} :=
    hK.eventually_forall_of_forall_eventually fun y _ => hP.isOpen_compl.eventually_mem (h y)
  filter_upwards [key] with x hx y hbad
  obtain ⟨y', hy', hbad'⟩ := hred x y hbad
  exact hx y' hy' hbad'

/-- A continuous family of curves is uniformly close, on a compact set of parameters of the
curves, to the curve of the value `a₀` of the parameter of the family, for all values of this
parameter near `a₀`. -/
theorem eventually_forall_dist_lt_of_isCompact {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {h : X × ℝ → Y} (hh : Continuous h) {K : Set ℝ} (hK : IsCompact K)
    (a₀ : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 a₀, ∀ τ ∈ K, dist (h (a, τ)) (h (a₀, τ)) < ε := by
  refine hK.eventually_forall_of_forall_eventually fun τ _ => ?_
  have hc : Continuous fun z : X × ℝ => dist (h z) (h (a₀, z.2)) :=
    hh.dist (hh.comp (by fun_prop))
  have h0 : dist (h (a₀, τ)) (h (a₀, (a₀, τ).2)) < ε := by
    rw [dist_self]
    exact hε
  exact hc.continuousAt.eventually_lt continuousAt_const h0

variable {ι : Type*}

/-- The distance of two parameter points of a family of curves with their own periods does not
change when each parameter is translated by a multiple of the period of its curve. -/
theorem FarApart.sub_int_mul_mixed {T : ι → ℝ} {r : ℝ} {i j : ι} {s t : ℝ}
    (h : FarApart (T i) r i j s t) (k l : ℤ) :
    FarApart (T i) r i j (s - k * T i) (t - l * T j) := by
  by_cases hij : i = j
  · subst hij
    exact h.sub_int_mul k l
  · exact Or.inl hij

section Family

variable {A V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- A double point of a family of curves with their own periods whose two parameter points are
not the same point consists of two parameter points at distance at least `r`, if the extended
slopes of the first curve from the first parameter over all steps of length at most `r` are not
zero. -/
theorem farApart_of_forall_dslope_ne_zero_mixed {f : ι → ℝ → V} {T : ι → ℝ} {r : ℝ}
    {i j : ι} (hper : Function.Periodic (f i) (T i)) {σ τ : ℝ}
    (hloc : ∀ d, |d| ≤ r → dslope (f i) σ (σ + d) ≠ 0) (heq : f i σ = f j τ)
    (hns : ¬ SameParam (T i) i j σ τ) : FarApart (T i) r i j σ τ := by
  by_cases hij : i = j
  · subst hij
    refine Or.inr fun k => ?_
    by_contra hlt
    rw [not_le] at hlt
    have hd : |τ + k * T i - σ| ≤ r := by
      rw [← abs_neg]
      have : -(τ + k * T i - σ) = σ - τ - k * T i := by ring
      rw [this]
      exact hlt.le
    have hne : τ + k * T i - σ ≠ 0 := fun h0 => hns ⟨rfl, k, by linarith⟩
    have h3 := hloc (τ + k * T i - σ) hd
    have h4 := sub_smul_dslope (f i) σ (σ + (τ + k * T i - σ))
    have h5 : f i (σ + (τ + k * T i - σ)) = f i σ := by
      rw [show σ + (τ + k * T i - σ) = τ + k * T i by ring, hper.int_mul k τ]
      exact heq.symm
    rw [h5, sub_self, add_sub_cancel_left, smul_eq_zero] at h4
    exact h4.elim hne h3
  · exact Or.inl hij

/-- A finite family of curves with their own periods depending on a parameter, of class `C¹`
jointly, whose velocity at the value `a₀` of the parameter does not vanish on the sets `R i`, has
nonzero extended slopes over all short steps from the points of these sets, uniformly for the
parameters near `a₀`. -/
theorem exists_pos_eventually_dslope_ne_zero_mixed [CompleteSpace V] [Finite ι] {T : ι → ℝ}
    {h : ι → A × ℝ → V} (hh : ∀ i, ContDiff ℝ 1 (h i))
    (hper : ∀ i a, Function.Periodic (fun x => h i (a, x)) (T i)) {R K : ι → Set ℝ}
    (hR : ∀ i, IsClosed (R i)) (hRper : ∀ i τ (m : ℤ), τ ∈ R i → τ - m * T i ∈ R i)
    (hK : ∀ i, IsCompact (K i)) (hRK : ∀ i, ∀ τ ∈ R i, ∃ m : ℤ, τ - m * T i ∈ K i) {a₀ : A}
    (himm : ∀ i, ∀ τ ∈ R i, deriv (fun x => h i (a₀, x)) τ ≠ 0) :
    ∃ r > 0, ∀ᶠ a in 𝓝 a₀, ∀ i, ∀ τ ∈ R i, ∀ d, |d| ≤ r →
      dslope (fun x => h i (a, x)) τ (τ + d) ≠ 0 := by
  have key : ∀ i, ∀ᶠ x in 𝓝 (a₀, (0 : ℝ)), ∀ τ : ℝ,
      ¬ (τ ∈ R i ∧ dslope (fun y => h i (x.1, y)) τ (τ + x.2) = 0) := by
    intro i
    refine eventually_forall_not_of_isCompact
      (P := fun (x : A × ℝ) τ => τ ∈ R i ∧ dslope (fun y => h i (x.1, y)) τ (τ + x.2) = 0)
      ?_ (hK i) ?_ ?_
    · refine ((hR i).preimage (f := fun p : (A × ℝ) × ℝ => p.2) (by fun_prop)).inter ?_
      refine isClosed_eq ?_ continuous_const
      exact (continuous_dslope_of_contDiff (hh i)).comp
        (by fun_prop : Continuous fun p : (A × ℝ) × ℝ => (p.1.1, p.2, p.2 + p.1.2))
    · rintro x τ ⟨h1, h2⟩
      obtain ⟨m, hm⟩ := hRK i τ h1
      refine ⟨τ - m * T i, hm, hRper i τ m h1, ?_⟩
      have := dslope_sub_int_mul (hper i x.1) τ (τ + x.2) m
      rw [show τ + x.2 - m * T i = τ - m * T i + x.2 by ring] at this
      rw [this]
      exact h2
    · rintro τ ⟨h1, h2⟩
      simp only [add_zero, dslope_same] at h2
      exact himm i τ h1 h2
  have key' := eventually_all.2 key
  rw [nhds_prod_eq, eventually_prod_iff] at key'
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := key'
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.1 hpb
  refine ⟨r / 2, half_pos hr, ?_⟩
  filter_upwards [hpa] with a ha i τ hτ d hd h0
  have hb : pb d := hrb (by rw [Real.dist_eq, sub_zero]; linarith)
  exact hab ha hb i τ ⟨hτ, h0⟩

/-- Being a family of immersed curves that are injective and have pairwise disjoint images is an
open condition on the parameter of a family of class `C¹` of curves with their own periods,
restricted to closed sets of parameters.  If for the value `a₀` of the parameter the velocities
do not vanish at the points of the sets `R i` and two points of these sets with the same image
are the same point, the same holds for all values of the parameter near `a₀`. -/
theorem eventually_injective_mixed [CompleteSpace V] [Finite ι] {T : ι → ℝ}
    {h : ι → A × ℝ → V} (hh : ∀ i, ContDiff ℝ 1 (h i))
    (hper : ∀ i a, Function.Periodic (fun x => h i (a, x)) (T i)) {R K : ι → Set ℝ}
    (hR : ∀ i, IsClosed (R i)) (hRper : ∀ i τ (m : ℤ), τ ∈ R i → τ - m * T i ∈ R i)
    (hK : ∀ i, IsCompact (K i)) (hRK : ∀ i, ∀ τ ∈ R i, ∃ m : ℤ, τ - m * T i ∈ K i) {a₀ : A}
    (hderiv : ∀ i, ∀ τ ∈ R i, deriv (fun x => h i (a₀, x)) τ ≠ 0)
    (hinj : ∀ i j, ∀ σ ∈ R i, ∀ τ ∈ R j, h i (a₀, σ) = h j (a₀, τ) →
      SameParam (T i) i j σ τ) :
    ∀ᶠ a in 𝓝 a₀, (∀ i, ∀ τ ∈ R i, deriv (fun x => h i (a, x)) τ ≠ 0) ∧
      ∀ i j, ∀ σ ∈ R i, ∀ τ ∈ R j, h i (a, σ) = h j (a, τ) →
        SameParam (T i) i j σ τ := by
  obtain ⟨r, hr, hloc⟩ :=
    exists_pos_eventually_dslope_ne_zero_mixed hh hper hR hRper hK hRK hderiv
  have hfar : ∀ i j, ∀ᶠ a in 𝓝 a₀, ∀ y : ℝ × ℝ,
      ¬ (y.1 ∈ R i ∧ y.2 ∈ R j ∧ h i (a, y.1) = h j (a, y.2) ∧
        FarApart (T i) r i j y.1 y.2) := by
    intro i j
    refine eventually_forall_not_of_isCompact
      (P := fun a (y : ℝ × ℝ) => y.1 ∈ R i ∧ y.2 ∈ R j ∧ h i (a, y.1) = h j (a, y.2) ∧
        FarApart (T i) r i j y.1 y.2) ?_ ((hK i).prod (hK j)) ?_ ?_
    · refine ((hR i).preimage (f := fun p : A × ℝ × ℝ => p.2.1) (by fun_prop)).inter
        (((hR j).preimage (f := fun p : A × ℝ × ℝ => p.2.2) (by fun_prop)).inter
        ((isClosed_eq ?_ ?_).inter ((isClosed_setOf_farApart (T i) r i j).preimage
          (f := fun p : A × ℝ × ℝ => (p.2.1, p.2.2)) (by fun_prop))))
      · exact (hh i).continuous.comp
          (by fun_prop : Continuous fun p : A × ℝ × ℝ => (p.1, p.2.1))
      · exact (hh j).continuous.comp
          (by fun_prop : Continuous fun p : A × ℝ × ℝ => (p.1, p.2.2))
    · rintro a ⟨σ, τ⟩ ⟨h1, h2, h3, h4⟩
      obtain ⟨m, hm⟩ := hRK i σ h1
      obtain ⟨l, hl⟩ := hRK j τ h2
      refine ⟨(σ - m * T i, τ - l * T j), ⟨hm, hl⟩, hRper i σ m h1, hRper j τ l h2, ?_,
        h4.sub_int_mul_mixed m l⟩
      exact (((hper i a).sub_int_mul_eq m).trans h3).trans ((hper j a).sub_int_mul_eq l).symm
    · rintro ⟨σ, τ⟩ ⟨h1, h2, h3, h4⟩
      exact h4.not_sameParam hr (hinj i j σ h1 τ h2 h3)
  have hfar' := eventually_all.2 fun i => eventually_all.2 (hfar i)
  filter_upwards [hloc, hfar'] with a ha1 ha2
  refine ⟨fun i τ hτ => ?_, fun i j σ hσ τ hτ hst => ?_⟩
  · have := ha1 i τ hτ 0 (by simpa using hr.le)
    rwa [add_zero, dslope_same] at this
  · by_contra hns
    exact ha2 i j (σ, τ) ⟨hσ, hτ, hst, farApart_of_forall_dslope_ne_zero_mixed
      (f := fun i x => h i (a, x)) (hper i a) (ha1 i σ hσ) hst hns⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A family of curves `p i` with their own periods `T i`, in a space with a bilinear form `B`,
is in general position on the sets `R i` of parameters: the velocities do not vanish at the
points of these sets, at two different points of these sets with the same image the form `B` does
not vanish on the two velocities, and no three different points of these sets have the same
image.  For plane curves and the determinant as `B` the second condition says that double points
are transversal. -/
structure IsGenericWith (B : E →L[ℝ] E →L[ℝ] ℝ) (T : ι → ℝ) (p : ι → ℝ → E)
    (R : ι → Set ℝ) : Prop where
  /-- The velocity does not vanish at the points of the sets. -/
  deriv_ne_zero : ∀ i, ∀ t ∈ R i, deriv (p i) t ≠ 0
  /-- The form does not vanish on the velocities at a double point formed by points of the
  sets. -/
  transversal : ∀ i j, ∀ s ∈ R i, ∀ t ∈ R j, p i s = p j t → ¬ SameParam (T i) i j s t →
    B (deriv (p i) s) (deriv (p j) t) ≠ 0
  /-- No three different points of the sets have the same image. -/
  no_triple : ∀ i j k, ∀ s ∈ R i, ∀ t ∈ R j, ∀ u ∈ R k, p i s = p j t → p j t = p k u →
    SameParam (T i) i j s t ∨ SameParam (T j) j k t u ∨ SameParam (T i) i k s u

/-- General position on closed sets of parameters is an open condition on the parameter of a
family of class `C¹` of curves with their own periods: if the curves of the parameter `a₀` are in
general position on the sets `R i`, so are the curves of all parameters near `a₀`. -/
theorem eventually_isGenericWith [CompleteSpace E] [Finite ι] (B : E →L[ℝ] E →L[ℝ] ℝ)
    {T : ι → ℝ} {g : ι → A × ℝ → E} (hg : ∀ i, ContDiff ℝ 1 (g i))
    (hper : ∀ i a, Function.Periodic (fun x => g i (a, x)) (T i)) {R K : ι → Set ℝ}
    (hR : ∀ i, IsClosed (R i)) (hRper : ∀ i τ (m : ℤ), τ ∈ R i → τ - m * T i ∈ R i)
    (hK : ∀ i, IsCompact (K i)) (hRK : ∀ i, ∀ τ ∈ R i, ∃ m : ℤ, τ - m * T i ∈ K i) {a₀ : A}
    (h₀ : IsGenericWith B T (fun i x => g i (a₀, x)) R) :
    ∀ᶠ a in 𝓝 a₀, IsGenericWith B T (fun i x => g i (a, x)) R := by
  have himm := h₀.deriv_ne_zero
  have htrans := h₀.transversal
  have htriple := h₀.no_triple
  obtain ⟨r, hr, hloc⟩ :=
    exists_pos_eventually_dslope_ne_zero_mixed hg hper hR hRper hK hRK himm
  have hval : ∀ i, Continuous fun p : A × ℝ × ℝ × ℝ => g i (p.1, p.2.1) := fun i =>
    (hg i).continuous.comp (by fun_prop)
  have hval2 : ∀ i, Continuous fun p : A × ℝ × ℝ × ℝ => g i (p.1, p.2.2.1) := fun i =>
    (hg i).continuous.comp (by fun_prop)
  have hval3 : ∀ i, Continuous fun p : A × ℝ × ℝ × ℝ => g i (p.1, p.2.2.2) := fun i =>
    (hg i).continuous.comp (by fun_prop)
  have hdper : ∀ i a, Function.Periodic (deriv fun x => g i (a, x)) (T i) := fun i a =>
    periodic_deriv (hper i a)
  have hred : ∀ i j k, ∀ y : ℝ × ℝ × ℝ, y.1 ∈ R i → y.2.1 ∈ R j → y.2.2 ∈ R k →
      ∃ m l n : ℤ, (y.1 - m * T i, y.2.1 - l * T j, y.2.2 - n * T k) ∈
        K i ×ˢ K j ×ˢ K k := by
    intro i j k y h1 h2 h3
    obtain ⟨m, hm⟩ := hRK i y.1 h1
    obtain ⟨l, hl⟩ := hRK j y.2.1 h2
    obtain ⟨n, hn⟩ := hRK k y.2.2 h3
    exact ⟨m, l, n, hm, hl, hn⟩
  have hpair : ∀ i j, ∀ᶠ a in 𝓝 a₀, ∀ y : ℝ × ℝ, ¬ (y.1 ∈ R i ∧ y.2 ∈ R j ∧
      g i (a, y.1) = g j (a, y.2) ∧
      B (deriv (fun x => g i (a, x)) y.1) (deriv (fun x => g j (a, x)) y.2) = 0 ∧
      FarApart (T i) r i j y.1 y.2) := by
    intro i j
    refine eventually_forall_not_of_isCompact
      (P := fun a (y : ℝ × ℝ) => y.1 ∈ R i ∧ y.2 ∈ R j ∧
        g i (a, y.1) = g j (a, y.2) ∧
        B (deriv (fun x => g i (a, x)) y.1) (deriv (fun x => g j (a, x)) y.2) = 0 ∧
        FarApart (T i) r i j y.1 y.2) ?_ ((hK i).prod (hK j)) ?_ ?_
    · refine ((hR i).preimage (f := fun p : A × ℝ × ℝ => p.2.1) (by fun_prop)).inter
        (((hR j).preimage (f := fun p : A × ℝ × ℝ => p.2.2) (by fun_prop)).inter
        ((isClosed_eq ?_ ?_).inter
        ((isClosed_eq (B.isBoundedBilinearMap.continuous.comp (Continuous.prodMk ?_ ?_))
          continuous_const).inter
        ((isClosed_setOf_farApart (T i) r i j).preimage
          (f := fun p : A × ℝ × ℝ => (p.2.1, p.2.2)) (by fun_prop)))))
      · exact (hg i).continuous.comp
          (by fun_prop : Continuous fun p : A × ℝ × ℝ => (p.1, p.2.1))
      · exact (hg j).continuous.comp
          (by fun_prop : Continuous fun p : A × ℝ × ℝ => (p.1, p.2.2))
      · exact (continuous_deriv_curve (hg i)).comp
          (by fun_prop : Continuous fun p : A × ℝ × ℝ => (p.1, p.2.1))
      · exact (continuous_deriv_curve (hg j)).comp
          (by fun_prop : Continuous fun p : A × ℝ × ℝ => (p.1, p.2.2))
    · rintro a ⟨σ, τ⟩ ⟨h1, h2, h3, h4, h5⟩
      obtain ⟨m, hm⟩ := hRK i σ h1
      obtain ⟨l, hl⟩ := hRK j τ h2
      refine ⟨(σ - m * T i, τ - l * T j), ⟨hm, hl⟩, hRper i σ m h1, hRper j τ l h2, ?_, ?_,
        h5.sub_int_mul_mixed m l⟩
      · exact (((hper i a).sub_int_mul_eq m).trans h3).trans ((hper j a).sub_int_mul_eq l).symm
      · rw [(hdper i a).sub_int_mul_eq m, (hdper j a).sub_int_mul_eq l]
        exact h4
    · rintro ⟨σ, τ⟩ ⟨h1, h2, h3, h4, h5⟩
      exact htrans i j σ h1 τ h2 h3 (h5.not_sameParam hr) h4
  have htrip : ∀ i j k, ∀ᶠ a in 𝓝 a₀, ∀ y : ℝ × ℝ × ℝ, ¬ (y.1 ∈ R i ∧ y.2.1 ∈ R j ∧
      y.2.2 ∈ R k ∧ g i (a, y.1) = g j (a, y.2.1) ∧ g j (a, y.2.1) = g k (a, y.2.2) ∧
      FarApart (T i) r i j y.1 y.2.1 ∧ FarApart (T j) r j k y.2.1 y.2.2 ∧
      FarApart (T i) r i k y.1 y.2.2) := by
    intro i j k
    refine eventually_forall_not_of_isCompact
      (P := fun a (y : ℝ × ℝ × ℝ) => y.1 ∈ R i ∧ y.2.1 ∈ R j ∧
        y.2.2 ∈ R k ∧ g i (a, y.1) = g j (a, y.2.1) ∧ g j (a, y.2.1) = g k (a, y.2.2) ∧
        FarApart (T i) r i j y.1 y.2.1 ∧ FarApart (T j) r j k y.2.1 y.2.2 ∧
        FarApart (T i) r i k y.1 y.2.2) ?_ ((hK i).prod ((hK j).prod (hK k))) ?_ ?_
    · refine ((hR i).preimage (f := fun p : A × ℝ × ℝ × ℝ => p.2.1) (by fun_prop)).inter
        (((hR j).preimage (f := fun p : A × ℝ × ℝ × ℝ => p.2.2.1) (by fun_prop)).inter
        (((hR k).preimage (f := fun p : A × ℝ × ℝ × ℝ => p.2.2.2) (by fun_prop)).inter
        ((isClosed_eq (hval i) (hval2 j)).inter
        ((isClosed_eq (hval2 j) (hval3 k)).inter
        (((isClosed_setOf_farApart (T i) r i j).preimage
          (f := fun p : A × ℝ × ℝ × ℝ => (p.2.1, p.2.2.1)) (by fun_prop)).inter
        (((isClosed_setOf_farApart (T j) r j k).preimage
          (f := fun p : A × ℝ × ℝ × ℝ => (p.2.2.1, p.2.2.2)) (by fun_prop)).inter
        ((isClosed_setOf_farApart (T i) r i k).preimage
          (f := fun p : A × ℝ × ℝ × ℝ => (p.2.1, p.2.2.2)) (by fun_prop))))))))
    · rintro a y ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      obtain ⟨m, l, n, hm, hl, hn⟩ := hred i j k y h1 h2 h3
      refine ⟨_, ⟨hm, hl, hn⟩, hRper i _ m h1, hRper j _ l h2, hRper k _ n h3, ?_, ?_,
        h6.sub_int_mul_mixed m l, h7.sub_int_mul_mixed l n, h8.sub_int_mul_mixed m n⟩
      · exact (((hper i a).sub_int_mul_eq m).trans h4).trans ((hper j a).sub_int_mul_eq l).symm
      · exact (((hper j a).sub_int_mul_eq l).trans h5).trans ((hper k a).sub_int_mul_eq n).symm
    · rintro y ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      rcases htriple i j k y.1 h1 y.2.1 h2 y.2.2 h3 h4 h5 with h | h | h
      · exact h6.not_sameParam hr h
      · exact h7.not_sameParam hr h
      · exact h8.not_sameParam hr h
  have hpair' := eventually_all.2 fun i => eventually_all.2 (hpair i)
  have htrip' := eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 (htrip i j)
  filter_upwards [hloc, hpair', htrip'] with a ha1 ha2 ha3
  have hfar : ∀ i j, ∀ σ ∈ R i, ∀ τ, g i (a, σ) = g j (a, τ) →
      ¬ SameParam (T i) i j σ τ → FarApart (T i) r i j σ τ :=
    fun i j σ hσ τ hst hns => farApart_of_forall_dslope_ne_zero_mixed
      (f := fun i x => g i (a, x)) (hper i a) (ha1 i σ hσ) hst hns
  refine ⟨fun i τ hτ => ?_, fun i j σ hσ τ hτ hst hns h0 => ?_,
    fun i j k σ hσ τ hτ υ hυ h1 h2 => ?_⟩
  · have := ha1 i τ hτ 0 (by simpa using hr.le)
    rwa [add_zero, dslope_same] at this
  · exact ha2 i j (σ, τ) ⟨hσ, hτ, hst, h0, hfar i j σ hσ τ hst hns⟩
  · by_contra hcon
    rw [not_or, not_or] at hcon
    exact ha3 i j k (σ, τ, υ) ⟨hσ, hτ, hυ, h1, h2, hfar i j σ hσ τ h1 hcon.1,
      hfar j k τ hτ υ h2 hcon.2.1, hfar i k σ hσ υ (h1.trans h2) hcon.2.2⟩

end Family

end Reidemeister

end

end

section

/-
Retimed curves of a smooth family of tangles: the curves obtained by taking each point of a
component at its own time.  Near a constant time they are close to the member of the family at
that time, and embeddedness and general position of the member pass to them.
-/

/-!
# Retimed curves of a family of tangles

Let `F` be a smooth family of tangles.  A *time function* assigns to every parameter `τ` of every
component `k` a time `θ k τ`, and the *retimed curves* are `τ ↦ F (θ k τ) k τ`
(`TangleB.retimeCurve`).  The hybrids `TangleB.hybridCurve` are of this kind.  When the time
function depends smoothly on a parameter `a` of a normed space and is constant, equal to `e`, at
the value `a₀` of the parameter, the retimed curves of the parameters near `a₀` are close to the
components of `F e` together with their velocities, they are embedded, and their projections are
in general position on every closed set of parameters on which the projection of `F e` is.

## Main definitions and results

* `TangleB.familyPeriod`: the period of the parameter of a component, `0` for arcs.
* `TangleB.retimeCurve`, `TangleB.retimeTangle`: the retimed curves, and the tangle they form when
  they are embedded.
* `TangleB.eventually_retime_dist_lt`: closeness to the member `F e`.
* `TangleB.eventually_retime_embedded`: the retimed curves are embedded.
* `TangleB.eventually_retime_isGenericWith`: general position on closed sets of parameters.
* `TangleB.eventually_forall_dist_hybridCurve_lt`, `TangleB.hybridCurve_of_eq_zero`,
  `TangleB.hybridCurve_of_eq_one`: the same for hybrids.
-/

open Set Filter Topology Reidemeister
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### Parameters of the components -/

/-- The period of the parameter of a component of a tangle: `1` for a closed curve and `0` for an
arc, which is not periodic. -/
def familyPeriod : Fin a ⊕ Fin c → ℝ
  | Sum.inl _ => 0
  | Sum.inr _ => 1

/-- The components of a member of a family of tangles are periodic with their periods. -/
theorem periodic_familyCurve (F : ℝ → TangleB a c) (k : Fin a ⊕ Fin c) (u : ℝ) :
    Function.Periodic (familyCurve F k u) (familyPeriod k) := by
  cases k with
  | inl i =>
    intro τ
    simp [familyPeriod]
  | inr j => exact (F u).circle_periodic j

/-- The parameter sets of the components are closed. -/
theorem isClosed_familyDomain (k : Fin a ⊕ Fin c) : IsClosed (familyDomain k) := by
  cases k with
  | inl i => exact isClosed_Icc
  | inr j => exact isClosed_univ

/-- The parameter sets of the components are invariant under the translations by the multiples
of the period. -/
theorem sub_int_mul_mem_familyDomain {k : Fin a ⊕ Fin c} {τ : ℝ} (m : ℤ)
    (h : τ ∈ familyDomain k) : τ - m * familyPeriod k ∈ familyDomain k := by
  cases k with
  | inl i => simpa [familyPeriod] using h
  | inr j => exact mem_univ _

/-- Every parameter of a component is a translate by a multiple of the period of a parameter in
the unit interval. -/
theorem exists_sub_int_mul_mem_Icc {k : Fin a ⊕ Fin c} {τ : ℝ} (h : τ ∈ familyDomain k) :
    ∃ m : ℤ, τ - m * familyPeriod k ∈ Icc (0 : ℝ) 1 := by
  cases k with
  | inl i =>
    have h' : τ ∈ Icc (0 : ℝ) 1 := h
    exact ⟨0, by simpa [familyPeriod] using h'⟩
  | inr j =>
    refine ⟨⌊τ⌋, ?_⟩
    simp only [familyPeriod, mul_one]
    exact ⟨Int.fract_nonneg τ, (Int.fract_lt_one τ).le⟩

/-- The points of a member of a family of tangles with their velocities, in terms of the
components. -/
theorem mem_jets_iff_familyCurve (F : ℝ → TangleB a c) (u : ℝ)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    j ∈ (F u).jets ↔
      ∃ k, ∃ τ ∈ familyDomain k, j = (familyCurve F k u τ, deriv (familyCurve F k u) τ) := by
  constructor
  · rintro (⟨i, t, ht, e⟩ | ⟨k, t, e⟩)
    · exact ⟨Sum.inl i, t, ht, e⟩
    · exact ⟨Sum.inr k, t, mem_univ _, e⟩
  · rintro ⟨k, τ, hτ, e⟩
    cases k with
    | inl i => exact Or.inl ⟨i, τ, hτ, e⟩
    | inr j => exact Or.inr ⟨j, τ, e⟩

/-- The points of a member of a family of tangles, in terms of the components. -/
theorem mem_carrier_iff_familyCurve (F : ℝ → TangleB a c) (u : ℝ) {p : ℝ × ℝ × ℝ} :
    p ∈ (F u).carrier ↔ ∃ k, ∃ τ ∈ familyDomain k, familyCurve F k u τ = p := by
  constructor
  · rintro (h | h)
    · obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 h
      exact ⟨Sum.inl i, t, ht, e⟩
    · obtain ⟨j, t, e⟩ := mem_iUnion.1 h
      exact ⟨Sum.inr j, t, mem_univ _, e⟩
  · rintro ⟨k, τ, hτ, e⟩
    cases k with
    | inl i => exact Or.inl (mem_iUnion.2 ⟨i, τ, hτ, e⟩)
    | inr j => exact Or.inr (mem_iUnion.2 ⟨j, τ, e⟩)

/-- The velocity of a component of a member of a family of tangles does not vanish on its
parameter set. -/
theorem deriv_familyCurve_ne_zero (F : ℝ → TangleB a c) (u : ℝ) {k : Fin a ⊕ Fin c} {τ : ℝ}
    (hτ : τ ∈ familyDomain k) : deriv (familyCurve F k u) τ ≠ 0 := by
  cases k with
  | inl i => exact (F u).arc_deriv_ne_zero i τ hτ
  | inr j => exact (F u).circle_deriv_ne_zero j τ

/-- Two parameters at which the components of a member of a family of tangles take the same
value are the same point: the components are the same and the parameters differ by a multiple of
the period. -/
theorem sameParam_of_familyCurve_eq (F : ℝ → TangleB a c) (u : ℝ) {k k' : Fin a ⊕ Fin c}
    {σ τ : ℝ} (hσ : σ ∈ familyDomain k) (hτ : τ ∈ familyDomain k')
    (h : familyCurve F k u σ = familyCurve F k' u τ) :
    SameParam (familyPeriod k) k k' σ τ := by
  rcases k with i | j <;> rcases k' with i' | j'
  · obtain ⟨rfl, rfl⟩ := (F u).arc_injective i i' σ hσ τ hτ h
    exact ⟨rfl, 0, by simp⟩
  · exact absurd h ((F u).arc_ne_circle i j' σ hσ τ)
  · exact absurd h.symm ((F u).arc_ne_circle i' j τ hτ σ)
  · have e1 : (F u).circle j (Int.fract σ) = (F u).circle j σ := by
      have := ((F u).circle_periodic j).sub_int_mul_eq (x := σ) ⌊σ⌋
      rwa [mul_one] at this
    have e2 : (F u).circle j' (Int.fract τ) = (F u).circle j' τ := by
      have := ((F u).circle_periodic j').sub_int_mul_eq (x := τ) ⌊τ⌋
      rwa [mul_one] at this
    have h' : (F u).circle j (Int.fract σ) = (F u).circle j' (Int.fract τ) :=
      (e1.trans h).trans e2.symm
    obtain ⟨rfl, hfr⟩ := (F u).circle_injective j j' (Int.fract σ)
      ⟨Int.fract_nonneg σ, Int.fract_lt_one σ⟩ (Int.fract τ)
      ⟨Int.fract_nonneg τ, Int.fract_lt_one τ⟩ h'
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 hfr
    exact ⟨rfl, z, by simpa [familyPeriod] using hz⟩

/-- Periodic curves take the same value at parameters that are the same point. -/
theorem eq_of_sameParam {X : Type*} {γ : Fin a ⊕ Fin c → ℝ → X}
    (hper : ∀ k, Function.Periodic (γ k) (familyPeriod k)) {k k' : Fin a ⊕ Fin c} {σ τ : ℝ}
    (h : SameParam (familyPeriod k) k k' σ τ) : γ k σ = γ k' τ := by
  obtain ⟨rfl, m, hm⟩ := h
  have := (hper k).int_mul m τ
  rw [← this, ← hm]
  congr 1
  ring

/-! ### Retimed curves -/

/-- The `k`-th retimed curve of the family `F` for the time function `θ`: the point of parameter
`τ` of the `k`-th component is taken at the time `θ k τ`. -/
def retimeCurve (F : ℝ → TangleB a c) (θ : Fin a ⊕ Fin c → ℝ → ℝ) (k : Fin a ⊕ Fin c) (τ : ℝ) :
    ℝ × ℝ × ℝ :=
  familyCurve F k (θ k τ) τ

/-- A family of curves is embedded: the velocities do not vanish on the parameter sets of the
components, and two parameters with the same image are the same point, that is, they belong to
the same component and differ by a multiple of its period. -/
def IsEmbeddedCurves (γ : Fin a ⊕ Fin c → ℝ → ℝ × ℝ × ℝ) : Prop :=
  (∀ k, ∀ τ ∈ familyDomain k, deriv (γ k) τ ≠ 0) ∧
    ∀ k k', ∀ σ ∈ familyDomain k, ∀ τ ∈ familyDomain k', γ k σ = γ k' τ →
      SameParam (familyPeriod k) k k' σ τ

section Retime

variable {F : ℝ → TangleB a c}

/-- A retimed curve of a smooth family for a smooth time function is smooth. -/
theorem IsSmoothFamily.contDiff_retimeCurve (hF : IsSmoothFamily F)
    {θ : Fin a ⊕ Fin c → ℝ → ℝ} (k : Fin a ⊕ Fin c) (hθ : ContDiff ℝ ∞ (θ k)) :
    ContDiff ℝ ∞ (retimeCurve F θ k) :=
  (hF.contDiff_familyCurve k).comp (hθ.prodMk contDiff_id)

/-- A retimed curve for a time function with the period of the component has this period. -/
theorem periodic_retimeCurve (F : ℝ → TangleB a c) {θ : Fin a ⊕ Fin c → ℝ → ℝ}
    (k : Fin a ⊕ Fin c) (hθ : Function.Periodic (θ k) (familyPeriod k)) :
    Function.Periodic (retimeCurve F θ k) (familyPeriod k) := by
  intro τ
  show familyCurve F k (θ k (τ + familyPeriod k)) (τ + familyPeriod k) = familyCurve F k (θ k τ) τ
  rw [hθ τ]
  exact periodic_familyCurve F k _ τ

/-- The tangle formed by the retimed curves of a smooth family for a smooth time function, when
these curves are embedded: they stay in the box of the family, and the end points of the arcs
are those of members of the family. -/
def retimeTangle (F : ℝ → TangleB a c) (hF : IsSmoothFamily F) (θ : Fin a ⊕ Fin c → ℝ → ℝ)
    (hθ : ∀ k, ContDiff ℝ ∞ (θ k)) (hper : ∀ k, Function.Periodic (θ k) (familyPeriod k))
    (hemb : IsEmbeddedCurves (retimeCurve F θ)) : TangleB a c where
  width := (F 0).width
  height := (F 0).height
  width_pos := (F 0).width_pos
  height_pos := (F 0).height_pos
  arc i := retimeCurve F θ (Sum.inl i)
  circle j := retimeCurve F θ (Sum.inr j)
  arc_contDiff i := hF.contDiff_retimeCurve _ (hθ _)
  circle_contDiff j := hF.contDiff_retimeCurve _ (hθ _)
  circle_periodic j := periodic_retimeCurve F _ (hper _)
  arc_deriv_ne_zero i t ht := hemb.1 (Sum.inl i) t ht
  circle_deriv_ne_zero j t := hemb.1 (Sum.inr j) t (mem_univ _)
  arc_injective i i' t ht t' ht' h := by
    obtain ⟨hk, m, hm⟩ := hemb.2 (Sum.inl i) (Sum.inl i') t ht t' ht' h
    refine ⟨Sum.inl_injective hk, ?_⟩
    simp only [familyPeriod, mul_zero] at hm
    linarith
  circle_injective j j' t ht t' ht' h := by
    obtain ⟨hk, m, hm⟩ := hemb.2 (Sum.inr j) (Sum.inr j') t (mem_univ _) t' (mem_univ _) h
    refine ⟨Sum.inr_injective hk, ?_⟩
    simp only [familyPeriod, mul_one] at hm
    have h1 : (m : ℝ) < 1 := by
      rw [← hm]
      linarith [ht.2, ht'.1]
    have h2 : (-1 : ℝ) < m := by
      rw [← hm]
      linarith [ht.1, ht'.2]
    have h3 : m < 1 := by exact_mod_cast h1
    have h4 : -1 < m := by exact_mod_cast h2
    have h5 : m = 0 := by omega
    rw [h5, Int.cast_zero] at hm
    linarith
  arc_ne_circle i j t ht t' h := by
    have := (hemb.2 (Sum.inl i) (Sum.inr j) t ht t' (mem_univ _) h).1
    cases this
  arc_mem_openBox i t ht := by
    have := (F (θ (Sum.inl i) t)).arc_mem_openBox i t ht
    rwa [hF.width_eq _ 0, hF.height_eq _ 0] at this
  circle_mem_openBox j t := by
    have := (F (θ (Sum.inr j) t)).circle_mem_openBox j t
    rwa [hF.width_eq _ 0, hF.height_eq _ 0] at this
  arc_zero_mem i := by
    have := (F (θ (Sum.inl i) 0)).arc_zero_mem i
    rwa [hF.width_eq _ 0, hF.height_eq _ 0] at this
  arc_one_mem i := by
    have := (F (θ (Sum.inl i) 1)).arc_one_mem i
    rwa [hF.width_eq _ 0, hF.height_eq _ 0] at this

/-- The components of a family of tangles formed by retimed curves are the retimed curves. -/
theorem familyCurve_retimeTangle (hF : IsSmoothFamily F) (θ : ℝ → Fin a ⊕ Fin c → ℝ → ℝ)
    (hθ : ∀ v k, ContDiff ℝ ∞ (θ v k))
    (hper : ∀ v k, Function.Periodic (θ v k) (familyPeriod k))
    (hemb : ∀ v, IsEmbeddedCurves (retimeCurve F (θ v))) (k : Fin a ⊕ Fin c) (v : ℝ) :
    familyCurve (fun v => retimeTangle F hF (θ v) (hθ v) (hper v) (hemb v)) k v =
      retimeCurve F (θ v) k := by
  cases k <;> rfl

/-! ### Time functions depending on a parameter -/

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {θ : Fin a ⊕ Fin c → A × ℝ → ℝ} {a₀ : A} {e : ℝ}

/-- The retimed curves of a smooth family for a time function that depends smoothly on a
parameter are jointly smooth in the parameter of the time function and the parameter of the
curve. -/
theorem IsSmoothFamily.contDiff_retime (hF : IsSmoothFamily F) (k : Fin a ⊕ Fin c)
    (hθ : ContDiff ℝ ∞ (θ k)) :
    ContDiff ℝ ∞ fun z : A × ℝ => familyCurve F k (θ k z) z.2 :=
  (hF.contDiff_familyCurve k).comp (hθ.prodMk contDiff_snd)

omit [NormedAddCommGroup A] [NormedSpace ℝ A] in
/-- The retimed curves for a time function with the periods of the components have these
periods. -/
theorem periodic_retime (F : ℝ → TangleB a c) (k : Fin a ⊕ Fin c) (x : A)
    (hper : Function.Periodic (fun τ => θ k (x, τ)) (familyPeriod k)) :
    Function.Periodic (fun τ => familyCurve F k (θ k (x, τ)) τ) (familyPeriod k) :=
  periodic_retimeCurve F (θ := fun k τ => θ k (x, τ)) k hper

omit [NormedAddCommGroup A] [NormedSpace ℝ A] in
/-- At a value of the parameter at which the time function is constant the retimed curves are
the components of a member of the family. -/
theorem retime_eq_familyCurve (F : ℝ → TangleB a c) (h₀ : ∀ k τ, θ k (a₀, τ) = e)
    (k : Fin a ⊕ Fin c) : (fun τ => familyCurve F k (θ k (a₀, τ)) τ) = familyCurve F k e := by
  funext τ
  rw [h₀]

/-- **Retimed curves are embedded.**  If the time function of a smooth family of tangles depends
smoothly on a parameter and is constant at the value `a₀` of the parameter, the retimed curves
are embedded for all values of the parameter near `a₀`. -/
theorem eventually_retime_embedded (hF : IsSmoothFamily F) (hθ : ∀ k, ContDiff ℝ ∞ (θ k))
    (hper : ∀ k x, Function.Periodic (fun τ => θ k (x, τ)) (familyPeriod k))
    (h₀ : ∀ k τ, θ k (a₀, τ) = e) :
    ∀ᶠ x in 𝓝 a₀, IsEmbeddedCurves (retimeCurve F fun k τ => θ k (x, τ)) := by
  refine eventually_injective_mixed (T := familyPeriod)
    (h := fun k z => familyCurve F k (θ k z) z.2) (R := familyDomain)
    (K := fun _ => Icc (0 : ℝ) 1) (a₀ := a₀)
    (fun k => (hF.contDiff_retime k (hθ k)).of_le (by simp))
    (fun k x => periodic_retime F k x (hper k x)) isClosed_familyDomain
    (fun k τ m h => sub_int_mul_mem_familyDomain m h) (fun _ => isCompact_Icc)
    (fun k τ h => exists_sub_int_mul_mem_Icc h) ?_ ?_
  · intro k τ hτ
    rw [retime_eq_familyCurve F h₀ k]
    exact deriv_familyCurve_ne_zero F e hτ
  · intro k k' σ hσ τ hτ h
    simp only [h₀] at h
    exact sameParam_of_familyCurve_eq F e hσ hτ h

/-- **Retimed curves are in general position where the member is.**  If the time function of a
smooth family of tangles depends smoothly on a parameter and is constant, equal to `e`, at the
value `a₀` of the parameter, and the projections of the components of `F e` are in general
position on closed sets `R k` of parameters, then so are the projections of the retimed curves
for all values of the parameter near `a₀`. -/
theorem eventually_retime_isGenericWith (hF : IsSmoothFamily F)
    (hθ : ∀ k, ContDiff ℝ ∞ (θ k))
    (hper : ∀ k x, Function.Periodic (fun τ => θ k (x, τ)) (familyPeriod k))
    (h₀ : ∀ k τ, θ k (a₀, τ) = e) {R : Fin a ⊕ Fin c → Set ℝ} (hR : ∀ k, IsClosed (R k))
    (hRD : ∀ k, R k ⊆ familyDomain k)
    (hRper : ∀ k τ (m : ℤ), τ ∈ R k → τ - m * familyPeriod k ∈ R k)
    (hgen : IsGenericWith det2L familyPeriod (fun k => projCurve F k e) R) :
    ∀ᶠ x in 𝓝 a₀, IsGenericWith det2L familyPeriod
      (fun k τ => proj (retimeCurve F (fun k τ => θ k (x, τ)) k τ)) R := by
  refine eventually_isGenericWith det2L (T := familyPeriod)
    (g := fun k z => projL (familyCurve F k (θ k z) z.2)) (R := R)
    (K := fun _ => Icc (0 : ℝ) 1) (a₀ := a₀)
    (fun k => projL.contDiff.comp ((hF.contDiff_retime k (hθ k)).of_le (by simp)))
    (fun k x τ => congrArg projL (periodic_retime F k x (hper k x) τ)) hR hRper
    (fun _ => isCompact_Icc) (fun k τ h => exists_sub_int_mul_mem_Icc (hRD k h)) ?_
  have e0 : (fun k x => projL (familyCurve F k (θ k (a₀, x)) x)) = fun k => projCurve F k e := by
    funext k x
    rw [h₀]
    rfl
  rw [e0]
  exact hgen

/-- **Retimed curves are close to the member.**  If the time function of a smooth family of
tangles depends smoothly on a parameter and is constant, equal to `e`, at the value `a₀` of the
parameter, then for all values of the parameter near `a₀` the retimed curves and their
velocities are within `ε` of the components of `F e` and their velocities, on the parameter sets
of the components. -/
theorem eventually_retime_dist_lt (hF : IsSmoothFamily F) (hθ : ∀ k, ContDiff ℝ ∞ (θ k))
    (hper : ∀ k x, Function.Periodic (fun τ => θ k (x, τ)) (familyPeriod k))
    (h₀ : ∀ k τ, θ k (a₀, τ) = e) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 a₀, ∀ k, ∀ τ ∈ familyDomain k,
      dist (retimeCurve F (fun k τ => θ k (x, τ)) k τ) (familyCurve F k e τ) < ε ∧
      dist (deriv (retimeCurve F (fun k τ => θ k (x, τ)) k) τ) (deriv (familyCurve F k e) τ)
        < ε := by
  have hC1 : ∀ k, ContDiff ℝ 1 fun z : A × ℝ => familyCurve F k (θ k z) z.2 := fun k =>
    (hF.contDiff_retime k (hθ k)).of_le (by simp)
  have h1 : ∀ k, ∀ᶠ x in 𝓝 a₀, ∀ τ ∈ Icc (0 : ℝ) 1,
      dist (familyCurve F k (θ k (x, τ)) τ) (familyCurve F k (θ k (a₀, τ)) τ) < ε := fun k =>
    eventually_forall_dist_lt_of_isCompact (h := fun z : A × ℝ => familyCurve F k (θ k z) z.2)
      (hC1 k).continuous isCompact_Icc a₀ hε
  have h2 : ∀ k, ∀ᶠ x in 𝓝 a₀, ∀ τ ∈ Icc (0 : ℝ) 1,
      dist (deriv (fun y => familyCurve F k (θ k (x, y)) y) τ)
        (deriv (fun y => familyCurve F k (θ k (a₀, y)) y) τ) < ε := fun k =>
    eventually_forall_dist_lt_of_isCompact
      (h := fun z : A × ℝ => deriv (fun y => familyCurve F k (θ k (z.1, y)) y) z.2)
      (continuous_deriv_curve (hC1 k)) isCompact_Icc a₀ hε
  filter_upwards [eventually_all.2 h1, eventually_all.2 h2] with x hx1 hx2 k τ hτ
  obtain ⟨m, hm⟩ := exists_sub_int_mul_mem_Icc hτ
  have p1 := periodic_retime F k x (hper k x)
  have p2 := periodic_familyCurve F k e
  have q1 := hx1 k _ hm
  have q2 := hx2 k _ hm
  rw [retime_eq_familyCurve F h₀ k] at q2
  rw [h₀] at q1
  have e1 : familyCurve F k (θ k (x, τ - m * familyPeriod k)) (τ - m * familyPeriod k) =
      familyCurve F k (θ k (x, τ)) τ := p1.sub_int_mul_eq m
  rw [e1, p2.sub_int_mul_eq m] at q1
  rw [(periodic_deriv p1).sub_int_mul_eq m, (periodic_deriv p2).sub_int_mul_eq m] at q2
  exact ⟨q1, q2⟩

end Retime

/-! ### Hybrids -/

section Hybrid

variable {F : ℝ → TangleB a c} {χ : ℝ × ℝ → ℝ}

/-- The projection to the plane does not increase distances. -/
theorem dist_proj_le (x y : ℝ × ℝ × ℝ) : dist (proj x) (proj y) ≤ dist x y := by
  simp only [proj, Prod.dist_eq]
  exact max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))

/-- The velocity of the projection of a curve in space is the projection of its velocity. -/
theorem deriv_proj_comp {γ : ℝ → ℝ × ℝ × ℝ} {τ : ℝ} (hγ : DifferentiableAt ℝ γ τ) :
    deriv (fun t => proj (γ t)) τ = proj (deriv γ τ) :=
  (projL.hasFDerivAt.comp_hasDerivAt τ hγ.hasDerivAt).deriv

/-- The projections of the components of a member of a family of tangles are periodic with the
periods of the components. -/
theorem periodic_projCurve (F : ℝ → TangleB a c) (k : Fin a ⊕ Fin c) (u : ℝ) :
    Function.Periodic (projCurve F k u) (familyPeriod k) :=
  fun τ => congrArg proj (periodic_familyCurve F k u τ)

/-- The projections of the components of a member of a family of tangles are continuous. -/
theorem continuous_projCurve (F : ℝ → TangleB a c) (k : Fin a ⊕ Fin c) (u : ℝ) :
    Continuous (projCurve F k u) :=
  projL.continuous.comp (differentiable_familyCurve F k u).continuous

/-- The time function of the hybrids of a smooth family for a smooth cut-off function is jointly
smooth in the pair of times and the parameter of the curve. -/
theorem IsSmoothFamily.contDiff_hybridTime (hF : IsSmoothFamily F) (hχ : ContDiff ℝ ∞ χ)
    (e : ℝ) (k : Fin a ⊕ Fin c) :
    ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => hybridTime F e χ k z.1 z.2 := by
  have hx : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => projCurve F k e z.2 :=
    (hF.contDiff_projCurve k).comp (contDiff_const.prodMk contDiff_snd)
  exact (contDiff_fst.comp contDiff_fst).add
    (((contDiff_snd.comp contDiff_fst).sub (contDiff_fst.comp contDiff_fst)).mul (hχ.comp hx))

/-- The time function of the hybrids has the periods of the components. -/
theorem periodic_hybridTime (F : ℝ → TangleB a c) (e : ℝ) (χ : ℝ × ℝ → ℝ) (k : Fin a ⊕ Fin c)
    (p : ℝ × ℝ) : Function.Periodic (hybridTime F e χ k p) (familyPeriod k) := by
  intro τ
  unfold hybridTime
  rw [periodic_projCurve F k e τ]

/-- On the diagonal the time function of the hybrids is constant. -/
theorem hybridTime_diag (F : ℝ → TangleB a c) (e : ℝ) (χ : ℝ × ℝ → ℝ) (k : Fin a ⊕ Fin c)
    (u τ : ℝ) : hybridTime F e χ k (u, u) τ = u := by
  simp [hybridTime]

/-- **Hybrids are close to the member at the event time.**  For all pairs of times `p` near
`(e, e)` the hybrid curves and their velocities are within `ε` of the components of `F e` and
their velocities, on the parameter sets of the components. -/
theorem eventually_forall_dist_hybridCurve_lt (hF : IsSmoothFamily F) (hχ : ContDiff ℝ ∞ χ)
    (e : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (e, e), ∀ k, ∀ τ ∈ familyDomain k,
      dist (hybridCurve F e χ k p τ) (familyCurve F k e τ) < ε ∧
      dist (deriv (hybridCurve F e χ k p) τ) (deriv (familyCurve F k e) τ) < ε :=
  eventually_retime_dist_lt (θ := fun k z => hybridTime F e χ k z.1 z.2) hF
    (fun k => hF.contDiff_hybridTime hχ e k) (fun k x => periodic_hybridTime F e χ k x)
    (fun k τ => hybridTime_diag F e χ k e τ) hε

/-- Where the cut-off function vanishes at the projection of the point of `F e`, the hybrid
curve is the curve of the earlier time. -/
theorem hybridCurve_of_eq_zero {e : ℝ} {k : Fin a ⊕ Fin c} {p : ℝ × ℝ} {τ : ℝ}
    (h : χ (projCurve F k e τ) = 0) : hybridCurve F e χ k p τ = familyCurve F k p.1 τ := by
  simp [hybridCurve, hybridTime, h]

/-- Where the cut-off function is `1` at the projection of the point of `F e`, the hybrid curve
is the curve of the later time. -/
theorem hybridCurve_of_eq_one {e : ℝ} {k : Fin a ⊕ Fin c} {p : ℝ × ℝ} {τ : ℝ}
    (h : χ (projCurve F k e τ) = 1) : hybridCurve F e χ k p τ = familyCurve F k p.2 τ := by
  simp [hybridCurve, hybridTime, h]

/-- If the cut-off function is constant on an open set of the plane that contains the projection
of a point of `F e`, it takes this constant value at the projections of the points of `F e` of
all nearby parameters. -/
theorem eventually_projCurve_eq_of_isOpen (F : ℝ → TangleB a c) (k : Fin a ⊕ Fin c) (e : ℝ)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {y : ℝ} (h : ∀ x ∈ U, χ x = y) {τ : ℝ}
    (hτ : projCurve F k e τ ∈ U) : ∀ᶠ τ' in 𝓝 τ, χ (projCurve F k e τ') = y :=
  ((continuous_projCurve F k e).continuousAt.eventually (hU.mem_nhds hτ)).mono
    fun _ h' => h _ h'

end Hybrid

end TangleB

end

section

/-
The hybrid of a smooth family of tangles at an event point is a tangle in generic position whose
diagram is isotopic to that of the later member of the family.
-/

/-!
# The hybrid at an event point

Let `F` be a smooth family of tangles with fixed end points, `x₀` a point of the plane and `χ` a
smooth function of the plane that is `1` on an open square around `x₀`, and suppose that the
projection of `F e` is generic away from `x₀`.  For a pair of times `p = (s, t)` the hybrid
follows the family up to the time `t` where `χ` is `1` at the projection of the point of `F e`
and up to the time `s` where `χ` vanishes there (`TangleB.hybridCurve`).

The main result `TangleB.eventually_exists_isHybrid` says that for all pairs of times near
`(e, e)` for which `F t` is in generic position the hybrid curves form a tangle in generic
position whose diagram is isotopic to that of `F t`.  The isotopy is the *freeze family*: its
member of parameter `v ∈ [0, 1]` takes the point of parameter `τ` at the time
`s + (t - s) (χ + v (1 - χ))`, so that it is the hybrid for `v = 0` and `F t` for `v = 1`.  All
members are embedded, being close to `F e`; at the parameters that `F e` carries into the square
they agree with `F t`, which is generic; on the closed set of parameters that `F e` carries
outside the square of half the side they are in general position because `F e` is; and by
closeness all parameters of a double or triple point are of one of these two kinds.

## Main definitions and results

* `TangleB.freezeTime`: the time function of the freeze family.
* `TangleB.GenericOff.isGenericWith`: general position away from a point, for parameters.
* `TangleB.hasGenericProjection_of_close`: a tangle that is close to `F e`, generic where `F e` is
  away from `x₀`, and equal to a generic tangle near `x₀`, is in generic position.
* `TangleB.eventually_exists_isHybrid`: the main result.
-/

open Set Filter Topology Reidemeister
open scoped ContDiff

namespace TangleB

variable {a c : ℕ} {F : ℝ → TangleB a c} {χ : ℝ × ℝ → ℝ}

/-! ### General position in terms of parameters -/

/-- If the projection of a member of a family of tangles is generic away from the point `x₀` of
the plane, the projections of its components are in general position on all sets of parameters
that are not carried to `x₀`. -/
theorem GenericOff.isGenericWith {e : ℝ} {x₀ : ℝ × ℝ} (h : (F e).GenericOff x₀)
    {R : Fin a ⊕ Fin c → Set ℝ} (hRD : ∀ k, R k ⊆ familyDomain k)
    (hx : ∀ k, ∀ τ ∈ R k, projCurve F k e τ ≠ x₀) :
    IsGenericWith det2L familyPeriod (fun k => projCurve F k e) R := by
  have hjet : ∀ k, ∀ τ ∈ R k,
      (familyCurve F k e τ, deriv (familyCurve F k e) τ) ∈ (F e).jets := fun k τ hτ =>
    (mem_jets_iff_familyCurve F e).2 ⟨k, τ, hRD k hτ, rfl⟩
  have hcar : ∀ k, ∀ τ ∈ R k, familyCurve F k e τ ∈ (F e).carrier := fun k τ hτ =>
    (mem_carrier_iff_familyCurve F e).2 ⟨k, τ, hRD k hτ, rfl⟩
  refine ⟨fun k τ hτ => ?_, fun k k' σ hσ τ hτ heq hns => ?_,
    fun k₁ k₂ k₃ τ₁ h₁ τ₂ h₂ τ₃ h₃ e₁ e₂ => ?_⟩
  · rw [deriv_projCurve]
    exact h.1 _ (hjet k τ hτ) (hx k τ hτ)
  · rw [det2L_apply, deriv_projCurve, deriv_projCurve]
    refine h.2.1 _ (hjet k σ hσ) _ (hjet k' τ hτ) (fun hne => hns ?_) heq (hx k σ hσ)
    exact sameParam_of_familyCurve_eq F e (hRD k hσ) (hRD k' hτ) hne
  · rcases h.2.2 _ (hcar k₁ τ₁ h₁) _ (hcar k₂ τ₂ h₂) _ (hcar k₃ τ₃ h₃) e₁ e₂ (hx k₁ τ₁ h₁)
      with h' | h' | h'
    · exact Or.inl (sameParam_of_familyCurve_eq F e (hRD _ h₁) (hRD _ h₂) h')
    · exact Or.inr (Or.inl (sameParam_of_familyCurve_eq F e (hRD _ h₂) (hRD _ h₃) h'))
    · exact Or.inr (Or.inr (sameParam_of_familyCurve_eq F e (hRD _ h₁) (hRD _ h₃) h'))

/-- A tangle `G v` is in generic position if it compares as follows with two members `F e` and
`F t` of a family, for a point `x₀` of the plane and a radius `ρ`: its components are within
`ρ / 4` of those of `F e` in projection; the projections of its components are in general
position on the parameters that `F e` carries outside the open square of radius `ρ / 2` around
`x₀`; at the parameters that `F e` carries into the open square of radius `ρ` its components
agree with those of `F t`, with the same velocities; and `F t` is in generic position. -/
theorem hasGenericProjection_of_close {G : ℝ → TangleB a c} {e t v : ℝ} {x₀ : ℝ × ℝ} {ρ : ℝ}
    (hout : IsGenericWith det2L familyPeriod (fun k τ => proj (familyCurve G k v τ))
      fun k => {τ | τ ∈ familyDomain k ∧ projCurve F k e τ ∉ Metric.ball x₀ (ρ / 2)})
    (hclose : ∀ k, ∀ τ ∈ familyDomain k,
      dist (proj (familyCurve G k v τ)) (projCurve F k e τ) < ρ / 4)
    (hin : ∀ k, ∀ τ ∈ familyDomain k, projCurve F k e τ ∈ Metric.ball x₀ ρ →
      familyCurve G k v τ = familyCurve F k t τ ∧
        deriv (familyCurve G k v) τ = deriv (familyCurve F k t) τ)
    (hgt : (F t).HasGenericProjection) : (G v).HasGenericProjection := by
  -- the two kinds of parameters
  have hnear : ∀ k, ∀ τ ∈ familyDomain k, dist (proj (familyCurve G k v τ)) x₀ < 3 * ρ / 4 →
      projCurve F k e τ ∈ Metric.ball x₀ ρ := by
    intro k τ hτ hd
    rw [Metric.mem_ball]
    have h1 := hclose k τ hτ
    have h2 := dist_triangle_left (projCurve F k e τ) x₀ (proj (familyCurve G k v τ))
    linarith
  have hfar : ∀ k, ∀ τ ∈ familyDomain k, 3 * ρ / 4 ≤ dist (proj (familyCurve G k v τ)) x₀ →
      τ ∈ {τ | τ ∈ familyDomain k ∧ projCurve F k e τ ∉ Metric.ball x₀ (ρ / 2)} := by
    intro k τ hτ hd
    refine ⟨hτ, fun hmem => ?_⟩
    rw [Metric.mem_ball] at hmem
    have h1 := hclose k τ hτ
    have h2 := dist_triangle (proj (familyCurve G k v τ)) (projCurve F k e τ) x₀
    linarith
  have hjet : ∀ k, ∀ τ ∈ familyDomain k,
      (familyCurve F k t τ, deriv (familyCurve F k t) τ) ∈ (F t).jets := fun k τ hτ =>
    (mem_jets_iff_familyCurve F t).2 ⟨k, τ, hτ, rfl⟩
  have hcar : ∀ k, ∀ τ ∈ familyDomain k, familyCurve F k t τ ∈ (F t).carrier := fun k τ hτ =>
    (mem_carrier_iff_familyCurve F t).2 ⟨k, τ, hτ, rfl⟩
  have hderiv : ∀ k τ, deriv (fun τ => proj (familyCurve G k v τ)) τ =
      proj (deriv (familyCurve G k v) τ) := fun k τ =>
    deriv_proj_comp (differentiable_familyCurve G k v τ)
  have hsame : ∀ {k k' : Fin a ⊕ Fin c} {σ τ : ℝ}, SameParam (familyPeriod k) k k' σ τ →
      familyCurve G k v σ = familyCurve G k' v τ := fun h =>
    eq_of_sameParam (γ := fun k => familyCurve G k v) (fun k => periodic_familyCurve G k v) h
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨k, τ, hτ, rfl⟩ := (mem_jets_iff_familyCurve G v).1 hj
    rcases lt_or_ge (dist (proj (familyCurve G k v τ)) x₀) (3 * ρ / 4) with hd | hd
    · show proj (deriv (familyCurve G k v) τ) ≠ 0
      rw [(hin k τ hτ (hnear k τ hτ hd)).2]
      exact hgt.1 _ (hjet k τ hτ)
    · show proj (deriv (familyCurve G k v) τ) ≠ 0
      rw [← hderiv]
      exact hout.deriv_ne_zero k τ (hfar k τ hτ hd)
  · intro j hj j' hj' hne hproj
    obtain ⟨k, σ, hσ, rfl⟩ := (mem_jets_iff_familyCurve G v).1 hj
    obtain ⟨k', τ, hτ, rfl⟩ := (mem_jets_iff_familyCurve G v).1 hj'
    have hproj' : proj (familyCurve G k v σ) = proj (familyCurve G k' v τ) := hproj
    have hne' : familyCurve G k v σ ≠ familyCurve G k' v τ := hne
    show det2 (proj (deriv (familyCurve G k v) σ)) (proj (deriv (familyCurve G k' v) τ)) ≠ 0
    rcases lt_or_ge (dist (proj (familyCurve G k v σ)) x₀) (3 * ρ / 4) with hd | hd
    · have hd' : dist (proj (familyCurve G k' v τ)) x₀ < 3 * ρ / 4 := by rwa [← hproj']
      obtain ⟨e1, e2⟩ := hin k σ hσ (hnear k σ hσ hd)
      obtain ⟨e3, e4⟩ := hin k' τ hτ (hnear k' τ hτ hd')
      rw [e2, e4]
      refine hgt.2.1 _ (hjet k σ hσ) _ (hjet k' τ hτ) ?_ ?_
      · show familyCurve F k t σ ≠ familyCurve F k' t τ
        rw [← e1, ← e3]
        exact hne'
      · show proj (familyCurve F k t σ) = proj (familyCurve F k' t τ)
        rw [← e1, ← e3]
        exact hproj'
    · have hd' : 3 * ρ / 4 ≤ dist (proj (familyCurve G k' v τ)) x₀ := by rwa [← hproj']
      have := hout.transversal k k' σ (hfar k σ hσ hd) τ (hfar k' τ hτ hd') hproj'
        (fun hs => hne' (hsame hs))
      rwa [det2L_apply, hderiv, hderiv] at this
  · intro p hp q hq r hr hpq hqr
    obtain ⟨k₁, τ₁, h₁, rfl⟩ := (mem_carrier_iff_familyCurve G v).1 hp
    obtain ⟨k₂, τ₂, h₂, rfl⟩ := (mem_carrier_iff_familyCurve G v).1 hq
    obtain ⟨k₃, τ₃, h₃, rfl⟩ := (mem_carrier_iff_familyCurve G v).1 hr
    rcases lt_or_ge (dist (proj (familyCurve G k₁ v τ₁)) x₀) (3 * ρ / 4) with hd | hd
    · have hd₂ : dist (proj (familyCurve G k₂ v τ₂)) x₀ < 3 * ρ / 4 := by rwa [← hpq]
      have hd₃ : dist (proj (familyCurve G k₃ v τ₃)) x₀ < 3 * ρ / 4 := by rwa [← hqr]
      have e1 := (hin k₁ τ₁ h₁ (hnear k₁ τ₁ h₁ hd)).1
      have e2 := (hin k₂ τ₂ h₂ (hnear k₂ τ₂ h₂ hd₂)).1
      have e3 := (hin k₃ τ₃ h₃ (hnear k₃ τ₃ h₃ hd₃)).1
      rw [e1, e2] at hpq
      rw [e2, e3] at hqr
      rw [e1, e2, e3]
      exact hgt.2.2 _ (hcar k₁ τ₁ h₁) _ (hcar k₂ τ₂ h₂) _ (hcar k₃ τ₃ h₃) hpq hqr
    · have hd₂ : 3 * ρ / 4 ≤ dist (proj (familyCurve G k₂ v τ₂)) x₀ := by rwa [← hpq]
      have hd₃ : 3 * ρ / 4 ≤ dist (proj (familyCurve G k₃ v τ₃)) x₀ := by rwa [← hqr]
      rcases hout.no_triple k₁ k₂ k₃ τ₁ (hfar k₁ τ₁ h₁ hd) τ₂ (hfar k₂ τ₂ h₂ hd₂) τ₃
        (hfar k₃ τ₃ h₃ hd₃) hpq hqr with h' | h' | h'
      · exact Or.inl (hsame h')
      · exact Or.inr (Or.inl (hsame h'))
      · exact Or.inr (Or.inr (hsame h'))

/-! ### The freeze family -/

/-- The time function of the freeze family of the family `F` for the cut-off function `χ`: for
the pair of times `q.1` and the parameter `q.2` of the freeze family, the point of parameter `τ`
of the `k`-th component is taken at the time `q.1.1 + (q.1.2 - q.1.1) (χ + q.2 (1 - χ))`, where
`χ` is evaluated at the projection of the point of `F e`.  For `q.2 = 0` this is the time
function of the hybrid, and for `q.2 = 1` it is the constant `q.1.2`. -/
def freezeTime (F : ℝ → TangleB a c) (e : ℝ) (χ : ℝ × ℝ → ℝ) (k : Fin a ⊕ Fin c)
    (q : (ℝ × ℝ) × ℝ) (τ : ℝ) : ℝ :=
  q.1.1 + (q.1.2 - q.1.1) * (χ (projCurve F k e τ) + q.2 * (1 - χ (projCurve F k e τ)))

/-- The time function of the freeze family of a smooth family for a smooth cut-off function is
jointly smooth. -/
theorem IsSmoothFamily.contDiff_freezeTime (hF : IsSmoothFamily F) (hχ : ContDiff ℝ ∞ χ)
    (e : ℝ) (k : Fin a ⊕ Fin c) :
    ContDiff ℝ ∞ fun z : ((ℝ × ℝ) × ℝ) × ℝ => freezeTime F e χ k z.1 z.2 := by
  have hx : ContDiff ℝ ∞ fun z : ((ℝ × ℝ) × ℝ) × ℝ => χ (projCurve F k e z.2) :=
    hχ.comp ((hF.contDiff_projCurve k).comp (contDiff_const.prodMk contDiff_snd))
  have h1 : ContDiff ℝ ∞ fun z : ((ℝ × ℝ) × ℝ) × ℝ => z.1.1.1 :=
    contDiff_fst.comp (contDiff_fst.comp contDiff_fst)
  have h2 : ContDiff ℝ ∞ fun z : ((ℝ × ℝ) × ℝ) × ℝ => z.1.1.2 :=
    contDiff_snd.comp (contDiff_fst.comp contDiff_fst)
  have h3 : ContDiff ℝ ∞ fun z : ((ℝ × ℝ) × ℝ) × ℝ => z.1.2 := contDiff_snd.comp contDiff_fst
  exact h1.add ((h2.sub h1).mul (hx.add (h3.mul (contDiff_const.sub hx))))

/-- The time function of the freeze family has the periods of the components. -/
theorem periodic_freezeTime (F : ℝ → TangleB a c) (e : ℝ) (χ : ℝ × ℝ → ℝ) (k : Fin a ⊕ Fin c)
    (q : (ℝ × ℝ) × ℝ) : Function.Periodic (freezeTime F e χ k q) (familyPeriod k) := by
  intro τ
  unfold freezeTime
  rw [periodic_projCurve F k e τ]

/-- For a pair of equal times the time function of the freeze family is constant. -/
theorem freezeTime_diag (F : ℝ → TangleB a c) (e : ℝ) (χ : ℝ × ℝ → ℝ) (k : Fin a ⊕ Fin c)
    (u v τ : ℝ) : freezeTime F e χ k ((u, u), v) τ = u := by
  simp [freezeTime]

/-- At the parameter `0` the time function of the freeze family is that of the hybrid. -/
theorem freezeTime_zero (F : ℝ → TangleB a c) (e : ℝ) (χ : ℝ × ℝ → ℝ) (k : Fin a ⊕ Fin c)
    (p : ℝ × ℝ) (τ : ℝ) : freezeTime F e χ k (p, 0) τ = hybridTime F e χ k p τ := by
  simp [freezeTime, hybridTime]

/-- At the parameter `1` the time function of the freeze family is the later time. -/
theorem freezeTime_one (F : ℝ → TangleB a c) (e : ℝ) (χ : ℝ × ℝ → ℝ) (k : Fin a ⊕ Fin c)
    (p : ℝ × ℝ) (τ : ℝ) : freezeTime F e χ k (p, 1) τ = p.2 := by
  simp [freezeTime]

/-- Where the cut-off function is `1` at the projection of the point of `F e`, the time function
of the freeze family is the later time. -/
theorem freezeTime_of_eq_one {e : ℝ} {k : Fin a ⊕ Fin c} {τ : ℝ}
    (h : χ (projCurve F k e τ) = 1) (q : (ℝ × ℝ) × ℝ) : freezeTime F e χ k q τ = q.1.2 := by
  simp [freezeTime, h]

/-! ### The main result -/

/-- **The freeze family at an event point.**  Let `F` be a smooth family of tangles with fixed
end points, `χ` a smooth function of the plane that is `1` on the open square of radius `ρ`
around the point `x₀`, and suppose that the projection of `F e` is generic away from `x₀`.  Then
for all pairs of times `p` near `(e, e)` such that `F p.2` is in generic position, there is a
smooth family of tangles in generic position, with fixed end points, which starts at a tangle of
the hybrid curves and arrives at `F p.2`. -/
theorem eventually_exists_isHybrid_family {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (hE : HasFixedEnds F) {e : ℝ} {x₀ : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) {χ : ℝ × ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ1 : ∀ x ∈ Metric.ball x₀ ρ, χ x = 1)
    (hgen : (F e).GenericOff x₀) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (e, e), (F p.2).HasGenericProjection →
      ∃ G : ℝ → TangleB a c, IsSmoothFamily G ∧ HasFixedEnds G ∧
        (∀ v, (G v).HasGenericProjection) ∧ IsHybrid F e χ p (G 0) ∧ G 1 = F p.2 := by
  -- the time function of the freeze family, on the space of pairs of times and parameters
  obtain ⟨θ, hθdef⟩ : ∃ θ : Fin a ⊕ Fin c → ((ℝ × ℝ) × ℝ) × ℝ → ℝ,
      θ = fun k z => freezeTime F e χ k z.1 z.2 := ⟨_, rfl⟩
  have hθ : ∀ k, ContDiff ℝ ∞ (θ k) := by
    intro k
    rw [hθdef]
    exact hF.contDiff_freezeTime hχ e k
  have hper : ∀ k x, Function.Periodic (fun τ => θ k (x, τ)) (familyPeriod k) := by
    intro k x
    rw [hθdef]
    exact periodic_freezeTime F e χ k x
  have h₀ : ∀ (v : ℝ) k τ, θ k (((e, e), v), τ) = e := by
    intro v k τ
    rw [hθdef]
    exact freezeTime_diag F e χ k e v τ
  -- the parameters carried by `F e` outside the open square of half the radius
  obtain ⟨R, hRdef⟩ : ∃ R : Fin a ⊕ Fin c → Set ℝ, R = fun k =>
      {τ | τ ∈ familyDomain k ∧ projCurve F k e τ ∉ Metric.ball x₀ (ρ / 2)} := ⟨_, rfl⟩
  have hRclosed : ∀ k, IsClosed (R k) := by
    intro k
    rw [hRdef]
    exact (isClosed_familyDomain k).inter
      (Metric.isOpen_ball.preimage (continuous_projCurve F k e)).isClosed_compl
  have hRD : ∀ k, R k ⊆ familyDomain k := by
    intro k τ h
    rw [hRdef] at h
    exact h.1
  have hRper : ∀ k τ (m : ℤ), τ ∈ R k → τ - m * familyPeriod k ∈ R k := by
    intro k τ m h
    rw [hRdef] at h ⊢
    refine ⟨sub_int_mul_mem_familyDomain m h.1, ?_⟩
    rw [(periodic_projCurve F k e).sub_int_mul_eq m]
    exact h.2
  have hgenR : IsGenericWith det2L familyPeriod (fun k => projCurve F k e) R := by
    refine hgen.isGenericWith hRD fun k τ hτ hx => ?_
    rw [hRdef] at hτ
    refine hτ.2 ?_
    rw [hx]
    exact Metric.mem_ball_self (half_pos hρ)
  -- the members of the freeze family are embedded, generic off the square, close to `F e`
  have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (e, e), ∀ v ∈ Icc (0 : ℝ) 1,
      IsEmbeddedCurves (retimeCurve F fun k τ => θ k ((p, v), τ)) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun v _ =>
      eventually_retime_embedded (a₀ := ((e, e), v)) hF hθ hper (h₀ v)
  have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (e, e), ∀ v ∈ Icc (0 : ℝ) 1,
      IsGenericWith det2L familyPeriod
        (fun k τ => proj (retimeCurve F (fun k τ => θ k ((p, v), τ)) k τ)) R :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun v _ =>
      eventually_retime_isGenericWith (a₀ := ((e, e), v)) hF hθ hper (h₀ v) hRclosed hRD hRper
        hgenR
  have h3 : ∀ᶠ p : ℝ × ℝ in 𝓝 (e, e), ∀ v ∈ Icc (0 : ℝ) 1, ∀ k, ∀ τ ∈ familyDomain k,
      dist (retimeCurve F (fun k τ => θ k ((p, v), τ)) k τ) (familyCurve F k e τ) < ρ / 4 ∧
      dist (deriv (retimeCurve F (fun k τ => θ k ((p, v), τ)) k) τ)
        (deriv (familyCurve F k e) τ) < ρ / 4 :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun v _ =>
      eventually_retime_dist_lt (a₀ := ((e, e), v)) hF hθ hper (h₀ v) (by positivity)
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3 hgt
  subst hθdef
  subst hRdef
  -- the freeze family for the pair of times `p`
  have hc01 : ∀ v : ℝ, Real.smoothTransition v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  obtain ⟨θ', hθ'def⟩ : ∃ θ' : ℝ → Fin a ⊕ Fin c → ℝ → ℝ,
      θ' = fun v k τ => freezeTime F e χ k (p, Real.smoothTransition v) τ := ⟨_, rfl⟩
  have hθ's : ∀ v k, ContDiff ℝ ∞ (θ' v k) := by
    intro v k
    rw [hθ'def]
    exact (hF.contDiff_freezeTime hχ e k).comp (contDiff_const.prodMk contDiff_id)
  have hper' : ∀ v k, Function.Periodic (θ' v k) (familyPeriod k) := by
    intro v k
    rw [hθ'def]
    exact periodic_freezeTime F e χ k _
  have hemb' : ∀ v, IsEmbeddedCurves (retimeCurve F (θ' v)) := by
    intro v
    rw [hθ'def]
    exact hp1 _ (hc01 v)
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → TangleB a c,
      G = fun v => retimeTangle F hF (θ' v) (hθ's v) (hper' v) (hemb' v) := ⟨_, rfl⟩
  have hGc : ∀ k v, familyCurve G k v = retimeCurve F (θ' v) k := by
    intro k v
    rw [hGdef]
    exact familyCurve_retimeTangle hF θ' hθ's hper' hemb' k v
  have hGgen : ∀ v, (G v).HasGenericProjection := by
    intro v
    refine hasGenericProjection_of_close (F := F) (e := e) (t := p.2) (x₀ := x₀) (ρ := ρ)
      ?_ ?_ ?_ hgt
    · have e0 : (fun k τ => proj (familyCurve G k v τ)) =
          fun k τ => proj (retimeCurve F (θ' v) k τ) := by
        funext k τ
        rw [hGc]
      rw [e0, hθ'def]
      exact hp2 _ (hc01 v)
    · intro k τ hτ
      rw [hGc, hθ'def]
      exact (dist_proj_le _ _).trans_lt (hp3 _ (hc01 v) k τ hτ).1
    · intro k τ hτ hball
      rw [hGc]
      have hev : ∀ᶠ τ' in 𝓝 τ, χ (projCurve F k e τ') = 1 :=
        eventually_projCurve_eq_of_isOpen F k e Metric.isOpen_ball hχ1 hball
      have heq : ∀ τ', χ (projCurve F k e τ') = 1 →
          retimeCurve F (θ' v) k τ' = familyCurve F k p.2 τ' := by
        intro τ' h'
        rw [hθ'def]
        show familyCurve F k (freezeTime F e χ k (p, Real.smoothTransition v) τ') τ' = _
        rw [freezeTime_of_eq_one h']
      exact ⟨heq τ (hχ1 _ hball), Filter.EventuallyEq.deriv_eq (hev.mono heq)⟩
  have harc : ∀ v i τ, (G v).arc i τ =
      familyCurve F (Sum.inl i)
        (freezeTime F e χ (Sum.inl i) (p, Real.smoothTransition v) τ) τ := by
    intro v i τ
    subst hGdef
    subst hθ'def
    rfl
  have hcirc : ∀ v j τ, (G v).circle j τ =
      familyCurve F (Sum.inr j)
        (freezeTime F e χ (Sum.inr j) (p, Real.smoothTransition v) τ) τ := by
    intro v j τ
    subst hGdef
    subst hθ'def
    rfl
  have hw : ∀ v, (G v).width = (F 0).width := by
    intro v
    rw [hGdef]
    rfl
  have hh : ∀ v, (G v).height = (F 0).height := by
    intro v
    rw [hGdef]
    rfl
  have hsm : ∀ k, ContDiff ℝ ∞ fun z : ℝ × ℝ =>
      familyCurve F k (freezeTime F e χ k (p, Real.smoothTransition z.1) z.2) z.2 := fun k =>
    (hF.contDiff_familyCurve k).comp
      (((hF.contDiff_freezeTime hχ e k).comp
        ((contDiff_const.prodMk (Real.smoothTransition.contDiff.comp contDiff_fst)).prodMk
          contDiff_snd)).prodMk contDiff_snd)
  refine ⟨G, ⟨fun v => (hw v).trans (hw 0).symm, fun v => (hh v).trans (hh 0).symm,
    fun i => ?_, fun j => ?_⟩, fun v i => ⟨?_, ?_⟩, hGgen,
    ⟨(hw 0).trans (hF.width_eq 0 e), (hh 0).trans (hF.height_eq 0 e), fun i τ => ?_,
      fun j τ => ?_⟩,
    ext_of ((hw 1).trans (hF.width_eq 0 p.2)) ((hh 1).trans (hF.height_eq 0 p.2))
      (fun i τ => ?_) fun j τ => ?_⟩
  · have e0 : (fun z : ℝ × ℝ => (G z.1).arc i z.2) = fun z : ℝ × ℝ =>
        familyCurve F (Sum.inl i)
          (freezeTime F e χ (Sum.inl i) (p, Real.smoothTransition z.1) z.2) z.2 :=
      funext fun z => harc z.1 i z.2
    rw [e0]
    exact hsm (Sum.inl i)
  · have e0 : (fun z : ℝ × ℝ => (G z.1).circle j z.2) = fun z : ℝ × ℝ =>
        familyCurve F (Sum.inr j)
          (freezeTime F e χ (Sum.inr j) (p, Real.smoothTransition z.1) z.2) z.2 :=
      funext fun z => hcirc z.1 j z.2
    rw [e0]
    exact hsm (Sum.inr j)
  · rw [harc, harc]
    exact hE.arc_zero _ _ i
  · rw [harc, harc]
    exact hE.arc_one _ _ i
  · rw [harc, Real.smoothTransition.zero, freezeTime_zero]
    rfl
  · rw [hcirc, Real.smoothTransition.zero, freezeTime_zero]
    rfl
  · rw [harc, Real.smoothTransition.one, freezeTime_one]
    rfl
  · rw [hcirc, Real.smoothTransition.one, freezeTime_one]
    rfl

/-- **The hybrid at an event point.**  Let `F` be a smooth family of tangles with fixed end
points, `χ` a smooth function of the plane that is `1` on the open square of radius `ρ` around
the point `x₀`, and suppose that the projection of `F e` is generic away from `x₀`.  Then for all
pairs of times `p` near `(e, e)` such that `F p.2` is in generic position, the hybrid curves form
a tangle in generic position whose diagram is isotopic to that of `F p.2`. -/
theorem eventually_exists_isHybrid {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (hE : HasFixedEnds F) {e : ℝ} {x₀ : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) {χ : ℝ × ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ1 : ∀ x ∈ Metric.ball x₀ ρ, χ x = 1)
    (hgen : (F e).GenericOff x₀) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (e, e), (F p.2).HasGenericProjection →
      ∃ H : TangleB a c, IsHybrid F e χ p H ∧ H.HasGenericProjection ∧
        H.DiagramIsotopic (F p.2) := by
  filter_upwards [eventually_exists_isHybrid_family hF hE hρ hχ hχ1 hgen] with p hp hgt
  obtain ⟨G, hG, hGE, hGgen, hH, h1⟩ := hp hgt
  refine ⟨G 0, hH, hGgen 0, ?_, ?_, G, hG, hGE, hGgen, rfl, rfl, rfl, by rw [h1]⟩
  · rw [← h1]
    exact hG.width_eq 0 1
  · rw [← h1]
    exact hG.height_eq 0 1

end TangleB

end
