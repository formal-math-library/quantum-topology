/-
The times at which the projection of a member of a family of tangles with nondegenerate defects
fails to be generic are finite in number.
-/
import Canon.Lemmas.Tangle.Defects
import Canon.Lemmas.Reidemeister.Smooth.EventCusp
import Canon.Lemmas.Reidemeister.Smooth.EventTangency
import Canon.Lemmas.Reidemeister.Smooth.EventTriple

/-!
# Finitely many non-generic times

Let `G` be a smooth family of tangles all of whose defects over the unit interval of times are
nondegenerate (`TangleB.HasNondegenerateDefects`).  This file shows that the projection of `G u`
to the `(x, z)`-plane is generic for all but finitely many times `u` of the unit interval.

A time at which the projection is not generic has a cusp, a tangency or a triple point, and the
parameters of the points that take part in it can be taken in the unit interval.  So the
non-generic times are the times of the points of three kinds of subsets of the compact cubes
`[0, 1]²`, `[0, 1]³` and `[0, 1]⁴` of times and parameters: the zeros of the projected velocity,
the pairs of different points of the tangle with the same image and parallel projected
velocities, and the triples of different points of the tangle with the same image.  Each of
these sets is finite, since it accumulates at no point `z` of its cube:

* if `z` satisfies the closed conditions and its points are different points of the tangle, it
  is a nondegenerate zero of one of the maps `Reidemeister.Smooth.cuspMap`,
  `Reidemeister.Smooth.tangencyMap`, `Reidemeister.Smooth.tripleMap`, and such a zero is
  isolated;
* if two points of `z` are the same point of the tangle and the projected velocity does not
  vanish there, the projection is injective near this point at all nearby times, so that nearby
  parameters with the same image give the same point of the tangle;
* if two points of `z` are the same point of the tangle and the projected velocity vanishes
  there, the point is a nondegenerate cusp and no other point of the tangle lies over it; the
  local form of the cusp (`Reidemeister.Smooth.exists_cusp`) shows that near it, at the nearby
  times, the only pair of different parameters with the same image is a transversal double
  point.

## Main results

* `TangleB.finite_of_forall_eventually_notMem`: a subset of a compact set that accumulates at no
  point of the compact set is finite.
* `TangleB.eventually_ne_zero_of_injective_fderiv`: a zero with injective derivative is isolated.
* `TangleB.exists_window_of_cusp`: the pairs and triples of parameters with the same image near
  a nondegenerate cusp.
* `TangleB.finite_setOf_cusp`, `TangleB.finite_setOf_tangency`, `TangleB.finite_setOf_triple`: the
  three kinds of defects occur at finitely many points of the cubes of times and parameters.
* `TangleB.finite_setOf_not_hasGenericProjection`: the non-generic times are finite in number.
-/

open Set Filter Topology Reidemeister Reidemeister.Smooth
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### Two general facts -/

/-- A subset of a compact set that accumulates at no point of the compact set is finite. -/
theorem finite_of_forall_eventually_notMem {X : Type*} [TopologicalSpace X] {K Z : Set X}
    (hK : IsCompact K) (hZ : Z ⊆ K) (h : ∀ z ∈ K, ∀ᶠ z' in 𝓝[≠] z, z' ∉ Z) : Z.Finite := by
  have key : (K ∩ Z).Finite := by
    refine hK.induction_on (p := fun V => (V ∩ Z).Finite) (by simp)
      (fun V W hVW hW => hW.subset (inter_subset_inter_left _ hVW))
      (fun V W hV hW => by rw [union_inter_distrib_right]; exact hV.union hW) fun z hz => ?_
    have h1 := h z hz
    rw [eventually_nhdsWithin_iff] at h1
    refine ⟨{z' | z' ∈ ({z}ᶜ : Set X) → z' ∉ Z}, mem_nhdsWithin_of_mem_nhds h1,
      (finite_singleton z).subset ?_⟩
    rintro z' ⟨hz1, hz2⟩
    by_contra hne
    exact hz1 hne hz2
  exact key.subset fun z hz => ⟨hZ hz, hz⟩

/-- A zero of a differentiable map at which the derivative is injective is isolated.  If a map
on a finite-dimensional space is differentiable at a point and its derivative there is injective
in case the point is a zero, then the map does not vanish at the nearby points different from
this point. -/
theorem eventually_ne_zero_of_injective_fderiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {z : E} (hf : DifferentiableAt ℝ f z)
    (hinj : f z = 0 → Function.Injective (fderiv ℝ f z)) : ∀ᶠ z' in 𝓝[≠] z, f z' ≠ 0 := by
  by_cases h0 : f z = 0
  · obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith (fderiv ℝ f z : E →ₗ[ℝ] F)
      (LinearMap.ker_eq_bot.2 (hinj h0))
    exact hf.hasFDerivAt.eventually_ne ⟨K, hK⟩
  · exact (hf.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds

/-- Near a point of a moving curve at which the velocity does not vanish, the curves of the
nearby times are injective: two parameters near `t₀` with the same image at a time near `u₀`
are equal. -/
theorem eventually_eq_of_deriv_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {γ : ℝ → ℝ → V} (hγ : ContDiff ℝ 1 fun p : ℝ × ℝ => γ p.1 p.2)
    {u₀ t₀ : ℝ} (h : deriv (γ u₀) t₀ ≠ 0) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (u₀, t₀, t₀), γ z.1 z.2.1 = γ z.1 z.2.2 → z.2.1 = z.2.2 := by
  have hc := continuous_dslope_of_contDiff (h := fun p : ℝ × ℝ => γ p.1 p.2) hγ
  have h0 : dslope (fun x => γ u₀ x) t₀ t₀ ≠ 0 := by rwa [dslope_same]
  filter_upwards [hc.continuousAt.eventually_ne h0] with z hz heq
  by_contra hne
  apply hz
  rw [dslope_of_ne _ (Ne.symm hne), slope, heq, vsub_self, smul_zero]

/-! ### Near a cusp -/

/-- Near a nondegenerate cusp of the projection of a component, at the nearby times, two
different parameters with the same image have linearly independent velocities, and of three
parameters with the same image two are equal. -/
theorem exists_window_of_cusp {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {k : Fin a ⊕ Fin c}
    {u₀ t₀ : ℝ} (h0 : deriv (projCurve G k u₀) t₀ = 0)
    (hnd : Function.Injective (fderiv ℝ (cuspMap (projCurve G k)) (u₀, t₀)))
    (h23 : det2 (iteratedDeriv 2 (projCurve G k u₀) t₀)
      (iteratedDeriv 3 (projCurve G k u₀) t₀) ≠ 0) :
    ∃ δ > 0, ∃ ε > 0, ∀ u, |u - u₀| < ε →
      (∀ x ∈ Icc (t₀ - δ) (t₀ + δ), ∀ y ∈ Icc (t₀ - δ) (t₀ + δ),
        projCurve G k u x = projCurve G k u y → x ≠ y →
        det2 (deriv (projCurve G k u) x) (deriv (projCurve G k u) y) ≠ 0) ∧
      ∀ x ∈ Icc (t₀ - δ) (t₀ + δ), ∀ y ∈ Icc (t₀ - δ) (t₀ + δ), ∀ w ∈ Icc (t₀ - δ) (t₀ + δ),
        projCurve G k u x = projCurve G k u y → projCurve G k u y = projCurve G k u w →
        x = y ∨ y = w ∨ x = w := by
  obtain ⟨κ, -, H⟩ := exists_cusp isAreaForm_det2L (hG.contDiff_projCurve k) h0 hnd
    (by rwa [det2L_apply])
  obtain ⟨δ, hδ, -, ε, hε, -, Hinj, Hdbl⟩ := H 1 one_pos
  refine ⟨δ, hδ, ε, hε, fun u hu => ?_⟩
  by_cases hs : κ * (u - u₀) ≤ 0
  · have inj := Hinj u hu hs
    exact ⟨fun x hx y hy heq hne => absurd (inj hx hy heq) hne,
      fun x hx y hy w _ heq _ => Or.inl (inj hx hy heq)⟩
  · obtain ⟨p, q, -, hpq, -, -, hdet, huniq⟩ := Hdbl u hu (not_le.1 hs)
    rw [det2L_apply] at hdet
    have hp : ∀ x ∈ Icc (t₀ - δ) (t₀ + δ), ∀ y ∈ Icc (t₀ - δ) (t₀ + δ),
        projCurve G k u x = projCurve G k u y → x ≠ y → (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
      intro x hx y hy heq hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl (huniq x hx y hy hlt heq)
      · exact Or.inr (huniq y hy x hx hgt heq.symm).symm
    refine ⟨fun x hx y hy heq hne => ?_, fun x hx y hy w hw hxy hyw => ?_⟩
    · rcases hp x hx y hy heq hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdet
      · intro h
        apply hdet
        simp only [det2] at h ⊢
        linarith
    · by_contra hcon
      rw [not_or, not_or] at hcon
      rcases hp x hx y hy hxy hcon.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hp y hy w hw hyw hcon.2.1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rcases hp x hx w hw (hxy.trans hyw) hcon.2.2 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
      linarith

/-! ### Nearby parameters with the same image -/

/-- Parameters of a component that agree up to multiples of the period give the same point. -/
theorem familyCurve_eq_of_add_int_mul_eq (G : ℝ → TangleB a c) (k : Fin a ⊕ Fin c) (u : ℝ)
    {s₁ s₂ : ℝ} {m₁ m₂ : ℤ} (h : s₁ + m₁ * familyPeriod k = s₂ + m₂ * familyPeriod k) :
    familyCurve G k u s₁ = familyCurve G k u s₂ := by
  rw [← (periodic_familyCurve G k u).int_mul m₁ s₁, h,
    (periodic_familyCurve G k u).int_mul m₂ s₂]

/-- A translate by a multiple of the period of a parameter that tends to `t` is eventually in a
window round the corresponding translate of `t`. -/
theorem eventually_add_int_mul_mem_Icc {X : Type*} {l : Filter X} {σ : X → ℝ} {t t₀ p δ : ℝ}
    {m : ℤ} (hσ : Tendsto σ l (𝓝 t)) (h : t + m * p = t₀) (hδ : 0 < δ) :
    ∀ᶠ x in l, σ x + m * p ∈ Icc (t₀ - δ) (t₀ + δ) := by
  have h1 : Tendsto (fun x => σ x + m * p) l (𝓝 t₀) := by
    rw [← h]
    exact hσ.add_const _
  exact h1.eventually (Icc_mem_nhds (by linarith) (by linarith))

variable {G : ℝ → TangleB a c} {k : Fin a ⊕ Fin c} {u₀ t₀ : ℝ} {X : Type*} {l : Filter X}
  {τ σ₁ σ₂ σ₃ : X → ℝ} {t₁ t₂ t₃ : ℝ} {m₁ m₂ m₃ : ℤ}

/-- Two parameters near the same point of a component, at which the projected velocity does not
vanish, that have the same image in the plane at a nearby time, give the same point of the
tangle. -/
theorem eventually_familyCurve_eq_of_deriv_ne_zero (hG : IsSmoothFamily G)
    (hv : deriv (projCurve G k u₀) t₀ ≠ 0) (hτ : Tendsto τ l (𝓝 u₀))
    (hσ₁ : Tendsto σ₁ l (𝓝 t₁)) (hσ₂ : Tendsto σ₂ l (𝓝 t₂))
    (h₁ : t₁ + m₁ * familyPeriod k = t₀) (h₂ : t₂ + m₂ * familyPeriod k = t₀) :
    ∀ᶠ x in l, projCurve G k (τ x) (σ₁ x) = projCurve G k (τ x) (σ₂ x) →
      familyCurve G k (τ x) (σ₁ x) = familyCurve G k (τ x) (σ₂ x) := by
  have key := eventually_eq_of_deriv_ne_zero (γ := projCurve G k)
    ((hG.contDiff_projCurve k).of_le (by simp)) hv
  have htend : Tendsto
      (fun x => (τ x, σ₁ x + m₁ * familyPeriod k, σ₂ x + m₂ * familyPeriod k)) l
      (𝓝 (u₀, t₀, t₀)) := by
    refine hτ.prodMk_nhds (Tendsto.prodMk_nhds ?_ ?_)
    · rw [← h₁]
      exact hσ₁.add_const _
    · rw [← h₂]
      exact hσ₂.add_const _
  filter_upwards [htend.eventually key] with x hx heq
  refine familyCurve_eq_of_add_int_mul_eq G k (τ x) (hx ?_)
  show projCurve G k (τ x) (σ₁ x + m₁ * familyPeriod k) =
    projCurve G k (τ x) (σ₂ x + m₂ * familyPeriod k)
  rw [(periodic_projCurve G k (τ x)).int_mul m₁, (periodic_projCurve G k (τ x)).int_mul m₂]
  exact heq

/-- Two parameters near a nondegenerate cusp of the projection of a component that have the same
image in the plane at a nearby time give the same point of the tangle, or the projected
velocities at them are linearly independent. -/
theorem eventually_pair_of_cusp (hG : IsSmoothFamily G) (h0 : deriv (projCurve G k u₀) t₀ = 0)
    (hnd : Function.Injective (fderiv ℝ (cuspMap (projCurve G k)) (u₀, t₀)))
    (h23 : det2 (iteratedDeriv 2 (projCurve G k u₀) t₀)
      (iteratedDeriv 3 (projCurve G k u₀) t₀) ≠ 0)
    (hτ : Tendsto τ l (𝓝 u₀)) (hσ₁ : Tendsto σ₁ l (𝓝 t₁)) (hσ₂ : Tendsto σ₂ l (𝓝 t₂))
    (h₁ : t₁ + m₁ * familyPeriod k = t₀) (h₂ : t₂ + m₂ * familyPeriod k = t₀) :
    ∀ᶠ x in l, projCurve G k (τ x) (σ₁ x) = projCurve G k (τ x) (σ₂ x) →
      familyCurve G k (τ x) (σ₁ x) = familyCurve G k (τ x) (σ₂ x) ∨
      det2 (deriv (projCurve G k (τ x)) (σ₁ x)) (deriv (projCurve G k (τ x)) (σ₂ x)) ≠ 0 := by
  obtain ⟨δ, hδ, ε, hε, H⟩ := exists_window_of_cusp hG h0 hnd h23
  have hτ' : ∀ᶠ x in l, |τ x - u₀| < ε := by
    filter_upwards [hτ.eventually (Ioo_mem_nhds (by linarith : u₀ - ε < u₀)
      (by linarith : u₀ < u₀ + ε))] with x hx
    exact abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  filter_upwards [hτ', eventually_add_int_mul_mem_Icc hσ₁ h₁ hδ,
    eventually_add_int_mul_mem_Icc hσ₂ h₂ hδ] with x hx hw₁ hw₂ heq
  have hper := periodic_projCurve G k (τ x)
  by_cases hne : σ₁ x + m₁ * familyPeriod k = σ₂ x + m₂ * familyPeriod k
  · exact Or.inl (familyCurve_eq_of_add_int_mul_eq G k (τ x) hne)
  · right
    have h3 := (H (τ x) hx).1 _ hw₁ _ hw₂ (by rw [hper.int_mul m₁, hper.int_mul m₂]; exact heq)
      hne
    rwa [(periodic_deriv hper).int_mul m₁, (periodic_deriv hper).int_mul m₂] at h3

/-- Of three parameters near a nondegenerate cusp of the projection of a component that have the
same image in the plane at a nearby time, two give the same point of the tangle. -/
theorem eventually_triple_of_cusp (hG : IsSmoothFamily G) (h0 : deriv (projCurve G k u₀) t₀ = 0)
    (hnd : Function.Injective (fderiv ℝ (cuspMap (projCurve G k)) (u₀, t₀)))
    (h23 : det2 (iteratedDeriv 2 (projCurve G k u₀) t₀)
      (iteratedDeriv 3 (projCurve G k u₀) t₀) ≠ 0)
    (hτ : Tendsto τ l (𝓝 u₀)) (hσ₁ : Tendsto σ₁ l (𝓝 t₁)) (hσ₂ : Tendsto σ₂ l (𝓝 t₂))
    (hσ₃ : Tendsto σ₃ l (𝓝 t₃)) (h₁ : t₁ + m₁ * familyPeriod k = t₀)
    (h₂ : t₂ + m₂ * familyPeriod k = t₀) (h₃ : t₃ + m₃ * familyPeriod k = t₀) :
    ∀ᶠ x in l, projCurve G k (τ x) (σ₁ x) = projCurve G k (τ x) (σ₂ x) →
      projCurve G k (τ x) (σ₂ x) = projCurve G k (τ x) (σ₃ x) →
      familyCurve G k (τ x) (σ₁ x) = familyCurve G k (τ x) (σ₂ x) ∨
      familyCurve G k (τ x) (σ₂ x) = familyCurve G k (τ x) (σ₃ x) ∨
      familyCurve G k (τ x) (σ₁ x) = familyCurve G k (τ x) (σ₃ x) := by
  obtain ⟨δ, hδ, ε, hε, H⟩ := exists_window_of_cusp hG h0 hnd h23
  have hτ' : ∀ᶠ x in l, |τ x - u₀| < ε := by
    filter_upwards [hτ.eventually (Ioo_mem_nhds (by linarith : u₀ - ε < u₀)
      (by linarith : u₀ < u₀ + ε))] with x hx
    exact abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  filter_upwards [hτ', eventually_add_int_mul_mem_Icc hσ₁ h₁ hδ,
    eventually_add_int_mul_mem_Icc hσ₂ h₂ hδ, eventually_add_int_mul_mem_Icc hσ₃ h₃ hδ]
    with x hx hw₁ hw₂ hw₃ h12 h23
  have hper := periodic_projCurve G k (τ x)
  rcases (H (τ x) hx).2 _ hw₁ _ hw₂ _ hw₃
    (by rw [hper.int_mul m₁, hper.int_mul m₂]; exact h12)
    (by rw [hper.int_mul m₂, hper.int_mul m₃]; exact h23) with h | h | h
  · exact Or.inl (familyCurve_eq_of_add_int_mul_eq G k (τ x) h)
  · exact Or.inr (Or.inl (familyCurve_eq_of_add_int_mul_eq G k (τ x) h))
  · exact Or.inr (Or.inr (familyCurve_eq_of_add_int_mul_eq G k (τ x) h))

/-! ### Near parameter points that give the same point of the tangle -/

/-- In a family with nondegenerate defects, two parameter points near parameter points that give
the same point of the tangle, with the same image in the plane at a nearby time, give the same
point of the tangle, or the projected velocities at them are linearly independent. -/
theorem eventually_pair_of_familyCurve_eq (hG : IsSmoothFamily G)
    (hnd : HasNondegenerateDefects G u₀) {k₁ k₂ : Fin a ⊕ Fin c} (ht₁ : t₁ ∈ familyDomain k₁)
    (ht₂ : t₂ ∈ familyDomain k₂) (hsp : familyCurve G k₁ u₀ t₁ = familyCurve G k₂ u₀ t₂)
    (hτ : Tendsto τ l (𝓝 u₀)) (hσ₁ : Tendsto σ₁ l (𝓝 t₁)) (hσ₂ : Tendsto σ₂ l (𝓝 t₂)) :
    ∀ᶠ x in l, projCurve G k₁ (τ x) (σ₁ x) = projCurve G k₂ (τ x) (σ₂ x) →
      familyCurve G k₁ (τ x) (σ₁ x) = familyCurve G k₂ (τ x) (σ₂ x) ∨
      det2 (deriv (projCurve G k₁ (τ x)) (σ₁ x)) (deriv (projCurve G k₂ (τ x)) (σ₂ x)) ≠ 0 := by
  obtain ⟨rfl, m, hm⟩ := sameParam_of_familyCurve_eq G u₀ ht₁ ht₂ hsp
  have h₁ : t₁ + ((0 : ℤ) : ℝ) * familyPeriod k₁ = t₁ := by simp
  have h₂ : t₂ + (m : ℝ) * familyPeriod k₁ = t₁ := by linarith
  by_cases hv : deriv (projCurve G k₁ u₀) t₁ = 0
  · obtain ⟨hinj, h23⟩ := hnd.cusp k₁ t₁ ht₁ hv
    exact eventually_pair_of_cusp hG hv hinj h23 hτ hσ₁ hσ₂ h₁ h₂
  · exact (eventually_familyCurve_eq_of_deriv_ne_zero hG hv hτ hσ₁ hσ₂ h₁ h₂).mono
      fun x hx heq => Or.inl (hx heq)

/-- In a family with nondegenerate defects, of three parameter points near parameter points over
one point of the plane, the first two of which give the same point of the tangle, with the same
image in the plane at a nearby time, two give the same point of the tangle. -/
theorem eventually_triple_of_familyCurve_eq (hG : IsSmoothFamily G)
    (hnd : HasNondegenerateDefects G u₀) {k₁ k₂ k₃ : Fin a ⊕ Fin c} (ht₁ : t₁ ∈ familyDomain k₁)
    (ht₂ : t₂ ∈ familyDomain k₂) (ht₃ : t₃ ∈ familyDomain k₃)
    (hsp : familyCurve G k₁ u₀ t₁ = familyCurve G k₂ u₀ t₂)
    (hp : projCurve G k₃ u₀ t₃ = projCurve G k₁ u₀ t₁)
    (hτ : Tendsto τ l (𝓝 u₀)) (hσ₁ : Tendsto σ₁ l (𝓝 t₁)) (hσ₂ : Tendsto σ₂ l (𝓝 t₂))
    (hσ₃ : Tendsto σ₃ l (𝓝 t₃)) :
    ∀ᶠ x in l, projCurve G k₁ (τ x) (σ₁ x) = projCurve G k₂ (τ x) (σ₂ x) →
      projCurve G k₂ (τ x) (σ₂ x) = projCurve G k₃ (τ x) (σ₃ x) →
      familyCurve G k₁ (τ x) (σ₁ x) = familyCurve G k₂ (τ x) (σ₂ x) ∨
      familyCurve G k₂ (τ x) (σ₂ x) = familyCurve G k₃ (τ x) (σ₃ x) ∨
      familyCurve G k₁ (τ x) (σ₁ x) = familyCurve G k₃ (τ x) (σ₃ x) := by
  obtain ⟨rfl, m, hm⟩ := sameParam_of_familyCurve_eq G u₀ ht₁ ht₂ hsp
  have h₁ : t₁ + ((0 : ℤ) : ℝ) * familyPeriod k₁ = t₁ := by simp
  have h₂ : t₂ + (m : ℝ) * familyPeriod k₁ = t₁ := by linarith
  by_cases hv : deriv (projCurve G k₁ u₀) t₁ = 0
  · have h3 := hnd.cusp_alone k₁ t₁ k₃ t₃ ht₁ ht₃ hv hp
    obtain ⟨rfl, m', hm'⟩ := sameParam_of_familyCurve_eq G u₀ ht₁ ht₃ h3.symm
    obtain ⟨hinj, h23⟩ := hnd.cusp k₁ t₁ ht₁ hv
    exact eventually_triple_of_cusp hG hv hinj h23 hτ hσ₁ hσ₂ hσ₃ h₁ h₂ (by linarith)
  · exact (eventually_familyCurve_eq_of_deriv_ne_zero hG hv hτ hσ₁ hσ₂ h₁ h₂).mono
      fun x hx heq _ => Or.inl (hx heq)

/-! ### The three kinds of defects occur at finitely many parameter points -/

/-- A parameter in the unit interval lies in the parameter set of every component. -/
theorem mem_familyDomain_of_mem_Icc (k : Fin a ⊕ Fin c) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t ∈ familyDomain k := by
  cases k with
  | inl i => exact ht
  | inr j => exact mem_univ t

/-- In a family all of whose defects are nondegenerate, the projection of a component has a cusp
at finitely many pairs of a time and a parameter in the unit interval. -/
theorem finite_setOf_cusp (hG : IsSmoothFamily G)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, HasNondegenerateDefects G u) (k : Fin a ⊕ Fin c) :
    {z : ℝ × ℝ | z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      deriv (projCurve G k z.1) z.2 = 0}.Finite := by
  refine finite_of_forall_eventually_notMem (isCompact_Icc.prod isCompact_Icc)
    (fun z hz => hz.1) fun z hz => ?_
  have hsm : ContDiff ℝ ∞ (cuspMap (projCurve G k)) :=
    contDiff_cuspMap (hG.contDiff_projCurve k)
  have key := eventually_ne_zero_of_injective_fderiv (f := cuspMap (projCurve G k)) (z := z)
    ((hsm.differentiable (by simp)) z)
    fun h0 => ((h z.1 hz.1).cusp k z.2 (mem_familyDomain_of_mem_Icc k hz.2) h0).1
  filter_upwards [key] with z' hz' hmem
  exact hz' hmem.2

/-- In a family all of whose defects are nondegenerate, the projections of two components are
tangent, at two different points of the tangle, at finitely many triples of a time and two
parameters in the unit interval. -/
theorem finite_setOf_tangency (hG : IsSmoothFamily G)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, HasNondegenerateDefects G u) (k₁ k₂ : Fin a ⊕ Fin c) :
    {z : ℝ × ℝ × ℝ | z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      familyCurve G k₁ z.1 z.2.1 ≠ familyCurve G k₂ z.1 z.2.2 ∧
      projCurve G k₁ z.1 z.2.1 = projCurve G k₂ z.1 z.2.2 ∧
      det2 (deriv (projCurve G k₁ z.1) z.2.1) (deriv (projCurve G k₂ z.1) z.2.2) = 0}.Finite := by
  refine finite_of_forall_eventually_notMem
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) (fun z hz => hz.1) fun z hz => ?_
  obtain ⟨hu, ht₁, ht₂⟩ := hz
  have hd₁ := mem_familyDomain_of_mem_Icc k₁ ht₁
  have hd₂ := mem_familyDomain_of_mem_Icc k₂ ht₂
  by_cases hsp : familyCurve G k₁ z.1 z.2.1 = familyCurve G k₂ z.1 z.2.2
  · have key := eventually_pair_of_familyCurve_eq hG (h z.1 hu) hd₁ hd₂ hsp
      (l := 𝓝 z) (τ := fun z => z.1) (σ₁ := fun z => z.2.1) (σ₂ := fun z => z.2.2)
      (continuous_fst.tendsto z) ((continuous_fst.comp continuous_snd).tendsto z)
      ((continuous_snd.comp continuous_snd).tendsto z)
    refine (key.mono fun z' hz' hmem => ?_).filter_mono nhdsWithin_le_nhds
    rcases hz' hmem.2.2.1 with h1 | h1
    · exact hmem.2.1 h1
    · exact h1 hmem.2.2.2
  · have hsm : ContDiff ℝ ∞ (tangencyMap det2L (projCurve G k₁) (projCurve G k₂)) :=
      contDiff_tangencyMap (hG.contDiff_projCurve k₁) (hG.contDiff_projCurve k₂)
    have key := eventually_ne_zero_of_injective_fderiv
      (f := tangencyMap det2L (projCurve G k₁) (projCurve G k₂)) (z := z)
      ((hsm.differentiable (by simp)) z) fun h0 => by
        have h0' : projCurve G k₁ z.1 z.2.1 = projCurve G k₂ z.1 z.2.2 ∧
            det2 (deriv (projCurve G k₁ z.1) z.2.1) (deriv (projCurve G k₂ z.1) z.2.2) = 0 := by
          simpa [tangencyMap, Prod.mk_eq_zero, sub_eq_zero] using h0
        exact (h z.1 hu).tangency k₁ z.2.1 k₂ z.2.2 hd₁ hd₂ hsp h0'.1 h0'.2
    filter_upwards [key] with z' hz' hmem
    apply hz'
    simp only [tangencyMap, Prod.mk_eq_zero, sub_eq_zero, det2L_apply]
    exact ⟨hmem.2.2.1, hmem.2.2.2⟩

/-- In a family all of whose defects are nondegenerate, three different points of the tangle on
three components lie over one point of the plane at finitely many quadruples of a time and three
parameters in the unit interval. -/
theorem finite_setOf_triple (hG : IsSmoothFamily G)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, HasNondegenerateDefects G u) (k₁ k₂ k₃ : Fin a ⊕ Fin c) :
    {z : ℝ × ℝ × ℝ × ℝ |
      z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      familyCurve G k₁ z.1 z.2.1 ≠ familyCurve G k₂ z.1 z.2.2.1 ∧
      familyCurve G k₂ z.1 z.2.2.1 ≠ familyCurve G k₃ z.1 z.2.2.2 ∧
      familyCurve G k₁ z.1 z.2.1 ≠ familyCurve G k₃ z.1 z.2.2.2 ∧
      projCurve G k₁ z.1 z.2.1 = projCurve G k₂ z.1 z.2.2.1 ∧
      projCurve G k₁ z.1 z.2.1 = projCurve G k₃ z.1 z.2.2.2}.Finite := by
  refine finite_of_forall_eventually_notMem
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
    (fun z hz => hz.1) fun z hz => ?_
  obtain ⟨hu, ht₁, ht₂, ht₃⟩ := hz
  have hd₁ := mem_familyDomain_of_mem_Icc k₁ ht₁
  have hd₂ := mem_familyDomain_of_mem_Icc k₂ ht₂
  have hd₃ := mem_familyDomain_of_mem_Icc k₃ ht₃
  have hτ : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => z.1) (𝓝 z) (𝓝 z.1) := continuous_fst.tendsto z
  have hσ₁ : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => z.2.1) (𝓝 z) (𝓝 z.2.1) :=
    (continuous_fst.comp continuous_snd).tendsto z
  have hσ₂ : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.1) (𝓝 z) (𝓝 z.2.2.1) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto z
  have hσ₃ : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.2) (𝓝 z) (𝓝 z.2.2.2) :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto z
  by_cases hdeg : (projCurve G k₁ z.1 z.2.1 = projCurve G k₂ z.1 z.2.2.1 ∧
        projCurve G k₁ z.1 z.2.1 = projCurve G k₃ z.1 z.2.2.2) ∧
      (familyCurve G k₁ z.1 z.2.1 = familyCurve G k₂ z.1 z.2.2.1 ∨
        familyCurve G k₂ z.1 z.2.2.1 = familyCurve G k₃ z.1 z.2.2.2 ∨
        familyCurve G k₁ z.1 z.2.1 = familyCurve G k₃ z.1 z.2.2.2)
  · obtain ⟨⟨hp₂, hp₃⟩, hsp | hsp | hsp⟩ := hdeg
    · have key := eventually_triple_of_familyCurve_eq hG (h z.1 hu) hd₁ hd₂ hd₃ hsp hp₃.symm
        hτ hσ₁ hσ₂ hσ₃
      refine (key.mono fun z' hz' hmem => ?_).filter_mono nhdsWithin_le_nhds
      obtain ⟨-, n₁₂, n₂₃, n₁₃, e₁₂, e₁₃⟩ := hmem
      rcases hz' e₁₂ (e₁₂.symm.trans e₁₃) with h1 | h1 | h1
      · exact n₁₂ h1
      · exact n₂₃ h1
      · exact n₁₃ h1
    · have key := eventually_triple_of_familyCurve_eq hG (h z.1 hu) hd₂ hd₃ hd₁ hsp hp₂
        hτ hσ₂ hσ₃ hσ₁
      refine (key.mono fun z' hz' hmem => ?_).filter_mono nhdsWithin_le_nhds
      obtain ⟨-, n₁₂, n₂₃, n₁₃, e₁₂, e₁₃⟩ := hmem
      rcases hz' (e₁₂.symm.trans e₁₃) e₁₃.symm with h1 | h1 | h1
      · exact n₂₃ h1
      · exact n₁₃ h1.symm
      · exact n₁₂ h1.symm
    · have key := eventually_triple_of_familyCurve_eq hG (h z.1 hu) hd₁ hd₃ hd₂ hsp hp₂.symm
        hτ hσ₁ hσ₃ hσ₂
      refine (key.mono fun z' hz' hmem => ?_).filter_mono nhdsWithin_le_nhds
      obtain ⟨-, n₁₂, n₂₃, n₁₃, e₁₂, e₁₃⟩ := hmem
      rcases hz' e₁₃ (e₁₃.symm.trans e₁₂) with h1 | h1 | h1
      · exact n₁₃ h1
      · exact n₂₃ h1.symm
      · exact n₁₂ h1
  · have hsm : ContDiff ℝ ∞ (tripleMap (projCurve G k₁) (projCurve G k₂) (projCurve G k₃)) :=
      contDiff_tripleMap (hG.contDiff_projCurve k₁) (hG.contDiff_projCurve k₂)
        (hG.contDiff_projCurve k₃)
    have key := eventually_ne_zero_of_injective_fderiv
      (f := tripleMap (projCurve G k₁) (projCurve G k₂) (projCurve G k₃)) (z := z)
      ((hsm.differentiable (by simp)) z) fun h0 => by
        have h0' : projCurve G k₁ z.1 z.2.1 = projCurve G k₂ z.1 z.2.2.1 ∧
            projCurve G k₁ z.1 z.2.1 = projCurve G k₃ z.1 z.2.2.2 := by
          simpa [tripleMap, Prod.mk_eq_zero, sub_eq_zero] using h0
        have hne := not_or.1 (not_and.1 hdeg h0')
        have hne' := not_or.1 hne.2
        refine ((h z.1 hu).triple ![k₁, k₂, k₃] ![z.2.1, z.2.2.1, z.2.2.2] ?_ ?_ ?_).1
        · intro l
          fin_cases l
          · exact hd₁
          · exact hd₂
          · exact hd₃
        · intro l l' hll
          fin_cases l <;> fin_cases l'
          · exact absurd rfl hll
          · exact hne.1
          · exact hne'.2
          · exact Ne.symm hne.1
          · exact absurd rfl hll
          · exact hne'.1
          · exact Ne.symm hne'.2
          · exact Ne.symm hne'.1
          · exact absurd rfl hll
        · intro l
          fin_cases l
          · rfl
          · exact h0'.1.symm
          · exact h0'.2.symm
    filter_upwards [key] with z' hz' hmem
    apply hz'
    simp only [tripleMap, Prod.mk_eq_zero, sub_eq_zero]
    exact ⟨hmem.2.2.2.2.1, hmem.2.2.2.2.2⟩

/-! ### The non-generic times -/

/-- **The non-generic times are finite in number.**  If all defects of the projections of the
members of a smooth family of tangles over the unit interval of times are nondegenerate, then
the projection is generic at all but finitely many times of the interval. -/
theorem finite_setOf_not_hasGenericProjection (hG : IsSmoothFamily G)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, HasNondegenerateDefects G u) :
    {u | u ∈ Icc (0 : ℝ) 1 ∧ ¬ (G u).HasGenericProjection}.Finite := by
  have h1 := fun k => (finite_setOf_cusp hG h k).image Prod.fst
  have h2 := fun k₁ k₂ => (finite_setOf_tangency hG h k₁ k₂).image Prod.fst
  have h3 := fun k₁ k₂ k₃ => (finite_setOf_triple hG h k₁ k₂ k₃).image Prod.fst
  refine (((finite_iUnion h1).union (finite_iUnion fun k₁ => finite_iUnion (h2 k₁))).union
    (finite_iUnion fun k₁ => finite_iUnion fun k₂ => finite_iUnion (h3 k₁ k₂))).subset ?_
  rintro u ⟨hu, hng⟩
  obtain ⟨x, hx⟩ := exists_isDefectOver_of_not_hasGenericProjection G hng
  rcases hx with ⟨k, t, ht, -, h0⟩ | ⟨k₁, t₁, k₂, t₂, ht₁, ht₂, hne, hx₁, hx₂, hdet⟩ |
    ⟨k, t, hmem, hne, hx⟩
  · obtain ⟨m, hm⟩ := exists_sub_int_mul_mem_Icc ht
    refine Or.inl (Or.inl (mem_iUnion.2 ⟨k, (u, t - m * familyPeriod k), ⟨⟨hu, hm⟩, ?_⟩, rfl⟩))
    dsimp only
    rw [(periodic_deriv (periodic_projCurve G k u)).sub_int_mul_eq m]
    exact h0
  · obtain ⟨m₁, hm₁⟩ := exists_sub_int_mul_mem_Icc ht₁
    obtain ⟨m₂, hm₂⟩ := exists_sub_int_mul_mem_Icc ht₂
    have hf₁ := periodic_familyCurve G k₁ u
    have hf₂ := periodic_familyCurve G k₂ u
    have hp₁ := periodic_projCurve G k₁ u
    have hp₂ := periodic_projCurve G k₂ u
    refine Or.inl (Or.inr (mem_iUnion.2 ⟨k₁, mem_iUnion.2 ⟨k₂,
      (u, t₁ - m₁ * familyPeriod k₁, t₂ - m₂ * familyPeriod k₂),
      ⟨⟨hu, hm₁, hm₂⟩, ?_, ?_, ?_⟩, rfl⟩⟩))
    · dsimp only
      rw [hf₁.sub_int_mul_eq m₁, hf₂.sub_int_mul_eq m₂]
      exact hne
    · dsimp only
      rw [hp₁.sub_int_mul_eq m₁, hp₂.sub_int_mul_eq m₂]
      exact hx₁.trans hx₂.symm
    · dsimp only
      rw [(periodic_deriv hp₁).sub_int_mul_eq m₁, (periodic_deriv hp₂).sub_int_mul_eq m₂]
      exact hdet
  · choose m hm using fun l => exists_sub_int_mul_mem_Icc (hmem l)
    have hf := fun l => periodic_familyCurve G (k l) u
    have hp := fun l => periodic_projCurve G (k l) u
    refine Or.inr (mem_iUnion.2 ⟨k 0, mem_iUnion.2 ⟨k 1, mem_iUnion.2 ⟨k 2,
      (u, t 0 - m 0 * familyPeriod (k 0), t 1 - m 1 * familyPeriod (k 1),
        t 2 - m 2 * familyPeriod (k 2)),
      ⟨⟨hu, hm 0, hm 1, hm 2⟩, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩⟩⟩)
    · dsimp only
      rw [(hf 0).sub_int_mul_eq (m 0), (hf 1).sub_int_mul_eq (m 1)]
      exact hne 0 1 (by decide)
    · dsimp only
      rw [(hf 1).sub_int_mul_eq (m 1), (hf 2).sub_int_mul_eq (m 2)]
      exact hne 1 2 (by decide)
    · dsimp only
      rw [(hf 0).sub_int_mul_eq (m 0), (hf 2).sub_int_mul_eq (m 2)]
      exact hne 0 2 (by decide)
    · dsimp only
      rw [(hp 0).sub_int_mul_eq (m 0), (hp 1).sub_int_mul_eq (m 1)]
      exact (hx 0).trans (hx 1).symm
    · dsimp only
      rw [(hp 0).sub_int_mul_eq (m 0), (hp 2).sub_int_mul_eq (m 2)]
      exact (hx 0).trans (hx 2).symm

end TangleB
