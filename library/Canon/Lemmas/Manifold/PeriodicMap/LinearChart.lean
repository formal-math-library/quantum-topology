/-
Linear charts at the fixed points of a smooth map of finite order.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smooth maps of finite order are linear near their fixed points

Let `h` be a smooth map of a manifold without boundary with `h^[n] = id` and let `x` be a fixed
point of `h`.  Averaging a chart at `x` over the iterates gives a smooth chart `ψ` at `x`, with a
domain invariant under `h`, in which `h` is its differential at `x`: this is the linearisation of
Bochner for a finite cyclic group.  So on a connected manifold such a map is the identity as soon
as its differential at one fixed point is.

## Main results

* `Manifold.PeriodicMap.mfderiv_iterate_of_fixed`: the differentials of the iterates at a fixed
  point.
* `Manifold.PeriodicMap.exists_linear_chart`: the chart.
* `Manifold.PeriodicMap.eq_id_of_mfderiv_eq_id`: the identity principle.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.PeriodicMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {h : M → M} {n : ℕ} {x : M}

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The differential of an iterate at a fixed point is the power of the differential. -/
theorem mfderiv_iterate_of_fixed (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ h) (hx : h x = x)
    {A : E →L[ℝ] E} (hA : ∀ v, A v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h x v) (i : ℕ) :
    ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (h^[i]) x v = (A ^ i) v := by
  induction i with
  | zero => intro v; rw [iterate_zero, mfderiv_id]; rfl
  | succ i ih =>
    intro v
    have hit : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (h^[i]) := by
      clear ih
      induction i with
      | zero => exact contMDiff_id
      | succ i ih => rw [iterate_succ']; exact hh.comp ih
    have hfix : h^[i] x = x := iterate_fixed hx i
    rw [iterate_succ', mfderiv_comp x ((hh _).mdifferentiableAt (by simp))
      ((hit x).mdifferentiableAt (by simp)), pow_succ', hfix]
    show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (h^[i]) x v) = A ((A ^ i) v)
    rw [ih, hA]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- At a fixed point of a map of order `n` the differential has order dividing `n`. -/
theorem mfderiv_pow_eq_one (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ h) (hper : h^[n] = id)
    (hx : h x = x) {A : E →L[ℝ] E} (hA : ∀ v, A v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h x v) :
    A ^ n = 1 := by
  ext v
  have := mfderiv_iterate_of_fixed hh hx hA n v
  rw [hper, mfderiv_id] at this
  exact this.symm

/-- **Bochner's linearisation.**  Near a fixed point a smooth map of finite order is its
differential in a smooth chart. -/
theorem exists_linear_chart [FiniteDimensional ℝ E] (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ h)
    (hn : n ≠ 0) (hper : h^[n] = id) (hx : h x = x) :
    ∃ (ψ : OpenPartialHomeomorph M E) (A : E →L[ℝ] E),
      (∀ v, A v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h x v) ∧ A ^ n = 1 ∧ x ∈ ψ.source ∧ ψ x = 0 ∧
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ ψ.source ∧
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ.symm ψ.target ∧
        MapsTo h ψ.source ψ.source ∧ ∀ y ∈ ψ.source, ψ (h y) = A (ψ y) := by
  let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h x
  have hA : ∀ v, A v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h x v := fun v => rfl
  have hAn : A ^ n = 1 := mfderiv_pow_eq_one hh hper hx hA
  have hit : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (h^[i]) := by
    intro i
    induction i with
    | zero => exact contMDiff_id
    | succ i ih => rw [iterate_succ']; exact hh.comp ih
  set φ := chartAt E x with hφ
  set a : E := φ x with ha
  -- the averaged chart
  set f : M → E := fun y => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (A ^ (n - i)) (φ (h^[i] y) - a)
    with hf
  set U : Set M := ⋂ i ∈ Finset.range n, h^[i] ⁻¹' φ.source with hU
  have hUo : IsOpen U := isOpen_biInter_finset fun i _ => φ.open_source.preimage (hit i).continuous
  have hxU : x ∈ U := mem_iInter₂.2 fun i _ => by
    rw [mem_preimage, iterate_fixed hx i]; exact mem_chart_source E x
  have hmem : ∀ y ∈ U, ∀ i ≤ n, h^[i] y ∈ φ.source := by
    intro y hy i hi
    rcases hi.lt_or_eq with hi | rfl
    · exact mem_iInter₂.1 hy i (Finset.mem_range.2 hi)
    · rw [hper]
      exact mem_iInter₂.1 hy 0 (Finset.mem_range.2 (Nat.pos_of_ne_zero hn))
  have hterm : ∀ i, i < n → ∀ y ∈ U, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (fun y => (A ^ (n - i)) (φ (h^[i] y) - a)) y := by
    intro i hi y hy
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ (h^[i] y) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) (hmem y hy i hi.le)
    exact ((show ContDiff ℝ ∞ fun u => (A ^ (n - i)) (u - a) by fun_prop).contMDiff.contMDiffAt).comp
      y (h1.comp y (hit i y))
  have hfs : ∀ y ∈ U, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f y := fun y hy =>
    ((show ContDiff ℝ ∞ fun u : E => (n : ℝ)⁻¹ • u by fun_prop).contMDiff.contMDiffAt).comp y
      (contMDiffAt_finsetSum fun i hi => hterm i (Finset.mem_range.1 hi) y hy)
  -- its differential at the fixed point is the identity
  have hφd : ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x v = v := by
    intro v
    have h1 : ⇑φ = ⇑(extChartAt 𝓘(ℝ, E) x) := by simp [hφ]
    rw [h1, mfderiv_extChartAt_self]
    rfl
  have hfd : ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v = v := by
    intro v
    have hterm' : ∀ i ∈ Finset.range n, HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E)
        (fun y => (A ^ (n - i)) (φ (h^[i] y) - a)) x (1 : E →L[ℝ] E) := by
      intro i hi
      have hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => φ (h^[i] y)) x :=
        ((contMDiffAt_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas x)
          (hmem x hxU i (Finset.mem_range.1 hi).le)).comp x (hit i x)).mdifferentiableAt (by simp)
      have hlin : HasFDerivAt (fun u => (A ^ (n - i)) (u - a)) (A ^ (n - i)) (φ (h^[i] x)) := by
        have h := ((A ^ (n - i)).hasFDerivAt).comp (φ (h^[i] x))
          ((hasFDerivAt_id (φ (h^[i] x))).sub_const a)
        rwa [ContinuousLinearMap.comp_id] at h
      refine (hlin.hasMFDerivAt.comp x hg.hasMFDerivAt).congr_mfderiv ?_
      refine ContinuousLinearMap.ext fun w => ?_
      have h4 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => φ (h^[i] y)) x w = (A ^ i) w := by
        have hφi : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (h^[i] x) :=
          mdifferentiableAt_atlas (chart_mem_atlas E x) (hmem x hxU i (Finset.mem_range.1 hi).le)
        rw [show (fun y => φ (h^[i] y)) = φ ∘ h^[i] from rfl,
          mfderiv_comp x hφi ((hit i x).mdifferentiableAt (by simp)), iterate_fixed hx i]
        exact (hφd _).trans (mfderiv_iterate_of_fixed hh hx hA i w)
      show (A ^ (n - i)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => φ (h^[i] y)) x w) = w
      rw [h4]
      show (A ^ (n - i) * A ^ i) w = w
      rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.1 hi).le, hAn]
      rfl
    have hsum := (HasMFDerivAt.sum hterm').const_smul ((n : ℝ)⁻¹)
    have : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x = (n : ℝ)⁻¹ • ∑ _i ∈ Finset.range n, (1 : E →L[ℝ] E) := by
      refine (HasMFDerivAt.congr_of_eventuallyEq hsum ?_).mfderiv
      exact Eventually.of_forall fun y => by simp [hf, Finset.sum_apply]
    rw [this]
    show ((n : ℝ)⁻¹ • ∑ _i ∈ Finset.range n, (1 : E →L[ℝ] E)) v = v
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast hn), one_smul]
    rfl
  have hbij : Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x) := by
    rw [show ⇑(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x) = id from funext hfd]
    exact bijective_id
  obtain ⟨Φ, hxΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (I := 𝓘(ℝ, E))
    (J := 𝓘(ℝ, E)) (n := ∞) (by simp) BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hUo.mem_nhds hxU) hfs) hbij
  -- the invariant domain
  set V : Set M := ⋂ i ∈ Finset.range n, h^[i] ⁻¹' (Φ.source ∩ U) with hV
  have hVo : IsOpen V :=
    isOpen_biInter_finset fun i _ => (Φ.open_source.inter hUo).preimage (hit i).continuous
  have hxV : x ∈ V := mem_iInter₂.2 fun i _ => by
    rw [mem_preimage, iterate_fixed hx i]; exact ⟨hxΦ, hxU⟩
  have hinv : MapsTo h V V := by
    intro y hy
    refine mem_iInter₂.2 fun i hi => ?_
    rw [mem_preimage, ← iterate_succ_apply]
    rcases (Nat.succ_le_of_lt (Finset.mem_range.1 hi)).lt_or_eq with hi' | hi'
    · exact mem_iInter₂.1 hy (i + 1) (Finset.mem_range.2 hi')
    · rw [hi', hper]
      exact mem_iInter₂.1 hy 0 (Finset.mem_range.2 (Nat.pos_of_ne_zero hn))
  have hsub : V ⊆ Φ.source ∩ U := fun y hy =>
    mem_iInter₂.1 hy 0 (Finset.mem_range.2 (Nat.pos_of_ne_zero hn))
  have heq : ∀ y ∈ V, Φ y = f y := fun y hy => (hΦ (hsub hy).1).symm
  refine ⟨(Φ.toOpenPartialHomeomorph).restrOpen V hVo, A, hA, hAn, ⟨hxΦ, hxV⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show Φ x = 0
    rw [heq x hxV]
    simp [hf, iterate_fixed hx, ha]
  · exact Φ.contMDiffOn_toFun.mono inter_subset_left
  · exact Φ.contMDiffOn_invFun.mono inter_subset_left
  · exact fun y hy => ⟨(hsub (hinv hy.2)).1, hinv hy.2⟩
  · intro y hy
    show Φ (h y) = A (Φ y)
    rw [heq _ (hinv hy.2), heq _ hy.2]
    simp only [hf, map_smul, map_sum, ← iterate_succ_apply]
    congr 1
    have hstep : ∀ i ∈ Finset.range n, A ((A ^ (n - i)) (φ (h^[i] y) - a)) =
        (A ^ (n + 1 - i)) (φ (h^[i] y) - a) := fun i hi => by
      rw [Nat.sub_add_comm (Finset.mem_range.1 hi).le, pow_succ']
      rfl
    rw [Finset.sum_congr rfl hstep]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun i => (A ^ (m.succ + 1 - i)) (φ (h^[i] y) - a))]
    have e1 : ∀ i, A ^ (m.succ + 1 - (i + 1)) = A ^ (m.succ - i) := fun i => by congr 1; omega
    simp only [e1]
    congr 1
    rw [show m.succ - m = 1 by omega, hper, pow_one, Nat.sub_zero, pow_succ', hAn]
    rfl

/-- **The identity principle.**  A smooth map of finite order of a connected manifold whose
differential at a fixed point is the identity is the identity. -/
theorem eq_id_of_mfderiv_eq_id [FiniteDimensional ℝ E] [T2Space M] [PreconnectedSpace M]
    (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ h) (hn : n ≠ 0) (hper : h^[n] = id) (hx : h x = x)
    (hd : ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h x v = v) : h = id := by
  set S : Set M := interior {y | h y = y} with hS
  have hlin : ∀ {z} (hz : h z = z), (∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h z v = v) → z ∈ S := by
    intro z hz hd
    obtain ⟨ψ, A, hA, -, hzψ, -, -, -, hmaps, heq⟩ := exists_linear_chart hh hn hper hz
    refine mem_interior.2 ⟨ψ.source, fun y hy => ψ.injOn (hmaps hy) hy ?_, ψ.open_source, hzψ⟩
    rw [heq y hy, hA]
    exact hd _
  have hclosed : IsClosed S := by
    refine isClosed_of_closure_subset fun z hz => ?_
    have hz' : h z = z := closure_minimal interior_subset (isClosed_eq hh.continuous continuous_id) hz
    obtain ⟨ψ, A, hA, -, hzψ, -, -, -, hmaps, heq⟩ := exists_linear_chart hh hn hper hz'
    obtain ⟨y, hyψ, hyS⟩ := mem_closure_iff.1 hz ψ.source ψ.open_source hzψ
    refine hlin hz' fun v => ?_
    -- the linear map is the identity on a non-empty open set
    have hO : ψ '' (ψ.source ∩ S) ∈ 𝓝 (ψ y) :=
      (ψ.isOpen_image_of_subset_source (ψ.open_source.inter isOpen_interior)
        inter_subset_left).mem_nhds (mem_image_of_mem ψ ⟨hyψ, hyS⟩)
    have hfix : ∀ w ∈ ψ '' (ψ.source ∩ S), A w = w := by
      rintro _ ⟨u, ⟨hu, huS⟩, rfl⟩
      have hu' : h u = u := (interior_subset huS : u ∈ {y | h y = y})
      rw [← heq u hu, hu']
    obtain ⟨v', hv'⟩ : ∃ v' : E, v' = v := ⟨v, rfl⟩
    subst hv'
    have htend : Tendsto (fun t : ℝ => ψ y + t • v') (𝓝 0) (𝓝 (ψ y)) := by
      have : Continuous fun t : ℝ => ψ y + t • v' := by fun_prop
      simpa using this.tendsto 0
    have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ψ y + t • v' ∈ ψ '' (ψ.source ∩ S) :=
      eventually_nhdsWithin_of_eventually_nhds (htend.eventually hO)
    obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
    have h1 := hfix _ ht
    rw [map_add, map_smul, hfix _ (mem_of_mem_nhds hO), add_right_inj] at h1
    rw [← hA]
    exact smul_right_injective E (ht0 : t ≠ 0) h1
  have huniv : S = univ :=
    IsClopen.eq_univ ⟨hclosed, isOpen_interior⟩ ⟨x, hlin hx hd⟩
  funext y
  exact (interior_subset (huniv ▸ mem_univ y : y ∈ S) : y ∈ {y | h y = y})

end Manifold.PeriodicMap
