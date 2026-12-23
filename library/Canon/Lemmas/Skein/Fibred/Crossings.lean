/-
Regular shadows of core systems under a fibred map have finitely many crossings.
-/
import Canon.Lemmas.Skein.Fibred.Basic
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Crossings of regular shadows

For a fibred map `p : M → F` and a system of cores in `M` with regular shadows, the shadows cross
in finitely many points of `F`.

A fibre chart is a local diffeomorphism, so near each interior point over the domain of its base
chart it has a smooth inverse; in particular a fibred map is continuous at the interior points,
and the shadow of a smooth curve read in the base chart is a smooth plane curve.  Two plane
curves with independent velocities at a common point do not meet again nearby, and a plane curve
with nonzero velocity is locally injective.  Hence every pair of parameters has a neighbourhood
without another pair of different parameter points with the same shadow, and the compactness of
the square of parameters gives the finiteness.

## Main results

* `Skein.Fibred.IsFibreChart.isLocalDiffeomorph`: a fibre chart is a local diffeomorphism.
* `Skein.Fibred.IsFibred.continuousAt`: a fibred map is continuous at the interior points.
* `Skein.Fibred.IsFibreChart.contDiffAt_comp`: shadows of smooth curves are smooth in the base
  chart.
* `Skein.Fibred.IsRegularOver.finite_crossingSet`: regular shadows have finitely many crossings.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-! ### Fibre charts are local diffeomorphisms -/

/-- The vertical projection of `ℝ³` to the plane is smooth. -/
theorem contDiff_vertical : ContDiff ℝ ∞
    fun q : EuclideanSpace ℝ (Fin 3) => (!₂[q 0, q 1] : EuclideanSpace ℝ (Fin 2)) := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · simpa using contDiff_euclidean.1 contDiff_id (0 : Fin 3)
  · simpa using contDiff_euclidean.1 contDiff_id (1 : Fin 3)

/-- A fibre chart is a local diffeomorphism. -/
theorem IsFibreChart.isLocalDiffeomorph {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsFibreChart o p e ψ) : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ := by
  obtain ⟨B, -, -⟩ := h.preserves 0
  have B' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] E := B
  have : FiniteDimensional ℝ E := B'.finiteDimensional
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro x
  obtain ⟨A, hA, -⟩ := h.preserves x
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ x) := by
    have : ⇑(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ x) = ⇑A := funext fun v => (hA v).symm
    rw [this]
    exact A.bijective
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => h.contMDiff.contMDiffAt)
    hbij

/-- Near an interior point of `M` over the domain of the base chart, a fibre chart has a smooth
inverse. -/
theorem IsFibreChart.exists_contMDiffOn_inverse {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsFibreChart o p e ψ) {x : M} (hx : I.IsInteriorPoint x) (hpx : p x ∈ e.source) :
    ∃ (V : Set M) (g : M → EuclideanSpace ℝ (Fin 3)), IsOpen V ∧ x ∈ V ∧
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ g V ∧ ∀ y ∈ V, ψ (g y) = y := by
  obtain ⟨q, rfl⟩ := h.mem_range x hx hpx
  obtain ⟨Φ, hq, hΦ⟩ := h.isLocalDiffeomorph q
  refine ⟨Φ.target, Φ.symm, Φ.open_target, ?_, Φ.contMDiffOn_invFun, fun y hy => ?_⟩
  · rw [hΦ hq]
    exact Φ.map_source hq
  · exact (hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)

/-- A fibred map is continuous at the interior points. -/
theorem IsFibred.continuousAt {o : Manifold.Orientation I M} {p : M → F} (hp : IsFibred o p)
    {x : M} (hx : I.IsInteriorPoint x) : ContinuousAt p x := by
  obtain ⟨e, ψ, h, hpx⟩ := hp x hx
  obtain ⟨V, g, hV, hxV, hg, hinv⟩ := h.exists_contMDiffOn_inverse hx hpx
  have h1 : ContinuousAt g x := hg.continuousOn.continuousAt (hV.mem_nhds hxV)
  have h2 : ContinuousAt (fun y => e.symm !₂[g y 0, g y 1]) x :=
    ContinuousAt.comp (g := e.symm)
      (f := fun y => (!₂[g y 0, g y 1] : EuclideanSpace ℝ (Fin 2)))
      (e.continuousAt_symm (by rw [h.target_eq]; trivial))
      (contDiff_vertical.continuous.continuousAt.comp h1)
  refine h2.congr ?_
  filter_upwards [hV.mem_nhds hxV] with y hy
  rw [← h.proj, hinv y hy]

/-- The shadow of a smooth curve in the interior of `M`, read in the base chart of a fibre chart,
is smooth at the parameters where it lies in the domain of the chart. -/
theorem IsFibreChart.contDiffAt_comp {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsFibreChart o p e ψ) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {s : ℝ}
    (hi : I.IsInteriorPoint (γ s)) (hs : p (γ s) ∈ e.source) :
    ContDiffAt ℝ ∞ (fun s => e (p (γ s))) s := by
  obtain ⟨V, g, hV, hxV, hg, hinv⟩ := h.exists_contMDiffOn_inverse hi hs
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (g ∘ γ) s :=
    (hg.contMDiffAt (hV.mem_nhds hxV)).comp s hγ.contMDiffAt
  have h2 : ContDiffAt ℝ ∞ (g ∘ γ) s := contMDiffAt_iff_contDiffAt.1 h1
  have h3 : ContDiffAt ℝ ∞
      (fun s => (!₂[g (γ s) 0, g (γ s) 1] : EuclideanSpace ℝ (Fin 2))) s :=
    contDiff_vertical.contDiffAt.comp s h2
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds hxV)] with t ht
  have h4 : p (γ t) = e.symm !₂[g (γ t) 0, g (γ t) 1] := by rw [← h.proj, hinv _ ht]
  rw [h4]
  exact e.right_inv (by rw [h.target_eq]; trivial)

/-! ### Plane curves near a common point -/

/-- Two curves which are differentiable at the parameters `s₁` and `s₂`, with linearly independent
velocities there, do not meet at any pair of parameters near `(s₁, s₂)` other than `(s₁, s₂)`
itself. -/
theorem eventually_eq_of_linearIndependent_deriv {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {γ₁ γ₂ : ℝ → W} {s₁ s₂ : ℝ} {v₁ v₂ : W} (h₁ : HasDerivAt γ₁ v₁ s₁)
    (h₂ : HasDerivAt γ₂ v₂ s₂) (hv : LinearIndependent ℝ ![v₁, v₂]) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (s₁, s₂), γ₁ w.1 = γ₂ w.2 → w = (s₁, s₂) := by
  set L : ℝ × ℝ →L[ℝ] W := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v₁ -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v₂ with hL
  have hG : HasFDerivAt (fun w : ℝ × ℝ => γ₁ w.1 - γ₂ w.2) L (s₁, s₂) := by
    have e₁ : HasFDerivAt (fun w : ℝ × ℝ => γ₁ w.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v₁) (s₁, s₂) := by
      have := HasFDerivAt.comp (s₁, s₂) h₁.hasFDerivAt
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      exact this.congr_fderiv (ContinuousLinearMap.ext fun w => by simp)
    have e₂ : HasFDerivAt (fun w : ℝ × ℝ => γ₂ w.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v₂) (s₁, s₂) := by
      have := HasFDerivAt.comp (s₁, s₂) h₂.hasFDerivAt
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      exact this.congr_fderiv (ContinuousLinearMap.ext fun w => by simp)
    exact e₁.sub e₂
  have hker : LinearMap.ker (L : ℝ × ℝ →ₗ[ℝ] W) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨a, b⟩ hab
    have hab' : a • v₁ + (-b) • v₂ = 0 := by
      have : L (a, b) = 0 := hab
      simpa [hL, sub_eq_add_neg] using this
    obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 hv a (-b) hab'
    simp [ha, neg_eq_zero.1 hb]
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith (L : ℝ × ℝ →ₗ[ℝ] W) hker
  have hne := hG.eventually_ne (c := (0 : W)) ⟨K, hK⟩
  rw [eventually_nhdsWithin_iff] at hne
  filter_upwards [hne] with w hw hww
  by_contra hcon
  exact hw hcon (sub_eq_zero.2 hww)

/-- A curve with a nonzero strict derivative at a point is injective near that point. -/
theorem eventually_eq_of_hasStrictDerivAt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {γ : ℝ → W} {s : ℝ} {v : W} (h : HasStrictDerivAt γ v s) (hv : v ≠ 0) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (s, s), γ w.1 = γ w.2 → w.1 = w.2 := by
  have ho := h.isLittleO
  filter_upwards [ho.def (half_pos (norm_pos_iff.2 hv))] with w hw hww
  have h1 : ‖(w.1 - w.2) • v‖ ≤ ‖v‖ / 2 * ‖w.1 - w.2‖ := by
    simpa [hww, norm_neg] using hw
  rw [norm_smul] at h1
  have h2 : ‖w.1 - w.2‖ * (‖v‖ / 2) ≤ 0 := by linarith
  have h3 : ‖w.1 - w.2‖ ≤ 0 := by
    by_contra hcon
    have := mul_pos (lt_of_not_ge hcon) (half_pos (norm_pos_iff.2 hv))
    linarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)

/-! ### Finiteness of the crossings -/

/-- The shadow of a core of a core system is a continuous curve. -/
theorem IsFibred.continuous_comp_core {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsFibred o p) {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) (i : Fin n) :
    Continuous fun s => p (c i s) :=
  continuous_iff_continuousAt.2 fun s =>
    ContinuousAt.comp (hp.continuousAt (hc.2.2.2.2 i s)) (hc.1 i).continuous.continuousAt

omit [IsManifold I ∞ M] in
/-- The curves of a core system are unchanged by integer translations of the parameter. -/
theorem IsCoreSystem.apply_add_intCast {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    (i : Fin n) (s : ℝ) (k : ℤ) : c i (s + k) = c i s := by
  have h : Function.Periodic (c i) 1 := hc.2.1 i
  simpa using h.int_mul k s

/-- Every pair of parameters has a neighbourhood containing no other pair of different parameter
points with the same shadow. -/
theorem IsRegularOver.exists_mem_nhds_forall_eq [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsFibred o p) {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    (hreg : IsRegularOver o p c Set.univ) (i j : Fin n) (s s' : ℝ) :
    ∃ U ∈ 𝓝 (s, s'), ∀ w ∈ U, p (c i w.1) = p (c j w.2) →
      ¬ (i = j ∧ ∃ k : ℤ, w.2 = w.1 + k) → w = (s, s') := by
  by_cases heq : p (c i s) = p (c j s')
  swap
  · -- the shadows at the two parameters differ: so they do nearby
    obtain ⟨U₁, U₂, hU₁, hU₂, h1, h2, hdisj⟩ := t2_separation heq
    refine ⟨(fun w : ℝ × ℝ => p (c i w.1)) ⁻¹' U₁ ∩ (fun w : ℝ × ℝ => p (c j w.2)) ⁻¹' U₂,
      inter_mem
        (((hp.continuous_comp_core hc i).comp continuous_fst).continuousAt.preimage_mem_nhds
          (hU₁.mem_nhds h1))
        (((hp.continuous_comp_core hc j).comp continuous_snd).continuousAt.preimage_mem_nhds
          (hU₂.mem_nhds h2)), ?_⟩
    rintro w ⟨hw1, hw2⟩ hw -
    have hw2' : p (c i w.1) ∈ U₂ := by rw [hw]; exact hw2
    exact (Set.disjoint_left.1 hdisj hw1 hw2').elim
  obtain ⟨e, ψ, h, hsrc⟩ := hp (c i s) (hc.2.2.2.2 i s)
  have hsrc' : p (c j s') ∈ e.source := heq ▸ hsrc
  have hd₁ : HasStrictDerivAt (fun s => e (p (c i s))) (deriv (fun s => e (p (c i s))) s) s :=
    (h.contDiffAt_comp (hc.1 i) (hc.2.2.2.2 i s) hsrc).hasStrictDerivAt (by simp)
  have hd₂ : HasStrictDerivAt (fun s => e (p (c j s))) (deriv (fun s => e (p (c j s))) s') s' :=
    (h.contDiffAt_comp (hc.1 j) (hc.2.2.2.2 j s') hsrc').hasStrictDerivAt (by simp)
  by_cases hsame : i = j ∧ ∃ k : ℤ, s' = s + k
  · -- the same parameter point: the shadow is locally injective
    obtain ⟨rfl, k, rfl⟩ := hsame
    have hev := eventually_eq_of_hasStrictDerivAt hd₁
      (hreg.1 e ψ h i s (Set.mem_univ _) hsrc)
    have hcts : Tendsto (fun w : ℝ × ℝ => (w.1, w.2 - (k : ℝ))) (𝓝 (s, s + k)) (𝓝 (s, s)) := by
      have h1 : ContinuousAt (fun w : ℝ × ℝ => (w.1, w.2 - (k : ℝ))) (s, s + k) := by fun_prop
      have h2 := h1.tendsto
      simpa using h2
    refine ⟨_, hcts hev, fun w hw hwe hne => (hne ⟨rfl, k, ?_⟩).elim⟩
    have hper : c i (w.2 - k) = c i w.2 := by
      have := hc.apply_add_intCast i (w.2 - k) k
      rw [sub_add_cancel] at this
      exact this.symm
    have h3 : w.1 = w.2 - k := hw (by simp only [hper, hwe])
    exact le_antisymm (sub_le_iff_le_add.1 h3.ge) (le_sub_iff_add_le.1 h3.le)
  · -- two different parameter points: the shadows cross transversally
    have hev := eventually_eq_of_linearIndependent_deriv hd₁.hasDerivAt hd₂.hasDerivAt
      (hreg.2.1 e ψ h i j s s' (Set.mem_univ _) hsrc heq hsame)
    exact ⟨_, hev, fun w hw hwe _ => hw (congrArg e hwe)⟩

/-- Regular shadows have finitely many crossings: if the shadows of a core system under a fibred
map to a Hausdorff space are regular, they cross in finitely many points. -/
theorem IsRegularOver.finite_crossingSet [T2Space F] {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsFibred o p) {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    (hreg : IsRegularOver o p c Set.univ) : (crossingSet p c).Finite := by
  -- the pairs of different parameter points in the unit square with the same shadow
  set T : Fin n → Fin n → Set (ℝ × ℝ) := fun i j =>
    {z | z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ p (c i z.1) = p (c j z.2) ∧
      ¬ (i = j ∧ ∃ k : ℤ, z.2 = z.1 + k)} with hT
  have hfin : ∀ i j, (T i j).Finite := by
    intro i j
    choose U hU hUeq using fun z : ℝ × ℝ =>
      hreg.exists_mem_nhds_forall_eq hp hc i j z.1 z.2
    obtain ⟨t, -, ht⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).elim_nhds_subcover U fun z _ => hU z
    refine t.finite_toSet.subset fun z hz => ?_
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (ht hz.1)
    have hzx' : z = x := hUeq x z hzx hz.2.1 hz.2.2
    rw [hzx']
    exact hx
  have hsub : crossingSet p c ⊆ ⋃ i, ⋃ j, (fun z : ℝ × ℝ => p (c i z.1)) '' T i j := by
    rintro y ⟨i, j, s, s', h1, h2, hne⟩
    have hi : c i (Int.fract s) = c i s := by
      have := hc.apply_add_intCast i (Int.fract s) ⌊s⌋
      rw [Int.fract_add_floor] at this
      exact this.symm
    have hj : c j (Int.fract s') = c j s' := by
      have := hc.apply_add_intCast j (Int.fract s') ⌊s'⌋
      rw [Int.fract_add_floor] at this
      exact this.symm
    refine Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, (Int.fract s, Int.fract s'),
      ⟨⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
        ⟨Int.fract_nonneg s', (Int.fract_lt_one s').le⟩⟩, ?_, ?_⟩, ?_⟩⟩
    · simp only [hi, hj, h1, h2]
    · rintro ⟨hij, k, hk⟩
      refine hne ⟨hij, k + ⌊s'⌋ - ⌊s⌋, ?_⟩
      have e1 := Int.fract_add_floor s
      have e2 := Int.fract_add_floor s'
      simp only [] at hk
      push_cast
      linarith
    · simp only [hi, h1]
  exact (Set.finite_iUnion fun i => Set.finite_iUnion fun j => (hfin i j).image _).subset hsub

end Skein.Fibred
