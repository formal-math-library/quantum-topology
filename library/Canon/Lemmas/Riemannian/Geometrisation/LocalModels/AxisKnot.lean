/-
The knot below an invariant axis and an open tube around it.
-/
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.Knot.TubeOpenEmbedding
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# The knot below an axis

A smooth curve upstairs whose parameter is moved by a fixed period projects to a knot that
generates the fundamental group (`LocalModels.exists_knot_of_axis`), and a knot in an open piece
that embeds smoothly into a closed oriented three-manifold is the core of an open solid torus in
any given neighbourhood (`LocalModels.exists_tube_of_partialDiffeomorph`).
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace LocalModels

/-- **The knot below an axis.** A curve upstairs along which a smooth function is the parameter,
invariant by shifts of a multiple of `a`, gives a knot that generates the fundamental group. -/
theorem exists_knot_of_axis {Y X G : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [SimplyConnectedSpace Y] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
      [Group G] [MulAction G Y]
    {p : Y → X} (hp : IsQuotientCoveringMap p G) (hps : ContMDiff (𝓡 3) (𝓡 3) ∞ p)
    (hpd : ∀ y, Function.Injective (mfderiv (𝓡 3) (𝓡 3) p y)) {b : Y → ℝ}
    (hbs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b) {a : ℝ} (ha : 0 < a) {c : ℝ → Y}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c) (hbc : ∀ t, b (c t) = t)
    (hper : ∀ t, ∃ k : G, c (t + a) = k • c t)
    (hinv : ∀ (k : G) t, ∃ n : ℤ, k • c t = c (t + n * a)) :
    ∃ κ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ κ ∧ Function.Periodic κ (2 * Real.pi) ∧
      (∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) κ t ≠ 0) ∧
      (∀ s t, κ s = κ t → ∃ n : ℤ, s - t = n * (2 * Real.pi)) ∧ range κ = p '' range c ∧
      ∀ l : Path (κ 0) (κ 0), ∃ (n : ℤ) (q : Path (κ 0) (κ 0)),
        (∀ t : unitInterval, q t = κ (2 * Real.pi * n * t)) ∧ l.Homotopic q := by
  set m := a / (2 * Real.pi) with hm
  have hm0 : 0 < m := by positivity
  have hlin : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => t * m :=
    (contDiff_id.mul contDiff_const).contMDiff
  have hm2 : 2 * Real.pi * m = a := by rw [hm]; field_simp
  have hpc : ∀ t, p (c (t + a)) = p (c t) := fun t => by
    obtain ⟨k, hk⟩ := hper t
    rw [hk, hp.map_smul]
  refine ⟨fun t => p (c (t * m)), hps.comp (hc.comp hlin), fun t => ?_, fun t h0 => ?_,
    fun s t h => ?_, ?_, fun l => ?_⟩
  · show p (c ((t + 2 * Real.pi) * m)) = p (c (t * m))
    rw [add_mul, hm2, hpc]
  · have hd : ∀ x : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => c (t * m)) x := fun x =>
      (hc.comp hlin).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp t (hps.mdifferentiableAt (by simp) (x := c (t * m))) (hd t)
    have h2 := mfderiv_comp t (hbs.mdifferentiableAt (by simp) (x := c (t * m))) (hd t)
    have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (b ∘ fun t => c (t * m)) t (1 : ℝ) = m := by
      rw [show (b ∘ fun t => c (t * m)) = fun t : ℝ => t * m from funext fun t => hbc _,
        mfderiv_eq_fderiv]
      show fderiv ℝ (fun t : ℝ => t * m) t 1 = m
      rw [fderiv_apply_one_eq_deriv]
      simp
    have hz : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => c (t * m)) t (1 : ℝ) = 0 := by
      refine hpd _ ?_
      rw [map_zero]
      have := DFunLike.congr_fun (h1.symm.trans h0) (1 : ℝ)
      exact this
    rw [h2] at h3
    refine hm0.ne' (h3.symm.trans ?_)
    show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) b _ (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => c (t * m)) t (1 : ℝ)) = 0
    rw [hz, map_zero]
  · obtain ⟨k, hk⟩ := hp.apply_eq_iff_mem_orbit.1 h
    obtain ⟨n, hn⟩ := hinv k (t * m)
    refine ⟨n, mul_right_cancel₀ hm0.ne' ?_⟩
    have h' := congrArg b (hk.symm.trans hn)
    rw [hbc, hbc] at h'
    rw [sub_mul, mul_assoc, hm2]
    linarith
  · refine Subset.antisymm (range_subset_iff.2 fun t => mem_image_of_mem p (mem_range_self _)) ?_
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t / m, by simp only [div_mul_cancel₀ _ hm0.ne']⟩
  · obtain ⟨k, hk⟩ := hp.apply_eq_iff_mem_orbit.1 (show p
    (hp.isCoveringMap.liftPath l.toContinuousMap
      (c 0) (by simp) 1) = p (c 0) by
        rw [show p (hp.isCoveringMap.liftPath l.toContinuousMap (c 0) _ 1) = l 1 from
          congrFun (hp.isCoveringMap.liftPath_lifts _ _ _) 1, l.target]
        simp)
    obtain ⟨n, hn⟩ := hinv k 0
    let Q : Path (c 0) (c (0 + n * a)) :=
      { toFun := fun t => c ((t : ℝ) * (n * a))
        continuous_toFun := hc.continuous.comp (continuous_subtype_val.mul continuous_const)
        source' := by simp
        target' := by simp }
    let Γ : Path (c 0) (c (0 + n * a)) :=
      { toFun := hp.isCoveringMap.liftPath l.toContinuousMap (c 0) (by simp)
        continuous_toFun := map_continuous _
        source' := hp.isCoveringMap.liftPath_zero _ _ _
        target' := hk.symm.trans hn }
    have hend : p (c (0 + n * a)) = p (c (0 * m)) := by rw [← hn, hp.map_smul, zero_mul]
    refine ⟨n, (Q.map hps.continuous).cast (by simp) hend.symm, fun t => ?_, ?_⟩
    · show p (c ((t : ℝ) * (n * a))) = p (c (2 * Real.pi * n * (t : ℝ) * m))
      rw [← hm2]
      ring_nf
    · have h := (SimplyConnectedSpace.paths_homotopic Γ Q).map ⟨p, hps.continuous⟩
      have hl : l = (Γ.map hps.continuous).cast (by simp) hend.symm := Path.ext (funext fun t =>
        (congrFun (hp.isCoveringMap.liftPath_lifts l.toContinuousMap (c 0) (by simp)) t).symm)
      rw [hl]
      exact h

/-- **A tube around a knot in an embeddable piece.** A knot in the source of a partial
diffeomorphism into a closed oriented three-manifold is the core of an open solid torus inside
any given open set around it. -/
theorem exists_tube_of_partialDiffeomorph {X : Type*} {M : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (e : OpenPartialHomeomorph X M)
    (he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source) (he' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    {κ : ℝ → X} (hκ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ κ) (hper : Function.Periodic κ (2 * Real.pi))
    (hne : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) κ t ≠ 0)
    (hinj : ∀ s t, κ s = κ t → ∃ n : ℤ, s - t = n * (2 * Real.pi)) {U : Set X} (hU : IsOpen U)
    (hUe : U ⊆ e.source) (hκU : range κ ⊆ U) :
    ∃ f : Circle × ℂ → X, IsOpenEmbedding f ∧ range f ⊆ U ∧ ∀ t, f (Circle.exp t, 0) = κ t := by
  have hmem : ∀ t, κ t ∈ e.source := fun t => hUe (hκU (mem_range_self t))
  have hL : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => e (κ t) := he.comp_contMDiff hκ hmem
  let L : Knot.Link (𝓡 3) M 1 :=
    { toFun := fun _ t => e (κ t)
      contMDiff' := fun _ => hL
      periodic' := fun _ t => congrArg e (hper t)
      mfderiv_ne_zero' := fun _ t h0 => hne t (by
        have hd : MDifferentiableAt (𝓡 3) (𝓡 3) e.symm (e (κ t)) :=
          (he'.contMDiffAt (e.open_target.mem_nhds (e.map_source (hmem t)))).mdifferentiableAt
            (by simp)
        have h1 := mfderiv_comp t hd (hL.mdifferentiableAt (by simp) (x := t))
        rw [show e.symm ∘ (fun t => e (κ t)) = κ from funext fun s => e.left_inv (hmem s), h0] at h1
        exact h1.trans (ContinuousLinearMap.comp_zero _))
      injective' := fun i j s t h =>
        ⟨Subsingleton.elim i j, hinj s t (e.injOn (hmem s) (hmem t) h)⟩ }
  obtain ⟨T, -, hT⟩ := L.exists_tube_subset_of_compactSpace o
    (e.isOpen_image_of_subset_source hU hUe)
    (range_subset_iff.2 fun t => mem_image_of_mem e (hκU (mem_range_self t)))
  have hsub : ∀ q, T 0 q ∈ e.target := fun q => by
    obtain ⟨x, hx, hxq⟩ := hT 0 q
    exact hxq ▸ e.map_source (hUe hx)
  set φ : Circle × ℂ → M := fun q => T 0 (Complex.arg (q.1 : ℂ), q.2)
  have hφ : IsOpenEmbedding φ := T.isOpenEmbedding_apply_arg
  refine ⟨e.symm ∘ φ, .of_continuous_injective_isOpenMap
    (e.continuousOn_symm.comp_continuous hφ.continuous fun q => hsub _)
    (fun q q' h => hφ.injective (e.symm.injOn (hsub _) (hsub _) h)) (fun V hV => ?_), ?_,
    fun t => ?_⟩
  · rw [image_comp]
    exact e.symm.isOpen_image_of_subset_source (hφ.isOpenMap V hV)
      (image_subset_iff.2 fun q _ => hsub _)
  · rintro _ ⟨q, rfl⟩
    obtain ⟨x, hx, hxq⟩ := hT 0 (Complex.arg (q.1 : ℂ), q.2)
    show e.symm (T 0 _) ∈ U
    rwa [← hxq, e.left_inv (hUe hx)]
  · show e.symm (T 0 (Complex.arg (Circle.exp t : ℂ), 0)) = κ t
    rw [T.apply_arg_exp 0 t 0, T.core 0 t]
    exact e.left_inv (hmem t)

end LocalModels
