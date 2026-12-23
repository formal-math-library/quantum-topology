/-
The shadow diagram of a band germ with a standard loop beside it.
-/
import Canon.Lemmas.Skein.Fibred.ShadowUnique
import Canon.Lemmas.Skein.Fibred.StandardGerm
import Canon.Lemmas.SurfaceDiagram.SmoothDisc

/-!
# Removing the standard loop from the shadow diagram

Let `a` be a standard loop beside the band germ `g` over a square of a fibre chart
(`Skein.Fibred.IsLoopGerm`).  The shadow of the core of `a` is the circle of radius `3/2` of the
base chart, which bounds a smooth disc and is disjoint from the shadows of the cores of `g`.
So the shadow diagram of `g` is the shadow diagram of `g` together with `a` with one trivial
loop removed.

## Main results

* `Surface.BoundsSmoothDisk.of_isSmoothChart_sphere`: a circle about the origin of
  smooth plane coordinates whose image contains the closed disc of the circle bounds a smooth
  disc.
* `Skein.Fibred.range_shadowL_tiltedBand_zero`: the shadow of the core of the standard flat
  annulus is the circle of radius `3/2`.
* `Skein.Fibred.IsLoopGerm.isLoopRemovalOf`: the shadow diagram of a band germ is that of the
  germ with a standard loop beside it with a loop removed.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The circle of radius `r > 0` about the origin of a system of smooth plane coordinates whose
image contains the closed disc of radius `r` bounds a smooth disc. -/
theorem _root_.Surface.BoundsSmoothDisk.of_isSmoothChart_sphere
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e) {r : ℝ}
    (hr : 0 < r) (hball : Metric.closedBall 0 r ⊆ e.target) :
    Surface.BoundsSmoothDisk (e.symm '' Metric.sphere 0 r) := by
  set L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')) with hL
  have hLs : ∀ x : EuclideanSpace ℝ (Fin 2), L.symm x = r • x := by
    intro x
    rw [ContinuousLinearEquiv.symm_apply_eq]
    simp [hL, smul_smul, mul_inv_cancel₀ hr.ne']
  have hn : ∀ x : EuclideanSpace ℝ (Fin 2), ‖r • x‖ = r * ‖x‖ := by
    intro x
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have h1 := Surface.BoundsSmoothDisk.of_isSmoothChart (he.transLinear L) (by
    rw [OpenPartialHomeomorph.transHomeomorph_target]
    intro x hx
    refine hball ?_
    rw [mem_closedBall_zero_iff] at hx ⊢
    show ‖L.symm x‖ ≤ r
    rw [hLs, hn]
    exact mul_le_of_le_one_right hr.le hx)
  have h2 : (e.transHomeomorph L.toHomeomorph).symm '' Metric.sphere 0 1 =
      e.symm '' Metric.sphere 0 r := by
    rw [OpenPartialHomeomorph.transHomeomorph_symm_apply, image_comp]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hy ⊢
      show ‖L.symm y‖ = r
      rw [hLs, hn, hy, mul_one]
    · intro hx
      rw [mem_sphere_zero_iff_norm] at hx
      refine ⟨L x, ?_, L.symm_apply_apply x⟩
      rw [mem_sphere_zero_iff_norm]
      have h3 : ‖L.symm (L x)‖ = r * ‖L x‖ := by rw [hLs, hn]
      rw [L.symm_apply_apply, hx] at h3
      have h4 : r * ‖L x‖ = r * 1 := by rw [← h3, mul_one]
      exact mul_left_cancel₀ hr.ne' h4
  rwa [h2] at h1

end SurfaceDiagram

namespace Fibred

open SurfaceDiagram Diagram Reidemeister

/-- The horizontal part of a point of the core of the standard flat annulus. -/
theorem shadowL_tiltedBand_zero (s : ℝ) :
    shadowL (tiltedBand 0 (s, 0)) =
      !₂[3 / 2 * Real.cos (2 * Real.pi * s), 3 / 2 * Real.sin (2 * Real.pi * s)] := by
  ext k
  fin_cases k <;> simp [tiltedBand]

/-- The shadow of the core of the standard flat annulus is the circle of radius `3/2` about the
origin of the plane. -/
theorem range_shadowL_tiltedBand_zero :
    range (fun s : ℝ => shadowL (tiltedBand 0 (s, 0))) =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) := by
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 3 / 2 ↔ v 0 ^ 2 + v 1 ^ 2 = 9 / 4 := by
    intro v
    have h1 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
    constructor
    · intro h
      rw [← h1, h]
      norm_num
    · intro h
      rw [← h1] at h
      have h2 : ‖v‖ ^ 2 = (3 / 2) ^ 2 := by rw [h]; norm_num
      exact (sq_eq_sq₀ (norm_nonneg v) (by norm_num)).1 h2
  ext v
  rw [mem_sphere_zero_iff_norm, hnorm]
  constructor
  · rintro ⟨s, rfl⟩
    show shadowL (tiltedBand 0 (s, 0)) 0 ^ 2 + shadowL (tiltedBand 0 (s, 0)) 1 ^ 2 = 9 / 4
    rw [shadowL_tiltedBand_zero]
    have h1 := Real.cos_sq_add_sin_sq (2 * Real.pi * s)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (9 / 4 : ℝ) * h1
  · intro hv
    set z : ℂ := ⟨v 0, v 1⟩ with hz
    have hn : ‖z‖ ^ 2 = 9 / 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← hv]
      ring
    have hn1 : ‖z‖ = 3 / 2 := by
      have h2 : ‖z‖ ^ 2 = (3 / 2) ^ 2 := by rw [hn]; norm_num
      exact (sq_eq_sq₀ (norm_nonneg z) (by norm_num)).1 h2
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hn1
      norm_num at hn1
    have hpi := Real.pi_pos
    have harg : 2 * Real.pi * (Complex.arg z / (2 * Real.pi)) = Complex.arg z := by
      field_simp
    refine ⟨Complex.arg z / (2 * Real.pi), ?_⟩
    show shadowL (tiltedBand 0 (Complex.arg z / (2 * Real.pi), 0)) = v
    rw [shadowL_tiltedBand_zero, harg, Complex.cos_arg hz0, Complex.sin_arg, hn1]
    ext k
    fin_cases k
    · show 3 / 2 * (v 0 / (3 / 2)) = v 0
      field_simp
    · show 3 / 2 * (v 1 / (3 / 2)) = v 1
      field_simp

/-- Two points of the core of the standard flat annulus with the same shadow have parameters
which differ by an integer. -/
theorem exists_int_of_shadowL_tiltedBand_zero_eq {s s' : ℝ}
    (h : shadowL (tiltedBand 0 (s, 0)) = shadowL (tiltedBand 0 (s', 0))) :
    ∃ k : ℤ, s' = s + k := by
  refine (tiltedBand_eq_imp (a := 0) (t := 0) (t' := 0) (by simp) (by simp) ?_).2
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp only [shadowL_apply_zero, shadowL_apply_one] at h0 h1
  ext k
  fin_cases k
  · exact h0
  · exact h1
  · simp [tiltedBand]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {ρ : ℝ} {n : ℕ} {g : Fin n → ℝ × ℝ → M} {a : ℝ × ℝ → M}

/-- The shadow of a point of the core of a standard loop, read in the base chart, is the
horizontal part of the point of the core of the standard flat annulus. -/
theorem IsLoopGerm.proj_core (h : IsLoopGerm o p e ψ ρ g a) (s : ℝ) :
    p (a (s, 0)) = e.symm (shadowL (tiltedBand 0 (s, 0))) := by
  have h1 : a (s, 0) = ψ (tiltedBand 0 (s, 0)) := (h.loop s).self_of_nhds
  rw [h1, h.chart.proj]
  rfl

/-- The shadow of the core of a standard loop is the circle of radius `3/2` of the base
chart. -/
theorem IsLoopGerm.range_proj_core (h : IsLoopGerm o p e ψ ρ g a) :
    range (fun s : ℝ => p (a (s, 0))) = e.symm '' Metric.sphere 0 (3 / 2) := by
  rw [← range_shadowL_tiltedBand_zero, ← range_comp]
  exact congrArg range (funext fun s => h.proj_core s)

/-- Beside a standard loop, no interior point of a core of the band germ has its shadow over
the square. -/
theorem IsLoopGerm.proj_ne (h : IsLoopGerm o p e ψ ρ g a) {i : Fin n} {s : ℝ}
    (hint : I.IsInteriorPoint (g i (s, 0))) {v : EuclideanSpace ℝ (Fin 2)} (h0 : |v 0| < ρ)
    (h1 : |v 1| < ρ) : p (g i (s, 0)) ≠ e.symm v := by
  intro heq
  have hvt : v ∈ e.target := by rw [h.chart.target_eq]; exact mem_univ _
  have hsrc : p (g i (s, 0)) ∈ e.source := by rw [heq]; exact e.map_target hvt
  obtain ⟨q, hq⟩ := h.chart.mem_range _ hint hsrc
  have h2 : shadowL q = v := by
    rw [← h.chart.chart_proj q, hq, heq, e.right_inv hvt]
  refine h.free i s q ?_ ?_ hq.symm
  · rw [← shadowL_apply_zero, h2]
    exact h0
  · rw [← shadowL_apply_one, h2]
    exact h1

variable [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- **Removing the standard loop from the shadow diagram.**  Let `a` be a standard loop beside
the band germ `g` over the square of half side `ρ > 5/2` of a fibre chart, and let `T` be a
property of subsets of the surface which the curves bounding a smooth disc have.  Then the
shadow diagram of `g` is the shadow diagram of `g` together with `a` with a loop removed: the
circle of radius `3/2` of the base chart, the shadow of the core of `a`. -/
theorem IsLoopGerm.isLoopRemovalOf [T2Space F] {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsSmoothlyFibred o p) {T : Set F → Prop} (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    {ρ : ℝ} (hρ : 5 / 2 < ρ) {n : ℕ} {g : Fin n → ℝ × ℝ → M} {a : ℝ × ℝ → M}
    (h : IsLoopGerm o p e ψ ρ g a) (hg : IsRegularGerm o p g)
    (hg' : IsRegularGerm o p (Fin.append g fun _ : Fin 1 => a))
    {D D' : SurfaceDiagram (∅ : Set F)} (hD : IsShadowDiagram o p (fun i s => g i (s, 0)) D)
    (hD' : IsShadowDiagram o p (fun i s => (Fin.append g fun _ : Fin 1 => a) i (s, 0)) D') :
    IsLoopRemovalOf T D' D := by
  have hψ := h.chart
  set S : Set F := e.symm '' Metric.sphere 0 (3 / 2) with hS
  have hc := hg.1.isCoreSystem
  have hc' := hg'.1.isCoreSystem
  -- the cores of the germ with the loop
  have hleft : ∀ (i : Fin n) (r : ℝ × ℝ),
      (Fin.append g fun _ : Fin 1 => a) (Fin.castAdd 1 i) r = g i r := fun i r => by
    rw [Fin.append_left]
  have hright : ∀ (j : Fin 1) (r : ℝ × ℝ),
      (Fin.append g fun _ : Fin 1 => a) (Fin.natAdd n j) r = a r := fun j r => by
    rw [Fin.append_right]
  have hSmem : ∀ s, p (a (s, 0)) ∈ S := fun s => by
    rw [hS, ← h.range_proj_core]
    exact mem_range_self s
  have hgS : ∀ i s, p (g i (s, 0)) ∉ S := by
    rintro i s ⟨v, hv, hv'⟩
    rw [mem_sphere_zero_iff_norm] at hv
    have h0 : |v 0| ≤ ‖v‖ := PiLp.norm_apply_le v 0
    have h1 : |v 1| ≤ ‖v‖ := PiLp.norm_apply_le v 1
    exact h.proj_ne (hc.2.2.2.2 i s) (by linarith) (by linarith) hv'.symm
  have hcar : D.carrier = {y | ∃ i s, p (g i (s, 0)) = y} := hD.1
  have hcar' : D'.carrier = D.carrier ∪ S := by
    rw [hD'.1, hcar]
    ext y
    constructor
    · rintro ⟨i, s, rfl⟩
      induction i using Fin.addCases with
      | left i => exact Or.inl ⟨i, s, by simp only [hleft]⟩
      | right j =>
        simp only [hright]
        exact Or.inr (hSmem s)
    · rintro (⟨i, s, rfl⟩ | hy)
      · exact ⟨Fin.castAdd 1 i, s, by simp only [hleft]⟩
      · rw [hS, ← h.range_proj_core] at hy
        obtain ⟨s, rfl⟩ := hy
        exact ⟨Fin.natAdd n 0, s, by simp only [hright]⟩
  have hdisj : Disjoint D.carrier S := by
    rw [Set.disjoint_left, hcar]
    rintro y ⟨i, s, rfl⟩
    exact hgS i s
  have hSc : IsClosed S := (hψ.isCompact_symm_image (isCompact_sphere _ _)).isClosed
  have hDc : IsClosed D.carrier := D.isCompact_carrier.isClosed
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
    simp only [Fintype.card_fin]
    exact_mod_cast (by norm_num : 1 < 2)
  have hSconn : IsConnected S :=
    (isConnected_sphere hrank 0 (by norm_num)).image _ hψ.continuous_symm.continuousOn
  obtain ⟨p₁, hp₁⟩ := hSconn.nonempty
  have hp₁' : p₁ ∈ D'.carrier := by
    rw [hcar']
    exact Or.inr hp₁
  have hcomp : connectedComponentIn D'.carrier p₁ = S := by
    refine Subset.antisymm ?_ (hSconn.isPreconnected.subset_connectedComponentIn hp₁ (by
      rw [hcar']
      exact subset_union_right))
    have hpre : IsPreconnected (connectedComponentIn D'.carrier p₁) :=
      isPreconnected_connectedComponentIn
    have hsub : connectedComponentIn D'.carrier p₁ ⊆ D.carrier ∪ S :=
      hcar' ▸ connectedComponentIn_subset _ _
    intro y hy
    by_contra hyS
    have hyD : y ∈ D.carrier := (hsub hy).resolve_right hyS
    obtain ⟨z, -, hzD, hzS⟩ := isPreconnected_closed_iff.1 hpre D.carrier S hDc hSc hsub
      ⟨y, hy, hyD⟩ ⟨p₁, mem_connectedComponentIn hp₁', hp₁⟩
    exact Set.disjoint_left.1 hdisj hzD hzS
  -- no double point on the circle
  have hnc : ∀ y ∈ S,
      y ∉ crossingSet p (fun i s => (Fin.append g fun _ : Fin 1 => a) i (s, 0)) := by
    rintro y hy ⟨i, j, s, s', hi, hj, hne⟩
    induction i using Fin.addCases with
    | left i =>
      simp only [hleft] at hi
      exact hgS i s (hi ▸ hy)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [hleft] at hj
        exact hgS j s' (hj ▸ hy)
      | right j =>
        refine hne ⟨by rw [Subsingleton.elim i j], ?_⟩
        simp only [hright] at hi hj
        rw [h.proj_core] at hi
        rw [h.proj_core, ← hi] at hj
        have hinj : Function.Injective e.symm := by
          intro x x' hxx
          have hx : x ∈ e.target := by rw [hψ.target_eq]; exact mem_univ _
          have hx' : x' ∈ e.target := by rw [hψ.target_eq]; exact mem_univ _
          rw [← e.right_inv hx, ← e.right_inv hx', hxx]
        exact exists_int_of_shadowL_tiltedBand_zero_eq (hinj hj).symm
  have harc : ∀ y ∈ S, IsArcAt D'.carrier y := by
    intro y hy
    have hy' := hy
    rw [hS, ← h.range_proj_core] at hy'
    obtain ⟨s, rfl⟩ := hy'
    have h1 := hg'.2.1.isArcAt_shadow hp hc' (i := Fin.natAdd n 0) (s := s) (by
      show p ((Fin.append g fun _ : Fin 1 => a) (Fin.natAdd n 0) (s, 0)) ∉ _
      rw [hright]
      exact hnc _ hy)
    rw [← hD'.1] at h1
    have h2 : p ((Fin.append g fun _ : Fin 1 => a) (Fin.natAdd n 0) (s, 0)) = p (a (s, 0)) := by
      rw [hright]
    show IsArcAt D'.carrier (p (a (s, 0)))
    rw [← h2]
    exact h1
  refine ⟨p₁, hp₁', ?_, ?_, ?_, ?_⟩
  · rw [hcomp]
    exact hT _ (Surface.BoundsSmoothDisk.of_isSmoothChart_sphere (hp.2 e ψ hψ) (by norm_num) (by
      rw [hψ.target_eq]
      exact subset_univ _))
  · rw [hcomp, Set.disjoint_left]
    intro y hy hcr
    exact not_isCrossingAt_of_isArcAt (harc y hy) _ hcr
  · rw [hcomp, hcar', union_sdiff_right]
    exact hdisj.sdiff_eq_left.symm
  · funext y
    by_cases hy : y ∈ S
    · rw [hD.mark_eq_of_isArcAt fun hmem =>
          absurd hy (Set.disjoint_left.1 hdisj (hcar ▸ hmem)),
        hD'.mark_eq_of_isArcAt fun _ => hD'.1 ▸ harc y hy]
    · refine (IsShadowDiagram.mark_eq_of_eventually_eq hp hc hc' hg.2.1 hg'.2.1 hD hD'
        (hSc.isOpen_compl.mem_nhds hy) ?_ ?_).symm
      · intro i s hmem
        induction i using Fin.addCases with
        | left i =>
          exact ⟨i, id, contDiffAt_id, by simp, Filter.Eventually.of_forall fun r => by
            simp [hleft]⟩
        | right j =>
          refine absurd ?_ hmem
          show p ((Fin.append g fun _ : Fin 1 => a) (Fin.natAdd n j) (s, 0)) ∈ S
          rw [hright]
          exact hSmem s
      · intro i s _
        exact ⟨Fin.castAdd 1 i, s, by simp [hleft]⟩

end Fibred

end Skein
