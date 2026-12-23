/-
The thin flat band over cores which project regularly.
-/
import Canon.Lemmas.Skein.CoverCoreFamily
import Canon.Lemmas.Skein.GridRegular
import Canon.Lemmas.Skein.RibbonGridLink
import Canon.Lemmas.Skein.Shadow.Basic

/-!
# The flat band over regular cores

Let the cores of a family of bands of `ℝ³` modulo the lattice `ℤ² × 0` project regularly to the
plane modulo `ℤ²`.  Pushing each core along the horizontal vector field obtained from the shadow
of its velocity by a quarter turn gives, for a small width, a family of bands modulo the lattice
with the same cores which is nowhere vertical along them: a diagram
(`Skein.Shadow.IsDiagram`).

## Main results

* `Skein.exists_forall_add_one_eq_add`: a continuous curve which is closed modulo a discrete
  subgroup has a period vector.
* `Skein.Shadow.quarterTurn`: the quarter turn of the horizontal part of a vector of `ℝ³`.
* `Skein.Shadow.exists_isDiagram_of_isRegularCores`: over the cores of a family of bands modulo
  the lattice which project regularly there is a diagram.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- A continuous curve of a normed space which is closed modulo a subgroup whose nonzero
elements have norm at least `ε > 0` has a period vector: the difference `c (s + 1) - c s` does
not depend on `s`. -/
theorem exists_forall_add_one_eq_add {V : Type*} [NormedAddCommGroup V] {Γ : AddSubgroup V}
    {ε : ℝ} (hε : 0 < ε) (hdisc : ∀ g ∈ Γ, g ≠ 0 → ε ≤ ‖g‖) {c : ℝ → V} (hc : Continuous c)
    (hper : ∀ s, c (s + 1) - c s ∈ Γ) : ∃ g ∈ Γ, ∀ s, c (s + 1) = c s + g := by
  set d : ℝ → V := fun s => c (s + 1) - c s with hd
  have hdc : Continuous d := (hc.comp (continuous_id.add continuous_const)).sub hc
  have hloc : IsLocallyConstant d := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    have hnear : ∀ᶠ s' in nhds s, dist (d s') (d s) < ε :=
      hdc.continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [hnear] with s' hs'
    by_contra hne
    have h1 := hdisc (d s' - d s) (Γ.sub_mem (hper s') (hper s)) (sub_ne_zero.2 hne)
    rw [dist_eq_norm] at hs'
    linarith
  refine ⟨d 0, hper 0, fun s => ?_⟩
  have h1 : d 0 = c (s + 1) - c s := hloc.apply_eq_of_preconnectedSpace 0 s
  rw [h1]
  abel

namespace Shadow

/-- The quarter turn of the horizontal part of a vector of `ℝ³`: the vector `(v₀, v₁, v₂)` goes
to `(-v₁, v₀, 0)`. -/
def quarterTurn : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) -
    (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))

/-- The shadow of the quarter turn of a vector. -/
theorem shadow_quarterTurn (v : EuclideanSpace ℝ (Fin 3)) :
    shadow (quarterTurn v) = (-(v 1), v 0) := by
  simp [quarterTurn, shadow_apply]

/-- The shadow of a vector and the shadow of its quarter turn span the plane as soon as the
shadow of the vector is not zero. -/
theorem det_shadow_quarterTurn_ne_zero {v : EuclideanSpace ℝ (Fin 3)} (hv : shadow v ≠ 0) :
    det (shadow v) (shadow (quarterTurn v)) ≠ 0 := by
  rw [shadow_quarterTurn, shadow_apply, det]
  intro h
  apply hv
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  rw [shadow_apply, h0, h1]
  rfl

/-- A continuous linear map of the plane to `ℝ³` is injective as soon as the shadows of the
images of the two basis vectors have nonzero determinant. -/
theorem injective_of_det_shadow_ne_zero {L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (h : det (shadow (L (1, 0))) (shadow (L (0, 1))) ≠ 0) : Function.Injective L := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, y⟩ hxy
  have hxy' : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [hxy', map_add, map_smul, map_smul] at hxy
  have h0 : x * L (1, 0) 0 + y * L (0, 1) 0 = 0 := by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hxy
    simpa using this
  have h1 : x * L (1, 0) 1 + y * L (0, 1) 1 = 0 := by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hxy
    simpa using this
  rw [shadow_apply, shadow_apply, det] at h
  have hx : x * (L (1, 0) 0 * L (0, 1) 1 - L (1, 0) 1 * L (0, 1) 0) = 0 := by
    linear_combination L (0, 1) 1 * h0 - L (0, 1) 0 * h1
  have hy : y * (L (1, 0) 0 * L (0, 1) 1 - L (1, 0) 1 * L (0, 1) 0) = 0 := by
    linear_combination L (1, 0) 0 * h1 - L (1, 0) 1 * h0
  rw [(mul_eq_zero.1 hx).resolve_right h, (mul_eq_zero.1 hy).resolve_right h]
  rfl

/-- **The flat band over regular cores.**  Over the cores of a family of bands modulo the lattice
`ℤ² × 0` which project regularly there is a diagram: a thin band along the horizontal normal
field of the cores. -/
theorem exists_isDiagram_of_isRegularCores {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamilyMod gridLattice b) (hreg : IsRegularCores fun i s => b i (s, 0)) :
    ∃ b' : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3), IsDiagram b' ∧
      ∀ i s, b' i (s, 0) = b i (s, 0) := by
  set γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun i s => b i (s, 0) with hγdef
  have hγ : ∀ i, ContDiff ℝ ∞ (γ i) := fun i =>
    (hb.1 i).comp (contDiff_id.prodMk contDiff_const)
  have hγ' : ∀ i, ContDiff ℝ ∞ (deriv (γ i)) := fun i => (contDiff_infty_iff_deriv.1 (hγ i)).2
  have hγd : ∀ i s, HasDerivAt (γ i) (deriv (γ i) s) s := fun i s =>
    ((hγ i).differentiable (by simp)).differentiableAt.hasDerivAt
  -- the period vectors of the cores
  have hperγ : ∀ i, ∃ g ∈ gridLattice, ∀ s, γ i (s + 1) = γ i s + g := fun i =>
    exists_forall_add_one_eq_add one_pos (fun g hg hg0 => one_le_norm_of_mem_gridLattice hg hg0)
      (hγ i).continuous (fun s => hb.2.1 i s 0)
  choose g hg hgper using hperγ
  have hderper : ∀ i s, deriv (γ i) (s + 1) = deriv (γ i) s := by
    intro i s
    have e : (fun r => γ i (r + 1)) = fun r => γ i r + g i := funext (hgper i)
    have h1 : HasDerivAt (fun r => γ i (r + 1)) (deriv (γ i) (s + 1)) s := by
      simpa using (hγd i (s + 1)).comp_add_const s 1
    have h2 : HasDerivAt (fun r => γ i r + g i) (deriv (γ i) s) s := (hγd i s).add_const (g i)
    rw [e] at h1
    exact h1.unique h2
  -- the germ of the flat band
  set F : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun i p =>
    γ i p.1 + p.2 • quarterTurn (deriv (γ i) p.1) with hFdef
  have hF : ∀ i, ContDiff ℝ ∞ (F i) := fun i =>
    ((hγ i).comp contDiff_fst).add
      (contDiff_snd.smul (quarterTurn.contDiff.comp ((hγ' i).comp contDiff_fst)))
  have hFcore : ∀ i s, F i (s, 0) = γ i s := fun i s => by simp [hFdef]
  have hFs : ∀ i s, fderiv ℝ (F i) (s, 0) (1, 0) = deriv (γ i) s := fun i s =>
    fderiv_apply_one_zero_eq ((hF i).differentiable (by simp)).differentiableAt (hγd i s)
      (hFcore i)
  have hFt : ∀ i s, fderiv ℝ (F i) (s, 0) (0, 1) = quarterTurn (deriv (γ i) s) := by
    intro i s
    refine fderiv_apply_zero_one_eq (g := fun r => γ i s + r • quarterTurn (deriv (γ i) s))
      ((hF i).differentiable (by simp)).differentiableAt ?_ (fun r => rfl)
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (quarterTurn (deriv (γ i) s))).const_add
      (γ i s)
  have hFdet : ∀ i s, det (shadow (fderiv ℝ (F i) (s, 0) (1, 0)))
      (shadow (fderiv ℝ (F i) (s, 0) (0, 1))) ≠ 0 := fun i s => by
    rw [hFs, hFt]
    exact det_shadow_quarterTurn_ne_zero (hreg.immersed i s)
  have hgerm : IsBandGermMod gridLattice F := by
    refine ⟨hF, fun i s t => ?_, fun i s => injective_of_det_shadow_ne_zero (hFdet i s),
      fun i j s s' h => ?_⟩
    · have e : F i (s + 1, t) - F i (s, t) = g i := by
        simp only [hFdef, hgper, hderper]
        abel
      rw [e]
      exact hg i
    · rw [hFcore, hFcore] at h
      obtain ⟨hij, -, hk⟩ := hb.2.2.2 i j s 0 s' 0 (by simp) (by simp) h
      exact ⟨hij, hk⟩
  obtain ⟨ε, hε, hthin⟩ :=
    RibbonGrid.isLatticeCover_torusCover.exists_pos_forall_isBandFamilyMod_thinBand
      (F := fun _ => F) (fun i => (hF i).comp contDiff_snd) (fun _ _ => hgerm)
  have hband := hthin 0 (by simp) ε hε le_rfl
  have hthinF : ∀ i, thinBand ε F i = fun p : ℝ × ℝ => F i (p.1, ε * p.2) := fun i => by
    funext p
    exact thinBand_apply ε F i p.1 p.2
  have hcore : ∀ i s, thinBand ε F i (s, 0) = b i (s, 0) := fun i s => by
    rw [thinBand_apply, mul_zero, hFcore]
  have hd : ∀ i s, HasFDerivAt (thinBand ε F i)
      ((fderiv ℝ (F i) (s, 0)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε • ContinuousLinearMap.snd ℝ ℝ ℝ))) (s, 0) := by
    intro i s
    rw [hthinF]
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => ((p.1, ε * p.2) : ℝ × ℝ))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, 0) :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul ε)
    have h2 : HasFDerivAt (F i) (fderiv ℝ (F i) (s, 0)) ((s, ε * 0) : ℝ × ℝ) := by
      rw [mul_zero]
      exact ((hF i).differentiable (by simp)).differentiableAt.hasFDerivAt
    exact h2.comp (s, 0) h1
  refine ⟨thinBand ε F, ⟨hband, fun i s => ?_, ?_⟩, hcore⟩
  · rw [(hd i s).fderiv]
    have e1 : (fderiv ℝ (F i) (s, 0)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)) (1, 0) =
        fderiv ℝ (F i) (s, 0) (1, 0) := by simp
    have e2 : (fderiv ℝ (F i) (s, 0)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 1) =
        ε • fderiv ℝ (F i) (s, 0) (0, 1) := by
      have e3 : ((0 : ℝ), ε) = ε • ((0 : ℝ), (1 : ℝ)) := by simp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst', smul_apply,
        ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one]
      rw [e3, map_smul]
    rw [e1, e2, map_smul]
    have hne := hFdet i s
    rw [det] at hne ⊢
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    intro h0
    apply hne
    have h3 : ε * ((shadow (fderiv ℝ (F i) (s, 0) (1, 0))).1 *
        (shadow (fderiv ℝ (F i) (s, 0) (0, 1))).2 - (shadow (fderiv ℝ (F i) (s, 0) (1, 0))).2 *
        (shadow (fderiv ℝ (F i) (s, 0) (0, 1))).1) = 0 := by linear_combination h0
    exact (mul_eq_zero.1 h3).resolve_left hε.ne'
  · have e : (fun i s => thinBand ε F i (s, 0)) = fun i s => b i (s, 0) := by
      funext i s
      exact hcore i s
    rw [e]
    exact hreg

end Shadow

end Skein
