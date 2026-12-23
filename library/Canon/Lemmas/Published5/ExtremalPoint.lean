/-
Framed functions near a point, and their extremal points.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.LeviFormMaximum
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Canon.Lemmas.Published5.FramedFunction
import Canon.Published5.BordFramedFunction

/-!
# Extremal points of framed functions

A framed function on an embedded manifold is locally the restriction of a smooth function.  At a
local minimum its index is zero, and at a local maximum it is the dimension of the manifold.

## Main results

* `Published5.FramedFunctionOn.exists_contDiff`: framed functions are smooth.
* `Published5.FramedFunctionOn.nonneg_of_isLocalMin`: the index at a minimum.
* `Published5.FramedFunctionOn.le_of_isLocalMax`: the index at a maximum.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published5

section Smooth

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {m : ℕ}

/-- A smooth embedding of `ℝ^m` has a smooth inverse near every point of its image. -/
theorem exists_inverse_of_isSmoothEmbedding {φ : EuclideanSpace ℝ (Fin m) → V}
    (h : IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, V) ∞ φ) (x : EuclideanSpace ℝ (Fin m)) :
    ∃ ψ : V → EuclideanSpace ℝ (Fin m), ContDiff ℝ ∞ ψ ∧
      ∀ᶠ u in 𝓝 (φ x), u ∈ range φ → φ (ψ u) = u := by
  have hφ : ContDiff ℝ ∞ φ := h.contMDiff.contDiff
  have hinj : Function.Injective (fderiv ℝ φ x) := by
    rw [← mfderiv_eq_fderiv]
    exact h.isImmersion.injective_mfderiv (by simp) x
  obtain ⟨π₀, hπ₀⟩ := (fderiv ℝ φ x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  let π : V →L[ℝ] EuclideanSpace ℝ (Fin m) := LinearMap.toContinuousLinearMap π₀
  have hπφ : HasFDerivAt (π ∘ φ) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) x := by
    refine (π.hasFDerivAt.comp x (hφ.differentiable (by simp) x).hasFDerivAt).congr_fderiv ?_
    exact ContinuousLinearMap.coe_injective hπ₀
  obtain ⟨Ψ, hxΨ, hΨ⟩ := isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (Eventually.of_forall fun z => (π.contDiff.comp hφ).contDiffAt) hπφ Function.bijective_id
  have hx : π (φ x) = Ψ x := hΨ hxΨ
  obtain ⟨ψ, hψ, hψ'⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt
    (g := Ψ.symm ∘ π) (p := φ x) (by
      filter_upwards [π.continuous.continuousAt (Ψ.open_target.mem_nhds
        (by rw [hx]; exact Ψ.map_source hxΨ))] with z hz
      exact (Ψ.symm.contMDiffOn.contDiffOn.contDiffAt (Ψ.open_target.mem_nhds hz)).comp z
        π.contDiff.contDiffAt)
  refine ⟨ψ, hψ, ?_⟩
  obtain ⟨W, hW, hWs⟩ := (h.isEmbedding.nhds_eq_comap x ▸ Ψ.open_source.mem_nhds hxΨ :
    Ψ.source ∈ comap φ (𝓝 (φ x)))
  filter_upwards [hψ', hW] with u hu huW
  rintro ⟨y, rfl⟩
  have hy : y ∈ Ψ.source := hWs huW
  rw [hu, Function.comp_apply, show π (φ y) = Ψ y from hΨ hy]
  exact congrArg φ (Ψ.left_inv hy)

/-- A framed function on an embedded manifold is locally the restriction of a smooth function. -/
theorem FramedFunctionOn.exists_contDiff {S : Set V} (F : FramedFunctionOn m S) (b : S) :
    ∃ g : V → ℝ, ContDiff ℝ ∞ g ∧ ∀ᶠ u in 𝓝 b.1, ∀ h : u ∈ S, F.toFun ⟨u, h⟩ = g u := by
  obtain ⟨φ, G, h1, h2, h3, h4, -⟩ := F.exists_framedFunction b
  obtain ⟨ψ, hψ, h5⟩ := exists_inverse_of_isSmoothEmbedding h1 0
  rw [h2] at h5
  refine ⟨G.toFun ∘ ψ, G.toFun.contMDiff.contDiff.comp hψ, ?_⟩
  filter_upwards [h3, h5] with u hu hu' h
  have h6 := hu' (hu.1 h)
  rw [Function.comp_apply, ← h4 (ψ u) (by rwa [h6])]
  congr 2
  exact h6.symm

/-- Framed functions on an embedded manifold are continuous. -/
theorem FramedFunctionOn.continuous {S : Set V} (F : FramedFunctionOn m S) :
    Continuous F.toFun := by
  refine continuous_iff_continuousAt.2 fun b => ?_
  obtain ⟨g, hg, h⟩ := F.exists_contDiff b
  refine (hg.continuous.comp continuous_subtype_val).continuousAt.congr ?_
  filter_upwards [continuous_subtype_val.continuousAt.eventually h] with u hu using (hu u.2).symm

end Smooth

section Extremal

variable {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ} {x : EuclideanSpace ℝ (Fin m)}

/-- At a birth-death point the function takes greater and smaller values near the point. -/
theorem exists_lt_and_gt_of_isBirthDeathPoint {j : ℕ} (h : IsBirthDeathPoint (𝓡 m) f x j) :
    (∃ᶠ y in 𝓝 x, f y < f x) ∧ ∃ᶠ y in 𝓝 x, f x < f y := by
  obtain ⟨n, e, ψ, hs, h0, -, hf⟩ := h
  have h1 : Continuous fun t : ℝ => t • e (Fin.last n) := continuous_id.smul continuous_const
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, t • e (Fin.last n) ∈ ψ.target :=
    h1.continuousAt (ψ.open_target.mem_nhds ((zero_smul ℝ (e (Fin.last n))).symm ▸ h0 ▸
      ψ.map_source hs))
  have h3 : Tendsto (fun t : ℝ => ψ.symm (t • e (Fin.last n))) (𝓝 0) (𝓝 x) := by
    have h4 := (ψ.symm.contMDiffOn.contDiffOn.continuousOn.continuousAt
      (ψ.open_target.mem_nhds (ψ.map_source hs))).tendsto
    rw [show ψ.symm (ψ x) = x from ψ.left_inv hs, h0] at h4
    have h5 := h1.continuousAt (x := 0)
    rw [ContinuousAt, zero_smul] at h5
    exact h4.comp h5
  have h4 : ∀ᶠ t : ℝ in 𝓝 0, f (ψ.symm (t • e (Fin.last n))) = f x + t ^ 3 := by
    filter_upwards [h2] with t ht
    have h5 := hf _ (ψ.map_target ht)
    rw [ψ.right_inv ht] at h5
    exact h5.trans (by simp [birthDeathNormalForm, morseNormalForm])
  have hneg : ∀ᶠ t : ℝ in 𝓝[<] 0, f (ψ.symm (t • e (Fin.last n))) < f x := by
    filter_upwards [h4.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
    exact ht.trans_lt (add_lt_of_neg_right _ (Odd.pow_neg (by decide : Odd 3) ht'))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, f x < f (ψ.symm (t • e (Fin.last n))) := by
    filter_upwards [h4.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
    exact (lt_add_of_pos_right _ (pow_pos ht' 3)).trans_eq ht.symm
  exact ⟨h3.frequently (hneg.frequently.filter_mono nhdsWithin_le_nhds),
    h3.frequently (hpos.frequently.filter_mono nhdsWithin_le_nhds)⟩

/-- At a local maximum the Hessian is nonpositive. -/
theorem fderiv_fderiv_nonpos_of_isLocalMax (hf : ContDiff ℝ ∞ f) (h : IsLocalMax f x)
    (u : EuclideanSpace ℝ (Fin m)) : fderiv ℝ (fderiv ℝ f) x u u ≤ 0 := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • u) u t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const u).const_add x
  have h2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (x + t • u)) (fderiv ℝ f (x + t • u) u) t :=
    fun t => (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (h1 t)
  have h3 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_cast)).differentiable one_ne_zero
  have h4 : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • u) u) (fderiv ℝ (fderiv ℝ f) x u u) 0 := by
    have h5 := (h3 (x + (0 : ℝ) • u)).hasFDerivAt.comp_hasDerivAt 0 (h1 0)
    rw [zero_smul, add_zero] at h5
    exact h5.clm_apply (hasDerivAt_const 0 u) |>.congr_deriv (by simp)
  have h5 : IsLocalMax (fun t : ℝ => f (x + t • u)) 0 := by
    have h6 := (h1 0).continuousAt.tendsto
    rw [zero_smul, add_zero] at h6
    filter_upwards [h6.eventually h] with t ht
    simpa using ht
  exact (h5.eq_zero_and_nonpos_of_hasDerivAt (Eventually.of_forall h2) h4).2

/-- At a nondegenerate local maximum the index is the dimension. -/
theorem morseIndex_eq_of_isLocalMax {g : C^∞⟮𝓡 m, EuclideanSpace ℝ (Fin m); 𝓘(ℝ), ℝ⟯}
    (hg : IsNondegenerateCriticalPoint (𝓡 m) g x) (h : IsLocalMax g x) :
    morseIndex (𝓡 m) g x = m := by
  have hf := g.contMDiff.contDiff
  obtain ⟨-, h1⟩ := (isNondegenerateCriticalPoint_iff_fderiv_ne _ _).1 hg
  have h2 := fderiv_fderiv_nonpos_of_isLocalMax hf h
  have hsymm : IsSymmSndFDerivAt ℝ g x :=
    (hf.of_le (show (2 : ℕ∞ω) ≤ ∞ by norm_cast)).contDiffAt.isSymmSndFDerivAt (by simp)
  rw [morseIndex_eq_morseIndexB, morseIndex_eq_finrank_of_neg BoundarylessManifold.isInteriorPoint
    fun u hu => ?_, finrank_euclideanSpace_fin]
  rw [chartHessian_eq_fderiv_fderiv]
  refine (h2 u).lt_of_ne fun h0 => ?_
  obtain ⟨v, hv⟩ := h1 u hu
  have h3 : ∀ t : ℝ, 2 * t * fderiv ℝ (fderiv ℝ g) x u v +
      t ^ 2 * fderiv ℝ (fderiv ℝ g) x v v ≤ 0 := fun t => by
    refine (le_of_eq ?_).trans (h2 (u + t • v))
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsymm.eq v u, h0]
    ring
  have h4 := h2 v
  set a := fderiv ℝ (fderiv ℝ g) x u v
  set b := fderiv ℝ (fderiv ℝ g) x v v
  have h5 : 0 < 1 - b := by linarith
  have h6 : 2 * (a / (1 - b)) * a + (a / (1 - b)) ^ 2 * b = a ^ 2 * (2 - b) / (1 - b) ^ 2 := by
    field_simp
    ring
  have h7 : 0 < 2 - b := by linarith
  exact (h6 ▸ h3 (a / (1 - b))).not_gt (by positivity)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set V}

/-- What the values of the function satisfy near `b` they satisfy in local coordinates. -/
theorem IsFramedCoordinateSystem.eventually {f : S → ℝ} {b : S} {v : ℕ → V}
    {φ : EuclideanSpace ℝ (Fin m) → V} {G : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m))}
    (h : IsFramedCoordinateSystem f b v φ G) {p : ℝ → ℝ → Prop}
    (hp : ∀ᶠ u in 𝓝 b, p (f b) (f u)) : ∀ᶠ x in 𝓝 0, p (G.toFun 0) (G.toFun x) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  have h5 : f b = G.toFun 0 := by
    rw [← h4 0 (h2 ▸ b.2)]
    exact congrArg f (Subtype.ext h2.symm)
  rw [nhds_subtype_eq_comap, eventually_comap, ← h2] at hp
  rw [← h2] at h3
  filter_upwards [h1.contMDiff.continuous.continuousAt.eventually (hp.and h3)] with x hx
  have h6 := hx.2.2 (mem_range_self x)
  exact h4 x h6 ▸ h5 ▸ hx.1 ⟨φ x, h6⟩ rfl

namespace FramedFunctionOn

variable {F : FramedFunctionOn m S} {k : ℤ} (hF : F.IsOfClass {G | G.IsKTypical k}) {b : S}

include hF

/-- A `k`-typical framed function with a local minimum has `k ≥ 0`. -/
theorem nonneg_of_isLocalMin (h : IsLocalMin F.toFun b) : 0 ≤ k := by
  obtain ⟨φ, G, hG, h1⟩ := hF b
  have h2 : IsLocalMin G.toFun 0 := h1.eventually h
  have h3 : ¬ IsRegularPoint (𝓡 m) 𝓘(ℝ) G.toFun 0 := by
    rw [isRegularPoint_iff_fderiv_ne_zero (G.toFun.contMDiff.contDiff.differentiable (by simp) _),
      not_not]
    exact h2.fderiv_eq_zero
  rcases hG 0 h3 with ⟨-, h4⟩ | ⟨j, h4, -⟩ <;> omega

/-- A `k`-typical framed function on an `m`-manifold with a local maximum has `k ≥ m`. -/
theorem le_of_isLocalMax (h : IsLocalMax F.toFun b) : (m : ℤ) ≤ k := by
  obtain ⟨φ, G, hG, h1⟩ := hF b
  have h2 : IsLocalMax G.toFun 0 := h1.eventually (p := fun s t => t ≤ s) h
  have h3 : ¬ IsRegularPoint (𝓡 m) 𝓘(ℝ) G.toFun 0 := by
    rw [isRegularPoint_iff_fderiv_ne_zero (G.toFun.contMDiff.contDiff.differentiable (by simp) _),
      not_not]
    exact h2.fderiv_eq_zero
  rcases hG 0 h3 with ⟨h4, h5⟩ | ⟨j, -, h4⟩
  · rwa [morseIndex_eq_of_isLocalMax h4 h2] at h5
  · exact ((exists_lt_and_gt_of_isBirthDeathPoint h4).2.and_eventually h2).exists.elim
      fun y hy => absurd hy.1 hy.2.not_gt

end FramedFunctionOn

end Extremal

end Published5
