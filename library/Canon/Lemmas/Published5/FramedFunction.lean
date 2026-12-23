/-
Critical points of framed functions on vector spaces, and their behaviour under local
diffeomorphisms.
-/
import Canon.Geometry.Manifold.Bordism.FramedFunction
import Canon.Lemmas.Analysis.SecondDerivative
import Canon.Lemmas.Export.Manifold.DiagonalQuadratic
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph

/-!
# Critical points of framed functions on vector spaces

The notions with which `Manifold.FramedFunction` is defined are read on a vector space as notions of
calculus, and carried along local diffeomorphisms.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

section VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a vector space the Hessian is the second derivative. -/
theorem hessian_eq_fderiv (f : E → ℝ) (x : E) :
    hessian 𝓘(ℝ, E) f x = fderiv ℝ (fderiv ℝ f) x := by
  simp only [hessian, writtenInExtChartAt, extChartAt_model_space_eq_id, modelWithCornersSelf_coe,
    range_id, fderivWithin_univ, PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_def,
    id]

/-- On a vector space the second derivative in a chart is the second derivative. -/
theorem secondDerivInChart_eq_fderiv (f : E → ℝ) (x : E) :
    secondDerivInChart 𝓘(ℝ, E) f x = fderiv ℝ (fderiv ℝ f) x := by
  simp only [secondDerivInChart, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_def, id]

/-- A point of a vector space is regular for a differentiable real function if and only if the
derivative does not vanish there. -/
theorem isRegularPoint_iff_fderiv_ne_zero {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) :
    IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ) f x ↔ fderiv ℝ f x ≠ 0 := by
  unfold IsRegularPoint
  rw [mfderiv_eq_fderiv]
  refine ⟨fun h h0 => ?_, fun h => ⟨hf.mdifferentiableAt, ?_⟩⟩
  · obtain ⟨v, hv⟩ := h.2 (1 : ℝ)
    rw [h0] at hv
    exact one_ne_zero (α := ℝ) hv.symm
  · exact LinearMap.surjective (f := (fderiv ℝ f x).toLinearMap) fun h0 =>
      h (ContinuousLinearMap.ext fun v => congrArg (fun L : E →ₗ[ℝ] ℝ => L v) h0)

/-- A point of a vector space is a nondegenerate critical point of a smooth function if and only if
the derivative vanishes there and the second derivative is nondegenerate. -/
theorem isNondegenerateCriticalPoint_iff_fderiv_ne [FiniteDimensional ℝ E]
    (f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ), ℝ⟯) (x : E) :
    IsNondegenerateCriticalPoint 𝓘(ℝ, E) f x ↔ fderiv ℝ f x = 0 ∧
      ∀ u : E, u ≠ 0 → ∃ v : E, fderiv ℝ (fderiv ℝ f) x u v ≠ 0 := by
  have hdual : Module.finrank ℝ E ≤ Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ),
      Subspace.dual_finrank_eq]
  have hrank : (hessian 𝓘(ℝ, E) f x : E →ₗ[ℝ] E →L[ℝ] ℝ) ∈
      LinearMap.corankLocus ℝ E (E →L[ℝ] ℝ) 0 ↔
        ∀ u : E, u ≠ 0 → ∃ v : E, fderiv ℝ (fderiv ℝ f) x u v ≠ 0 := by
    have h := LinearMap.finrank_range_add_finrank_ker
      (hessian 𝓘(ℝ, E) f x : E →ₗ[ℝ] E →L[ℝ] ℝ)
    change Module.finrank ℝ (LinearMap.range (hessian 𝓘(ℝ, E) f x : E →ₗ[ℝ] E →L[ℝ] ℝ)) + 0 =
      min (Module.finrank ℝ E) (Module.finrank ℝ (E →L[ℝ] ℝ)) ↔ _
    rw [min_eq_left hdual, add_zero, ← h, left_eq_add, Submodule.finrank_eq_zero,
      LinearMap.ker_eq_bot', hessian_eq_fderiv]
    refine ⟨fun h u hu => ?_, fun h u hu => ?_⟩
    · by_contra hv
      exact hu (h u (ContinuousLinearMap.ext fun v => by_contra fun hne => hv ⟨v, hne⟩))
    · by_contra hne
      obtain ⟨v, hv⟩ := h u hne
      exact hv (congrArg (fun L : E →L[ℝ] ℝ => L v) hu)
  have hcrit : jet 𝓘(ℝ, E) 𝓘(ℝ) 2 f x ∈ JetSpace.corankStratum 𝓘(ℝ, E) E one_le_two 1 ↔
      fderiv ℝ f x = 0 := by
    have hr : ∀ ℓ : E →L[ℝ] ℝ,
        Module.finrank ℝ (LinearMap.range (ℓ : E →ₗ[ℝ] ℝ)) + 1 = 1 ↔ ℓ = 0 := by
      intro ℓ
      rw [Nat.add_eq_right, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
      exact ⟨fun h => ContinuousLinearMap.coe_injective (h.trans rfl), fun h => by rw [h]; rfl⟩
    rw [← mfderiv_eq_fderiv]
    exact hr (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x)
  exact ⟨fun ⟨h, h'⟩ => ⟨hcrit.1 h, hrank.1 h'⟩, fun h => ⟨hcrit.2 h.1, hrank.2 h.2⟩⟩

/-- On a finite-dimensional vector space the two notions of the index of a function agree. -/
theorem morseIndex_eq_morseIndexB [FiniteDimensional ℝ E] (f : E → ℝ) (x : E) :
    morseIndex 𝓘(ℝ, E) f x = morseIndexB 𝓘(ℝ, E) f x := by
  rw [morseIndex_eq_sSup_of_isInteriorPoint f BoundarylessManifold.isInteriorPoint, morseIndex,
    secondDerivInChart_eq_fderiv, chartHessian_eq_fderiv_fderiv]
  congr 1
  ext n
  exact ⟨fun h => ⟨by obtain ⟨V, rfl, -⟩ := h; exact V.finrank_le, h⟩, fun h => h.2⟩

theorem contDiff_birthDeathNormalForm (n m : ℕ) : ContDiff ℝ ∞ (birthDeathNormalForm n m) := by
  refine ContDiff.add (ContDiff.sum fun i _ => ?_) ((contDiff_apply ℝ ℝ (Fin.last n)).pow 3)
  split_ifs
  · exact ((contDiff_apply ℝ ℝ i.castSucc).pow 2).neg
  · exact (contDiff_apply ℝ ℝ i.castSucc).pow 2

/-- The differential of the birth-death normal form on the axis of the cubic term. -/
theorem fderiv_birthDeathNormalForm (n m : ℕ) (t : ℝ) :
    fderiv ℝ (birthDeathNormalForm n m) (Pi.single (Fin.last n) t) =
      (3 * t ^ 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
        (Fin.last n) := by
  have hp : ∀ i : Fin n, HasFDerivAt (fun x : Fin (n + 1) → ℝ => x i.castSucc ^ 2)
      (0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (Pi.single (Fin.last n) t) := by
    intro i
    have h := (hasFDerivAt_apply (𝕜 := ℝ) i.castSucc
      (Pi.single (Fin.last n) t : Fin (n + 1) → ℝ)).pow 2
    simpa [(Fin.castSucc_lt_last i).ne] using h
  have hs : HasFDerivAt (fun x : Fin (n + 1) → ℝ => ∑ i : Fin n,
      if (i : ℕ) < m then -x i.castSucc ^ 2 else x i.castSucc ^ 2)
      (∑ _i : Fin n, (0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ)) (Pi.single (Fin.last n) t) := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    split_ifs
    · exact (neg_zero (G := (Fin (n + 1) → ℝ) →L[ℝ] ℝ)) ▸ (hp i).neg
    · exact hp i
  refine (HasFDerivAt.congr_fderiv (hs.add ((hasFDerivAt_apply (𝕜 := ℝ) (Fin.last n)
    (Pi.single (Fin.last n) t : Fin (n + 1) → ℝ)).pow 3)) ?_).fderiv
  simp

/-- The second derivative of the birth-death normal form at the origin vanishes on the axis of the
cubic term. -/
theorem fderiv_fderiv_birthDeathNormalForm (n m : ℕ) :
    fderiv ℝ (fderiv ℝ (birthDeathNormalForm n m)) 0 (Pi.single (Fin.last n) 1) = 0 := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ (birthDeathNormalForm n m)) (0 : Fin (n + 1) → ℝ) :=
    ((contDiff_birthDeathNormalForm n m).fderiv_right (m := 1) (by norm_cast)).differentiable
      (by simp) 0
  have h2 : HasDerivAt (fun t : ℝ => t • (Pi.single (Fin.last n) 1 : Fin (n + 1) → ℝ))
      (Pi.single (Fin.last n) 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (Fin.last n) 1 : Fin (n + 1) → ℝ)
  have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ (birthDeathNormalForm n m)
      (t • (Pi.single (Fin.last n) 1 : Fin (n + 1) → ℝ)))
      (fderiv ℝ (fderiv ℝ (birthDeathNormalForm n m)) 0 (Pi.single (Fin.last n) 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [zero_smul]; exact h1.hasFDerivAt) h2
  have h4 : HasDerivAt (fun t : ℝ => fderiv ℝ (birthDeathNormalForm n m)
      (t • (Pi.single (Fin.last n) 1 : Fin (n + 1) → ℝ))) 0 0 := by
    have h5 : ∀ t : ℝ, t • (Pi.single (Fin.last n) 1 : Fin (n + 1) → ℝ) =
        Pi.single (Fin.last n) t := fun t => by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    simp_rw [h5, fderiv_birthDeathNormalForm]
    simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul 3).smul_const
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) (Fin.last n))
  exact h3.unique h4

/-- A birth-death point is critical. -/
theorem fderiv_eq_zero_of_isBirthDeathPoint {f : E → ℝ} {b : E} {m : ℕ}
    (h : IsBirthDeathPoint 𝓘(ℝ, E) f b m) : fderiv ℝ f b = 0 := by
  obtain ⟨n, e, φ, hs, h0, -, hf⟩ := h
  have : FiniteDimensional ℝ E := Module.Finite.of_basis e
  have h1 : HasFDerivAt φ (fderiv ℝ φ b) b :=
    (φ.mdifferentiableAt (by simp) hs).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fun y => birthDeathNormalForm n m (e.equivFunL (φ y)))
      ((0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ).comp
        ((e.equivFunL : E →L[ℝ] Fin (n + 1) → ℝ).comp (fderiv ℝ φ b))) b := by
    have h3 : HasFDerivAt (birthDeathNormalForm n m) (0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ)
        (e.equivFunL (φ b)) := by
      rw [h0, map_zero]
      have h4 := fderiv_birthDeathNormalForm n m 0
      rw [Pi.single_zero, zero_pow two_ne_zero, mul_zero, zero_smul] at h4
      exact h4 ▸ ((contDiff_birthDeathNormalForm n m).differentiable (by simp) 0).hasFDerivAt
    exact h3.comp b (e.equivFunL.hasFDerivAt.comp b h1)
  have h3 : f =ᶠ[𝓝 b] fun y => f b + birthDeathNormalForm n m (e.equivFunL (φ y)) := by
    filter_upwards [φ.open_source.mem_nhds hs] with y hy using hf y hy
  rw [h3.fderiv_eq, (h2.const_add (f b)).fderiv, ContinuousLinearMap.zero_comp]

end VectorSpace

section LocalDiffeomorphism

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → ℝ} {g : F → ℝ} {p : E} {Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞}

/-- The relation `f = g ∘ Φ` near `p` is symmetric. -/
theorem eventuallyEq_comp_symm (hp : p ∈ Φ.source) (h : f =ᶠ[𝓝 p] g ∘ Φ) :
    g =ᶠ[𝓝 (Φ p)] f ∘ Φ.symm := by
  have h1 : Tendsto Φ.symm (𝓝 (Φ p)) (𝓝 p) := by
    have h2 := Φ.toOpenPartialHomeomorph.symm.continuousAt (x := Φ p)
      (Φ.toOpenPartialHomeomorph.map_source hp)
    have h3 : Φ.toOpenPartialHomeomorph.symm (Φ p) = p := Φ.toOpenPartialHomeomorph.left_inv hp
    rw [ContinuousAt, h3] at h2
    exact h2
  filter_upwards [h1.eventually h, Φ.open_target.mem_nhds (Φ.map_source hp)] with y hy hyt
  rw [Function.comp_apply, hy, Function.comp_apply]
  exact congrArg g (Φ.right_inv hyt).symm

/-- The derivative of a partial diffeomorphism is bijective. -/
theorem bijective_fderiv_partialDiffeomorph (hp : p ∈ Φ.source) :
    Function.Bijective (fderiv ℝ Φ p) := by
  have h := ((Φ.isLocalDiffeomorphAt _ _ _ hp).mfderivToContinuousLinearEquiv (by simp)).bijective
  rw [← mfderiv_eq_fderiv]
  exact h

variable (hp : p ∈ Φ.source) (h : f =ᶠ[𝓝 p] g ∘ Φ)

include hp h

/-- The derivative of `f = g ∘ Φ` vanishes at `p` if and only if that of `g` vanishes at `Φ p`. -/
theorem fderiv_eq_zero_iff_of_partialDiffeomorph (hg : DifferentiableAt ℝ g (Φ p)) :
    fderiv ℝ f p = 0 ↔ fderiv ℝ g (Φ p) = 0 := by
  have hΦ : DifferentiableAt ℝ Φ p := (Φ.mdifferentiableAt (by simp) hp).differentiableAt
  rw [h.fderiv_eq, fderiv_comp p hg hΦ]
  refine ⟨fun h0 => ContinuousLinearMap.ext fun w => ?_, fun h0 => by
    rw [h0, ContinuousLinearMap.zero_comp]⟩
  obtain ⟨v, rfl⟩ := (bijective_fderiv_partialDiffeomorph hp).2 w
  exact congrArg (fun L : E →L[ℝ] ℝ => L v) h0

/-- The second derivative of `f = g ∘ Φ` at a critical point. -/
theorem fderiv_fderiv_of_partialDiffeomorph (hg : ContDiffAt ℝ 2 g (Φ p))
    (h0 : fderiv ℝ g (Φ p) = 0) (u v : E) : fderiv ℝ (fderiv ℝ f) p u v =
      fderiv ℝ (fderiv ℝ g) (Φ p) (fderiv ℝ Φ p u) (fderiv ℝ Φ p v) := by
  have hΦ : ContDiffAt ℝ 2 Φ p :=
    ((Φ.contMDiffOn.contDiffOn.contDiffAt (Φ.open_source.mem_nhds hp))).of_le (by norm_cast)
  rw [h.fderiv.fderiv_eq, SecondDerivative.fderiv_fderiv_comp hΦ hg h0]

/-- The index of `f = g ∘ Φ` at a critical point is that of `g`. -/
theorem morseIndex_of_partialDiffeomorph (hg : ContDiffAt ℝ 2 g (Φ p))
    (h0 : fderiv ℝ g (Φ p) = 0) :
    morseIndex 𝓘(ℝ, E) f p = morseIndex 𝓘(ℝ, F) g (Φ p) := by
  let L : E ≃ₗ[ℝ] F := LinearEquiv.ofBijective (fderiv ℝ Φ p).toLinearMap
    (bijective_fderiv_partialDiffeomorph hp)
  have hL : ∀ u v, fderiv ℝ (fderiv ℝ f) p u v = fderiv ℝ (fderiv ℝ g) (Φ p) (L u) (L v) :=
    fderiv_fderiv_of_partialDiffeomorph hp h hg h0
  unfold morseIndex
  simp only [secondDerivInChart_eq_fderiv]
  congr 1
  ext n
  constructor
  · rintro ⟨V, hV, hn⟩
    refine ⟨V.map (L : E →ₗ[ℝ] F), by rw [LinearEquiv.finrank_map_eq, hV], ?_⟩
    rintro _ ⟨v, hv, rfl⟩ hv0
    have h1 := hn v hv fun h1 => hv0 (by rw [h1, map_zero])
    rwa [hL] at h1
  · rintro ⟨V, hV, hn⟩
    refine ⟨V.map (L.symm : F →ₗ[ℝ] E), by rw [LinearEquiv.finrank_map_eq, hV], ?_⟩
    rintro _ ⟨v, hv, rfl⟩ hv0
    have h1 := hn v hv fun h1 => hv0 (by rw [h1, map_zero])
    rw [hL]
    simpa using h1

/-- A birth-death point of `g` gives one of `f = g ∘ Φ`, of the same index. -/
theorem isBirthDeathPoint_of_partialDiffeomorph {m : ℕ}
    (hm : IsBirthDeathPoint 𝓘(ℝ, F) g (Φ p) m) : IsBirthDeathPoint 𝓘(ℝ, E) f p m := by
  obtain ⟨n, e, φ, hs, h0, hmn, hφ⟩ := hm
  have : FiniteDimensional ℝ F := Module.Finite.of_basis e
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 h
  let L₀ : E ≃ₗ[ℝ] F := LinearEquiv.ofBijective (fderiv ℝ Φ p).toLinearMap
    (bijective_fderiv_partialDiffeomorph hp)
  have : FiniteDimensional ℝ E := Module.Finite.of_basis (e.map L₀.symm)
  let L : E ≃L[ℝ] F := L₀.toContinuousLinearEquiv
  let ι : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
    { toPartialEquiv := PartialEquiv.ofSet U
      open_source := hUo
      open_target := hUo
      contMDiffOn_toFun := contMDiffOn_id
      contMDiffOn_invFun := contMDiffOn_id }
  refine ⟨n, e.map L₀.symm, ι.trans (Φ.trans (φ.trans L.symm.toDiffeomorph.toPartialDiffeomorph)),
    ⟨hpU, hp, hs, trivial⟩, ?_, hmn, ?_⟩
  · change L.symm (φ (Φ p)) = 0
    rw [h0, map_zero]
  · rintro y ⟨hyU, hy, hys, -⟩
    rw [hU y hyU, hU p hpU]
    change g (Φ y) = g (Φ p) + birthDeathNormalForm n m ((e.map L₀.symm).repr (L.symm (φ (Φ y))))
    rw [show g (Φ y) = _ from hφ _ hys]
    congr 3
    change _ = e.repr (L₀ (L₀.symm (φ (Φ y))))
    rw [L₀.apply_symm_apply]

end LocalDiffeomorphism

/-- A birth-death point is not a nondegenerate critical point: its second derivative vanishes in the
direction of the cubic term. -/
theorem not_isNondegenerateCriticalPoint_of_isBirthDeathPoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ), ℝ⟯} {b : E} {m : ℕ}
    (h : IsBirthDeathPoint 𝓘(ℝ, E) f b m) : ¬ IsNondegenerateCriticalPoint 𝓘(ℝ, E) f b := by
  obtain ⟨n, e, φ, hs, h0, -, hf⟩ := h
  let Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, Fin (n + 1) → ℝ) E (Fin (n + 1) → ℝ) ∞ :=
    φ.trans e.equivFunL.toDiffeomorph.toPartialDiffeomorph
  have hb : b ∈ Φ.source := ⟨hs, trivial⟩
  have hΦ0 : Φ b = 0 := by
    change e.equivFunL (φ b) = 0
    rw [h0, map_zero]
  have hev : f =ᶠ[𝓝 b] (fun x => f b + birthDeathNormalForm n m x) ∘ Φ := by
    filter_upwards [φ.open_source.mem_nhds hs] with y hy using hf y hy
  rw [isNondegenerateCriticalPoint_iff_fderiv_ne]
  rintro ⟨-, hnd⟩
  obtain ⟨u, hu⟩ := (bijective_fderiv_partialDiffeomorph hb).2 (Pi.single (Fin.last n) 1)
  have hc : ContDiff ℝ ∞ fun x => f b + birthDeathNormalForm n m x :=
    contDiff_const.add (contDiff_birthDeathNormalForm n m)
  have hd : fderiv ℝ (fun x => f b + birthDeathNormalForm n m x) =
      fderiv ℝ (birthDeathNormalForm n m) := funext fun x => fderiv_const_add _
  have hcrit : fderiv ℝ (fun x => f b + birthDeathNormalForm n m x) (Φ b) = 0 := by
    have h4 := fderiv_birthDeathNormalForm n m 0
    rw [Pi.single_zero, zero_pow two_ne_zero, mul_zero, zero_smul] at h4
    rw [hd, hΦ0, h4]
  obtain ⟨v, hv⟩ := hnd u fun h => by
    rw [h, map_zero] at hu
    exact one_ne_zero (α := ℝ) (by simpa using (congrFun hu (Fin.last n)).symm)
  rw [fderiv_fderiv_of_partialDiffeomorph hb hev (hc.of_le (by norm_cast)).contDiffAt hcrit, hu, hd,
    hΦ0, fderiv_fderiv_birthDeathNormalForm] at hv
  exact hv rfl

section GeneralizedMorse

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ), ℝ⟯} {g : C^∞⟮𝓘(ℝ, F), F; 𝓘(ℝ), ℝ⟯} {p : E}
  {Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A point is critical for `f = g ∘ Φ` if and only if its image is critical for `g`. -/
theorem isRegularPoint_iff_of_partialDiffeomorph (hp : p ∈ Φ.source) (h : f =ᶠ[𝓝 p] g ∘ Φ) :
    IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ) f p ↔ IsRegularPoint 𝓘(ℝ, F) 𝓘(ℝ) g (Φ p) := by
  rw [isRegularPoint_iff_fderiv_ne_zero (f.contMDiff.contDiff.differentiable (by simp) _),
    isRegularPoint_iff_fderiv_ne_zero (g.contMDiff.contDiff.differentiable (by simp) _)]
  exact (fderiv_eq_zero_iff_of_partialDiffeomorph hp h
    (g.contMDiff.contDiff.differentiable (by simp) _)).not

/-- A nondegenerate critical point of `g` gives one of `f = g ∘ Φ`. -/
theorem isNondegenerateCriticalPoint_of_partialDiffeomorph (hp : p ∈ Φ.source)
    (h : f =ᶠ[𝓝 p] g ∘ Φ) (hn : IsNondegenerateCriticalPoint 𝓘(ℝ, F) g (Φ p)) :
    IsNondegenerateCriticalPoint 𝓘(ℝ, E) f p := by
  rw [isNondegenerateCriticalPoint_iff_fderiv_ne] at hn ⊢
  refine ⟨(fderiv_eq_zero_iff_of_partialDiffeomorph hp h
    (g.contMDiff.contDiff.differentiable (by simp) _)).2 hn.1, fun u hu => ?_⟩
  obtain ⟨w, hw⟩ := hn.2 (fderiv ℝ Φ p u) fun h0 => hu
    ((bijective_fderiv_partialDiffeomorph hp).1 (h0.trans (map_zero _).symm))
  obtain ⟨v, rfl⟩ := (bijective_fderiv_partialDiffeomorph hp).2 w
  exact ⟨v, by rwa [fderiv_fderiv_of_partialDiffeomorph hp h
    (g.contMDiff.contDiff.of_le (by norm_cast)).contDiffAt hn.1]⟩

/-- The condition of a generalised Morse function at a point, for `f = g ∘ Φ`. -/
theorem isGeneralizedMorse_of_partialDiffeomorph (hp : p ∈ Φ.source) (h : f =ᶠ[𝓝 p] g ∘ Φ)
    (hg : IsGeneralizedMorseFunction 𝓘(ℝ, F) g) :
    IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ) f p ∨ (𝓘(ℝ, E).IsInteriorPoint p ∧
      (IsNondegenerateCriticalPoint 𝓘(ℝ, E) f p ∨ ∃ m, IsBirthDeathPoint 𝓘(ℝ, E) f p m)) := by
  rcases hg (Φ p) with h1 | ⟨-, h1 | ⟨m, h1⟩⟩
  · exact Or.inl ((isRegularPoint_iff_of_partialDiffeomorph hp h).2 h1)
  · exact Or.inr ⟨BoundarylessManifold.isInteriorPoint,
      Or.inl (isNondegenerateCriticalPoint_of_partialDiffeomorph hp h h1)⟩
  · exact Or.inr ⟨BoundarylessManifold.isInteriorPoint,
      Or.inr ⟨m, isBirthDeathPoint_of_partialDiffeomorph hp h h1⟩⟩

end GeneralizedMorse

namespace FramedFunction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The condition that a framed function is `k`-typical, at one point. -/
def IsKTypicalAt (G : FramedFunction 𝓘(ℝ, E) E) (k : ℤ) (b : E) : Prop :=
  ¬ IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ) G.toFun b →
    (IsNondegenerateCriticalPoint 𝓘(ℝ, E) G.toFun b ∧ (morseIndex 𝓘(ℝ, E) G.toFun b : ℤ) ≤ k) ∨
      ∃ m : ℕ, (m : ℤ) < k ∧ IsBirthDeathPoint 𝓘(ℝ, E) G.toFun b m

/-- The condition that a framed function is `k`-typical is carried along local diffeomorphisms. -/
theorem IsKTypicalAt.of_partialDiffeomorph {G : FramedFunction 𝓘(ℝ, E) E}
    {G' : FramedFunction 𝓘(ℝ, F) F} {k : ℤ} {p : E}
    {Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞} (hp : p ∈ Φ.source)
    (h : G.toFun =ᶠ[𝓝 p] G'.toFun ∘ Φ) (hk : G'.IsKTypicalAt k (Φ p)) : G.IsKTypicalAt k p := by
  have h2 : ContDiffAt ℝ 2 G'.toFun (Φ p) :=
    (G'.toFun.contMDiff.contDiff.of_le (by norm_cast)).contDiffAt
  intro hr
  rw [isRegularPoint_iff_of_partialDiffeomorph hp h] at hr
  have h0 : fderiv ℝ G'.toFun (Φ p) = 0 := by
    rwa [isRegularPoint_iff_fderiv_ne_zero
      (G'.toFun.contMDiff.contDiff.differentiable (by simp) _), not_not] at hr
  rcases hk hr with ⟨hn, hi⟩ | ⟨m, hm, hb⟩
  · exact Or.inl ⟨isNondegenerateCriticalPoint_of_partialDiffeomorph hp h hn,
      by rwa [morseIndex_of_partialDiffeomorph hp h h2 h0]⟩
  · exact Or.inr ⟨m, hm, isBirthDeathPoint_of_partialDiffeomorph hp h hb⟩

variable (y : E)

/-- The translation by a vector, as a partial diffeomorphism. -/
def translation : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ where
  toPartialEquiv := (Equiv.addLeft y).toPartialEquiv
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := (contDiff_const.add contDiff_id).contMDiff.contMDiffOn
  contMDiffOn_invFun := (contDiff_const.add contDiff_id).contMDiff.contMDiffOn

omit [FiniteDimensional ℝ E] in
theorem fderiv_translation (x : E) : fderiv ℝ (translation y) x = ContinuousLinearMap.id ℝ E :=
  ((hasFDerivAt_id x).const_add y).fderiv

variable (G : FramedFunction 𝓘(ℝ, E) E)

/-- The function `x ↦ G (y + x)`. -/
def translateFun : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun x => G.toFun (y + x),
    (G.toFun.contMDiff.contDiff.comp (contDiff_const.add contDiff_id)).contMDiff⟩

theorem translateFun_eventuallyEq (x : E) :
    G.translateFun y =ᶠ[𝓝 x] G.toFun ∘ translation y :=
  Eventually.of_forall fun _ => rfl

theorem isRegularPoint_translateFun_iff {x : E} :
    IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ) (G.translateFun y) x ↔
      IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ) G.toFun (y + x) := by
  rw [isRegularPoint_iff_fderiv_ne_zero
      ((G.translateFun y).contMDiff.contDiff.differentiable (by simp) x),
    isRegularPoint_iff_fderiv_ne_zero (G.toFun.contMDiff.contDiff.differentiable (by simp) _)]
  exact (fderiv_eq_zero_iff_of_partialDiffeomorph (Φ := translation y) (mem_univ x)
    (G.translateFun_eventuallyEq y x) (G.toFun.contMDiff.contDiff.differentiable (by simp) _)).not

variable {x : E}

theorem fderiv_eq_zero_of_not_isRegularPoint (h : ¬ IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ) G.toFun x) :
    fderiv ℝ G.toFun x = 0 := by
  rwa [isRegularPoint_iff_fderiv_ne_zero (G.toFun.contMDiff.contDiff.differentiable (by simp) _),
    not_not] at h

theorem morseIndex_translateFun (h : ¬ IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ) G.toFun (y + x)) :
    morseIndex 𝓘(ℝ, E) (G.translateFun y) x = morseIndex 𝓘(ℝ, E) G.toFun (y + x) :=
  morseIndex_of_partialDiffeomorph (Φ := translation y) (mem_univ x)
    (G.translateFun_eventuallyEq y x)
    (G.toFun.contMDiff.contDiff.of_le (by norm_cast)).contDiffAt
    (G.fderiv_eq_zero_of_not_isRegularPoint h)

theorem hessian_translateFun (h : ¬ IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ) G.toFun (y + x)) (u v : E) :
    hessian 𝓘(ℝ, E) (G.translateFun y) x u v = hessian 𝓘(ℝ, E) G.toFun (y + x) u v := by
  have h1 := fderiv_fderiv_of_partialDiffeomorph (Φ := translation y) (mem_univ x)
    (G.translateFun_eventuallyEq y x)
    (G.toFun.contMDiff.contDiff.of_le (by norm_cast)).contDiffAt
    (G.fderiv_eq_zero_of_not_isRegularPoint h) u v
  rw [hessian_eq_fderiv, hessian_eq_fderiv, h1, fderiv_translation]
  rfl

/-- The framed function `x ↦ G (y + x)`, with the framing of `G`. -/
def translate : FramedFunction 𝓘(ℝ, E) E where
  toFun := G.translateFun y
  isGeneralizedMorse x := isGeneralizedMorse_of_partialDiffeomorph (Φ := translation y)
    (mem_univ x) (G.translateFun_eventuallyEq y x) G.isGeneralizedMorse
  frame x hx i := G.frame (y + x) ((G.isRegularPoint_translateFun_iff y).not.1 hx)
    (Fin.cast (G.morseIndex_translateFun y ((G.isRegularPoint_translateFun_iff y).not.1 hx)) i)
  hessian_frame x hx i j := by
    rw [G.hessian_translateFun y ((G.isRegularPoint_translateFun_iff y).not.1 hx), G.hessian_frame]
    simp only [Fin.cast_inj]

/-- A translate of a `k`-typical framed function is `k`-typical. -/
theorem IsKTypical.translate {G : FramedFunction 𝓘(ℝ, E) E} {k : ℤ} (h : G.IsKTypical k) (y : E) :
    (G.translate y).IsKTypical k := fun x =>
  IsKTypicalAt.of_partialDiffeomorph (Φ := translation y) (G := G.translate y) (mem_univ x)
    (G.translateFun_eventuallyEq y x) (h _)

/-- A birth-death point of a translate comes from one of the framed function. -/
theorem isBirthDeathPoint_of_translate {G : FramedFunction 𝓘(ℝ, E) E} {y : E} {j : ℕ}
    (h : IsBirthDeathPoint 𝓘(ℝ, E) (G.translate y).toFun 0 j) :
    IsBirthDeathPoint 𝓘(ℝ, E) G.toFun y j := by
  refine isBirthDeathPoint_of_partialDiffeomorph (g := (G.translate y).toFun)
    (Φ := translation (-y))
    (mem_univ y) (Eventually.of_forall fun x => ?_) ?_
  · change G.toFun x = G.toFun (y + (-y + x))
    rw [add_neg_cancel_left]
  · change IsBirthDeathPoint 𝓘(ℝ, E) (G.translate y).toFun (-y + y) j
    rwa [neg_add_cancel]

/-- Every framed function is `k`-typical if `k` is at least the dimension. -/
theorem isKTypical_of_finrank_le (G : FramedFunction 𝓘(ℝ, E) E) {k : ℤ}
    (hk : (Module.finrank ℝ E : ℤ) ≤ k) : G.IsKTypical k := by
  intro x hx
  rcases G.isGeneralizedMorse x with h | ⟨-, h | ⟨j, h⟩⟩
  · exact (hx h).elim
  · refine Or.inl ⟨h, le_trans ?_ hk⟩
    rw [morseIndex_eq_morseIndexB]
    exact_mod_cast morseIndex_le_finrank _ _
  · refine Or.inr ⟨j, ?_, h⟩
    obtain ⟨n, e, -, -, -, hj, -⟩ := h
    have := Module.finrank_eq_card_basis e
    rw [Fintype.card_fin] at this
    omega

section FramingVector

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (G : FramedFunction 𝓘(ℝ, E) E) {x : E} {i : ℕ}

/-- The framing vectors at a critical point are those of the frame. -/
theorem framingVector_eq_frame (h : ¬ IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ) G.toFun x)
    (hi : i < morseIndex 𝓘(ℝ, E) G.toFun x) : G.framingVector x i = G.frame x h ⟨i, hi⟩ :=
  dif_pos ⟨h, hi⟩

/-- The other framing vectors are zero. -/
theorem framingVector_eq_zero (h : ¬ IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ) G.toFun x →
    ¬ i < morseIndex 𝓘(ℝ, E) G.toFun x) : G.framingVector x i = 0 :=
  dif_neg fun h' => h h'.1 h'.2

/-- The framing vectors at a critical point are orthogonal for the second derivative, and have
square `-2`. -/
theorem fderiv_fderiv_framingVector {j : ℕ} (h : ¬ IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ) G.toFun x)
    (hi : i < morseIndex 𝓘(ℝ, E) G.toFun x) (hj : j < morseIndex 𝓘(ℝ, E) G.toFun x) :
    fderiv ℝ (fderiv ℝ G.toFun) x (G.framingVector x i) (G.framingVector x j) =
      if i = j then -2 else 0 := by
  have h1 := G.hessian_frame x h ⟨i, hi⟩ ⟨j, hj⟩
  simp only [Fin.mk.injEq] at h1
  rw [← h1, ← hessian_eq_fderiv, ← G.framingVector_eq_frame h hi, ← G.framingVector_eq_frame h hj]

/-- The framing vectors of a translated framed function. -/
theorem framingVector_translate (y x : E) (i : ℕ) :
    (G.translate y).framingVector x i = G.framingVector (y + x) i := by
  by_cases h : ¬ IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ) G.toFun (y + x)
  · have h' : ¬ IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ) (G.translate y).toFun x :=
      (G.isRegularPoint_translateFun_iff y).not.2 h
    have hi : morseIndex 𝓘(ℝ, E) (G.translate y).toFun x = morseIndex 𝓘(ℝ, E) G.toFun (y + x) :=
      G.morseIndex_translateFun y h
    by_cases h1 : i < morseIndex 𝓘(ℝ, E) G.toFun (y + x)
    · exact ((G.translate y).framingVector_eq_frame h' (hi ▸ h1)).trans
        (G.framingVector_eq_frame h h1).symm
    · exact ((G.translate y).framingVector_eq_zero fun _ => hi ▸ h1).trans
        (G.framingVector_eq_zero fun _ => h1).symm
  · exact ((G.translate y).framingVector_eq_zero fun h' =>
      (h ((G.isRegularPoint_translateFun_iff y).not.1 h')).elim).trans
        (G.framingVector_eq_zero fun h' => (h h').elim).symm

end FramingVector

section Diagonal

open Export.Manifold

variable (m j : ℕ)

/-- The weights `-1`, for `i < j`, and `1`. -/
def diagonalWeight (i : Fin m) : ℝ := if (i : ℕ) < j then -1 else 1

theorem diagonalWeight_ne_zero (i : Fin m) : diagonalWeight m j i ≠ 0 := by
  unfold diagonalWeight
  split_ifs <;> norm_num

/-- The function `-x₁² - ⋯ - x_j² + x_{j+1}² + ⋯ + x_m²` on `ℝ^m`. -/
def diagonalFun : C^∞⟮𝓡 m, EuclideanSpace ℝ (Fin m); 𝓘(ℝ), ℝ⟯ :=
  ⟨DiagQuadratic.quad (diagonalWeight m j), DiagQuadratic.contMDiff_quad _⟩

theorem isRegularPoint_diagonalFun_iff (x : EuclideanSpace ℝ (Fin m)) :
    IsRegularPoint (𝓡 m) 𝓘(ℝ) (diagonalFun m j) x ↔ x ≠ 0 := by
  refine (isRegularPoint_iff_fderiv_ne_zero ((DiagQuadratic.contDiff_quad
    (diagonalWeight m j)).differentiable (by simp) x)).trans (not_congr ⟨fun h => ?_, fun h => ?_⟩)
  · exact (DiagQuadratic.isCriticalPoint_quad_iff _ (diagonalWeight_ne_zero m j) x).1
      ((isCriticalPoint_iff_fderiv).2
        ⟨(DiagQuadratic.contDiff_quad (diagonalWeight m j)).differentiable (by simp) x, h⟩)
  · exact ((isCriticalPoint_iff_fderiv).1 ((DiagQuadratic.isCriticalPoint_quad_iff _
      (diagonalWeight_ne_zero m j) x).2 h)).2

theorem morseIndex_diagonalFun (hj : j ≤ m) (x : EuclideanSpace ℝ (Fin m)) :
    morseIndex (𝓡 m) (diagonalFun m j) x = j := by
  rw [morseIndex_eq_morseIndexB]
  refine (DiagQuadratic.morseIndexB_quad (diagonalWeight m j) x).trans ?_
  have h : {i : Fin m | diagonalWeight m j i < 0} = range (Fin.castLE hj) := by
    ext i
    simp only [diagonalWeight, mem_ofPred_eq, mem_range]
    refine ⟨fun h => ⟨⟨i, ?_⟩, rfl⟩, ?_⟩
    · by_contra h'
      rw [if_neg h'] at h
      norm_num at h
    · rintro ⟨k, rfl⟩
      simp
  rw [h, ← image_univ, ncard_image_of_injective _ (Fin.castLE_injective hj), ncard_univ,
    Nat.card_fin]

theorem isNondegenerateCriticalPoint_diagonalFun :
    IsNondegenerateCriticalPoint (𝓡 m) (diagonalFun m j) 0 := by
  rw [isNondegenerateCriticalPoint_iff_fderiv_ne]
  have h := isNondegenerateCriticalPoint_iff_fderiv.1
    (DiagQuadratic.isNondegenerateCriticalPointB_quad _ (diagonalWeight_ne_zero m j))
  exact ⟨h.1.2, h.2⟩

/-- The framed function `-x₁² - ⋯ - x_j² + x_{j+1}² + ⋯ + x_m²` on `ℝ^m`, framed by the first `j`
coordinate vectors. -/
def diagonal (hj : j ≤ m) : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m)) where
  toFun := diagonalFun m j
  isGeneralizedMorse x := by
    by_cases hx : x = 0
    · exact Or.inr ⟨BoundarylessManifold.isInteriorPoint,
        Or.inl (hx ▸ isNondegenerateCriticalPoint_diagonalFun m j)⟩
    · exact Or.inl ((isRegularPoint_diagonalFun_iff m j x).2 hx)
  frame x _ i := EuclideanSpace.single
    (Fin.castLE hj (Fin.cast (morseIndex_diagonalFun m j hj x) i)) 1
  hessian_frame x _ i i' := by
    rw [hessian_eq_fderiv]
    change fderiv ℝ (fderiv ℝ fun v => DiagQuadratic.form (diagonalWeight m j) v v) x _ _ = _
    rw [SecondDerivative.fderiv_fderiv_bilin_self]
    have hw : ∀ i : Fin j, diagonalWeight m j (Fin.castLE hj i) = -1 := fun i => if_pos i.2
    by_cases h : i = i'
    · subst h
      simp [DiagQuadratic.form_apply, hw]
      norm_num
    · simp [DiagQuadratic.form_apply, h, Ne.symm h]

variable {m j} (hj : j ≤ m)

/-- The framing vectors of the diagonal function at the origin are the coordinate vectors. -/
theorem framingVector_diagonal (i : Fin j) :
    (diagonal m j hj).framingVector 0 i = EuclideanSpace.single (Fin.castLE hj i) 1 := by
  have h := (isRegularPoint_diagonalFun_iff m j 0).not.2 (not_not.2 rfl)
  exact (diagonal m j hj).framingVector_eq_frame h
    (i.2.trans_eq (morseIndex_diagonalFun m j hj 0).symm)

/-- Away from the origin the diagonal function has no framing vectors. -/
theorem eq_zero_of_framingVector_diagonal {x : EuclideanSpace ℝ (Fin m)} {i : ℕ}
    (h : (diagonal m j hj).framingVector x i ≠ 0) : x = 0 := by
  by_contra hx
  exact h ((diagonal m j hj).framingVector_eq_zero fun h' =>
    (h' ((isRegularPoint_diagonalFun_iff m j x).2 hx)).elim)

/-- The diagonal function has no birth-death points. -/
theorem not_isBirthDeathPoint_diagonal (x : EuclideanSpace ℝ (Fin m)) (i : ℕ) :
    ¬ IsBirthDeathPoint (𝓡 m) (diagonal m j hj).toFun x i := by
  intro h
  by_cases hx : x = 0
  · exact not_isNondegenerateCriticalPoint_of_isBirthDeathPoint h
      (hx ▸ isNondegenerateCriticalPoint_diagonalFun m j)
  · exact (isRegularPoint_iff_fderiv_ne_zero
      ((diagonalFun m j).contMDiff.contDiff.differentiable (by simp) x)).1
        ((isRegularPoint_diagonalFun_iff m j x).2 hx) (fderiv_eq_zero_of_isBirthDeathPoint h)

/-- The diagonal function with `j` negative squares is `k`-typical for `j ≤ k` alone. -/
theorem isKTypical_diagonal_iff (k : ℤ) : (diagonal m j hj).IsKTypical k ↔ (j : ℤ) ≤ k := by
  have h0 := (isRegularPoint_diagonalFun_iff m j 0).not.2 (not_not.2 rfl)
  refine ⟨fun h => ?_, fun h x hx => Or.inl ⟨?_, ?_⟩⟩
  · rcases h 0 h0 with ⟨-, h1⟩ | ⟨i, -, h1⟩
    · exact h1.trans' (by exact_mod_cast (morseIndex_diagonalFun m j hj 0).ge)
    · exact (not_isBirthDeathPoint_diagonal hj 0 i h1).elim
  · rcases (diagonal m j hj).isGeneralizedMorse x with h1 | ⟨-, h1 | ⟨i, h1⟩⟩
    · exact (hx h1).elim
    · exact h1
    · exact (not_isBirthDeathPoint_diagonal hj x i h1).elim
  · exact (by exact_mod_cast (morseIndex_diagonalFun m j hj x).le : _ ≤ (j : ℤ)).trans h

end Diagonal

end FramedFunction

end Manifold
