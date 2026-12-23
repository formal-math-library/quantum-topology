/-
Perturbations of the height after which the ribbons have finitely many critical points.
-/
import Canon.Lemmas.RibbonGraph.Surface.Generic.CriticalPoints
import Canon.RibbonGraph.Surface.Diagram
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Perturbations of the height

Finitely many smooth families of curves in `M × ℝ` are given, whose critical points of the height
lie in an open set `E` of times, points and heights and have velocities that do not vanish there.
Products of a cut-off in `E` with powers of a coordinate of `M` that increases along the curve have
independent first three derivatives at such a critical point. So finitely many of them, with
arbitrarily small coefficients, added to the height leave finitely many critical points at every
time.

## Main results

* `RibbonGraphB.Generic.jetMap_isUnit_of_powers`: the first three powers of a function with a
  simple zero have independent jets there.
* `RibbonGraphB.exists_height_perturbation`: the perturbations.
-/

open Set Filter Function TopologicalSpace
open scoped ContDiff Topology Manifold

noncomputable section

namespace RibbonGraphB

namespace Generic

/-- The derivative in the second variable of a product. -/
theorem partialSnd_mul {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    partialSnd (f * g) = partialSnd f * g + f * partialSnd g := by
  funext x
  simp [partialSnd,
    fderiv_mul ((hf.differentiable (by simp)) x) ((hg.differentiable (by simp)) x)]
  ring

/-- The derivative in the second variable of a sum. -/
theorem partialSnd_add {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    partialSnd (f + g) = partialSnd f + partialSnd g := by
  funext x
  simp [partialSnd,
    fderiv_add ((hf.differentiable (by simp)) x) ((hg.differentiable (by simp)) x)]

/-- The second derivative of a product. -/
theorem partialSnd_two_mul {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    partialSnd (partialSnd (f * g)) =
      partialSnd (partialSnd f) * g + 2 * (partialSnd f * partialSnd g) +
        f * partialSnd (partialSnd g) := by
  have hf' := contDiff_partialSnd hf
  have hg' := contDiff_partialSnd hg
  rw [partialSnd_mul hf hg,
    partialSnd_add (f := partialSnd f * g) (g := f * partialSnd g) (hf'.mul hg) (hf.mul hg'),
    partialSnd_mul hf' hg,
    partialSnd_mul hf hg']
  ring

/-- The third derivative of a product. -/
theorem partialSnd_three_mul {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    partialSnd (partialSnd (partialSnd (f * g))) =
      partialSnd (partialSnd (partialSnd f)) * g +
        3 * (partialSnd (partialSnd f) * partialSnd g) +
        3 * (partialSnd f * partialSnd (partialSnd g)) +
          f * partialSnd (partialSnd (partialSnd g)) := by
  have hf' := contDiff_partialSnd hf
  have hg' := contDiff_partialSnd hg
  rw [partialSnd_mul hf hg]
  have h1 := partialSnd_two_mul hf' hg
  have h2 := partialSnd_two_mul hf hg'
  rw [partialSnd_add (f := partialSnd f * g) (g := f * partialSnd g) (hf'.mul hg) (hf.mul hg'),
    partialSnd_add (f := partialSnd (partialSnd f * g)) (g := partialSnd (f * partialSnd g))
      (contDiff_partialSnd (hf'.mul hg)) (contDiff_partialSnd (hf.mul hg')), h1, h2]
  ring

/-- Functions that agree near a point have the same jet there. -/
theorem jet_congr {f g : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (h : f =ᶠ[𝓝 x] g) : jet f x = jet g x := by
  have h1 : partialSnd f =ᶠ[𝓝 x] partialSnd g :=
    h.fderiv.mono fun y hy => congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) hy
  have h2 : partialSnd (partialSnd f) =ᶠ[𝓝 x] partialSnd (partialSnd g) :=
    h1.fderiv.mono fun y hy => congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) hy
  have h3 : partialSnd (partialSnd (partialSnd f)) =ᶠ[𝓝 x]
      partialSnd (partialSnd (partialSnd g)) :=
    h2.fderiv.mono fun y hy => congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) hy
  simp [jet, h1.eq_of_nhds, h2.eq_of_nhds, h3.eq_of_nhds]

/-- The first three powers of a function with a simple zero have independent jets there. -/
theorem jetMap_isUnit_of_powers {ι : Type*} {ψ : ι → ℝ × ℝ → ℝ} {e : Fin 3 → ι}
    {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v) {x : ℝ × ℝ} (hx : v x = 0)
    (hd : partialSnd v x ≠ 0) (he : ∀ b : Fin 3, ψ (e b) =ᶠ[𝓝 x] v ^ (b.val + 1)) :
    IsUnit (jetMap ψ e x) := by
  have hvv : ContDiff ℝ ∞ (v * v) := hv.mul hv
  have e1 : jet (v ^ (0 + 1)) x =
      ![partialSnd v x, partialSnd (partialSnd v) x,
        partialSnd (partialSnd (partialSnd v)) x] := by
    rw [pow_one]
    rfl
  have e2a : partialSnd (v * v) x = 0 := by simp [partialSnd_mul hv hv, hx]
  have e2b : partialSnd (partialSnd (v * v)) x = 2 * partialSnd v x ^ 2 := by
    simp [partialSnd_two_mul hv hv, hx]
    ring
  have e3a : partialSnd (v * v * v) x = 0 := by simp [partialSnd_mul hvv hv, hx]
  have e3b : partialSnd (partialSnd (v * v * v)) x = 0 := by
    simp [partialSnd_two_mul hvv hv, hx, e2a]
  have e3c : partialSnd (partialSnd (partialSnd (v * v * v))) x = 6 * partialSnd v x ^ 3 := by
    simp [partialSnd_three_mul hvv hv, hx, e2a, e2b]
    ring
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hinj : Injective (jetMap ψ e x) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    rw [jetMap_apply] at ha
    simp only [jet_congr (he _), Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      e1] at ha
    rw [show v ^ (1 + 1) = v * v from by ring, show v ^ (2 + 1) = v * v * v from by ring] at ha
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    have h2 := congrFun ha 2
    simp [jet, e2a, e2b, e3a, e3b, e3c] at h0 h1 h2
    have a0 : a 0 = 0 := by simpa [hd] using h0
    have a1 : a 1 = 0 := by simpa [a0, hd] using h1
    have a2 : a 2 = 0 := by simpa [a0, a1, hd] using h2
    funext b
    fin_cases b <;> assumption
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (jetMap ψ e x).toLinearMap)).1 hinj⟩

end Generic

open Generic

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

omit [T2Space M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] in
/-- At a critical point of the height where the velocity does not vanish, some coordinate of the
surface has nonzero derivative along the curve. -/
theorem exists_coordinate_hasDerivAt {γ : ℝ → M × ℝ} {s : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (γ y).1) s)
    (hh : deriv (fun y => (γ y).2) s = 0) (hv : spaceDeriv γ s 1 ≠ 0) :
    ∃ (ℓ : ℝ × ℝ →L[ℝ] ℝ) (a : ℝ), a ≠ 0 ∧
      HasDerivAt (fun y => ℓ (extChartAt 𝓘(ℝ, ℝ × ℝ) (γ s).1 (γ y).1)) a s := by
  let ξ : ℝ × ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (γ y).1) s (1 : ℝ)
  have hξ : HasDerivAt (fun y => extChartAt 𝓘(ℝ, ℝ × ℝ) (γ s).1 (γ y).1) ξ s := by
    have h := hγ.hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, Function.comp_def, id_eq, modelWithCornersSelf_coe,
      range_id] at h
    have h' : HasFDerivAt (𝕜 := ℝ) (fun y => extChartAt 𝓘(ℝ, ℝ × ℝ) (γ s).1 (γ y).1)
        (show ℝ →L[ℝ] ℝ × ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (γ y).1) s) s :=
      hasFDerivWithinAt_univ.1 h
    exact h'.hasDerivAt
  have hne : ξ ≠ 0 := by
    intro h0
    apply hv
    change ((ξ.1, ξ.2, fderiv ℝ (fun y => (γ y).2) s (1 : ℝ)) : ℝ × ℝ × ℝ) = 0
    rw [fderiv_apply_one_eq_deriv, hh, h0]
    rfl
  by_cases h1 : ξ.1 = 0
  · have h2 : ξ.2 ≠ 0 := fun h2 => hne (Prod.ext h1 h2)
    exact ⟨ContinuousLinearMap.snd ℝ ℝ ℝ, ξ.2, h2,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hξ⟩
  · exact ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, ξ.1, h1,
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hξ⟩

/-- Three perturbations, supported in an open set of times and points, whose jets along a family
of curves are independent at one critical point. -/
theorem exists_triple {c : ℝ × ℝ → M × ℝ}
    (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ c) {E : Set (ℝ × M × ℝ)}
    (hE : IsOpen E) {x : ℝ × ℝ} (hxE : (x.1, c x) ∈ E)
    (hcrit : partialSnd (fun z => (c z).2) x = 0)
    (hv : spaceDeriv (fun y => c (x.1, y)) x.2 1 ≠ 0) :
    ∃ φ : Fin 3 → ℝ × M × ℝ → ℝ,
      (∀ b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞ (φ b)) ∧
      (∀ b, IsCompact (tsupport (φ b)) ∧ tsupport (φ b) ⊆ E) ∧
      IsUnit (jetMap (fun b z => φ b (z.1, c z)) id x) := by
  have hc1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun z => (c z).1 := hc.fst
  have hc2 : ContDiff ℝ ∞ fun z => (c z).2 := contMDiff_iff_contDiff.1 hc.snd
  have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun y : ℝ => (c (x.1, y)).1 :=
    hc1.comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id))
  obtain ⟨ℓ, a, ha, hℓ⟩ := exists_coordinate_hasDerivAt (γ := fun y => c (x.1, y))
    ((hline x.2).mdifferentiableAt (by simp))
    ((hasDerivAt_partialSnd hc2 x.1 x.2).deriv.trans hcrit) hv
  obtain ⟨χ, -, hχ⟩ := ((SmoothBumpFunction.nhds_basis_tsupport
    (I := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (x.1, c x)).mem_iff).1 (hE.mem_nhds hxE)
  obtain ⟨χ₀, -⟩ := ((SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℝ × ℝ))
    (c x).1).mem_iff).1 univ_mem
  let u : M → ℝ := fun m =>
    χ₀ m • (ℓ (extChartAt 𝓘(ℝ, ℝ × ℝ) (c x).1 m) - ℓ (extChartAt 𝓘(ℝ, ℝ × ℝ) (c x).1 (c x).1))
  have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ u :=
    χ₀.contMDiff_smul ((ℓ.contDiff.sub contDiff_const).contMDiff.comp_contMDiffOn
      contMDiffOn_extChartAt)
  let v : ℝ × ℝ → ℝ := fun z => u (c z).1
  have hvc : ContDiff ℝ ∞ v := contMDiff_iff_contDiff.1 (hu.comp hc1)
  have hvx : v x = 0 := by simp [v, u]
  have hvd : partialSnd v x = a := by
    have h1 : (fun y => v (x.1, y)) =ᶠ[𝓝 x.2] fun y =>
        ℓ (extChartAt 𝓘(ℝ, ℝ × ℝ) (c x).1 (c (x.1, y)).1) -
          ℓ (extChartAt 𝓘(ℝ, ℝ × ℝ) (c x).1 (c x).1) :=
      ((hline.continuous.tendsto x.2).eventually χ₀.eventuallyEq_one).mono fun y hy => by
        simp only [Pi.one_apply] at hy
        simp [v, u, hy]
    exact (hasDerivAt_partialSnd hvc x.1 x.2).unique
      ((hℓ.sub_const _).congr_of_eventuallyEq h1)
  let φ : Fin 3 → ℝ × M × ℝ → ℝ := fun b z => χ z * u z.2.1 ^ (b.val + 1)
  refine ⟨φ, fun b => ?_, fun b => ?_, jetMap_isUnit_of_powers hvc hvx (hvd ▸ ha) fun b => ?_⟩
  · have hu' := hu.comp (contMDiff_fst.comp
      (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (M := ℝ) (N := M × ℝ)))
    exact χ.contMDiff.mul (((contDiff_id (𝕜 := ℝ) (E := ℝ)).pow (b.val + 1)).contMDiff.comp hu')
  · have h : tsupport (φ b) ⊆ tsupport χ :=
      closure_mono fun z hz h => hz (by simp [φ, h])
    exact ⟨χ.hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _) h,
      h.trans hχ⟩
  · have hcont : Continuous fun z : ℝ × ℝ => (z.1, c z) := continuous_fst.prodMk hc.continuous
    exact ((hcont.tendsto x).eventually χ.eventuallyEq_one).mono fun z hz => by
      simp only [Pi.one_apply] at hz
      simp [φ, v, hz]

/-- **Perturbations of the height.** Finitely many functions supported in `E`, of which
arbitrarily small combinations, added to the height, leave every curve with finitely many critical
points at every time. -/
theorem exists_height_perturbation {R : Type*} [Finite R] {c : R → ℝ × ℝ → M × ℝ}
    (hc : ∀ r, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (c r))
    {E : Set (ℝ × M × ℝ)} (hE : IsOpen E)
    (hcrit : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      deriv (fun y => (c r (t, y)).2) s = 0 →
        (t, c r (t, s)) ∈ E ∧ spaceDeriv (fun y => c r (t, y)) s 1 ≠ 0) :
    ∃ (n : ℕ) (φ : Fin n → ℝ × M × ℝ → ℝ),
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞ (φ i)) ∧
      (∀ i, IsCompact (tsupport (φ i)) ∧ tsupport (φ i) ⊆ E) ∧
      (0 : Fin n → ℝ) ∈ closure {p : Fin n → ℝ | ∀ r, ∀ t ∈ Icc (0 : ℝ) 1,
        {s ∈ Icc (0 : ℝ) 1 | deriv (fun y => (c r (t, y)).2 +
          ∑ i, p i * φ i (t, c r (t, y))) s = 0}.Finite} := by
  classical
  have := Fintype.ofFinite R
  have hh : ∀ r, ContDiff ℝ ∞ fun z => (c r z).2 := fun r => contMDiff_iff_contDiff.1 (hc r).snd
  let Z : R → Set (ℝ × ℝ) := fun r =>
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {x | partialSnd (fun z => (c r z).2) x = 0}
  have hZ : ∀ r, IsCompact (Z r) := fun r => (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_eq (contDiff_partialSnd (hh r)).continuous continuous_const)
  have hmem : ∀ (r : R) (x : Z r), ∃ φ : Fin 3 → ℝ × M × ℝ → ℝ,
      (∀ b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞ (φ b)) ∧
      (∀ b, IsCompact (tsupport (φ b)) ∧ tsupport (φ b) ⊆ E) ∧
      IsUnit (jetMap (fun b z => φ b (z.1, c r z)) id x.1) := fun r x => by
    obtain ⟨hxE, hxv⟩ := hcrit r x.1.1 x.2.1.1 x.1.2 x.2.1.2
      ((hasDerivAt_partialSnd (hh r) x.1.1 x.1.2).deriv.trans x.2.2)
    exact exists_triple (hc r) hE hxE x.2.2 hxv
  choose Φ hΦs hΦt hΦu using hmem
  have hψs : ∀ r (φ : ℝ × M × ℝ → ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞ φ →
        ContDiff ℝ ∞ fun z : ℝ × ℝ => φ (z.1, c r z) := fun r φ hφ =>
    contMDiff_iff_contDiff.1
      (hφ.comp ((contMDiff_iff_contDiff.2 contDiff_fst).prodMk (hc r)))
  let O : ∀ r, Z r → Set (ℝ × ℝ) := fun r a =>
    {y | IsUnit (jetMap (fun b z => Φ r a b (z.1, c r z)) id y)}
  have hO : ∀ r a, IsOpen (O r a) := fun r a => Units.isOpen.preimage
    (contDiff_jetMap (fun b => hψs r _ (hΦs r a b)) id).continuous
  choose T hT using fun r => (hZ r).elim_finite_subcover (O r) (hO r)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hΦu r ⟨x, hx⟩⟩
  let σ := (Fintype.equivFin (Σ r : R, ↥(T r) × Fin 3)).symm
  refine ⟨_, fun i => Φ (σ i).1 (σ i).2.1.1 (σ i).2.2, fun i => hΦs _ _ _, fun i => hΦt _ _ _, ?_⟩
  refine closure_mono ?_ (zero_mem_closure_finite_critical hh
    (ψ := fun r i z => Φ (σ i).1 (σ i).2.1.1 (σ i).2.2 (z.1, c r z))
    (fun r i => hψs r _ (hΦs _ _ _)) ?_)
  · intro p hp r t ht
    refine (hp r t ht).subset fun s hs => ⟨hs.1, ?_⟩
    exact (congrFun (deriv_fun_eq ((hh r).add
      (ContDiff.sum fun i _ => contDiff_const.mul (hψs r _ (hΦs _ _ _)))) t) s).symm.trans hs.2
  · intro r x hx h0
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hT r ⟨hx, h0⟩)
    refine ⟨fun b => σ.symm ⟨r, ⟨a, ha⟩, b⟩, fun b b' h => ?_, ?_⟩
    · simpa using σ.symm.injective h
    · have key : ∀ (b : Fin 3) (q : Σ r : R, ↥(T r) × Fin 3),
          q = ⟨r, ⟨a, ha⟩, b⟩ → Φ q.1 q.2.1.1 q.2.2 = Φ r a b := by
        rintro b _ rfl
        rfl
      change IsUnit (jetMap (fun b z => Φ r a b (z.1, c r z)) id x) at hxa
      simp only [jetMap, id_eq] at hxa ⊢
      simp only [key _ _ (σ.apply_symm_apply _)]
      exact hxa

end RibbonGraphB

end
