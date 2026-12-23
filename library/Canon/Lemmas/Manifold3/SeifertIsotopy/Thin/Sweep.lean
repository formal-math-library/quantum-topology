/-
Where the orbits of a flow meet sheets along a knot.
-/
import Canon.Lemmas.Manifold.ImmersionInjOn
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.SlabMove
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Compactness.Compact

/-!
# Orbits through sheets

An orbit of a flow meets a sheet once near a point at which it crosses it. Two sheets with a
common edge, one before and the other after a point of it, are met once by the orbits near the
point when the direction of the second sheet goes forward along the edge, seen along the flow, or
is opposite to that of the first. By compactness such local statements hold near compact sets.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_open_of_pairs`
* `Manifold3.SeifertIsotopy.Thin.exists_injOn_flowSheet`
* `Manifold3.SeifertIsotopy.Thin.eventually_injective_mfderiv_flowSheet`
* `Manifold3.SeifertIsotopy.Thin.eventually_corner`
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- **A local property of coincidences holds near compact sets.** -/
theorem exists_open_of_pairs {P Q X : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace X] [T2Space X] {Φ : P → X} {Ψ : Q → X} (hΦ : Continuous Φ)
    (hΨ : Continuous Ψ) {K : Set P} {L : Set Q} (hK : IsCompact K) (hL : IsCompact L)
    {R : P → Q → Prop}
    (h : ∀ p ∈ K, ∀ q ∈ L, Φ p = Ψ q → ∀ᶠ z in 𝓝 (p, q), Φ z.1 = Ψ z.2 → R z.1 z.2) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ K ⊆ U ∧ L ⊆ V ∧ ∀ p ∈ U, ∀ q ∈ V, Φ p = Ψ q → R p q := by
  obtain ⟨U, V, hU, hV, hKU, hLV, hUV⟩ := generalized_tube_lemma hK hL
    (n := interior {z : P × Q | Φ z.1 = Ψ z.2 → R z.1 z.2}) isOpen_interior (by
      rintro ⟨p, q⟩ ⟨hp, hq⟩
      refine mem_interior_iff_mem_nhds.2 ?_
      by_cases he : Φ p = Ψ q
      · exact h p hp q hq he
      · filter_upwards [((hΦ.comp continuous_fst).continuousAt.prodMk
          (hΨ.comp continuous_snd).continuousAt).eventually
            (isClosed_diagonal.isOpen_compl.mem_nhds he)] with z hz hzz
        exact absurd hzz hz)
  exact ⟨U, V, hU, hV, hKU, hLV, fun p hp q hq => interior_subset (hUV (mk_mem_prod hp hq))⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {Θ : ℝ → M → M} {ψ : ℝ × ℝ → M}

/-- A sheet thickened along the flow. -/
def flowSheet (Θ : ℝ → M → M) (ψ : ℝ × ℝ → M) (z : (ℝ × ℝ) × ℝ) : M :=
  Θ z.2 (ψ z.1)

/-- The differential of a sheet, its values read as vectors of space. -/
def sheetDifferential (ψ : ℝ × ℝ → M) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ψ p

/-- The thickened sheet is smooth. -/
theorem contMDiff_flowSheet
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ) :
    ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) ∞ (flowSheet Θ ψ) :=
  hΘ.comp (contDiff_snd.contMDiff.prodMk (hψ.comp contDiff_fst.contMDiff))

/-- The differential of the thickened sheet where it meets the sheet. -/
theorem mfderiv_flowSheet_apply
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (h0 : ∀ x, Θ 0 x = x) (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ) (p : ℝ × ℝ)
    (v : (ℝ × ℝ) × ℝ) :
    (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) (flowSheet Θ ψ) (p, 0) v : EuclideanSpace ℝ (Fin 3)) =
      sheetDifferential ψ p v.1 + v.2 • curveVelocity (fun s => Θ s (ψ p)) 0 := by
  have hf : MDifferentiable 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) (flowSheet Θ ψ) :=
    (contMDiff_flowSheet hΘ hψ).mdifferentiable (by simp)
  set D : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) (flowSheet Θ ψ) (p, 0)
  have h1 : D (v.1, 0) = sheetDifferential ψ p v.1 := by
    have hd := (hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const (0 : ℝ) p)
    have h := ((hf (p, 0)).hasMFDerivAt.comp p hd.hasMFDerivAt).mfderiv
    have he : flowSheet Θ ψ ∘ (fun q : ℝ × ℝ => (q, (0 : ℝ))) = ψ := funext fun q => h0 (ψ q)
    erw [he] at h
    show D _ = (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ψ p) v.1
    erw [h]
    rfl
  have h2 : D (0, 1) = curveVelocity (fun s => Θ s (ψ p)) 0 :=
    (curveVelocity_comp (k := fun r : ℝ => ((p, r) : (ℝ × ℝ) × ℝ)) (hf _)
      ((hasDerivAt_const (0 : ℝ) p).prodMk (hasDerivAt_id 0))).symm
  show D v = _
  rw [show v = (v.1, 0) + v.2 • ((0 : ℝ × ℝ), (1 : ℝ)) by simp, map_add, map_smul, h1, h2]
  simp

/-- Three independent directions give coordinates. -/
theorem eq_zero_of_linearIndependent {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {L : ℝ × ℝ →L[ℝ] E} {X : E} (hli : LinearIndependent ℝ ![L (1, 0), L (0, 1), X])
    {v : (ℝ × ℝ) × ℝ} (h : L v.1 + v.2 • X = 0) : v = 0 := by
  rw [show v.1 = v.1.1 • ((1, 0) : ℝ × ℝ) + v.1.2 • ((0, 1) : ℝ × ℝ) by simp, map_add, map_smul,
    map_smul] at h
  have := Fintype.linearIndependent_iff.1 hli ![v.1.1, v.1.2, v.2]
    (by simpa [Fin.sum_univ_three] using h)
  exact Prod.ext (Prod.ext (this 0) (this 1)) (this 2)

variable [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The thickened sheet is immersed at a crossing. -/
theorem injective_mfderiv_flowSheet
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (h0 : ∀ x, Θ 0 x = x) (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ) {p : ℝ × ℝ}
    (hli : LinearIndependent ℝ ![sheetDifferential ψ p (1, 0), sheetDifferential ψ p (0, 1),
      curveVelocity (fun s => Θ s (ψ p)) 0]) :
    Injective (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) (flowSheet Θ ψ) (p, 0)) := by
  set D : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) (flowSheet Θ ψ) (p, 0)
  show Injective D
  exact (injective_iff_map_eq_zero _).2 fun v hv =>
    eq_zero_of_linearIndependent hli ((mfderiv_flowSheet_apply hΘ h0 hψ p v).symm.trans hv)

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Near a crossing an orbit meets a sheet once.** -/
theorem exists_injOn_flowSheet
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (h0 : ∀ x, Θ 0 x = x) (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ) {p : ℝ × ℝ}
    (hli : LinearIndependent ℝ ![sheetDifferential ψ p (1, 0), sheetDifferential ψ p (0, 1),
      curveVelocity (fun s => Θ s (ψ p)) 0]) :
    ∃ U ∈ 𝓝 (p, (0 : ℝ)), InjOn (flowSheet Θ ψ) U := by
  exact exists_mem_nhds_injOn_of_injective_mfderiv
    ((contMDiff_flowSheet hΘ hψ).contMDiffAt.of_le (by simp))
    (injective_mfderiv_flowSheet hΘ h0 hψ hli)

/-- **Near a crossing the thickened sheet is immersed.** -/
theorem eventually_injective_mfderiv_flowSheet
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (h0 : ∀ x, Θ 0 x = x) (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ) {p : ℝ × ℝ}
    (hli : LinearIndependent ℝ ![sheetDifferential ψ p (1, 0), sheetDifferential ψ p (0, 1),
      curveVelocity (fun s => Θ s (ψ p)) 0]) :
    ∀ᶠ z in 𝓝 (p, (0 : ℝ)),
      Injective (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) (flowSheet Θ ψ) z) := by
  set x := flowSheet Θ ψ (p, 0)
  set φ := extChartAt (𝓡 3) x
  set f : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3) := φ ∘ flowSheet Θ ψ
  have hF := contMDiff_flowSheet hΘ hψ
  have hev : ∀ᶠ z in 𝓝 (p, (0 : ℝ)),
      flowSheet Θ ψ z ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x).source :=
    hF.continuous.continuousAt.preimage_mem_nhds (chart_source_mem_nhds _ x)
  have hinj : Injective (fderiv ℝ f (p, 0)) := by
    have hd := mfderiv_comp (p, (0 : ℝ))
      ((contMDiffAt_extChartAt (I := 𝓡 3) (n := ∞) (x := x)).mdifferentiableAt (by simp))
      (hF.mdifferentiableAt (by simp))
    rw [← mfderiv_eq_fderiv]
    erw [hd]
    exact ((isInvertible_mfderiv_extChartAt (mem_extChartAt_source x)).injective).comp
      (injective_mfderiv_flowSheet hΘ h0 hψ hli)
  have hf : ∀ z, flowSheet Θ ψ z ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x).source →
      ContDiffAt ℝ ∞ f z := fun z hz =>
    ((contMDiffAt_extChartAt' hz).comp z hF.contMDiffAt).contDiffAt
  have hfc : ContinuousAt (fderiv ℝ f) (p, 0) :=
    ((hf _ (mem_chart_source _ x)).fderiv_right (m := 0) (by simp)).continuousAt
  filter_upwards [hev, hfc.preimage_mem_nhds
    (ContinuousLinearMap.isOpen_injective.mem_nhds hinj)] with z hz hi
  have hd := mfderiv_comp z ((contMDiffAt_extChartAt' (n := ∞) hz).mdifferentiableAt (by simp))
    (hF.mdifferentiableAt (by simp))
  have hi' : Injective (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) f z) := by
    rw [mfderiv_eq_fderiv]
    exact hi
  erw [hd] at hi'
  exact fun v w hvw => hi' (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ
    (flowSheet Θ ψ z)) hvw)

/-- **Near a corner an orbit meets two sheets once**, the first taken before the corner and the
second after it. -/
theorem eventually_corner
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (h0 : ∀ x, Θ 0 x = x) (hadd : ∀ a b x, Θ (a + b) x = Θ a (Θ b x))
    {ψ₁ ψ₂ : ℝ × ℝ → M} (hψ₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ₁)
    (hψ₂ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ₂) (hk : ∀ τ, ψ₂ (0, τ) = ψ₁ (0, τ))
    (hli : LinearIndependent ℝ ![sheetDifferential ψ₁ 0 (1, 0), sheetDifferential ψ₁ 0 (0, 1),
      curveVelocity (fun s => Θ s (ψ₁ 0)) 0])
    {P θ S : ℝ}
    (hd : sheetDifferential ψ₂ 0 (1, 0) =
      sheetDifferential ψ₁ 0 (P, θ) + S • curveVelocity (fun s => Θ s (ψ₁ 0)) 0)
    (hsign : 0 < θ ∨ θ = 0 ∧ P < 0) :
    ∀ᶠ z : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) in 𝓝 0,
      flowSheet Θ ψ₁ z.1 = flowSheet Θ ψ₂ z.2 → 0 ≤ z.1.1.1 → 0 ≤ z.2.1.1 → z.1.1.2 ≤ 0 →
        0 ≤ z.2.1.2 → z.1.1.1 = 0 ∧ z.2.1.1 = 0 ∧ z.1.1.2 = z.2.1.2 ∧ z.1.2 = z.2.2 := by
  set x := ψ₁ 0
  set φ := extChartAt (𝓡 3) x
  set f : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3) := φ ∘ flowSheet Θ ψ₁
  set f₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := φ ∘ ψ₂
  have hx : flowSheet Θ ψ₁ 0 = x := h0 _
  have hx₂ : ψ₂ 0 = x := hk 0
  have hφ : ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ φ x := contMDiffAt_extChartAt
  have hfs : ContDiffAt ℝ ∞ f 0 := ((hx ▸ hφ :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ φ (flowSheet Θ ψ₁ 0)).comp 0
      (contMDiff_flowSheet hΘ hψ₁).contMDiffAt).contDiffAt
  have hf₂s : ContDiffAt ℝ ∞ f₂ 0 := ((hx₂ ▸ hφ :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ φ (ψ₂ 0)).comp 0
      hψ₂.contMDiffAt).contDiffAt
  set Dφ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ x
  have hDφ : Injective Dφ :=
    (isInvertible_mfderiv_extChartAt (mem_extChartAt_source x)).injective
  set v₀ := curveVelocity (fun s => Θ s x) 0
  set L₁ := sheetDifferential ψ₁ 0
  set L₂ := sheetDifferential ψ₂ 0
  have hfd : ∀ v, fderiv ℝ f 0 v = Dφ (L₁ v.1 + v.2 • v₀) := fun v => by
    rw [← mfderiv_eq_fderiv]
    exact (mfderiv_comp_apply_of_eq _ (hφ.mdifferentiableAt (by simp))
      ((contMDiff_flowSheet hΘ hψ₁).mdifferentiableAt (by simp)) hx v).trans
        (congrArg Dφ (mfderiv_flowSheet_apply hΘ h0 hψ₁ 0 v))
  have hf₂d : ∀ v, fderiv ℝ f₂ 0 v = Dφ (L₂ v) := fun v => by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp_apply_of_eq _ (hφ.mdifferentiableAt (by simp))
      (hψ₂.mdifferentiableAt (by simp)) hx₂ v
  have hinj : Injective (fderiv ℝ f 0) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [hfd, ← map_zero Dφ] at hv
    exact eq_zero_of_linearIndependent hli (hDφ hv)
  set e : ((ℝ × ℝ) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearMap.linearEquivOfInjective (fderiv ℝ f 0).toLinearMap hinj
      (by simp)).toContinuousLinearEquiv
  have hfe : HasStrictFDerivAt f (e : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) 0 :=
    (hfs.hasStrictFDerivAt (by simp)).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  -- the second sheet in coordinates along the flow of the first
  set G : ℝ × ℝ → (ℝ × ℝ) × ℝ := hfe.localInverse f e 0 ∘ f₂
  have hf0 : f₂ 0 = f 0 := congrArg φ (hx₂.trans hx.symm)
  have hG : HasStrictFDerivAt G
      ((e.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℝ × ℝ) × ℝ).comp (fderiv ℝ f₂ 0)) 0 :=
    (hf0 ▸ hfe.to_localInverse).comp 0 (hf₂s.hasStrictFDerivAt (by simp))
  have hdir : e.symm (fderiv ℝ f₂ 0 (1, 0)) = ((P, θ), S) := by
    rw [ContinuousLinearEquiv.symm_apply_eq, hf₂d, show (L₂ (1, 0) : EuclideanSpace ℝ (Fin 3)) =
      L₁ (P, θ) + S • v₀ from hd]
    exact (hfd ((P, θ), S)).symm
  -- the common edge
  have hedge : ∀ᶠ τ in 𝓝 (0 : ℝ), G (0, τ) = ((0, τ), 0) := by
    have hc : Tendsto (fun τ : ℝ => (((0 : ℝ), τ), (0 : ℝ))) (𝓝 0) (𝓝 0) :=
      (show Continuous fun τ : ℝ => (((0 : ℝ), τ), (0 : ℝ)) by fun_prop).tendsto' _ _ (by simp)
    filter_upwards [hc.eventually hfe.eventually_left_inverse] with τ hτ
    refine Eq.trans ?_ hτ
    show hfe.localInverse f e 0 (φ (ψ₂ (0, τ))) = hfe.localInverse f e 0 (φ (Θ 0 (ψ₁ (0, τ))))
    rw [hk, h0]
  set η : ℝ := if 0 < θ then θ / 2 else -P / 2
  have hη : 0 < η := by
    simp only [η]
    split_ifs with hθ
    · linarith
    · rcases hsign with h | ⟨-, h⟩ <;> linarith
  have hinc : ∀ᶠ q : ℝ × ℝ in 𝓝 0,
      ‖G q - G (0, q.2) - ((q.1 * P, q.1 * θ), q.1 * S)‖ ≤ η * |q.1| := by
    have h1 := hG.isLittleO.bound hη
    have hc : Tendsto (fun q : ℝ × ℝ => (q, ((0 : ℝ), q.2))) (𝓝 0) (𝓝 (0, 0)) :=
      (show Continuous fun q : ℝ × ℝ => (q, ((0 : ℝ), q.2)) by fun_prop).tendsto' _ _ (by simp)
    filter_upwards [hc.eventually h1] with q hq
    have he : q - ((0 : ℝ), q.2) = q.1 • ((1, 0) : ℝ × ℝ) := by ext <;> simp
    simp only [he, map_smul, ContinuousLinearMap.comp_apply] at hq
    erw [hdir] at hq
    simpa [norm_smul] using hq
  -- an orbit meeting both sheets
  have hback : ∀ᶠ z : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) in 𝓝 0,
      flowSheet Θ ψ₁ z.1 = flowSheet Θ ψ₂ z.2 → G z.2.1 = (z.1.1, z.1.2 - z.2.2) := by
    have hc : Tendsto (fun z : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) => (z.1.1, z.1.2 - z.2.2))
        (𝓝 0) (𝓝 0) :=
      (show Continuous fun z : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) => (z.1.1, z.1.2 - z.2.2) by
        fun_prop).tendsto' _ _ (by simp)
    filter_upwards [hc.eventually hfe.eventually_left_inverse] with z hz he
    refine Eq.trans ?_ hz
    show hfe.localInverse f e 0 (φ (ψ₂ z.2.1)) =
      hfe.localInverse f e 0 (φ (Θ (z.1.2 - z.2.2) (ψ₁ z.1.1)))
    rw [sub_eq_neg_add, hadd, show Θ z.1.2 (ψ₁ z.1.1) = Θ z.2.2 (ψ₂ z.2.1) from he, ← hadd,
      neg_add_cancel, h0]
  have hq : Tendsto (fun z : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) => z.2.1) (𝓝 0) (𝓝 0) :=
    (show Continuous fun z : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) => z.2.1 by fun_prop).tendsto' _ _ rfl
  have hτ : Tendsto (fun z : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) => z.2.1.2) (𝓝 0) (𝓝 0) :=
    (show Continuous fun z : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) => z.2.1.2 by fun_prop).tendsto' _ _ rfl
  filter_upwards [hback, hq.eventually hinc, hτ.eventually hedge] with z hz hzi hze he hr₁ hr₂ hτ₁
    hτ₂
  rw [hze, hz he, Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at hzi
  obtain ⟨⟨e1, e2⟩, e3⟩ := hzi
  simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, sub_zero,
    abs_of_nonneg hr₂] at e1 e2 e3
  have hr : z.2.1.1 = 0 := by
    refine le_antisymm ?_ hr₂
    simp only [η] at e1 e2
    split_ifs at e1 e2 with hθ
    · nlinarith [(abs_le.1 e2).1]
    · rcases hsign with h | ⟨-, h⟩
      · linarith
      · nlinarith [(abs_le.1 e1).2]
  rw [hr] at e1 e2 e3
  simp only [zero_mul, sub_zero, mul_zero, abs_nonpos_iff] at e1 e2 e3
  exact ⟨e1, hr, by linarith, by linarith⟩

end Manifold3.SeifertIsotopy.Thin
