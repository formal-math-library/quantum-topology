/-
The spectral flow from gauge transforms of vortices to large spinors.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.BrokenLimits
import Canon.Lemmas.SeibergWitten.SpinorFlow.IndexFormula
import Canon.Lemmas.SeibergWitten.SpinorFlow.TubeGauge
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.SpinorFlow.Crossings

/-!
# From gauge transforms of vortices to large spinors

Let `A` be a section of the first line of spinors near the vacuum of vortices along closed orbits.
The spectral flow from a gauge transform of these vortices to a large spinor is the degree of the
same gauge transform of `A`, up to the indices of the orbits and the turns of `A` along them.

## Main result

* `SeibergWitten.SpinorFlow.exists_flow_gaugeField_eq`: this flow.
-/

open Complex EmbeddedContact Filter Manifold Manifold3 Set Topology
open InstantonFloer.Closed (OrientedFrame)
open MonopoleFloer (conjugateField gaugeField gaugeGroup IsSmoothField)
open FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface (IsReebFrame orbitSpinor)
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.SpinorFlow

/-- The product of spinors that are near each other has a positive real part. -/
theorem re_spinorInner_pos {n : Fin 3 → ℝ} {a b : ℍ[ℝ]} (h : ‖a - b‖ < ‖b‖) :
    0 < (spinorInner n a b).re := by
  have h1 := norm_sub_sq_real a b
  have h2 : (spinorInner n a b).re = inner ℝ a b := (Quaternion.inner_def a b).symm
  rw [h2]
  nlinarith [norm_nonneg (a - b), norm_nonneg a]

/-- The degree of a smooth spinor. -/
theorem hasDegree_spinorDegree {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
    {φ : M → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (h0 : ∀ y, φ y ≠ 0) :
    HasDegree e φ (spinorDegree e φ) :=
  ⟨fun _ => φ, hφ.continuous.comp continuous_snd, fun _ => rfl, fun _ _ => h0, hφ, rfl⟩

/-- The frame of a three-manifold with a contact form. -/
abbrev _root_.SeibergWitten.VortexSurface.IsReebFrame.orientedFrame {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {v : Y → Fin 3 → ℝ}
    (hα : IsReebFrame o he α v) : OrientedFrame o :=
  ⟨e, he, hα.orientation⟩

section Degree

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {n v : Y → Fin 3 → ℝ}
  {X : (y : Y) → TangentSpace (𝓡 3) y} {h : Y → ℍ[ℝ]} {ι : Type*} [Fintype ι]
  {T : ι → LinearTube e.toFun} {κ : ℝ} {m : ι → ℕ} {g : ι → ℂ → ℝ}
  {η : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {x : MonopoleFloer.Field Y}

/-- **The degree of a gauge transform** of a section near the vacuum of a vortex set, compared with
that for another section over the tubes. -/
theorem hasDegree_gauge_add
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hv1 : ∀ y, v y ⬝ᵥ v y = 1) (hn1 : ∀ y, n y ⬝ᵥ n y = 1)
    (h1 : ∀ y, Quaternion.normSq (h y) = 1) (hm : IsVortexSet e.isFrame X v T κ m g η x)
    (hh : IsTubeSection e T v n fun y => star (h y)) {A : Y → ℍ[ℝ]} (hAc : Continuous A)
    (hAv : ∀ y, imQ (v y) * A y = A y * imQ (n y))
    (hAx : ∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 4)) → ‖A y * h y - x.2 y‖ < 1)
    -- the degrees for different sections over the tubes
    (hA : ∀ β β' χ χ' k k', IsTubeSection e T v n β → IsTubeSection e T v n β' →
      HasTubeDegree e T v n β A χ k → HasTubeDegree e T v n β' A χ' k' →
        k' - k = (∑ i, m i * (χ' i - χ i) : ℤ))
    {γ : Y → ℂ} (hγ : γ ∈ gaugeGroup Y) {β : Y → ℍ[ℝ]} {χ : ι → ℤ} {k : ℝ}
    (hβ : IsTubeSection e T v n β)
    (hk : HasTubeDegree e T v n β (fun y => spinorSMul (n y) (γ y) (A y)) χ k) {E : Y → ℍ[ℝ]}
    (hE : Continuous E) (hEv : ∀ y, imQ (v y) * E y = -(E y * imQ (n y)))
    (hET : ∀ i p, ‖p.2‖ ≤ (T i).radius / 2 → E (T i p) = star (h (T i p))) :
    HasDegree e (fun y => spinorSMul (n y) (γ y) (A y + E y)) (k - (∑ i, m i * χ i : ℤ)) := by
  have hT : ∀ i, ∀ y ∈ (T i).image (T i).radius, v y = ![1, 0, 0] := by
    rintro i _ ⟨p, hp, rfl⟩
    exact (hm.isAdapted i).field_eq p hp
  obtain ⟨c, hc, hc'⟩ := exists_forall_hasTubeDegree_gauge (e := e) (T := T) (v := v) hn hn1 hγ
  have hA0 (y : Y) (hy : ∀ i, y ∉ (T i).image ((T i).radius / 4)) : A y ≠ 0 := fun h0 => by
    have h2 := hAx y hy
    rw [h0, zero_mul, zero_sub, norm_neg, hm.isVacuum.norm_eq_one] at h2
    · exact h2.false
    · intro h3
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h3
      refine hy i ⟨p, ?_, rfl⟩
      show ‖p.2‖ < _
      rw [show p.2 = 0 from hp, norm_zero]
      exact div_pos (T i).radius_pos zero_lt_four
  -- the section without phases
  obtain ⟨χ₀, k₀, hk₀⟩ := hh.exists_hasTubeDegree hT hd hv hn hv1 hn1 hAc hAv hA0
  have hχ₀ (i : ι) : χ₀ i = 0 := by
    refine (hk₀.hasWinding i).unique (hasWinding_zero (f := fun t => spinorInner
      (n (T i (t, ((T i).radius / 3 : ℝ)))) (A (T i (t, ((T i).radius / 3 : ℝ))))
        (orbitSpinor 1 * star (h (T i (t, ((T i).radius / 3 : ℝ)))))) ?_ ?_ fun t =>
          re_spinorInner_pos ((norm_sub_orbitSpinor_lt hd hm h1 hAx i t).trans_eq ?_))
    · exact (hn.continuous.comp (continuous_apply_div_three i).1).spinorInner
        (hAc.comp (continuous_apply_div_three i).1) (continuous_const.mul
          (hh.1.continuous.comp (continuous_apply_div_three i).1))
    · simp only [(continuous_apply_div_three i).2]
    · rw [norm_mul, VortexSurface.norm_orbitSpinor, norm_one, one_mul, norm_star, eq_comm,
        ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, sq, ← Quaternion.normSq_eq_norm_mul_self,
        h1]
  -- the gauge transform of `β`
  have hβ' := hβ.gauge hn hn1 (inv_mem_gaugeGroup hγ)
  obtain ⟨χ', k', hk'⟩ := hβ'.exists_hasTubeDegree hT hd hv hn hv1 hn1 hAc hAv hA0
  have h2 := hc' _ _ _ _ hk'
  have h3 : (fun y => spinorSMul (n y) (γ y) (spinorSMul (n y) (γ y)⁻¹ (β y))) = β := by
    funext y
    have h3 := hn1 y
    rw [dotProduct, Fin.sum_univ_three] at h3
    rw [spinorSMul_spinorSMul (by linarith),
      inv_mul_cancel₀ (norm_ne_zero_iff.1 (by simp [hγ.2 y])),
      spinorSMul]
    simp
  rw [h3] at h2
  obtain ⟨rfl, rfl⟩ := h2.unique hk hβ hn1
  have h4 := hA _ _ _ _ _ _ hβ' hh hk' hk₀
  have h5 := hc _ _ (hk₀.hasDegree_add hh hn1 hE hEv hET)
  have h6 : k₀ + c = k' + c - (∑ i, m i * χ' i : ℤ) := by
    rw [sub_eq_iff_eq_add] at h4
    rw [h4]
    simp only [hχ₀, zero_sub, mul_neg, Finset.sum_neg_distrib]
    push_cast
    ring
  rwa [h6] at h5

end Degree

variable (D : SliceDatum) {o : Manifold.Orientation (𝓡 3) D.Slice}
  {c₀ : MonopoleFloer.Field D.Slice} {α : (y : D.Slice) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {v : D.Slice → Fin 3 → ℝ} {ι : Type*} [Fintype ι] {T : ι → LinearTube D.frame} {κ : ℝ}
  {X : (y : D.Slice) → TangentSpace (𝓡 3) y} {h : D.Slice → ℍ[ℝ]} {m : ι → ℕ} {g : ι → ℂ → ℝ}
  {η : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {x : MonopoleFloer.Field D.Slice}
  {Φ : ι → ℝ → ℂ →L[ℝ] ℂ}

/-- **From gauge transforms of vortices to large spinors.** -/
theorem exists_flow_gaugeField_eq (hq : D.perturbation = fun _ => c₀)
    (hα : IsReebFrame o D.isLocalFrameOn α v)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hκ : 0 < κ)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, X y⟩ : TangentBundle (𝓡 3) D.Slice))
    (hX0 : ∀ y, X y ≠ 0) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ h)
    (h1 : ∀ y, Quaternion.normSq (h y) = 1) (hhX : ∀ y, imQ (direction D.isLocalFrameOn X y) =
      star (h y) * imQ (direction D.isLocalFrameOn D.field y) * h y)
    (hm : IsVortexSet D.isLocalFrameOn X v T κ m g η x)
    (hΦ0 : ∀ i, Φ i 0 = ContinuousLinearMap.id ℝ ℂ) (hΦ : ∀ i t z, HasDerivAt (fun s => Φ i s z)
      (VortexLine.flow ((T i).rotation t) ((T i).shear t) (Φ i t z)) t)
    (hN : ∀ i, ∀ k ∈ Finset.Icc 1 (m i), ∀ z, Φ i (k * (T i).period) z = z → z = 0)
    -- the degrees for different sections over the tubes
    (hA : ∀ A : D.Slice → ℍ[ℝ], (∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 4)) →
        ‖A y * h y - x.2 y‖ < 1) → ∀ β β' χ χ' k k',
      IsTubeSection hα.orientedFrame T v (direction D.isLocalFrameOn D.field) β →
      IsTubeSection hα.orientedFrame T v (direction D.isLocalFrameOn D.field) β' →
      HasTubeDegree hα.orientedFrame T v (direction D.isLocalFrameOn D.field) β A χ k →
      HasTubeDegree hα.orientedFrame T v (direction D.isLocalFrameOn D.field) β' A χ' k' →
        k' - k = (∑ i, m i * (χ' i - χ i) : ℤ)) (C : ℝ) :
    ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → ∀ w, IsApproximate T κ (fun i => realConnection (g i))
        (fun i z => z ^ m i * Real.exp (g i z)) x η C ρ
          (conjugateField D.isLocalFrameOn D.field h w) → ∀ γ ∈ gaugeGroup D.Slice,
      ∀ A : D.Slice → ℍ[ℝ], Continuous A →
      (∀ y, imQ (v y) * A y = A y * imQ (direction D.isLocalFrameOn D.field y)) →
      (∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 4)) → ‖A y * h y - x.2 y‖ < 1) →
      ∀ β χ k, IsTubeSection hα.orientedFrame T v (direction D.isLocalFrameOn D.field) β →
      HasTubeDegree hα.orientedFrame T v (direction D.isLocalFrameOn D.field) β
        (fun y => spinorSMul (direction D.isLocalFrameOn D.field y) (γ y) (A y)) χ k →
      ∀ z, IsSmoothField z → (∀ y, z.2 y ≠ 0) → ∃ t₀ : ℝ, ∀ t ≥ t₀,
        (D.flow (gaugeField D.isLocalFrameOn D.field γ w) (z.1, t • z.2) : ℝ) =
          k - spinorDegree hα.orientedFrame z.2 - (∑ i, (m i * χ i +
            ∑ k ∈ Finset.Icc 1 (m i), conleyZehnderIndex (Φ i) (k * (T i).period)) : ℤ) := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  have hn1 (y : D.Slice) := dotProduct_direction_self D.isLocalFrameOn D.field (D.field_ne_zero y)
  obtain ⟨ρ₀, hρ₀⟩ := exists_path_flow D hq hX hX0 hh h1 hhX hd hκ hm hΦ0 hΦ hN hα.orientedFrame
    rfl C
  have hh' : IsTubeSection hα.orientedFrame T v (direction D.isLocalFrameOn D.field)
      fun y => star (h y) :=
    ⟨contMDiff_star_quaternion hh, fun i y hy => imQ_mul_star (hm.isAdapted i) h1 hhX hy⟩
  refine ⟨ρ₀, fun ρ hρ w hw γ hγ A hAc hAv hAx β χ k hβ hk z hz hz0 => ?_⟩
  obtain ⟨b, hb, hbv, hbT, -⟩ := exists_section_regular hα.orientedFrame (K := Empty) (α := 0)
    (ψ := 0) (u := fun k => k.elim) hα.contMDiff hn hα.dotProduct_self hn1 (fun k => k.elim)
    (finite_empty.subset fun q hq => hq fun a => a.1.elim) hh'.1 hh'.1 hh'.2 hh'.2
  have hE : Continuous fun y => b (1, y) := hb.continuous.comp (by fun_prop)
  have hET := fun i p hp => (hbT i p hp 1).2 le_rfl
  have h2 := hasDegree_gauge_add (e := hα.orientedFrame) hd hα.contMDiff hn hα.dotProduct_self hn1
    h1 hm hh' hAc hAv hAx (hA A hAx) hγ hβ hk hE (fun y => hbv (1, y)) hET
  obtain ⟨φ, hφ, hφ1, hφ0, hφs, hws, hflow⟩ := hρ₀ ρ hρ w hw A _ hAc hE hAv (fun y => hbv (1, y))
    hET hAx
  -- the gauge transform of the path
  set n := direction D.isLocalFrameOn D.field with hn_def
  have hγ0 (y : D.Slice) {ψ : ℍ[ℝ]} (hψ : ψ ≠ 0) : spinorSMul (n y) (γ y) ψ ≠ 0 := by
    refine mul_ne_zero hψ fun h0 => ?_
    have h5 : ‖((γ y).re : ℍ[ℝ]) - (γ y).im • imQ (n y)‖ = 1 :=
      (mem_gaugeGroup_of_mem hn hn1 hγ).2 y
    rw [h0, norm_zero] at h5
    exact zero_ne_one h5
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => spinorSMul (n y) (γ y) (φ 0 y) :=
    contMDiff_spinorSMul hn hγ.1 hφs
  have h4 := (hasDegree_spinorDegree (e := hα.orientedFrame) h3 fun y =>
    hγ0 y (hφ0 0 h01 y)).of_homotopy (Φ := fun t y => spinorSMul (n y) (γ y) (φ t y))
    (hφ.mul ((mem_gaugeGroup_of_mem hn hn1 hγ).1.continuous.comp continuous_snd))
    fun t ht y => hγ0 y (hφ0 t ht y)
  simp only [hφ1] at h4
  have h5 := h4.unique h2
  have hgw := isSmoothField_gaugeField (he := D.isLocalFrameOn) hn hγ hws
  obtain ⟨t₀, ht₀⟩ := exists_forall_flow_eq D hα.orientedFrame rfl hq
    (x := ((gaugeField D.isLocalFrameOn D.field γ w).1, fun y => spinorSMul (n y) (γ y) (φ 0 y)))
    (y := z) ⟨hgw.1, h3⟩ hz (fun y => hγ0 y (hφ0 0 h01 y)) hz0
  refine ⟨max t₀ 1, fun t ht => ?_⟩
  have h6 := ht₀ t ((le_max_left _ _).trans ht) t ((le_max_left _ _).trans ht)
  have h7 := hflow t ((le_max_right _ _).trans ht)
  have hs {f : D.Slice → ℍ[ℝ]} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (t • f) :=
    (t • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hf
  have h8 : gaugeField D.isLocalFrameOn D.field γ (w.1, t • φ 0) =
      ((gaugeField D.isLocalFrameOn D.field γ w).1, t • fun y => spinorSMul (n y) (γ y) (φ 0 y)) :=
    Prod.ext rfl (funext fun y => SeibergWitten.spinorSMul_smul _ _ _ _)
  rw [← SliceDatum.flow_gaugeField_gaugeField (y := (w.1, t • φ 0)) hγ hws ⟨hws.1, hs hφs⟩,
    h8] at h7
  have h9 := SliceDatum.flow_add (D := D) hgw (y := ((gaugeField D.isLocalFrameOn D.field γ w).1,
    t • fun y => spinorSMul (n y) (γ y) (φ 0 y))) (z := (z.1, t • z.2)) ⟨hgw.1, hs h3⟩
      ⟨hz.1, hs hz.2⟩
  have h10 : (D.flow (gaugeField D.isLocalFrameOn D.field γ w) (z.1, t • z.2) : ℝ) = _ :=
    congrArg (Int.cast (R := ℝ)) h9.symm
  rw [h10, Int.cast_add, h7, h6, h5, Finset.sum_add_distrib]
  push_cast
  ring

end SeibergWitten.SpinorFlow
