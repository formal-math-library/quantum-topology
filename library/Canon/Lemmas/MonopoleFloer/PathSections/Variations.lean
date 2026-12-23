/-
Derivatives of sections over paths along decaying solutions.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Gauge
import Canon.Lemmas.MonopoleFloer.BlownUp.Orthogonality
import Canon.Lemmas.MonopoleFloer.DimensionRank
import Canon.Lemmas.MonopoleFloer.PathSections.ChainRule

/-!
# Derivatives of sections over paths

The derivative of a section over paths is linear in the variation, and gauge transformations turn
it.  So transversality is gauge invariant, and at a transverse zero the moduli space has at least
dimension two.

## Main results

* `MonopoleFloer.IsPathSection.pathDeriv_gauge`: derivatives at gauge transforms.
* `MonopoleFloer.IsPathSection.isTransverseFunction_gauge`: transversality is gauge invariant.
* `MonopoleFloer.IsPathSection.exists_variations`: the dimension at transverse zeros.
-/

open scoped Manifold ContDiff
open Set Manifold FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul)

noncomputable section

namespace MonopoleFloer

section Linear

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The derivative of a smooth function of paths is linear in the variation. -/
theorem IsPathFunction.exists_linearMap {U : Set (ℝ → BlownUp Y)} {F : (ℝ → BlownUp Y) → ℂ}
    (hF : IsPathFunction U F) {γ : ℝ → BlownUp Y} (hγ : IsSmoothTangentPath (coordinates γ))
    (hU : γ ∈ U) : ∃ L : (ℝ → Tangent Y) →ₗ[ℝ] ℂ, ∀ v, IsSmoothTangentPath v →
      L v = pathDeriv F γ v := by
  have hadd {v w : ℝ → Tangent Y} (hv : IsSmoothTangentPath v) (hw : IsSmoothTangentPath w) :
      IsSmoothTangentPath (v + w) := ⟨isSmoothFamily_add hv.1 hw.1, hv.2.add hw.2⟩
  have hsmul (r : ℝ) {v : ℝ → Tangent Y} (hv : IsSmoothTangentPath v) :
      IsSmoothTangentPath (r • v) :=
    ⟨isSmoothFamily_smul hv.1 (contDiff_const (c := r)), contDiff_const.mul hv.2⟩
  let M : Submodule ℝ (ℝ → Tangent Y) :=
    { carrier := {v | IsSmoothTangentPath v}
      zero_mem' := ⟨⟨contMDiff_const, contMDiff_const⟩, contDiff_const⟩
      add_mem' := hadd
      smul_mem' := fun r _ hv => hsmul r hv }
  let L : M →ₗ[ℝ] ℂ :=
    { toFun := fun v => pathDeriv F γ v
      map_add' := fun v w => by
        simpa using hF.pathDeriv_add_smul hγ hU v.2 w.2 1 1
      map_smul' := fun r v => by
        simpa using hF.pathDeriv_add_smul hγ hU v.2 v.2 r 0 }
  obtain ⟨L', hL'⟩ := L.exists_extend
  exact ⟨L', fun v hv => congrArg (· ⟨v, hv⟩) hL'⟩

end Linear

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {U : Set (ℝ → BlownUp Y)} {p : Y}
  {S : (ℝ → BlownUp Y) → ℂ} (hS : IsPathSection he u U p S) {γ : ℝ → BlownUp Y}

include hS

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- **Gauge transformations turn the derivatives** of a section over paths. -/
theorem IsPathSection.pathDeriv_gauge (hγ : IsSmoothTangentPath (coordinates γ)) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) {v : ℝ → Tangent Y} (hv : IsSmoothTangentPath v) :
    pathDeriv S (fun t => (γ t).gauge (e := e) he u g) (fun t => turnTangent he u g (v t)) =
      g p * pathDeriv S γ v := by
  have h (s : ℝ) : S (fun t => ((γ t).gauge (e := e) he u g).move s (turnTangent he u g (v t))) =
      g p * S fun t => (γ t).move s (v t) := by
    have h1 : IsSmoothTangentPath (coordinates fun t => (γ t).move s (v t)) :=
      ⟨isSmoothFamily_add hγ.1 (isSmoothFamily_smul hv.1 contDiff_const),
        hγ.2.add (contDiff_const.mul hv.2)⟩
    rw [← hS.apply_gauge h1 hg]
    simp only [gauge_move]
  simp only [pathDeriv, h, deriv_const_mul_field]

omit [T2Space Y] [CompactSpace Y] in
/-- The derivative of a section over paths at a zero, along the velocity of a family and an
infinitesimal gauge transformation. -/
theorem IsPathSection.pathDeriv_familyVelocity_add
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {k : ℕ}
    {Γ : (Fin k → ℝ) → ℝ → BlownUp Y} (hΓ : IsSmoothPathFamily Γ) {x : Fin k → ℝ} (hU : Γ x ∈ U)
    (h0 : S (Γ x) = 0) (v : Fin k → ℝ) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    pathDeriv S (Γ x) (fun t => familyVelocity Γ x v t + gaugeDirection he u (Γ x t) f) =
      fderiv ℝ (fun x => S (Γ x)) x v := by
  have hγ := hΓ.isSmoothTangentPath x
  have h := hS.pathDeriv_add_smul hγ hU (hΓ.isSmoothTangentPath_familyVelocity x v)
    (isTangentAlong_gaugeDirection hn hγ hf).1 1 1
  simp only [one_smul, hS.pathDeriv_gaugeDirection hn hγ hU hf, h0, mul_zero, add_zero,
    ← hS.fderiv_apply hΓ hU] at h
  exact h

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

omit hS in
/-- The decaying solutions along a gauge transform of a trajectory are those along the trajectory,
turned. -/
theorem exists_eq_turnTangent (hq : IsTame he u q) {a b : CriticalClass he u q}
    (hγ : IsTrajectory he u q a b γ) {T : Set (ℝ → Tangent Y)}
    (hT : ∀ g : Y → ℂ, ∀ v ∈ T, (fun t => turnTangent he u g (v t)) ∈ T) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) {w : ℝ → Tangent Y} (hwT : w ∈ T)
    (hw : IsDecaying he u (fun t => (γ t).gauge (e := e) he u g) w)
    (hw0 : linearisedFlow he u q (fun t => (γ t).gauge (e := e) he u g) w = 0) :
    ∃ v ∈ T, IsDecaying he u γ v ∧ linearisedFlow he u q γ v = 0 ∧
      w = fun t => turnTangent he u g (v t) := by
  have hgi := inv_mem_gaugeGroup hg
  have hγ' := hγ.gauge hu hu0 hq hg
  have hback (t : ℝ) := gauge_inv_gauge (he := he) hu0 hg (γ t)
  have h1 := hw.gauge hu hu0 hgi hγ'
  simp only [hback] at h1
  refine ⟨_, hT (fun y => (g y)⁻¹) w hwT, h1, funext fun t => ?_, funext fun t => ?_⟩
  · have h2 := linearisedFlow_gauge hu hu0 hq hgi (γ := fun t => (γ t).gauge (e := e) he u g)
      (hγ'.2.1 t).1 (hw.1.2 t).1
    simp only [hback, hw0] at h2
    rw [h2]
    exact Prod.ext rfl (Prod.ext rfl (funext fun y => by simp [turnTangent, spinorSMul]))
  · exact (turnTangent_inv hu0 hg (w t)).symm

/-- **Transversality is gauge invariant.** -/
theorem IsPathSection.isTransverseFunction_gauge (hq : IsTame he u q) {a b : CriticalClass he u q}
    (hγ : IsTrajectory he u q a b γ) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    (h : IsTransverseFunction he u q S γ) :
    IsTransverseFunction he u q S fun t => (γ t).gauge (e := e) he u g := by
  have hgp : g p ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.2 p])
  have key {T : Set (ℝ → Tangent Y)} (hT : ∀ v ∈ T, (fun t => turnTangent he u g (v t)) ∈ T)
      (h : IsTransverseFunctionAt he u q S T γ) :
      IsTransverseFunctionAt he u q S T fun t => (γ t).gauge (e := e) he u g := by
    intro z
    obtain ⟨v, hvT, hv, hv0, hvz⟩ := h ((g p)⁻¹ * z)
    refine ⟨_, hT v hvT, hv.gauge hu hu0 hg hγ, funext fun t => ?_, ?_⟩
    · rw [linearisedFlow_gauge hu hu0 hq hg (hγ.2.1 t).1 (hv.1.2 t).1, hv0]
      exact Prod.ext rfl (Prod.ext rfl (funext fun y => by simp [turnTangent, spinorSMul]))
    · rw [hS.pathDeriv_gauge hγ.1 hg hv.1.1, hvz, mul_inv_cancel_left₀ hgp]
  intro h0
  rw [hS.apply_gauge hγ.1 hg, mul_eq_zero, or_iff_right hgp] at h0
  exact ⟨key (fun _ _ => mem_univ _) (h h0).1, fun hr => key (fun _ hv t => hv t) ((h h0).2 hr)⟩

omit [T2Space Y] [CompactSpace Y] in
/-- **At a transverse zero in a moduli space of dimension at most two** the dimension is two, and
all variations are combinations of those for which the zero is transverse, up to gauge. -/
theorem IsPathSection.exists_variations (hγ : IsSmoothTangentPath (coordinates γ)) (hU : γ ∈ U)
    (h0 : S γ = 0) {T T' : Set (ℝ → Tangent Y)} (hT : T' ⊆ T) {n : ℕ} (hn : n ≤ 2)
    (hd : HasDimensionWithin he u q T γ n) (ht : IsTransverseFunctionAt he u q S T' γ) :
    ∃ v : Fin 2 → ℝ → Tangent Y,
      (∀ i, v i ∈ T' ∧ IsDecaying he u γ (v i) ∧ linearisedFlow he u q γ (v i) = 0) ∧
      ∀ w ∈ T, IsDecaying he u γ w → linearisedFlow he u q γ w = 0 →
        ∃! x : Fin 2 → ℝ, ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
          ∀ t, w t = ∑ i, x i • v i t + gaugeDirection he u (γ t) f := by
  obtain ⟨L, hL⟩ := hS.exists_linearMap hγ hU
  have hN {v : ℝ → Tangent Y} (hv : v ∈ gaugePaths he u γ) : L v = 0 := by
    obtain ⟨f, hf, h⟩ := hv
    have hn := SeibergWitten.contMDiff_direction he u hu hu0
    rw [funext h, hL _ (isTangentAlong_gaugeDirection hn hγ hf).1,
      hS.pathDeriv_gaugeDirection hn hγ hU hf, h0, mul_zero]
  have hmem {m : ℕ} {v : Fin m → ℝ → Tangent Y} {w : ℝ → Tangent Y} {x : Fin m → ℝ} :
      (∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
        ∀ t, w t = ∑ i, x i • v i t + gaugeDirection he u (γ t) f) ↔
          w - ∑ i, x i • v i ∈ gaugePaths he u γ := by
    refine exists_congr fun f => and_congr_right fun _ => forall_congr' fun t => ?_
    simp [sub_eq_iff_eq_add']
  obtain ⟨b, hb, hbT⟩ := hd
  simp only [hmem] at hbT ⊢
  let M : (Fin n → ℝ) →ₗ[ℝ] ℂ := Fintype.linearCombination ℝ fun i => L (b i)
  have hM {w : ℝ → Tangent Y} {x : Fin n → ℝ} (h : w - ∑ i, x i • b i ∈ gaugePaths he u γ) :
      L w = M x := by
    have h1 := hN h
    rw [map_sub, map_sum, sub_eq_zero] at h1
    simpa [M, Fintype.linearCombination_apply] using h1
  choose v hvT hv hv0 hvz using ht
  have hLv (z : ℂ) : L (v z) = z := (hL _ (hv z).1.1).trans (hvz z)
  choose! X hX using fun w h1 h2 h3 => (hbT w h1 h2 h3).exists
  have hinj : Function.Injective M := by
    have h1 : Function.Surjective M := fun z => ⟨X (v z), by
      rw [← hM (hX _ (hT (hvT z)) (hv z) (hv0 z)), hLv]⟩
    have h2 := M.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 h1, finrank_top, Complex.finrank_real_complex,
      Module.finrank_fin_fun] at h2
    exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by omega))
  refine ⟨![v 1, v Complex.I], by simp [Fin.forall_fin_two, hvT, hv, hv0], fun w h1 h2 h3 =>
    ⟨![(L w).re, (L w).im], ?_, fun x hx => ?_⟩⟩
  · have h4 (z : ℂ) := hX _ (hT (hvT z)) (hv z) (hv0 z)
    have h5 := hX w h1 h2 h3
    have h6 : X w = (L w).re • X (v 1) + (L w).im • X (v Complex.I) := hinj (by
      rw [map_add, map_smul, map_smul, ← hM h5, ← hM (h4 1), ← hM (h4 Complex.I), hLv, hLv]
      exact Complex.ext (by simp) (by simp))
    have h7 := sub_mem (sub_mem h5 (Submodule.smul_mem _ (L w).re (h4 1)))
      (Submodule.smul_mem _ (L w).im (h4 Complex.I))
    convert h7 using 1
    simp only [h6, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum, Matrix.cons_val_zero, Matrix.cons_val_one]
    module
  · have h4 := hN hx
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_add,
      map_smul, hLv, sub_eq_zero] at h4
    ext i
    fin_cases i <;> simp [h4]

/-- **Transverse zeros in moduli spaces of dimension at most two**: the dimension is two.  At a
reducible trajectory all variations are tangent to the boundary. -/
theorem IsPathSection.hasDimensionWithin_two (hq : IsTame he u q) {a b : CriticalClass he u q}
    (hγ : IsTrajectory he u q a b γ) (hU : γ ∈ U) (h0 : S γ = 0)
    (ht : IsTransverseFunction he u q S γ) {T : Set (ℝ → Tangent Y)}
    (hT : IsLowWithin he u q T γ) : ∃ T',
      (T' = univ ∧ (∀ t, 0 < (γ t).radius) ∨ T' = boundaryVariations ∧ ∀ t, (γ t).radius = 0) ∧
      HasDimensionWithin he u q T' γ 2 ∧ IsTransverseFunctionAt he u q S T' γ ∧
      ∀ T, IsLowWithin he u q T γ → ∀ w ∈ T, IsDecaying he u γ w →
        linearisedFlow he u q γ w = 0 → w ∈ T' := by
  obtain ⟨h1, h2⟩ := ht h0
  by_cases hr : ∀ t, (γ t).radius = 0
  · have h3 {T : Set (ℝ → Tangent Y)} (hT : IsLowWithin he u q T γ) : boundaryVariations ⊆ T := by
      obtain rfl | ⟨rfl, -⟩ := hT.2.1
      exacts [subset_univ _, subset_rfl]
    have h4 {T : Set (ℝ → Tangent Y)} (hT : IsLowWithin he u q T γ) :=
      hS.exists_variations hu hu0 hγ.1 hU h0 (h3 hT) hT.2.2.choose_spec.1 hT.2.2.choose_spec.2
        (h2 hr)
    obtain ⟨v, hv, hvT⟩ := h4 hT
    refine ⟨_, .inr ⟨rfl, hr⟩, ⟨v, hv, fun w hw => hvT w (h3 hT hw)⟩, h2 hr,
      fun T hT w hw hd hf t => ?_⟩
    obtain ⟨v, hv, hvT⟩ := h4 hT
    obtain ⟨x, ⟨f, -, h⟩, -⟩ := hvT w hw hd hf
    have h5 (i : Fin 2) : (v i t).2.1 = 0 := (hv i).1 t
    simp [h, h5, gaugeDirection]
  · obtain ⟨t, h3⟩ := not_forall.1 hr
    obtain rfl := hT.2.1.resolve_right fun h => hr h.2
    obtain ⟨v, hv, hvT⟩ := hS.exists_variations hu hu0 hγ.1 hU h0 subset_rfl
      hT.2.2.choose_spec.1 hT.2.2.choose_spec.2 h1
    exact ⟨_, .inl ⟨rfl, hγ.radius_pos hu hu0 hq ((hγ.2.1 t).2.1.lt_of_ne' h3)⟩, ⟨v, hv, hvT⟩, h1,
      fun _ _ _ _ _ _ => mem_univ _⟩

end MonopoleFloer
