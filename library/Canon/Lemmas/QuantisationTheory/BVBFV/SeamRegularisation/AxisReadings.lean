/-
Readings of sharp orders on velocities along the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.HalfReading
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.QuadrantTrace

/-!
# Tangential values across the seam

On velocities which keep a height zero a form of sharp orders below one is continuous across the
stratum of that height: its jump grows of a positive order.  So forms with half readings, read in
collar charts, are continuous across both axes off the corner.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsSharp.continuousAt_tangential`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsHalfReading.continuousAt_pullback`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.isAxisContinuous_collarReading`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

section Sharp

variable {X κ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype κ] {b : Basis κ ℝ X}
  {U : Set X} {δ : ℝ} {p : ℕ} {F : X × (Unit → ℝ) → (X × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ}

omit [Fintype κ] in
/-- The jump on coordinate vectors along the stratum grows of a positive order. -/
theorem IsSharp.exists_abs_sub_le (h : IsSharp b U δ F) {x : X} (hx : x ∈ U) (σ : Bool)
    (r : Fin p → κ) : ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1,
      |F (x, fun _ => (if σ then (1 : ℝ) else -1) * t) (fun i => (b (r i), 0)) -
        F (x, 0) fun i => (b (r i), 0)| ≤ C * t ^ (1 - δ) := by
  classical
  obtain ⟨C, hC⟩ := hasOrder_zero.1
    (h.order {()} (fun _ => σ) (fun i => Sum.inl (r i)) 0) x hx 1
  refine ⟨C, fun t ht => ?_⟩
  have hb := hC.self_of_nhds (fun _ => t) fun _ => ht
  have hval : strataPart {()} (fun _ => σ) F (x, fun _ => t)
      (fun i => heightVector b (Sum.inl (r i))) =
      F (x, fun _ => (if σ then (1 : ℝ) else -1) * t) (fun i => (b (r i), 0)) -
        F (x, 0) fun i => (b (r i), 0) := by
    rw [strataPart_singleton]
    simp [linearPullback, sidePart, faceForm, singletonHeight, heightVector, comp_def,
      LinearEquiv.funCongrLeft, Pi.zero_def]
    cases σ <;> simp [LinearMap.funLeft, Pi.neg_def, comp_def]
  rw [hval, Real.norm_eq_abs] at hb
  refine hb.trans_eq ?_
  simp [sharpOrder, normalCount, normalOrder, neg_sub]

/-- **Sharp orders below one are continuous along the stratum** on velocities in it. -/
theorem IsSharp.continuousAt_tangential (h : IsSharp b U δ F) (hδ : δ < 1) {x : X} (hx : x ∈ U)
    (w : Fin p → X) : ContinuousAt (fun a : ℝ => F (x, fun _ => a) fun i => (w i, 0)) 0 := by
  classical
  have hw : (fun i => ((w i, 0) : X × (Unit → ℝ))) =
      fun i => ∑ j, b.repr (w i) j • ((b j, 0) : X × (Unit → ℝ)) := funext fun i =>
    Prod.ext (by simp [Prod.fst_sum, b.sum_repr]) (by simp [Prod.snd_sum])
  have hexp : ∀ a : ℝ, F (x, fun _ => a) (fun i => (w i, 0)) = ∑ r : Fin p → κ,
      (∏ i, b.repr (w i) (r i)) * F (x, fun _ => a) fun i => (b (r i), 0) := fun a => by
    rw [hw]
    exact ((F (x, fun _ => a)).toContinuousMultilinearMap.map_sum _).trans
      (Finset.sum_congr rfl fun r _ =>
        (F (x, fun _ => a)).toContinuousMultilinearMap.map_smul_univ _ _)
  simp only [hexp]
  refine tendsto_finsetSum _ fun r _ => Tendsto.const_mul _ ?_
  obtain ⟨C, hC⟩ := h.exists_abs_sub_le hx true r
  obtain ⟨C', hC'⟩ := h.exists_abs_sub_le hx false r
  rw [show (fun _ : Unit => (0 : ℝ)) = 0 from rfl, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun a : ℝ => (|C| + |C'|) * |a| ^ (1 - δ)) (𝓝 0) (𝓝 0) := by
    have := (((continuous_abs (G := ℝ)).rpow_const (p := 1 - δ)
      fun _ => Or.inr (by linarith)).tendsto' (0 : ℝ) 0
      (by rw [abs_zero, Real.zero_rpow (by linarith)])).const_mul (|C| + |C'|)
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun a => norm_nonneg _) ?_ hlim
  filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with a ha
  rw [Real.norm_eq_abs]
  rcases lt_trichotomy a 0 with h0 | h0 | h0
  · have hb := hC' (-a) ⟨neg_pos.2 h0, by linarith [ha.1]⟩
    rw [show (fun _ : Unit => (if false = true then (1 : ℝ) else -1) * -a) = fun _ => a by
      simp] at hb
    rw [abs_of_neg h0]
    exact hb.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self C').trans (le_add_of_nonneg_left (abs_nonneg C)))
      (Real.rpow_nonneg (neg_nonneg.2 h0.le) _))
  · subst h0
    rw [show (fun _ : Unit => (0 : ℝ)) = 0 from rfl, sub_self, abs_zero]
    positivity
  · have hb := hC a ⟨h0, ha.2⟩
    rw [show (fun _ : Unit => (if true = true then (1 : ℝ) else -1) * a) = fun _ => a by
      simp] at hb
    rw [abs_of_pos h0]
    exact hb.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self C).trans (le_add_of_nonneg_right (abs_nonneg C')))
      (Real.rpow_nonneg h0.le _))

end Sharp

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {Y : Type*}
  {p : ℕ} {foot : N → Y} {R : (y : N) → TangentSpace I y [⋀^Fin p]→L[ℝ] ℝ}
  {R' : (y : N) → TangentSpace I y [⋀^Fin (p + 1)]→L[ℝ] ℝ} {x₀ : N} {η : N → ℝ}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **A reading pulled back along a line across the stratum** is continuous on velocities which
keep the height: the foot does not see the line. -/
theorem IsHalfReading.continuousAt_pullback
    (hR : IsHalfReading I foot R R' x₀ fun _ : Unit => η) {κ : Z → N} {D : Set Z} (hD : IsOpen D)
    (hκ : ∀ z ∈ D, ContMDiffAt 𝓘(ℝ, Z) I ∞ κ z) (P : Z →L[ℝ] Z) (l : Z →L[ℝ] ℝ)
    (hfoot : ∀ z ∈ D, P z ∈ D → foot (κ z) = foot (κ (P z))) (hl : ∀ z ∈ D, η (κ z) = l z)
    (hη : ∀ y, MDifferentiableAt I 𝓘(ℝ) η y) {z₀ e : Z} (hz₀ : z₀ ∈ D) (hκ₀ : κ z₀ = x₀)
    (hP : ∀ a : ℝ, P (z₀ + a • e) = z₀)
    (hle : ∀ a : ℝ, l (z₀ + a • e) = a) {u : Fin p → Z} (hu : ∀ i, l (u i) = 0) :
    ContinuousAt (fun a : ℝ => Manifold.pullback 𝓘(ℝ, Z) I κ R (z₀ + a • e) u) 0 := by
  obtain ⟨m, φ, Ω, U, δ, δ', F, F', ⟨hΩ, hx, -, -⟩, ⟨hφ, hmap, hfeet⟩, ⟨hδ', hF, -⟩, -, hread,
    -⟩ := hR
  set D₁ : Set Z := D ∩ κ ⁻¹' Ω with hD₁
  have hD₁o : IsOpen D₁ := ContinuousOn.isOpen_inter_preimage
    (fun z hz => (hκ z hz).continuousAt.continuousWithinAt) hD hΩ
  have hz₁ : z₀ ∈ D₁ := ⟨hz₀, by rw [mem_preimage, hκ₀]; exact hx⟩
  have hPz : P z₀ = z₀ := by simpa using hP 0
  set G : Z → EuclideanSpace ℝ (Fin m) := φ ∘ κ
  have hG : ∀ z ∈ D₁, ContMDiffAt 𝓘(ℝ, Z) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ G z := fun z hz =>
    (hφ.contMDiffAt (hΩ.mem_nhds hz.2)).comp z (hκ z hz.1)
  have hGd : HasFDerivAt G (fderiv ℝ G z₀) z₀ :=
    ((contMDiffAt_iff_contDiffAt.1 (hG z₀ hz₁)).differentiableAt (by simp)).hasFDerivAt
  have hsharp : ContinuousAt (fun a : ℝ => F (G z₀, fun _ => a)
      fun i => (fderiv ℝ G z₀ (P (u i)), 0)) 0 :=
    hF.continuousAt_tangential (by linarith) (hmap hz₁.2) _
  refine hsharp.congr ?_
  have hline : Continuous fun a : ℝ => z₀ + a • e := by fun_prop
  filter_upwards [hline.continuousAt.preimage_mem_nhds
    ((hD₁o.inter (hD₁o.preimage P.continuous)).mem_nhds
      (show z₀ + (0 : ℝ) • e ∈ D₁ ∩ P ⁻¹' D₁ by simpa [hPz] using hz₁))] with a ha
  set z := z₀ + a • e
  set g : N → EuclideanSpace ℝ (Fin m) × (Unit → ℝ) := fun y => (φ y, fun _ => η y)
  -- the coordinates along the line
  have heq : g ∘ κ =ᶠ[𝓝 z] fun z' => (G (P z'), fun _ => l z') := by
    filter_upwards [(hD₁o.inter (hD₁o.preimage P.continuous)).mem_nhds ha] with z' hz'
    exact Prod.ext (hfeet _ hz'.1.2 _ hz'.2.2 (hfoot z' hz'.1.1 hz'.2.1))
      (funext fun _ => hl z' hz'.1.1)
  have hder : HasFDerivAt (fun z' => (G (P z'), fun _ : Unit => l z'))
      (((fderiv ℝ G z₀).comp P).prod (ContinuousLinearMap.pi fun _ : Unit => l)) z :=
    (HasFDerivAt.comp z (show HasFDerivAt G (fderiv ℝ G z₀) (P z) by rwa [hP a])
      P.hasFDerivAt).prodMk
      (ContinuousLinearMap.pi fun _ : Unit => l).hasFDerivAt
  have hgκ : HasMFDerivAt 𝓘(ℝ, Z) 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × (Unit → ℝ)) (g ∘ κ) z
      (((fderiv ℝ G z₀).comp P).prod (ContinuousLinearMap.pi fun _ : Unit => l)) :=
    (hder.congr_of_eventuallyEq heq).hasMFDerivAt
  have hg : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × (Unit → ℝ)) g (κ z) :=
    ((hφ.contMDiffAt (hΩ.mem_nhds ha.1.2)).mdifferentiableAt (by simp)).prodMk_space
      ((ContinuousLinearMap.pi fun _ : Unit => ContinuousLinearMap.id ℝ ℝ).differentiableAt
        |>.comp_mdifferentiableAt (hη _))
  have hgz : g (κ z) = (G z₀, fun _ => a) := by
    rw [show g (κ z) = (g ∘ κ) z from rfl, heq.self_of_nhds]
    simp [z, hP a, hle a]
  have hv : ∀ i, mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × (Unit → ℝ)) g (κ z)
      (mfderiv 𝓘(ℝ, Z) I κ z (u i)) =
        ((fderiv ℝ G z₀ (P (u i)), 0) : EuclideanSpace ℝ (Fin m) × (Unit → ℝ)) := fun i => by
    rw [← mfderiv_comp_apply z hg ((hκ z ha.1.1).mdifferentiableAt (by simp)) (u i), hgκ.mfderiv]
    exact Prod.ext rfl (funext fun _ => hu i)
  refine ((DFunLike.congr_fun (hread _ ha.1.2) fun i => mfderiv 𝓘(ℝ, Z) I κ z (u i)).trans ?_).symm
  refine (Manifold.pullback_apply _ _ _ _).trans ?_
  show F (g (κ z)) _ = _
  rw [hgz]
  exact congrArg (F _) (funext hv)

end Line

section Collar

variable {k q : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [IsManifold (𝓡 k) ∞ S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M] {seam : S → M} {V : Set M} {B : S × ℝ → M}
  {p : M → S} {t : M → ℝ} {δ : ℝ} (hC : IsSeamCollar (k := k) seam V B p t δ)
  {R : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin q]→L[ℝ] ℝ}
  {R' : (x : M × M) →
    TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}

include hC in
/-- **Half readings give continuity across the axes** in collar charts. -/
theorem IsSeamCollar.isAxisContinuous_collarReading (hR : HasHalfReadings seam p t R R') (s : S)
    {W : Set (SquashedCoordinates k)} (hW : W ⊆ collarChartDomain s s δ) :
    IsAxisContinuous W (collarReading B s s R) := by
  set σ : EuclideanSpace ℝ (Fin k) → S := ⇑(extChartAt (𝓡 k) s).symm
  have hpt : ∀ {r : S} {a : ℝ}, a ∈ Ioo (-δ) δ → p (B (r, a)) = r ∧ t (B (r, a)) = a :=
    fun {r a} ha => (hC.param_mem (r, a) ⟨trivial, ha⟩).2
  have hoff : ∀ {r : S} {a : ℝ}, a ∈ Ioo (-δ) δ → a ≠ 0 → B (r, a) ∉ range seam := by
    rintro r a ha ha0 ⟨r', hr'⟩
    have h := congrArg t hr'
    rw [← hC.param_zero, (hpt ⟨neg_neg_of_pos hC.pos, hC.pos⟩).2, (hpt ha).2] at h
    exact ha0 h.symm
  set Z := SquashedCoordinates k
  set π₁ : Z →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ _ (ℝ × ℝ))
  set π₂ : Z →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ _ (ℝ × ℝ))
  refine fun v c u hc => ⟨fun hz hu => ?_, fun hz hu => ?_⟩
  · obtain ⟨⟨hv, -⟩, -, hcδ⟩ := hW hz
    have h := (hR.fst (σ v.1) (B (σ v.2, c)) (hoff hcδ hc)).continuousAt_pullback
      (κ := collarChart B s s) (isOpen_collarChartDomain s s δ)
      (fun z hz => hC.contMDiffAt_collarChart hz)
      ((ContinuousLinearMap.fst ℝ _ (ℝ × ℝ)).prod ((0 : Z →L[ℝ] ℝ).prod π₂)) π₁
      (fun z hz hPz => Prod.ext ((hpt hz.2.1).1.trans (hpt hPz.2.1).1.symm) rfl)
      (fun z hz => (hpt hz.2.1).2)
      (fun y => ((hC.contMDiff_height.comp contMDiff_fst) y).mdifferentiableAt (by simp))
      (z₀ := (v, (0, c))) (e := (0, (1, 0))) (hW hz)
      (Prod.ext (hC.param_zero _) rfl) (fun a => by simp [π₂])
      (fun a => by simp [π₁]) (u := u) hu
    exact h.congr (Eventually.of_forall fun a => congrArg (fun z => collarReading B s s R z u)
      (show ((v, (0, c)) : Z) + a • (0, ((1 : ℝ), (0 : ℝ))) = (v, (a, c)) by simp))
  · obtain ⟨⟨-, hv⟩, hcδ, -⟩ := hW hz
    have h := (hR.snd (B (σ v.1, c)) (σ v.2) (hoff hcδ hc)).continuousAt_pullback
      (κ := collarChart B s s) (isOpen_collarChartDomain s s δ)
      (fun z hz => hC.contMDiffAt_collarChart hz)
      ((ContinuousLinearMap.fst ℝ _ (ℝ × ℝ)).prod (π₁.prod (0 : Z →L[ℝ] ℝ))) π₂
      (fun z hz hPz => Prod.ext rfl ((hpt hz.2.2).1.trans (hpt hPz.2.2).1.symm))
      (fun z hz => (hpt hz.2.2).2)
      (fun y => ((hC.contMDiff_height.comp contMDiff_snd) y).mdifferentiableAt (by simp))
      (z₀ := (v, (c, 0))) (e := (0, (0, 1))) (hW hz)
      (Prod.ext rfl (hC.param_zero _)) (fun a => by simp [π₁])
      (fun a => by simp [π₂]) (u := u) hu
    exact h.congr (Eventually.of_forall fun a => congrArg (fun z => collarReading B s s R z u)
      (show ((v, (c, 0)) : Z) + a • (0, ((0 : ℝ), (1 : ℝ))) = (v, (c, a)) by simp))

end Collar

end QuantisationTheory.BVBFV.SeamRegularisation

end
