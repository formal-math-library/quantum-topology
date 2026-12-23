/-
Monopoles of a manifold seen in the coordinates of a long flat neck.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndDecayClose
import Canon.Lemmas.SeibergWitten.Cylinder.FlatEstimate
import Canon.Lemmas.SeibergWitten.Cylinder.NeckConvergence
import Canon.Lemmas.SeibergWitten.Cylinder.NeckEnergy
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.Collar

/-!
# Monopoles on a neck of a manifold

Let `Φ` map the slab `|y 2| < ℓ` into a flat region of a framed manifold, carry the coordinate
fields to the frame and be periodic under horizontal periods.  A smooth monopole of the manifold
pulls back to a periodic monopole on the slab of three-space.  If its spinor and
its energy on the neck are bounded and the periods have irrational slope, it is therefore as close
as wished to the constant solution at a fixed distance from the ends, and in the unitary gauge it
has energy exponentially small in the distance from them.

## Main results

* `SeibergWitten.Cylinder.seibergWittenAt_of_isFlatRegion`: the equations over a flat region.
* `SeibergWitten.Cylinder.pullback_of_isFlatRegion`: the pulled back monopole.
* `SeibergWitten.Cylinder.exists_neckEnergy_le_of_bounded`: the decay on a neck of three-space.
* `SeibergWitten.Cylinder.exists_neckEnergy_le_of_isFlatRegion`: the decay on a neck of a manifold.
* `SeibergWitten.Cylinder.unitaryField_eq_gauge_of_isFlatRegion`: the gauge transformation on
  the manifold.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

/-- A smooth map of the line into an open interval around `0` which fixes a smaller one. -/
theorem exists_contDiff_clamp {ℓ ℓ' : ℝ} (hℓ0 : 0 < ℓ) (hℓ : ℓ' < ℓ) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, |h t| < ℓ) ∧ ∀ t, |t| ≤ ℓ' → ∀ᶠ s in 𝓝 t, h s = s := by
  obtain ⟨a, ha, haℓ⟩ := exists_between (max_lt hℓ0 hℓ)
  obtain ⟨c, hac, hcℓ⟩ := exists_between haℓ
  obtain ⟨ha0, ha'⟩ := max_lt_iff.1 ha
  let b : ContDiffBump (0 : ℝ) := ⟨a, c, ha0, hac⟩
  refine ⟨fun t => b t * t, b.contDiff.mul contDiff_id, fun t => ?_, fun t ht => ?_⟩
  · rw [abs_mul, abs_of_nonneg b.nonneg]
    by_cases h : |t| < c
    · exact ((mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans h.le).trans_lt hcℓ
    · rw [b.zero_of_le_dist (le_of_le_of_eq (not_lt.1 h) (by simp)), zero_mul]
      linarith
  · filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (ht.trans_lt ha')]
      with s (hs : |s| < a)
    rw [b.one_of_mem_closedBall (by simpa [Real.dist_eq] using hs.le), one_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M}

/-- **The equations over a flat region** are those of flat space. -/
theorem seibergWittenAt_of_isFlatRegion (hU : IsFlatRegion he u U) {x : M} (hx : x ∈ U)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {η₀ : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ} {y : Fin 3 → ℝ}
    (hη₀ : ∀ k, η₀ y ![stdFrame (k + 1) y, stdFrame (k + 2) y] = η x ![e (k + 1) x, e (k + 2) x])
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    seibergWittenAt he u η x J = seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η₀ y J := by
  have hs : ∀ i, spinCoeff he i x = 0 := fun i => by
    ext <;> simp [spinCoeff, frameLeviCivitaCoeff, hU.structureFunction_eq x hx]
  have hd : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : M → W} {c : W},
      (∀ z ∈ U, f z = c) → ∀ i, frameDeriv e i f x = 0 := by
    intro W _ _ f c hf i
    have h : f =ᶠ[𝓝 x] fun _ => c := Filter.mem_of_superset (hU.isOpen.mem_nhds hx) hf
    rw [frameDeriv, h.mfderiv_eq, mfderiv_const]
    rfl
  have hdn := hd (f := fun z => imQ (direction he u z)) fun z hz =>
    congrArg imQ (hU.direction_eq z hz)
  have hdd := hd hU.direction_eq
  refine Prod.ext ?_ (funext fun k => ?_) <;>
    simp only [seibergWittenAt, dirac, spinorDeriv, curvature, direction_stdFrame,
      (stdFrame_flat _).1, (stdFrame_flat _).2.1, (stdFrame_flat _).2.2, hs, hdn, hdd,
      hU.structureFunction_eq x hx, hU.direction_eq x hx, hη₀, frameDeriv_stdFrame_apply,
      fderiv_fun_const, Pi.zero_apply, zero_apply]

/-- **The pulled back monopole**: along a map of a slab into a flat region which carries the
coordinate fields to the frame, a smooth monopole of the region is one of flat space on the
slab. -/
theorem pullback_of_isFlatRegion (hU : IsFlatRegion he u U) {Φ : (Fin 3 → ℝ) → M} {ℓ : ℝ}
    (hΦ : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) I ∞ Φ (slab ℓ)) (hΦU : MapsTo Φ (slab ℓ) U)
    (hΦd : ∀ y ∈ slab ℓ, ∀ k, mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) = e k (Φ y)) {r : ℝ}
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ x ∈ U, ∀ k, η x ![e (k + 1) x, e (k + 2) x] = r * (Pi.single 0 1 : Fin 3 → ℝ) k)
    {η₀ : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη₀ : ∀ y k, η₀ y ![stdFrame (k + 1) y, stdFrame (k + 2) y] =
      r * (Pi.single 0 1 : Fin 3 → ℝ) k)
    {w : M → ℍ[ℝ] × (Fin 3 → ℝ)} (hw : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w U)
    (hsol : ∀ x ∈ U, seibergWittenAt he u η x (w x, fun i => frameDeriv e i w x) = 0) :
    ContDiffOn ℝ ∞ (fun y => w (Φ y)) (slab ℓ) ∧ ∀ y ∈ slab ℓ,
      seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η₀ y
        (w (Φ y), fun i => fderiv ℝ (fun z => w (Φ z)) y (Pi.single i 1)) = 0 := by
  refine ⟨(hw.comp hΦ hΦU).contDiffOn, fun y hy => ?_⟩
  have hd : ∀ i, fderiv ℝ (fun z => w (Φ z)) y (Pi.single i 1) = frameDeriv e i w (Φ y) :=
    fun i => by
    rw [frameDeriv, ← hΦd y hy i, ← mfderiv_eq_fderiv, show (fun z => w (Φ z)) = w ∘ Φ from rfl,
      mfderiv_comp y
        ((hw.contMDiffAt (hU.isOpen.mem_nhds (hΦU hy))).mdifferentiableAt (by simp))
        ((hΦ.contMDiffAt ((isOpen_slab ℓ).mem_nhds hy)).mdifferentiableAt (by simp))]
    rfl
  simp only [hd]
  rw [← seibergWittenAt_of_isFlatRegion hU (hΦU hy) (η := η)
    fun k => (hη₀ y k).trans (hη _ (hΦU hy) k).symm]
  exact hsol _ (hΦU hy)

omit [IsManifold I ∞ M] in
/-- A smooth periodic field of a slab continued from a smaller one to a smooth periodic field of
three-space. -/
theorem exists_periodic_extension {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v : (Fin 3 → ℝ) → V} {ℓ ℓ' : ℝ} (hℓ0 : 0 < ℓ) (hℓ : ℓ' < ℓ)
    (hv : ContDiffOn ℝ ∞ v (slab ℓ)) {L : Set (Fin 3 → ℝ)} (hL : ∀ l ∈ L, l 2 = 0)
    (hvL : ∀ l ∈ L, ∀ y ∈ slab ℓ, v (y + l) = v y) :
    ∃ f : (Fin 3 → ℝ) → V, ContDiff ℝ ∞ f ∧ (∀ l ∈ L, ∀ y, f (y + l) = f y) ∧
      ∀ y : Fin 3 → ℝ, |y 2| ≤ ℓ' → f =ᶠ[𝓝 y] v := by
  obtain ⟨h, hh, hhℓ, hheq⟩ := exists_contDiff_clamp hℓ0 hℓ
  set σ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => Function.update y 2 (h (y 2))
  have hσ : ∀ y, σ y ∈ slab ℓ := fun y => by simpa [σ, mem_slab] using hhℓ (y 2)
  have hσs : ContDiff ℝ ∞ σ := contDiff_pi.2 fun i => by
    by_cases hi : i = 2
    · subst hi
      simpa [σ, Function.comp_def] using hh.comp (contDiff_apply ℝ ℝ (2 : Fin 3))
    · simpa [σ, Function.update_of_ne hi] using contDiff_apply ℝ ℝ i
  refine ⟨fun y => v (σ y), contDiff_iff_contDiffAt.2 fun y =>
    (hv.contDiffAt ((isOpen_slab ℓ).mem_nhds (hσ y))).comp y hσs.contDiffAt,
    fun l hl y => ?_, fun y hy => ?_⟩
  · have hadd : σ (y + l) = σ y + l := funext fun i => by
      by_cases hi : i = 2
      · subst hi
        simp [σ, hL l hl]
      · simp [σ, Function.update_of_ne hi]
    simp only [hadd, hvL l hl _ (hσ y)]
  · filter_upwards [((continuous_apply 2).tendsto y).eventually (hheq _ hy)] with z hz
    simp [σ, hz]

/-- The field in the unitary gauge depends only on the configuration nearby. -/
theorem unitaryField_congr {r : ℝ} {ψ φ : (Fin 3 → ℝ) → ℍ[ℝ]}
    {a b : (Fin 3 → ℝ) → Fin 3 → ℝ} {x : Fin 3 → ℝ} (hψ : ψ =ᶠ[𝓝 x] φ) (ha : a x = b x) :
    unitaryField r ψ a x = unitaryField r φ b x := by
  have h1 : (fun y => -(ψ y).imI / √(alphaSq (ψ y))) =ᶠ[𝓝 x]
      fun y => -(φ y).imI / √(alphaSq (φ y)) := hψ.mono fun y hy => by simp [hy]
  have h2 : (fun y => (ψ y).re / √(alphaSq (ψ y))) =ᶠ[𝓝 x]
      fun y => (φ y).re / √(alphaSq (φ y)) := hψ.mono fun y hy => by simp [hy]
  simp only [unitaryField, h1.fderiv_eq, h2.fderiv_eq, hψ.eq_of_nhds, ha]

/-- **Bounded monopoles decay along long necks**: with periods of a family with slice nets and
bounds of the spinor and the energy, the monopole is `ε`-close to the constant solution at a fixed
distance `D` from the ends, and in the unitary gauge it is as close and its energy is at most
`B θ ^ k ε` at distance `2 k` further inside.  The rates depend on `r` only and `D` on the nets
and the bounds, not on the member of the family. -/
theorem exists_neckEnergy_le_of_bounded {r : ℝ} (hr : 0 < r) {𝓛 : Set (Set (Fin 3 → ℝ))}
    (hnets : HasSliceNets 𝓛) :
    ∃ δ θ B : ℝ, 0 < δ ∧ 0 < θ ∧ θ < 1 ∧ 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ m E₀ : ℝ, ∃ D : ℝ,
      ∀ A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ), (∀ y, A y 2 = y 2) →
      ∀ L ∈ 𝓛, (∀ l ∈ L, l 2 = 0) → (∀ i : Fin 3, i ≠ 2 → A (Pi.single i 1) ∈ L) →
      ∀ η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ x k, η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] =
        r * (Pi.single 0 1 : Fin 3 → ℝ) k) →
      ∀ (ℓ : ℝ) (v : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ)), ContDiffOn ℝ ∞ v (slab ℓ) →
      (∀ l ∈ L, ∀ y ∈ slab ℓ, v (y + l) = v y) →
      (∀ y ∈ slab ℓ, seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η y
        (v y, fun i => fderiv ℝ v y (Pi.single i 1)) = 0) →
      (∀ y ∈ slab ℓ, ‖(v y).1‖ ^ 2 ≤ m) →
      (∀ z z' : ℝ, -ℓ < z → z ≤ z' → z' < ℓ → ∫ y in Icc ![0, 0, z] ![1, 1, z'],
        ((alphaSq (v y).1 - betaSq (v y).1) / 4 - r) ^ 2 ≤ E₀) →
      (∀ y : Fin 3 → ℝ, |y 2| ≤ ℓ - D →
        |alphaSq (v y).1 - 4 * r| ≤ ε ∧ betaSq (v y).1 ≤ ε) ∧
      ∀ (c : ℝ) (N : ℕ), |c| + N + 1 ≤ ℓ - D →
        ∃ w : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ), ContDiff ℝ 2 w ∧
          (∀ i : Fin 3, i ≠ 2 → ∀ x, w (x + A (Pi.single i 1)) = w x) ∧
          (∀ y : Fin 3 → ℝ, |y 2 - c| < N →
            w =ᶠ[𝓝 (A y)] unitaryField r (fun z => (v z).1) (fun z => (v z).2) ∧
            (w (A y)).1.imI = 0 ∧ pairing (w (A y)) (w (A y)) ≤ (5 + 12 / r) * ε ∧
            (∑ j, (fderiv ℝ w (A y) (Pi.single j 1)).1.re ^ 2) ≤ (5 + 12 / r) * ε ∧
            seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η (A y)
              ((((2 * √r : ℝ) : ℍ[ℝ]) + (w (A y)).1, (w (A y)).2),
                fun i => ((fderiv ℝ w (A y) (Pi.single i 1)).1,
                  (fderiv ℝ w (A y) (Pi.single i 1)).2)) = 0) ∧
          ∀ k : ℕ, 1 ≤ k → 2 * k ≤ N → neckEnergy A w (c - (N - 2 * k)) (c + (N - 2 * k)) ≤
            B * θ ^ k * ε := by
  obtain ⟨δ, θ, B, hδ, hθ, hθ1, hB, hdecay⟩ := exists_neckEnergy_le_of_close hr
  refine ⟨δ, θ, B, hδ, hθ, hθ1, hB, fun ε hε hεδ m E₀ => ?_⟩
  obtain ⟨D₀, hD⟩ := exists_neck_convergence (M := m) (E₀ := E₀) hr hnets hε
  refine ⟨max D₀ 0 + 2, fun A hA L hL𝓛 hL hAL η hη ℓ v hv hvL hsw hm hE => ?_⟩
  by_cases hℓ : ℓ ≤ 1
  · refine ⟨fun y hy => ?_, fun c N hN => ?_⟩
    · exfalso
      linarith [abs_nonneg (y 2), le_max_right D₀ 0]
    · exfalso
      linarith [abs_nonneg c, le_max_right D₀ 0, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  rw [not_le] at hℓ
  obtain ⟨f, hf, hfL, hfv⟩ := exists_periodic_extension (ℓ' := ℓ - 1) (by linarith)
    (by linarith) hv hL hvL
  set ψ : (Fin 3 → ℝ) → ℍ[ℝ] := fun y => (f y).1
  set a : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => (f y).2
  have hψd : ∀ y i, (fderiv ℝ ψ y (Pi.single i 1), fderiv ℝ a y (Pi.single i 1)) =
      fderiv ℝ f y (Pi.single i 1) := fun y i => by
    rw [show ψ = fun z => (f z).1 from rfl, show a = fun z => (f z).2 from rfl,
      fderiv.fst (hf.differentiable (by simp) y), fderiv.snd (hf.differentiable (by simp) y)]
    rfl
  have hsw' : ∀ y : Fin 3 → ℝ, |y 2| < ℓ - 1 →
      seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η y ((ψ y, a y),
        fun i => (fderiv ℝ ψ y (Pi.single i 1), fderiv ℝ a y (Pi.single i 1))) = 0 := fun y hy => by
    simp only [hψd, ψ, a, Prod.mk.eta, (hfv y hy.le).fderiv_eq, (hfv y hy.le).eq_of_nhds]
    exact hsw y (mem_slab.2 (by linarith))
  have hconv := hD L hL𝓛 (ℓ - 1) ψ a
    (IsNeckMonopole.of_seibergWittenAt (fun x _ => hη x) hf.fst hf.snd
      hsw' fun l hl _ y => by simp [ψ, hfL l hl y])
    (fun y hy => (alphaSq_add_betaSq (ψ y)).trans_le (by
      simp only [ψ, (hfv y hy.le).eq_of_nhds]
      exact hm y (mem_slab.2 (by linarith))))
    (fun z z' h1 h2 h3 => by
      refine le_of_eq_of_le (setIntegral_congr_fun measurableSet_Icc fun y hy => ?_)
        (hE z z' (by linarith) h2 (by linarith))
      have hl := hy.1 2
      have hu := hy.2 2
      simp only [Matrix.cons_val] at hl hu
      simp only [ψ, (hfv y (abs_le.2 ⟨by linarith, by linarith⟩)).eq_of_nhds])
  refine ⟨fun y hy => ?_, fun c N hN => ?_⟩
  · obtain ⟨hβ, hα, -, -⟩ := hconv y (by linarith [le_max_left D₀ 0])
    simp only [ψ, (hfv y (by linarith [le_max_right D₀ 0])).eq_of_nhds] at hβ hα
    exact ⟨hα, hβ⟩
  have hy2 : ∀ y : Fin 3 → ℝ, |y 2 - c| ≤ N + 1 → |A y 2| ≤ ℓ - (max D₀ 0 + 2) := fun y hy => by
    rw [hA]
    linarith [abs_sub_abs_le_abs_sub (y 2) c]
  obtain ⟨w, hw, hwper, hwu, hwk⟩ := hdecay A hA η hη ψ a
    (hf.fst.of_le (WithTop.coe_le_coe.2 le_top))
    (hf.snd.of_le (WithTop.coe_le_coe.2 le_top))
    (fun i hi x => by simp [ψ, a, hfL _ (hAL i hi) x]) c N ε hεδ fun y hy => by
      obtain ⟨hβ, hα, hder, -⟩ := hconv (A y) (by linarith [hy2 y hy, le_max_left D₀ 0])
      refine ⟨hα, hβ, fun k => le_trans ?_ (hder k),
        hsw' (A y) (by linarith [hy2 y hy, le_max_right D₀ 0])⟩
      exact le_add_of_nonneg_right (by unfold betaSq; positivity)
  refine ⟨w, hw, hwper, fun y hy => ⟨(hwu y hy).1.trans ?_, (hwu y hy).2⟩, hwk⟩
  have hin : A y ∈ slab (ℓ - 1) :=
    mem_slab.2 (by linarith [hy2 y (by linarith), le_max_right D₀ 0])
  filter_upwards [(isOpen_slab (ℓ - 1)).eventually_mem hin] with z hz
  exact unitaryField_congr ((hfv z (le_of_lt hz)).mono fun y hy => by simp [ψ, hy])
    (by simp [a, (hfv z (le_of_lt hz)).eq_of_nhds])

/-- **Monopoles decay along long necks of a manifold**: for periodic charts of a flat region the
constants depend on the periods and the bounds only, not on the frame, the length or the
monopole. -/
theorem exists_neckEnergy_le_of_isFlatRegion {r : ℝ} (hr : 0 < r)
    (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (hA : ∀ y, A y 2 = y 2) {R : ℝ}
    {L : Set (Fin 3 → ℝ)} (hL : ∀ l ∈ L, l 2 = 0)
    (hAL : ∀ i : Fin 3, i ≠ 2 → A (Pi.single i 1) ∈ L)
    (hbox : ∀ x : Fin 3 → ℝ, ∃ l ∈ L, |(x + l) 0| ≤ R ∧ |(x + l) 1| ≤ R)
    (hdense : Dense ((fun l : Fin 3 → ℝ => l 1) '' L)) :
    ∃ δ θ B : ℝ, 0 < δ ∧ 0 < θ ∧ θ < 1 ∧ 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ m E₀ : ℝ, ∃ D : ℝ,
      ∀ (e : Fin 3 → (x : M) → TangentSpace I x) (he : IsLocalFrameOn I E ∞ e univ)
        (u : (x : M) → TangentSpace I x) (U : Set M), IsFlatRegion he u U →
      ∀ (Φ : (Fin 3 → ℝ) → M) (ℓ : ℝ), ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) I ∞ Φ (slab ℓ) →
      MapsTo Φ (slab ℓ) U →
      (∀ y ∈ slab ℓ, ∀ k, mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) = e k (Φ y)) →
      (∀ l ∈ L, ∀ y ∈ slab ℓ, Φ (y + l) = Φ y) →
      ∀ η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ x ∈ U, ∀ k, η x ![e (k + 1) x, e (k + 2) x] = r * (Pi.single 0 1 : Fin 3 → ℝ) k) →
      ∀ η₀ : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ y k, η₀ y ![stdFrame (k + 1) y, stdFrame (k + 2) y] =
        r * (Pi.single 0 1 : Fin 3 → ℝ) k) →
      ∀ v : M → ℍ[ℝ] × (Fin 3 → ℝ), ContMDiffOn I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ v U →
      (∀ x ∈ U, seibergWittenAt he u η x (v x, fun i => frameDeriv e i v x) = 0) →
      (∀ y ∈ slab ℓ, ‖(v (Φ y)).1‖ ^ 2 ≤ m) →
      (∀ z z' : ℝ, -ℓ < z → z ≤ z' → z' < ℓ → ∫ y in Icc ![0, 0, z] ![1, 1, z'],
        ((alphaSq (v (Φ y)).1 - betaSq (v (Φ y)).1) / 4 - r) ^ 2 ≤ E₀) →
      (∀ y : Fin 3 → ℝ, |y 2| ≤ ℓ - D →
        |alphaSq (v (Φ y)).1 - 4 * r| ≤ ε ∧ betaSq (v (Φ y)).1 ≤ ε) ∧
      ∀ (c : ℝ) (N : ℕ), |c| + N + 1 ≤ ℓ - D →
        ∃ w : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ), ContDiff ℝ 2 w ∧
          (∀ i : Fin 3, i ≠ 2 → ∀ x, w (x + A (Pi.single i 1)) = w x) ∧
          (∀ y : Fin 3 → ℝ, |y 2 - c| < N →
            w =ᶠ[𝓝 (A y)] unitaryField r (fun z => (v (Φ z)).1) (fun z => (v (Φ z)).2) ∧
            (w (A y)).1.imI = 0 ∧ pairing (w (A y)) (w (A y)) ≤ (5 + 12 / r) * ε ∧
            (∑ j, (fderiv ℝ w (A y) (Pi.single j 1)).1.re ^ 2) ≤ (5 + 12 / r) * ε ∧
            seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η₀ (A y)
              ((((2 * √r : ℝ) : ℍ[ℝ]) + (w (A y)).1, (w (A y)).2),
                fun i => ((fderiv ℝ w (A y) (Pi.single i 1)).1,
                  (fderiv ℝ w (A y) (Pi.single i 1)).2)) = 0) ∧
          ∀ k : ℕ, 1 ≤ k → 2 * k ≤ N → neckEnergy A w (c - (N - 2 * k)) (c + (N - 2 * k)) ≤
            B * θ ^ k * ε := by
  obtain ⟨δ, θ, B, hδ, hθ, hθ1, hB, h⟩ :=
    exists_neckEnergy_le_of_bounded hr (.singleton hL hbox hdense)
  refine ⟨δ, θ, B, hδ, hθ, hθ1, hB, fun ε hε hεδ m E₀ => ?_⟩
  obtain ⟨D, hD⟩ := h ε hε hεδ m E₀
  refine ⟨D, fun e he u U hU Φ ℓ hΦ hΦU hΦd hΦL η hη η₀ hη₀ v hv hsol hm hE => ?_⟩
  obtain ⟨hs, heq⟩ := pullback_of_isFlatRegion hU hΦ hΦU hΦd hη hη₀ hv hsol
  exact hD A hA L rfl hL hAL η₀ hη₀ ℓ (fun y => v (Φ y)) hs
    (fun l hl y hy => congrArg v (hΦL l hl y hy)) heq hm hE

/-- The action of a complex number on spinors for the first direction as a phase. -/
theorem spinorSMul_single (z : ℂ) (q : ℍ[ℝ]) :
    spinorSMul (Pi.single 0 1) z q = phaseRotate z.re (-z.im) q := by
  have h0 : (imQ (Pi.single 0 1)).re = 0 := rfl
  have h1 : (imQ (Pi.single 0 1)).imI = 1 := rfl
  have h2 : (imQ (Pi.single 0 1)).imJ = 0 := rfl
  have h3 : (imQ (Pi.single 0 1)).imK = 0 := rfl
  obtain ⟨r0, r1, r2, r3⟩ := phaseRotate_components z.re (-z.im) q
  ext <;> simp [spinorSMul, r0, r1, r2, r3, h0, h1, h2, h3] <;> ring

/-- The phase `conj α / |α|` of a spinor. -/
def unitaryPhase (q : ℍ[ℝ]) : ℂ :=
  ((q.re / √(alphaSq q) : ℝ) : ℂ) + ((-q.imI / √(alphaSq q) : ℝ) : ℂ) * Complex.I

/-- The phase is smooth where `α` has no zero. -/
theorem contDiffAt_unitaryPhase {q : ℍ[ℝ]} (hq : alphaSq q ≠ 0) :
    ContDiffAt ℝ ∞ unitaryPhase q := by
  have hpos : 0 < alphaSq q := lt_of_le_of_ne (by unfold alphaSq; positivity) (Ne.symm hq)
  let re' : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (QuaternionAlgebra.reₗ (-1) 0 (-1))
  let imI' : ℍ[ℝ] →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (QuaternionAlgebra.imIₗ (-1) 0 (-1))
  have h0 : ContDiff ℝ ∞ fun z : ℍ[ℝ] => z.re := re'.contDiff
  have h1 : ContDiff ℝ ∞ fun z : ℍ[ℝ] => z.imI := imI'.contDiff
  have hS : ContDiffAt ℝ ∞ (fun z : ℍ[ℝ] => √(alphaSq z)) q :=
    ((h0.pow 2).add (h1.pow 2)).contDiffAt.sqrt hq
  have hp : ContDiffAt ℝ ∞ (fun z : ℍ[ℝ] => z.re / √(alphaSq z)) q :=
    h0.contDiffAt.div hS (Real.sqrt_pos.2 hpos).ne'
  have hm : ContDiffAt ℝ ∞ (fun z : ℍ[ℝ] => -z.imI / √(alphaSq z)) q :=
    h1.contDiffAt.neg.div hS (Real.sqrt_pos.2 hpos).ne'
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ hp).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ hm).mul contDiffAt_const)

/-- It has modulus one there. -/
theorem norm_unitaryPhase {q : ℍ[ℝ]} (hq : alphaSq q ≠ 0) : ‖unitaryPhase q‖ = 1 := by
  have hpos : 0 < alphaSq q := lt_of_le_of_ne (by unfold alphaSq; positivity) (Ne.symm hq)
  have hre : (unitaryPhase q).re = q.re / √(alphaSq q) := by simp [unitaryPhase]
  have him : (unitaryPhase q).im = -q.imI / √(alphaSq q) := by simp [unitaryPhase]
  rw [Complex.norm_def, Complex.normSq_apply, hre, him, div_mul_div_comm, div_mul_div_comm,
    Real.mul_self_sqrt hpos.le, ← add_div, show q.re * q.re + -q.imI * -q.imI = alphaSq q by
      unfold alphaSq; ring, div_self hq, Real.sqrt_one]

/-- **The field in the unitary gauge is a gauge image**, by the phase, of the configuration. -/
theorem unitaryField_eq_gauge (r : ℝ) {ψ : (Fin 3 → ℝ) → ℍ[ℝ]}
    (a : (Fin 3 → ℝ) → Fin 3 → ℝ) {y : Fin 3 → ℝ} (hψ : DifferentiableAt ℝ ψ y)
    (hy : alphaSq (ψ y) ≠ 0) :
    ((2 * √r : ℝ) : ℍ[ℝ]) + (unitaryField r ψ a y).1 =
        spinorSMul (Pi.single 0 1) (unitaryPhase (ψ y))⁻¹ (ψ y) ∧
      ∀ i, (unitaryField r ψ a y).2 i = a y i + 2 * ((unitaryPhase (ψ y))⁻¹ *
        fderiv ℝ (fun z => unitaryPhase (ψ z)) y (Pi.single i 1)).im := by
  have hn1 : Complex.normSq (unitaryPhase (ψ y)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_unitaryPhase hy, one_pow]
  have hre : ∀ q, (unitaryPhase q).re = q.re / √(alphaSq q) := fun q => by simp [unitaryPhase]
  have him : ∀ q, (unitaryPhase q).im = -q.imI / √(alphaSq q) := fun q => by simp [unitaryPhase]
  refine ⟨?_, fun i => ?_⟩
  · simp only [unitaryField, add_sub_cancel, spinorSMul_single, Complex.inv_re, Complex.inv_im,
      hn1, div_one, hre, him, neg_neg]
  have hgd : DifferentiableAt ℝ (fun z => unitaryPhase (ψ z)) y :=
    ((contDiffAt_unitaryPhase hy).differentiableAt (by simp)).comp y hψ
  have hgre : fderiv ℝ (fun z => (ψ z).re / √(alphaSq (ψ z))) y (Pi.single i 1) =
      (fderiv ℝ (fun z => unitaryPhase (ψ z)) y (Pi.single i 1)).re := by
    rw [show (fun z => (ψ z).re / √(alphaSq (ψ z))) =
        Complex.reCLM ∘ fun z => unitaryPhase (ψ z) from
      funext fun z => (hre (ψ z)).symm, (Complex.reCLM.hasFDerivAt.comp y hgd.hasFDerivAt).fderiv]
    rfl
  have hgim : fderiv ℝ (fun z => -(ψ z).imI / √(alphaSq (ψ z))) y (Pi.single i 1) =
      (fderiv ℝ (fun z => unitaryPhase (ψ z)) y (Pi.single i 1)).im := by
    rw [show (fun z => -(ψ z).imI / √(alphaSq (ψ z))) =
        Complex.imCLM ∘ fun z => unitaryPhase (ψ z) from
      funext fun z => (him (ψ z)).symm, (Complex.imCLM.hasFDerivAt.comp y hgd.hasFDerivAt).fderiv]
    rfl
  simp only [unitaryField, hgre, hgim, Complex.mul_im, Complex.inv_re, Complex.inv_im, hn1,
    div_one, hre, him]
  ring

/-- **The unitary gauge on the manifold**: on the image of the slab, where `α` has no zero, the
field in the unitary gauge is the image of the monopole under the gauge transformation by the
phase. -/
theorem unitaryField_eq_gauge_of_isFlatRegion (hU : IsFlatRegion he u U)
    {Φ : (Fin 3 → ℝ) → M} {ℓ : ℝ} (hΦ : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) I ∞ Φ (slab ℓ))
    (hΦU : MapsTo Φ (slab ℓ) U)
    (hΦd : ∀ y ∈ slab ℓ, ∀ k, mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) = e k (Φ y))
    (r : ℝ) {v : M → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hv : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ v U) {y : Fin 3 → ℝ} (hy : y ∈ slab ℓ)
    (hy0 : alphaSq (v (Φ y)).1 ≠ 0) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun x => unitaryPhase (v x).1) (Φ y) ∧
      ((2 * √r : ℝ) : ℍ[ℝ]) +
          (unitaryField r (fun z => (v (Φ z)).1) (fun z => (v (Φ z)).2) y).1 =
        spinorSMul (direction he u (Φ y)) (unitaryPhase (v (Φ y)).1)⁻¹ (v (Φ y)).1 ∧
      ∀ i, (unitaryField r (fun z => (v (Φ z)).1) (fun z => (v (Φ z)).2) y).2 i =
        (v (Φ y)).2 i + 2 * ((unitaryPhase (v (Φ y)).1)⁻¹ *
          frameDeriv e i (fun x => unitaryPhase (v x).1) (Φ y)).im := by
  have hv1 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => (v x).1) (Φ y) :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contDiff.contMDiff.contMDiffAt.comp (Φ y)
      (hv.contMDiffAt (hU.isOpen.mem_nhds (hΦU hy)))
  have hγ : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun x => unitaryPhase (v x).1) (Φ y) :=
    (contDiffAt_unitaryPhase hy0).contMDiffAt.comp (Φ y) hv1
  have hΦy := hΦ.contMDiffAt ((isOpen_slab ℓ).mem_nhds hy)
  obtain ⟨h1, h2⟩ := unitaryField_eq_gauge r (ψ := fun z => (v (Φ z)).1) (fun z => (v (Φ z)).2)
    ((contMDiffAt_iff_contDiffAt.1 (hv1.comp y hΦy)).differentiableAt (by simp)) hy0
  refine ⟨hγ, by rw [hU.direction_eq _ (hΦU hy)]; exact h1, fun i => (h2 i).trans ?_⟩
  rw [frameDeriv, ← hΦd y hy i, ← mfderiv_eq_fderiv,
    show (fun z => unitaryPhase (v (Φ z)).1) = (fun x => unitaryPhase (v x).1) ∘ Φ from rfl,
    mfderiv_comp y (hγ.mdifferentiableAt (by simp)) (hΦy.mdifferentiableAt (by simp))]
  rfl

end SeibergWitten.Cylinder
