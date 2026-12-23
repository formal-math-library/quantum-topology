/-
The limit of monopoles of the solid torus along its end.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.ChangeField
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.EndLimit
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Decay

/-!
# The limit along the end of the solid torus

A monopole of the piece, of any field with the direction of the core field outside a compact set,
has its spinor within a square integrable function of the constant one on the flat end, whose
periods have dense slope for an irrational twist.  So far out `|α|²` is close to `4 r` and `|β|²`
to zero.

## Main results

* `SeibergWitten.SolidTorus.gaussCurvature_eq_zero`: the end is flat.
* `SeibergWitten.SolidTorus.IsSolidTorusCover.exists_forall_close`: the limit.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Function Quaternion Manifold Real MeasureTheory SeibergWitten.Cylinder

noncomputable section

namespace SeibergWitten.SolidTorus

variable {q : ℝ → ℝ} {s ℓ r : ℝ}

/-- Where the metric factor is `1 / σ` the plane is flat. -/
theorem gaussCurvature_eq_zero {A : ℝ} (hA : ∀ σ, A ≤ σ → q σ = σ⁻¹) {σ : ℝ} (hσ : A < σ)
    (h0 : 0 < σ) : gaussCurvature q σ = 0 := by
  have h1 : radialScale q =ᶠ[𝓝 σ] sqrt := by
    filter_upwards [Ioi_mem_nhds hσ] with t ht
    rw [radialScale, hA t (le_of_lt ht), sqrt_inv, inv_inv]
  have h2 : deriv (radialScale q) =ᶠ[𝓝 σ] fun t => 1 / (2 * √t) := by
    filter_upwards [h1.deriv, Ioi_mem_nhds h0] with t ht ht0
    rw [ht, (hasDerivAt_sqrt (ne_of_gt ht0)).deriv]
  have h3 : HasDerivAt (fun t => 1 / (2 * √t)) (-(1 / (4 * σ * √σ))) σ := by
    have hs := sqrt_pos.2 h0
    refine (((hasDerivAt_sqrt h0.ne').const_mul 2).fun_inv (by positivity)).congr_deriv ?_
      |>.congr_of_eventuallyEq (.of_forall fun t => one_div _)
    field_simp
    rw [sq_sqrt h0.le]
    ring
  rw [gaussCurvature, h1.eq_of_nhds, h2.eq_of_nhds, h2.deriv_eq, h3.deriv]
  have hs := sqrt_pos.2 h0
  field_simp
  rw [sq_sqrt h0.le]
  ring

/-- Linear coordinates which carry two basic periods to the unit squares. -/
def endPeriodEquiv (hℓ : ℓ ≠ 0) (s : ℝ) : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun a => ![ℓ * a 0, -(s * ℓ) * a 0 + 2 * π * a 1, a 2]
      invFun := fun a => ![a 0 / ℓ, (a 1 + s * a 0) / (2 * π), a 2]
      map_add' := fun a b => by funext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c a => by funext i; fin_cases i <;> simp <;> ring
      left_inv := fun a => by
        funext i
        fin_cases i <;> simp <;> field_simp
        ring
      right_inv := fun a => by
        funext i
        fin_cases i <;> simp <;> field_simp
        ring }

namespace IsSolidTorusCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [BoundarylessManifold I M]
  {Φ : (Fin 3 → ℝ) → M}

/-- **Along the end a monopole tends to the constant solution.** -/
theorem exists_forall_close (hΦ : IsSolidTorusCover I ℓ Φ) (hqs : ContDiff ℝ ∞ q)
    (hq : ∀ σ, 0 ≤ σ → 0 < q σ) (hA : ∀ σ, 2 ≤ σ → q σ = σ⁻¹)
    (hs : Irrational (s * ℓ / (2 * π))) (hr : 0 < r)
    {he : IsLocalFrameOn I E ∞ (pieceFrame I Φ q s) univ} {w : (x : M) → TangentSpace I x}
    (hw : Cylinder.IsEndField he (pieceField I Φ q s) w) {f : M → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hf : Cylinder.IsEndMonopole he w (pieceForm hqs hq s r he) (pieceReference Φ hqs hq s r) f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T, ∀ y, T ≤ coreDistSq y →
      |‖(f (Φ y)).1‖ ^ 2 - normalBetaSq (direction (isLocalFrameOn_endFrame (s := s) hqs hq)
          (torusFrame q s 0) y) (f (Φ y)).1 - 4 * r| ≤ ε ∧
        normalBetaSq (direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y)
          (f (Φ y)).1 ≤ ε := by
  obtain ⟨K, hK, hKw⟩ := hw.exists_compact
  obtain ⟨T₁, hT₁⟩ := (hK.image hΦ.contMDiff_pieceExhaustion.continuous).bddAbove
  set T₀ := max T₁ 0
  set U := {x | T₀ < pieceExhaustion Φ x}
  have hUo : IsOpen U := isOpen_lt continuous_const hΦ.contMDiff_pieceExhaustion.continuous
  have hU0 : U ⊆ {x | 0 < pieceExhaustion Φ x} := fun x hx => (le_max_right T₁ 0).trans_lt hx
  have hU := (hΦ.isRotatedFlatRegion_piece (s := s) (he := he) hqs hq hA).mono hUo hU0
  have hu := hΦ.pieceField_isSmooth (s := s) hqs hq
  have hdir : ∀ x ∈ U, direction he w x = direction he (pieceField I Φ q s) x := fun x hx =>
    hKw x fun hxK => not_lt.2 ((hT₁ ⟨x, hxK, rfl⟩).trans (le_max_left _ _)) hx
  set c := T₀ + log 2 with hcdef
  set t₂ : Fin 3 → ℝ := c • Pi.single 2 1 with ht₂
  set Ψ : (Fin 3 → ℝ) → M := fun y => Φ (endMap s (y + t₂))
  have hc : ∀ y : Fin 3 → ℝ, (y + t₂) 2 = y 2 + c := fun y => by simp [ht₂]
  have hlog : ∀ y : Fin 3 → ℝ, 0 < y 2 → log 2 ≤ (y + t₂) 2 := fun y hy => by
    rw [hc]
    linarith [le_max_right T₁ 0]
  have hΨs : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) I ∞ Ψ :=
    hΦ.contMDiff.comp (contDiff_endMap.comp (contDiff_id.add contDiff_const)).contMDiff
  have hΨU : MapsTo Ψ {y | 0 < y 2} U := fun y (hy : 0 < y 2) => by
    show T₀ < pieceExhaustion Φ (Φ _)
    rw [hΦ.pieceExhaustion_endMap (hlog y hy), hc]
    linarith
  have hΨd : ∀ y : Fin 3 → ℝ, 0 < y 2 → ∀ k,
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Ψ y (Pi.single k 1) =
        flatField he (pieceField I Φ q s) k (Ψ y) := fun y hy k => by
    have htr : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
        (fun z : Fin 3 → ℝ => z + t₂) y (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) :=
      hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id y).add_const _)
    have hend : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) I (Φ ∘ endMap s) (y + t₂) :=
      (hΦ.contMDiff.comp (contDiff_endMap (n := ∞)).contMDiff).mdifferentiableAt (by simp)
    rw [show Ψ = (Φ ∘ endMap s) ∘ fun z => z + t₂ from rfl,
      (hend.hasMFDerivAt.comp y htr).mfderiv]
    exact hΦ.mfderiv_endMap hqs hq hA (hlog y hy) k
  have hlat : ∀ y z : Fin 3 → ℝ, Ψ y = Ψ z ↔ z - y ∈ endLattice s ℓ := fun y z => by
    rw [← add_sub_add_right_eq_sub z y (t₂), ← exists_endMap_add_iff (ℓ := ℓ)]
    exact hΦ.eq_iff _ _
  set A := endPeriodEquiv hΦ.period_pos.ne' s
  have hA0 : ∀ a : Fin 3 → ℝ,
      A a = ![ℓ * a 0, -(s * ℓ) * a 0 + 2 * π * a 1, a 2] := fun a => rfl
  have hη : ∀ x ∈ U, ∀ k, pieceForm hqs hq s r he x
      ![pieceFrame I Φ q s (k + 1) x, pieceFrame I Φ q s (k + 2) x] =
        r * direction he (pieceField I Φ q s) x k := fun x hx k => by
    obtain ⟨y, rfl⟩ := hΦ.surjective x
    have h4 : 4 < coreDistSq y := four_lt_coreDistSq_of_endExhaustion_pos (by
      have := hU0 hx
      rwa [mem_ofPred_eq, pieceExhaustion, hΦ.coverMap_apply periodic_endExhaustion] at this)
    rw [hΦ.pieceForm_apply hqs hq, endPerturbation, frameTwoForm_apply_succ,
      hΦ.direction_pieceField hqs hq, gaussCurvature_eq_zero hA (by linarith) (by linarith),
      add_zero]
    rfl
  have hint : IntegrableOn (fun x => ‖(f x).1 - ((2 * √r : ℝ) : ℍ[ℝ])‖ ^ 2) U
      (frameVolume (pieceFrame I Φ q s)) := by
    refine (hf.memLp_sub.fst.norm.integrable_sq.integrableOn).congr_fun (fun x hx => ?_)
      hUo.measurableSet
    obtain ⟨y, hy, rfl⟩ := hΦ.exists_endMap_eq_of_pos (s := s) (x := x) (hU0 hx)
    simp only [Prod.fst_sub, pieceReference, hΦ.coverMap_apply
      (endMonopole_add hqs hq (isTorusMonopole_zero (s := s) hqs hq hΦ.period_pos hr).1),
      endMonopole_zero_endMap hqs hq hA r hy.le]
  obtain ⟨D, hD⟩ := exists_forall_close_of_end (he := he) hr A (fun y => by simp [hA0])
    (R := ℓ + 2 * π) (L := (endLattice s ℓ : Set (Fin 3 → ℝ)))
    (fun l hl => by
      obtain ⟨m, n, rfl⟩ := mem_endLattice.1 hl
      rfl)
    (ρ := min ℓ π) (lt_min hΦ.period_pos pi_pos)
    (fun l hl hlt => by
      obtain ⟨m, n, rfl⟩ := mem_endLattice.1 hl
      have h0 : |(m : ℝ) * ℓ| < ℓ := (norm_le_pi_norm _ (0 : Fin 3)).trans_lt
        (hlt.trans_le (min_le_left _ _))
      rw [abs_mul, abs_of_pos hΦ.period_pos, mul_lt_iff_lt_one_left hΦ.period_pos] at h0
      have hm : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h0)
      subst hm
      have h1 : |2 * π * (n : ℝ)| < π := by
        have := (norm_le_pi_norm _ (1 : Fin 3)).trans_lt (hlt.trans_le (min_le_right _ _))
        simpa [Real.norm_eq_abs] using this
      rw [abs_mul, abs_of_pos two_pi_pos] at h1
      have hn : n = 0 := Int.abs_lt_one_iff.1 (by
        have : |(n : ℝ)| < 1 := by nlinarith [abs_nonneg (n : ℝ), pi_pos]
        exact_mod_cast this)
      subst hn
      simp)
    (fun i hi => by
      fin_cases i
      · exact mem_endLattice.2 ⟨1, 0, by simp [hA0]⟩
      · exact mem_endLattice.2 ⟨0, 1, by simp [hA0]⟩
      · exact absurd rfl hi)
    (fun x => by
      have hp : (0 : ℝ) < 2 * π := two_pi_pos
      set m : ℤ := -⌊x 0 / ℓ⌋
      set n : ℤ := -⌊(x 1 - s * (m * ℓ)) / (2 * π)⌋
      refine ⟨_, mem_endLattice.2 ⟨m, n, rfl⟩, ?_, ?_⟩
      · have h1 := (le_div_iff₀ hΦ.period_pos).1 (Int.floor_le (x 0 / ℓ))
        have h2 := (div_lt_iff₀ hΦ.period_pos).1 (Int.lt_floor_add_one (x 0 / ℓ))
        simp [m, abs_le]
        constructor <;> linarith [pi_pos]
      · have h1 := (le_div_iff₀ hp).1 (Int.floor_le ((x 1 - s * (m * ℓ)) / (2 * π)))
        have h2 := (div_lt_iff₀ hp).1 (Int.lt_floor_add_one ((x 1 - s * (m * ℓ)) / (2 * π)))
        simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero, n, Int.cast_neg,
          abs_le]
        constructor <;> nlinarith [hΦ.period_pos])
    ((dense_endLattice hs).mono fun x hx => hx)
    hU hu.1 hu.2 hΨs.contMDiffOn hΨU hΨd
    (fun l hl y _ => ((hlat y (y + l)).2 (by simpa using hl)).symm)
    (fun y _ z _ h => (hlat y z).1 h) hη hf.contMDiff.contMDiffOn
    (fun x hx => by
      rw [← seibergWittenAt_congr_direction (u := w) (eventually_of_mem (hUo.mem_nhds hx) hdir)]
      exact hf.equation x)
    hint hε
  refine ⟨max 3 (exp (2 * (D + c))), fun y hy => ?_⟩
  obtain ⟨u, rfl, hu2⟩ := exists_endMap_eq (s := s) (y := y)
    (zero_lt_three.trans_le ((le_max_left _ _).trans hy))
  have hD' : D ≤ (u - t₂) 2 := by
    have h := (le_max_right _ _).trans hy
    rw [coreDistSq_endMap, exp_le_exp] at h
    simp [ht₂]
    linarith
  have h := hD _ hD'
  simp only [Ψ, sub_add_cancel, hΦ.direction_pieceField hqs hq] at h
  exact h

end IsSolidTorusCover

end SeibergWitten.SolidTorus

end
