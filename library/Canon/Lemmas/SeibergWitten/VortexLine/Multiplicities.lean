/-
The orbit sets of monopoles of bounded energy.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.ModelMonopole

/-!
# The orbit set of a monopole

## Main results

* `SeibergWitten.VortexLine.exists_isOrbitMultiplicity`: the degrees of a monopole are the
  multiplicities of an orbit set that belongs to the spin-c structure.
* `SeibergWitten.VortexLine.exists_sum_lt`: the actions of orbit sets are discrete.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.PlaneVortex SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexLine

variable {ι : Type*} [Fintype ι]

/-- Finitely many multiplicities have bounded action. -/
theorem finite_setOf_sum_le {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) (E : ℝ) :
    {m : ι → ℕ | ∑ i, m i * τ i ≤ E}.Finite := by
  refine (Set.Finite.pi fun i => finite_Iic ⌊E / τ i⌋₊).subset fun m hm i _ => ?_
  refine Nat.le_floor ((le_div_iff₀ (hτ i)).2 (le_trans ?_ hm))
  exact Finset.single_le_sum (f := fun i => m i * τ i)
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hτ i).le) (Finset.mem_univ i)

/-- The actions are discrete. -/
theorem exists_sum_lt {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) {E : ℝ}
    (hE : ∀ m : ι → ℕ, ∑ i, m i * τ i ≠ E) :
    ∃ ε > 0, ∀ m : ι → ℕ, ∑ i, m i * τ i ≤ E + ε → ∑ i, m i * τ i < E := by
  have hf := (finite_setOf_sum_le hτ (E + 1)).to_subtype
  obtain ⟨r, hr, h⟩ := Pi.exists_forall_pos_add_lt
    fun m : {m : ι → ℕ | ∑ i, m i * τ i ≤ E + 1} => abs_pos.2 (sub_ne_zero.2 (hE m))
  refine ⟨min 1 r, by positivity, fun m hm => ?_⟩
  have h1 := h ⟨m, hm.trans (by simp)⟩
  by_contra! h2
  rw [abs_of_nonneg (sub_nonneg.2 h2)] at h1
  have := hm.trans (add_le_add_right (min_le_right 1 r) E)
  linarith

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b l W : Y → Fin 3 → ℝ} {κ E L δ : ℝ} {g : ℕ → ℂ → ℝ}
  {T : ι → LinearTube e} {m : ι → ℕ}

/-- The multiplicities of orbit sets do not depend on the radius of the tubes. -/
theorem isOrbitMultiplicity_shrink_iff {r : ℝ} {h0 : 0 < r} {hr : ∀ i, r ≤ (T i).radius} :
    IsOrbitMultiplicity he u v (fun i => (T i).shrink h0 (hr i)) E m ↔
      IsOrbitMultiplicity he u v T E m :=
  ⟨fun h => ⟨h.exists_isOrbitSection.imp fun _ h => ⟨h.contMDiff, h.imQ_mul, h.exists_eq,
      h.eventually_eq⟩, h.le_one, h.sum_lt⟩,
    fun h => ⟨h.exists_isOrbitSection.imp fun _ h => ⟨h.contMDiff, h.imQ_mul, h.exists_eq,
      h.eventually_eq⟩, h.le_one, h.sum_lt⟩⟩

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The orbit set of a monopole**: for a large perturbation the degrees of a monopole of bounded
energy are the multiplicities of an orbit set in its spin-c structure. -/
theorem exists_isOrbitMultiplicity (hκ : 0 < κ) (hg : ∀ d, IsRadialVortex κ d (g d))
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (hu0 : ∀ y, u y ≠ 0) (hv : IsStableField he v) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l) (hlv : ∀ y, l y ⬝ᵥ v y = 1)
    (hcurl : ∀ y k, frameCurl he (fun i y => l y i) k y = v y k)
    (hW : ∀ U : Set Y, IsOpen U → ∀ x, LargeField.IsVacuum he u v Uᶜ x → ∀ y ∈ U,
      starCurvature he u x.1 y = W y)
    (hT : ∀ i, (T i).IsAdapted he u v b) (hL : IsFlatBelow v L T) (hE : E < L)
    (hE' : ∀ m : ι → ℕ, ∑ i, m i * (T i).period ≠ E) (hδ : 0 < δ) :
    ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → ∀ x,
      FurtherProofs.MonopoleKnot.IsMonopole he u (perturbation v b (2 * κ * ρ ^ 2)) x →
      energy he u l W x ≤ E → ∃ m, IsOrbitMultiplicity he u v T E m ∧
        HasVortexNorm T g m δ ρ ((√(2 * κ * ρ ^ 2))⁻¹ • alphaPath he u v (fun _ => x) 0) := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨N, hN⟩ := exists_degrees hκ hg hu hu0 hv hb hl hlv hcurl hW hT hL hE
  obtain ⟨ε, hε, hεE⟩ := exists_sum_lt (fun i => (T i).period_pos) hE'
  obtain ⟨η, ρ₁, hη, h1⟩ :=
    exists_abs_energy_sub_le hκ hu hu0 hv hb hl hlv hW hT hL.disjoint N hε
  obtain ⟨ρ₂, h2⟩ := hN (min δ (1 / 8)) (by positivity)
  obtain ⟨ρ₃, h3⟩ := exists_half_le_norm_sq (T := T) hκ hg N hη
  refine ⟨max 1 (max ρ₁ (max ρ₂ ρ₃)), fun ρ hρ x hx hxE => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ0, hρ1, hρ2, hρ3⟩ := hρ
  have hr : 0 < 2 * κ * ρ ^ 2 := by positivity
  have hp := isPath_of_gradient_eq_zero hr hx.smooth hx.gradient_eq_zero
  obtain ⟨d, hdN, hdn, hdo, hdt, -⟩ := h2 ρ hρ2 _ hp hxE
  have hoff : ∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 4)) → 7 / 8 ≤
      ‖alphaPath he u v (fun _ => (x.1, (√(2 * κ * ρ ^ 2))⁻¹ • x.2)) 0 y‖ := fun y hy => by
    have h4 := hdo y hy
    have : min δ (1 / 8) ≤ 1 / 8 := min_le_right _ _
    linarith
  have h4 := h1 ρ hρ1 _ hp (h3 ρ hρ3 d _ (fun i => (hdN i).1) (hdn.mono (min_le_right _ _)) hoff) d
    (fun i => (hdN i).1) hdt
  choose w hw hwt using hdt
  refine ⟨d, ⟨?_, fun i => (hdN i).2, hεE d ?_⟩, ?_⟩
  · obtain ⟨σ, hσ, -⟩ := exists_isOrbitSection_of_hasTurns (he := he) (u := u) hL.disjoint
      hL.field_eq (fun i => (hT i).direction_eq)
      (α := alphaPath he u v (fun _ => (x.1, (√(2 * κ * ρ ^ 2))⁻¹ • x.2)) 0)
      ((isSmoothFunctionFamily_alphaPath hn hv.smooth hp.smooth).contMDiff 0)
      (fun y => imQ_mul_alphaPart (hv.dotProduct_self y) (dotProduct_direction_self he u (hu0 y)))
      (r := fun i => (T i).radius / 4) (fun i => by
        have := (T i).radius_pos
        exact ⟨by linarith, by linarith⟩) (fun y hy => by
          by_contra! h
          have h5 := hoff y h
          rw [hy, norm_zero] at h5
          norm_num at h5) hw fun i => ⟨(T i).radius / 2, by linarith [(T i).radius_pos],
            by linarith [(T i).radius_pos], fun t => by
              have := hwt i t
              push_cast
              exact this⟩
    exact ⟨σ, hσ⟩
  · have h5 : energy he u l W (x.1, (√(2 * κ * ρ ^ 2))⁻¹ • x.2) ≤ E := hxE
    linarith [(abs_le.1 h4).1]
  · rw [← alphaPath_smul]
    exact hdn.mono (min_le_left _ _)

end SeibergWitten.VortexLine
