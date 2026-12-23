/-
Restriction, change of speed and composition of transport lines for a Kähler potential.
-/
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.TransportFields
import Canon.Lemmas.SymplecticKhovanov.Potential.FlatLines
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.VanishingCycle

/-!
# Transport lines for a Kähler potential

Transport lines may be restricted and run through at another speed.  Their velocities in a smooth
family are determined by the points, so that two lines that meet may be composed.

## Main results

* `KahlerPotential.IsTransportLine.mono`, `KahlerPotential.IsTransportLine.comp_affine`
* `KahlerPotential.IsTransportLine.ite`
* `KahlerPotential.vanishingSet_comp_affine`
-/

open EmbeddedKahler Filter Set Topology
open scoped ContDiff

namespace KahlerPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Φ : E → ℝ} {F : ℝ → Set E}
  {σ : ℝ} {u u' : ℝ → E} {I J J' : Set ℝ}

/-- Restrictions of transport lines are such. -/
theorem IsTransportLine.mono (h : IsTransportLine Φ F σ u I) (hJ : J ⊆ I) :
    IsTransportLine Φ F σ u J := fun s hs => by
  obtain ⟨h1, V, h2, h3⟩ := h s (hJ hs)
  exact ⟨h1, V, h2.mono hJ, h3⟩

/-- Lines of naive transport may be run through at another speed. -/
theorem IsTransportLine.comp_affine (hΦ : ContDiff ℝ 2 Φ) (h : IsTransportLine Φ F 0 u I) {a b : ℝ}
    (hJ : MapsTo (fun s => a + s * b) J I) :
    IsTransportLine Φ (fun s => F (a + s * b)) 0 (fun s => u (a + s * b)) J := fun s hs => by
  obtain ⟨h1, V, h2, h3⟩ := h _ (hJ hs)
  have h4 : HasDerivWithinAt (fun s => a + s * b) b J s := by
    simpa using ((hasDerivWithinAt_id s J).mul_const b).const_add a
  refine ⟨h1, b • V, h2.scomp s h4 hJ, fun w hw => ?_⟩
  have h5 := h3 w hw
  rw [zero_mul, add_zero] at h5 ⊢
  rw [kahlerForm_smul_left hΦ, h5, mul_zero]

/-- The velocity of a curve in a family of zero sets. -/
theorem fderiv_velocity_eq_zero {k : ℕ} {g : ℝ × E → Fin k → ℂ} {r : ℝ} {V : E}
    (hg : IsEquationAt F I r (u r) g) (hJ : J ⊆ I) (hu : ∀ s ∈ J, u s ∈ F s) (hr : r ∈ J)
    (hJr : UniqueDiffWithinAt ℝ J r) (hV : HasDerivWithinAt u V J r) :
    fderiv ℝ g (r, u r) (1, V) = 0 := by
  have h1 : HasFDerivAt g (fderiv ℝ g (r, u r)) (r, u r) :=
    (hg.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasDerivWithinAt (fun s => (s, u s)) (1, V) J r := (hasDerivWithinAt_id r J).prodMk hV
  have h3 : ∀ᶠ s in 𝓝[J] r, g (s, u s) = 0 := by
    filter_upwards [h2.continuousWithinAt.eventually hg, self_mem_nhdsWithin] with s hs hsJ
    exact (hs.2.2 (hJ hsJ)).1 (hu s hsJ)
  exact hJr.eq_deriv _ (h1.comp_hasDerivWithinAt r h2)
    ((hasDerivWithinAt_const r J 0).congr_of_eventuallyEq h3 (h3.self_of_nhdsWithin hr))

/-- **The velocity of a transport line** in a smooth family is determined by the point. -/
theorem velocity_unique [CompleteSpace E] (hΦ : IsKahlerPotential Φ) {r : ℝ} {V V' : E}
    (hF : IsSmoothFamilyAt F I r (u r)) (h : u r = u' r) (hJ : J ⊆ I) (hJ' : J' ⊆ I)
    (hu : ∀ s ∈ J, u s ∈ F s) (hu' : ∀ s ∈ J', u' s ∈ F s) (hr : r ∈ J) (hr' : r ∈ J')
    (hJr : UniqueDiffWithinAt ℝ J r) (hJr' : UniqueDiffWithinAt ℝ J' r)
    (hV : HasDerivWithinAt u V J r) (hV' : HasDerivWithinAt u' V' J' r)
    (ho : ∀ w ∈ tangent (F r) (u r), kahlerForm Φ (u r) V w + σ * liouvilleForm Φ (u r) w = 0)
    (ho' : ∀ w ∈ tangent (F r) (u' r),
      kahlerForm Φ (u' r) V' w + σ * liouvilleForm Φ (u' r) w = 0) : V = V' := by
  obtain ⟨k, g, hg, hs⟩ := hF
  have h1 := fderiv_velocity_eq_zero hg hJ hu hr hJr hV
  rw [← h] at ho'
  have h2 : fderiv ℝ g (r, u r) (1, V') = 0 := by
    rw [h]
    exact fderiv_velocity_eq_zero (by rwa [← h]) hJ' hu' hr' hJr' hV'
  have h3 : fderiv ℂ (fun x => g (r, x)) (u r) (V - V') = 0 := by
    have h4 : HasFDerivAt (fun x => g (r, x)) _ (u r) :=
      (hg.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.comp (u r)
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) r (u r))
    have h5 := congrArg (fun A : E →L[ℝ] Fin k → ℂ => A (V - V'))
      (((hg.self_of_nhds.2.1).fderiv_restrictScalars ℝ).symm.trans h4.fderiv)
    refine h5.trans ?_
    have h6 : ((0 : ℝ), V - V') = (1, V) - (1, V') := by simp
    change fderiv ℝ g (r, u r) (0, V - V') = 0
    rw [h6, map_sub, h1, h2, sub_zero]
  have h4 : ∀ w ∈ tangent (F r) (u r), kahlerForm Φ (u r) (V - V') w = 0 := fun w hw => by
    rw [TransportFields.kahlerForm_sub_left (contDiff_infty.1 hΦ.contDiff 2)]
    linarith [ho w hw, ho' w hw]
  by_contra hne
  have h5 : Complex.I • (V - V') ∈ tangent (F r) (u r) :=
    (hg.mem_tangent_iff hs (hJ hr) (hu r hr)).2 (by rw [map_smul, h3, smul_zero])
  exact (hΦ.pos (u r) _ (sub_ne_zero.2 hne)).ne' (h4 _ h5)

/-- **Composed lines.**  A transport line that meets another one may be continued by it. -/
theorem IsTransportLine.ite [CompleteSpace E] (hΦ : IsKahlerPotential Φ) {a b r : ℝ}
    (hr : r ∈ Ico a b) (hF : IsSmoothFamilyAt F (Ico a b) r (u r))
    (h : IsTransportLine Φ F σ u (Ico a b)) (h' : IsTransportLine Φ F σ u' (Ico r b))
    (hu : u r = u' r) : IsTransportLine Φ F σ (fun s => if s < r then u s else u' s) (Ico a b) := by
  have hrb : Ico r b ⊆ Ico a b := Ico_subset_Ico_left hr.1
  have hl : ∀ s ≤ r, (if s < r then u s else u' s) = u s := fun s hs => by
    rcases hs.lt_or_eq with h1 | rfl
    · rw [if_pos h1]
    · rw [if_neg (lt_irrefl _), hu]
  have hg : ∀ s, r ≤ s → (if s < r then u s else u' s) = u' s := fun s hs => if_neg hs.not_gt
  intro s hs
  rcases lt_trichotomy s r with h1 | rfl | h1
  · obtain ⟨h2, V, hV, ho⟩ := h s hs
    beta_reduce
    rw [hl s h1.le]
    exact ⟨h2, V, hV.congr_of_eventuallyEq (mem_nhdsWithin_of_mem_nhds ((eventually_lt_nhds h1).mono
      fun x hx => hl x hx.le)) (hl s h1.le), ho⟩
  · obtain ⟨h2, V, hV, ho⟩ := h s hs
    obtain ⟨-, V', hV', ho'⟩ := h' s ⟨le_rfl, hs.2⟩
    have h3 := velocity_unique hΦ hF hu Subset.rfl hrb (fun x hx => (h x hx).1)
      (fun x hx => (h' x hx).1) hs ⟨le_rfl, hs.2⟩ (uniqueDiffOn_Ico a b s hs)
      (uniqueDiffOn_Ico s b s ⟨le_rfl, hs.2⟩) hV hV' ho ho'
    subst h3
    beta_reduce
    rw [hl s le_rfl]
    refine ⟨h2, V, ?_, ho⟩
    have h4 := ((hV.mono (inter_subset_left (t := Iic s))).congr (fun x hx => hl x hx.2)
      (hl s le_rfl)).union (hV'.congr (fun x hx => hg x hx.1) (hg s le_rfl))
    exact h4.mono fun x hx => (le_total x s).imp (fun h5 => ⟨hx, h5⟩) fun h5 => ⟨h5, hx.2⟩
  · obtain ⟨h2, V, hV, ho⟩ := h' s ⟨h1.le, hs.2⟩
    beta_reduce
    rw [hg s h1.le]
    refine ⟨h2, V, ?_, ho⟩
    exact (hV.congr (fun x hx => hg x hx.1) (hg s h1.le)).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds h1)) fun x hx => ⟨hx.2.le, hx.1.2⟩)

/-- The points that vanish from a time `s₀` on are those of the path that is run through from the
time zero. -/
theorem vanishingSet_comp_affine (hΦ : ContDiff ℝ 2 Φ) {K : Set E} {s₀ : ℝ} (hs₀ : s₀ < 1) :
    vanishingSet Φ F K s₀ = vanishingSet Φ (fun r => F (s₀ + r * (1 - s₀))) K 0 := by
  have h0 : 0 < 1 - s₀ := sub_pos.2 hs₀
  have h1 : ∀ s, s₀ + (-s₀ / (1 - s₀) + s * (1 - s₀)⁻¹) * (1 - s₀) = s := fun s => by
    field_simp
    ring
  have h2 : Tendsto (fun r : ℝ => s₀ + r * (1 - s₀)) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous fun r : ℝ => s₀ + r * (1 - s₀)).tendsto' 1 1 (by ring)), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (by nlinarith [mem_Iio.1 hr] : s₀ + r * (1 - s₀) < 1)
  have h3 : Tendsto (fun s : ℝ => -s₀ / (1 - s₀) + s * (1 - s₀)⁻¹) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous fun s : ℝ => -s₀ / (1 - s₀) + s * (1 - s₀)⁻¹).tendsto' 1 1
        (by field_simp; ring)), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    have h4 := h1 r
    have h5 : r < 1 := hr
    by_contra! h6
    nlinarith [mem_Iio.not.1 h6]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, rfl, hu, k, hk, hlim⟩
    refine ⟨fun r => u (s₀ + r * (1 - s₀)), by simp, hu.comp_affine hΦ fun r hr => ?_, k, hk,
      hlim.comp h2⟩
    exact ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  · rintro _ ⟨u, rfl, hu, k, hk, hlim⟩
    refine ⟨fun s => u (-s₀ / (1 - s₀) + s * (1 - s₀)⁻¹), congrArg u (by field_simp; ring), ?_, k,
      hk, hlim.comp h3⟩
    have h4 := hu.comp_affine hΦ (J := Ico s₀ 1) (a := -s₀ / (1 - s₀)) (b := (1 - s₀)⁻¹)
      fun s hs => ?_
    · simpa only [h1] using h4
    · have h5 := h1 s
      constructor <;> by_contra! h6 <;> nlinarith [hs.1, hs.2]

end KahlerPotential
