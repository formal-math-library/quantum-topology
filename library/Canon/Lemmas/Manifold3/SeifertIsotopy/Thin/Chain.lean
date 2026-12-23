/-
A low level below a high one makes the knot thinner or puts it into a level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.BypassExchange
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Exchange
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.GeneralPosition.Separate
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Transition
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The levels of a knot and band in general position

Just above the lowest point of the knot a level has a low arc, just below the highest one a high
arc. Between a low level and a high one above it either at most one event happens, and then a low
and a high arc come to one level or bypass each other, or a low or high level lies between and
leaves fewer events, or all the levels between the extreme events have spanning arcs only. So the
knot becomes thinner or goes into a level, given the exceptional configurations of these cases.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.HasLowArc`
* `Manifold3.SeifertIsotopy.Thin.eventValues`
* `Manifold3.SeifertIsotopy.Thin.IsImprovable`

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_isSimpleBand`
* `Manifold3.SeifertIsotopy.Thin.isImprovable_of_isGeneralPosition`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- The level has a low arc with segment shorter than the period. -/
def HasLowArc (g : ℝ × ℝ → ℝ) (p t : ℝ) : Prop :=
  ∃ e A B w, IsSideArc g t e A B w ∧ B < A + p

/-- A function and its opposite have minima and maxima exchanged. -/
theorem periodMinima_neg (f : ℝ → ℝ) :
    periodMinima (fun x => -f x) = periodMaxima f ∧
      periodMaxima (fun x => -f x) = periodMinima f := by
  constructor <;> ext x <;> simp only [periodMinima, periodMaxima, mem_ofPred_eq] <;>
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => h.neg⟩
  all_goals simpa using h.neg

/-- Finitely many extrema are kept by a change of sign. -/
theorem HasFiniteExtrema.neg {f : ℝ → ℝ} (h : HasFiniteExtrema f) :
    HasFiniteExtrema fun x => -f x := by
  simpa [HasFiniteExtrema, periodMinima_neg] using And.symm h

/-- The width does not see the sign of the height. -/
theorem pairWidth_neg (f : ℝ → ℝ) : pairWidth (fun x => -f x) = pairWidth f := by
  have : risingPairs (fun x => -f x) = Prod.swap '' risingPairs f := by
    rw [image_swap_eq_preimage_swap]
    ext ⟨x, y⟩
    simp [risingPairs, periodMinima_neg, and_comm]
  rw [pairWidth, pairWidth, this, ncard_image_of_injective _ Prod.swap_injective]

variable {M : Type*} [TopologicalSpace M]

/-- The values of a height at its critical points on knot and band. -/
def eventValues (h : M → ℝ) (γ : ℝ → M) (a : ℝ × ℝ → M) : Set ℝ :=
  (h ∘ a) '' {z | z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ fderiv ℝ (h ∘ a) z = 0} ∪
    (h ∘ γ) '' {s | s ∈ Icc (0 : ℝ) 1 ∧ deriv (h ∘ γ) s = 0}

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {h : M → ℝ}
  {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A height and its opposite have the same critical points. -/
theorem mfderiv_neg_eq_zero_iff (x : M) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -h y) x = 0 ↔ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = 0 := by
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x
  have h1 : (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -h y) x : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) = -D :=
    mfderiv_neg
  exact ⟨fun h0 => neg_eq_zero.1 (h1.symm.trans h0), fun h0 => h1.trans (neg_eq_zero.2 h0)⟩

/-- The knot becomes thinner by an isotopy, missing the critical points of the height, or is
isotopic into one of the levels of `U`. -/
def IsImprovable (h : M → ℝ) (γ : ℝ → M) (U : Set ℝ) : Prop :=
  ∃ T : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ T.toHomeomorph 1 ∧
    ((HasFiniteExtrema (h ∘ T ∘ γ) ∧ pairWidth (h ∘ T ∘ γ) < pairWidth (h ∘ γ) ∧
        ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (T (γ s)) ≠ 0) ∨
      ∃ t ∈ U, range (T ∘ γ) ⊆ h ⁻¹' {t})

variable (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (B : IsBandMap γ α a)
include hh B

omit [IsManifold (𝓡 3) ∞ M] in
/-- The height on the band is smooth, with period one along it. -/
theorem IsBandMap.contDiff_height :
    ContDiff ℝ ∞ (h ∘ a) ∧ ∀ z, (h ∘ a) (z + (0, 1)) = (h ∘ a) z :=
  ⟨(hh.comp B.smooth).contDiff, fun z => congrArg h (B.period z)⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- On an edge the height is that of the knot, run through `α` times as fast. -/
theorem IsBandMap.exists_edge_height {e : ℝ} (he : |e| = 1) :
    ∃ μ : ℝ, ∀ θ, (h ∘ a) (e, θ) = (h ∘ γ) ((θ - μ) * α) ∧
      fderiv ℝ (h ∘ a) (e, θ) (0, 1) = deriv (h ∘ γ) ((θ - μ) * α) * α := by
  obtain ⟨μ, hμ⟩ := B.exists_edgeLine ((abs_eq zero_le_one).1 he)
  have hα : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := B.two_le; omega)
  have hfun : ∀ θ, (h ∘ a) (e, θ) = (h ∘ γ) ((θ - μ) * α) := fun θ => by
    show h (a (e, θ)) = h (γ _)
    rw [← hμ]
    congr 3
    field_simp
    ring
  refine ⟨μ, fun θ => ⟨hfun θ, ?_⟩⟩
  have h1 := hasDerivAt_edge (B.contDiff_height hh).1 e θ
  have h2 : HasDerivAt (fun r => (h ∘ γ) ((r - μ) * α)) (deriv (h ∘ γ) ((θ - μ) * α) * α) θ := by
    refine (((hh.comp B.knot_smooth).contDiff.differentiable (by simp) _).hasDerivAt).comp θ ?_
    simpa using ((hasDerivAt_id θ).sub_const μ).mul_const (α : ℝ)
  exact (funext hfun ▸ h1 : HasDerivAt (fun r => (h ∘ γ) ((r - μ) * α)) _ θ).unique h2

variable (G : IsGeneralPosition h γ a)
include G

omit [IsManifold (𝓡 3) ∞ M] in
/-- In general position knot and band have finitely many events, and the knot finitely many
extrema. -/
theorem IsBandMap.finite_eventValues :
    (eventValues h γ a).Finite ∧ HasFiniteExtrema (h ∘ γ) := by
  have hgs : ContDiff ℝ ∞ (h ∘ γ) := (hh.comp B.knot_smooth).contDiff
  have has := (B.contDiff_height hh).1
  have hisoγ : ∀ s ∈ {s | deriv (h ∘ γ) s = 0}, ∀ᶠ r in 𝓝 s,
      r ∈ {s | deriv (h ∘ γ) s = 0} → r = s := fun s hs =>
    eventually_eq_of_zero (((contDiff_infty_iff_deriv.1 hgs).2.differentiable
      (by simp)) s).hasFDerivAt ((injective_iff_map_eq_zero _).2 fun u hu => by
        by_contra hu0
        refine G.knot_morse s hs ?_
        rw [← fderiv_apply_one_eq_deriv, ← smul_right_injective ℝ hu0 |>.eq_iff, smul_zero,
          ← map_smul, smul_eq_mul, mul_one]
        exact hu) hs
  have hγ : {s | s ∈ Icc (0 : ℝ) 1 ∧ deriv (h ∘ γ) s = 0}.Finite :=
    finite_setOf_of_isolated isCompact_Icc
      (isClosed_eq (hgs.continuous_deriv (by simp)) continuous_const) hisoγ
  have ha : {z | z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ fderiv ℝ (h ∘ a) z = 0}.Finite := by
    refine (finite_setOf_of_isolated (isCompact_Icc.prod isCompact_Icc)
      (((isClosed_eq (has.continuous_fderiv (by simp)) continuous_const :
        IsClosed {z | fderiv ℝ (h ∘ a) z = 0})).inter
          (isClosed_le continuous_fst.abs continuous_const : IsClosed {z : ℝ × ℝ | |z.1| ≤ 1}))
      fun z hz => ?_).subset fun z hz => ⟨hz.1, hz.2, abs_le.2 hz.1.1⟩
    refine (eventually_eq_of_zero (((has.fderiv_right (m := ∞) le_rfl).differentiable (by simp))
      z).hasFDerivAt ((injective_iff_map_eq_zero _).2 fun u hu => ?_) hz.1).mono
        fun w hw h => hw h.1
    by_contra hu0
    obtain ⟨v, hv⟩ := (G.band_morse z hz.2 hz.1).2 u hu0
    exact hv (DFunLike.congr_fun hu v)
  exact ⟨(ha.image _).union (hγ.image _),
    hγ.subset fun s hs => ⟨Ico_subset_Icc_self hs.1, hs.2.deriv_eq_zero⟩,
    hγ.subset fun s hs => ⟨Ico_subset_Icc_self hs.1, hs.2.deriv_eq_zero⟩⟩

omit G hh [IsManifold (𝓡 3) ∞ M] in
/-- A critical value of the knot is an event. -/
theorem IsBandMap.knot_mem_eventValues {s : ℝ} (hs : deriv (h ∘ γ) s = 0) :
    h (γ s) ∈ eventValues h γ a := by
  have hper : Periodic (deriv (h ∘ γ)) 1 := fun r => by
    rw [← deriv_comp_add_const]
    exact congrArg (deriv · r) (funext (B.knot_period.comp h))
  refine Or.inr ⟨Int.fract s, ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩, ?_⟩
  · rw [apply_fract_of_periodic hper, hs]
  · exact apply_fract_of_periodic (B.knot_period.comp h) s

omit G [IsManifold (𝓡 3) ∞ M] in
/-- A critical value of the band is an event. -/
theorem IsBandMap.band_mem_eventValues {z : ℝ × ℝ} (hz : |z.1| ≤ 1)
    (hd : fderiv ℝ (h ∘ a) z = 0) : h (a z) ∈ eventValues h γ a := by
  obtain ⟨k, hk, hkI⟩ := exists_translate_mem z
  have hp : Periodic (h ∘ a) ((0, 1) : ℝ × ℝ) := (B.contDiff_height hh).2
  have h1 := (fderiv_add_period hp).zsmul k (z.1, z.2 - (k : ℝ))
  have h2 := hp.zsmul k (z.1, z.2 - (k : ℝ))
  simp only [Prod.smul_mk, smul_zero, zsmul_eq_mul, mul_one, hk] at h1 h2
  exact Or.inl ⟨(z.1, z.2 - k), ⟨⟨abs_le.1 hz, hkI⟩, by rw [← h1, hd]⟩, h2.symm⟩

omit G [IsManifold (𝓡 3) ∞ M] in
/-- A level with no event is regular. -/
theorem IsBandMap.isRegularLevel_of_notMem {t : ℝ} (ht : t ∉ eventValues h γ a) :
    IsRegularLevel (h ∘ a) t where
  smooth := (B.contDiff_height hh).1
  period := (B.contDiff_height hh).2
  regular z hz hzt hd := ht (hzt ▸ B.band_mem_eventValues hh hz hd)
  edge := by
    rintro ⟨e, θ⟩ he hzt hd
    obtain ⟨μ, hμ⟩ := B.exists_edge_height hh he
    rw [(hμ θ).2, mul_eq_zero] at hd
    refine ht (hzt ▸ (hμ θ).1 ▸ B.knot_mem_eventValues (hd.resolve_right ?_))
    exact Nat.cast_ne_zero.2 (by have := B.two_le; omega)

omit G [IsManifold (𝓡 3) ∞ M] in
/-- On both edges the height has the inverse of the index as a period. -/
theorem IsBandMap.height_edge_add_period (e θ : ℝ) (he : |e| = 1) :
    (h ∘ a) (e, θ + (α : ℝ)⁻¹) = (h ∘ a) (e, θ) := by
  have hα : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := B.two_le; omega)
  obtain ⟨μ, hμ⟩ := B.exists_edge_height hh he
  rw [(hμ _).1, (hμ θ).1,
    show (θ + (α : ℝ)⁻¹ - μ) * α = (θ - μ) * α + 1 by field_simp; ring]
  exact (B.knot_period.comp h) _

omit G [IsManifold (𝓡 3) ∞ M] in
/-- No event has a regular level. -/
theorem IsBandMap.notMem_eventValues {t : ℝ} (htR : IsRegularLevel (h ∘ a) t) :
    t ∉ eventValues h γ a := by
  rintro (⟨z, ⟨hz, hd⟩, rfl⟩ | ⟨r, ⟨-, hd⟩, rfl⟩)
  · exact htR.regular z (abs_le.2 hz.1) rfl hd
  · obtain ⟨μ, hμ⟩ := B.exists_edge_height hh (e := 1) (by simp)
    have hα : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := B.two_le; omega)
    have h2 := hμ (r / α + μ)
    rw [show (r / α + μ - μ) * α = r by field_simp; ring, hd, zero_mul] at h2
    exact htR.edge _ (by simp) h2.1 h2.2

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Levels with one event between them.** Two regular levels between which the knot has no
event and the band at most one value bound a simple band. -/
theorem exists_isSimpleBand {t₀ t₁ v : ℝ} (ht : t₀ < t₁) (h₀ : t₀ ∉ eventValues h γ a)
    (h₁ : t₁ ∉ eventValues h γ a)
    (hcrit : ∀ z : ℝ × ℝ, |z.1| ≤ 1 → h (a z) ∈ Icc t₀ t₁ →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a z) ≠ 0)
    (hknot : ∀ s, h (γ s) ∈ Icc t₀ t₁ → deriv (h ∘ γ) s ≠ 0)
    (hband : ∀ x ∈ Icc t₀ t₁, x ∈ eventValues h γ a → x = v) :
    ∃ z₀, IsSimpleBand (h ∘ a) t₀ t₁ (α : ℝ)⁻¹ z₀ ∧
      (v ∉ eventValues h γ a → ∀ z : ℝ × ℝ, |z.1| < 1 → (h ∘ a) z ∈ Icc t₀ t₁ →
        fderiv ℝ (h ∘ a) z ≠ 0) := by
  have hα : (2 : ℝ) ≤ α := by exact_mod_cast B.two_le
  have hedge : ∀ z : ℝ × ℝ, |z.1| = 1 → (h ∘ a) z ∈ Icc t₀ t₁ →
      fderiv ℝ (h ∘ a) z (0, 1) ≠ 0 := by
    rintro ⟨e, θ⟩ he hz hd
    obtain ⟨μ, hμ⟩ := B.exists_edge_height hh he
    rw [(hμ θ).2, mul_eq_zero] at hd
    rw [(hμ θ).1] at hz
    exact hknot _ hz (hd.resolve_right (by positivity))
  have hval : ∀ z : ℝ × ℝ, |z.1| < 1 → (h ∘ a) z ∈ Icc t₀ t₁ → fderiv ℝ (h ∘ a) z = 0 →
      (h ∘ a) z = v := fun z hz hzI hd => hband _ hzI (B.band_mem_eventValues hh hz.le hd)
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℝ × ℝ, ∀ z : ℝ × ℝ, |z.1| < 1 → (h ∘ a) z ∈ Icc t₀ t₁ →
      fderiv ℝ (h ∘ a) z = 0 → ∃ k : ℤ, z = z₀ + (0, (k : ℝ)) := by
    by_cases hex : ∃ z : ℝ × ℝ, |z.1| < 1 ∧ (h ∘ a) z ∈ Icc t₀ t₁ ∧ fderiv ℝ (h ∘ a) z = 0
    · obtain ⟨z₀, hz₀, hI₀, hd₀⟩ := hex
      exact ⟨z₀, fun z hz hI hd => G.band_separated z₀ z hz₀ hz hd₀ hd (hcrit _ hz₀.le hI₀)
        (hcrit _ hz.le hI) ((hval _ hz₀ hI₀ hd₀).trans (hval _ hz hI hd).symm)⟩
    · exact ⟨(2, 0), fun z hz hI hd => absurd ⟨z, hz, hI, hd⟩ hex⟩
  refine ⟨z₀, ⟨B.isRegularLevel_of_notMem hh h₀, B.isRegularLevel_of_notMem hh h₁, ht, hedge,
    by positivity, ?_, B.height_edge_add_period hh, hz₀,
    fun hz hd => (G.band_morse z₀ hz.le hd).2⟩, ?_⟩
  · rw [one_div]
    exact inv_anti₀ two_pos hα
  · intro hv z hz hI hd
    exact hv (hval z hz hI hd ▸ B.band_mem_eventValues hh hz.le hd)

omit [IsManifold (𝓡 3) ∞ M] in
/-- **A low arc rises through levels without events.** -/
theorem IsBandMap.hasLowArc_rise {x y : ℝ} (hxy : x ≤ y)
    (hcrit : ∀ z : ℝ × ℝ, |z.1| ≤ 1 → h (a z) ∈ Icc x y →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a z) ≠ 0)
    (hno : ∀ r ∈ Icc x y, r ∉ eventValues h γ a) (hL : HasLowArc (h ∘ a) (α : ℝ)⁻¹ x) :
    HasLowArc (h ∘ a) (α : ℝ)⁻¹ y := by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact hL
  obtain ⟨c, A, C, w, hw, -⟩ := hL
  obtain ⟨z₀, hS, hfree⟩ := exists_isSimpleBand (v := x) hh B G hlt
    (hno x (left_mem_Icc.2 hxy)) (hno y (right_mem_Icc.2 hxy)) hcrit
    (fun r hr hd => hno _ hr (B.knot_mem_eventValues hd)) fun r hr hrE => absurd hrE (hno r hr)
  obtain ⟨P, Q, u, hu, hPQ, -⟩ :=
    hS.exists_side_top hw (hfree (hno x (left_mem_Icc.2 hxy)))
  exact ⟨c, P, Q, u, hu, hPQ⟩

section

variable [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] {U : Set ℝ}
  (o : Manifold.Orientation (𝓡 3) M)
  (hcommon : ∀ t ∈ U, IsRegularLevel (h ∘ a) t → ∀ e e' μ μ' A B A' B' w w',
    (∀ u : ℝ, a (e, (α : ℝ)⁻¹ * u + μ) = γ u) → (∀ u : ℝ, a (e', (α : ℝ)⁻¹ * u + μ') = γ u) →
    IsSideArc (h ∘ a) t e ((α : ℝ)⁻¹ * A + μ) ((α : ℝ)⁻¹ * B + μ) w →
    IsSideArc (fun z => -(h ∘ a) z) (-t) e' ((α : ℝ)⁻¹ * A' + μ') ((α : ℝ)⁻¹ * B' + μ') w' →
    B < A + 1 → B' < A' + 1 → ∀ x ∈ Icc A B, ∀ y ∈ Icc A' B', ∀ k : ℤ, x = y + k →
    IsImprovable h γ U)
  (hcrit : ∀ z : ℝ × ℝ, |z.1| ≤ 1 → h (a z) ∈ range (h ∘ γ) →
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a z) ≠ 0)
include o hcommon hcrit

/-- **A low and a high arc at one level** improve the knot, the common ends given. -/
theorem isImprovable_of_lowArc_of_highArc {t : ℝ} (ht : t ∈ U)
    (hreg : IsRegularLevel (h ∘ a) t) (hL : HasLowArc (h ∘ a) (α : ℝ)⁻¹ t)
    (hH : HasLowArc (fun z => -(h ∘ a) z) (α : ℝ)⁻¹ (-t)) : IsImprovable h γ U := by
  obtain ⟨e, a₁, b₁, w, hw, hlt⟩ := hL
  obtain ⟨e', a₂, b₂, w', hw', hlt'⟩ := hH
  obtain ⟨μ, hμ⟩ := B.exists_edgeLine hw.edge_eq
  obtain ⟨μ', hμ'⟩ := B.exists_edgeLine hw'.edge_eq
  have hα : (0 : ℝ) < α := Nat.cast_pos.2 (by have := B.two_le; omega)
  have hpar : ∀ ν x : ℝ, (α : ℝ)⁻¹ * ((x - ν) * α) + ν = x := fun ν x => by field_simp; ring
  have hone : ∀ ν x y : ℝ, y < x + (α : ℝ)⁻¹ → (y - ν) * α < (x - ν) * α + 1 := fun ν x y hxy => by
    calc (y - ν) * α < (x + (α : ℝ)⁻¹ - ν) * α :=
          mul_lt_mul_of_pos_right (by linarith) hα
      _ = (x - ν) * α + 1 := by field_simp; ring
  rw [← hpar μ a₁, ← hpar μ b₁] at hw
  rw [← hpar μ' a₂, ← hpar μ' b₂] at hw'
  by_cases hd : ∀ x ∈ Icc ((a₁ - μ) * α) ((b₁ - μ) * α),
      ∀ y ∈ Icc ((a₂ - μ') * α) ((b₂ - μ') * α), ∀ k : ℤ, x ≠ y + k
  · obtain ⟨T, hT, ⟨hfin, hlt⟩, hnc⟩ := exists_pairWidth_lt_of_disjoint o B
      (B.finite_eventValues hh G).2 hreg hμ hμ' hw hw' hd hcrit
    exact ⟨T, hT, Or.inl ⟨hfin, hlt, hnc⟩⟩
  · simp only [not_forall, not_not, exists_prop] at hd
    obtain ⟨x, hx, y, hy, k, hk⟩ := hd
    exact hcommon t ht hreg e e' μ μ' _ _ _ _ w w' hμ hμ' hw hw' (hone μ _ _ hlt)
      (hone μ' _ _ hlt') x hx y hy k hk

variable (hU : (range (h ∘ γ) \ U).Finite)
  (hrise : ∀ s, IsLocalMin (h ∘ γ) s →
    ∀ᶠ t in 𝓝[>] h (γ s), HasLowArc (h ∘ a) (α : ℝ)⁻¹ t)
  (hfall : ∀ s, IsLocalMax (h ∘ γ) s →
    ∀ᶠ t in 𝓝[<] h (γ s), HasLowArc (fun z => -(h ∘ a) z) (α : ℝ)⁻¹ (-t))
  (hloop : ∀ t₀ t₁ e A B A' B' w w', t₀ < t₁ → IsSideArc (h ∘ a) t₀ e A B w →
    IsSideArc (fun z => -(h ∘ a) z) (-t₁) e A' B' w' →
    (IsBypassed (h ∘ a) (α : ℝ)⁻¹ e A B A' B' ∧
        StrictAntiOn (fun θ => h (a (e, θ))) (Icc B' (A + (α : ℝ)⁻¹)) ∨
      IsBypassed (fun z => -(h ∘ a) z) (α : ℝ)⁻¹ e A' B' A B ∧
        StrictAntiOn (fun θ => -h (a (e, θ))) (Icc B (A' + (α : ℝ)⁻¹))) →
    IsImprovable h γ U)
include hrise hfall hloop

/-- **A low level and a high one above it with at most one event between** improve the knot. -/
theorem isImprovable_of_one_event {t₀ t₁ v : ℝ} (ht : t₀ < t₁)
    (h₀ : t₀ ∉ eventValues h γ a) (h₁ : t₁ ∉ eventValues h γ a) (h₀U : t₀ ∈ U) (h₁U : t₁ ∈ U)
    (hrange : Icc t₀ t₁ ⊆ range (h ∘ γ))
    (hone : ∀ x ∈ Icc t₀ t₁, x ∈ eventValues h γ a ∪ (range (h ∘ γ) \ U) → x = v)
    (hL : HasLowArc (h ∘ a) (α : ℝ)⁻¹ t₀)
    (hH : HasLowArc (fun z => -(h ∘ a) z) (α : ℝ)⁻¹ (-t₁)) : IsImprovable h γ U := by
  obtain ⟨hsm, -⟩ := B.contDiff_height hh
  obtain ⟨-, hfin⟩ := B.finite_eventValues hh G
  have hband : ∀ x ∈ Icc t₀ t₁, x ∈ eventValues h γ a → x = v := fun x hx hxE =>
    hone x hx (Or.inl hxE)
  have hmeet : ∀ t ∈ U, t ∉ eventValues h γ a → HasLowArc (h ∘ a) (α : ℝ)⁻¹ t →
      HasLowArc (fun z => -(h ∘ a) z) (α : ℝ)⁻¹ (-t) → IsImprovable h γ U := fun t htU htE =>
    isImprovable_of_lowArc_of_highArc hh B G o hcommon hcrit htU (B.isRegularLevel_of_notMem hh htE)
  by_cases hknot : ∀ s, h (γ s) ∈ Icc t₀ t₁ → deriv (h ∘ γ) s ≠ 0
  · obtain ⟨z₀, hS, -⟩ := exists_isSimpleBand hh B G ht h₀ h₁
      (fun z hz hI => hcrit z hz (hrange hI)) hknot hband
    obtain ⟨c, A, C, w, hw, -⟩ := id hL
    obtain ⟨e', A', C', w', hw', -⟩ := id hH
    rcases hS.exists_transition hw hw' with ⟨P, Q, u, hu, hPQ, -⟩ | ⟨P, Q, u, hu, hPQ, -⟩ |
      ⟨rfl, k, hk⟩
    · exact hmeet t₁ h₁U h₁ ⟨_, P, Q, u, hu, hPQ⟩ hH
    · exact hmeet t₀ h₀U h₀ hL ⟨_, P, Q, u, hu, hPQ⟩
    have hper : ∀ z, -(h ∘ a) (z + (0, 1)) = -(h ∘ a) z := fun z => by
      rw [(B.contDiff_height hh).2]
    have hk' := hw'.add_int hper k
    rcases hk with hk | hk
    · by_cases hs : StrictAntiOn (fun θ => h (a (c, θ))) (Icc (C' + k) (A + (α : ℝ)⁻¹))
      · exact hloop t₀ t₁ c A C _ _ w _ ht hw hk' (Or.inl ⟨hk, hs⟩)
      · obtain ⟨T, hT, ⟨hf, hlt⟩, hnc⟩ :=
          exists_pairWidth_lt_of_isBypassed o B hfin hsm ht.le hw hk' hk hs hcrit
        exact ⟨T, hT, Or.inl ⟨hf, hlt, hnc⟩⟩
    · by_cases hs : StrictAntiOn (fun θ => -h (a (c, θ))) (Icc C (A' + k + (α : ℝ)⁻¹))
      · exact hloop t₀ t₁ c A C _ _ w _ ht hw hk' (Or.inr ⟨hk, hs⟩)
      · have hneg : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0 ↔
            mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -h y) x ≠ 0 := fun x =>
          not_congr (mfderiv_neg_eq_zero_iff (h := h) x).symm
        obtain ⟨T, hT, ⟨hf, hlt⟩, hnc⟩ := exists_pairWidth_lt_of_isBypassed
          (h := fun x => -h x) o B hfin.neg hsm.neg (neg_le_neg ht.le) hk'
          (w' := w) (by simpa [Function.comp_def] using hw) hk hs fun z hz hI => (hneg _).1
            (hcrit z hz (hI.elim fun r hr => ⟨r, neg_injective hr⟩))
        refine ⟨T, hT, Or.inl ⟨?_, ?_, fun r => (hneg _).2 (hnc r)⟩⟩
        · simpa [Function.comp_def] using hf.neg
        · rw [← pairWidth_neg (h ∘ T ∘ γ), ← pairWidth_neg (h ∘ γ)]
          exact hlt
  · -- a minimum or maximum of the knot lies between
    simp only [not_forall, not_not, exists_prop] at hknot
    obtain ⟨s, hs, hds⟩ := hknot
    have hsE := B.knot_mem_eventValues hds
    have hsv := hband _ hs hsE
    have hvI : h (γ s) ∈ Ioo t₀ t₁ :=
      ⟨hs.1.lt_of_ne fun he => h₀ (he ▸ hsE), hs.2.lt_of_ne fun he => h₁ (he ▸ hsE)⟩
    have hfree : ∀ x ∈ Icc t₀ t₁, x ≠ h (γ s) → x ∉ eventValues h γ a ∧ x ∈ U := fun x hx hne =>
      ⟨fun hxE => hne ((hband x hx hxE).trans hsv.symm),
        by_contra fun hxU => hne ((hone x hx (Or.inr ⟨hrange hx, hxU⟩)).trans hsv.symm)⟩
    -- a low arc rises through levels without events
    have hup : ∀ x y, t₀ ≤ x → x < y → y ≤ t₁ → h (γ s) ∉ Icc x y →
        HasLowArc (h ∘ a) (α : ℝ)⁻¹ x → HasLowArc (h ∘ a) (α : ℝ)⁻¹ y := by
      intro x y hx hxy hy hout hlow
      exact B.hasLowArc_rise hh G hxy.le
        (fun z hz hI => hcrit z hz (hrange ⟨hx.trans hI.1, hI.2.trans hy⟩))
        (fun r hr => (hfree r ⟨hx.trans hr.1, hr.2.trans hy⟩ fun he => hout (he ▸ hr)).1) hlow
    have hdown : ∀ x y, t₀ ≤ x → x < y → y ≤ t₁ → h (γ s) ∉ Icc x y →
        HasLowArc (fun z => -(h ∘ a) z) (α : ℝ)⁻¹ (-y) →
          HasLowArc (fun z => -(h ∘ a) z) (α : ℝ)⁻¹ (-x) := by
      rintro x y hx hxy hy hout ⟨c, A, C, w, hw, -⟩
      have hno : ∀ r ∈ Icc x y, r ∉ eventValues h γ a := fun r hr =>
        (hfree r ⟨hx.trans hr.1, hr.2.trans hy⟩ fun he => hout (he ▸ hr)).1
      obtain ⟨z₀, hS, hfree'⟩ := exists_isSimpleBand (v := x) hh B G hxy
        (hno x (left_mem_Icc.2 hxy.le)) (hno y (right_mem_Icc.2 hxy.le))
        (fun z hz hI => hcrit z hz (hrange ⟨hx.trans hI.1, hI.2.trans hy⟩))
        (fun r hr hd => hno _ hr (B.knot_mem_eventValues hd)) fun r hr hrE => absurd hrE (hno r hr)
      obtain ⟨P, Q, u, hu, hPQ, -⟩ := hS.neg.exists_side_top hw fun z hz hI hd =>
        hfree' (hno x (left_mem_Icc.2 hxy.le)) z hz ⟨neg_le_neg_iff.1 hI.2, neg_le_neg_iff.1 hI.1⟩
          (by simpa [Function.comp_def] using hd)
      exact ⟨c, P, Q, u, hu, hPQ⟩
    rcases lt_or_gt_of_ne (G.knot_morse s hds) with hlt | hgt
    · obtain ⟨t, hlow, htI⟩ :=
        ((hfall s (isLocalMax_of_deriv_deriv_neg hlt hds
          (hh.continuous.comp B.knot_smooth.continuous).continuousAt)).and
          (Ioo_mem_nhdsLT hvI.1)).exists
      have htI' : t ∈ Icc t₀ t₁ := ⟨htI.1.le, (htI.2.trans hvI.2).le⟩
      obtain ⟨htE, htU⟩ := hfree t htI' htI.2.ne
      exact hmeet t htU htE (hup t₀ t le_rfl htI.1 htI'.2 (fun hm => absurd hm.2 (not_le.2 htI.2))
        hL) hlow
    · obtain ⟨t, hlow, htI⟩ :=
        ((hrise s (isLocalMin_of_deriv_deriv_pos hgt hds
          (hh.continuous.comp B.knot_smooth.continuous).continuousAt)).and
          (Ioo_mem_nhdsGT hvI.2)).exists
      have htI' : t ∈ Icc t₀ t₁ := ⟨(hvI.1.trans htI.1).le, htI.2.le⟩
      obtain ⟨htE, htU⟩ := hfree t htI' htI.1.ne'
      exact hmeet t htU htE hlow (hdown t t₁ htI'.1 htI.2 le_rfl
        (fun hm => absurd hm.1 (not_le.2 htI.1)) hH)

variable (hspanning : ∀ t₀ v w t₁, t₀ < v → v < w → w < t₁ →
  HasLowArc (h ∘ a) (α : ℝ)⁻¹ t₀ → HasLowArc (fun z => -(h ∘ a) z) (α : ℝ)⁻¹ (-t₁) →
  (∀ t ∈ Icc t₀ t₁, t < v ∨ w < t → t ∈ U ∧ IsRegularLevel (h ∘ a) t) →
  (∀ t ∈ Ioo v w, t ∈ U → IsRegularLevel (h ∘ a) t →
    ¬HasLowArc (h ∘ a) (α : ℝ)⁻¹ t ∧ ¬HasLowArc (fun z => -(h ∘ a) z) (α : ℝ)⁻¹ (-t)) →
  IsImprovable h γ U)
include hU hspanning

/-- **General position improves.** A knot and band in general position whose height is regular
where it takes the heights of the knot become thinner by an isotopy, or the knot goes into a
level, given the exceptional configurations. -/
theorem isImprovable_of_isGeneralPosition : IsImprovable h γ U := by
  obtain ⟨hsm, -⟩ := B.contDiff_height hh
  obtain ⟨hE, -⟩ := B.finite_eventValues hh G
  set f := h ∘ γ
  set X := eventValues h γ a ∪ (range f \ U)
  have hX : X.Finite := hE.union hU
  have hfc : Continuous f := hh.continuous.comp B.knot_smooth.continuous
  have hconn : OrdConnected (range f) := (isPreconnected_range hfc).ordConnected
  have hregU : ∀ t ∈ range f, t ∉ X → t ∈ U ∧ t ∉ eventValues h γ a := fun t ht htX =>
    ⟨by_contra fun h => htX (Or.inr ⟨ht, h⟩), fun h => htX (Or.inl h)⟩
  -- between a low level and a high one
  have key : ∀ (n : ℕ) (t₀ t₁ : ℝ), t₀ < t₁ → t₀ ∉ X → t₁ ∉ X → (X ∩ Ioo t₀ t₁).ncard ≤ n →
      HasLowArc (h ∘ a) (α : ℝ)⁻¹ t₀ → HasLowArc (fun z => -(h ∘ a) z) (α : ℝ)⁻¹ (-t₁) →
      IsImprovable h γ U := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro t₀ t₁ ht h₀ h₁ hn hL hH
      have hr₀ : t₀ ∈ range f := by
        obtain ⟨e, A, C, w, hw, -⟩ := id hL
        obtain ⟨μ, hμ⟩ := B.exists_edge_height hh hw.abs_edge
        exact ⟨_, (hμ A).1.symm.trans hw.apply_ends.1⟩
      have hr₁ : t₁ ∈ range f := by
        obtain ⟨e, A, C, w, hw, -⟩ := id hH
        obtain ⟨μ, hμ⟩ := B.exists_edge_height hh hw.abs_edge
        exact ⟨_, (hμ A).1.symm.trans (neg_injective hw.apply_ends.1)⟩
      have hrange : Icc t₀ t₁ ⊆ range f := hconn.out hr₀ hr₁
      obtain ⟨h₀U, h₀E⟩ := hregU t₀ hr₀ h₀
      obtain ⟨h₁U, h₁E⟩ := hregU t₁ hr₁ h₁
      have hin : ∀ x ∈ Icc t₀ t₁, x ∈ X → x ∈ X ∩ Ioo t₀ t₁ := fun x hx hxX =>
        ⟨hxX, hx.1.lt_of_ne fun he => h₀ (he ▸ hxX), hx.2.lt_of_ne fun he => h₁ (he ▸ hxX)⟩
      by_cases hone : ∃ v, ∀ x ∈ Icc t₀ t₁, x ∈ X → x = v
      · obtain ⟨v, hv⟩ := hone
        exact isImprovable_of_one_event hh B G o hcommon hcrit hrise hfall hloop ht h₀E h₁E h₀U
          h₁U hrange hv hL hH
      simp only [not_exists, not_forall, exists_prop] at hone
      have hfin : (X ∩ Ioo t₀ t₁).Finite := hX.inter_of_left _
      obtain ⟨x, hx, hxX, -⟩ := hone 0
      have hne : (X ∩ Ioo t₀ t₁).Nonempty := ⟨x, hin x hx hxX⟩
      obtain ⟨v, hv, hvmin⟩ := exists_min_image _ id hfin hne
      obtain ⟨w, hw, hwmax⟩ := exists_max_image _ id hfin hne
      simp only [id] at hvmin hwmax
      have hvw : v < w := by
        obtain ⟨y, hy, hyX, hyv⟩ := hone v
        exact ((hvmin y (hin y hy hyX)).lt_of_ne (Ne.symm hyv)).trans_le
          (hwmax y (hin y hy hyX))
      by_cases hmid : ∃ t ∈ Ioo v w, t ∉ X ∧ (HasLowArc (h ∘ a) (α : ℝ)⁻¹ t ∨
          HasLowArc (fun z => -(h ∘ a) z) (α : ℝ)⁻¹ (-t))
      · obtain ⟨t, ht, htX, hLt | hHt⟩ := hmid
        · refine ih _ (lt_of_lt_of_le (ncard_lt_ncard ?_ hfin) hn) t t₁ (ht.2.trans hw.2.2) htX h₁
            le_rfl hLt hH
          refine ssubset_iff_exists.2 ⟨inter_subset_inter_right _ fun y hy =>
            ⟨(hv.2.1.trans ht.1).trans hy.1, hy.2⟩, v, hv, fun h => lt_asymm ht.1 h.2.1⟩
        · refine ih _ (lt_of_lt_of_le (ncard_lt_ncard ?_ hfin) hn) t₀ t (hv.2.1.trans ht.1) h₀ htX
            le_rfl hL hHt
          refine ssubset_iff_exists.2 ⟨inter_subset_inter_right _ fun y hy =>
            ⟨hy.1, hy.2.trans (ht.2.trans hw.2.2)⟩, w, hw, fun h => lt_asymm ht.2 h.2.2⟩
      refine hspanning t₀ v w t₁ hv.2.1 hvw hw.2.2 hL hH (fun t htI hout => ?_) fun t ht htU htR =>
        ?_
      · have htX : t ∉ X := fun htX => by
          rcases hout with h | h
          · exact (hvmin t (hin t htI htX)).not_gt h
          · exact (hwmax t (hin t htI htX)).not_gt h
        obtain ⟨htU, htE⟩ := hregU t (hrange htI) htX
        exact ⟨htU, B.isRegularLevel_of_notMem hh htE⟩
      · have htX : t ∉ X := by
          rintro (hE | ⟨-, hU'⟩)
          · exact B.notMem_eventValues hh htR hE
          · exact hU' htU
        exact ⟨fun h => hmid ⟨t, ht, htX, Or.inl h⟩, fun h => hmid ⟨t, ht, htX, Or.inr h⟩⟩
  -- the lowest and the highest point
  have hper : Periodic f 1 := B.knot_period.comp h
  obtain ⟨smin, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one (α := ℝ)))
    hfc.continuousOn
  obtain ⟨smax, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one (α := ℝ)))
    hfc.continuousOn
  have hbound : ∀ r, f smin ≤ f r ∧ f r ≤ f smax := fun r => by
    obtain ⟨r', hr', he⟩ : f r ∈ f '' Icc (0 : ℝ) 1 := by
      have := hper.image_Icc one_pos 0
      rw [zero_add] at this
      exact this ▸ mem_range_self r
    exact he ▸ ⟨hmin hr', hmax hr'⟩
  have hlt : f smin < f smax := by
    refine (hbound smax).1.lt_of_ne fun he => ?_
    have hconst : f = fun _ => f smin := funext fun r =>
      le_antisymm ((hbound r).2.trans he.ge) (hbound r).1
    refine G.knot_morse smin ?_ ?_ <;> rw [show h ∘ γ = f from rfl, hconst] <;> simp
  have hmid : (f smin + f smax) / 2 ∈ Ioo (f smin) (f smax) := ⟨by linarith, by linarith⟩
  have hnot : ∀ x, ∀ᶠ t in 𝓝[≠] x, t ∉ X := fun x => by
    filter_upwards [nhdsWithin_le_nhds (hX.sdiff.isClosed.isOpen_compl.mem_nhds
      (fun h : x ∈ X \ {x} => h.2 rfl)), self_mem_nhdsWithin] with t ht hne htX
    exact ht ⟨htX, hne⟩
  obtain ⟨t₀, ⟨hL, h₀I⟩, h₀X⟩ := (((hrise smin (Eventually.of_forall fun r => (hbound r).1)).and
    (Ioo_mem_nhdsGT hmid.1)).and ((hnot _).filter_mono (nhdsGT_le_nhdsNE _))).exists
  obtain ⟨t₁, ⟨hH, h₁I⟩, h₁X⟩ := (((hfall smax (Eventually.of_forall fun r => (hbound r).2)).and
    (Ioo_mem_nhdsLT hmid.2)).and ((hnot _).filter_mono (nhdsLT_le_nhdsNE _))).exists
  exact key _ t₀ t₁ (h₀I.2.trans h₁I.1) h₀X h₁X le_rfl hL hH

end

end Manifold3.SeifertIsotopy.Thin
