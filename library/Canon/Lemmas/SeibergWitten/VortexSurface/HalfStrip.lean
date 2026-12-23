/-
The linearised equation along half strips of a holomorphic curve.
-/
import Canon.Lemmas.HandleCalculus.Corner.SoftMax
import Canon.Lemmas.SeibergWitten.DiscSurface.ArtificialWall
import Canon.Lemmas.SeibergWitten.DiscSurface.LevelCutoff
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartProducts
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartUnion
import Canon.Lemmas.SeibergWitten.VortexSurface.DualErrors
import Canon.Lemmas.SeibergWitten.VortexSurface.DualPart
import Canon.Lemmas.SeibergWitten.VortexSurface.DualParts
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableParts
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableStrip

/-!
# Half strips of a curve

The end of a sheet of a holomorphic curve may be a half strip between two edges with different
directions. If there are walls with barriers behind both edges, the linearised equation and its
adjoint can be solved along the half strip, at a distance from its beginning.

## Main result

* `SeibergWitten.VortexSurface.exists_isSolvablePart_of_halfStrip`
-/

open Complex HandleCalculus Manifold MeasureTheory SeibergWitten.DiscSurface Set Topology
open scoped ComplexConjugate ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The times before `R` are frozen. -/
private theorem exists_frozen {ς : ℝ} (hς : ς = 1 ∨ ς = -1) (R : ℝ) : ∃ γ : ℝ → ℝ, ContDiff ℝ ∞ γ ∧
    (∀ x, R < ς * γ x ∧ |deriv γ x| ≤ 1) ∧ ∀ x, R + 2 ≤ ς * x → γ x = x := by
  have hς2 : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  refine ⟨fun x => ς * softMax (1 / 4) (ς * x) (R + 1), contDiff_const.mul
    ((contDiff_softMax (1 / 4)).comp ((contDiff_const.mul contDiff_id).prodMk contDiff_const)),
    fun x => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · rw [← mul_assoc, hς2, one_mul]
    linarith [(le_max_right _ _).trans (max_le_softMax h4 (ς * x) (R + 1))]
  · have h1 := ((hasFDerivAt_softMax (1 / 4) (ς * x, R + 1)).comp_hasDerivAt x
      (((hasDerivAt_id x).const_mul ς).prodMk (hasDerivAt_const x (R + 1)))).const_mul ς
    have h2 : deriv (fun x => ς * softMax (1 / 4) (ς * x) (R + 1)) x = _ := h1.deriv
    rw [h2]
    have h3 := abs_le.1 (abs_softSign_le_one (1 / 4) ((ς * x - (R + 1)) / 2))
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, mul_one, mul_zero, add_zero]
    rw [mul_comm _ ς, ← mul_assoc, hς2, one_mul, abs_le]
    constructor <;> linarith [h3.1, h3.2]
  · show ς * softMax (1 / 4) (ς * x) (R + 1) = x
    rw [softMax_eq_max h4 (le_abs.2 (.inl (by linarith))), max_eq_left (by linarith), ← mul_assoc,
      hς2, one_mul]

/-- Slow cut-off functions for late times. -/
private theorem exists_late {ε : ℝ} (hε : 0 < ε) : ∃ L : ℝ, 0 < L ∧ ∀ {ς : ℝ}, ς = 1 ∨ ς = -1 →
    ∀ R : ℝ, ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ x, β x ∈ Icc 0 1 ∧ |deriv β x| ≤ ε) ∧
      tsupport β ⊆ {x | R < ς * x} ∧ ∀ x, R + L ≤ ς * x → β x = 1 := by
  obtain ⟨C, hC, h⟩ := DiscSurface.exists_step
  refine ⟨1 + C / ε, by positivity, fun {ς} hς R => ?_⟩
  have hς1 : |ς| = 1 := by rcases hς with rfl | rfl <;> norm_num
  obtain ⟨θ, hθ, h1, h2, h3, h4⟩ := h (-(R + 1 + C / ε)) (h := C / ε) (by positivity)
  refine ⟨fun x => θ (-ς * x), hθ.comp (contDiff_const.mul contDiff_id), fun x => ⟨h1 _, ?_⟩, ?_,
    fun x hx => h2 _ (by linarith)⟩
  · have h5 : deriv (fun x => θ (-ς * x)) x = _ :=
      ((hθ.differentiable (by simp) _).hasDerivAt.comp x ((hasDerivAt_id x).const_mul (-ς))).deriv
    rw [h5, abs_mul, mul_one, abs_neg, hς1, mul_one]
    exact (h4 _).2.1.trans_eq (by field_simp)
  · refine (closure_minimal (t := {x | R + 1 ≤ ς * x}) (fun x hx => ?_)
      (isClosed_le continuous_const (by fun_prop))).trans fun x hx => ?_
    · by_contra h5
      exact hx (h3 _ (by linarith [not_le.1 (show ¬R + 1 ≤ ς * x from h5)]))
    · have h6 : R + 1 ≤ ς * x := hx
      show R < ς * x
      linarith

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- **Half strips** between two edges with different directions: if there are walls with barriers
behind the edges, the linearised equation and its adjoint can be solved at a distance from the
beginning. -/
theorem exists_isSolvablePart_of_halfStrip {K θ δ : ℝ} (hK : 1 ≤ K) (hθ : 0 < θ) (hδ : 0 < δ) :
    ∃ κ > 0, ∃ C L a r₀ : ℝ, 0 ≤ a ∧ 0 < r₀ ∧ ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω Z' : Set (ℝ × Y)}
      {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
      {r τ x₀ x₁ x₂ x₃ ς T : ℝ} {p q : ℂ} {S : Set ℝ} {m c : ℂ → ℝ} {A A' Q : ℂ → ℂ →L[ℝ] ℂ}
      {F : ℂ → ℝ × Y} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]}, IsCurveSetting he u v Ω σ P B d foot R →
      IsClosed Z' → Z' ⊆ interior Ω → ς = 1 ∨ ς = -1 → 0 < r → r ≤ r₀ →
      IsWallOperator K κ 1 r τ p q {z | T < ς * z.im} S m c A A' Q → θ ≤ ‖p - q‖ →
      IsBarrier a r {z | T < ς * z.im} S m x₀ x₁ →
      IsBarrier a r {z | T < ς * z.im} {x | 1 - x ∈ S} (fun z => m (1 - conj z)) x₃ x₂ →
      IsSurfaceChart he v K {z | T < ς * z.im ∧ z.re ∈ Ioo (x₁ - 2 * r) (1 - x₂ + 2 * r)} F E
        A A' Q → (∀ z : ℂ, T < ς * z.im → |z.im| ≤ 2 * |(F z).1| + 1) →
      (∀ z : ℂ, T < ς * z.im → z.re ∈ Ioo (x₁ - 2 * r) (1 - x₂ + 2 * r) →
        F z ∈ Z' ∧ σ (F z).1 (F z).2 = 0) →
      IsSolvablePart he u v σ P B d foot
          (F '' {z | T + L < ς * z.im ∧ z.re ∈ Ioo x₀ (1 - x₃)}) Z' C δ ∧
        ∀ {n : ℕ} {s : Fin n → ℝ → Y → ℍ[ℝ]}, (∀ i, Continuous fun p : ℝ × Y => s i p.1 p.2) →
          IsDualSolvablePart he u v σ P B d foot s
            (F '' {z | T + L < ς * z.im ∧ z.re ∈ Ioo x₀ (1 - x₃)}) Z' C δ := by
  have hK0 : 0 < K := one_pos.trans_le hK
  obtain ⟨c₁, hc₁, C₁, hC₁, h1⟩ := exists_isNearlySolvable_of_strip (Y := Y) hK0 hθ
  obtain ⟨c₂, hc₂, C₂, hC₂, h2⟩ := exists_isNearlyDualSolvable_of_strip (Y := Y) hK0 hθ
  set C := max C₁ C₂
  have hC : 0 ≤ C := hC₁.trans (le_max_left _ _)
  set ε := δ / (C * (K ^ 6) ^ 2 + 1)
  have hε : 0 < ε := by positivity
  have hCε : C * (K ^ 6) ^ 2 * ε ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
    gcongr
    linarith
  obtain ⟨a₁, h1⟩ := h1 ε hε
  obtain ⟨a₂, h2⟩ := h2 ε hε
  have hκ : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  obtain ⟨r₁, hr₁, h1⟩ := h1 (min c₁ c₂) 1 hκ.le one_pos le_rfl
    ((mul_one _).trans_le (min_le_left _ _))
  obtain ⟨r₂, hr₂, h2⟩ := h2 (min c₁ c₂) 1 hκ.le one_pos le_rfl
    ((mul_one _).trans_le (min_le_right _ _))
  obtain ⟨L, hL, hlate⟩ := exists_late hε
  set a := max 0 (max a₁ a₂)
  have ha₁ : a₁ ≤ a := (le_max_left _ _).trans (le_max_right _ _)
  have ha₂ : a₂ ≤ a := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨min c₁ c₂, hκ, C * K ^ 6, 2 + L, a, min r₁ r₂, le_max_left _ _, lt_min hr₁ hr₂, ?_⟩
  intro e he u v Ω Z' σ P B d foot R r τ x₀ x₁ x₂ x₃ ς T p q S m c A A' Q F E hS hZ' hΩ hς hr hrr hA
    hpq hb hb' hF hFt hFZ
  obtain ⟨γ, hγ, hγ1, hγ2⟩ := exists_frozen hς T
  obtain ⟨β, hβ, hβ1, hβ2, hβ3⟩ := hlate hς (T + 2)
  set J : Set ℝ := {x | T + 2 < ς * x}
  have hJ : IsOpen J := isOpen_lt continuous_const (by fun_prop)
  -- the operator and its walls for all times
  have hA₁ := IsWallOperator.comp (J := {x | T < ς * x}) (isOpen_lt continuous_const (by fun_prop))
    hγ (fun x => (hγ1 x).1) (fun x => (hγ1 x).2) hA
  set Γ : ℂ → ℂ := fun z => z.re + γ z.im * I with hΓ
  have hΓJ (z : ℂ) (hz : z.im ∈ J) : Γ z = z := by
    have h3 : T + 2 ≤ ς * z.im := le_of_lt hz
    rw [hΓ]
    simp only [hγ2 _ h3, re_add_im]
  have hbar {S' : Set ℝ} {m' : ℂ → ℝ} {y₀ y₁ a' : ℝ}
      (h : IsBarrier a r {z | T < ς * z.im} S' m' y₀ y₁) (ha : a' ≤ a) :
      IsBarrier a' r univ S' (m' ∘ Γ) y₀ y₁ := by
    have h3 (z : ℂ) : T < ς * (Γ z).im := by simpa [hΓ] using (hγ1 z.im).1
    have h4 (z : ℂ) (x : ℝ) : (m' ∘ Γ) (x + z.im * I) = m' (x + (Γ z).im * I) := by simp [hΓ]
    refine ⟨h.le, h.nonpos, h.disjoint, fun z _ => ?_, fun z _ => ?_⟩
    · simp only [h4]
      exact ha.trans (h.le_integral (Γ z) (h3 z))
    · simp only [h4]
      exact h.log_le_integral (Γ z) (h3 z)
  have hm : (fun z => (m ∘ Γ) (1 - conj z)) = (fun z => m (1 - conj z)) ∘ Γ := by
    funext z
    show m ((1 - conj z).re + γ (1 - conj z).im * I) = m (1 - conj (z.re + γ z.im * I))
    congr 1
    simp
    ring
  -- the chart for late times
  set U : Set ℂ := {z | z.im ∈ J ∧ z.re ∈ Ioo (x₁ - 2 * r) (1 - x₂ + 2 * r)}
  have hU : IsOpen U := (hJ.preimage continuous_im).inter (isOpen_Ioo.preimage continuous_re)
  have hJT {x : ℝ} (hx : x ∈ J) : T < ς * x := by
    have h3 : T + 2 < ς * x := hx
    linarith
  have hFU : IsSurfaceChart he v K U F E (A ∘ Γ) (A' ∘ Γ) (Q ∘ Γ) :=
    (hF.mono hU (fun z hz => ⟨hJT hz.1, hz.2⟩) le_rfl).congr fun z hz => by
      simp [hΓJ z hz.1]
  have h0 (z : ℂ) (hz : z ∈ U) : F z ∈ interior Ω ∧ σ (F z).1 (F z).2 = 0 :=
    (hFZ z (hJT hz.1) hz.2).imp_left fun h => hΩ h
  obtain ⟨k', hk, hk'⟩ := hFU.exists_isCurveChart hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le hK h0
  obtain ⟨α, hα⟩ := hFU.exists_isDualChart hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le hK h0 hk'
  set X : Set ℂ := {z | T + (2 + L) < ς * z.im ∧ z.re ∈ Ioo x₀ (1 - x₃)}
  have hX : IsOpen X := (isOpen_lt (f := fun _ : ℂ => T + (2 + L)) (g := fun z => ς * z.im)
    continuous_const (by fun_prop)).inter (isOpen_Ioo.preimage continuous_re)
  have hXU : X ⊆ U := fun z hz => ⟨by
    show T + 2 < ς * z.im
    linarith [hz.1], by linarith [hz.2.1, hb.le], by linarith [hz.2.2, hb'.le]⟩
  have hev (p : ℝ × Y) (hp : p ∈ F '' X) : ∀ᶠ x : ℝ × Y in 𝓝 p, σ x.1 x.2 = 0 → x ∈ F '' X := by
    obtain ⟨z, hz, rfl⟩ := hp
    exact hFU.eventually_mem_image hS h0 (hXU hz) (hX.mem_nhds hz)
  have hZX {Z : Set (ℝ × Y)} (hZE : ∀ p ∈ Z, σ p.1 p.2 = 0 → p ∈ F '' X) (p : ℝ × Y) (hp : p ∈ Z)
      (hp0 : σ p.1 p.2 = 0) : ∃ z, β z.im = 1 ∧ z.re ∈ Icc x₀ (1 - x₃) ∧ F z = p := by
    obtain ⟨z, hz, hzp⟩ := hZE p hp hp0
    exact ⟨z, hβ3 _ (by linarith [hz.1]), Ioo_subset_Icc_self hz.2, hzp⟩
  have hK₁ : 1 ≤ K ^ 6 := one_le_pow₀ hK
  have hCK : 0 ≤ C * K ^ 6 := by positivity
  have hr1 : r ≤ r₁ := hrr.trans (min_le_left _ _)
  have hr2 : r ≤ r₂ := hrr.trans (min_le_right _ _)
  refine ⟨⟨hev, fun Z hZ hZZ hZE => ?_⟩, fun {n s} hs => ⟨hev, fun Z hZ hZZ hZE => ?_⟩⟩
  · exact ((h1 hr hr1 hK₁ hA₁ hpq (hbar hb ha₁)
      (hm ▸ hbar hb' ha₁) hJ hβ hβ1 hβ2 hS.isRetraction hk
      (fun z hz => hFt z (hJT hz)) (hZX hZE)
      fun z hz hz' => (hFZ z (hJT hz) ⟨by linarith [hz'.1], by linarith [hz'.2]⟩).1).mono
        (by positivity) (by gcongr; exact le_max_left _ _) (by positivity)
        ((by gcongr; exact le_max_left _ _ : _ ≤ _).trans hCε) subset_rfl).isSolvable_of_eq_zero hS
          ⟨hZ, hZZ.trans hΩ⟩ ⟨hZ', hΩ⟩ ⟨hCK, hδ.le⟩ fun s hs => hs
  · exact ((h2 hr hr2 hK₁ hA₁ hpq (hbar hb ha₂)
      (hm ▸ hbar hb' ha₂) hJ hβ hβ1 hβ2 hS.isRetraction hk hα
      ⟨hZ', hΩ.trans interior_subset⟩ (fun z hz => hFt z (hJT hz)) (hZX hZE)
      fun z hz hz' => (hFZ z (hJT hz) ⟨by linarith [hz'.1], by linarith [hz'.2]⟩).1).mono
        (by positivity) (by gcongr; exact le_max_right _ _)
        ((by gcongr; exact le_max_right _ _ : _ ≤ _).trans hCε)
        subset_rfl).isDualSolvable_of_eq_zero hS ⟨hZ', hΩ⟩ ⟨hZ, hZZ.trans hΩ⟩ ⟨hZ', hΩ⟩
          ⟨hCK, hδ.le⟩ hs fun s hs => hs

end SeibergWitten.VortexSurface
