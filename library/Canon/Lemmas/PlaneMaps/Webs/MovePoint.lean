/-
Points of the sphere off a closed set are moved to each other.
-/
import Canon.Lemmas.PlaneMaps.Deform.OverInfinity

/-!
# Moving a point off a closed set

Two points of the sphere in a connected set that does not meet a closed set are moved to each other
by a deformation that rests on the closed set.

## Main results

* `Homeomorph.exists_move`
-/

open Set Topology CategoryTheory.PivotalCategoryB.GraphMarks

namespace Homeomorph

/-- A point of the plane off a closed set is moved to all points near it. -/
theorem eventually_exists_move_coe {P : Set (OnePoint ℂ)} (hP : IsClosed P) {c : ℂ}
    (hc : (c : OnePoint ℂ) ∉ P) : ∀ᶠ y in 𝓝 (c : OnePoint ℂ), ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ,
      (Homeomorph.refl _).IsotopicB φ ∧ EqOn φ id P ∧ φ c = y := by
  obtain ⟨r, hr, hrP⟩ := Metric.isOpen_iff.1
    (hP.isOpen_compl.preimage OnePoint.continuous_coe) c hc
  rw [← OnePoint.isOpenEmbedding_coe.map_nhds_eq, Filter.eventually_map]
  filter_upwards [Metric.ball_mem_nhds c (half_pos hr)] with m hm
  have hk : 0 < 2 / r := by positivity
  have hside : ∀ z : ℂ, (∀ p ∈ [(2 / r, 0), (-(2 / r), 0), (0, 2 / r), (0, -(2 / r))],
      0 < side c p z) ↔ |2 / r * (z.re - c.re)| < 1 ∧ |2 / r * (z.im - c.im)| < 1 := by
    intro z
    simp only [List.forall_mem_cons, side, abs_lt, zero_mul, neg_mul, add_zero]
    constructor
    · rintro ⟨h₁, h₂, h₃, h₄, -⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, List.forall_mem_nil _⟩
  have habs : ∀ a : ℝ, |2 / r * a| < 1 ↔ |a| < r / 2 := fun a => by
    rw [abs_mul, abs_of_pos hk, div_mul_eq_mul_div, div_lt_one hr, lt_div_iff₀' two_pos]
  obtain ⟨φ, hφ, h₁, h₂⟩ := exists_vertexMove c m
    [(2 / r, 0), (-(2 / r), 0), (0, 2 / r), (0, -(2 / r))] ((hside m).2
      ⟨(habs _).2 ((Complex.abs_re_le_norm (m - c)).trans_lt (by rwa [← dist_eq_norm])),
        (habs _).2 ((Complex.abs_im_le_norm (m - c)).trans_lt (by rwa [← dist_eq_norm]))⟩)
  have hφr : ∀ z : ℂ, r ≤ dist z c → φ z = z := by
    intro z hz
    refine h₂ z ?_
    by_contra! h
    rw [hside, habs, habs] at h
    refine hz.not_gt ((dist_eq_norm z c).trans_lt
      ((Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_))
    rw [Complex.sub_re, Complex.sub_im]
    linarith
  refine ⟨φ, hφ, fun x hx => ?_, ?_⟩
  · induction x with
    | infty =>
      refine tendsto_nhds_unique (φ.continuous.continuousWithinAt (s := {OnePoint.infty}ᶜ)) ?_
      rw [OnePoint.nhdsNE_infty_eq, Filter.tendsto_map'_iff]
      exact OnePoint.tendsto_coe_infty.congr' (Filter.mem_of_superset
        ((isCompact_closedBall c r).compl_mem_coclosedCompact_of_isClosed
          Metric.isClosed_closedBall) fun z hz =>
            (hφr z (not_le.1 (mt Metric.mem_closedBall.2 hz)).le).symm)
    | coe z => exact hφr z (not_lt.1 fun h => hrP h hx)
  · have h := h₁ (c + r / 2) ?_ ?_ 0 ⟨le_rfl, zero_le_one⟩
    · simpa using h
    · have h₃ : 2 / r * (r / 2) = 1 := by field_simp
      simp [side, h₃]
    · have h₃ : 2 / r * (r / 2) = 1 := by field_simp
      simp [side, h₃]

/-- A point off a closed set is moved to all points near it. -/
theorem eventually_exists_move {P : Set (OnePoint ℂ)} (hP : IsClosed P) {x : OnePoint ℂ}
    (hx : x ∉ P) : ∀ᶠ y in 𝓝 x, ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ,
      (Homeomorph.refl _).IsotopicB φ ∧ EqOn φ id P ∧ φ x = y := by
  induction x with
  | coe c => exact eventually_exists_move_coe hP hx
  | infty =>
    let e : OnePoint ℂ ≃ₜ OnePoint ℂ := ⟨⟨invertPoint, invertPoint, invertPoint_invertPoint,
      invertPoint_invertPoint⟩, continuous_invertPoint, continuous_invertPoint⟩
    have h := eventually_exists_move_coe (hP.preimage e.continuous) (c := 0)
      (show invertPoint (0 : ℂ) ∉ P by rwa [invertPoint_zero])
    rw [← invertPoint_infty] at h
    filter_upwards [(e.continuous.tendsto OnePoint.infty).eventually h]
    rintro y ⟨φ, hφ, hφP, hy⟩
    refine ⟨e.symm.trans (φ.trans e), hφ.refl_conj e, fun x hx => ?_, ?_⟩
    · have h₁ : φ (invertPoint x) = invertPoint x := hφP (show invertPoint (invertPoint x) ∈ P by
        rwa [invertPoint_invertPoint])
      exact (congrArg invertPoint h₁).trans (invertPoint_invertPoint x)
    · exact (congrArg invertPoint hy).trans (invertPoint_invertPoint y)

/-- **Points in a connected set off a closed set are moved to each other** by a deformation that
rests on the closed set. -/
theorem exists_move {P S : Set (OnePoint ℂ)} (hP : IsClosed P) (hS : IsPreconnected S)
    (hSP : Disjoint S P) {x y : OnePoint ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB φ ∧ EqOn φ id P ∧ φ x = y := by
  refine hS.induction₂ (fun x y => ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ,
      (Homeomorph.refl _).IsotopicB φ ∧ EqOn φ id P ∧ φ x = y)
    (fun x hx => (eventually_exists_move hP (disjoint_left.1 hSP hx)).filter_mono
      nhdsWithin_le_nhds)
    ?_ ?_ hx hy
  · rintro x _ _ - - - ⟨φ, hφ, hφP, rfl⟩ ⟨ψ, hψ, hψP, rfl⟩
    exact ⟨φ.trans ψ, hφ.trans_homeomorph hψ, fun z hz =>
      (congrArg ψ (hφP hz)).trans (hψP hz), rfl⟩
  · rintro x _ - - ⟨φ, hφ, hφP, rfl⟩
    exact ⟨φ.symm, hφ.refl_symm, fun z hz => φ.symm_apply_eq.2 (hφP hz).symm,
      φ.symm_apply_apply x⟩

end Homeomorph
