/-
An arc from the centre of a star into a face of its complement.
-/
import Canon.Lemmas.MarkedSurface.StateSum.TransverseParts
import Canon.Lemmas.MarkedSurface.GeneralPosition.MarkedPlanar
import Canon.Lemmas.MarkedSurface.Crossings
import Canon.Lemmas.Jordan.ArcChain

/-!
# An arc from the centre of a star into a face of its complement

Let a set `X` be a star at the point `m` in a chart, and let `V` be a face of the complement of
`X`, a connected component of the part of that complement in a planar piece of the space, whose
closure contains points of a ray of the star arbitrarily close to `m`.  Then a thin sector of the
chart next to that ray lies in `V`, and a point `b` on the boundary of `V` that can be reached
from `V` is joined to `m` by an arc that runs in `V` and is a straight ray of the chart near `m`.

## Main statements

* `MarkedSurface.forall_mem_closure_of_slit`: a face of the complement of a slit whose closure
  contains one point of the slit contains all of the slit in its closure.
* `MarkedSurface.exists_isArc_of_isStarChart`: the arc from the centre of the star.
-/

open Set Metric Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-! ### Thin sectors of the plane -/

/-- The open half-plane of the points `w` with `0 < c₁ Re (w / u) + c₂ Im (w / u)` is convex. -/
theorem convex_setOf_pos_div (u : ℂ) (c₁ c₂ : ℝ) :
    Convex ℝ {w : ℂ | 0 < c₁ * (w / u).re + c₂ * (w / u).im} := by
  have hlin : IsLinearMap ℝ fun w : ℂ => c₁ * (w / u).re + c₂ * (w / u).im := by
    refine ⟨fun x y => ?_, fun c x => ?_⟩
    · simp only [add_div, Complex.add_re, Complex.add_im]
      ring
    · simp only [Complex.real_smul, mul_div_assoc, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        smul_eq_mul]
      ring
  exact convex_halfSpace_gt hlin 0

/-- The open thin sector at the origin on the side `σ` of the ray in the direction `u`: the
points `z` of norm less than `r` for which the imaginary part of `z / u` has the sign of `σ` and
is in absolute value less than `ε` times the real part. -/
def thinSector (u : ℂ) (ε r σ : ℝ) : Set ℂ :=
  {z | ‖z‖ < r ∧ 0 < σ * (z / u).im ∧ |(z / u).im| < ε * (z / u).re}

/-- A thin sector is convex. -/
theorem convex_thinSector (u : ℂ) (ε r σ : ℝ) : Convex ℝ (thinSector u ε r σ) := by
  have h : thinSector u ε r σ = ball 0 r ∩ {w : ℂ | 0 < 0 * (w / u).re + σ * (w / u).im} ∩
      ({w : ℂ | 0 < ε * (w / u).re + 1 * (w / u).im} ∩
        {w : ℂ | 0 < ε * (w / u).re + (-1) * (w / u).im}) := by
    ext z
    simp only [thinSector, mem_ofPred_eq, mem_inter_iff, mem_ball_zero_iff, abs_lt]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨h1, by linarith, by linarith, by linarith⟩
  rw [h]
  exact ((convex_ball 0 r).inter (convex_setOf_pos_div u 0 σ)).inter
    ((convex_setOf_pos_div u ε 1).inter (convex_setOf_pos_div u ε (-1)))

/-- A thin sector is open. -/
theorem isOpen_thinSector (u : ℂ) (ε r σ : ℝ) : IsOpen (thinSector u ε r σ) := by
  have hc : Continuous fun z : ℂ => z / u := continuous_id.div_const u
  exact (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt continuous_const (continuous_const.mul (Complex.continuous_im.comp hc))).inter
      (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp hc))
        (continuous_const.mul (Complex.continuous_re.comp hc))))

/-- Near a direction `u` of a star with directions of norm one, the star is the ray of `u`. -/
theorem exists_pos_forall_mem_star_singleton {D : Finset ℂ} (hD : ∀ v ∈ D, ‖v‖ = 1) {u : ℂ}
    (hu : u ∈ D) : ∃ ε > 0, ∀ w ∈ ball u ε, w ∈ star D → w ∈ star {u} := by
  classical
  have hcl : IsClosed (star (D.erase u)) := isClosed_star_of_ne_zero fun v hv =>
    norm_ne_zero_iff.1 (by rw [hD v (Finset.mem_of_mem_erase hv)]; exact one_ne_zero)
  have hu' : u ∉ star (D.erase u) := by
    rintro ⟨v, hv, t, ht, h⟩
    have hv1 := hD v (Finset.mem_of_mem_erase hv)
    have ht1 : t = 1 := by
      have := congrArg norm h
      rw [hD u hu, norm_mul, hv1, mul_one, Complex.norm_real, Real.norm_of_nonneg ht] at this
      exact this.symm
    rw [ht1, Complex.ofReal_one, one_mul] at h
    exact Finset.ne_of_mem_erase hv h.symm
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl u hu'
  refine ⟨ε, hε, fun w hw hwD => ?_⟩
  obtain ⟨v, hv, t, ht, rfl⟩ := hwD
  by_cases hvu : v = u
  · subst hvu
    exact ⟨v, Finset.mem_singleton_self v, t, ht, rfl⟩
  · exact absurd ⟨v, Finset.mem_erase.2 ⟨hvu, hv⟩, t, ht, rfl⟩ (hball hw)

/-- A thin double sector about a direction `u` of a star with directions of norm one lies in a
given open cone that contains `u`, and meets the star only in the ray of `u`. -/
theorem exists_pos_forall_abs_im_lt {D : Finset ℂ} (hD : ∀ v ∈ D, ‖v‖ = 1) {u : ℂ} (hu : u ∈ D)
    {C : Set ℂ} (hC : IsOpen C) (huC : u ∈ C)
    (hcone : ∀ z ∈ C, ∀ t : ℝ, 0 < t → (t : ℂ) * z ∈ C) :
    ∃ ε > 0, ∀ z : ℂ, |(z / u).im| < ε * (z / u).re →
      z ∈ C ∧ (z ∈ star D → (z / u).im = 0) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_pos_forall_mem_star_singleton hD hu
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.isOpen_iff.1 hC u huC
  have hu1 := hD u hu
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun z hz => ?_⟩
  have hapos : 0 < (z / u).re := by
    by_contra h
    have : min ε₁ ε₂ * (z / u).re ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (lt_min hε₁ hε₂).le (not_lt.1 h)
    linarith [abs_nonneg (z / u).im]
  -- the point `z / a` for the real part `a` of `z / u` is close to `u`
  have hz'u : (((z / u).re⁻¹ : ℝ) : ℂ) * z / u = (((z / u).re⁻¹ : ℝ) : ℂ) * (z / u) :=
    mul_div_assoc _ _ _
  have hre : ((((z / u).re⁻¹ : ℝ) : ℂ) * z / u).re = 1 := by
    rw [hz'u, Complex.re_ofReal_mul, inv_mul_cancel₀ hapos.ne']
  have him : ((((z / u).re⁻¹ : ℝ) : ℂ) * z / u).im = (z / u).re⁻¹ * (z / u).im := by
    rw [hz'u, Complex.im_ofReal_mul]
  have hdist : (((z / u).re⁻¹ : ℝ) : ℂ) * z ∈ ball u (min ε₁ ε₂) := by
    have h1 : (((z / u).re⁻¹ : ℝ) : ℂ) * z - u
        = u * ((((z / u).re⁻¹ * (z / u).im : ℝ) : ℂ) * Complex.I) := by
      have h2 : (((z / u).re⁻¹ : ℝ) : ℂ) * z / u - 1
          = (((z / u).re⁻¹ * (z / u).im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · rw [Complex.sub_re, hre]
          simp
        · rw [Complex.sub_im, him]
          simp
      rw [← h2, mul_sub, mul_one, mul_div_cancel₀ _ hu0]
    rw [mem_ball, dist_eq_norm, h1, norm_mul, hu1, one_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hapos,
      inv_mul_lt_iff₀ hapos]
    linarith
  have hzz' : z = ((z / u).re : ℂ) * ((((z / u).re⁻¹ : ℝ) : ℂ) * z) := by
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hapos.ne', Complex.ofReal_one, one_mul]
  refine ⟨?_, fun hzD => ?_⟩
  · rw [hzz']
    exact hcone _ (h₂ (ball_subset_ball (min_le_right _ _) hdist)) _ hapos
  · have hz'D : (((z / u).re⁻¹ : ℝ) : ℂ) * z ∈ star D := by
      have := (smul_mem_star_iff (d := D) (inv_pos.2 hapos) (z := z)).2 hzD
      rwa [Complex.real_smul] at this
    have h3 := ((mem_star_singleton hu0).1
      (h₁ _ (ball_subset_ball (min_le_left _ _) hdist) hz'D)).1
    rw [him] at h3
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h (inv_pos.2 hapos).ne'
    · exact h

/-! ### The face along a slit -/

/-- **The face along a slit.**  Let `V` be a union of faces of the open set `O` (every convex
subset of `O` that meets `V` lies in `V`), and let the points `s u` with `0 < s < t₀` form a slit
of `O`: near each of them, the points off the line of `u` lie in `O` and the points on that line
do not lie in `V`.  If the closure of `V` contains one point of the slit, it contains all of
them. -/
theorem forall_mem_closure_of_slit {O V : Set ℂ} {u : ℂ} {t₀ : ℝ}
    (hV : ∀ Y : Set ℂ, Convex ℝ Y → Y ⊆ O → (Y ∩ V).Nonempty → Y ⊆ V)
    (hslit : ∀ s ∈ Ioo 0 t₀, ∃ ε > 0, ∀ w ∈ ball ((s : ℂ) * u) ε,
      ((w / u).im ≠ 0 → w ∈ O) ∧ ((w / u).im = 0 → w ∉ V))
    (hu : ‖u‖ = 1) {s₁ : ℝ} (hs₁ : s₁ ∈ Ioo 0 t₀) (h₁ : (s₁ : ℂ) * u ∈ closure V) :
    ∀ s ∈ Ioo 0 t₀, (s : ℂ) * u ∈ closure V := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  have hZcl : IsClosed {s : ℝ | (s : ℂ) * u ∈ closure V} :=
    isClosed_closure.preimage (by fun_prop)
  have key : ∀ s ∈ Ioo 0 t₀, (s : ℂ) * u ∈ closure V →
      s ∈ interior {s : ℝ | (s : ℂ) * u ∈ closure V} := by
    intro s hs hsZ
    obtain ⟨ε, hε, hball⟩ := hslit s hs
    obtain ⟨w, hwball, hwV⟩ := mem_closure_iff.1 hsZ _ isOpen_ball (mem_ball_self hε)
    have hwim : (w / u).im ≠ 0 := fun h => (hball w hwball).2 h hwV
    obtain ⟨σ, hσ, hwσ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * (w / u).im := by
      rcases lt_or_gt_of_ne hwim with h | h
      · exact ⟨-1, Or.inr rfl, by linarith⟩
      · exact ⟨1, Or.inl rfl, by linarith⟩
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    -- the half of the ball on the side of `w` lies in `V`
    have hYV : ball ((s : ℂ) * u) ε ∩ {w : ℂ | 0 < 0 * (w / u).re + σ * (w / u).im} ⊆ V := by
      refine hV _ ((convex_ball _ _).inter (convex_setOf_pos_div u 0 σ)) (fun w' hw' => ?_)
        ⟨w, ⟨hwball, ?_⟩, hwV⟩
      · refine (hball w' hw'.1).1 fun h => ?_
        have h2 : 0 < 0 * (w' / u).re + σ * (w' / u).im := hw'.2
        rw [h, mul_zero, zero_mul, add_zero] at h2
        exact lt_irrefl _ h2
      · show 0 < 0 * (w / u).re + σ * (w / u).im
        rw [zero_mul, zero_add]
        exact hwσ
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨ε, hε, fun s' hs' => ?_⟩
    have hd : |s' - s| < ε := by rwa [mem_ball, Real.dist_eq] at hs'
    refine closure_mono hYV (Metric.mem_closure_iff.2 fun η hη => ?_)
    have hτpos : 0 < min (η / 2) ((ε - |s' - s|) / 2) := lt_min (by positivity) (by linarith)
    have hτ1 := min_le_left (η / 2) ((ε - |s' - s|) / 2)
    have hτ2 := min_le_right (η / 2) ((ε - |s' - s|) / 2)
    have hnorm : ‖(((σ * min (η / 2) ((ε - |s' - s|) / 2) : ℝ) : ℂ)) * Complex.I‖
        = min (η / 2) ((ε - |s' - s|) / 2) := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, hσabs,
        one_mul, abs_of_pos hτpos]
    refine ⟨((s' : ℂ) + ((σ * min (η / 2) ((ε - |s' - s|) / 2) : ℝ) : ℂ) * Complex.I) * u,
      ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm, ← sub_mul, norm_mul, hu, mul_one]
      have h3 : (s' : ℂ) + ((σ * min (η / 2) ((ε - |s' - s|) / 2) : ℝ) : ℂ) * Complex.I - s
          = ((s' - s : ℝ) : ℂ) + ((σ * min (η / 2) ((ε - |s' - s|) / 2) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h3]
      refine (norm_add_le _ _).trans_lt ?_
      rw [hnorm, Complex.norm_real, Real.norm_eq_abs]
      linarith
    · show 0 < 0 * _ + σ * _
      rw [mul_div_cancel_right₀ _ hu0, zero_mul, zero_add, Complex.add_im, Complex.ofReal_im,
        zero_add, Complex.im_ofReal_mul, Complex.I_im, mul_one, ← mul_assoc, hσ2, one_mul]
      exact hτpos
    · rw [dist_eq_norm, ← sub_mul, norm_mul, hu, mul_one, sub_add_cancel_left, norm_neg, hnorm]
      linarith
  intro s hs
  have hsub : Ioo 0 t₀ ⊆ interior {s : ℝ | (s : ℂ) * u ∈ closure V} :=
    isPreconnected_Ioo.subset_of_closure_inter_subset isOpen_interior
      ⟨s₁, hs₁, key s₁ hs₁ h₁⟩
      fun x hx => key x hx.2 (hZcl.closure_subset_iff.2 interior_subset hx.1)
  exact interior_subset (s := {s : ℝ | (s : ℂ) * u ∈ closure V}) (hsub hs)

/-! ### The arc from the centre of a star -/

/-- **An arc from the centre of a star into a face.**  Let `F` be a chart on `U` in which `X` is
the star with directions `D` at `m`, with a local inverse `φ` on the part of a disc in an open
cone `C` that contains the directions.  Let `V` be a set disjoint from `X` that contains every
connected subset of `P` off `X` which it meets, in which any two points are joined by an arc,
and whose closure contains points of `X` other than `m` arbitrarily close to `m`; planar pieces
of the space near `m` lie in `P`.  If the point `b` outside `V` is the end of an arc `α₃` that
otherwise runs in `V`, then there is an arc `α` from `m` to `b` that runs in `V` between its end
points and is, near `m`, the ray of the chart in a direction `u` which is not in `D`. -/
theorem exists_isArc_of_isStarChart [T2Space S] {X V P : Set S} {m b c₃ : S} {D : Finset ℂ}
    {U : Set S} {F : S → ℂ} (hF : IsStarChart X m D U F) (hD : ∀ u ∈ D, ‖u‖ = 1) {C : Set ℂ}
    (hC : IsOpen C) (hcone : ∀ z ∈ C, ∀ t : ℝ, 0 < t → (t : ℂ) * z ∈ C) (hDC : ∀ u ∈ D, u ∈ C)
    {r : ℝ} (hr : 0 < r) {φ : ℂ → S} (hφc : ContinuousOn φ (insert 0 (ball 0 r ∩ C)))
    (hφ : ∀ z ∈ insert (0 : ℂ) (ball 0 r ∩ C), φ z ∈ U ∧ F (φ z) = z) (hVX : Disjoint V X)
    (hVcomp : ∀ Y : Set S, IsPreconnected Y → Y ⊆ P → Disjoint Y X → (Y ∩ V).Nonempty → Y ⊆ V)
    (hplanar : ∃ W ∈ 𝓝 m, ∀ (g : ℂ → S) (G : Set ℂ), IsOpen G → ContinuousOn g G → InjOn g G →
      g '' G ⊆ W → m ∉ g '' G → g '' G ⊆ P)
    (hκ : ∀ W ∈ 𝓝 m, ∃ x ∈ W, x ∈ X ∧ x ≠ m ∧ x ∈ closure V)
    (harc : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ∃ A ⊆ V, Jordan.IsArc A x y) {α₃ : Set S}
    (hα₃ : Jordan.IsArc α₃ c₃ b) (hα₃V : α₃ \ {b} ⊆ V) (hbV : b ∉ V) (hmV : m ∉ V)
    (hmb : m ≠ b) :
    ∃ (α : Set S) (u : ℂ), Jordan.IsArc α m b ∧ α \ {m, b} ⊆ V ∧ ‖u‖ = 1 ∧ u ∈ C ∧ u ∉ D ∧
      ∃ δ > 0, ∀ x ∈ U, ‖F x‖ < δ → (x ∈ α ↔ F x ∈ star {u}) := by
  obtain ⟨W, hW, hWP⟩ := hplanar
  obtain ⟨δ₁, hδ₁, hδ₁W⟩ := hF.exists_pos W hW
  have hr'pos : 0 < min r δ₁ := lt_min hr hδ₁
  -- a point `x₂` of `X` near `m` in the closure of `V`, on the ray of `uκ`
  have hN : U ∩ F ⁻¹' ball 0 (min r δ₁) ∈ 𝓝 m :=
    (hF.continuousOn.isOpen_inter_preimage hF.isOpen isOpen_ball).mem_nhds
      ⟨hF.mem, by rw [mem_preimage, hF.apply_self]; exact mem_ball_self hr'pos⟩
  obtain ⟨x₂, ⟨hx₂U, hx₂r⟩, hx₂X, hx₂m, hx₂V⟩ := hκ _ hN
  obtain ⟨uκ, huκ, a₂, ha₂, hFx₂⟩ := (hF.mem_iff x₂ hx₂U).1 hx₂X
  have ha₂pos : 0 < a₂ := lt_of_le_of_ne ha₂ fun h =>
    hx₂m (hF.injOn hx₂U hF.mem (by rw [hFx₂, ← h, hF.apply_self]; simp))
  have huκ1 := hD uκ huκ
  have huκ0 : uκ ≠ 0 := norm_ne_zero_iff.1 (by rw [huκ1]; exact one_ne_zero)
  obtain ⟨ε, hε, hsec⟩ := exists_pos_forall_abs_im_lt hD huκ hC (hDC uκ huκ) hcone
  have hSecC : ∀ σ : ℝ, thinSector uκ ε (min r δ₁) σ ⊆ ball 0 r ∩ C := fun σ z hz =>
    ⟨mem_ball_zero_iff.2 (hz.1.trans_le (min_le_left _ _)), (hsec z hz.2.2).1⟩
  have hSecφ : ∀ σ : ℝ, ∀ z ∈ thinSector uκ ε (min r δ₁) σ, φ z ∈ U ∧ F (φ z) = z :=
    fun σ z hz => hφ z (Or.inr (hSecC σ hz))
  have hSecD : ∀ σ : ℝ, ∀ z ∈ thinSector uκ ε (min r δ₁) σ, z ∉ star D := fun σ z hz hzD => by
    have h1 := hz.2.1
    rw [(hsec z hz.2.2).2 hzD, mul_zero] at h1
    exact lt_irrefl _ h1
  -- a point `y` of `V` near `x₂`, which lies in one of the two thin sectors
  have hopen : IsOpen (U ∩ F ⁻¹' {z : ℂ | ‖z‖ < min r δ₁ ∧ |(z / uκ).im| < ε * (z / uκ).re}) := by
    refine hF.continuousOn.isOpen_inter_preimage hF.isOpen ?_
    have hc : Continuous fun z : ℂ => z / uκ := continuous_id.div_const uκ
    exact (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp hc))
        (continuous_const.mul (Complex.continuous_re.comp hc)))
  have hx₂N : x₂ ∈ U ∩ F ⁻¹' {z : ℂ | ‖z‖ < min r δ₁ ∧ |(z / uκ).im| < ε * (z / uκ).re} := by
    refine ⟨hx₂U, mem_ball_zero_iff.1 hx₂r, ?_⟩
    show |(F x₂ / uκ).im| < ε * (F x₂ / uκ).re
    rw [hFx₂, mul_div_cancel_right₀ _ huκ0, Complex.ofReal_im, Complex.ofReal_re, abs_zero]
    exact mul_pos hε ha₂pos
  obtain ⟨y, ⟨hyU, hyr, hyε⟩, hyV⟩ := mem_closure_iff.1 hx₂V _ hopen hx₂N
  have hyim : (F y / uκ).im ≠ 0 := fun h0 => by
    have hre : 0 ≤ (F y / uκ).re := by
      have h1 : |(F y / uκ).im| < ε * (F y / uκ).re := hyε
      rw [h0, abs_zero] at h1
      exact ((mul_pos_iff_of_pos_left hε).1 h1).le
    obtain ⟨v, hv, t, ht, hvt⟩ := (mem_star_singleton huκ0).2 ⟨h0, hre⟩
    rw [Finset.mem_singleton] at hv
    subst hv
    exact hVX.le_bot ⟨hyV, (hF.mem_iff y hyU).2 ⟨v, huκ, t, ht, hvt⟩⟩
  obtain ⟨σ, hσ, hyσ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * (F y / uκ).im := by
    rcases lt_or_gt_of_ne hyim with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  -- the image of that thin sector lies in `V`
  have hSecV : φ '' thinSector uκ ε (min r δ₁) σ ⊆ V := by
    have hcont : ContinuousOn φ (thinSector uκ ε (min r δ₁) σ) :=
      hφc.mono fun z hz => Or.inr (hSecC σ hz)
    refine hVcomp _ ((convex_thinSector uκ ε (min r δ₁) σ).isPreconnected.image φ hcont) ?_ ?_
      ⟨y, ⟨F y, ⟨hyr, hyσ, hyε⟩, ?_⟩, hyV⟩
    · refine hWP φ _ (isOpen_thinSector uκ ε (min r δ₁) σ) hcont ?_ ?_ ?_
      · intro z hz w hw hzw
        have h1 := congrArg F hzw
        rwa [(hSecφ σ z hz).2, (hSecφ σ w hw).2] at h1
      · rintro _ ⟨z, hz, rfl⟩
        refine hδ₁W _ (hSecφ σ z hz).1 ?_
        rw [(hSecφ σ z hz).2]
        exact hz.1.trans_le (min_le_right _ _)
      · rintro ⟨z, hz, hzm⟩
        have h1 := (hSecφ σ z hz).2
        rw [hzm, hF.apply_self] at h1
        have h2 := hz.2.1
        rw [← h1, zero_div, Complex.zero_im, mul_zero] at h2
        exact lt_irrefl _ h2
    · rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hX
      have h1 := (hF.mem_iff _ (hSecφ σ z hz).1).1 hX
      rw [(hSecφ σ z hz).2] at h1
      exact hSecD σ z hz h1
    · exact hF.injOn (hSecφ σ _ ⟨hyr, hyσ, hyε⟩).1 hyU (hSecφ σ _ ⟨hyr, hyσ, hyε⟩).2
  -- the direction `u` in the thin sector
  have hw₀0 : (⟨1, σ * (ε / 2)⟩ : ℂ) ≠ 0 := fun h => one_ne_zero (congrArg Complex.re h)
  have hnpos : 0 < ‖(⟨1, σ * (ε / 2)⟩ : ℂ)‖ := norm_pos_iff.2 hw₀0
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ‖(⟨1, σ * (ε / 2)⟩ : ℂ)‖ := ⟨_, rfl⟩
  rw [← hn] at hnpos
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = uκ * ⟨1, σ * (ε / 2)⟩ / n := ⟨_, rfl⟩
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_div, norm_mul, huκ1, one_mul, Complex.norm_real, Real.norm_of_nonneg hnpos.le,
      ← hn, div_self hnpos.ne']
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)
  have hdiv : ∀ s : ℝ, (s : ℂ) * u / uκ = ((s / n : ℝ) : ℂ) * ⟨1, σ * (ε / 2)⟩ := fun s => by
    rw [hu]
    push_cast
    field_simp
  have hsu : ∀ s : ℝ, 0 < s → s < min r δ₁ → (s : ℂ) * u ∈ thinSector uκ ε (min r δ₁) σ := by
    intro s hs hsr
    have hsn : 0 < s / n := div_pos hs hnpos
    refine ⟨?_, ?_, ?_⟩
    · rwa [norm_mul, hu1, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.le]
    · rw [hdiv, Complex.im_ofReal_mul]
      have h1 : σ * (s / n * (σ * (ε / 2))) = s / n * (ε / 2) * (σ * σ) := by ring
      rw [h1, hσ2, mul_one]
      positivity
    · rw [hdiv, Complex.im_ofReal_mul, Complex.re_ofReal_mul, abs_mul, abs_mul, abs_of_pos hsn,
        mul_one, hσabs, one_mul, abs_of_pos (by positivity : (0 : ℝ) < ε / 2)]
      nlinarith [mul_pos hsn hε]
  -- the straight arc `α₁` from `m` in the direction `u`
  have hcpos : 0 < min r δ₁ / 2 := by positivity
  have hcr : min r δ₁ / 2 < min r δ₁ := half_lt_self hr'pos
  have hmem : ∀ s ∈ Icc (0 : ℝ) (min r δ₁ / 2),
      (s : ℂ) * u ∈ insert (0 : ℂ) (ball 0 r ∩ C) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · left
      rw [← h]
      simp
    · right
      exact hSecC σ (hsu s h (hs.2.trans_lt hcr))
  have hγ₁c : ContinuousOn (fun s : ℝ => φ ((s : ℂ) * u)) (Icc 0 (min r δ₁ / 2)) :=
    hφc.comp (Continuous.continuousOn (by fun_prop)) hmem
  have hFγ₁ : ∀ s ∈ Icc (0 : ℝ) (min r δ₁ / 2),
      φ ((s : ℂ) * u) ∈ U ∧ F (φ ((s : ℂ) * u)) = (s : ℂ) * u := fun s hs => hφ _ (hmem s hs)
  have hγ₁inj : InjOn (fun s : ℝ => φ ((s : ℂ) * u)) (Icc 0 (min r δ₁ / 2)) := by
    intro s hs t ht hst
    have h1 := congrArg F hst
    simp only at h1
    rw [(hFγ₁ s hs).2, (hFγ₁ t ht).2] at h1
    exact Complex.ofReal_injective (mul_right_cancel₀ hu0 h1)
  have hγ₁0 : φ (((0 : ℝ) : ℂ) * u) = m := by
    have h0 := hFγ₁ 0 (left_mem_Icc.2 hcpos.le)
    refine hF.injOn h0.1 hF.mem ?_
    rw [h0.2, hF.apply_self]
    simp
  have hγ₁V : ∀ s ∈ Ioc (0 : ℝ) (min r δ₁ / 2), φ ((s : ℂ) * u) ∈ V := fun s hs =>
    hSecV (mem_image_of_mem φ (hsu s hs.1 (hs.2.trans_lt hcr)))
  have hc₁V := hγ₁V _ (right_mem_Ioc.2 hcpos)
  -- an arc from the end of `α₁` to `b`
  have hc₃V : c₃ ∈ V := hα₃V ⟨hα₃.left_mem, hα₃.ne⟩
  obtain ⟨α₂₃, hα₂₃, hα₂₃V⟩ : ∃ α₂₃ : Set S,
      Jordan.IsArc α₂₃ (φ (((min r δ₁ / 2 : ℝ) : ℂ) * u)) b ∧ α₂₃ \ {b} ⊆ V := by
    by_cases h13 : φ (((min r δ₁ / 2 : ℝ) : ℂ) * u) = c₃
    · rw [h13]
      exact ⟨α₃, hα₃, hα₃V⟩
    · obtain ⟨A₂, hA₂V, hA₂⟩ := harc _ hc₁V _ hc₃V h13
      obtain ⟨C₂, hC₂, hC₂arc⟩ := hA₂.exists_subset_union hα₃ fun h => hbV (h ▸ hc₁V)
      refine ⟨C₂, hC₂arc, fun x hx => ?_⟩
      rcases hC₂ hx.1 with h | h
      · exact hA₂V h
      · exact hα₃V ⟨h, hx.2⟩
  have hmα : m ∉ α₂₃ := fun h => hmV (hα₂₃V ⟨h, hmb⟩)
  -- the first point of `α₁` on that arc
  have hcl : IsClosed (Icc (0 : ℝ) (min r δ₁ / 2) ∩ (fun s : ℝ => φ ((s : ℂ) * u)) ⁻¹' α₂₃) :=
    hγ₁c.preimage_isClosed_of_isClosed isClosed_Icc hα₂₃.isClosed
  have hne : (Icc (0 : ℝ) (min r δ₁ / 2) ∩ (fun s : ℝ => φ ((s : ℂ) * u)) ⁻¹' α₂₃).Nonempty :=
    ⟨_, right_mem_Icc.2 hcpos.le, hα₂₃.left_mem⟩
  have hbdd : BddBelow (Icc (0 : ℝ) (min r δ₁ / 2) ∩ (fun s : ℝ => φ ((s : ℂ) * u)) ⁻¹' α₂₃) :=
    ⟨0, fun t ht => ht.1.1⟩
  have hs_mem := hcl.csInf_mem hne hbdd
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = sInf (Icc (0 : ℝ) (min r δ₁ / 2) ∩
      (fun s : ℝ => φ ((s : ℂ) * u)) ⁻¹' α₂₃) := ⟨_, rfl⟩
  rw [← hs₀] at hs_mem
  have hs₀pos : 0 < s₀ := lt_of_le_of_ne hs_mem.1.1 fun h => hmα (by
    have h1 : φ ((s₀ : ℂ) * u) ∈ α₂₃ := hs_mem.2
    rwa [← h, hγ₁0] at h1)
  have hsub : Icc 0 s₀ ⊆ Icc (0 : ℝ) (min r δ₁ / 2) := Icc_subset_Icc le_rfl hs_mem.1.2
  have hA' : Jordan.IsArc ((fun s : ℝ => φ ((s : ℂ) * u)) '' Icc 0 s₀) m (φ ((s₀ : ℂ) * u)) := by
    have h1 := Jordan.IsArc.of_Icc hs₀pos (hγ₁c.mono hsub) (hγ₁inj.mono hsub)
    rwa [hγ₁0] at h1
  have hA'α : (fun s : ℝ => φ ((s : ℂ) * u)) '' Icc 0 s₀ ∩ α₂₃ = {φ ((s₀ : ℂ) * u)} := by
    ext z
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, htα⟩
      have h1 : s₀ ≤ t := hs₀ ▸ csInf_le hbdd ⟨hsub ht, htα⟩
      rw [mem_singleton_iff, le_antisymm ht.2 h1]
    · rintro rfl
      exact ⟨⟨s₀, right_mem_Icc.2 hs₀pos.le, rfl⟩, hs_mem.2⟩
  have haV : φ ((s₀ : ℂ) * u) ∈ V := hγ₁V s₀ ⟨hs₀pos, hs_mem.1.2⟩
  obtain ⟨B', hB'sub, hB'⟩ := hα₂₃.exists_subarc hs_mem.2 hα₂₃.right_mem fun h => hbV (h ▸ haV)
  have hαarc : Jordan.IsArc ((fun s : ℝ => φ ((s : ℂ) * u)) '' Icc 0 s₀ ∪ B') m b := by
    refine hA'.union hB'
      (Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hA'.right_mem, hB'.left_mem⟩))
    rw [← hA'α]
    exact inter_subset_inter_right _ hB'sub
  obtain ⟨δ₂, hδ₂, hδ₂α⟩ := hF.exists_pos α₂₃ᶜ (hα₂₃.isClosed.isOpen_compl.mem_nhds hmα)
  refine ⟨_, u, hαarc, ?_, hu1, ?_, ?_, min δ₂ s₀, lt_min hδ₂ hs₀pos, fun x hxU hxδ => ?_⟩
  · rintro x ⟨hx | hx, hxmb⟩
    · obtain ⟨t, ht, rfl⟩ := hx
      refine hγ₁V t ⟨lt_of_le_of_ne ht.1 fun h => hxmb (Or.inl ?_), ht.2.trans hs_mem.1.2⟩
      rw [← h]
      exact hγ₁0
    · exact hα₂₃V ⟨hB'sub hx, fun h => hxmb (Or.inr h)⟩
  · have h1 := (hSecC σ (hsu _ hcpos hcr)).2
    have h2 := hcone _ h1 (min r δ₁ / 2)⁻¹ (inv_pos.2 hcpos)
    rwa [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hcpos.ne', Complex.ofReal_one,
      one_mul] at h2
  · intro huD
    have h1 := hFγ₁ _ (right_mem_Icc.2 hcpos.le)
    refine hVX.le_bot ⟨hc₁V, (hF.mem_iff _ h1.1).2 ?_⟩
    rw [h1.2]
    exact ⟨u, huD, _, hcpos.le, rfl⟩
  · constructor
    · rintro (⟨t, ht, rfl⟩ | hx)
      · rw [(hFγ₁ t (hsub ht)).2]
        exact ⟨u, Finset.mem_singleton_self u, t, ht.1, rfl⟩
      · exact absurd (hB'sub hx) (hδ₂α x hxU (hxδ.trans_le (min_le_left _ _)))
    · rintro ⟨v, hv, t, ht, hFx⟩
      rw [Finset.mem_singleton] at hv
      subst hv
      have htδ : t < s₀ := by
        have h1 : ‖F x‖ = t := by
          rw [hFx, norm_mul, hu1, mul_one, Complex.norm_real, Real.norm_of_nonneg ht]
        rw [← h1]
        exact hxδ.trans_le (min_le_right _ _)
      have htI : t ∈ Icc (0 : ℝ) s₀ := ⟨ht, htδ.le⟩
      refine Or.inl ⟨t, htI, hF.injOn (hFγ₁ t (hsub htI)).1 hxU ?_⟩
      rw [(hFγ₁ t (hsub htI)).2, hFx]

/-- **An arc from a marked point into a face.**  Let `X` be a star at `m` in a planar or a
half-planar chart, and let `V`, `P`, `α₃`, `b` be as in
`MarkedSurface.exists_isArc_of_isStarChart`.  Then there is an arc `α` from `m` to `b` that runs
in `V` between its end points, such that `X ∪ α` is again a star at `m`, in a chart of the same
kind. -/
theorem exists_isArc_of_planarAt_or_halfPlanarAt [T2Space S] {X V P : Set S} {m b c₃ : S}
    (hstar : ∃ D : Finset ℂ, D.Nonempty ∧ (∀ u ∈ D, ‖u‖ = 1) ∧
      (PlanarAt X m (star D) ∨ ((∀ u ∈ D, 0 < u.im) ∧ HalfPlanarAt X m (star D))))
    (hVX : Disjoint V X)
    (hVcomp : ∀ Y : Set S, IsPreconnected Y → Y ⊆ P → Disjoint Y X → (Y ∩ V).Nonempty → Y ⊆ V)
    (hplanar : ∃ W ∈ 𝓝 m, ∀ (g : ℂ → S) (G : Set ℂ), IsOpen G → ContinuousOn g G → InjOn g G →
      g '' G ⊆ W → m ∉ g '' G → g '' G ⊆ P)
    (hκ : ∀ W ∈ 𝓝 m, ∃ x ∈ W, x ∈ X ∧ x ≠ m ∧ x ∈ closure V)
    (harc : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ∃ A ⊆ V, Jordan.IsArc A x y) {α₃ : Set S}
    (hα₃ : Jordan.IsArc α₃ c₃ b) (hα₃V : α₃ \ {b} ⊆ V) (hbV : b ∉ V) (hmV : m ∉ V)
    (hmb : m ≠ b) :
    ∃ α : Set S, Jordan.IsArc α m b ∧ α \ {m, b} ⊆ V ∧
      ∃ D : Finset ℂ, D.Nonempty ∧ (∀ u ∈ D, ‖u‖ = 1) ∧
        (PlanarAt (X ∪ α) m (star D) ∨
          ((∀ u ∈ D, 0 < u.im) ∧ HalfPlanarAt (X ∪ α) m (star D))) := by
  classical
  obtain ⟨D, -, hD, ⟨f, hmf, hf0, hfX⟩ | ⟨him, f, hmf, hf0, hfX⟩⟩ := hstar
  · rw [image_inter_source_eq_iff] at hfX
    have hF : IsStarChart X m D f.source fun x => id (f x) :=
      isStarChart_of_isometry isometry_id f hmf hf0 hfX
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 f.open_target 0 (hf0 ▸ f.map_source hmf)
    have hsub : insert (0 : ℂ) (ball 0 r ∩ univ) ⊆ f.target := by
      rintro z (rfl | ⟨hz, -⟩)
      · exact hball (mem_ball_self hr)
      · exact hball hz
    obtain ⟨α, u, hα, hαV, hu1, -, -, δ, hδ, hiff⟩ := exists_isArc_of_isStarChart hF hD
      isOpen_univ (fun _ _ _ _ => mem_univ _) (fun _ _ => mem_univ _) hr
      (f.continuousOn_symm.mono hsub)
      (fun z hz => ⟨f.map_target (hsub hz), f.right_inv (hsub hz)⟩) hVX hVcomp hplanar hκ harc
      hα₃ hα₃V hbV hmV hmb
    refine ⟨α, hα, hαV, insert u D, Finset.insert_nonempty u D, fun v hv => ?_, Or.inl ?_⟩
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hu1
      · exact hD v hv
    · obtain ⟨e', hme', he'0, he'⟩ := exists_chart_of_forall f hmf (V := ball 0 δ) isOpen_ball
        (by rw [hf0]; exact mem_ball_self hδ) (Homeomorph.refl ℂ) (K := X ∪ α)
        (A := star (insert u D)) fun x hx hxV => by
          rw [Finset.insert_eq, star_union, Homeomorph.refl_apply, mem_union, mem_union,
            hfX x hx, ← hiff x hx (mem_ball_zero_iff.1 hxV)]
          exact or_comm
      exact ⟨e', hme', he'0.trans hf0, he'⟩
  · rw [image_inter_source_eq_iff] at hfX
    have hF : IsStarChart X m D f.source fun x => ((f x : halfPlane) : ℂ) :=
      isStarChart_of_isometry isometry_subtype_coe f hmf hf0 hfX
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 f.open_target (f m) (f.map_source hmf)
    have htar : ∀ z ∈ insert (0 : ℂ) (ball 0 r ∩ {z : ℂ | 0 < z.im}),
        halfPlaneFold z ∈ f.target ∧ (halfPlaneFold z : ℂ) = z := by
      intro z hz
      have him0 : 0 ≤ z.im := by
        rcases hz with rfl | ⟨-, hz⟩
        · simp
        · exact le_of_lt hz
      have hcoe := coe_halfPlaneFold him0
      refine ⟨hball ?_, hcoe⟩
      rw [mem_ball, Subtype.dist_eq, hcoe, hf0, dist_zero_right]
      rcases hz with rfl | ⟨hz, -⟩
      · simpa using hr
      · exact mem_ball_zero_iff.1 hz
    obtain ⟨α, u, hα, hαV, hu1, huC, -, δ, hδ, hiff⟩ := exists_isArc_of_isStarChart
      (φ := fun z => f.symm (halfPlaneFold z)) hF hD
      (isOpen_lt continuous_const Complex.continuous_im)
      (fun z hz t ht => by
        show 0 < ((t : ℂ) * z).im
        rw [Complex.im_ofReal_mul]
        exact mul_pos ht hz)
      (fun u hu => him u hu) hr
      (f.continuousOn_symm.comp continuous_halfPlaneFold.continuousOn fun z hz => (htar z hz).1)
      (fun z hz => ⟨f.map_target (htar z hz).1, by
        rw [f.right_inv (htar z hz).1]
        exact (htar z hz).2⟩) hVX hVcomp hplanar hκ harc hα₃ hα₃V hbV hmV hmb
    refine ⟨α, hα, hαV, insert u D, Finset.insert_nonempty u D, fun v hv => ?_,
      Or.inr ⟨fun v hv => ?_, ?_⟩⟩
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hu1
      · exact hD v hv
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact huC
      · exact him v hv
    · obtain ⟨e', hme', he'0, he'⟩ := exists_chart_of_forall f hmf
        (V := {z : halfPlane | ‖(z : ℂ)‖ < δ})
        (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)
        (by
          show ‖((f m : halfPlane) : ℂ)‖ < δ
          rw [hf0, norm_zero]
          exact hδ) (Homeomorph.refl halfPlane) (K := X ∪ α)
        (A := (fun z : halfPlane => (z : ℂ)) ⁻¹' star (insert u D)) fun x hx hxV => by
          have h1 : x ∈ X ↔ ((f x : halfPlane) : ℂ) ∈ star D := hfX x hx
          have h2 := hiff x hx hxV
          rw [Finset.insert_eq, star_union]
          show x ∈ X ∨ x ∈ α ↔
            ((f x : halfPlane) : ℂ) ∈ star {u} ∨ ((f x : halfPlane) : ℂ) ∈ star D
          rw [h1, h2]
          exact or_comm
      exact ⟨e', hme', by rw [he'0]; exact hf0, he'⟩

end MarkedSurface
