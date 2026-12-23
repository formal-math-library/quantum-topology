/-
A surface cut along a second circle, found from three cuts.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.DisjointCuts
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Inverse

/-!
# The fourth side of a square of cuts

Let a surface be cut along a circle and the result be cut along another circle, and let a second
surface be cut to the same twice cut surface with the discs of the first cut.  Then the first
surface cut along the preimage of the second circle is the second surface.

## Main results

* `FarTopology.ConformalBlocks.CurveGlueing.exists_isCutAlong_corner`: the fourth cut.
-/

open Set Function Filter Topology Metric Manifold
open BordismB (ClosedOrientedManifold)
open BordismB.MarkedSurface (polar)
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.CurveGlueing

/-- The plane. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

variable {M M₁ M₂ A : ClosedOrientedManifold 2} {ψ : E₂ → M.carrier} {φ₁ : E₂ → M₁.carrier}
  {ψ₂ : E₂ → M₂.carrier} {k : Bool → E₂ → M₁.carrier} {i j : Bool → E₂ → A.carrier}
  {R ε₁ ε ε₂ : ℝ} {c₁₂ : M.carrier → M₁.carrier} {c₁ : M₁.carrier → A.carrier}
  {K : M₂.carrier → A.carrier}

/-- **The fourth side of a square of cuts**: when the surface cut along `ψ` is cut along `φ₁`, and
a second surface is cut to the same surface with discs which are the images of the discs of the
first cut, the second surface is the first one cut along the preimage of `φ₁`. -/
theorem exists_isCutAlong_corner (hR : 1 < R)
    (h₁₂ : IsCutAlong M.orientation ψ M₁.orientation k R ε₁ c₁₂)
    (h₁ : IsCutAlong M₁.orientation φ₁ A.orientation i R ε c₁)
    (h₂ : IsCutAlong M₂.orientation ψ₂ A.orientation j R ε₂ K)
    (hψ : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ ψ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hψi : InjOn ψ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hφ₁ : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ φ₁ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hφ₁i : InjOn φ₁ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hψ₂ : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ ψ₂ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hψ₂i : InjOn ψ₂ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hjk : ∀ b, (fun x => c₁ (k b x)) =ᶠ[𝓝 0] j b)
    (hφk : ∀ b, ∀ x ∈ {x : E₂ | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}, φ₁ x ≠ k b 0)
    (hij : ∀ b b', ∀ x ∈ ball (0 : E₂) R, i b x ≠ j b' 0) :
    ∃ (φ : E₂ → M.carrier) (l : Bool → E₂ → M₂.carrier) (δ : ℝ)
      (c₂₁ : M.carrier → M₂.carrier),
      IsCutAlong M.orientation φ M₂.orientation l R δ c₂₁ ∧
      IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R} ∧
      InjOn φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R} ∧
      (∀ z, z ∈ φ '' sphere 0 1 ↔ z ∉ ψ '' sphere 0 1 ∧ c₁₂ z ∈ φ₁ '' sphere 0 1) ∧
      (∀ z ∈ ψ '' sphere 0 1, c₂₁ z ∈ ψ₂ '' sphere 0 1) ∧
      (∀ z ∉ ψ '' sphere 0 1, c₂₁ z ∉ ψ₂ '' sphere 0 1 ∧ K (c₂₁ z) = c₁ (c₁₂ z)) ∧
      ∀ b, ∀ x ∈ ball (0 : E₂) R, l b x ∉ ψ₂ '' sphere 0 1 ∧ K (l b x) = i b x := by
  classical
  set Sh : Set E₂ := {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}
  have hsph : sphere (0 : E₂) 1 ⊆ Sh := sphere_subset_shell hR
  set D := ψ '' sphere (0 : E₂) 1
  set C₁ := φ₁ '' sphere (0 : E₂) 1
  set D₂ := ψ₂ '' sphere (0 : E₂) 1
  have hclosed : ∀ {N : ClosedOrientedManifold 2} {χ : E₂ → N.carrier},
      IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ χ Sh → IsClosed (χ '' sphere 0 1) := fun {N χ} hχ =>
    ((isCompact_sphere _ _).image_of_continuousOn fun x hx =>
      (hχ ⟨x, hsph hx⟩).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  have hDo : IsOpen Dᶜ := (hclosed hψ).isOpen_compl
  have hD₂o : IsOpen D₂ᶜ := (hclosed hψ₂).isOpen_compl
  have h0 : (0 : E₂) ∈ ball (0 : E₂) R := mem_ball_self h₁.radius_pos
  have : Nonempty M.carrier := ⟨ψ 0⟩
  have : Nonempty M₂.carrier := ⟨ψ₂ 0⟩
  -- the two inverses
  set u : M₁.carrier → M.carrier := invFunOn c₁₂ Dᶜ
  set v : A.carrier → M₂.carrier := invFunOn K D₂ᶜ
  have hu : ∀ {w}, (∀ b, w ≠ k b 0) → u w ∉ D ∧ c₁₂ (u w) = w := fun {w} hw => by
    have hw' : w ∈ c₁₂ '' Dᶜ := h₁₂.bijOn_collapse.surjOn (by simp [hw true, hw false])
    exact ⟨invFunOn_mem hw', invFunOn_eq hw'⟩
  have hv : ∀ {a}, (∀ b, a ≠ j b 0) → v a ∉ D₂ ∧ K (v a) = a := fun {a} ha => by
    have ha' : a ∈ K '' D₂ᶜ := h₂.bijOn_collapse.surjOn (by simp [ha true, ha false])
    exact ⟨invFunOn_mem ha', invFunOn_eq ha'⟩
  have hvl : ∀ {a}, (∀ b, a ≠ j b 0) → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ v a ∧
      A.orientation.PreservesAt M₂.orientation v a := fun {a} ha => by
    obtain ⟨hm, he⟩ := hv ha
    rw [← he]
    exact ⟨Manifold.isLocalDiffeomorphAt_invFunOn hD₂o h₂.bijOn_collapse.injOn hm
        (h₂.isLocalDiffeomorphAt_collapse _ hm),
      preservesAt_invFunOn hD₂o h₂.bijOn_collapse.injOn hm
        (h₂.isLocalDiffeomorphAt_collapse _ hm) (h₂.preservesAt_collapse _ hm)⟩
  have hjc : ∀ b, c₁ (k b 0) = j b 0 := fun b => (hjk b).self_of_nhds
  have hkC₁ : ∀ b, k b 0 ∉ C₁ := fun b ⟨x, hx, he⟩ => hφk b x (hsph hx) he
  have hkne : ∀ {z}, z ∉ D → ∀ b, c₁₂ z ≠ k b 0 := fun {z} hz b h =>
    h₁₂.bijOn_collapse.mapsTo hz (by cases b <;> simp [h])
  have hA : ∀ {z}, z ∉ D → ∀ b, c₁ (c₁₂ z) ≠ j b 0 := fun {z} hz b h => by
    by_cases hw : c₁₂ z ∈ C₁
    · rw [h₁.collapse_circle _ hw] at h
      exact hij true b 0 h0 h
    · exact hkne hz b (h₁.bijOn_collapse.injOn hw (hkC₁ b) (h.trans (hjc b).symm))
  have hφu : ∀ {x}, x ∈ Sh → u (φ₁ x) ∉ D ∧ c₁₂ (u (φ₁ x)) = φ₁ x := fun {x} hx =>
    hu fun b => hφk b x hx
  -- the cut
  let φ : E₂ → M.carrier := fun x => u (φ₁ x)
  let l : Bool → E₂ → M₂.carrier := fun b x => v (i b x)
  let c : M.carrier → M₂.carrier := fun z =>
    if z ∈ D then ψ₂ (invFunOn ψ (sphere 0 1) z) else v (c₁ (c₁₂ z))
  have hcD : ∀ {x}, x ∈ sphere (0 : E₂) 1 → c (ψ x) = ψ₂ x := fun {x} hx => by
    simp only [c, if_pos (show ψ x ∈ D from mem_image_of_mem ψ hx)]
    rw [(hψi.mono hsph).leftInvOn_invFunOn hx]
  have hc : ∀ {z}, z ∉ D → c z = v (c₁ (c₁₂ z)) := fun {z} hz => if_neg hz
  have hcK : ∀ {z}, z ∉ D → c z ∉ D₂ ∧ K (c z) = c₁ (c₁₂ z) := fun {z} hz => by
    rw [hc hz]
    exact hv (hA hz)
  have hcm : ∀ {z}, z ∈ D → c z ∈ D₂ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hcD hx]
    exact mem_image_of_mem ψ₂ hx
  have hl : ∀ b, ∀ x ∈ ball (0 : E₂) R, l b x ∉ D₂ ∧ K (l b x) = i b x := fun b x hx =>
    hv fun b' => hij b b' x hx
  have hφC : ∀ z, z ∈ φ '' sphere 0 1 ↔ z ∉ D ∧ c₁₂ z ∈ C₁ := by
    refine fun z => ⟨?_, fun ⟨hz, x, hx, he⟩ => ⟨x, hx, ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(hφu (hsph hx)).1, x, hx, (hφu (hsph hx)).2.symm⟩
    · exact h₁₂.bijOn_collapse.injOn (hφu (hsph hx)).1 hz ((hφu (hsph hx)).2.trans he)
  have hφl : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ φ Sh := fun x => by
    show IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (u ∘ φ₁) x
    refine (hφ₁ x).comp (𝓡 2) M.carrier ?_
    obtain ⟨hm, he⟩ := hφu x.2
    rw [← he]
    exact Manifold.isLocalDiffeomorphAt_invFunOn hDo h₁₂.bijOn_collapse.injOn hm
      (h₁₂.isLocalDiffeomorphAt_collapse _ hm)
  have hCo : IsOpen (φ '' sphere 0 1)ᶜ := (hclosed hφl).isOpen_compl
  -- off the first circle
  have hoff : ∀ z ∉ φ '' sphere 0 1, z ∉ D → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ c z ∧
      M.orientation.PreservesAt M₂.orientation c z := by
    intro z hz hzD
    have hz₁ : c₁₂ z ∉ C₁ := fun h => hz ((hφC z).2 ⟨hzD, h⟩)
    have hev : v ∘ c₁ ∘ c₁₂ =ᶠ[𝓝 z] c := by
      filter_upwards [hDo.mem_nhds hzD] with w hw using (hc hw).symm
    have hd₁ := h₁.isLocalDiffeomorphAt_collapse _ hz₁
    have hd₁₂ := h₁₂.isLocalDiffeomorphAt_collapse _ hzD
    obtain ⟨hdv, hov⟩ := hvl (hA hzD)
    refine ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((hd₁₂.comp (𝓡 2) A.carrier hd₁).comp (𝓡 2) M₂.carrier hdv) hev, ?_⟩
    refine Orientation.PreservesAt.congr_of_eventuallyEq ?_ hev
    exact hov.comp (f := c₁ ∘ c₁₂) ((h₁.preservesAt_collapse _ hz₁).comp
      (h₁₂.preservesAt_collapse _ hzD)
      (hd₁.mdifferentiableAt (by simp)) (hd₁₂.mdifferentiableAt (by simp)))
      (hdv.mdifferentiableAt (by simp))
      ((hd₁₂.comp (𝓡 2) A.carrier hd₁).mdifferentiableAt (by simp))
  -- across the first circle
  have hnear : ∀ x₀ ∈ sphere (0 : E₂) 1, (fun x => c (ψ x)) =ᶠ[𝓝 x₀] ψ₂ := by
    intro x₀ hx₀
    obtain ⟨η, hη, hjη⟩ := Metric.eventually_nhds_iff_ball.1 ((hjk true).and (hjk false))
    have hlog : ContinuousAt (fun x : E₂ => Real.log ‖x‖) x₀ :=
      (Real.continuousAt_log (by simp [mem_sphere_zero_iff_norm.1 hx₀])).comp
        continuous_norm.continuousAt
    rw [ContinuousAt, mem_sphere_zero_iff_norm.1 hx₀, Real.log_one] at hlog
    have hpos : 0 < min (min ε₁ ε₂) (min η (Real.log R)) :=
      lt_min (lt_min h₁₂.width_pos h₂.width_pos) (lt_min hη (Real.log_pos hR))
    filter_upwards [hlog (ball_mem_nhds 0 hpos),
      eventually_ne_nhds (ne_of_mem_sphere hx₀ one_ne_zero)] with x hx hx0
    simp only [mem_preimage, mem_ball_zero_iff, Real.norm_eq_abs, lt_min_iff] at hx
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    obtain ⟨θ, hθ⟩ := exists_polar_eq x
    rw [← Real.exp_log hxn] at hθ
    set r := Real.log ‖x‖
    rw [hθ]
    have hm : polar (Real.exp r) θ ∈ Sh := polar_exp_mem_shell hR h4 θ
    by_cases hr : r = 0
    · exact hcD (by rw [hr, Real.exp_zero, mem_sphere_zero_iff_norm, norm_polar zero_le_one])
    have hns : polar (Real.exp r) θ ∉ sphere (0 : E₂) 1 := fun h => hr (by
      rwa [mem_sphere_zero_iff_norm, norm_polar (Real.exp_pos r).le, Real.exp_eq_one_iff] at h)
    have hD' : ψ (polar (Real.exp r) θ) ∉ D := fun ⟨y, hy, he⟩ =>
      hns (hψi (hsph hy) hm he ▸ hy)
    have hD₂' : ψ₂ (polar (Real.exp r) θ) ∉ D₂ := fun ⟨y, hy, he⟩ =>
      hns (hψ₂i (hsph hy) hm he ▸ hy)
    have hKe : c₁ (c₁₂ (ψ (polar (Real.exp r) θ))) = K (ψ₂ (polar (Real.exp r) θ)) := by
      obtain ⟨hl1, hu1⟩ := abs_lt.1 h1
      obtain ⟨hl2, hu2⟩ := abs_lt.1 h2
      obtain ⟨hl3, hu3⟩ := abs_lt.1 h3
      rcases lt_or_gt_of_ne hr with hneg | hpos'
      · rw [h₁₂.collapse_inner r θ hl1 hneg, h₂.collapse_inner r θ hl2 hneg]
        exact (hjη _ (mem_ball_zero_iff.2 (by rw [norm_polar (by linarith)]; linarith))).2
      · rw [h₁₂.collapse_outer r θ hpos' hu1, h₂.collapse_outer r θ hpos' hu2]
        exact (hjη _ (mem_ball_zero_iff.2 (by rw [norm_polar hpos'.le]; linarith))).1
    rw [hc hD', hKe]
    exact h₂.bijOn_collapse.injOn.leftInvOn_invFunOn hD₂'
  have hloc : ∀ z ∉ φ '' sphere 0 1, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ c z := by
    intro z hz
    by_cases hzD : z ∈ D
    · obtain ⟨x, hx, rfl⟩ := hzD
      exact Manifold.isLocalDiffeomorphAt_of_comp_right (hψ ⟨x, hsph hx⟩)
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hψ₂ ⟨x, hsph hx⟩)
          (hnear x hx).symm)
    · exact (hoff z hz hzD).1
  have hor : ∀ z ∉ φ '' sphere 0 1, M.orientation.PreservesAt M₂.orientation c z := by
    intro z hz
    by_cases hzD : z ∈ D
    swap
    · exact (hoff z hz hzD).2
    obtain ⟨x₀, hx₀, rfl⟩ := hzD
    have hShn : Sh ∈ 𝓝 x₀ := ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhds (hsph hx₀)
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hShn
      ((hψ ⟨x₀, hsph hx₀⟩).contMDiffAt.continuousAt.preimage_mem_nhds (hCo.mem_nhds hz)))
    set x₁ : E₂ := (1 + ρ / 2) • x₀
    have hn₀ := mem_sphere_zero_iff_norm.1 hx₀
    have hx₁ : x₁ ∈ ball x₀ ρ := by
      rw [mem_ball, dist_eq_norm, show x₁ - x₀ = (ρ / 2) • x₀ by
        simp only [x₁, add_smul, one_smul, add_sub_cancel_left], norm_smul, hn₀, mul_one,
        Real.norm_of_nonneg (half_pos hρ).le]
      exact half_lt_self hρ
    have hx₁D : ψ x₁ ∉ D := fun ⟨y, hy, he⟩ => by
      have := mem_sphere_zero_iff_norm.1 (hψi (hsph hy) (hball hx₁).1 he ▸ hy)
      rw [norm_smul, hn₀, mul_one, Real.norm_of_nonneg (by positivity)] at this
      linarith
    refine Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
      (by simp : (1 : WithTop ℕ∞) ≤ ∞) ((convex_ball x₀ ρ).isPreconnected.image ψ fun x hx =>
        (hψ ⟨x, (hball hx).1⟩).contMDiffAt.continuousAt.continuousWithinAt)
      (by rintro _ ⟨x, hx, rfl⟩; exact hloc _ (hball hx).2)
      (mem_image_of_mem ψ hx₁) (hoff _ (hball hx₁).2 hx₁D).2
      (mem_image_of_mem ψ (mem_ball_self hρ))
  refine ⟨φ, l, min ε (Real.log R), c, ⟨h₁.radius_pos, lt_min h₁.width_pos (Real.log_pos hR),
    fun b x hx => ?_, ?_, ?_, ?_, ?_, hloc, hor, fun r θ hr hr' => ?_, fun r θ hr' hr => ?_⟩,
    hφl, ?_, hφC, fun z hz => hcm hz, fun z hz => hcK hz, hl⟩
  · exact (h₁.isLocalDiffeomorphAt_disc b x hx).comp (𝓡 2) M₂.carrier
      (hvl fun b' => hij b b' x hx).1
  · intro z hz z' hz' he
    refine h₁.injOn_disc hz hz' ?_
    show i z.1 z.2 = i z'.1 z'.2
    rw [← (hl _ _ hz.2).2, ← (hl _ _ hz'.2).2]
    exact congrArg K he
  · obtain ⟨w, hw⟩ := h₁.preservesAt_disc
    refine ⟨w, fun x hx => ⟨?_, ?_⟩⟩
    · obtain ⟨hd, ho⟩ := hvl fun b' => hij true b' x hx
      exact ho.comp (hw x hx).1 (hd.mdifferentiableAt (by simp))
        ((h₁.isLocalDiffeomorphAt_disc true x hx).mdifferentiableAt (by simp))
    · obtain ⟨hd, ho⟩ := hvl fun b' => hij false b' x hx
      exact (Orientation.preservesAt_neg_neg_iff.2 ho).comp (hw x hx).2
        (hd.mdifferentiableAt (by simp))
        ((h₁.isLocalDiffeomorphAt_disc false x hx).mdifferentiableAt (by simp))
  · intro z hz
    obtain ⟨hzD, hz₁⟩ := (hφC z).1 hz
    rw [hc hzD, h₁.collapse_circle _ hz₁]
  · refine ⟨fun z hz => ?_, fun z hz z' hz' he => ?_, fun y hy => ?_⟩
    · by_cases hzD : z ∈ D
      · rintro (h | h) <;> exact (hl _ 0 h0).1 (h ▸ hcm hzD)
      · have hz₁ : c₁₂ z ∉ C₁ := fun h => hz ((hφC z).2 ⟨hzD, h⟩)
        have hmt := h₁.bijOn_collapse.mapsTo hz₁
        rintro (h | h) <;>
        · have := (hcK hzD).2
          rw [h, (hl _ 0 h0).2] at this
          exact hmt (by simp [← this])
    · by_cases hzD : z ∈ D <;> by_cases hzD' : z' ∈ D
      · obtain ⟨x, hx, rfl⟩ := hzD
        obtain ⟨x', hx', rfl⟩ := hzD'
        rw [hcD hx, hcD hx'] at he
        rw [hψ₂i (hsph hx) (hsph hx') he]
      · exact absurd (he ▸ hcm hzD) (hcK hzD').1
      · exact absurd (he.symm ▸ hcm hzD') (hcK hzD).1
      · have h := congrArg K he
        rw [(hcK hzD).2, (hcK hzD').2] at h
        exact h₁₂.bijOn_collapse.injOn hzD hzD' (h₁.bijOn_collapse.injOn
          (fun h => hz ((hφC z).2 ⟨hzD, h⟩)) (fun h => hz' ((hφC z').2 ⟨hzD', h⟩)) h)
    · by_cases hyD : y ∈ D₂
      · obtain ⟨x, hx, rfl⟩ := hyD
        exact ⟨ψ x, fun h => ((hφC _).1 h).1 (mem_image_of_mem ψ hx), hcD hx⟩
      · have hne : ∀ b, K y ≠ i b 0 := fun b h => hy (by
          have := h₂.bijOn_collapse.injOn hyD (hl b 0 h0).1 (h.trans (hl b 0 h0).2.symm)
          cases b <;> simp [this])
        obtain ⟨w, hw, hwe⟩ := h₁.bijOn_collapse.surjOn
          (show K y ∈ ({i true 0, i false 0} : Set A.carrier)ᶜ by simp [hne true, hne false])
        have hwk : ∀ b, w ≠ k b 0 := fun b h => by
          rw [h, hjc] at hwe
          exact h₂.bijOn_collapse.mapsTo hyD (by cases b <;> simp [hwe])
        obtain ⟨hzD, hze⟩ := hu hwk
        refine ⟨u w, fun h => hw (hze ▸ ((hφC _).1 h).2), ?_⟩
        exact h₂.bijOn_collapse.injOn (hcK hzD).1 hyD
          ((hcK hzD).2.trans ((congrArg c₁ hze).trans hwe))
  · obtain ⟨hm, he⟩ := hφu (polar_exp_mem_shell hR
      (abs_lt.2 ⟨by linarith [Real.log_pos hR], hr'.trans_le (min_le_right _ _)⟩) θ)
    show c (u _) = v _
    rw [hc hm, he, h₁.collapse_outer r θ hr (hr'.trans_le (min_le_left _ _))]
  · have hlow : -Real.log R < r := (neg_le_neg (min_le_right ε _)).trans_lt hr'
    obtain ⟨hm, he⟩ := hφu (polar_exp_mem_shell hR
      (abs_lt.2 ⟨hlow, hr.trans (Real.log_pos hR)⟩) θ)
    show c (u _) = v _
    rw [hc hm, he, h₁.collapse_inner r θ ((neg_le_neg (min_le_left ε _)).trans_lt hr') hr]
  · intro x hx y hy he
    refine hφ₁i hx hy ?_
    rw [← (hφu hx).2, ← (hφu hy).2]
    exact congrArg c₁₂ he

end FarTopology.ConformalBlocks.CurveGlueing

end
