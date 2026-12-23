/-
A surface cut along two disjoint circles, in either order.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Data

/-!
# Two disjoint cuts

A surface cut along one circle and then along the image of a second, disjoint one is also the
surface cut along the second and then along the image of the first.

## Main results

* `FarTopology.ConformalBlocks.CurveGlueing.IsCutAlong.shell_comp`: the image of a disjoint shell.
* `FarTopology.ConformalBlocks.CurveGlueing.exists_isCutAlong_square`: the other order.
-/

open Set Function Filter Topology Metric Manifold
open BordismB (ClosedOrientedManifold)
open BordismB.MarkedSurface (polar)
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.CurveGlueing

/-- The plane. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- The middle circle lies in the shell. -/
theorem sphere_subset_shell {R : ℝ} (hR : 1 < R) :
    sphere (0 : E₂) 1 ⊆ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R} := fun x hx => by
  rw [mem_ofPred_eq, mem_sphere_zero_iff_norm.1 hx]
  exact ⟨inv_lt_one_of_one_lt₀ hR, hR⟩

/-- The points of given small logarithmic radius lie in the shell, off the circle unless the
logarithm vanishes. -/
theorem polar_exp_mem_shell {R r : ℝ} (hR : 1 < R) (hr : |r| < Real.log R) (θ : ℝ) :
    polar (Real.exp r) θ ∈ {x : E₂ | R⁻¹ < ‖x‖ ∧ ‖x‖ < R} := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  rw [mem_ofPred_eq, norm_polar (Real.exp_pos r).le, ← Real.exp_log hR0, ← Real.exp_neg]
  exact ⟨Real.exp_lt_exp.2 (abs_lt.1 hr).1, Real.exp_lt_exp.2 (abs_lt.1 hr).2⟩

variable {M M₁ M₂ A : ClosedOrientedManifold 2} {φ ψ : E₂ → M.carrier}
  {k : Bool → E₂ → M₁.carrier} {l : Bool → E₂ → M₂.carrier} {i : Bool → E₂ → A.carrier}
  {R ε₁ ε₂ ε : ℝ} {c₁₂ : M.carrier → M₁.carrier} {c₂₁ : M.carrier → M₂.carrier}
  {c₁ : M₁.carrier → A.carrier}

/-- The collapse carries a shell which misses the circle to a shell. -/
theorem IsCutAlong.shell_comp (h₂₁ : IsCutAlong M.orientation φ M₂.orientation l R ε₂ c₂₁)
    (hψ : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ ψ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hψi : InjOn ψ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hoff : MapsTo ψ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R} (φ '' sphere 0 1)ᶜ) :
    IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ (c₂₁ ∘ ψ) {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R} ∧
      InjOn (c₂₁ ∘ ψ) {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R} :=
  ⟨fun x => (hψ x).comp (𝓡 2) M₂.carrier (h₂₁.isLocalDiffeomorphAt_collapse _ (hoff x.2)),
    fun _ hx _ hy h => hψi hx hy (h₂₁.bijOn_collapse.injOn (hoff hx) (hoff hy) h)⟩

/-- **Two disjoint cuts in the other order**: when the surface cut along the second circle is cut
along the image of the first, the surface cut along the first collapses to the same surface, as
cut along the image of the second. -/
theorem exists_isCutAlong_square (hR : 1 < R)
    (h₁₂ : IsCutAlong M.orientation ψ M₁.orientation k R ε₁ c₁₂)
    (h₂₁ : IsCutAlong M.orientation φ M₂.orientation l R ε₂ c₂₁)
    (h₁ : IsCutAlong M₁.orientation (c₁₂ ∘ φ) A.orientation i R ε c₁)
    (hdisj : Disjoint (φ '' {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}) (ψ '' {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}))
    (hφi : InjOn φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}) (hψi : InjOn ψ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hφc : ContinuousOn φ (sphere 0 1)) (hψc : ContinuousOn ψ (sphere 0 1))
    (hk : ∀ b, MapsTo (k b) (ball 0 R) ((c₁₂ ∘ φ) '' sphere 0 1)ᶜ) :
    ∃ (K : M₂.carrier → A.carrier) (δ : ℝ),
      IsCutAlong M₂.orientation (c₂₁ ∘ ψ) A.orientation (fun b => c₁ ∘ k b) R δ K ∧
      (∀ y ∉ φ '' sphere 0 1, y ∉ ψ '' sphere 0 1 → K (c₂₁ y) = c₁ (c₁₂ y)) ∧
      ∀ b, K (l b 0) = i b 0 ∧ (fun x => K (l b x)) =ᶠ[𝓝 0] i b := by
  classical
  set C := φ '' sphere (0 : E₂) 1 with hC
  set D := ψ '' sphere (0 : E₂) 1 with hD
  have hCD : ∀ {y}, y ∈ C → y ∈ D → False := fun {y} h h' => disjoint_left.1 hdisj
    (image_mono (sphere_subset_shell hR) h) (image_mono (sphere_subset_shell hR) h')
  have hC₁ : (c₁₂ ∘ φ) '' sphere 0 1 = c₁₂ '' C := image_comp c₁₂ φ _
  have hW : ∀ {z}, z ∉ C → z ∉ D → c₁₂ z ∉ c₁₂ '' C := fun {z} hzC hzD ⟨w, hw, he⟩ =>
    hzC (h₁₂.bijOn_collapse.injOn (fun h => hCD hw h) hzD he ▸ hw)
  have hkC : ∀ b, ∀ x ∈ ball (0 : E₂) R, k b x ∉ c₁₂ '' C := fun b x hx => by
    rw [← hC₁]
    exact hk b hx
  have h0 : (0 : E₂) ∈ ball (0 : E₂) R := mem_ball_self h₁₂.radius_pos
  have hWo : IsOpen (C ∪ D)ᶜ :=
    (((isCompact_sphere _ _).image_of_continuousOn hφc).union
      ((isCompact_sphere _ _).image_of_continuousOn hψc)).isClosed.isOpen_compl
  have hne : Nonempty M.carrier := ⟨φ 0⟩
  let inv : M₂.carrier → M.carrier := invFunOn c₂₁ Cᶜ
  have hinv : ∀ {z}, z ∉ C → inv (c₂₁ z) = z := fun {z} hz =>
    h₂₁.bijOn_collapse.invOn_invFunOn.1 hz
  let K : M₂.carrier → A.carrier := fun y =>
    if y = l true 0 then i true 0 else if y = l false 0 then i false 0
    else if inv y ∈ D then c₁ (k true 0) else c₁ (c₁₂ (inv y))
  have hK : ∀ {z}, z ∉ C → K (c₂₁ z) = if z ∈ D then c₁ (k true 0) else c₁ (c₁₂ z) := by
    intro z hz
    have h := h₂₁.bijOn_collapse.mapsTo hz
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at h
    simp only [K, if_neg h.1, if_neg h.2, hinv hz]
  have hKW : ∀ z ∉ C, z ∉ D → K (c₂₁ z) = c₁ (c₁₂ z) := fun z hz hz' => by
    rw [hK hz, if_neg hz']
  have hlog : 0 < Real.log R := Real.log_pos hR
  set δ₀ := min (min ε₂ ε) (min (Real.log R) R)
  have hδ₀ : 0 < δ₀ := lt_min (lt_min h₂₁.width_pos h₁.width_pos) (lt_min hlog h₂₁.radius_pos)
  have hδR : ∀ {x : E₂}, x ∈ ball (0 : E₂) δ₀ → x ∈ ball (0 : E₂) R := fun {x} hx =>
    ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx
  have hshellW : ∀ {r θ}, r ≠ 0 → |r| < Real.log R →
      φ (polar (Real.exp r) θ) ∉ C ∧ φ (polar (Real.exp r) θ) ∉ D := fun {r θ} hr hr' => by
    have hm := polar_exp_mem_shell hR hr' θ
    refine ⟨fun ⟨x, hx, he⟩ => hr ?_, fun h => disjoint_left.1 hdisj ⟨_, hm, rfl⟩
      (image_mono (sphere_subset_shell hR) h)⟩
    rw [hφi (sphere_subset_shell hR hx) hm he, mem_sphere_zero_iff_norm,
      norm_polar (Real.exp_pos r).le, Real.exp_eq_one_iff] at hx
    exact hx
  -- near the centres
  have hcentre : ∀ b, ∀ x ∈ ball (0 : E₂) δ₀, x ≠ 0 →
      ∃ z, z ∉ C ∧ z ∉ D ∧ l b x = c₂₁ z ∧ c₁ (c₁₂ z) = i b x := by
    intro b x hx hx0
    obtain ⟨θ, hθ⟩ := exists_polar_eq x
    have hr : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hrδ : ‖x‖ < δ₀ := mem_ball_zero_iff.1 hx
    have h1 : ‖x‖ < ε₂ := hrδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : ‖x‖ < ε := hrδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h3 : ‖x‖ < Real.log R := hrδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    cases b
    · have habs : |(-‖x‖)| < Real.log R := by rwa [abs_neg, abs_norm]
      obtain ⟨hzC, hzD⟩ := hshellW (θ := θ) (neg_ne_zero.2 hr.ne') habs
      refine ⟨_, hzC, hzD, ?_, ?_⟩
      · rw [h₂₁.collapse_inner _ θ (by linarith) (by linarith), neg_neg, ← hθ]
      · show c₁ ((c₁₂ ∘ φ) _) = _
        rw [h₁.collapse_inner _ θ (by linarith) (by linarith), neg_neg, ← hθ]
    · obtain ⟨hzC, hzD⟩ := hshellW (θ := θ) hr.ne' (by rwa [abs_norm])
      refine ⟨_, hzC, hzD, ?_, ?_⟩
      · rw [h₂₁.collapse_outer _ θ hr h1, ← hθ]
      · show c₁ ((c₁₂ ∘ φ) _) = _
        rw [h₁.collapse_outer _ θ hr h2, ← hθ]
  have hKl0 : ∀ b, K (l b 0) = i b 0 := fun b => by
    cases b
    · simp only [K, if_neg h₂₁.centre_ne.symm, if_pos]
    · simp only [K, if_pos]
  have hKl : ∀ b, (fun x => K (l b x)) =ᶠ[𝓝 0] i b := fun b => by
    filter_upwards [ball_mem_nhds (0 : E₂) hδ₀] with x hx
    by_cases hx0 : x = 0
    · rw [hx0, hKl0]
    · obtain ⟨z, hzC, hzD, he, he'⟩ := hcentre b x hx hx0
      rw [he, hKW z hzC hzD, he']
  -- off the circle
  have hmem : ∀ y ∉ c₂₁ '' D, (∃ b, y = l b 0) ∨ ∃ z, z ∉ C ∧ z ∉ D ∧ c₂₁ z = y := by
    intro y hy
    by_cases hc : ∃ b, y = l b 0
    · exact Or.inl hc
    · simp only [Bool.exists_bool, not_or] at hc
      obtain ⟨z, hz, rfl⟩ := h₂₁.bijOn_collapse.surjOn
        (show y ∈ ({l true 0, l false 0} : Set M₂.carrier)ᶜ by simp [hc.1, hc.2])
      exact Or.inr ⟨z, hz, fun h => hy ⟨z, h, rfl⟩, rfl⟩
  have hofW : ∀ z ∉ C, z ∉ D → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ K (c₂₁ z) ∧
      M₂.orientation.PreservesAt A.orientation K (c₂₁ z) := by
    intro z hz hz'
    have hz₁ : c₁₂ z ∉ (c₁₂ ∘ φ) '' sphere 0 1 := hC₁ ▸ hW hz hz'
    have hev : c₁ ∘ c₁₂ =ᶠ[𝓝 z] K ∘ c₂₁ := by
      filter_upwards [hWo.mem_nhds (show z ∈ (C ∪ D)ᶜ from fun h => h.elim hz hz')] with w hw
      exact (hKW w (fun h => hw (Or.inl h)) fun h => hw (Or.inr h)).symm
    have hd₁ := h₁.isLocalDiffeomorphAt_collapse _ hz₁
    have hd₁₂ := h₁₂.isLocalDiffeomorphAt_collapse _ hz'
    have hd₂₁ := h₂₁.isLocalDiffeomorphAt_collapse _ hz
    have hd : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ K (c₂₁ z) :=
      Manifold.isLocalDiffeomorphAt_of_comp_right hd₂₁
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hd₁₂.comp (𝓡 2) A.carrier hd₁) hev)
    refine ⟨hd, (h₂₁.preservesAt_collapse z hz).of_comp_right
      ((((h₁.preservesAt_collapse _ hz₁).comp (h₁₂.preservesAt_collapse z hz')
        (hd₁.mdifferentiableAt (by simp)) (hd₁₂.mdifferentiableAt (by simp)))).congr_of_eventuallyEq
          hev) (hd.mdifferentiableAt (by simp)) (hd₂₁.mdifferentiableAt (by simp))⟩
  have hballD : ∀ b, ∀ x ∈ ball (0 : E₂) δ₀, l b x ∉ c₂₁ '' D := by
    rintro b x hx ⟨w, hw, he⟩
    by_cases hx0 : x = 0
    · exact h₂₁.bijOn_collapse.mapsTo (fun h => hCD h hw) (by rw [he, hx0]; cases b <;> simp)
    · obtain ⟨z, hzC, hzD, he', -⟩ := hcentre b x hx hx0
      exact hzD (h₂₁.bijOn_collapse.injOn (fun h => hCD h hw) hzC (he.trans he') ▸ hw)
  have hldC : ∀ b, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ K (l b 0) := fun b =>
    Manifold.isLocalDiffeomorphAt_of_comp_right (h₂₁.isLocalDiffeomorphAt_disc b 0 h0)
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (h₁.isLocalDiffeomorphAt_disc b 0 h0)
        (hKl b).symm)
  have hld : ∀ y ∉ c₂₁ '' D, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ K y := fun y hy => by
    rcases hmem y hy with ⟨b, rfl⟩ | ⟨z, hz, hz', rfl⟩
    exacts [hldC b, (hofW z hz hz').1]
  have hor : ∀ y ∉ c₂₁ '' D, M₂.orientation.PreservesAt A.orientation K y := fun y hy => by
    rcases hmem y hy with ⟨b, rfl⟩ | ⟨z, hz, hz', rfl⟩
    · have hx₀ : polar (δ₀ / 2) 0 ∈ ball (0 : E₂) δ₀ := by
        rw [mem_ball_zero_iff, norm_polar (half_pos hδ₀).le]
        exact half_lt_self hδ₀
      have hx₀0 : polar (δ₀ / 2) 0 ≠ 0 := norm_pos_iff.1 (by
        rw [norm_polar (half_pos hδ₀).le]; exact half_pos hδ₀)
      obtain ⟨z, hz, hz', he, -⟩ := hcentre b _ hx₀ hx₀0
      refine Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
        (by simp : (1 : WithTop ℕ∞) ≤ ∞) ((convex_ball (0 : E₂) δ₀).isPreconnected.image (l b)
          fun x hx => (h₂₁.isLocalDiffeomorphAt_disc b x
            (hδR hx)).contMDiffAt.continuousAt.continuousWithinAt)
        (by rintro _ ⟨x, hx, rfl⟩; exact hld _ (hballD b x hx))
        (mem_image_of_mem _ hx₀) (by rw [he]; exact (hofW z hz hz').2)
        (mem_image_of_mem _ (mem_ball_self hδ₀))
    · exact (hofW z hz hz').2
  have hcirc : (c₂₁ ∘ ψ) '' sphere 0 1 = c₂₁ '' D := image_comp c₂₁ ψ _
  have hcne : ∀ b b', i b 0 ≠ c₁ (k b' 0) := fun b b' h => by
    refine h₁.bijOn_collapse.mapsTo (hC₁ ▸ hkC b' 0 h0) ?_
    rw [← h]
    cases b <;> simp
  refine ⟨K, min ε₁ (Real.log R), ⟨h₁₂.radius_pos, lt_min h₁₂.width_pos hlog, fun b x hx => ?_,
    ?_, ?_, fun y hy => ?_, ?_, fun y hy => hld y (hcirc ▸ hy), fun y hy => hor y (hcirc ▸ hy),
    fun r θ hr hr' => ?_, fun r θ hr' hr => ?_⟩, hKW, fun b => ⟨hKl0 b, hKl b⟩⟩
  · exact (h₁₂.isLocalDiffeomorphAt_disc b x hx).comp (𝓡 2) A.carrier
      (h₁.isLocalDiffeomorphAt_collapse _ (hC₁ ▸ hkC b x hx))
  · intro z hz z' hz' h
    exact h₁₂.injOn_disc hz hz'
      (h₁.bijOn_collapse.injOn (hC₁ ▸ hkC _ _ hz.2) (hC₁ ▸ hkC _ _ hz'.2) h)
  · obtain ⟨w, hw⟩ := h₁₂.preservesAt_disc
    refine ⟨w, fun x hx => ⟨?_, ?_⟩⟩
    · exact (h₁.preservesAt_collapse _ (hC₁ ▸ hkC true x hx)).comp (hw x hx).1
        ((h₁.isLocalDiffeomorphAt_collapse _ (hC₁ ▸ hkC true x hx)).mdifferentiableAt (by simp))
        ((h₁₂.isLocalDiffeomorphAt_disc true x hx).mdifferentiableAt (by simp))
    · exact (Orientation.preservesAt_neg_neg_iff.2
        (h₁.preservesAt_collapse _ (hC₁ ▸ hkC false x hx))).comp (hw x hx).2
        ((h₁.isLocalDiffeomorphAt_collapse _ (hC₁ ▸ hkC false x hx)).mdifferentiableAt (by simp))
        ((h₁₂.isLocalDiffeomorphAt_disc false x hx).mdifferentiableAt (by simp))
  · rw [hcirc] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [hK fun h => hCD h hz, if_pos hz]
    rfl
  · rw [hcirc]
    refine ⟨fun y hy => ?_, fun y hy y' hy' he => ?_, fun x hx => ?_⟩
    · rcases hmem y hy with ⟨b, rfl⟩ | ⟨z, hz, hz', rfl⟩
      · rw [hKl0]
        rintro (h | h) <;> exact hcne b _ h
      · rw [hKW z hz hz']
        rintro (h | h) <;>
        · have := h₁.bijOn_collapse.injOn (hC₁ ▸ hW hz hz') (hC₁ ▸ hkC _ 0 h0) h
          exact h₁₂.bijOn_collapse.mapsTo hz' (by simp [this])
    · rcases hmem y hy with ⟨b, rfl⟩ | ⟨z, hz, hz', rfl⟩ <;>
        rcases hmem y' hy' with ⟨b', rfl⟩ | ⟨w, hw, hw', rfl⟩
      · rw [hKl0, hKl0] at he
        cases b <;> cases b' <;> first
          | rfl
          | exact absurd he h₁.centre_ne
          | exact absurd he.symm h₁.centre_ne
      · rw [hKl0, hKW w hw hw'] at he
        exact absurd (he ▸ h₁.bijOn_collapse.mapsTo (hC₁ ▸ hW hw hw'))
          (by cases b <;> simp)
      · rw [hKl0, hKW z hz hz'] at he
        exact absurd (he.symm ▸ h₁.bijOn_collapse.mapsTo (hC₁ ▸ hW hz hz'))
          (by cases b' <;> simp)
      · rw [hKW z hz hz', hKW w hw hw'] at he
        rw [h₁₂.bijOn_collapse.injOn hz' hw'
          (h₁.bijOn_collapse.injOn (hC₁ ▸ hW hz hz') (hC₁ ▸ hW hw hw') he)]
    · by_cases hc : ∃ b, x = i b 0
      · obtain ⟨b, rfl⟩ := hc
        exact ⟨l b 0, hballD b 0 (mem_ball_self hδ₀), hKl0 b⟩
      · simp only [Bool.exists_bool, not_or] at hc
        obtain ⟨u, hu, rfl⟩ := h₁.bijOn_collapse.surjOn
          (show x ∈ ({i true 0, i false 0} : Set A.carrier)ᶜ by simp [hc.1, hc.2])
        obtain ⟨z, hz, rfl⟩ := h₁₂.bijOn_collapse.surjOn
          (show u ∈ ({k true 0, k false 0} : Set M₁.carrier)ᶜ from fun h => hx (by
            rcases h with rfl | h
            · exact Or.inl rfl
            · exact Or.inr (mem_singleton_iff.2 (congrArg c₁ (mem_singleton_iff.1 h)))))
        have hzC : z ∉ C := fun h => hu (hC₁ ▸ mem_image_of_mem c₁₂ h)
        refine ⟨c₂₁ z, fun ⟨w, hw, he⟩ => hz ?_, hKW z hzC hz⟩
        rwa [h₂₁.bijOn_collapse.injOn (fun h => hCD h hw) hzC he] at hw
  · have hψz : ψ (polar (Real.exp r) θ) ∉ C ∧ ψ (polar (Real.exp r) θ) ∉ D := by
      have hm := polar_exp_mem_shell hR
        (abs_lt.2 ⟨by linarith, hr'.trans_le (min_le_right _ _)⟩) θ
      refine ⟨fun h => disjoint_left.1 hdisj (image_mono (sphere_subset_shell hR) h)
        ⟨_, hm, rfl⟩, fun ⟨x, hx, he⟩ => hr.ne' ?_⟩
      rw [hψi (sphere_subset_shell hR hx) hm he, mem_sphere_zero_iff_norm,
        norm_polar (Real.exp_pos r).le, Real.exp_eq_one_iff] at hx
      exact hx
    rw [comp_apply, hKW _ hψz.1 hψz.2, h₁₂.collapse_outer r θ hr
      (hr'.trans_le (min_le_left _ _))]
    rfl
  · have h1 : -r < Real.log R := lt_of_lt_of_le (by linarith) (min_le_right ε₁ _)
    have hψz : ψ (polar (Real.exp r) θ) ∉ C ∧ ψ (polar (Real.exp r) θ) ∉ D := by
      have hm := polar_exp_mem_shell hR (abs_lt.2 ⟨by linarith, by linarith⟩) θ
      refine ⟨fun h => disjoint_left.1 hdisj (image_mono (sphere_subset_shell hR) h)
        ⟨_, hm, rfl⟩, fun ⟨x, hx, he⟩ => hr.ne ?_⟩
      rw [hψi (sphere_subset_shell hR hx) hm he, mem_sphere_zero_iff_norm,
        norm_polar (Real.exp_pos r).le, Real.exp_eq_one_iff] at hx
      exact hx
    rw [comp_apply, hKW _ hψz.1 hψz.2, h₁₂.collapse_inner r θ
      (lt_of_le_of_lt (neg_le_neg (min_le_left ε₁ _)) hr') hr]
    rfl

end FarTopology.ConformalBlocks.CurveGlueing

end
