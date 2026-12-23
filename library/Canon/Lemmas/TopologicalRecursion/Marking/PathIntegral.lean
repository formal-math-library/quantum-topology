/-
Integrals of holomorphic forms along continuous paths.
-/
import Canon.Lemmas.ComplementaryLemmas.PathIntegral
import Canon.Lemmas.FurtherTheory.RiemannRelations.Winding

/-!
# The integral of a holomorphic form along a continuous path

A holomorphic form on a Riemann surface has a primitive along every continuous path: next to each
parameter there is one, and two of them differ by a constant.  The change of a primitive is the
integral of the form along the path.

## Main results

* `TopologicalRecursion.exists_isPrimitiveAlong`: the primitive along a path.
* `TopologicalRecursion.exists_isPathIntegral`: the integral is a path integral.
-/

open Filter Set Topology FurtherTheory.RiemannRelations RiemannSurface

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {θ : atlas ℂ X → ℂ → ℂ}

omit [RiemannSurface X] in
/-- A point has a neighbourhood in a chart on which a holomorphic form has a primitive. -/
private theorem exists_primitive_nhds (hθ : θ ∈ holomorphicOneForms X) (x : X) :
    ∃ e : atlas ℂ X, ∃ G : ℂ → ℂ, ∃ U ∈ 𝓝 x, ∀ y ∈ U, y ∈ e.1.source ∧
      ∀ᶠ z in 𝓝 (e.1 y), HasDerivAt G (θ e z) z := by
  let e : atlas ℂ X := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
  have hx : x ∈ e.1.source := mem_chart_source ℂ x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.1.open_target _ (e.1.map_source hx)
  obtain ⟨G, hG⟩ := ((hθ e e).1.mono hball).isExactOn_ball
  exact ⟨e, G, e.1.source ∩ e.1 ⁻¹' Metric.ball (e.1 x) r,
    inter_mem (e.1.open_source.mem_nhds hx)
      ((e.1.continuousAt hx).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)),
    fun y hy => ⟨hy.1, (Metric.isOpen_ball.eventually_mem hy.2).mono hG⟩⟩

/-- A holomorphic form has a primitive along every path. -/
theorem exists_isPrimitiveAlong (hθ : θ ∈ holomorphicOneForms X) {x y : X} (γ : Path x y) :
    ∃ Φ : ℝ → ℂ, IsPrimitiveAlong θ γ.extend Φ := by
  set c := γ.extend
  let P (Φ : ℝ → ℂ) (t : ℝ) : Prop := ∃ e : atlas ℂ X, c t ∈ e.1.source ∧ ∃ G : ℂ → ℂ,
    (∀ᶠ z in 𝓝 (e.1 (c t)), HasDerivAt G (θ e z) z) ∧ ∀ᶠ s in 𝓝 t, Φ s = G (e.1 (c s))
  -- the times up to which there is a primitive
  let S : Set ℝ := {T | ∃ Φ : ℝ → ℂ, ∀ t ∈ Icc 0 T, P Φ t}
  have hS (T₀ : ℝ) : ∃ δ > 0, ∀ T ∈ Metric.ball T₀ δ, ∀ T' ∈ Metric.ball T₀ δ,
      T ∈ S → T' ∈ S := by
    obtain ⟨e, G, U, hU, hG⟩ := exists_primitive_nhds hθ (c T₀)
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 (c.continuous.continuousAt.preimage_mem_nhds hU)
    refine ⟨δ, hδ, fun T hT T' hT' ⟨Φ, hΦ⟩ => ?_⟩
    rcases le_or_gt T' T with hle | hlt
    · exact ⟨Φ, fun t ht => hΦ t ⟨ht.1, ht.2.trans hle⟩⟩
    let k := Φ T - G (e.1 (c T))
    let Ψ : ℝ → ℂ := fun t => if t ≤ T then Φ t else G (e.1 (c t)) + k
    refine ⟨Ψ, fun t ht => ?_⟩
    rcases lt_or_ge t T with h | h
    · obtain ⟨e, he, G, hG, hΦG⟩ := hΦ t ⟨ht.1, h.le⟩
      refine ⟨e, he, G, hG, ?_⟩
      filter_upwards [hΦG, gt_mem_nhds h] with s h1 hs using (if_pos hs.le).trans h1
    · obtain ⟨h1, h2⟩ := hG (c t) (hb (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at *
        constructor <;> linarith [ht.2]))
      refine ⟨e, h1, fun z => G z + k, h2.mono fun z hz => hz.add_const k, ?_⟩
      rcases h.eq_or_lt with rfl | h
      · obtain ⟨e', he', H, hH, hΦH⟩ := hΦ T ⟨ht.1, le_rfl⟩
        filter_upwards [hΦH, c.continuous.continuousAt.eventually
          (eventually_sub_eq_sub hθ he' h1 hH h2)] with s hs hs'
        refine ite_eq_right_iff.2 fun _ => ?_
        linear_combination hs + hs' - hΦH.self_of_nhds
      · filter_upwards [lt_mem_nhds h] with s hs using if_neg hs.not_ge
  have hS1 : S = univ := by
    refine IsClopen.eq_univ
      ⟨⟨isOpen_iff_mem_nhds.2 fun T hT => ?_⟩, isOpen_iff_mem_nhds.2 fun T hT => ?_⟩
      ⟨-1, 0, fun t ht => absurd (ht.1.trans ht.2) (by norm_num)⟩ <;>
      obtain ⟨δ, hδ, h⟩ := hS T <;>
      filter_upwards [Metric.ball_mem_nhds T hδ] with T' hT'
    · exact fun h' => hT (h T' hT' T (Metric.mem_ball_self hδ) h')
    · exact h T (Metric.mem_ball_self hδ) T' hT' hT
  obtain ⟨Φ, hΦ⟩ : (1 : ℝ) ∈ S := hS1 ▸ mem_univ _
  let p : ℝ → ℝ := fun t => projIcc 0 1 zero_le_one t
  have hp : Continuous p := continuous_subtype_val.comp continuous_projIcc
  have hcp (t : ℝ) : c (p t) = c t := γ.extend_extends' _
  refine ⟨Φ ∘ p, fun t => ?_⟩
  obtain ⟨e, he, G, hG, hΦG⟩ := hΦ (p t) (projIcc 0 1 zero_le_one t).2
  rw [hcp] at he hG
  exact ⟨e, he, G, hG, (hp.continuousAt.eventually hΦG).mono fun s hs =>
    hs.trans (congrArg (fun x => G (e.1 x)) (hcp s))⟩

/-- **The integral of a holomorphic form** along continuous paths, the change of a primitive along
the path, is a path integral. -/
theorem exists_isPathIntegral (hθ : θ ∈ holomorphicOneForms X) :
    ∃ I : ∀ x y : X, Path x y → ℂ, ComplementaryLemmas.IsPathIntegral I ∧
      ∀ (x y : X) (γ : Path x y) (Φ : ℝ → ℂ), IsPrimitiveAlong θ γ.extend Φ →
        I x y γ = Φ 1 - Φ 0 := by
  choose Φ hΦ using fun (p : Σ x y : X, Path x y) => exists_isPrimitiveAlong hθ p.2.2
  have hI {x y : X} (γ : Path x y) {Ψ : ℝ → ℂ} (hΨ : IsPrimitiveAlong θ γ.extend Ψ) :
      Φ ⟨x, y, γ⟩ 1 - Φ ⟨x, y, γ⟩ 0 = Ψ 1 - Ψ 0 :=
    (hΦ ⟨x, y, γ⟩).sub_eq_sub hΨ hθ γ.continuous_extend 0 1
  refine ⟨fun x y γ => Φ ⟨x, y, γ⟩ 1 - Φ ⟨x, y, γ⟩ 0, ⟨fun {x y z} γ δ => ?_, fun x => ?_⟩,
    fun x y γ Ψ => hI γ⟩
  · have h := hΦ ⟨x, z, γ.trans δ⟩
    set Ψ := Φ ⟨x, z, γ.trans δ⟩
    let p : ℝ → ℝ := fun s => projIcc 0 1 zero_le_one s
    have hp : Continuous p := continuous_subtype_val.comp continuous_projIcc
    have h1 := h.comp (p := fun s => p s / 2) (by fun_prop)
    have h2 := h.comp (p := fun s => (1 + p s) / 2) (by fun_prop)
    have e1 : (γ.trans δ).extend ∘ (fun s => p s / 2) = γ.extend := funext fun s => by
      refine (Path.extend_trans_of_le_half γ δ ?_).trans ?_
      · linarith [(projIcc (0 : ℝ) 1 zero_le_one s).2.2]
      · rw [mul_div_cancel₀ _ two_ne_zero]
        exact γ.extend_extends' _
    have e2 : (γ.trans δ).extend ∘ (fun s => (1 + p s) / 2) = δ.extend := funext fun s => by
      refine (Path.extend_trans_of_half_le γ δ ?_).trans ?_
      · linarith [(projIcc (0 : ℝ) 1 zero_le_one s).2.1]
      · rw [mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_left]
        exact δ.extend_extends' _
    rw [e1] at h1
    rw [e2] at h2
    rw [hI γ h1, hI δ h2]
    simp [p]
  · obtain ⟨e, G, U, hU, hG⟩ := exists_primitive_nhds hθ x
    refine ⟨U, hU, fun y => G (e.1 y), fun y z γ hγ => ?_⟩
    have := hI γ (Ψ := fun t => G (e.1 (γ.extend t))) fun t => ?_
    · simpa using this
    · obtain ⟨h1, h2⟩ := hG _ (hγ (projIcc 0 1 zero_le_one t))
      exact ⟨e, h1, G, h2, .of_forall fun _ => rfl⟩

end TopologicalRecursion
