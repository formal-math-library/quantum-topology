/-
The direction of curves that cross the equator like a plat.
-/
import Canon.Lemmas.TwoBridgeCover.CrossingSense
import Canon.Lemmas.Topology.CircleDegree

/-!
# The direction of curves that cross the equator like a plat

A curve that follows a closed curve through a continuous parameter and repeats its points only
after multiples of `π` runs through that parameter monotonically.  If the closed curve crosses
the equator like a plat and the first curve runs into the upper half at a crossing, the first
coordinate of the crossing tells whether the parameter grows or falls.  A continuous map of the
circle between two such curves then has a degree of known sign.

## Main results

* `Knot.TwoBridgeCover.exists_continuous_param`: the parameter.
* `Knot.TwoBridgeCover.strictMono_mul_of_crossesLikePlat`: its direction.
* `Knot.TwoBridgeCover.mul_degree_pos_of_strictMono`: the sign of the degree.
-/

open Metric Set Filter
open scoped Topology

noncomputable section

namespace Knot.TwoBridgeCover

/-- A continuous function of the line that is injective on all intervals of length less than `δ`
is injective. -/
theorem injective_of_injOn_short {A : ℝ → ℝ} (hA : Continuous A) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x y, x < y → y - x < δ → A x ≠ A y) : Function.Injective A := by
  suffices h' : ∀ x y, x < y → A x ≠ A y by
    intro x y e
    rcases lt_trichotomy x y with hl | hl | hl
    · exact absurd e (h' x y hl)
    · exact hl
    · exact absurd e.symm (h' y x hl)
  intro x y hxy e
  obtain ⟨c, ⟨hxc, hcy⟩, hc⟩ := exists_Ioo_extr_on_Icc hxy hA.continuousOn e
  set r := min (δ / 3) (min (c - x) (y - c)) with hr
  have hr0 : 0 < r := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hrδ : r ≤ δ / 3 := min_le_left _ _
  have hrx : r ≤ c - x := (min_le_right _ _).trans (min_le_left _ _)
  have hry : r ≤ y - c := (min_le_right _ _).trans (min_le_right _ _)
  have hinj : InjOn A (Icc (c - r) (c + r)) := fun a ha b hb hab => by
    rcases lt_trichotomy a b with hl | hl | hl
    · exact absurd hab (h a b hl (by linarith [ha.1, hb.2]))
    · exact hl
    · exact absurd hab.symm (h b a hl (by linarith [hb.1, ha.2]))
  have hm := hA.continuousOn.strictMonoOn_of_injOn_Icc' (by linarith) hinj
  have ha : c - r ∈ Icc (c - r) (c + r) := ⟨le_rfl, by linarith⟩
  have hb : c + r ∈ Icc (c - r) (c + r) := ⟨by linarith, le_rfl⟩
  have hcm : c ∈ Icc (c - r) (c + r) := ⟨by linarith, by linarith⟩
  have hax : c - r ∈ Icc x y := ⟨by linarith, by linarith⟩
  have hbx : c + r ∈ Icc x y := ⟨by linarith, by linarith⟩
  rcases hm with hm | hm
  · have h1 := hm hcm hb (by linarith : c < c + r)
    have h2 := hm ha hcm (by linarith : c - r < c)
    rcases hc with hc | hc
    · have : A c ≤ A (c - r) := hc hax
      linarith
    · have : A (c + r) ≤ A c := hc hbx
      linarith
  · have h1 := hm hcm hb (by linarith : c < c + r)
    have h2 := hm ha hcm (by linarith : c - r < c)
    rcases hc with hc | hc
    · have : A c ≤ A (c + r) := hc hbx
      linarith
    · have : A (c - r) ≤ A c := hc hax
      linarith

/-- A curve that stays on the image of a closed curve without double points follows it through a
continuous parameter. -/
theorem exists_continuous_param {X : Type*} [TopologicalSpace X] [T2Space X] {a b : ℝ → X}
    (ha : Continuous a) (hb : Continuous b) (hbp : Function.Periodic b (2 * Real.pi))
    (hbi : ∀ s t, b s = b t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) (hr : range a ⊆ range b) :
    ∃ A : ℝ → ℝ, Continuous A ∧ ∀ t, a t = b (A t) := by
  obtain ⟨c, hc⟩ := Circle.exists_continuousMap_comp_exp hb hbp
  have hci : Function.Injective c := by
    intro z w hzw
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    rw [hc, hc] at hzw
    obtain ⟨k, hk⟩ := hbi s t hzw
    exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩
  have hsec : ∀ t, ∃ z, c z = a t := fun t => by
    obtain ⟨s, hs⟩ := hr (mem_range_self t)
    exact ⟨Circle.exp s, (hc s).trans hs⟩
  choose u hu using hsec
  have hcont : Continuous u := by
    rw [(c.continuous.isClosedEmbedding hci).isInducing.continuous_iff,
      show (c : Circle → X) ∘ u = a from funext hu]
    exact ha
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (u 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨u, hcont⟩ : C(ℝ, Circle)) (0 : ℝ) e₀ he₀
  exact ⟨F, F.continuous, fun t => by
    rw [← hu t, ← hc (F t)]; exact congrArg c (congrFun hF t).symm⟩

variable {n : ℕ}

/-- A parameter along a curve that crosses like a plat runs in the sense that the first
coordinate gives at a crossing into the upper half. -/
theorem strictMono_mul_of_crossesLikePlat
    {γ : Fin n → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hγ : CrossesLikePlat γ) {i : Fin n}
    {A : ℝ → ℝ} (hA : Continuous A) {δ : ℝ} (hδ : 0 < δ)
    (hi : ∀ x y, x < y → y - x < δ → A x ≠ A y) {t₀ σ : ℝ} (h0 : (γ i (A t₀)).1 2 = 0)
    (hσ : 0 < σ * (γ i (A t₀)).1 0) (hup : ∀ᶠ t in 𝓝[>] t₀, 0 ≤ (γ i (A t)).1 2) :
    StrictMono fun t => σ * A t := by
  obtain ⟨hr, hl⟩ := hγ i (A t₀) h0
  have hA0 : Tendsto A (𝓝[>] t₀) (𝓝 (A t₀)) := (hA.tendsto t₀).mono_left nhdsWithin_le_nhds
  rcases hA.strictMono_of_inj (injective_of_injOn_short hA hδ hi) with hm | hm
  · have hT : Tendsto A (𝓝[>] t₀) (𝓝[>] A t₀) := tendsto_nhdsWithin_iff.2
      ⟨hA0, eventually_nhdsWithin_of_forall fun s hs => hm hs⟩
    obtain ⟨s, hs, hu⟩ := ((hT.eventually hr).and hup).exists
    have : 0 < (γ i (A t₀)).1 0 := by nlinarith
    have : 0 < σ := pos_of_mul_pos_left hσ this.le
    exact fun x y hxy => mul_lt_mul_of_pos_left (hm hxy) this
  · have hT : Tendsto A (𝓝[>] t₀) (𝓝[<] A t₀) := tendsto_nhdsWithin_iff.2
      ⟨hA0, eventually_nhdsWithin_of_forall fun s hs => hm hs⟩
    obtain ⟨s, hs, hu⟩ := ((hT.eventually hl).and hup).exists
    have : (γ i (A t₀)).1 0 < 0 := by nlinarith
    have : σ < 0 := neg_of_mul_pos_left hσ this.le
    exact fun x y hxy => mul_lt_mul_of_neg_left (hm hxy) this

/-- If the parameters `A`, `A'` of two curves run in the senses `σ`, `σ'` and an increasing change
`θ` of parameter carries the one curve onto the other through a lift `B` of a map `f` of the
circle, then the degree of `f` has the sign of `σ σ'`. -/
theorem mul_degree_pos_of_strictMono {σ σ' : ℝ} {A A' θ B : ℝ → ℝ}
    (hA : StrictMono fun t => σ * A t) (hA' : StrictMono fun t => σ' * A' t) (hθ : StrictMono θ)
    (hθc : Continuous θ) (hAc : Continuous A) (hA'c : Continuous A') (hB : Continuous B)
    {f : C(Circle, Circle)} (hf : ∀ t, Circle.exp (B t) = f (Circle.exp t))
    (h : ∀ t, Circle.exp (θ (A t)) = Circle.exp (A' (B t))) :
    0 < σ * σ' * (Circle.degree f : ℝ) := by
  obtain ⟨k, hk⟩ := Circle.exists_int_of_exp_eq (F := fun t => θ (A t)) (G := fun t => A' (B t))
    (hθc.comp hAc) (hA'c.comp hB) h
  have h2 : (0 : ℝ) < 2 * Real.pi := by positivity
  have hd := Circle.lift_add_two_pi hB hf 0
  rw [zero_add] at hd
  set d : ℝ := (Circle.degree f : ℝ)
  -- `A'` runs from `B 0` to `B (2π)` in the sense in which `A` runs from `0` to `2π`
  have hσA : σ * A 0 < σ * A (2 * Real.pi) := hA h2
  have hk0 := hk 0
  have hk2 := hk (2 * Real.pi)
  have hA'd : 0 < σ * (A' (B (2 * Real.pi)) - A' (B 0)) := by
    rw [show A' (B (2 * Real.pi)) - A' (B 0) = θ (A (2 * Real.pi)) - θ (A 0) by
      linarith]
    rcases lt_trichotomy σ 0 with hs | hs | hs
    · exact mul_pos_of_neg_of_neg hs (sub_neg.2 (hθ (by nlinarith)))
    · simp [hs] at hσA
    · exact mul_pos hs (sub_pos.2 (hθ (by nlinarith)))
  rcases lt_trichotomy d 0 with hd0 | hd0 | hd0
  · have hlt : σ' * A' (B (2 * Real.pi)) < σ' * A' (B 0) := hA' (by rw [hd]; nlinarith)
    have : σ * σ' < 0 := by
      rcases lt_trichotomy σ' 0 with hs | hs | hs
      · have : 0 < A' (B (2 * Real.pi)) - A' (B 0) := by nlinarith
        have : 0 < σ := by nlinarith
        exact mul_neg_of_pos_of_neg this hs
      · simp [hs] at hlt
      · have : A' (B (2 * Real.pi)) - A' (B 0) < 0 := by nlinarith
        have : σ < 0 := by nlinarith
        exact mul_neg_of_neg_of_pos this hs
    exact mul_pos_of_neg_of_neg this hd0
  · rw [hd, hd0] at hA'd
    simp at hA'd
  · have hlt : σ' * A' (B 0) < σ' * A' (B (2 * Real.pi)) := hA' (by rw [hd]; nlinarith)
    have : 0 < σ * σ' := by
      rcases lt_trichotomy σ' 0 with hs | hs | hs
      · have : A' (B (2 * Real.pi)) - A' (B 0) < 0 := by nlinarith
        have : σ < 0 := by nlinarith
        exact mul_pos_of_neg_of_neg this hs
      · simp [hs] at hlt
      · have : 0 < A' (B (2 * Real.pi)) - A' (B 0) := by nlinarith
        have : 0 < σ := by nlinarith
        exact mul_pos this hs
    exact mul_pos this hd0

end Knot.TwoBridgeCover
