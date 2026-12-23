/-
The angle deficit at a vertex of a tiling of the frontier of a polyhedron.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.AngleSum
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.DeficitKlein
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Tiling

/-!
# The deficit at a vertex of a tiling

The triangles of a cone tiling lie in the faces `⟪a, ·⟫ = 1` of the body cut out by covectors
`a ∈ A`. At a vertex the sectors of the triangles there cover the frontier of the cone of the
tight covectors, so the deficit of their angles is at most the normal volume.

## Main results

* `LowDimensionalTopology.Polyhedron.IsConeTiling.finite_star`: finitely many triangles at a vertex.
* `LowDimensionalTopology.Polyhedron.IsConeTiling.exists_sector`: their sectors cover the cone's frontier.
* `LowDimensionalTopology.Polyhedron.two_pi_sub_sum_cornerAngle_le`: the deficit bound.
-/

open Real Set Topology InnerProductGeometry
open scoped RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology.Polyhedron

variable {α : Type*} {u : α → E3} {Ω : Set E3} {T : Set (Finset α)}

namespace IsConeTiling

/-- Only finitely many triangles have a given vertex. -/
theorem finite_star (h : IsConeTiling u Ω T) (x : α) : {t ∈ T | x ∈ t}.Finite := by
  rcases {t ∈ T | x ∈ t}.eq_empty_or_nonempty with he | ⟨t, ht, hx⟩
  · rw [he]; exact finite_empty
  obtain ⟨U, hU, hfin, -⟩ := h.exists_nhds_coneHull
    (h.mem_of_mem_coneHull ht (vec_mem_coneHull u hx) (h.vec_ne_zero ht hx))
  exact hfin.subset fun t' ht' => ⟨ht'.1, u x, vec_mem_coneHull u ht'.2, mem_of_mem_nhds hU⟩

/-- **The star of a vertex covers the frontier of the cone of the tight covectors.** -/
theorem exists_sector [DecidableEq α] (h : IsConeTiling u Ω T) {A : Set E3}
    (hle : ∀ t ∈ T, ∀ b ∈ t, ∀ a ∈ A, ⟪a, u b⟫ ≤ 1)
    (hface : ∀ t ∈ T, ∃ a ∈ A, ∀ b ∈ t, ⟪a, u b⟫ = 1) {x : α} {t₀ : Finset α} (ht₀ : t₀ ∈ T)
    (hx : x ∈ t₀) {y : E3} (hy : ∀ a ∈ A, ⟪a, u x⟫ = 1 → ⟪a, y⟫ ≤ 0)
    (hy₀ : ∃ a ∈ A, ⟪a, u x⟫ = 1 ∧ ⟪a, y⟫ = 0) :
    ∃ t ∈ T, x ∈ t ∧ ∃ w : α → ℝ, (∀ b ∈ t.erase x, 0 ≤ w b) ∧
      y = ∑ b ∈ t.erase x, w b • (u b - u x) := by
  have hX := h.mem_of_mem_coneHull ht₀ (vec_mem_coneHull u hx) (h.vec_ne_zero ht₀ hx)
  obtain ⟨U, hU, -, hUx⟩ := h.exists_nhds_coneHull hX
  obtain ⟨ε, hε, hεU, hεΩ⟩ : ∃ ε > (0 : ℝ), u x + ε • y ∈ U ∧ u x + ε • y ∈ Ω := by
    have hlim : Filter.Tendsto (fun ε : ℝ => u x + ε • y) (𝓝[>] 0) (𝓝 (u x)) :=
      Filter.Tendsto.mono_left (Continuous.tendsto' (by fun_prop) 0 _ (by simp))
        nhdsWithin_le_nhds
    have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    obtain ⟨ε, hε, h1, h2⟩ := (hpos.and ((hlim.eventually_mem hU).and
      (hlim.eventually_mem (h.isOpen.mem_nhds hX)))).exists
    exact ⟨ε, hε, h1, h2⟩
  obtain ⟨t, ht, hmem⟩ := h.exists_mem_coneHull _ hεΩ
  obtain ⟨w₁, hw₁, he₁⟩ := hUx t ht ⟨_, hmem, hεU⟩
  obtain ⟨w, hw, he⟩ := hmem
  have hxt : x ∈ t := (h.coord_eq t₀ ht₀ t ht (fun b => if b = x then 1 else 0) w₁
    (fun b _ => ite_nonneg zero_le_one le_rfl) hw₁
    (by rw [← he₁, Finset.sum_eq_single_of_mem x hx fun b _ hb => by simp [hb]]; simp)
    x hx (by simp)).1
  obtain ⟨a, haA, hat⟩ := hface t ht
  obtain ⟨a₀, ha₀A, ha₀x, ha₀y⟩ := hy₀
  have hsum : ∀ b : E3, ⟪b, u x + ε • y⟫ = ∑ c ∈ t, w c * ⟪b, u c⟫ := fun b => by
    rw [he, inner_sum]
    simp [real_inner_smul_right]
  have h1 : ∑ c ∈ t, w c = 1 := by
    refine le_antisymm ?_ ?_
    · have h2 := hsum a
      rw [inner_add_right, real_inner_smul_right, hat x hxt,
        Finset.sum_congr rfl fun c hc => by rw [hat c hc, mul_one]] at h2
      nlinarith [hy a haA (hat x hxt)]
    · have h2 := hsum a₀
      rw [inner_add_right, real_inner_smul_right, ha₀x, ha₀y, mul_zero, add_zero] at h2
      calc (1 : ℝ) = ∑ c ∈ t, w c * ⟪a₀, u c⟫ := h2
        _ ≤ ∑ c ∈ t, w c := Finset.sum_le_sum fun c hc =>
          mul_le_of_le_one_right (hw c hc) (hle t ht c hc a₀ ha₀A)
  refine ⟨t, ht, hxt, fun b => w b / ε, fun b hb =>
    div_nonneg (hw b (Finset.mem_of_mem_erase hb)) hε.le, ?_⟩
  refine smul_right_injective _ hε.ne' ?_
  simp only [Finset.smul_sum, smul_smul, mul_div_cancel₀ _ hε.ne']
  rw [Finset.sum_erase t (by simp : w x • (u x - u x) = 0)]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1, one_smul, ← he,
    add_sub_cancel_left]

end IsConeTiling

/-- **The deficit at a vertex.** It is at most `4π` times the normal volume of a body on the inner
side of the tight covectors, over the volume of the ball. -/
theorem two_pi_sub_sum_cornerAngle_le [DecidableEq α] {v : α → Hyperbolic.UpperHalfSpace}
    (h : IsConeTiling (fun b => klein (v b)) Ω T) {A P : Set E3}
    (hle : ∀ t ∈ T, ∀ b ∈ t, ∀ a ∈ A, ⟪a, klein (v b)⟫ ≤ 1)
    (hface : ∀ t ∈ T, ∃ a ∈ A, ∀ b ∈ t, ⟪a, klein (v b)⟫ = 1)
    (hP : ∀ y ∈ P, ∀ a ∈ A, ⟪a, y⟫ ≤ 1) {x : α} {t₀ : Finset α} (ht₀ : t₀ ∈ T) (hx : x ∈ t₀)
    (htight : {a ∈ A | ⟪a, klein (v x)⟫ = 1}.Finite)
    {S : Finset (Finset α)} (hS : ∀ t, t ∈ S ↔ t ∈ T ∧ x ∈ t) :
    2 * π - ∑ t ∈ S, cornerAngle v x t ≤
      4 * π * Lerf.normalVolume P (klein (v x)) / ballVolume := by
  -- the tight covectors are negative on the vector towards the centre
  have htwo : ∀ t ∈ S, ∃ b c, b ≠ c ∧ t.erase x = {b, c} := fun t ht =>
    Finset.card_eq_two.1 (by rw [Finset.card_erase_of_mem ((hS t).1 ht).2,
      h.card_eq t ((hS t).1 ht).1])
  have : Nonempty α := ⟨x⟩
  choose! b c hbc he using htwo
  have hmem : ∀ t ∈ S, (b t ≠ x ∧ b t ∈ t) ∧ (c t ≠ x ∧ c t ∈ t) := fun t ht => by
    constructor <;> rw [← Finset.mem_erase, he t ht] <;> simp
  have hne : ∀ t ∈ S, ∀ d ∈ t, d ≠ x → klein (v d) - klein (v x) ≠ 0 := fun t ht d hd hdx h0 => by
    refine hdx ?_
    by_contra hdx'
    have hli := h.linearIndepOn t ((hS t).1 ht).1
    exact hdx' (hli.injOn (by simpa using hd) (by simpa using ((hS t).1 ht).2) (sub_eq_zero.1 h0))
  have hsum : ∑ t ∈ S, cornerAngle v x t = ∑ t ∈ S,
      angle (Lerf.tangentMap (klein (v x)) (klein (v (b t)) - klein (v x)))
        (Lerf.tangentMap (klein (v x)) (klein (v (c t)) - klein (v x))) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have e : ({x, b t, c t} : Finset α) = t := by
      rw [← he t ht, Finset.insert_erase ((hS t).1 ht).2]
    conv_lhs => rw [← e]
    rw [cornerAngle_triple v (hmem t ht).1.1.symm (hmem t ht).2.1.symm (hbc t ht),
      Lerf.angle_tangentMap_klein]
  have hs : htight.toFinset.Nonempty := by
    obtain ⟨a, ha, hat⟩ := hface t₀ ht₀
    exact ⟨a, htight.mem_toFinset.2 ⟨ha, hat x hx⟩⟩
  rw [hsum]
  refine Lerf.two_pi_sub_sum_angle_le_normalVolume (norm_klein_lt_one _) hs (w := -klein (v x))
    (fun a ha => by rw [inner_neg_right, (htight.mem_toFinset.1 ha).2]; norm_num)
    (fun y hy a ha => ?_) S _ _ (fun t ht => hne t ht _ (hmem t ht).1.2 (hmem t ht).1.1)
    (fun t ht => hne t ht _ (hmem t ht).2.2 (hmem t ht).2.1) fun y _ hyle hy0 => ?_
  · rw [inner_sub_right, (htight.mem_toFinset.1 ha).2, sub_nonpos]
    exact hP y hy a (htight.mem_toFinset.1 ha).1
  obtain ⟨a₀, ha₀, ha₀y⟩ := hy0
  obtain ⟨t, ht, hxt, β, hβ, hy⟩ := h.exists_sector hle hface ht₀ hx
    (fun a ha hax => hyle a (htight.mem_toFinset.2 ⟨ha, hax⟩))
    ⟨a₀, (htight.mem_toFinset.1 ha₀).1, (htight.mem_toFinset.1 ha₀).2, ha₀y⟩
  have htS : t ∈ S := (hS t).2 ⟨ht, hxt⟩
  rw [he t htS] at hy hβ
  rw [Finset.sum_pair (hbc t htS)] at hy
  exact ⟨t, htS, β (b t), β (c t), hβ _ (by simp), hβ _ (by simp), hy⟩

end LowDimensionalTopology.Polyhedron
