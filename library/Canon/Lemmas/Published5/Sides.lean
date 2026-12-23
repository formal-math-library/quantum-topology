/-
The two sides of a surface in a 3-manifold.
-/
import Canon.Lemmas.Published5.HalfSpaceChart

/-!
# The two sides of a surface

Near each of its points, a properly embedded surface in a 3-manifold has two sides.  A function that
vanishes on the surface alone and changes its sign there tells the sides apart.  On a connected
surface any two such functions do so in the same way or in opposite ways.

## Main results

* `Published5.exists_side_of_chart`, `Published5.exists_side`: the two sides.
* `Published5.forall_changesSign`: a change of the sign at one point of a connected surface.
* `Published5.eventually_sign_eq_or_eq_neg`: two functions that change their signs.
-/

open Metric Set Topology TopManifold

namespace Published5

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- In a chart in which a surface is a coordinate plane, the sign of the third coordinate tells its
two sides apart.  Both sides reach each point of the surface, along the boundary if it lies
there. -/
theorem exists_side_of_chart {Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (hΦ : ∀ y ∈ Φ.source, y ∈ S ↔ (Φ y).1 2 = 0) {x : M} (hxΦ : x ∈ Φ.source) {N : Set M}
    (hN : N ∈ 𝓝 x) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ N ∩ Φ.source ∧
      (∀ s, IsPreconnected {y ∈ U | SignType.sign ((Φ y).1 2) = s}) ∧ ∀ y ∈ U ∩ S, ∀ s,
        ∃ᶠ z in 𝓝 y, SignType.sign ((Φ z).1 2) = s ∧ (y ∈ boundary 3 M → z ∈ boundary 3 M) := by
  have hx' := Φ.map_source hxΦ
  have hmem : Φ.target ∩ Φ.symm ⁻¹' N ∈ 𝓝 (Φ x) := Filter.inter_mem (Φ.open_target.mem_nhds hx')
    (Φ.symm.continuousAt hx' (by rwa [Φ.left_inv hxΦ]))
  obtain ⟨t, ht, hsub⟩ := (mem_nhds_induced Subtype.val _ _).1 hmem
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 ht
  let W : Set (EuclideanHalfSpace 3) := {v | v.1 ∈ ball (Φ x).1 r}
  have hW : W ⊆ Φ.target ∩ Φ.symm ⁻¹' N := fun v hv => hsub (hrt hv)
  have hWo : IsOpen W := isOpen_ball.preimage continuous_subtype_val
  refine ⟨Φ.source ∩ Φ ⁻¹' W, Φ.isOpen_inter_preimage hWo, ⟨hxΦ, mem_ball_self hr⟩,
    fun y hy => ⟨?_, hy.1⟩, fun s => ?_, fun y hy s => ?_⟩
  · have h1 := (hW hy.2).2
    rwa [mem_preimage, Φ.left_inv hy.1] at h1
  · have h1 : {y ∈ Φ.source ∩ Φ ⁻¹' W | SignType.sign ((Φ y).1 2) = s} =
        Φ.symm '' (W ∩ {v | SignType.sign (v.1 2) = s}) := by
      ext y
      constructor
      · rintro ⟨hy, hys⟩
        exact ⟨Φ y, ⟨hy.2, hys⟩, Φ.left_inv hy.1⟩
      · rintro ⟨v, hv, rfl⟩
        have hv' := (hW hv.1).1
        refine ⟨⟨Φ.map_target hv', ?_⟩, ?_⟩
        · rw [mem_preimage, Φ.right_inv hv']
          exact hv.1
        · rw [Φ.right_inv hv']
          exact hv.2
    have h2 : (fun v : EuclideanHalfSpace 3 => v.1) '' (W ∩ {v | SignType.sign (v.1 2) = s}) =
        ball (Φ x).1 r ∩ {v | 0 ≤ v 0} ∩ {v | SignType.sign (v 2) = s} := by
      ext v
      exact ⟨fun ⟨w, hw, hwv⟩ => hwv ▸ ⟨⟨hw.1, w.2⟩, hw.2⟩,
        fun hv => ⟨⟨v, hv.1.2⟩, ⟨hv.1.1, hv.2⟩, rfl⟩⟩
    have h3 : Convex ℝ {v : EuclideanSpace ℝ (Fin 3) | SignType.sign (v 2) = s} :=
      (ordConnected_singleton.preimage_mono SignType.sign.monotone).convex.linear_preimage
        (EuclideanSpace.proj (2 : Fin 3)).toLinearMap
    rw [h1]
    refine IsPreconnected.image ?_ _ (Φ.continuousOn_symm.mono fun v hv => (hW hv.1).1)
    refine (IsInducing.isPreconnected_image (f := fun v : EuclideanHalfSpace 3 => v.1) ⟨rfl⟩).1 ?_
    rw [h2]
    exact (((convex_ball _ _).inter
      (convex_halfSpace_ge (EuclideanSpace.proj (0 : Fin 3)).isLinear 0)).inter h3).isPreconnected
  · let v (ε : ℝ) : EuclideanHalfSpace 3 := ⟨vector ((Φ y).1 0, (Φ y).1 1, (s : ℝ) * ε), (Φ y).2⟩
    have hv0 : v 0 = Φ y := by
      refine Subtype.ext (PiLp.ext fun i => ?_)
      fin_cases i
      · rfl
      · rfl
      · exact (mul_zero _).trans ((hΦ y hy.1.1).1 hy.2).symm
    have hv : Filter.Tendsto v (𝓝[>] 0) (𝓝 (Φ y)) := by
      have h1 : Continuous v := Continuous.subtype_mk (vector.continuous.comp (by fun_prop)) _
      exact hv0 ▸ (h1.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1 := (Φ.symm.continuousAt (Φ.map_source hy.1.1)).tendsto.comp hv
    rw [Φ.left_inv hy.1.1] at h1
    refine h1.frequently (Filter.Eventually.frequently ?_)
    filter_upwards [hv.eventually (Φ.open_target.mem_nhds (Φ.map_source hy.1.1)),
      self_mem_nhdsWithin] with ε hε hε0
    rw [Function.comp_apply, mem_boundary_iff_of_mem_source Φ hy.1.1,
      mem_boundary_iff_of_mem_source Φ (Φ.map_target hε), Φ.right_inv hε]
    refine ⟨?_, id⟩
    show SignType.sign ((s : ℝ) * ε) = s
    rw [sign_mul, sign_pos (show 0 < ε from hε0), mul_one]
    cases s <;> simp

/-- Near each of its points a surface has two sides, on which a function `σ` has different signs.
Both sides reach each point of the surface, along the boundary if it lies there. -/
theorem exists_side (hS : IsProperSubmanifold 3 2 S) {x : M} (hx : x ∈ S) {N : Set M}
    (hN : N ∈ 𝓝 x) :
    ∃ (U : Set M) (σ : M → SignType), IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧ (∀ y ∈ U, y ∈ S ↔ σ y = 0) ∧
      (∀ s, IsPreconnected {y ∈ U | σ y = s}) ∧
        ∀ y ∈ U ∩ S, ∀ s, ∃ᶠ z in 𝓝 y, σ z = s ∧ (y ∈ boundary 3 M → z ∈ boundary 3 M) := by
  obtain ⟨Φ, hxΦ, hΦ⟩ := exists_chart_of_isProperSubmanifold hS hx
  obtain ⟨U, hU, hxU, hUN, h1, h2⟩ := exists_side_of_chart hΦ hxΦ hN
  exact ⟨U, fun y => SignType.sign ((Φ y).1 2), hU, hxU, fun y hy => (hUN hy).1,
    fun y hy => (hΦ y (hUN hy).2).trans sign_eq_zero_iff.symm, h1, h2⟩

/-- A continuous function without zeros on a preconnected set has one sign there. -/
theorem forall_pos_or_forall_neg {A : Set M} (hA : IsPreconnected A) {h : M → ℝ}
    (hc : ∀ y ∈ A, ContinuousAt h y) (h0 : ∀ y ∈ A, h y ≠ 0) :
    (∀ y ∈ A, 0 < h y) ∨ ∀ y ∈ A, h y < 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hne
  obtain ⟨y, hy, hy'⟩ :=
    hA.intermediate_value ha hb (fun y hy => (hc y hy).continuousWithinAt) ⟨ha', hb'⟩
  exact h0 y hy hy'

/-- On a preconnected set, a property that near each point holds everywhere or nowhere holds
everywhere or nowhere. -/
theorem forall_or_forall_not (hS : IsPreconnected S) {E : M → Prop}
    (h : ∀ x ∈ S, ∃ U, IsOpen U ∧ x ∈ U ∧ ((∀ y ∈ U ∩ S, E y) ∨ ∀ y ∈ U ∩ S, ¬ E y)) :
    (∀ x ∈ S, E x) ∨ ∀ x ∈ S, ¬ E x := by
  by_contra hne
  push Not at hne
  obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hne
  refine ha' ((hS.induction₂ (fun x y => E x ↔ E y) (fun x hx => ?_) (fun _ _ _ _ _ _ => Iff.trans)
    (fun _ _ _ _ => Iff.symm) hb ha).1 hb')
  obtain ⟨U, hU, hxU, h1⟩ := h x hx
  filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hxU), self_mem_nhdsWithin] with y hyU hy
  exact h1.elim (fun h2 => iff_of_true (h2 x ⟨hxU, hx⟩) (h2 y ⟨hyU, hy⟩))
    fun h2 => iff_of_false (h2 x ⟨hxU, hx⟩) (h2 y ⟨hyU, hy⟩)

/-- The function `h` changes its sign at the point `x`. -/
def ChangesSign (h : M → ℝ) (x : M) : Prop := ∀ s : SignType, ∃ᶠ y in 𝓝 x, SignType.sign (h y) = s

/-- Near a point of the surface, a function that vanishes on the surface alone has the signs of `σ`
or the opposite ones, or it does not change its sign. -/
theorem sign_eq_or_eq_neg_or {U : Set M} {σ : M → SignType} (hU : IsOpen U)
    (hUS : ∀ y ∈ U, y ∈ S ↔ σ y = 0) (hσ : ∀ s, IsPreconnected {y ∈ U | σ y = s}) {h : M → ℝ}
    (h0 : ∀ y, h y = 0 ↔ y ∈ S) (hc : ∀ y ∈ U, ContinuousAt h y) :
    (∀ y ∈ U, SignType.sign (h y) = σ y) ∨ (∀ y ∈ U, SignType.sign (h y) = -σ y) ∨
      ∀ y ∈ U, ¬ ChangesSign h y := by
  have hs : ∀ s, s ≠ 0 → (∀ y ∈ {y ∈ U | σ y = s}, 0 < h y) ∨ ∀ y ∈ {y ∈ U | σ y = s}, h y < 0 :=
    fun s hs => forall_pos_or_forall_neg (hσ s) (fun y hy => hc y hy.1) fun y hy h1 =>
      hs (hy.2.symm.trans ((hUS y hy.1).1 ((h0 y).1 h1)))
  have hcases : ∀ y ∈ U, σ y = 1 ∨ σ y = -1 ∨ σ y = 0 ∧ h y = 0 := fun y hy => by
    by_cases h1 : σ y = 0
    · exact Or.inr (Or.inr ⟨h1, (h0 y).2 ((hUS y hy).2 h1)⟩)
    · revert h1
      generalize σ y = s
      cases s <;> simp
  rcases hs 1 (by decide) with h1 | h1 <;> rcases hs (-1) (by decide) with h2 | h2
  · refine Or.inr (Or.inr fun y hy hch => hch (-1) ?_)
    filter_upwards [hU.mem_nhds hy] with z hz
    rcases hcases z hz with h3 | h3 | h3
    · rw [sign_pos (h1 z ⟨hz, h3⟩)]
      decide
    · rw [sign_pos (h2 z ⟨hz, h3⟩)]
      decide
    · rw [h3.2, sign_zero]
      decide
  · refine Or.inl fun y hy => ?_
    rcases hcases y hy with h3 | h3 | h3
    · rw [sign_pos (h1 y ⟨hy, h3⟩), h3]
    · rw [sign_neg (h2 y ⟨hy, h3⟩), h3]
    · rw [h3.2, sign_zero, h3.1]
  · refine Or.inr (Or.inl fun y hy => ?_)
    rcases hcases y hy with h3 | h3 | h3
    · rw [sign_neg (h1 y ⟨hy, h3⟩), h3]
    · rw [sign_pos (h2 y ⟨hy, h3⟩), h3, neg_neg]
    · rw [h3.2, sign_zero, h3.1, neg_zero]
  · refine Or.inr (Or.inr fun y hy hch => hch 1 ?_)
    filter_upwards [hU.mem_nhds hy] with z hz
    rcases hcases z hz with h3 | h3 | h3
    · rw [sign_neg (h1 z ⟨hz, h3⟩)]
      decide
    · rw [sign_neg (h2 z ⟨hz, h3⟩)]
      decide
    · rw [h3.2, sign_zero]
      decide

/-- A function that vanishes on a connected surface alone and changes its sign at one of its points
changes its sign at all of them. -/
theorem forall_changesSign (hS : IsProperSubmanifold 3 2 S) (hS' : IsPreconnected S) {h : M → ℝ}
    (h0 : ∀ x, h x = 0 ↔ x ∈ S) (hc : ∀ᶠ x in 𝓝ˢ S, ContinuousAt h x) {x₀ : M} (hx₀ : x₀ ∈ S)
    (hch : ChangesSign h x₀) : ∀ x ∈ S, ChangesSign h x := by
  refine (forall_or_forall_not hS' fun x hx => ?_).resolve_right fun h1 => h1 x₀ hx₀ hch
  obtain ⟨U, σ, hU, hxU, hUN, hUS, hσ, hσ'⟩ :=
    exists_side hS hx (eventually_nhdsSet_iff_forall.1 hc x hx)
  refine ⟨U, hU, hxU, ?_⟩
  rcases sign_eq_or_eq_neg_or hU hUS hσ h0 hUN with h1 | h1 | h1
  · exact Or.inl fun y hy s => ((hσ' y hy s).and_eventually (hU.mem_nhds hy.1)).mono fun z hz =>
      (h1 z hz.2).trans hz.1.1
  · exact Or.inl fun y hy s => ((hσ' y hy (-s)).and_eventually (hU.mem_nhds hy.1)).mono fun z hz =>
      (h1 z hz.2).trans (by rw [hz.1.1, neg_neg])
  · exact Or.inr fun y hy => h1 y hy.1

/-- Two functions that vanish on a connected surface alone and change their signs there have the
same signs near the surface, or opposite signs. -/
theorem eventually_sign_eq_or_eq_neg (hS : IsProperSubmanifold 3 2 S) (hS' : IsPreconnected S)
    {h h' : M → ℝ} (h0 : ∀ x, h x = 0 ↔ x ∈ S) (h0' : ∀ x, h' x = 0 ↔ x ∈ S)
    (hc : ∀ᶠ x in 𝓝ˢ S, ContinuousAt h x) (hc' : ∀ᶠ x in 𝓝ˢ S, ContinuousAt h' x)
    {x₀ x₁ : M} (hx₀ : x₀ ∈ S) (hx₁ : x₁ ∈ S) (hch : ChangesSign h x₀) (hch' : ChangesSign h' x₁) :
    (∀ᶠ x in 𝓝ˢ S, SignType.sign (h' x) = SignType.sign (h x)) ∨
      ∀ᶠ x in 𝓝ˢ S, SignType.sign (h' x) = -SignType.sign (h x) := by
  have hall := forall_changesSign hS hS' h0 hc hx₀ hch
  have hall' := forall_changesSign hS hS' h0' hc' hx₁ hch'
  have hlocal : ∀ x ∈ S, ∃ U, IsOpen U ∧ x ∈ U ∧
      ((∀ y ∈ U, SignType.sign (h' y) = SignType.sign (h y)) ∨
        ∀ y ∈ U, SignType.sign (h' y) = -SignType.sign (h y)) := fun x hx => by
    obtain ⟨U, σ, hU, hxU, hUN, hUS, hσ, -⟩ := exists_side hS hx
      ((eventually_nhdsSet_iff_forall.1 hc x hx).and (eventually_nhdsSet_iff_forall.1 hc' x hx))
    refine ⟨U, hU, hxU, ?_⟩
    rcases sign_eq_or_eq_neg_or hU hUS hσ h0 fun y hy => (hUN hy).1 with h1 | h1 | h1
    · rcases sign_eq_or_eq_neg_or hU hUS hσ h0' fun y hy => (hUN hy).2 with h2 | h2 | h2
      · exact Or.inl fun y hy => (h2 y hy).trans (h1 y hy).symm
      · exact Or.inr fun y hy => by rw [h1 y hy, h2 y hy]
      · exact absurd (hall' x hx) (h2 x hxU)
    · rcases sign_eq_or_eq_neg_or hU hUS hσ h0' fun y hy => (hUN hy).2 with h2 | h2 | h2
      · exact Or.inr fun y hy => by rw [h1 y hy, h2 y hy, neg_neg]
      · exact Or.inl fun y hy => (h2 y hy).trans (h1 y hy).symm
      · exact absurd (hall' x hx) (h2 x hxU)
    · exact absurd (hall x hx) (h1 x hxU)
  rw [eventually_nhdsSet_iff_forall, eventually_nhdsSet_iff_forall]
  refine (forall_or_forall_not hS' fun x hx => ?_).imp id fun hne x hx => ?_
  · obtain ⟨U, hU, hxU, h1 | h1⟩ := hlocal x hx
    · exact ⟨U, hU, hxU, Or.inl fun y hy => Filter.mem_of_superset (hU.mem_nhds hy.1) h1⟩
    · refine ⟨U, hU, hxU, Or.inr fun y hy h2 => ?_⟩
      obtain ⟨z, hz, hz', hz''⟩ :=
        ((hall y hy.2 1).and_eventually (h2.and (hU.mem_nhds hy.1))).exists
      have h3 := h1 z hz''
      rw [hz', hz] at h3
      exact absurd h3 (by decide)
  · obtain ⟨U, hU, hxU, h1 | h1⟩ := hlocal x hx
    · exact absurd (Filter.mem_of_superset (hU.mem_nhds hxU) h1) (hne x hx)
    · exact Filter.mem_of_superset (hU.mem_nhds hxU) h1

end Published5
