/-
Handlebodies and Heegaard splittings as three-manifolds.
-/
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.TopManifold.BoundaryGluing
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.TopManifold.SubtypeChart

/-!
# Handlebodies and Heegaard splittings as three-manifolds

The standard handlebody of genus `g` is a three-manifold with boundary in the topological sense:
each of its points has a chart into the closed half-space. Its boundary as a manifold
(`TopManifold.boundary`), which does not depend on the way the handlebody lies in `ℂ × ℝ`, is its
frontier there, the boundary surface used in `Manifold3.IsHeegaardSplitting`. Hence the Heegaard
surface of a splitting is the boundary of each piece, every homeomorphism of a piece onto the
standard handlebody carries it to the frontier, and a Heegaard splitting is a covering of the
space by two handlebodies of genus `g` each of which meets the other exactly in its boundary.
The space of a Heegaard splitting is then a closed three-manifold, two manifolds with boundary
glued along their whole boundaries (`TopManifold.exists_chart_of_isClosed_union`).

## Main results

* `Manifold3.exists_discWithHoles_chart`: around each of its points the disc with holes looks
  like the closed unit disc.
* `Manifold3.boundary_discWithHoles`, `Manifold3.boundary_handlebody`: the boundary of the disc
  with holes and of the standard handlebody, as manifolds with boundary, is the frontier.
* `Manifold3.exists_handlebody_halfSpaceChart`: the standard handlebody has charts into the closed
  half-space.
* `Manifold3.IsHeegaardSplitting.boundary_fst`, `Manifold3.IsHeegaardSplitting.boundary_snd`: the
  Heegaard surface is the boundary of each piece.
* `Manifold3.IsHeegaardSplitting.mem_frontier_iff_fst`: the homeomorphism of the definition can be
  any homeomorphism onto the standard handlebody.
* `Manifold3.isHeegaardSplitting_iff_boundary`: the characterisation through the boundaries of the
  pieces.
* `Manifold3.IsHeegaardSplitting.exists_chart`, `Manifold3.IsHeegaardSplitting.boundary_eq_empty`,
  `Manifold3.IsHeegaardSplitting.secondCountableTopology`: the space of a Heegaard splitting is
  locally Euclidean of dimension three, without boundary, with a countable basis.
-/

open Set Metric Topology

namespace TopManifold

variable {n : ℕ} [NeZero n] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A partial homeomorphism preserves and reflects boundary points on its source. -/
theorem mem_boundary_iff_of_mem_openPartialHomeomorph_source (e : OpenPartialHomeomorph X Y)
    {x : X} (hx : x ∈ e.source) : e x ∈ boundary n Y ↔ x ∈ boundary n X := by
  constructor
  · rintro ⟨Φ, hΦ, h0⟩
    exact ⟨e.trans Φ, ⟨hx, hΦ⟩, h0⟩
  · rintro ⟨Φ, hΦ, h0⟩
    refine ⟨e.symm.trans Φ, ⟨e.map_source hx, ?_⟩, ?_⟩
    · change e.symm (e x) ∈ Φ.source
      rwa [e.left_inv hx]
    · change (Φ (e.symm (e x))).1 0 = 0
      rwa [e.left_inv hx]

end TopManifold

namespace Manifold3

open TopManifold

/-- Around each of its points the disc with `g` holes looks like the closed unit disc: there is a
partial homeomorphism to the closed unit disc, defined near the point, which sends the point to
the unit circle exactly when the point lies on the frontier of the disc with holes. -/
theorem exists_discWithHoles_chart (g : ℕ) (z : discWithHoles g) :
    ∃ Φ : OpenPartialHomeomorph (discWithHoles g) (closedBall (0 : ℂ) 1), z ∈ Φ.source ∧
      (‖(Φ z : ℂ)‖ = 1 ↔ (z : ℂ) ∈ frontier (discWithHoles g)) := by
  have hzD : (z : ℂ) ∈ discWithHoles g := z.2
  have hz1 : ‖(z : ℂ)‖ ≤ g + 1 := hzD.1
  have hz2 : ∀ k : ℕ, k < g → 1 / 4 ≤ ‖(z : ℂ) - k‖ := hzD.2
  have hb₀ : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hnat : ∀ k : ℕ, k < g → ‖(k : ℂ)‖ ≤ (g : ℝ) - 1 := fun k hk => by
    rw [Complex.norm_natCast]
    have : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
    linarith
  by_cases h1 : (g : ℝ) < ‖(z : ℂ)‖
  · -- near the outer circle
    have hc : ‖((g : ℂ) + 1)‖ = (g : ℝ) + 1 := by
      have h := Complex.norm_natCast (g + 1)
      push_cast at h
      exact h
    have hc0 : ((g : ℂ) + 1) ≠ 0 := by
      rw [← norm_pos_iff, hc]
      positivity
    have hcpos : (0 : ℝ) < (g : ℝ) + 1 := by positivity
    have hf : ∀ w : ℂ, w ∈ discWithHoles g → w ∈ {w : ℂ | (g : ℝ) < ‖w‖} →
        ((g : ℂ) + 1)⁻¹ * w ∈ closedBall (0 : ℂ) 1 ∧
          ((g : ℂ) + 1)⁻¹ * w ∈ {u : ℂ | (g : ℝ) / (g + 1) < ‖u‖} := by
      intro w hw hwU
      have hn : ‖((g : ℂ) + 1)⁻¹ * w‖ = ‖w‖ / (g + 1) := by
        rw [norm_mul, norm_inv, hc]
        ring
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall_zero_iff, hn, div_le_one hcpos]
        exact hw.1
      · rw [mem_ofPred_eq, hn]
        exact div_lt_div_of_pos_right hwU hcpos
    have hg : ∀ u : ℂ, u ∈ closedBall (0 : ℂ) 1 → u ∈ {u : ℂ | (g : ℝ) / (g + 1) < ‖u‖} →
        ((g : ℂ) + 1) * u ∈ discWithHoles g ∧ ((g : ℂ) + 1) * u ∈ {w : ℂ | (g : ℝ) < ‖w‖} := by
      intro u hu huV
      have hn : ‖((g : ℂ) + 1) * u‖ = (g + 1) * ‖u‖ := by rw [norm_mul, hc]
      have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
      have hgu : (g : ℝ) < (g + 1) * ‖u‖ := by
        have := (div_lt_iff₀ hcpos).1 huV
        linarith
      refine ⟨⟨?_, fun k hk => ?_⟩, ?_⟩
      · rw [hn]
        nlinarith
      · have h3 := norm_sub_norm_le (((g : ℂ) + 1) * u) k
        rw [hn] at h3
        have h4 := hnat k hk
        linarith
      · rw [mem_ofPred_eq, hn]
        exact hgu
    have hzU : (z : ℂ) ∈ {w : ℂ | (g : ℝ) < ‖w‖} := h1
    refine ⟨subtypeChart (fun w : ℂ => ((g : ℂ) + 1)⁻¹ * w) (fun u : ℂ => ((g : ℂ) + 1) * u)
      {w : ℂ | (g : ℝ) < ‖w‖} {u : ℂ | (g : ℝ) / (g + 1) < ‖u‖} z ⟨0, hb₀⟩
      (isOpen_lt continuous_const continuous_norm) (isOpen_lt continuous_const continuous_norm)
      hf hg (fun w _ _ => by field_simp) (fun u _ _ => by field_simp)
      (by fun_prop) (by fun_prop), hzU, ?_⟩
    rw [subtypeChart_apply hzU, norm_mul, norm_inv, hc,
      HandlebodyBoundary.mem_frontier_discWithHoles_iff]
    constructor
    · intro h
      refine ⟨hzD, Or.inl ?_⟩
      field_simp at h
      linarith
    · rintro ⟨-, h | ⟨k, hk, hk'⟩⟩
      · rw [h]
        field_simp
      · exfalso
        have h3 := norm_sub_norm_le (z : ℂ) k
        have h4 := hnat k hk
        linarith
  by_cases h2 : ∃ k : ℕ, k < g ∧ ‖(z : ℂ) - k‖ < 1 / 2
  · -- near a hole
    obtain ⟨k, hk, hzk⟩ := h2
    have hnorm : ∀ v : ℂ, ‖(1 / 4 : ℂ) / v‖ = 1 / 4 / ‖v‖ := fun v => by
      rw [norm_div]
      norm_num
    have hf : ∀ w : ℂ, w ∈ discWithHoles g → w ∈ ball (k : ℂ) (1 / 2) →
        (1 / 4 : ℂ) / (w - k) ∈ closedBall (0 : ℂ) 1 ∧
          (1 / 4 : ℂ) / (w - k) ∈ {u : ℂ | 1 / 2 < ‖u‖} := by
      intro w hw hwU
      rw [mem_ball, dist_eq_norm] at hwU
      have hwk : 1 / 4 ≤ ‖w - k‖ := hw.2 k hk
      have hpos : 0 < ‖w - k‖ := by linarith
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall_zero_iff, hnorm, div_le_one hpos]
        exact hwk
      · rw [mem_ofPred_eq, hnorm, lt_div_iff₀ hpos]
        linarith
    have hg : ∀ u : ℂ, u ∈ closedBall (0 : ℂ) 1 → u ∈ {u : ℂ | 1 / 2 < ‖u‖} →
        (k : ℂ) + (1 / 4 : ℂ) / u ∈ discWithHoles g ∧
          (k : ℂ) + (1 / 4 : ℂ) / u ∈ ball (k : ℂ) (1 / 2) := by
      intro u hu huV
      have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
      have hu2 : 1 / 2 < ‖u‖ := huV
      have hupos : 0 < ‖u‖ := by linarith
      have hlo : (1 : ℝ) / 4 ≤ 1 / 4 / ‖u‖ := by
        rw [le_div_iff₀ hupos]
        nlinarith
      have hhi : 1 / 4 / ‖u‖ < (1 : ℝ) / 2 := by
        rw [div_lt_iff₀ hupos]
        nlinarith
      refine ⟨⟨?_, fun j hj => ?_⟩, ?_⟩
      · have h3 := norm_add_le (k : ℂ) ((1 / 4 : ℂ) / u)
        have h4 := hnat k hk
        rw [hnorm] at h3
        linarith
      · by_cases hjk : j = k
        · subst hjk
          rw [add_sub_cancel_left, hnorm]
          exact hlo
        · have h5 := HandlebodyBoundary.one_le_norm_natCast_sub hjk
          have h6 := norm_sub_norm_le ((k : ℂ) - j) (-((1 / 4 : ℂ) / u))
          rw [norm_neg, hnorm, sub_neg_eq_add, norm_sub_rev (k : ℂ) j] at h6
          rw [show (k : ℂ) + (1 / 4 : ℂ) / u - j = (k : ℂ) - j + (1 / 4 : ℂ) / u by ring]
          linarith
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm]
        exact hhi
    have hzU : (z : ℂ) ∈ ball (k : ℂ) (1 / 2) := by
      rw [mem_ball, dist_eq_norm]
      exact hzk
    have hzk0 : 1 / 4 ≤ ‖(z : ℂ) - k‖ := hz2 k hk
    refine ⟨subtypeChart (fun w : ℂ => (1 / 4 : ℂ) / (w - k))
      (fun u : ℂ => (k : ℂ) + (1 / 4 : ℂ) / u) (ball (k : ℂ) (1 / 2)) {u : ℂ | 1 / 2 < ‖u‖} z
      ⟨0, hb₀⟩ isOpen_ball (isOpen_lt continuous_const continuous_norm) hf hg ?_ ?_ ?_ ?_,
      hzU, ?_⟩
    · intro w hw _
      have hwk : w - k ≠ 0 := by
        rw [← norm_pos_iff]
        have : 1 / 4 ≤ ‖w - k‖ := hw.2 k hk
        linarith
      field_simp
      ring
    · intro u _ huV
      have hu0 : u ≠ 0 := by
        rw [← norm_pos_iff]
        have : (1 : ℝ) / 2 < ‖u‖ := huV
        linarith
      rw [add_sub_cancel_left]
      field_simp
    · refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
      rintro w ⟨hw, -⟩
      rw [← norm_pos_iff]
      have : 1 / 4 ≤ ‖w - k‖ := hw.2 k hk
      linarith
    · refine ContinuousOn.add continuousOn_const (ContinuousOn.div continuousOn_const
        continuousOn_id ?_)
      rintro u ⟨-, huV⟩
      rw [← norm_pos_iff]
      have : (1 : ℝ) / 2 < ‖u‖ := huV
      linarith
    · rw [subtypeChart_apply hzU, hnorm, HandlebodyBoundary.mem_frontier_discWithHoles_iff]
      have hpos : 0 < ‖(z : ℂ) - k‖ := by linarith
      constructor
      · intro h
        refine ⟨hzD, Or.inr ⟨k, hk, ?_⟩⟩
        rw [div_eq_one_iff_eq hpos.ne'] at h
        exact h.symm
      · rintro ⟨-, h | ⟨j, hj, hj'⟩⟩
        · exfalso
          have h3 := norm_sub_norm_le (z : ℂ) k
          have h4 := hnat k hk
          linarith
        · by_cases hjk : j = k
          · subst hjk
            rw [hj']
            norm_num
          · exfalso
            have h5 := HandlebodyBoundary.one_le_norm_natCast_sub hjk
            have h6 := norm_sub_norm_le ((j : ℂ) - k) ((j : ℂ) - z)
            rw [show (j : ℂ) - k - (j - z) = z - k by ring, norm_sub_rev (j : ℂ) z] at h6
            linarith
  · -- an interior point
    have h1 : ‖(z : ℂ)‖ ≤ g := not_lt.1 h1
    have h2 : ∀ k : ℕ, k < g → 1 / 2 ≤ ‖(z : ℂ) - k‖ := fun k hk =>
      not_lt.1 fun h => h2 ⟨k, hk, h⟩
    have hf : ∀ w : ℂ, w ∈ discWithHoles g → w ∈ ball (z : ℂ) (1 / 4) →
        w - z ∈ closedBall (0 : ℂ) 1 ∧ w - z ∈ ball (0 : ℂ) (1 / 4) := by
      intro w _ hwU
      rw [mem_ball, dist_eq_norm] at hwU
      rw [mem_closedBall_zero_iff, mem_ball_zero_iff]
      exact ⟨by linarith, hwU⟩
    have hg : ∀ u : ℂ, u ∈ closedBall (0 : ℂ) 1 → u ∈ ball (0 : ℂ) (1 / 4) →
        u + z ∈ discWithHoles g ∧ u + z ∈ ball (z : ℂ) (1 / 4) := by
      intro u _ huV
      rw [mem_ball_zero_iff] at huV
      refine ⟨⟨?_, fun k hk => ?_⟩, ?_⟩
      · have := norm_add_le u z
        linarith
      · have h3 := norm_sub_norm_le ((z : ℂ) - k) (-u)
        rw [norm_neg, show (z : ℂ) - k - -u = u + z - k by ring] at h3
        have h4 := h2 k hk
        linarith
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
        exact huV
    have hzU : (z : ℂ) ∈ ball (z : ℂ) (1 / 4) := mem_ball_self (by norm_num)
    refine ⟨subtypeChart (fun w : ℂ => w - z) (fun u : ℂ => u + z) (ball (z : ℂ) (1 / 4))
      (ball (0 : ℂ) (1 / 4)) z ⟨0, hb₀⟩ isOpen_ball isOpen_ball hf hg (fun w _ _ => by ring)
      (fun u _ _ => by ring) (by fun_prop) (by fun_prop), hzU, ?_⟩
    rw [subtypeChart_apply hzU, sub_self, norm_zero,
      HandlebodyBoundary.mem_frontier_discWithHoles_iff]
    constructor
    · intro h
      norm_num at h
    · rintro ⟨-, h | ⟨k, hk, hk'⟩⟩
      · have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
        linarith
      · have := h2 k hk
        linarith

/-- The disc with `g` holes is a surface with boundary: each of its points has a chart into the
closed half-plane. -/
theorem exists_discWithHoles_halfSpaceChart (g : ℕ) (z : discWithHoles g) :
    ∃ Φ : OpenPartialHomeomorph (discWithHoles g) (EuclideanHalfSpace 2), z ∈ Φ.source := by
  obtain ⟨Ψ, hz, -⟩ := exists_discWithHoles_chart g z
  obtain ⟨Φ, hΦ⟩ := exists_complexClosedBall_chart (Ψ z)
  exact ⟨Ψ.trans Φ, hz, hΦ⟩

/-- The boundary of the disc with `g` holes, as a surface with boundary, is its frontier in the
plane: the outer circle and the `g` inner circles. -/
theorem boundary_discWithHoles (g : ℕ) :
    boundary 2 (discWithHoles g) =
      {z : discWithHoles g | (z : ℂ) ∈ frontier (discWithHoles g)} := by
  ext z
  obtain ⟨Ψ, hz, h⟩ := exists_discWithHoles_chart g z
  rw [← mem_boundary_iff_of_mem_openPartialHomeomorph_source Ψ hz, boundary_complexClosedBall]
  exact h

/-- The standard handlebody is the product of the disc with holes and the unit interval. -/
noncomputable def handlebodyProd (g : ℕ) : handlebody g ≃ₜ discWithHoles g × unitInterval :=
  Homeomorph.Set.prod (discWithHoles g) (Icc (0 : ℝ) 1)

/-- The standard handlebody of genus `g` is a three-manifold with boundary: each of its points has
a chart into the closed half-space. -/
theorem exists_handlebody_halfSpaceChart (g : ℕ) (x : handlebody g) :
    ∃ Φ : OpenPartialHomeomorph (handlebody g) (EuclideanHalfSpace 3), x ∈ Φ.source := by
  obtain ⟨ψ, hψ⟩ := exists_discWithHoles_halfSpaceChart g (handlebodyProd g x).1
  obtain ⟨φ, hφ⟩ := exists_halfSpaceChart_unitInterval (handlebodyProd g x).2
  obtain ⟨Θ, hΘ, -⟩ := exists_chart_prod_of_halfSpace_charts (k := 2) ψ hψ φ hφ
  exact ⟨(handlebodyProd g).transOpenPartialHomeomorph Θ, hΘ⟩

/-- **The boundary surface of the standard handlebody is its boundary as a manifold.** The
points of `handlebody g` at which it has a chart to the closed half-space sending the point to
the bounding plane are the points of its frontier in `ℂ × ℝ`. -/
theorem boundary_handlebody (g : ℕ) :
    boundary 3 (handlebody g) = {x : handlebody g | (x : ℂ × ℝ) ∈ frontier (handlebody g)} := by
  ext x
  rw [← preimage_boundary (handlebodyProd g), mem_preimage]
  have h := mem_boundary_prod_iff_of_halfSpace_charts (k := 2) (y := (handlebodyProd g x).1)
    (x := (handlebodyProd g x).2) (exists_discWithHoles_halfSpaceChart g _)
    (exists_halfSpaceChart_unitInterval _)
  change handlebodyProd g x ∈ boundary 3 (discWithHoles g × unitInterval) ↔ _ at h
  rw [h, boundary_discWithHoles, boundary_unitInterval, mem_ofPred_eq, frontier_handlebody]
  have hx : (x : ℂ × ℝ) ∈ handlebody g := x.2
  have h1 : ((handlebodyProd g x).1 : ℂ) = (x : ℂ × ℝ).1 := rfl
  have h2 : ((handlebodyProd g x).2 : ℝ) = (x : ℂ × ℝ).2 := rfl
  have h3 : (handlebodyProd g x).2 ∈ ({0, 1} : Set unitInterval) ↔
      (x : ℂ × ℝ).2 = 0 ∨ (x : ℂ × ℝ).2 = 1 := by
    rw [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff, Subtype.ext_iff, h2]
    rfl
  rw [mem_ofPred_eq, h1, h3]
  constructor
  · rintro (h | h)
    · exact Or.inr ⟨h, hx.2⟩
    · exact Or.inl ⟨hx.1, h⟩
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact Or.inr h
    · exact Or.inl h

/-- Every homeomorphism of a space onto the standard handlebody carries the boundary of the space,
as a manifold, onto the frontier of the handlebody. -/
theorem mem_boundary_iff_of_homeomorph_handlebody {X : Type*} [TopologicalSpace X] {g : ℕ}
    (e : X ≃ₜ handlebody g) (x : X) :
    x ∈ boundary 3 X ↔ (e x : ℂ × ℝ) ∈ frontier (handlebody g) := by
  rw [← mem_boundary_iff_of_isOpenEmbedding (n := 3) e.isOpenEmbedding x, boundary_handlebody]
  rfl

/-- A space homeomorphic to the standard handlebody is a three-manifold with boundary: each of its
points has a chart into the closed half-space. -/
theorem exists_halfSpaceChart_of_homeomorph_handlebody {X : Type*} [TopologicalSpace X] {g : ℕ}
    (e : X ≃ₜ handlebody g) (x : X) :
    ∃ Φ : OpenPartialHomeomorph X (EuclideanHalfSpace 3), x ∈ Φ.source := by
  obtain ⟨Φ, hΦ⟩ := exists_handlebody_halfSpaceChart g (e x)
  exact ⟨e.transOpenPartialHomeomorph Φ, hΦ⟩

namespace IsHeegaardSplitting

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M}

/-- In a Heegaard splitting the Heegaard surface is the boundary of the first piece: the boundary
points of `H₁`, as a three-manifold with boundary, are its points that lie in `H₂`. -/
theorem boundary_fst (h : IsHeegaardSplitting g H₁ H₂) :
    boundary 3 H₁ = {x : H₁ | (x : M) ∈ H₂} := by
  obtain ⟨e, he⟩ := h.exists_homeomorph_fst
  ext x
  rw [mem_boundary_iff_of_homeomorph_handlebody e, mem_ofPred_eq, he]

/-- In a Heegaard splitting the Heegaard surface is the boundary of the second piece. -/
theorem boundary_snd (h : IsHeegaardSplitting g H₁ H₂) :
    boundary 3 H₂ = {x : H₂ | (x : M) ∈ H₁} :=
  h.symm.boundary_fst

/-- In a Heegaard splitting, every homeomorphism of the first piece onto the standard handlebody
carries the Heegaard surface onto the boundary surface of the handlebody: the homeomorphism in
the definition can be any one. -/
theorem mem_frontier_iff_fst (h : IsHeegaardSplitting g H₁ H₂) (e : H₁ ≃ₜ handlebody g)
    (x : H₁) : (e x : ℂ × ℝ) ∈ frontier (handlebody g) ↔ (x : M) ∈ H₂ := by
  rw [← mem_boundary_iff_of_homeomorph_handlebody e, h.boundary_fst]
  rfl

/-- **The space of a Heegaard splitting is a three-manifold without boundary**: each of its
points, also on the Heegaard surface, has a neighbourhood homeomorphic to an open subset of
`ℝ³`. -/
theorem exists_chart (h : IsHeegaardSplitting g H₁ H₂) (x : M) :
    ∃ Ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), x ∈ Ψ.source := by
  obtain ⟨e₁, -⟩ := h.exists_homeomorph_fst
  obtain ⟨e₂, -⟩ := h.exists_homeomorph_snd
  exact exists_chart_of_isClosed_union h.isClosed_fst h.isClosed_snd h.union_eq_univ
    (exists_halfSpaceChart_of_homeomorph_handlebody e₁)
    (exists_halfSpaceChart_of_homeomorph_handlebody e₂) h.boundary_fst h.boundary_snd x

/-- The space of a Heegaard splitting has no boundary points. -/
theorem boundary_eq_empty (h : IsHeegaardSplitting g H₁ H₂) : boundary 3 M = ∅ :=
  boundary_eq_empty_of_forall_exists_chart h.exists_chart

/-- The space of a Heegaard splitting has a countable basis of open sets. -/
theorem secondCountableTopology (h : IsHeegaardSplitting g H₁ H₂) :
    SecondCountableTopology M :=
  have := h.compactSpace
  secondCountableTopology_of_forall_exists_chart h.exists_chart

end IsHeegaardSplitting

/-- **Heegaard splittings through the boundaries of the pieces.** Two subsets `H₁`, `H₂` of a
Hausdorff space form a Heegaard splitting of genus `g` exactly when they cover the space, each is
homeomorphic to the standard handlebody of genus `g`, and the boundary of each, as a
three-manifold with boundary, consists of its points that lie in the other. -/
theorem isHeegaardSplitting_iff_boundary {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ}
    {H₁ H₂ : Set M} :
    IsHeegaardSplitting g H₁ H₂ ↔ H₁ ∪ H₂ = univ ∧ Nonempty (H₁ ≃ₜ handlebody g) ∧
      Nonempty (H₂ ≃ₜ handlebody g) ∧ boundary 3 H₁ = {x : H₁ | (x : M) ∈ H₂} ∧
        boundary 3 H₂ = {x : H₂ | (x : M) ∈ H₁} := by
  constructor
  · intro h
    exact ⟨h.union_eq_univ, ⟨h.exists_homeomorph_fst.choose⟩, ⟨h.exists_homeomorph_snd.choose⟩,
      h.boundary_fst, h.boundary_snd⟩
  · rintro ⟨hU, ⟨e₁⟩, ⟨e₂⟩, h₁, h₂⟩
    refine ⟨hU, ⟨e₁, fun x => ?_⟩, ⟨e₂, fun x => ?_⟩⟩
    · rw [← mem_boundary_iff_of_homeomorph_handlebody e₁, h₁]
      rfl
    · rw [← mem_boundary_iff_of_homeomorph_handlebody e₂, h₂]
      rfl

end Manifold3
