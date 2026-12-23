/-
The part of a triangulated neighbourhood near an edge is a one-handle.
-/
import Canon.Lemmas.Manifold3.HandlebodyForms.VertexBall
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# The neighbourhood near an edge

Let `X` be the polyhedron of a full subcomplex of the finite complex `K` in three-space, whose
polyhedron is a neighbourhood of `X`, and let `v` and `w` be the ends of an edge in `X` that lies in
no triangle of `X`.  The points with weight at least one half over `X` of which at least a third
comes from each end form a one-handle.

## Main result

* `Manifold3.exists_edgeHandle`: the handle.
-/

noncomputable section

open Filter Function Geometry Geometry.SimplicialComplex Metric Set Topology
open ComparisonTheorems.RegularNeighbourhood

namespace Manifold3

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A projection along a line of space. -/
theorem exists_projection {u : E3} (hu : u ≠ 0) : ∃ π : E3 →L[ℝ] E2, Surjective π ∧
    ∀ x, π x = 0 ↔ ∃ c : ℝ, x = c • u := by
  let L₀ : E3 ≃L[ℝ] ℝ × E2 := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have h0 : L₀.symm (1, 0) ≠ 0 := by simp
  obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) hu h0
  refine ⟨(ContinuousLinearMap.snd ℝ ℝ E2).comp (A.trans L₀ : E3 →L[ℝ] ℝ × E2), fun z =>
    ⟨(A.trans L₀).symm (0, z), by simp⟩, fun x => ⟨fun hx => ⟨(L₀ (A x)).1, ?_⟩, ?_⟩⟩
  · refine A.injective (L₀.injective (Prod.ext ?_ ?_))
    · simp [hA]
    · simpa [hA] using hx
  · rintro ⟨c, rfl⟩
    simp [hA]

variable {K : SimplicialComplex ℝ E3} {X : Set E3} {v w x y : E3}

/-- The coordinates at three vertices add up to at most one. -/
theorem coord_add_le (hvw : v ≠ w) {u : E3} (huv : u ≠ v) (huw : u ≠ w) (hx : x ∈ K.space) :
    coord K x u + coord K x v + coord K x w ≤ 1 := by
  classical
  rw [← (coord_spec hx).2.1, coordSum_eq_sum (s := (coord K x).support ∪ {u, v, w}) fun i hi =>
    Finsupp.notMem_support_iff.1 fun h => hi (Finset.mem_union_left _ h)]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_union_right (s₂ := {u, v, w})) fun i _ _ => coord_nonneg K x i)
  rw [Finset.sum_insert (by simp [huv, huw]), Finset.sum_pair hvw, add_assoc]

/-- The coordinates of the midpoint of an edge. -/
theorem coord_midpoint (he : {v, w} ∈ K.faces) :
    coord K ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w) =
      Finsupp.single v (1 / 2) + Finsupp.single w (1 / 2) := by
  classical
  set t : E3 →₀ ℝ := Finsupp.single v (1 / 2) + Finsupp.single w (1 / 2) with ht
  have htv : ∀ u, t u = (if v = u then 1 / 2 else 0) + if w = u then 1 / 2 else 0 := fun u => by
    simp only [ht, Finsupp.add_apply, Finsupp.single_apply]
  have hts : t.support = {v, w} := by
    ext u
    rw [Finsupp.mem_support_iff, htv, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : v = u <;> by_cases h2 : w = u <;> simp [h1, h2, eq_comm]
    norm_num
  have hm : weightedSum E3 t = (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w := by simp [ht]
  rw [← hm]
  exact coord_weightedSum (hts ▸ he) (fun u => by rw [htv]; positivity) (by simp [ht]; norm_num)

/-- The coordinates of two points of a half-plane through an edge. -/
theorem coord_of_sub_edge (hvw : v ≠ w) (he : {v, w} ∈ K.faces) (hxv : coord K x v ≠ 0)
    (hxw : coord K x w ≠ 0) (hyv : coord K y v ≠ 0) (hyw : coord K y w ≠ 0) {s c : ℝ} (hs : 0 ≤ s)
    (h : x - v = s • (y - v) + c • (w - v)) :
    (∀ u, u ≠ v → u ≠ w → coord K x u = s * coord K y u) ∧
      1 - (coord K x v + coord K x w) = s * (1 - (coord K y v + coord K y w)) := by
  classical
  have hK : ∀ {z}, coord K z v ≠ 0 → z ∈ K.space := fun {z} hz => by
    by_contra hn
    simp [coord_of_notMem hn] at hz
  -- the midpoint of the edge
  set m : E3 := (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w with hm
  have hmc := coord_midpoint he
  have hms : (coord K m).support ⊆ {v, w} := by
    rw [hmc]
    refine Finsupp.support_add.trans (Finset.union_subset ?_ ?_) <;>
      exact Finsupp.support_single_subset.trans (by simp)
  have hsupp : ∀ {z}, coord K z v ≠ 0 → coord K z w ≠ 0 →
      (coord K m).support ⊆ (coord K z).support := fun h1 h2 =>
    hms.trans (by simp [Finset.insert_subset_iff, h1, h2])
  have hmv : coord K m v ≠ 0 ∧ coord K m w ≠ 0 := by
    rw [hmc]
    simp [hvw, hvw.symm]
  have key : ∀ u, u ≠ v → u ≠ w → coord K x u = s * coord K y u := fun u hu hu' => by
    refine coord_eq_mul (hK hmv.1) (hK hxv) (hK hyv) (hsupp hxv hxw) (hsupp hyv hyw) hs
      (a := Finsupp.single w (c - 1 / 2 + s / 2) - Finsupp.single v (c - 1 / 2 + s / 2)) ?_
      (by simp) ?_ (by rw [hmc]; simp [hu.symm, hu'.symm])
    · intro i hi
      by_contra hn
      have hiv : i ≠ v := fun h => hn (Finsupp.mem_support_iff.2 (h ▸ hmv.1))
      have hiw : i ≠ w := fun h => hn (Finsupp.mem_support_iff.2 (h ▸ hmv.2))
      rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_eq_of_ne hiv,
        Finsupp.single_eq_of_ne hiw, sub_zero] at hi
      exact hi rfl
    · rw [hm, map_sub, weightedSum_single, weightedSum_single,
        show x = v + (s • (y - v) + c • (w - v)) by rw [← h]; abel]
      module
  refine ⟨key, ?_⟩
  have h1 := coordSum_eq_sum (y := coord K x - s • coord K y) (s := {v, w}) fun u hu => by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, key u hu.1 hu.2, sub_self]
  rw [Finset.sum_pair hvw, map_sub, map_smul, (coord_spec (hK hxv)).2.1, (coord_spec (hK hyv)).2.1,
    Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul,
    smul_eq_mul, smul_eq_mul] at h1
  linarith

/-- **The handle along an edge.**  The points with weight at least one half of which at least a
third comes from each end of an edge form a one-handle, and the coordinate of the interval is given
by the shares of the ends. -/
theorem exists_edgeHandle (h : IsFullNeighbourhood K X) (hvw : v ≠ w) (he : {v, w} ∈ K.faces)
    (hv : v ∈ X) (hw : w ∈ X) (hX : ∀ x, coord K x v ≠ 0 → coord K x w ≠ 0 →
      weight K X x = coord K x v + coord K x w) :
    ∃ k : closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1 → E3, IsEmbedding k ∧
      (∀ x, x ∈ range k ↔ 1 / 2 ≤ weight K X x ∧ weight K X x ≤ 3 * coord K x v ∧
        weight K X x ≤ 3 * coord K x w) ∧
      ∀ p, 3 * (coord K (k p) w - coord K (k p) v) = p.2 * weight K X (k p) := by
  classical
  have hW := h.continuous_weight
  have hcv := continuous_coord h hv
  have hcw := continuous_coord h hw
  obtain ⟨π, hπ, hπ0⟩ := exists_projection (sub_ne_zero.2 hvw.symm)
  let H := {x : E3 | 1 / 2 ≤ weight K X x ∧ weight K X x ≤ 3 * coord K x v ∧
    weight K X x ≤ 3 * coord K x w}
  have hpos : ∀ x : H, 0 < weight K X x := fun x => one_half_pos.trans_le x.2.1
  have hxv : ∀ x : H, coord K (x : E3) v ≠ 0 := fun x => by linarith [hpos x, x.2.2.1]
  have hxw : ∀ x : H, coord K (x : E3) w ≠ 0 := fun x => by linarith [hpos x, x.2.2.2]
  have hHK : H ⊆ K.space := fun x hx => by
    by_contra hxK
    have := hx.1
    rw [weight_of_notMem hxK] at this
    norm_num at this
  have hH : IsCompact H := (h.finite.isCompact_biUnion fun s _ =>
      s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).of_isClosed_subset
    ((isClosed_le continuous_const hW).inter ((isClosed_le hW (continuous_const.mul hcv)).inter
      (isClosed_le hW (continuous_const.mul hcw)))) hHK
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH
  have hsum : ∀ x : H, weight K X (x : E3) = coord K (x : E3) v + coord K (x : E3) w := fun x =>
    hX x (hxv x) (hxw x)
  -- the coordinates of the handle
  let G : H → ℝ := fun x => 2 * (1 - weight K X x)
  let D : H → E2 := fun x => π (x - v)
  let T : H → ℝ := fun x => 3 * (coord K (x : E3) w - coord K (x : E3) v) / weight K X x
  have hG0 : ∀ x, 0 ≤ G x := fun x => mul_nonneg zero_le_two (sub_nonneg.2 (weight_le_one K X x))
  have hG1 : ∀ x, G x ≤ 1 := fun x => by
    have := x.2.1
    simp only [G]
    linarith
  have hT : ∀ x, T x ∈ Icc (-1 : ℝ) 1 := fun x => by
    have h1 := hsum x
    have h2 := x.2.2.1
    have h3 := x.2.2.2
    exact ⟨(le_div_iff₀ (hpos x)).2 (by linarith), (div_le_iff₀ (hpos x)).2 (by linarith)⟩
  have hD0 : ∀ x, D x = 0 → G x = 0 := fun x hx => by
    obtain ⟨c, hc⟩ := (hπ0 _).1 hx
    have h1 := (coord_of_sub_edge hvw he (hxv x) (hxw x) (hxv x) (hxw x) le_rfl (c := c)
      (by rw [hc, zero_smul, zero_add])).2
    rw [zero_mul, ← hsum] at h1
    simp only [G, h1, mul_zero]
  let Ψ : H → closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1 := fun x =>
    (⟨(G x * ‖D x‖⁻¹) • D x, by
      rw [mem_closedBall_zero_iff, norm_radial (hG0 x) (hD0 x)]
      exact hG1 x⟩, ⟨T x, hT x⟩)
  have hΨc : Continuous Ψ := by
    have hGc : Continuous G := continuous_const.mul (continuous_const.sub
      (hW.comp continuous_subtype_val))
    have hDc : Continuous D := by fun_prop
    have hTc : Continuous T := (continuous_const.mul ((hcw.comp continuous_subtype_val).sub
      (hcv.comp continuous_subtype_val))).div (hW.comp continuous_subtype_val) fun x => (hpos x).ne'
    exact ((continuous_radial hGc hDc hD0).subtype_mk _).prodMk (hTc.subtype_mk _)
  have hinj : Injective Ψ := fun x y hxy => by
    have h1 : (G x * ‖D x‖⁻¹) • D x = (G y * ‖D y‖⁻¹) • D y :=
      congrArg (fun q : closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1 => (q.1 : E2)) hxy
    have h2 : T x = T y :=
      congrArg (fun q : closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1 => (q.2 : ℝ)) hxy
    have hG : G x = G y := by
      rw [← norm_radial (hG0 x) (hD0 x), ← norm_radial (hG0 y) (hD0 y), h1]
    have hWxy : weight K X (x : E3) = weight K X y := by
      simp only [G] at hG
      linarith
    have h3 : coord K (x : E3) w - coord K (x : E3) v =
        coord K (y : E3) w - coord K (y : E3) v := by
      simp only [T, hWxy] at h2
      rw [div_left_inj' (hpos y).ne'] at h2
      linarith
    have h4 := hsum x
    have h5 := hsum y
    have h6 : coord K (x : E3) v = coord K (y : E3) v := by linarith
    have h7 : coord K (x : E3) w = coord K (y : E3) w := by linarith
    have key : ∀ u, u ≠ v → u ≠ w → coord K (x : E3) u = coord K (y : E3) u := fun u hu hu' => by
      by_cases hg : G y = 0
      · have h8 := coord_add_le hvw hu hu' (hHK x.2)
        have h9 := coord_add_le hvw hu hu' (hHK y.2)
        have := coord_nonneg K (x : E3) u
        have := coord_nonneg K (y : E3) u
        simp only [G] at hg
        linarith
      · have hDx : 0 < ‖D x‖ := norm_pos_iff.2 fun h => hg (by rw [← hG, hD0 x h])
        have hDy : 0 < ‖D y‖ := norm_pos_iff.2 fun h => hg (hD0 y h)
        have hgy := (hG0 y).lt_of_ne' hg
        have h8 : D x = (‖D x‖ / ‖D y‖) • D y := by
          have h9 := congrArg (fun z => (‖D x‖ / G y) • z) h1
          simp only [smul_smul, hG] at h9
          convert h9 using 2
          · field_simp
            simp
          · field_simp
        obtain ⟨c, hc⟩ := (hπ0 ((x : E3) - v - (‖D x‖ / ‖D y‖) • ((y : E3) - v))).1 (by
          rw [map_sub, map_smul, sub_eq_zero]
          exact h8)
        obtain ⟨h9, h10⟩ := coord_of_sub_edge hvw he (hxv x) (hxw x) (hxv y) (hxw y)
          (s := ‖D x‖ / ‖D y‖) (by positivity) (by rw [← hc]; abel)
        rw [← hsum, ← hsum, hWxy] at h10
        have h11 : ‖D x‖ / ‖D y‖ = 1 := by
          refine mul_right_cancel₀ (b := 1 - weight K X (y : E3)) (fun h0 => hg ?_) ?_
          · simp only [G, h0, mul_zero]
          · rw [← h10, one_mul]
        rw [h9 u hu hu', h11, one_mul]
    have h12 : coord K (x : E3) = coord K (y : E3) := by
      ext u
      by_cases hu : u = v
      · rw [hu, h6]
      by_cases hu' : u = w
      · rw [hu', h7]
      · exact key u hu hu'
    exact Subtype.ext (by rw [← (coord_spec (hHK x.2)).2.2, h12, (coord_spec (hHK y.2)).2.2])
  have hsurj : Surjective Ψ := by
    rintro ⟨z, t⟩
    obtain ⟨z', hz', hz0⟩ : ∃ z', π z' = z ∧ ((z : E2) = 0 → z' = 0) := by
      by_cases hz : (z : E2) = 0
      · exact ⟨0, by rw [map_zero, hz], fun _ => rfl⟩
      · exact (hπ z).imp fun _ h => ⟨h, fun h => absurd h hz⟩
    have hn := mem_closedBall_zero_iff.1 z.2
    have ht := t.2
    set m : E3 := (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w with hm
    have hmc := coord_midpoint he
    have hmv : coord K m v = 1 / 2 := by rw [hmc]; simp [hvw.symm]
    have hmw : coord K m w = 1 / 2 := by rw [hmc]; simp [hvw]
    have hmi : m ∈ interior K.space := h.mem_interior <| by
      rw [hX m (by rw [hmv]; norm_num) (by rw [hmw]; norm_num), hmv, hmw]
      norm_num
    obtain ⟨ε, ⟨hpK, hp⟩, hε⟩ := ((eventually_support_subset h.finite hmi z').and
      self_mem_nhdsWithin).exists
    have hε : 0 < ε := hε
    set p := m + ε • z' with hpdef
    have hpv : v ∈ (coord K p).support := hp (Finsupp.mem_support_iff.2 (by rw [hmv]; norm_num))
    have hpw : w ∈ (coord K p).support := hp (Finsupp.mem_support_iff.2 (by rw [hmw]; norm_num))
    have hπp : π (p - v) = ε • (z : E2) := by
      have h1 : p - v = ε • z' + (1 / 2 : ℝ) • (w - v) := by
        rw [hpdef, hm]
        module
      rw [h1, map_add, map_smul, map_smul, hz', (hπ0 _).2 ⟨1, (one_smul _ _).symm⟩, smul_zero,
        add_zero]
    obtain ⟨ω, hω⟩ : ∃ ω, ω = 1 - (coord K p v + coord K p w) := ⟨_, rfl⟩
    have hω0 : 0 ≤ ω := by
      rw [hω, ← hX p (Finsupp.mem_support_iff.1 hpv) (Finsupp.mem_support_iff.1 hpw)]
      exact sub_nonneg.2 (weight_le_one K X p)
    have hωz : (z : E2) ≠ 0 → 0 < ω := fun hz => hω0.lt_of_ne' fun h0 => by
      have h1 : p = coord K p v • v + coord K p w • w := by
        conv_lhs => rw [← (coord_spec hpK).2.2]
        rw [weightedSum_eq_sum (s := {v, w}) fun u hu => ?_, Finset.sum_pair hvw]
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        exact le_antisymm (by linarith [coord_add_le hvw hu.1 hu.2 hpK]) (coord_nonneg K p u)
      have h2 : p - v = coord K p w • (w - v) := by
        conv_lhs => rw [h1, show coord K p v = 1 - coord K p w by linarith]
        module
      rw [(hπ0 _).2 ⟨_, h2⟩] at hπp
      exact hz ((smul_eq_zero.1 hπp.symm).resolve_left hε.ne')
    obtain ⟨α, hα0, hαω, hαz⟩ : ∃ α, 0 ≤ α ∧ α * ω = ‖(z : E2)‖ / 2 ∧ ((z : E2) ≠ 0 → 0 < α) := by
      by_cases hz : (z : E2) = 0
      · exact ⟨0, le_rfl, by simp [hz], fun h => absurd hz h⟩
      · have h1 := hωz hz
        have h2 := norm_pos_iff.2 hz
        exact ⟨‖(z : E2)‖ / 2 / ω, by positivity, div_mul_cancel₀ _ h1.ne', fun _ => by positivity⟩
    -- the point with given shares of the ends
    set κ := 1 - ‖(z : E2)‖ / 2 with hκ
    have hκ0 : 1 / 2 ≤ κ := by linarith
    obtain ⟨β, hβ⟩ : ∃ β, β = κ * (1 / 2 - t / 6) := ⟨_, rfl⟩
    obtain ⟨γ, hγ⟩ : ∃ γ, γ = κ * (1 / 2 + t / 6) := ⟨_, rfl⟩
    have hβγ : β + γ = κ := by rw [hβ, hγ]; ring
    have hβ3 : κ ≤ 3 * β := by rw [hβ]; nlinarith [ht.2]
    have hγ3 : κ ≤ 3 * γ := by rw [hγ]; nlinarith [ht.1]
    set τ : E3 →₀ ℝ := α • coord K p + Finsupp.single v (β - α * coord K p v) +
      Finsupp.single w (γ - α * coord K p w) with hτ
    have hτv : τ v = β := by simp [hτ, hvw.symm]
    have hτw : τ w = γ := by simp [hτ, hvw]
    have hτu : ∀ u, u ≠ v → u ≠ w → τ u = α * coord K p u := fun u hu hu' => by
      simp [hτ, hu.symm, hu'.symm]
    obtain ⟨hxK, hx⟩ := coord_weightedSum_of_subset (t := τ) hpK (fun u hu => by
      by_contra hn
      have h1 := hτu u (fun h => hn (h ▸ hpv)) fun h => hn (h ▸ hpw)
      rw [Finsupp.notMem_support_iff.1 hn, mul_zero] at h1
      exact Finsupp.mem_support_iff.1 hu h1) (fun u => by
      by_cases hu : u = v
      · rw [hu, hτv]; linarith
      by_cases hu' : u = w
      · rw [hu', hτw]; linarith
      · rw [hτu u hu hu']
        exact mul_nonneg hα0 (coord_nonneg K p u)) (by
      rw [hτ, map_add, map_add, map_smul, (coord_spec hpK).2.1, coordSum_single, coordSum_single,
        smul_eq_mul]
      rw [hω] at hαω
      linarith)
    have hxv' : weightedSum E3 τ - v = α • (p - v) + (γ - α * coord K p w) • (w - v) := by
      have h1 : β - α * coord K p v = 1 - α - (γ - α * coord K p w) := by
        rw [hω] at hαω
        linarith
      rw [hτ, map_add, map_add, map_smul, (coord_spec hpK).2.2, weightedSum_single,
        weightedSum_single, h1]
      module
    have hπx : π (weightedSum E3 τ - v) = (α * ε) • (z : E2) := by
      rw [hxv', map_add, map_smul, hπp, (hπ0 _).2 ⟨_, rfl⟩, add_zero, smul_smul]
    set x := weightedSum E3 τ
    have hxW : weight K X x = κ := by
      rw [hX x (by rw [hx, hτv]; linarith) (by rw [hx, hτw]; linarith), hx, hτv, hτw, hβγ]
    refine ⟨⟨x, by rwa [hxW], by rwa [hxW, hx, hτv], by rwa [hxW, hx, hτw]⟩,
      Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · show (2 * (1 - weight K X x) * ‖π (x - v)‖⁻¹) • π (x - v) = _
      rw [hπx, hxW, hκ, sub_sub_cancel]
      by_cases hz : (z : E2) = 0
      · simp [hz]
      · have h1 := hαz hz
        have h2 := norm_pos_iff.2 hz
        rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_smul]
        convert one_smul ℝ (z : E2) using 2
        field_simp
    · show 3 * (coord K x w - coord K x v) / weight K X x = _
      rw [hxW, hx, hτv, hτw, hβ, hγ]
      field_simp
      ring
  let Φ : H ≃ₜ closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1 :=
    hΨc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ ⟨hinj, hsurj⟩)
  refine ⟨fun p => Φ.symm p, IsEmbedding.subtypeVal.comp Φ.symm.isEmbedding, fun x => ?_,
    fun p => ?_⟩
  · refine ⟨?_, fun hx => ⟨Φ ⟨x, hx⟩, by simp⟩⟩
    rintro ⟨p, rfl⟩
    exact (Φ.symm p).2
  · have h1 : T (Φ.symm p) = p.2 :=
      congrArg (fun q : closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1 => (q.2 : ℝ)) (Φ.apply_symm_apply p)
    rw [← h1, div_mul_cancel₀ _ (hpos _).ne']

end Manifold3
