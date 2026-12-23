/-
The barycentric triangulation of the boundary of an invariant polyhedron in hyperbolic space.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Flag
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Tiling

/-!
# The barycentric triangulation of a polyhedral surface

The triangles of the flags are permuted by every group of isometries that preserves the
polyhedron, and their cones tile the directions in which the polyhedron is left inside the ball.

## Main results

* `LowDimensionalTopology.Polyhedron.IsPolyhedron.exists_triangulation`
-/

open Set Metric Topology Hyperbolic Hyperbolic.UpperHalfSpace
open scoped RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology.Polyhedron

variable {A : Set E3}

namespace IsPolyhedron

variable (h : IsPolyhedron A)
include h

open scoped Classical

/-- Equal combinations of the corners of two triangles have equal weights. -/
theorem flagTriangles_coord_eq {t t' : Finset UpperHalfSpace} (ht : t ∈ flagTriangles A)
    (ht' : t' ∈ flagTriangles A) (ω ω' : UpperHalfSpace → ℝ) (hω : ∀ x ∈ t, 0 ≤ ω x)
    (hω' : ∀ x ∈ t', 0 ≤ ω' x) (he : ∑ x ∈ t, ω x • klein x = ∑ x ∈ t', ω' x • klein x) :
    ∀ x ∈ t, 0 < ω x → x ∈ t' ∧ ω' x = ω x := by
  obtain ⟨v, w, a, hf, rfl⟩ := ht
  obtain ⟨v', w', a', hf', rfl⟩ := ht'
  set m := centre {v, w}
  set c := facetCentre A a
  set m' := centre {v', w'}
  set c' := facetCentre A a'
  intro x hx hx0
  rw [(h.sum_flag hf _).1, (h.sum_flag hf' _).1] at he
  have hα := hω v (by simp)
  have hβ := hω m (by simp [m])
  have hγ := hω c (by simp [c])
  have hα' := hω' v' (by simp)
  have hβ' := hω' m' (by simp [m'])
  have hγ' := hω' c' (by simp [c'])
  obtain ⟨u, hu⟩ : ∃ u, u = ω v • klein v + (ω m • klein m + ω c • klein c) := ⟨_, rfl⟩
  have hW : 0 < ω v + ω m + ω c := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
  have hu0 : u ≠ 0 := by
    intro h0
    have hb := (h.active_combo_flag hf (div_nonneg hα hW.le) (div_nonneg hβ hW.le)
      (div_nonneg hγ hW.le) (by rw [← add_div, ← add_div, div_self hW.ne'])).2.1.2
    rw [show (ω v / (ω v + ω m + ω c)) • klein v + (ω m / (ω v + ω m + ω c)) • klein m +
      (ω c / (ω v + ω m + ω c)) • klein c = (ω v + ω m + ω c)⁻¹ • u by rw [hu]; module, h0,
      smul_zero, inner_zero_right] at hb
    exact zero_ne_one hb
  obtain ⟨-, hp, -⟩ := h.exists_point_of_flag hf hu0 hα hβ hγ hu
  obtain ⟨hW', hp', -⟩ := h.exists_point_of_flag hf' hu0 hα' hβ' hγ' (hu.trans he)
  have hWW := (h.existsUnique_smul_mem_boundary (u := u) (by
    obtain ⟨b, hb, hlt⟩ := boundary_subset_directions hp
    refine ⟨b, hb, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hW).le, real_inner_smul_right] at hlt
    exact lt_of_mul_lt_mul_left hlt (inv_pos.2 hW).le)).unique ⟨inv_pos.2 hW, hp⟩
      ⟨inv_pos.2 hW', hp'⟩
  rw [inv_inj] at hWW
  obtain ⟨W, hWdef⟩ : ∃ W, W = ω v + ω m + ω c := ⟨_, rfl⟩
  rw [← hWdef] at hW hWW
  obtain ⟨⟨hc1, hc2⟩, ⟨hm1, hm2⟩, hv1, hv2⟩ := h.flag_coord_eq hf hf'
    (div_nonneg hα hW.le) (div_nonneg hβ hW.le) (div_nonneg hγ hW.le)
    (by rw [← add_div, ← add_div, ← hWdef, div_self hW.ne'])
    (div_nonneg hα' hW.le) (div_nonneg hβ' hW.le) (div_nonneg hγ' hW.le)
    (by rw [← add_div, ← add_div, ← hWW, div_self hW.ne'])
    (by linear_combination (norm := module) W⁻¹ • he)
  simp only [div_left_inj' hW.ne', div_pos_iff_of_pos_right hW] at hc1 hc2 hm1 hm2 hv1 hv2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨by simp [hv2 hx0], by rw [hv2 hx0] at hv1 ⊢; exact hv1.symm⟩
  · have hm' : m = m' := hm2 hx0
    exact ⟨by rw [hm']; simp, by rw [hm'] at hm1 ⊢; exact hm1.symm⟩
  · have hc' : c = c' := hc2 hx0
    exact ⟨by rw [hc']; simp, by rw [hc'] at hc1 ⊢; exact hc1.symm⟩

/-- The cones of the flag triangles cover the directions. -/
theorem exists_mem_coneHull_flagTriangles {u : E3} (hu : u ∈ directions A) :
    ∃ t ∈ flagTriangles A, u ∈ coneHull klein t := by
  obtain ⟨r, ⟨hr, hp⟩, -⟩ := h.existsUnique_smul_mem_boundary hu
  set p := r • u with hpdef
  obtain ⟨a, hap, c₀, hc₀, hca₀⟩ := h.exists_isFacetPoint hp
  obtain ⟨hcb, hca⟩ := h.facet_spec hc₀ hca₀
  set c := klein (facetCentre A a) with hc
  have hac : a ∈ active A c := hca.symm ▸ mem_singleton a
  obtain ⟨y, hy, hy0, s, hs, hps⟩ : ∃ y, ⟪a, y⟫ = 0 ∧ y ≠ 0 ∧ ∃ s : ℝ, 0 ≤ s ∧ p = c + s • y := by
    rcases eq_or_ne p c with hpc | hpc
    · obtain ⟨y, hy, hy0⟩ := exists_inner_eq_zero a
      exact ⟨y, hy, hy0, 0, le_rfl, by simp [hpc]⟩
    · exact ⟨p - c, by rw [inner_sub_right, hap.2, hac.2, sub_self], sub_ne_zero.2 hpc, 1,
        zero_le_one, by simp⟩
  obtain ⟨τ, hτ, hqb, hqa, hqne, huniq⟩ := h.exists_exit hcb hca hy hy0
  have hsτ : s ≤ τ := (huniq s hs (hps ▸ hp.1)).1
  set q := c + τ • y with hq
  obtain ⟨e, he, hae, hqe⟩ := h.exists_isEdgePoint_of_mem_facet hcb hca hqb hqa hqne
  obtain ⟨v₀, w₀, hv, hw, hvw, hface, -⟩ := h.exists_edge_endpoints he
  obtain ⟨v, rfl⟩ := exists_klein_eq hv.1.1.1
  obtain ⟨w, rfl⟩ := exists_klein_eq hw.1.1.1
  have hve : klein v ∈ face A e := hface ▸ left_mem_segment ℝ _ _
  have hwe : klein w ∈ face A e := hface ▸ right_mem_segment ℝ _ _
  have hflag : ∀ x y, x ≠ y → IsVertex A (klein x) → IsVertex A (klein y) → klein x ∈ face A e →
      klein y ∈ face A e → IsFlag A x y a := fun x y hxy hx hy hxe hye =>
    ⟨⟨hxy, hx, hy, e, he, hxe, hye⟩, hxe.2 hae, hye.2 hae, c, hcb, hca⟩
  rw [hface] at hqe
  obtain ⟨α, β, hα, hβ, hab, hqe⟩ := hqe
  have hne : v ≠ w := fun e => hvw (congrArg klein e)
  obtain ⟨μ, hμ0, hμ1, hμ⟩ := exists_klein_centre_pair hne
  -- the half of the edge that holds the exit point
  obtain ⟨x, z, hxz, hx, hz, hxe, hze, σ, hσ0, hσ1, hσ⟩ : ∃ x z, x ≠ z ∧ IsVertex A (klein x) ∧
      IsVertex A (klein z) ∧ klein x ∈ face A e ∧ klein z ∈ face A e ∧ ∃ σ : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧
      q = σ • klein x + (1 - σ) • klein (centre {x, z}) := by
    rcases le_total μ α with hle | hle
    · refine ⟨v, w, hne, hv, hw, hve, hwe, (α - μ) / (1 - μ),
        div_nonneg (sub_nonneg.2 hle) (by linarith),
        (div_le_one (by linarith)).2 (by linarith), ?_⟩
      rw [← hqe, hμ, show β = 1 - α by linarith]
      have h1μ : (1 : ℝ) - μ ≠ 0 := by linarith
      match_scalars
      · field_simp; ring
      · field_simp; ring
    · refine ⟨w, v, hne.symm, hw, hv, hwe, hve, (μ - α) / μ,
        div_nonneg (sub_nonneg.2 hle) hμ0.le, (div_le_one hμ0).2 (by linarith), ?_⟩
      rw [Finset.pair_comm, ← hqe, hμ, show β = 1 - α by linarith]
      match_scalars
      · field_simp; ring
      · field_simp; ring
  have hf := hflag x z hxz hx hz hxe hze
  refine ⟨_, ⟨x, z, a, hf, rfl⟩, ?_⟩
  have hsτ1 : s / τ ≤ 1 := (div_le_one hτ).2 hsτ
  have hsτ0 : 0 ≤ s / τ := div_nonneg hs hτ.le
  obtain ⟨hne1, hne2, hne3⟩ := (h.sum_flag hf fun _ => (0 : ℕ)).2
  refine ⟨fun i => if i = x then r⁻¹ * (s / τ * σ) else if i = centre {x, z} then
    r⁻¹ * (s / τ * (1 - σ)) else r⁻¹ * (1 - s / τ), fun i _ => ?_, ?_⟩
  · have : 0 ≤ r⁻¹ := (inv_pos.2 hr).le
    dsimp only
    split_ifs <;> exact mul_nonneg this (by nlinarith)
  rw [(h.sum_flag hf _).1]
  simp only [if_true, if_neg hne1.symm, if_neg hne2.symm, if_neg hne3.symm]
  have hu' : u = r⁻¹ • p := by rw [hpdef, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hy' : s • y = (s / τ) • (q - c) := by
    rw [hq, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hτ.ne']
  rw [hu', hps, hy', hσ]
  module

/-- The flags at finitely many facets are finite. -/
theorem finite_flagTriangles {B : Set E3} (hB : B.Finite) :
    {t | ∃ v w a, IsFlag A v w a ∧ a ∈ B ∧
      t = ({v, centre {v, w}, facetCentre A a} : Finset UpperHalfSpace)}.Finite := by
  have hB' : ((B ∩ {a | ∃ c ∈ body A, active A c = {a}}).Finite) := hB.inter_of_left _
  have hU := hB'.biUnion fun a ha =>
    ((h.finite_facetVertices ha.2).prod (h.finite_facetVertices ha.2)).image
    fun z : UpperHalfSpace × UpperHalfSpace =>
      ({z.1, centre {z.1, z.2}, facetCentre A a} : Finset UpperHalfSpace)
  refine hU.subset ?_
  rintro t ⟨v, w, a, hf, haB, rfl⟩
  exact mem_iUnion₂.2 ⟨a, ⟨haB, hf.2.2.2⟩, (v, w), ⟨⟨hf.1.2.1, hf.2.1⟩, hf.1.2.2.1, hf.2.2.1⟩, rfl⟩

/-- The cones of the flag triangles tile the directions. -/
theorem isConeTiling_flagTriangles : IsConeTiling klein (directions A) (flagTriangles A) where
  isOpen := isOpen_directions A
  zero_notMem := zero_notMem_directions
  card_eq := fun t ⟨v, w, a, hf, ht⟩ => by
    obtain ⟨h1, h2, h3⟩ := (h.sum_flag hf fun _ => (0 : ℕ)).2
    exact Finset.card_eq_three.2 ⟨_, _, _, h1, h2, h3, ht⟩
  linearIndepOn := fun t ht => by
    rw [linearIndepOn_finset_iff]
    intro g hg
    have hsplit : ∑ x ∈ t, max (g x) 0 • klein x = ∑ x ∈ t, max (-g x) 0 • klein x := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) hg
      rw [← sub_smul]
      congr 1
      rcases le_total 0 (g x) with hx | hx
      · rw [max_eq_left hx, max_eq_right (neg_nonpos.2 hx), sub_zero]
      · rw [max_eq_right hx, max_eq_left (neg_nonneg.2 hx), sub_neg_eq_add, zero_add]
    intro x hx
    by_contra hx0
    rcases Ne.lt_or_gt hx0 with hneg | hpos
    · have h1 := (h.flagTriangles_coord_eq ht ht _ _ (fun _ _ => le_max_right _ _)
        (fun _ _ => le_max_right _ _) hsplit.symm x hx (by
          rw [max_eq_left (by linarith : (0 : ℝ) ≤ -g x)]; linarith)).2
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ -g x), max_eq_right hneg.le] at h1
      linarith
    · have h1 := (h.flagTriangles_coord_eq ht ht _ _ (fun _ _ => le_max_right _ _)
        (fun _ _ => le_max_right _ _) hsplit x hx (by rw [max_eq_left hpos.le]; exact hpos)).2
      rw [max_eq_left hpos.le, max_eq_right (by linarith)] at h1
      linarith
  coneHull_subset := by
    rintro t ⟨v, w, a, hf, rfl⟩ u ⟨ω, hω, rfl⟩
    rw [(h.sum_flag hf _).1]
    set u := ω v • klein v + (ω (centre {v, w}) • klein (centre {v, w}) +
      ω (facetCentre A a) • klein (facetCentre A a))
    rcases eq_or_ne u 0 with h0 | h0
    · exact Or.inl h0
    obtain ⟨hW, hp, -⟩ := h.exists_point_of_flag hf h0 (hω v (by simp)) (hω _ (by simp))
      (hω _ (by simp)) rfl
    obtain ⟨b, hb, hlt⟩ := boundary_subset_directions hp
    refine Or.inr ⟨b, hb, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hW).le, real_inner_smul_right] at hlt
    exact lt_of_mul_lt_mul_left hlt (inv_pos.2 hW).le
  exists_mem_coneHull := fun u hu => h.exists_mem_coneHull_flagTriangles hu
  locally_finite := fun u hu => by
    obtain ⟨r, ⟨hr, hp⟩, -⟩ := h.existsUnique_smul_mem_boundary hu
    refine ⟨_, Filter.inter_mem (h.eventually_isMax hu) ((isOpen_directions A).mem_nhds hu),
      (h.finite_flagTriangles (h.finite_active hp.1.1)).subset ?_⟩
    rintro t ⟨⟨v, w, a, hf, rfl⟩, u', ⟨ω, hω, hu'⟩, hmax, hu'Ω⟩
    refine ⟨v, w, a, hf, ?_, rfl⟩
    rw [(h.sum_flag hf _).1] at hu'
    have hu0 : u' ≠ 0 := fun e => zero_notMem_directions (e ▸ hu'Ω)
    have haA := hf.2.1.1
    have hamax : ∀ b ∈ A, ⟪b, u⟫ ≤ ⟪a, u⟫ := hmax a haA (h.exists_point_of_flag hf hu0
      (hω v (by simp)) (hω _ (by simp)) (hω _ (by simp)) hu').2.2
    obtain ⟨b, hb, hb1⟩ := hp.2
    refine ⟨haA, le_antisymm (hp.1.2 a haA) ?_⟩
    rw [← hb1, real_inner_smul_right, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (hamax b hb) hr.le
  coord_eq := fun t ht t' ht' ω ω' => h.flagTriangles_coord_eq ht ht' ω ω'

/-- An isometry that maps planes of the family to planes of the family, as does its inverse, maps
tight covectors injectively. -/
theorem exists_active_map (σ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (hσ : ∀ a ∈ A, ∃ a' ∈ A, ∀ p, ⟪a, klein p⟫ = 1 → ⟪a', klein (σ p)⟫ = 1)
    (hσ' : ∀ a ∈ A, ∃ a' ∈ A, ∀ p, ⟪a, klein p⟫ = 1 → ⟪a', klein (σ.symm p)⟫ = 1) :
    ∃ f : E3 → E3, InjOn f A ∧
      ∀ p, active A (klein (σ p)) = f '' active A (klein p) := by
  choose! f hfA hf using hσ
  choose! f' hfA' hf' using hσ'
  have hleft : ∀ a ∈ A, f' (f a) = a := fun a ha => by
    refine (eq_of_forall_klein (h.one_lt_norm a ha) fun p hp => ?_).symm
    simpa using hf' _ (hfA a ha) (σ p) (hf a ha p hp)
  refine ⟨f, fun a ha b hb e => by rw [← hleft a ha, e, hleft b hb], fun p => ?_⟩
  refine subset_antisymm ?_ ?_
  · intro b hb
    refine ⟨f' b, ⟨hfA' b hb.1, by simpa using hf' b hb.1 (σ p) hb.2⟩, ?_⟩
    refine (eq_of_forall_klein (h.one_lt_norm b hb.1) fun q hq => ?_).symm
    simpa using hf _ (hfA' b hb.1) _ (hf' b hb.1 q hq)
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨hfA a ha.1, hf a ha.1 p ha.2⟩

/-- An isometry that preserves the body and keeps tight points tight maps vertices to vertices. -/
theorem isVertex_map (σ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (hσ : ∀ p, klein p ∈ body A → klein (σ p) ∈ body A)
    (hσ' : ∀ p, klein p ∈ body A → klein (σ.symm p) ∈ body A) {p : UpperHalfSpace}
    (hp : IsVertex A (klein p))
    (hne : (active A (klein (σ p))).Nonempty) : IsVertex A (klein (σ p)) := by
  have hb := hσ p hp.1.1
  refine ⟨⟨hb, hne⟩, fun y hy => ?_⟩
  by_contra hy0
  obtain ⟨δ, hδ, hm⟩ := h.exists_move hb (y := y) fun b hb' => (hy b hb').le
  obtain ⟨δ', hδ', hm'⟩ := h.exists_move hb (y := -y) fun b hb' => by
    rw [inner_neg_right, hy b hb', neg_zero]
  set ε := min δ δ' / 2 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨h1, -⟩ := hm ε ⟨hε0, by linarith [min_le_left δ δ']⟩
  obtain ⟨h2, -⟩ := hm' ε ⟨hε0, by linarith [min_le_right δ δ']⟩
  obtain ⟨p₁, hp₁⟩ := exists_klein_eq h1.1
  obtain ⟨p₂, hp₂⟩ := exists_klein_eq h2.1
  obtain ⟨z, hz, hzd⟩ := exists_between_of_mem_segment (a := p₁) (b := p₂) (v := klein (σ p))
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [hp₁, hp₂]; module⟩
  obtain rfl := klein_injective hz
  have hseg := klein_mem_segment_of_between (a := σ.symm p₁) (b := σ.symm p₂) (u := p) (by
    conv_lhs => rw [← σ.symm_apply_apply p, σ.symm.dist_eq, σ.symm.dist_eq, hzd]
    rw [σ.symm.dist_eq])
  have hfix : ∀ x, klein (σ.symm x) = klein p → x = σ p := fun x hx => by
    rw [← klein_injective hx, σ.apply_symm_apply]
  have hy' : ε • y ≠ 0 := smul_ne_zero hε0.ne' hy0
  obtain ⟨α, β, hα, hβ, hab, he⟩ := hseg
  rcases hα.eq_or_lt with rfl | hα
  · rw [zero_add] at hab
    rw [hab, zero_smul, zero_add, one_smul] at he
    rw [hfix _ he, smul_neg, left_eq_add, neg_eq_zero] at hp₂
    exact hy' hp₂
  rcases hβ.eq_or_lt with rfl | hβ
  · rw [add_zero] at hab
    rw [hab, zero_smul, add_zero, one_smul] at he
    rw [hfix _ he, left_eq_add] at hp₁
    exact hy' hp₁
  have hsub := active_combo_subset (hσ' p₁ (hp₁ ▸ h1)) (hσ' p₂ (hp₂ ▸ h2)) hα hβ hab
  rw [he] at hsub
  have h0 := hp.2 (klein (σ.symm p₁) - klein p) fun b hb' => by
    rw [inner_sub_right, (hsub hb').1.2, hb'.2, sub_self]
  rw [hfix _ (sub_eq_zero.1 h0), left_eq_add] at hp₁
  exact hy' hp₁

/-- The flag triangles are permuted by the symmetries of the polyhedron. -/
theorem image_mem_flagTriangles (σ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (hσ : ∀ a ∈ A, ∃ a' ∈ A, ∀ p, ⟪a, klein p⟫ = 1 → ⟪a', klein (σ p)⟫ = 1)
    (hσ' : ∀ a ∈ A, ∃ a' ∈ A, ∀ p, ⟪a, klein p⟫ = 1 → ⟪a', klein (σ.symm p)⟫ = 1)
    (hbody : ∀ p, klein p ∈ body A → klein (σ p) ∈ body A)
    (hbody' : ∀ p, klein p ∈ body A → klein (σ.symm p) ∈ body A) {t : Finset UpperHalfSpace}
    (ht : t ∈ flagTriangles A) : t.image σ ∈ flagTriangles A := by
  obtain ⟨v, w, a, hf, rfl⟩ := ht
  obtain ⟨f, hinj, hact⟩ := h.exists_active_map σ hσ hσ'
  have hvert : ∀ p, IsVertex A (klein p) → IsVertex A (klein (σ p)) := fun p hp =>
    h.isVertex_map σ hbody hbody' hp (hact p ▸ hp.1.2.image f)
  have hsingle : ∀ (p : UpperHalfSpace) (b : E3), active A (klein p) = {b} →
      active A (klein (σ p)) = {f b} := fun p b hb => by rw [hact, hb, image_singleton]
  obtain ⟨⟨hvw, hv, hw, e, he, hve, hwe⟩, hav, haw, c, hc, hca⟩ := hf
  obtain ⟨ce, rfl⟩ := exists_klein_eq he.1.1.1
  obtain ⟨cc, rfl⟩ := exists_klein_eq hc.1
  have hflag : IsFlag A (σ v) (σ w) (f a) := by
    refine ⟨⟨σ.injective.ne hvw, hvert v hv, hvert w hw, klein (σ ce),
      ⟨⟨hbody ce he.1.1, hact ce ▸ he.1.2.image f⟩, fun hV => he.2.1 ?_,
        fun hF => he.2.2 ⟨he.1.1, ?_⟩⟩,
      ⟨hbody v hve.1, ?_⟩, hbody w hwe.1, ?_⟩, hact v ▸ mem_image_of_mem f hav,
      hact w ▸ mem_image_of_mem f haw, klein (σ cc), hbody cc hc, hsingle cc a hca⟩
    · have := h.isVertex_map σ.symm hbody' (by simpa using hbody) hV
        (by simpa using he.1.2)
      simpa using this
    · obtain ⟨-, b, hb⟩ := hF
      obtain ⟨a₁, ha₁⟩ := he.1.2
      refine ⟨a₁, Set.eq_singleton_iff_unique_mem.2 ⟨ha₁, fun a₂ ha₂ => ?_⟩⟩
      rw [hact] at hb
      have e₁ : f a₁ ∈ ({b} : Set E3) := hb ▸ mem_image_of_mem f ha₁
      have e₂ : f a₂ ∈ ({b} : Set E3) := hb ▸ mem_image_of_mem f ha₂
      exact hinj ha₂.1 ha₁.1 (e₂.trans e₁.symm)
    · rw [hact, hact]; exact image_mono hve.2
    · rw [hact, hact]; exact image_mono hwe.2
  refine ⟨σ v, σ w, f a, hflag, ?_⟩
  have hfA₁ := h.finite_facetVertices ⟨_, hc, hca⟩
  have hfA₂ := h.finite_facetVertices hflag.2.2.2
  have himg : hfA₂.toFinset = hfA₁.toFinset.image σ := by
    ext x
    simp only [Finite.mem_toFinset, Finset.mem_image]
    refine ⟨fun hx => ⟨σ.symm x, ?_, σ.apply_symm_apply x⟩, ?_⟩
    · have hx2 := hact (σ.symm x)
      rw [σ.apply_symm_apply] at hx2
      obtain ⟨a', ha', e'⟩ := hx2 ▸ hx.2
      refine ⟨h.isVertex_map σ.symm hbody' (by simpa using hbody) hx.1 ⟨a', ha'⟩, ?_⟩
      exact (hinj ha'.1 hav.1 e') ▸ ha'
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hvert y hy.1, hact y ▸ mem_image_of_mem f hy.2⟩
  have hne : hfA₁.toFinset.Nonempty := ⟨v, by simp [facetVertices, hv, hav]⟩
  simp only [Finset.image_insert, Finset.image_singleton, facetCentre, dif_pos hfA₁,
    dif_pos hfA₂, map_centre σ (Finset.insert_nonempty v {w}), map_centre σ hne, himg]

/-- **The barycentric triangulation.** A polyhedron invariant under a group of isometries has an
invariant family of boundary triangles, locally finite, whose cones tile the directions in which
it is left. -/
theorem exists_triangulation [hdec : DecidableEq UpperHalfSpace] {G : Type*} [Group G]
    (ρ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (hinv : ∀ g, ∀ a ∈ A, ∃ a' ∈ A, ∀ p, ⟪a, klein p⟫ = 1 → ⟪a', klein (ρ g p)⟫ = 1)
    (hbody : ∀ g p, klein p ∈ body A → klein (ρ g p) ∈ body A) :
    ∃ T : Set (Finset UpperHalfSpace), IsConeTiling klein (directions A) T ∧
      (∀ g, ∀ t ∈ T, t.image (ρ g) ∈ T) ∧
      (∀ t ∈ T, ∃ a ∈ A, ∀ p ∈ t, klein p ∈ body A ∧ ⟪a, klein p⟫ = 1) ∧
      ∀ C : Set UpperHalfSpace, IsCompact C → {t ∈ T | ∃ p ∈ t, p ∈ C}.Finite := by
  obtain rfl : hdec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  refine ⟨flagTriangles A, h.isConeTiling_flagTriangles, fun g t ht => ?_, ?_, fun C hC => ?_⟩
  · have hsymm : (ρ g).symm = ρ g⁻¹ := (map_inv ρ g).symm
    exact h.image_mem_flagTriangles (ρ g) (hinv g) (hsymm ▸ hinv g⁻¹) (hbody g)
      (hsymm ▸ hbody g⁻¹) ht
  · rintro t ⟨v, w, a, hf, rfl⟩
    obtain ⟨hv, hm, hcb, hca, ham, hmv⟩ := h.isFlag_spec hf
    refine ⟨a, hf.2.1.1, fun p hp => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    exacts [⟨hv.1.1, hf.2.1.2⟩, ⟨hm.1.1, ham.2⟩,
      ⟨hcb, (hca.symm ▸ mem_singleton a : a ∈ active A (klein (facetCentre A a))).2⟩]
  · obtain ⟨R, hR, hRC⟩ : ∃ R : ℝ, R < 1 ∧ ∀ p ∈ C, ‖klein p‖ ≤ R := by
      rcases C.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, one_pos, by simp⟩
      · obtain ⟨p₀, -, hmax⟩ := hC.exists_isMaxOn hne
          (lipschitzWith_klein.continuous.norm.continuousOn)
        exact ⟨_, norm_klein_lt_one p₀, fun p hp => hmax hp⟩
    set R' := max R (1 / 2) with hR'
    have hR'0 : 0 < R' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hR'1 : R' < 1 := max_lt hR (by norm_num)
    refine (h.finite_flagTriangles (h.finite_norm R'⁻¹ ((one_lt_inv₀ hR'0).2 hR'1))).subset ?_
    rintro t ⟨⟨v, w, a, hf, rfl⟩, p, hp, hpC⟩
    refine ⟨v, w, a, hf, ⟨hf.2.1.1, ?_⟩, rfl⟩
    obtain ⟨hv, hm, hcb, hca, ham, hmv⟩ := h.isFlag_spec hf
    have hap : ⟪a, klein p⟫ = 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      exacts [hf.2.1.2, ham.2,
        (hca.symm ▸ mem_singleton a : a ∈ active A (klein (facetCentre A a))).2]
    rw [inv_le_iff_one_le_mul₀ hR'0, ← hap]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((hRC p hpC).trans (le_max_left _ _)) (norm_nonneg a))

end IsPolyhedron

end LowDimensionalTopology.Polyhedron
