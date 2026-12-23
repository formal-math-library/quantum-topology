import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Criterion
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Finite

/-!
# The curves of a level as loops

A curve of a regular level is run through once in each unit interval by a loop, which carries
intervals to open subsets of the level in the edge.

## Main definitions

* `Canon.Sutured.Piece.IsLevelLoop`

## Main results

* `Canon.Sutured.Piece.IsRegularLevel.exists_isLevelLoop`
* `Canon.Sutured.Piece.IsLevelLoop.exists_germs`: at a suture the two sides have opposite signs.
* `Canon.Sutured.Piece.IsLevelLoop.connectedComponentIn_image_Ioo`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
variable {P : Piece N} {z : N → ℝ} {r : ℝ} {c : Set N} {g : ℝ → N}

/-- A loop of period one running once through the curve `c` of the level in each period. -/
structure IsLevelLoop (P : Piece N) (z : N → ℝ) (r : ℝ) (c : Set N) (g : ℝ → N) : Prop where
  continuous : Continuous g
  periodic : Periodic g 1
  mem : ∀ t, g t ∈ P.edge ∩ z ⁻¹' {r}
  injOn : ∀ a, InjOn g (Ico a (a + 1))
  range_eq : range g = c

namespace IsLevelLoop

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The loop may be run backwards. -/
theorem neg (hg : P.IsLevelLoop z r c g) : P.IsLevelLoop z r c fun t => g (-t) where
  continuous := hg.continuous.comp continuous_neg
  periodic t := by
    show g (-(t + 1)) = g (-t)
    rw [← hg.periodic (-(t + 1))]
    ring_nf
  mem t := hg.mem _
  injOn a s hs t ht h := by
    have key : ∀ {u}, u ∈ Ico a (a + 1) → -u ∈ Ioc (-a - 1) (-a) := fun hu =>
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
    by_contra hne
    have hs' := key hs
    have ht' := key ht
    have hinj := hg.injOn (min (-s) (-t))
    refine hne (neg_injective (hinj ⟨min_le_left _ _, ?_⟩ ⟨min_le_right _ _, ?_⟩ h)) <;>
      rcases min_choice (-s) (-t) with e | e <;> rw [e] <;>
        linarith [hs'.1, hs'.2, ht'.1, ht'.2]
  range_eq := by
    rw [← hg.range_eq]
    exact neg_surjective.range_comp g

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Times with one point differ by an integer. -/
theorem exists_int_of_eq (hg : P.IsLevelLoop z r c g) {s t : ℝ} (h : g s = g t) :
    ∃ n : ℤ, s = t + n := by
  refine ⟨⌊s - t⌋, ?_⟩
  have h1 : g (s - ⌊s - t⌋) = g t := by
    rw [← h]
    have := hg.periodic.sub_int_mul_eq ⌊s - t⌋ (x := s)
    simpa using this
  have := hg.injOn t ⟨by linarith [Int.floor_le (s - t)],
    by linarith [Int.lt_floor_add_one (s - t)]⟩ ⟨le_rfl, by linarith⟩ h1
  linarith

omit [T2Space N] in
/-- Short intervals of time give open subsets of the level in the edge. -/
theorem exists_isOpen_image_Ioo (hg : P.IsLevelLoop z r c g) (hl : P.IsRegularLevel z r)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) {a b : ℝ} (hab : b ≤ a + 1) :
    ∃ U, IsOpen U ∧ g '' Ioo a b = (P.edge ∩ z ⁻¹' {r}) ∩ U := by
  let G : ℝ → ↥(P.edge ∩ z ⁻¹' {r}) := fun t => ⟨g t, hg.mem t⟩
  have hinj : InjOn G (Ioo a b) := fun s hs t ht h => hg.injOn a ⟨hs.1.le, hs.2.trans_le hab⟩
    ⟨ht.1.le, ht.2.trans_le hab⟩ (congrArg Subtype.val h)
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1
    ((hl.hasArcs hz).isOpen_image isOpen_Ioo (hg.continuous.subtype_mk hg.mem).continuousOn hinj)
  refine ⟨U, hU, Subset.antisymm ?_ fun y hy => ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨hg.mem t, show G t ∈ Subtype.val ⁻¹' U from hUeq.symm ▸ mem_image_of_mem G ht⟩
  · obtain ⟨t, ht, e⟩ : (⟨y, hy.1⟩ : ↥(P.edge ∩ z ⁻¹' {r})) ∈ G '' Ioo a b :=
      hUeq ▸ (hy.2 : _ ∈ Subtype.val ⁻¹' U)
    exact ⟨t, ht, congrArg Subtype.val e⟩

omit [T2Space N] in
/-- At a suture the two sides of the loop have opposite signs. -/
theorem exists_germs (hg : P.IsLevelLoop z r c g) (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hs : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x))
    {τ : ℝ} (hτ : P.sign (g τ) = 0) :
    ∃ ε > 0, (∀ u ∈ Ioo τ (τ + ε), ∀ v ∈ Ioo (τ - ε) τ, P.sign (g u) * P.sign (g v) < 0) := by
  obtain ⟨hne, hd⟩ := eventually_crossing hz hs hg.continuous hg.mem hg.injOn hτ
  rcases hd with hd | hd <;>
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 (hne.and hd)) <;>
    refine ⟨ε, hε, fun u hu v hv => ?_⟩ <;>
    obtain ⟨hu₀, hu'⟩ := hb (y := u) (abs_sub_lt_iff.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩)
      hu.1.ne' <;>
    obtain ⟨hv₀, hv'⟩ := hb (y := v) (abs_sub_lt_iff.2 ⟨by linarith [hv.2], by linarith [hv.1]⟩)
      hv.2.ne
  · exact mul_neg_of_pos_of_neg (lt_of_le_of_ne (not_lt.1 fun h => hu.1.not_gt (hu'.1 h)) hu₀.symm)
      (hv'.2 hv.2)
  · exact mul_neg_of_neg_of_pos (hu'.2 hu.1)
      (lt_of_le_of_ne (not_lt.1 fun h => hv.2.not_gt (hv'.1 h)) hv₀.symm)

/-- An interval of time between two points of a closed set is the component of each of its points
off that set. -/
theorem connectedComponentIn_image_Ioo (hg : P.IsLevelLoop z r c g) (hl : P.IsRegularLevel z r)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) {A : Set N} {a b s : ℝ} (hab : b ≤ a + 1) (ha : g a ∈ A)
    (hb : g b ∈ A) (hA : ∀ t ∈ Ioo a b, g t ∉ A) (hs : s ∈ Ioo a b) :
    connectedComponentIn ((P.edge \ A) ∩ z ⁻¹' {r}) (g s) = g '' Ioo a b := by
  set S := (P.edge \ A) ∩ z ⁻¹' {r}
  have hsub : g '' Ioo a b ⊆ S := fun y ⟨t, ht, e⟩ => e ▸ ⟨⟨(hg.mem t).1, hA t ht⟩, (hg.mem t).2⟩
  refine Subset.antisymm (fun y hy => ?_)
    ((isPreconnected_Ioo.image _ hg.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem g hs) hsub)
  by_contra hn
  have hS : S ⊆ P.edge ∩ z ⁻¹' {r} := fun w hw => ⟨hw.1.1, hw.2⟩
  have hcl : IsClosed (g '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hg.continuous.continuousOn).isClosed
  have hIcc : S ∩ g '' Icc a b ⊆ g '' Ioo a b := by
    rintro w ⟨hw, t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | h1
    · exact absurd ha hw.1.2
    rcases ht.2.eq_or_lt with rfl | h2
    · exact absurd hb hw.1.2
    exact mem_image_of_mem g ⟨h1, h2⟩
  obtain ⟨U, hU, hUeq⟩ := hg.exists_isOpen_image_Ioo hl hz hab
  obtain ⟨w, hw, hw₁, hw₂⟩ := isPreconnected_connectedComponentIn (F := S) U (g '' Icc a b)ᶜ hU
    hcl.isOpen_compl (fun w hw => by
      by_cases h : w ∈ g '' Icc a b
      · exact .inl (hUeq.subset (hIcc ⟨connectedComponentIn_subset _ _ hw, h⟩)).2
      · exact .inr h)
    ⟨g s, mem_connectedComponentIn (hsub (mem_image_of_mem g hs)),
      (hUeq.subset (mem_image_of_mem g hs)).2⟩
    ⟨y, hy, fun h => hn (hIcc ⟨connectedComponentIn_subset _ _ hy, h⟩)⟩
  exact hw₂ (image_mono Ioo_subset_Icc_self
    (hUeq.superset ⟨hS (connectedComponentIn_subset _ _ hw), hw₁⟩))

end IsLevelLoop

/-- Each curve of a regular level has a loop. -/
theorem IsRegularLevel.exists_isLevelLoop (hl : P.IsRegularLevel z r)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) (hc : c ∈ P.levelCurves z r) :
    ∃ g, P.IsLevelLoop z r c g := by
  obtain ⟨γ, hγ, hγc⟩ := hl.exists_circle hz hc
  refine ⟨fun t => γ (Circle.exp (2 * π * t)), by fun_prop, fun t => ?_, fun t => ?_,
    fun a s hs t ht h => ?_, ?_⟩
  · simp only [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
  · exact Pattern.subset_of_mem_curves _ hc (hγc ▸ mem_range_self _)
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hγ h)
    have hst : s = t + m := mul_left_cancel₀ Real.two_pi_pos.ne' (hm.trans (by ring))
    have h1 : ((-1 : ℤ) : ℝ) < m ∧ (m : ℝ) < ((1 : ℤ) : ℝ) :=
      ⟨by push_cast; linarith [hs.1, ht.2], by push_cast; linarith [hs.2, ht.1]⟩
    norm_cast at h1
    obtain rfl : m = 0 := by omega
    simpa using hst
  · rw [← hγc]
    refine Surjective.range_comp (g := γ) fun θ => ?_
    obtain ⟨x, hx⟩ := Circle.exp_surjective θ
    exact ⟨x / (2 * π), by rw [← hx, mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩

end Canon.Sutured.Piece

end
