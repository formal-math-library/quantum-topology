/-
Tests for parallel spheres.
-/
import Canon.Manifold3.ParallelSpheres
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Separation.Hausdorff

/-!
# Tests for `Manifold3.AreParallelSpheres`

Concentric round spheres of `ℝ³` and two levels of `S² × ℝ` are parallel; two spheres of `ℝ³`
outside each other are not, nor is a sphere parallel to itself, nor are spheres in different
components.  The relation is symmetric and is preserved by embeddings, and parallel sets are
disjoint compact copies of the 2-sphere.
-/

namespace Manifold3.ParallelSpheresSanity

open Topology Metric Set

/-- Euclidean space of dimension three. -/
abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit 2-sphere. -/
abbrev S₂ : Type := sphere (0 : E₃) 1

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- Parallel spheres are parallel in the other order. -/
theorem symm {S S' : Set M} (h : AreParallelSpheres S S') : AreParallelSpheres S' S := by
  obtain ⟨g, hg, h0, h1⟩ := h
  exact ⟨g ∘ ((Homeomorph.refl S₂).prodCongr unitInterval.symmHomeomorph),
    hg.comp (Homeomorph.isEmbedding _), by simpa using h1, by simpa using h0⟩

/-- Parallel spheres are disjoint. -/
theorem disjoint {S S' : Set M} (h : AreParallelSpheres S S') : Disjoint S S' := by
  obtain ⟨g, hg, rfl, rfl⟩ := h
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact zero_ne_one (α := unitInterval) (congrArg Prod.snd (hg.injective hy.symm))

/-- Each of two parallel spheres is a copy of the 2-sphere. -/
theorem nonempty_homeomorph_sphere {S S' : Set M} (h : AreParallelSpheres S S') :
    Nonempty (S₂ ≃ₜ S) ∧ Nonempty (S₂ ≃ₜ S') := by
  obtain ⟨g, hg, rfl, rfl⟩ := h
  have key : ∀ t : unitInterval, IsEmbedding fun x : S₂ => g (x, t) := fun t =>
    hg.comp (.of_comp (by fun_prop) continuous_fst .id)
  exact ⟨⟨(key 0).toHomeomorph⟩, ⟨(key 1).toHomeomorph⟩⟩

/-- The point `(1, 0, 0)` of the 2-sphere. -/
noncomputable def pole : S₂ := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- Parallel spheres are not empty. -/
theorem nonempty {S S' : Set M} (h : AreParallelSpheres S S') : S.Nonempty ∧ S'.Nonempty := by
  obtain ⟨g, -, rfl, rfl⟩ := h
  exact ⟨⟨_, pole, rfl⟩, ⟨_, pole, rfl⟩⟩

/-- No set is parallel to itself. -/
theorem not_self (S : Set M) : ¬ AreParallelSpheres S S := fun h => by
  obtain ⟨x, hx⟩ := (nonempty h).1
  exact Set.disjoint_left.1 (disjoint h) hx hx

/-- An embedding carries parallel spheres to parallel spheres. -/
theorem image {S S' : Set M} (h : AreParallelSpheres S S') {e : M → N} (he : IsEmbedding e) :
    AreParallelSpheres (e '' S) (e '' S') := by
  obtain ⟨g, hg, rfl, rfl⟩ := h
  exact ⟨e ∘ g, he.comp hg, by rw [← Set.range_comp]; rfl, by rw [← Set.range_comp]; rfl⟩

/-- Two levels of `S² × ℝ` are parallel. -/
theorem areParallelSpheres_levels :
    AreParallelSpheres (univ ×ˢ ({0} : Set ℝ) : Set (S₂ × ℝ)) (univ ×ˢ ({1} : Set ℝ)) := by
  refine ⟨Prod.map id Subtype.val, IsEmbedding.id.prodMap IsEmbedding.subtypeVal, ?_, ?_⟩ <;>
  · ext ⟨x, t⟩
    simp [eq_comm]

/-- Concentric round spheres of radii one and two in `ℝ³` are parallel. -/
theorem areParallelSpheres_concentric :
    AreParallelSpheres (sphere (0 : E₃) 1) (sphere (0 : E₃) 2) := by
  let g : S₂ × unitInterval → E₃ := fun p => (1 + (p.2 : ℝ)) • (p.1 : E₃)
  have hn : ∀ p, ‖g p‖ = 1 + (p.2 : ℝ) := fun p => by
    have := p.2.2.1
    simp [g, norm_smul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + (p.2 : ℝ))]
  have hinj : Function.Injective g := by
    intro p q hpq
    have ht : p.2 = q.2 := Subtype.ext (by simpa [hn] using congrArg norm hpq)
    refine Prod.ext (Subtype.ext ?_) ht
    simp only [g, ← ht] at hpq
    exact smul_right_injective E₃ (by have := p.2.2.1; linarith : (1 : ℝ) + (p.2 : ℝ) ≠ 0) hpq
  refine ⟨g, (Continuous.isClosedEmbedding (by fun_prop) hinj).isEmbedding, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      simp [hn]
    · intro hy
      exact ⟨⟨y, hy⟩, by simp [g]⟩
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      rw [mem_sphere_zero_iff_norm, hn]
      norm_num
    · intro hy
      rw [mem_sphere_zero_iff_norm] at hy
      refine ⟨⟨(2 : ℝ)⁻¹ • y, by simp [norm_smul, hy]⟩, ?_⟩
      simp only [g, Set.Icc.coe_one, smul_smul]
      norm_num

/-- Spheres in different components are not parallel. -/
theorem not_areParallelSpheres_of_isClopen {U : Set M} (hU : IsClopen U) {S S' : Set M}
    (hS : S ⊆ U) (hS' : S' ⊆ Uᶜ) : ¬ AreParallelSpheres S S' := by
  intro h
  obtain ⟨g, hg, rfl, rfl⟩ := h
  have hsub : PreconnectedSpace S₂ := Subtype.preconnectedSpace <| by
    refine isPreconnected_sphere ?_ _ _
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have := (isPreconnected_range hg.continuous).subset_isClopen hU
    ⟨_, ⟨(pole, 0), rfl⟩, hS ⟨pole, rfl⟩⟩
  exact hS' ⟨pole, rfl⟩ (this ⟨(pole, 1), rfl⟩)

/-- Two unit spheres of `ℝ³` with centres at distance three are not parallel: a product region
between them would be a bounded open set, closed in the complement of the spheres, and could be
neither inside one of the spheres nor outside both. -/
theorem not_areParallelSpheres_apart :
    ¬ AreParallelSpheres (sphere (0 : E₃) 1) (sphere (EuclideanSpace.single 0 3) 1) := by
  rintro ⟨g, hg, h0, h1⟩
  set c : E₃ := EuclideanSpace.single 0 3 with hc
  have hS : PreconnectedSpace S₂ := Subtype.preconnectedSpace <| by
    refine isPreconnected_sphere ?_ _ _
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  let T : Set unitInterval := {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1}
  let R : Set E₃ := g '' (univ ×ˢ T)
  -- the open region is open in space
  have hRo : IsOpen R := by
    let U : Set E₃ := {y | 1 < ‖y‖ ∧ ‖y‖ < 2}
    have hU : IsOpen U :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    let f : E₃ → E₃ := fun y => g (if hy : y = 0 then pole else ⟨‖y‖⁻¹ • y, by simp [norm_smul, hy]⟩,
      Set.projIcc 0 1 zero_le_one (‖y‖ - 1))
    have hne : ∀ y ∈ U, y ≠ 0 := fun y hy => norm_pos_iff.1 (zero_lt_one.trans hy.1)
    have hf : ContinuousOn f U := by
      refine hg.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
      · rw [continuousOn_iff_continuous_domRestrict,
          IsInducing.subtypeVal.continuous_iff]
        refine Continuous.congr (f := fun y : U => ‖(y : E₃)‖⁻¹ • (y : E₃)) ?_ fun y => ?_
        · exact (continuous_subtype_val.norm.inv₀ fun y => norm_ne_zero_iff.2 (hne y y.2)).smul
            continuous_subtype_val
        · simp [Set.domRestrict, hne y y.2]
      · exact (continuous_projIcc.comp (by fun_prop)).continuousOn
    have hi : InjOn f U := by
      intro y hy z hz h
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hg.injective h)
      simp only [dif_neg (hne y hy), dif_neg (hne z hz), Subtype.mk.injEq] at e1
      have hmem : ∀ w ∈ U, ‖w‖ - 1 ∈ Icc (0 : ℝ) 1 := fun w hw =>
        ⟨by linarith [hw.1], by linarith [hw.2]⟩
      simp only [projIcc_of_mem _ (hmem y hy), projIcc_of_mem _ (hmem z hz),
        Subtype.mk.injEq, sub_left_inj] at e2
      rw [← e2] at e1
      exact smul_right_injective E₃ (inv_ne_zero (norm_ne_zero_iff.2 (hne y hy))) e1
    suffices R = f '' U from this ▸ Brouwer.isOpen_image_of_injOn hU hf hi
    ext z
    constructor
    · rintro ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
      have hx : ‖(x : E₃)‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
      have hn : ‖(1 + (t : ℝ)) • (x : E₃)‖ = 1 + t := by
        rw [norm_smul, hx, mul_one, Real.norm_of_nonneg (by linarith [ht.1])]
      have hmem : (1 + (t : ℝ)) • (x : E₃) ∈ U :=
        ⟨by rw [hn]; linarith [ht.1], by rw [hn]; linarith [ht.2]⟩
      refine ⟨_, hmem, congrArg g (Prod.ext ?_ ?_)⟩
      · apply Subtype.ext
        simp only [dif_neg (hne _ hmem), hn, smul_smul]
        rw [inv_mul_cancel₀ (by linarith [ht.1]), one_smul]
      · simp only [hn, add_sub_cancel_left]
        exact projIcc_val _ t
    · rintro ⟨y, hy, rfl⟩
      refine ⟨_, ⟨mem_univ _, ?_⟩, rfl⟩
      show 0 < (projIcc 0 1 zero_le_one (‖y‖ - 1) : ℝ) ∧ _
      rw [projIcc_of_mem _ ⟨by linarith [hy.1], by linarith [hy.2]⟩]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  -- it is connected
  have hRc : IsPreconnected R := by
    refine (isPreconnected_univ.prod ?_).image _ hg.continuous.continuousOn
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    convert isPreconnected_Ioo (a := (0 : ℝ)) (b := 1) using 1
    ext t
    exact ⟨fun ⟨s, hs, h⟩ => h ▸ hs, fun ht => ⟨⟨t, ht.1.le, ht.2.le⟩, ht, rfl⟩⟩
  have hK : IsCompact (range g) := isCompact_range hg.continuous
  -- it is the part of the closed region off the two spheres
  have hR : R = range g \ (sphere 0 1 ∪ sphere c 1) := by
    ext z
    constructor
    · rintro ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
      refine ⟨⟨_, rfl⟩, ?_⟩
      rintro (hx' | hx')
      · obtain ⟨x', hx'⟩ := h0.symm.subset hx'
        exact ht.1.ne (congrArg Subtype.val (congrArg Prod.snd (hg.injective hx')))
      · obtain ⟨x', hx'⟩ := h1.symm.subset hx'
        exact ht.2.ne' (congrArg Subtype.val (congrArg Prod.snd (hg.injective hx')))
    · rintro ⟨⟨⟨x, t⟩, rfl⟩, hz⟩
      refine ⟨(x, t), ⟨mem_univ _, t.2.1.lt_of_ne ?_, t.2.2.lt_of_ne ?_⟩, rfl⟩
      · intro h
        have : t = 0 := Subtype.ext h.symm
        exact hz (Or.inl (h0.subset ⟨x, by rw [this]⟩))
      · intro h
        have : t = 1 := Subtype.ext h
        exact hz (Or.inr (h1.subset ⟨x, by rw [this]⟩))
  have hcl : range g ⊆ closure R := by
    rintro _ ⟨⟨x, t⟩, rfl⟩
    refine image_closure_subset_closure_image hg.continuous ⟨(x, t), ?_, rfl⟩
    rw [closure_prod_eq, closure_univ]
    refine ⟨mem_univ _, ?_⟩
    rw [closure_subtype]
    have : Subtype.val '' T = Ioo (0 : ℝ) 1 := by
      ext s
      exact ⟨fun ⟨u, hu, h⟩ => h ▸ hu, fun hs => ⟨⟨s, hs.1.le, hs.2.le⟩, hs, rfl⟩⟩
    rw [this, closure_Ioo zero_ne_one]
    exact t.2
  have hcn : ‖c‖ = 3 := by simp [hc]
  -- no point of it is in either ball
  have key : ∀ z ∈ R, 1 < ‖z‖ ∧ 1 < ‖z - c‖ := by
    intro z hz
    rw [hR] at hz
    have hz' := hz.2
    simp only [mem_union, mem_sphere_iff_norm, sub_zero, not_or] at hz'
    constructor
    · by_contra hlt
      have hin : R ⊆ ball 0 1 := by
        refine hRc.subset_left_of_subset_union isOpen_ball
          (isClosed_closedBall (x := (0 : E₃)) (ε := 1)).isOpen_compl ?_ ?_
          ⟨z, hR ▸ hz, mem_ball_zero_iff.2 ((not_lt.1 hlt).lt_of_ne hz'.1)⟩
        · exact Set.disjoint_left.2 fun w hw hw' => hw' (ball_subset_closedBall hw)
        · intro w hw
          rw [hR] at hw
          rcases lt_trichotomy ‖w‖ 1 with h | h | h
          · exact Or.inl (mem_ball_zero_iff.2 h)
          · exact absurd (Or.inl (mem_sphere_zero_iff_norm.2 h)) hw.2
          · exact Or.inr fun h' => (mem_closedBall_zero_iff.1 h').not_gt h
      have hmem : c + EuclideanSpace.single 0 1 ∈ range g := by
        have : c + EuclideanSpace.single 0 1 ∈ sphere c 1 := by simp
        rw [← h1] at this
        obtain ⟨x, hx⟩ := this
        exact ⟨_, hx⟩
      have := (closure_mono hin).trans closure_ball_subset_closedBall (hcl hmem)
      rw [mem_closedBall_zero_iff, hc, ← PiLp.single_add] at this
      norm_num at this
    · by_contra hlt
      have hin : R ⊆ ball c 1 := by
        refine hRc.subset_left_of_subset_union isOpen_ball
          (isClosed_closedBall (x := c) (ε := 1)).isOpen_compl ?_ ?_
          ⟨z, hR ▸ hz, mem_ball_iff_norm.2 ((not_lt.1 hlt).lt_of_ne hz'.2)⟩
        · exact Set.disjoint_left.2 fun w hw hw' => hw' (ball_subset_closedBall hw)
        · intro w hw
          rw [hR] at hw
          rcases lt_trichotomy ‖w - c‖ 1 with h | h | h
          · exact Or.inl (mem_ball_iff_norm.2 h)
          · exact absurd (Or.inr (mem_sphere_iff_norm.2 h)) hw.2
          · exact Or.inr fun h' => (mem_closedBall_iff_norm.1 h').not_gt h
      have hmem : -(EuclideanSpace.single 0 1 : E₃) ∈ range g := by
        have : -(EuclideanSpace.single 0 1 : E₃) ∈ sphere (0 : E₃) 1 := by simp
        rw [← h0] at this
        obtain ⟨x, hx⟩ := this
        exact ⟨_, hx⟩
      have := (closure_mono hin).trans closure_ball_subset_closedBall (hcl hmem)
      rw [mem_closedBall_iff_norm, hc, ← neg_add', norm_neg, ← PiLp.single_add] at this
      norm_num at this
  -- a ray from a point of it avoids both balls and stays in it
  obtain ⟨z, hz⟩ : R.Nonempty :=
    ⟨_, (pole, ⟨1 / 2, by norm_num, by norm_num⟩), ⟨mem_univ _, by norm_num, by norm_num⟩, rfl⟩
  obtain ⟨hz0, hzc⟩ := key z hz
  obtain ⟨v, hv0, hvz, hvc⟩ : ∃ v : E₃, v ≠ 0 ∧ 0 ≤ inner ℝ z v ∧ inner ℝ c v = 0 := by
    by_cases h : z - z 0 • EuclideanSpace.single 0 1 = 0
    · refine ⟨EuclideanSpace.single 1 1, by simp, ?_, by simp [hc, EuclideanSpace.inner_single_left]⟩
      have := congrArg (fun w : E₃ => w 1) h
      simp at this
      simp [EuclideanSpace.inner_single_right, this]
    · refine ⟨_, h, ?_, ?_⟩
      · simp [PiLp.inner_apply, Fin.sum_univ_three]
        nlinarith [sq_nonneg (z 1), sq_nonneg (z 2)]
      · simp [hc, PiLp.inner_apply]
  have hgrow : ∀ t : ℝ, 0 ≤ t → ‖z‖ ≤ ‖z + t • v‖ ∧ ‖z - c‖ ≤ ‖z + t • v - c‖ := by
    intro t ht
    constructor
    · refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      rw [norm_add_sq_real, inner_smul_right]
      nlinarith [sq_nonneg ‖t • v‖, mul_nonneg ht hvz]
    · refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      rw [add_sub_right_comm, norm_add_sq_real, inner_smul_right, inner_sub_left, hvc, sub_zero]
      nlinarith [sq_nonneg ‖t • v‖, mul_nonneg ht hvz]
  let ray : Set E₃ := (fun t : ℝ => z + t • v) '' Ici 0
  have hray : ray ⊆ range g := by
    have hpre : IsPreconnected ray := isPreconnected_Ici.image _ (by fun_prop)
    have hsu : (ray ∩ R).Nonempty := ⟨z, ⟨0, Set.self_mem_Ici, by simp⟩, hz⟩
    refine (IsPreconnected.subset_left_of_subset_union hRo hK.isClosed.isOpen_compl
      (Set.disjoint_left.2 fun w hw hw' => hw' (image_subset_range _ _ hw)) ?_ hsu hpre).trans
      (image_subset_range _ _)
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨a, b⟩ := hgrow t ht
    by_cases hw : z + t • v ∈ range g
    · left
      rw [hR]
      refine ⟨hw, ?_⟩
      simp only [mem_union, mem_sphere_iff_norm, sub_zero]
      rintro (h | h) <;> linarith
    · exact Or.inr hw
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hB0 : ‖z‖ ≤ B := hB z ((hR ▸ hz : z ∈ range g \ _).1)
  set t : ℝ := (B + ‖z‖ + 1) / ‖v‖ with ht
  have htn : 0 ≤ t := div_nonneg (by linarith [norm_nonneg z]) hvpos.le
  have h2 := hB (z + t • v) (hray ⟨t, htn, rfl⟩)
  have h3 : ‖t • v‖ ≤ ‖z + t • v‖ + ‖z‖ := by
    simpa using norm_sub_le (z + t • v) z
  rw [norm_smul, Real.norm_of_nonneg htn, ht, div_mul_cancel₀ _ hvpos.ne'] at h3
  linarith

end Manifold3.ParallelSpheresSanity
