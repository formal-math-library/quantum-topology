import Canon.Lemmas.Schoenflies.Sides
import Canon.Lemmas.Schoenflies.Unbounded
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Topology.LocalAtTarget
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The two sides of a bicollared sphere in the sphere

A bicollar of a sphere in `Sⁿ`, `n ≥ 2`, is an open embedding `c` of `Sⁿ⁻¹ × ℝ` in `Sⁿ`.  Brown's
theorem in the form used for decomposition spaces: `c (Sⁿ⁻¹ × 0)` cuts `Sⁿ` into two closed balls
whose parametrisations both extend `s ↦ c (s, 0)`.

The proof uses only the unbounded side in Euclidean space: seen from a point of one side by
stereographic projection, that side is an embedded exterior of the unit ball, and an inversion
fills it in at infinity.

* `TopologicalFour.exists_closedBall_side`: the side containing a point whose complement is a
  copy of the model space.
* `TopologicalFour.exists_sides_of_notMem_range`: the two sides;
* `TopologicalFour.exists_closedBalls_of_bicollar`: both sides in a compact space that is a
  one-point compactification of the model space at each of its points.
* `TopologicalFour.exists_closedBalls_preimage`: both sides of the preimage of a coordinate sphere
  over which a map is one to one;
* `TopologicalFour.exists_closedBalls_of_bicollar_sphere`: both sides in `Sⁿ`.
-/

open Set Metric Topology Schoenflies

namespace TopologicalFour

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [T2Space M] [CompactSpace M]

open Classical in
/-- Let `p` have complement a copy of `E` in a compact space, let `c` be a bicollared sphere
missing `p`, and let `B` be its closed side containing `p`.  Then `B`, with the adjacent half of
the band, is a closed ball whose parametrisation extends that of the sphere. -/
theorem exists_closedBall_side [ProperSpace E] [Nontrivial E] {σ : E → M}
    (hσ : IsOpenEmbedding σ) {p : M} (hσp : range σ = {p}ᶜ) {c : sphere (0 : E) 1 × ℝ → M}
    (hc : IsOpenEmbedding c) (hp : p ∉ range c) {A B : Set M} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) (hcover : A ∪ B = (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ)
    (hcA : c '' (univ ×ˢ Iic (-1 : ℝ)) ⊆ A) (hcB : c '' (univ ×ˢ Ici (1 : ℝ)) ⊆ B)
    (hpB : p ∈ B) :
    ∃ f : closedBall (0 : E) 1 → M, IsEmbedding f ∧
      range f = B ∪ c '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ s : sphere (0 : E) 1, f ⟨s, sphere_subset_closedBall s.2⟩ = c (s, 0) := by
  have hlift : ∀ q, ∃ x, σ x = c q := fun q =>
    (show c q ∈ range σ by rw [hσp]; exact fun h => hp ⟨q, h⟩)
  choose c₀ hc₀ using hlift
  obtain rfl : σ ∘ c₀ = c := funext hc₀
  have hc₀e : IsOpenEmbedding c₀ := hσ.of_comp c₀ hc
  have hpre : ∀ X, σ ⁻¹' (σ ∘ c₀ '' X) = c₀ '' X := fun X => by
    rw [image_comp, hσ.injective.preimage_image]
  have hA₀ : Bornology.IsBounded (σ ⁻¹' A) :=
    ((hσ.isInducing.isCompact_preimage' hA.isCompact fun x hx => by
      rw [hσp]; exact fun h => disjoint_left.1 hAB hx (h ▸ hpB))).isBounded
  have hcover₀ : σ ⁻¹' A ∪ σ ⁻¹' B = (c₀ '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ := by
    rw [← preimage_union, hcover, preimage_compl, hpre]
  obtain ⟨e, he, her, hes⟩ := exists_isClosedEmbedding_of_unbounded_side hc₀e
    (hA.preimage hσ.continuous) (hB.preimage hσ.continuous) (hAB.preimage σ) hcover₀
    ((hpre _).ge.trans (preimage_mono hcA)) ((hpre _).ge.trans (preimage_mono hcB)) hA₀
  -- the exterior, with everything nearer to the centre sent to `p`
  set g : E → M := fun z => if h : 1 ≤ ‖z‖ then σ (e ⟨z, h⟩) else p with hg
  have hge : ∀ z (h : 1 ≤ ‖z‖), g z = σ (e ⟨z, h⟩) := fun z h => dif_pos h
  have hgc : ContinuousOn g {z | 1 ≤ ‖z‖} := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have : ({z : E | 1 ≤ ‖z‖}).domRestrict g = σ ∘ e :=
      funext fun z : {z : E // 1 ≤ ‖z‖} => hge z.1 z.2
    rw [this]
    exact hσ.continuous.comp he.continuous
  have hout : ∀ y : E, y ≠ 0 → ‖y‖ ≤ 1 → 1 ≤ ‖unitInversion 0 y‖ := fun y hy hy1 => by
    rw [← sub_zero (unitInversion 0 y), norm_unitInversion_sub, sub_zero]
    exact (one_le_inv₀ (norm_pos_iff.2 hy)).2 hy1
  set F : E → M := g ∘ unitInversion 0 with hF
  have hF0 : F 0 = p := by simp [hF, hg, unitInversion_center]
  have hFne : ∀ y : E, y ≠ 0 → ‖y‖ ≤ 1 → F y ≠ p := fun y hy hy1 h => by
    have : F y ∈ range σ := ⟨_, (hge _ (hout y hy hy1)).symm⟩
    rw [hσp] at this
    exact this h
  have hcont : ContinuousOn F (closedBall 0 1) := by
    intro y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [ContinuousWithinAt, hF0]
      intro U hU
      obtain ⟨U', hU'U, hU'o, hpU'⟩ := mem_nhds_iff.1 hU
      have hK : IsCompact (σ ⁻¹' U'ᶜ) :=
        hσ.isInducing.isCompact_preimage' hU'o.isClosed_compl.isCompact fun x hx => by
          rw [hσp]; exact fun h => hx (h ▸ hpU')
      obtain ⟨R, hR1, hR⟩ := ((he.isCompact_preimage hK).image
        continuous_subtype_val).isBounded.subset_closedBall_lt 1 (0 : E)
      rw [Filter.mem_map]
      refine mem_nhdsWithin.2 ⟨ball 0 R⁻¹, isOpen_ball,
        mem_ball_self (inv_pos.2 (zero_lt_one.trans hR1)), fun z hz => hU'U ?_⟩
      rcases eq_or_ne z 0 with rfl | hz0
      · rwa [hF0]
      · by_contra hzU
        have hz1 := hout z hz0 (mem_closedBall_zero_iff.1 hz.2)
        rw [hF, Function.comp_apply, hge _ hz1] at hzU
        have h := mem_closedBall_zero_iff.1 (hR ⟨⟨_, hz1⟩, hzU, rfl⟩)
        simp only at h
        rw [← sub_zero (unitInversion 0 z), norm_unitInversion_sub, sub_zero,
          inv_le_comm₀ (norm_pos_iff.2 hz0) (zero_lt_one.trans hR1)] at h
        exact absurd h (not_le.2 (mem_ball_zero_iff.1 hz.1))
    · have h1 : ContinuousWithinAt F (closedBall 0 1 \ {0}) y :=
        (hgc.comp ((continuousOn_unitInversion 0).mono fun z hz => hz.2)
          fun z hz => hout z hz.2 (mem_closedBall_zero_iff.1 hz.1)) y ⟨hy, hy0⟩
      exact h1.mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hy0))
  have hinj : InjOn F (closedBall 0 1) := by
    intro x hx y hy hxy
    rw [mem_closedBall_zero_iff] at hx hy
    rcases eq_or_ne x 0 with rfl | hx0 <;> rcases eq_or_ne y 0 with rfl | hy0
    · rfl
    · exact absurd (hxy.symm.trans hF0) (hFne y hy0 hy)
    · exact absurd (hxy.trans hF0) (hFne x hx0 hx)
    · rw [hF, Function.comp_apply, Function.comp_apply, hge _ (hout x hx0 hx),
        hge _ (hout y hy0 hy)] at hxy
      exact (unitInversion_involutive 0).injective
        (congrArg Subtype.val (he.injective (hσ.injective hxy)))
  refine ⟨(closedBall (0 : E) 1).domRestrict F,
    ((continuousOn_iff_continuous_domRestrict.1 hcont).isClosedEmbedding
      (injOn_iff_injective.1 hinj)).isEmbedding, ?_, fun s => ?_⟩
  · rw [range_domRestrict]
    apply Subset.antisymm
    · rintro - ⟨y, hy, rfl⟩
      rcases eq_or_ne y 0 with rfl | hy0
      · exact Or.inl (hF0.symm ▸ hpB)
      · rw [hF, Function.comp_apply, hge _ (hout y hy0 (mem_closedBall_zero_iff.1 hy))]
        have := mem_range_self (f := e) ⟨_, hout y hy0 (mem_closedBall_zero_iff.1 hy)⟩
        rw [her, ← hpre] at this
        exact this
    · intro m hm
      rcases eq_or_ne m p with rfl | hmp
      · exact ⟨0, mem_closedBall_self zero_le_one, hF0⟩
      · obtain ⟨x, rfl⟩ : m ∈ range σ := by rw [hσp]; exact hmp
        obtain ⟨⟨z, hz⟩, rfl⟩ : x ∈ range e := by rw [her, ← hpre]; exact hm
        refine ⟨unitInversion 0 z, mem_closedBall_zero_iff.2 ?_, ?_⟩
        · rw [← sub_zero (unitInversion 0 z), norm_unitInversion_sub, sub_zero]
          exact inv_le_one_of_one_le₀ hz
        · rw [hF, Function.comp_apply, unitInversion_involutive 0 z, hge z hz]
  · have hs : ‖(s : E)‖ = 1 := norm_eq_of_mem_sphere s
    have hI : unitInversion 0 (s : E) = s := unitInversion_of_norm_eq_one (by rwa [sub_zero])
    show g (unitInversion 0 (s : E)) = σ (c₀ (s, 0))
    rw [hI, hge _ hs.ge, hes _ hs]

omit [CompactSpace M] in
/-- The two sides of a bicollared sphere in a compact space, seen from a point off the collar
whose complement is a copy of the model space. -/
theorem exists_sides_of_notMem_range [ProperSpace E] (h : 1 < Module.rank ℝ E) {σ : E → M}
    (hσ : IsOpenEmbedding σ) {p : M} (hσp : range σ = {p}ᶜ) {c : sphere (0 : E) 1 × ℝ → M}
    (hc : IsOpenEmbedding c) (hp : p ∉ range c) :
    ∃ A B : Set M, IsClosed A ∧ IsClosed B ∧ Disjoint A B ∧
      A ∪ B = (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ ∧
      c '' (univ ×ˢ Iic (-1 : ℝ)) ⊆ A ∧ c '' (univ ×ˢ Ici (1 : ℝ)) ⊆ B := by
  have hlift : ∀ q, ∃ x, σ x = c q := fun q =>
    (show c q ∈ range σ by rw [hσp]; exact fun h => hp ⟨q, h⟩)
  choose c₀ hc₀ using hlift
  have hc₀c : σ ∘ c₀ = c := funext hc₀
  have hc₀e : IsOpenEmbedding c₀ := hσ.of_comp c₀ (hc₀c ▸ hc)
  obtain ⟨A₀, B₀, hA₀, hB₀, hAB₀, hcov₀, hcA₀, hcB₀, hbdd⟩ := exists_sides h hc₀e
  have hdata : ∀ X Y : Set E, IsClosed Y → Bornology.IsBounded X → IsClosed X → Disjoint X Y →
      IsClosed (σ '' X) ∧ IsClosed ((σ '' Yᶜ)ᶜ) ∧ Disjoint (σ '' X) (σ '' Yᶜ)ᶜ ∧
        σ '' X ∪ (σ '' Yᶜ)ᶜ = (σ '' (X ∪ Y)ᶜ)ᶜ ∧ σ '' Y ⊆ (σ '' Yᶜ)ᶜ := by
    intro X Y hY hXb hX hXY
    refine ⟨((Metric.isCompact_of_isClosed_isBounded hX hXb).image hσ.continuous).isClosed,
      (hσ.isOpenMap _ hY.isOpen_compl).isClosed_compl, disjoint_compl_right.mono_left
        (image_mono hXY.subset_compl_right), ?_, ?_⟩
    · rw [compl_union, image_inter hσ.injective, compl_inter, image_compl_eq_range_sdiff_image
        hσ.injective (s := X), compl_sdiff]
      ext m
      simp only [mem_union, mem_compl_iff]
      by_cases hm : m ∈ range σ
      · simp [hm]
      · have h1 : m ∉ σ '' Yᶜ := fun h => hm (image_subset_range _ _ h)
        simp [h1]
    · exact disjoint_left.1 ((disjoint_compl_right (a := Y)).image hσ.injective.injOn
        (subset_univ _) (subset_univ _))
  have hband : ∀ X Y : Set E, X ∪ Y = (c₀ '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ →
      (σ '' (X ∪ Y)ᶜ)ᶜ = (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ := fun X Y hXY => by
    rw [hXY, compl_compl, ← hc₀c, image_comp]
  rw [← hc₀c]
  simp only [image_comp σ c₀]
  rcases hbdd with hb | hb
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hdata A₀ B₀ hB₀ hb hA₀ hAB₀
    exact ⟨_, _, h1, h2, h3, by rw [h4, hband _ _ hcov₀, ← hc₀c, image_comp],
      image_mono hcA₀, (image_mono hcB₀).trans h5⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hdata B₀ A₀ hA₀ hb hB₀ hAB₀.symm
    exact ⟨_, _, h2, h1, h3.symm,
      by rw [union_comm, h4, hband _ _ ((union_comm _ _).trans hcov₀), ← hc₀c, image_comp],
      (image_mono hcA₀).trans h5, image_mono hcB₀⟩

/-- Brown's theorem in a compact space in which the complement of every point is a copy of `E`: a
bicollared sphere cuts the space into two closed balls, each parametrised so as to agree with
`s ↦ c (s, 0)` on the unit sphere. -/
theorem exists_closedBalls_of_bicollar [ProperSpace E] (h : 1 < Module.rank ℝ E)
    (hM : ∀ p : M, ∃ σ : E → M, IsOpenEmbedding σ ∧ range σ = {p}ᶜ)
    {c : sphere (0 : E) 1 × ℝ → M} (hc : IsOpenEmbedding c) :
    ∃ f g : closedBall (0 : E) 1 → M, IsEmbedding f ∧ IsEmbedding g ∧
      (∀ s : sphere (0 : E) 1, f ⟨s, sphere_subset_closedBall s.2⟩ = c (s, 0)) ∧
      (∀ s : sphere (0 : E) 1, g ⟨s, sphere_subset_closedBall s.2⟩ = c (s, 0)) ∧
      range f ∪ range g = univ ∧ range f ∩ range g = range (fun s => c (s, 0)) ∧
      c '' (univ ×ˢ Iic 0) ⊆ range f ∧ c '' (univ ×ˢ Ici 0) ⊆ range g := by
  have : Nontrivial E := rank_pos_iff_nontrivial.mp (zero_lt_one.trans h)
  have hS : IsConnected (sphere (0 : E) 1) := isConnected_sphere h 0 zero_le_one
  have : ConnectedSpace (sphere (0 : E) 1) := isConnected_iff_connectedSpace.mp hS
  obtain ⟨s₀⟩ : Nonempty (sphere (0 : E) 1) := inferInstance
  -- the collar narrowed to a bounded part of itself
  set φ : ℝ → ℝ := fun t => OpenPartialHomeomorph.univUnitBall (E := ℝ) t with hφ
  have hφe : IsOpenEmbedding φ :=
    (OpenPartialHomeomorph.univUnitBall (E := ℝ)).isOpenEmbedding rfl
  have hφlt : ∀ t, -1 < φ t ∧ φ t < 1 := fun t => by
    have h := (OpenPartialHomeomorph.univUnitBall (E := ℝ)).map_source (x := t) (mem_univ t)
    rw [OpenPartialHomeomorph.univUnitBall_target, mem_ball_zero_iff, Real.norm_eq_abs] at h
    exact abs_lt.1 h
  have hφ0 : φ 0 = 0 := OpenPartialHomeomorph.univUnitBall_apply_zero
  set c' : sphere (0 : E) 1 × ℝ → M := c ∘ Prod.map id φ with hc'
  have hc'e : IsOpenEmbedding c' := hc.comp (IsOpenEmbedding.id.prodMap hφe)
  have hmiss : ∀ t : ℝ, (t ≤ -1 ∨ 1 ≤ t) → ∀ s, c (s, t) ∉ range c' := by
    rintro t ht s ⟨⟨s', t'⟩, he⟩
    have h := congrArg Prod.snd (hc.injective he)
    simp only [Prod.map_snd] at h
    have := hφlt t'
    rcases ht with ht | ht <;> linarith
  -- the sides, found by looking from a point off the narrowed collar
  obtain ⟨σ, hσ, hσp⟩ := hM (c (s₀, 2))
  obtain ⟨A, B, hA, hB, hAB, hcov, hcA, hcB⟩ :=
    exists_sides_of_notMem_range h hσ hσp hc'e (hmiss 2 (Or.inr one_le_two) s₀)
  -- both halves of the collar stay on their sides
  have hval : ∀ (s : sphere (0 : E) 1) t, c' (s, t) = c (s, φ t) := fun _ _ => rfl
  have hbandmem : ∀ s t, (t ≤ φ (-1) ∨ φ 1 ≤ t) → c (s, t) ∈ A ∪ B := by
    intro s t ht
    rw [hcov]
    rintro ⟨⟨s', t'⟩, ⟨-, h1, h2⟩, he⟩
    rw [hval] at he
    have he' := congrArg Prod.snd (hc.injective he)
    have hmono : StrictMono φ := by
      rw [hφ]
      exact hφe.continuous.strictMono_of_inj hφe.injective |>.resolve_right fun h => by
        refine (h (zero_lt_one (α := ℝ))).not_gt ?_
        simp only [hφ, OpenPartialHomeomorph.univUnitBall_apply, smul_eq_mul, mul_zero]
        positivity
    have := hmono h1
    have := hmono h2
    simp only at he'
    rcases ht with ht | ht <;> linarith
  have hconn : ∀ T : Set ℝ, IsPreconnected T → (∀ t ∈ T, t ≤ φ (-1) ∨ φ 1 ≤ t) →
      c '' (univ ×ˢ T) ⊆ A ∨ c '' (univ ×ˢ T) ⊆ B := fun T hT hTout =>
    isPreconnected_iff_subset_of_disjoint_closed.mp
      ((isPreconnected_univ.prod hT).image c hc.continuous.continuousOn) A B hA hB
      (by rintro - ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩; exact hbandmem s t (hTout t ht))
      (by rw [hAB.inter_eq, inter_empty])
  have hlow : c '' (univ ×ˢ Iic (φ (-1))) ⊆ A :=
    (hconn _ isPreconnected_Iic fun t ht => Or.inl ht).resolve_right fun h =>
      disjoint_left.1 hAB (hcA ⟨(s₀, -1), ⟨mem_univ _, le_refl (-1 : ℝ)⟩, rfl⟩)
        (h ⟨(s₀, φ (-1)), ⟨mem_univ _, le_refl (φ (-1))⟩, rfl⟩)
  have hhigh : c '' (univ ×ˢ Ici (φ 1)) ⊆ B :=
    (hconn _ isPreconnected_Ici fun t ht => Or.inr ht).resolve_left fun h =>
      disjoint_left.1 hAB (h ⟨(s₀, φ 1), ⟨mem_univ _, le_refl (φ 1)⟩, rfl⟩)
        (hcB ⟨(s₀, 1), ⟨mem_univ _, le_refl (1 : ℝ)⟩, rfl⟩)
  obtain ⟨σ', hσ', hσp'⟩ := hM (c (s₀, -2))
  obtain ⟨g, hg, hgr, hgs⟩ := exists_closedBall_side hσ hσp hc'e (hmiss 2 (Or.inr one_le_two) s₀)
    hA hB hAB hcov hcA hcB (hhigh ⟨(s₀, 2), ⟨mem_univ _, by
      show φ 1 ≤ 2; linarith [(hφlt 1).2]⟩, rfl⟩)
  obtain ⟨f, hf, hfr, hfs⟩ := exists_closedBall_side (c := fun q => c' (q.1, -q.2)) hσ' hσp'
    (hc'e.comp ((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding)
    (by rintro ⟨q, hq⟩; exact hmiss (-2) (Or.inl (by norm_num)) s₀ ⟨_, hq⟩) hB hA hAB.symm
    (by
      rw [union_comm, hcov]
      congr 1
      ext m
      constructor <;> rintro ⟨⟨s, t⟩, ⟨-, h1, h2⟩, rfl⟩ <;>
        exact ⟨(s, -t), ⟨mem_univ _, neg_lt_neg h2, neg_lt.1 h1⟩, by simp⟩)
    (by
      rintro - ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      exact hcB ⟨(s, -t), ⟨mem_univ _, show (1 : ℝ) ≤ -t from le_neg.1 ht⟩, rfl⟩)
    (by
      rintro - ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      exact hcA ⟨(s, -t), ⟨mem_univ _, show -t ≤ (-1 : ℝ) from neg_le_neg ht⟩, rfl⟩)
    (hlow ⟨(s₀, -2), ⟨mem_univ _, by show (-2 : ℝ) ≤ φ (-1); linarith [(hφlt (-1)).1]⟩, rfl⟩)
  have hfr' : range f = A ∪ c' '' (univ ×ˢ Icc (-1 : ℝ) 0) := by
    rw [hfr]
    congr 1
    ext m
    constructor
    · rintro ⟨⟨s, t⟩, ⟨-, h1, h2⟩, rfl⟩
      exact ⟨(s, -t), ⟨mem_univ _, ⟨neg_le_neg h2, neg_nonpos.2 h1⟩⟩, rfl⟩
    · rintro ⟨⟨s, t⟩, ⟨-, h1, h2⟩, rfl⟩
      exact ⟨(s, -t), ⟨mem_univ _, ⟨neg_nonneg.2 h2, neg_le.1 h1⟩⟩,
        congrArg c' (Prod.ext rfl (neg_neg t))⟩
  have hc'0 : ∀ s, c' (s, 0) = c (s, 0) := fun s => by rw [hval, hφ0]
  refine ⟨f, g, hf, hg, fun s => by rw [hfs s, neg_zero, hc'0], fun s => by rw [hgs s, hc'0],
    ?_, ?_, ?_, ?_⟩
  · rw [eq_univ_iff_forall, hfr', hgr]
    intro m
    by_cases hm : m ∈ c' '' (univ ×ˢ Ioo (-1 : ℝ) 1)
    · obtain ⟨⟨s, t⟩, ⟨-, h1, h2⟩, rfl⟩ := hm
      rcases le_total t 0 with ht | ht
      · exact Or.inl (Or.inr ⟨(s, t), ⟨mem_univ _, h1.le, ht⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨(s, t), ⟨mem_univ _, ht, h2.le⟩, rfl⟩)
    · rw [← mem_compl_iff, ← hcov] at hm
      exact hm.imp Or.inl Or.inl
  · rw [hfr', hgr]
    apply Subset.antisymm
    · intro m
      have off : ∀ {X : Set M} {s t}, X ⊆ A ∪ B → c' (s, t) ∈ X → t ∉ Ioo (-1 : ℝ) 1 :=
        fun hX hm ht => by
          have := hX hm
          rw [hcov] at this
          exact this ⟨_, ⟨mem_univ _, ht⟩, rfl⟩
      rintro ⟨hmA | ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩, hmB | ⟨⟨s', t'⟩, ⟨-, ht'⟩, he⟩⟩
      · exact absurd hmB (disjoint_left.1 hAB hmA)
      · subst he
        have := off subset_union_left hmA
        have ht1 : t' = 1 := le_antisymm ht'.2 (not_lt.1 fun h => this ⟨by linarith [ht'.1], h⟩)
        exact absurd (hcB ⟨(s', t'), ⟨mem_univ _, ht1.ge⟩, rfl⟩) (disjoint_left.1 hAB hmA)
      · have := off subset_union_right hmB
        have ht1 : t = -1 := le_antisymm (not_lt.1 fun h => this ⟨h, by linarith [ht.2]⟩) ht.1
        exact absurd hmB (disjoint_left.1 hAB (hcA ⟨(s, t), ⟨mem_univ _, ht1.le⟩, rfl⟩))
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hc'e.injective he)
        have : t' = 0 := le_antisymm ht.2 ht'.1
        exact ⟨s', by subst this; rw [hc'0]⟩
    · rintro - ⟨s, rfl⟩
      exact ⟨Or.inr ⟨(s, 0), ⟨mem_univ _, by norm_num, le_rfl⟩, hc'0 s⟩,
        Or.inr ⟨(s, 0), ⟨mem_univ _, le_rfl, zero_le_one⟩, hc'0 s⟩⟩
  · rintro - ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    rw [hfr']
    rcases le_or_gt t (φ (-1)) with h1 | h1
    · exact Or.inl (hlow ⟨(s, t), ⟨mem_univ _, mem_Iic.2 h1⟩, rfl⟩)
    · obtain ⟨u, hu, rfl⟩ : t ∈ φ '' Icc (-1) 0 :=
        intermediate_value_Icc (by norm_num) hφe.continuous.continuousOn ⟨h1.le, hφ0.symm ▸ ht⟩
      exact Or.inr ⟨(s, u), ⟨mem_univ _, hu⟩, rfl⟩
  · rintro - ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    rw [hgr]
    rcases le_or_gt (φ 1) t with h1 | h1
    · exact Or.inl (hhigh ⟨(s, t), ⟨mem_univ _, mem_Ici.2 h1⟩, rfl⟩)
    · obtain ⟨u, hu, rfl⟩ : t ∈ φ '' Icc 0 1 :=
        intermediate_value_Icc zero_le_one hφe.continuous.continuousOn ⟨hφ0.symm ▸ ht, h1.le⟩
      exact Or.inr ⟨(s, u), ⟨mem_univ _, hu⟩, rfl⟩

/-- If every point of an annulus about a coordinate sphere has exactly one preimage under a map of
such a space, then the preimages of the coordinate ball and of its complement are closed balls,
parametrised on the unit sphere over the coordinate sphere.  In particular, deleting a small ball
at a nonsingular value leaves a preimage that is a ball. -/
theorem exists_closedBalls_preimage [ProperSpace E] (h : 1 < Module.rank ℝ E)
    (hM : ∀ p : M, ∃ σ : E → M, IsOpenEmbedding σ ∧ range σ = {p}ᶜ)
    {N : Type*} [TopologicalSpace N] [T2Space N] {φ : M → N} (hφ : Continuous φ) {b : E → N}
    (hb : IsOpenEmbedding b)
    (hone : ∀ z ∈ ball (0 : E) 2, 1 / 2 < ‖z‖ → ∃! x, φ x = b z) :
    ∃ f g : closedBall (0 : E) 1 → M, IsEmbedding f ∧ IsEmbedding g ∧
      range f = φ ⁻¹' (b '' closedBall 0 1) ∧ range g = φ ⁻¹' (b '' ball 0 1)ᶜ ∧
      (∀ s : sphere (0 : E) 1, φ (f ⟨s, sphere_subset_closedBall s.2⟩) = b s) ∧
      ∀ s : sphere (0 : E) 1, φ (g ⟨s, sphere_subset_closedBall s.2⟩) = b s := by
  have : Nontrivial E := rank_pos_iff_nontrivial.mp (zero_lt_one.trans h)
  obtain ⟨s₀⟩ : Nonempty (sphere (0 : E) 1) := Schoenflies.nonempty_unit_sphere E
  -- a collar of the coordinate sphere in polar coordinates, lifted to the domain
  set μ : ℝ → ℝ := fun t => OpenPartialHomeomorph.univUnitBall (E := ℝ) t with hμ
  have hμe : IsOpenEmbedding μ :=
    (OpenPartialHomeomorph.univUnitBall (E := ℝ)).isOpenEmbedding rfl
  have hμlt : ∀ t, -1 < μ t ∧ μ t < 1 := fun t => by
    have h := (OpenPartialHomeomorph.univUnitBall (E := ℝ)).map_source (x := t) (mem_univ t)
    rw [OpenPartialHomeomorph.univUnitBall_target, mem_ball_zero_iff, Real.norm_eq_abs] at h
    exact abs_lt.1 h
  have hμ0 : μ 0 = 0 := OpenPartialHomeomorph.univUnitBall_apply_zero
  let r : ℝ → Ioi (0 : ℝ) := fun t => ⟨1 + μ t / 2, mem_Ioi.2 (by linarith [(hμlt t).1])⟩
  have hre : IsOpenEmbedding r := IsOpenEmbedding.of_comp r isOpen_Ioi.isOpenEmbedding_subtypeVal
    (((Homeomorph.mulRight₀ (2⁻¹ : ℝ) (by norm_num)).trans
      (Homeomorph.addLeft (1 : ℝ))).isOpenEmbedding.comp hμe |> cast
        (congrArg IsOpenEmbedding (funext fun t => by simp [r, div_eq_mul_inv])))
  set k : sphere (0 : E) 1 × ℝ → N := fun q => b ((r q.2 : ℝ) • (q.1 : E)) with hk
  have hke : IsOpenEmbedding k := by
    have : k = b ∘ Subtype.val ∘ (homeomorphUnitSphereProd E).symm ∘ Prod.map id r := rfl
    rw [this]
    exact hb.comp (isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
      ((homeomorphUnitSphereProd E).symm.isOpenEmbedding.comp
        (IsOpenEmbedding.id.prodMap hre)))
  have hnorm : ∀ q : sphere (0 : E) 1 × ℝ, ‖(r q.2 : ℝ) • (q.1 : E)‖ = r q.2 := fun q => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (r q.2).2.le]
  have huniq : ∀ q, ∃! x, φ x = k q := fun q => by
    have := hμlt q.2
    refine hone _ (mem_ball_zero_iff.2 ?_) ?_ <;> rw [hnorm q] <;> simp only [r] <;> linarith
  have hbij : Function.Bijective ((range k).restrictPreimage φ) := by
    refine ⟨fun x y hxy => ?_, fun ⟨_, q, rfl⟩ => ?_⟩
    · obtain ⟨q, hq⟩ := x.2
      exact Subtype.ext ((huniq q).unique hq.symm
        ((congrArg Subtype.val hxy).symm.trans hq.symm))
    · exact ⟨⟨(huniq q).choose, q, (huniq q).choose_spec.1.symm⟩,
        Subtype.ext (huniq q).choose_spec.1⟩
  set H := IsHomeomorph.homeomorph _ (isHomeomorph_iff_continuous_isClosedMap_bijective.2
    ⟨hφ.restrictPreimage, IsClosedMap.restrictPreimage hφ.isClosedMap (range k), hbij⟩)
  set c : sphere (0 : E) 1 × ℝ → M :=
    Subtype.val ∘ H.symm ∘ hke.isEmbedding.toHomeomorph with hc
  have hce : IsOpenEmbedding c :=
    (hke.isOpen_range.preimage hφ).isOpenEmbedding_subtypeVal.comp
      (H.symm.isOpenEmbedding.comp hke.isEmbedding.toHomeomorph.isOpenEmbedding)
  have hφc : ∀ q, φ (c q) = k q := fun q =>
    congrArg Subtype.val (H.apply_symm_apply (hke.isEmbedding.toHomeomorph q))
  obtain ⟨f, g, hf, hg, hfs, hgs, hun, hint, hlow, hhigh⟩ :=
    exists_closedBalls_of_bicollar h hM hce
  -- the sphere separates the preimages of the two sides
  have hk0 : ∀ s : sphere (0 : E) 1, k (s, 0) = b s := fun s => by simp [hk, r, hμ0]
  have hsph : range (fun s => c (s, 0)) = φ ⁻¹' (b '' sphere 0 1) := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s, s.2, ((hφc _).trans (hk0 s)).symm⟩
    · rintro ⟨z, hz, he⟩
      exact ⟨⟨z, hz⟩, (huniq (⟨z, hz⟩, 0)).unique (hφc _) (by rw [← he, hk0])⟩
  set P := φ ⁻¹' (b '' ball 0 1) with hP
  set Q := φ ⁻¹' (b '' closedBall 0 1)ᶜ with hQ
  have hPo : IsOpen P := (hb.isOpenMap _ isOpen_ball).preimage hφ
  have hQo : IsOpen Q :=
    ((isCompact_closedBall (0 : E) 1).image hb.continuous).isClosed.isOpen_compl.preimage hφ
  have hPQ : P ∩ Q = ∅ := eq_empty_iff_forall_notMem.2 fun x hx =>
    hx.2 (image_mono ball_subset_closedBall hx.1)
  have hcov : ∀ x, x ∈ P ∪ Q ∪ φ ⁻¹' (b '' sphere 0 1) := fun x => by
    by_cases hx : φ x ∈ b '' closedBall 0 1
    · obtain ⟨z, hz, he⟩ := hx
      rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
      · exact Or.inl (Or.inl ⟨z, mem_ball_zero_iff.2 h1, he⟩)
      · exact Or.inr ⟨z, mem_sphere_zero_iff_norm.2 h1, he⟩
    · exact Or.inl (Or.inr hx)
  have hball : PreconnectedSpace (ball (0 : E) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_ball (0 : E) 1).isPreconnected
  -- an open ball of either side lies in one of them
  have side : ∀ j : closedBall (0 : E) 1 → M, IsEmbedding j →
      (∀ s : sphere (0 : E) 1, j ⟨s, sphere_subset_closedBall s.2⟩ = c (s, 0)) →
      range j \ φ ⁻¹' (b '' sphere 0 1) ⊆ P ∨ range j \ φ ⁻¹' (b '' sphere 0 1) ⊆ Q := by
    intro j hj hjs
    set i : ball (0 : E) 1 → closedBall (0 : E) 1 := inclusion ball_subset_closedBall
    have hsub : range j \ φ ⁻¹' (b '' sphere 0 1) ⊆ range (j ∘ i) := by
      rintro - ⟨⟨z, rfl⟩, hz⟩
      refine ⟨⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 z.2).lt_of_ne fun h1 => ?_)⟩,
        rfl⟩
      rw [← hsph] at hz
      exact hz ⟨⟨z, mem_sphere_zero_iff_norm.2 h1⟩, (hjs _).symm⟩
    have hoff : range (j ∘ i) ⊆ P ∪ Q := by
      rintro - ⟨z, rfl⟩
      refine (hcov _).resolve_right fun hz => ?_
      rw [← hsph] at hz
      obtain ⟨s, hs⟩ := hz
      have h1 := congrArg Subtype.val (hj.injective ((hjs s).trans hs))
      exact (mem_ball_zero_iff.1 z.2).ne
        ((congrArg norm h1).symm.trans (norm_eq_of_mem_sphere s))
    refine (isPreconnected_iff_subset_of_disjoint.1
      (isPreconnected_range (hj.continuous.comp (continuous_inclusion _))) P Q hPo hQo hoff
      (by rw [hPQ, inter_empty])).imp hsub.trans hsub.trans
  have hone_side : ∀ t : ℝ, (μ t < 0 → c (s₀, t) ∈ P) ∧ (0 < μ t → c (s₀, t) ∈ Q) := by
    intro t
    refine ⟨fun ht => ⟨_, mem_ball_zero_iff.2 ?_, (hφc (s₀, t)).symm⟩, fun ht hx => ?_⟩
    · rw [hnorm (s₀, t)]
      simp only [r]
      linarith
    · obtain ⟨z, hz, he⟩ := hx
      rw [hφc (s₀, t)] at he
      rw [mem_closedBall_zero_iff, hb.injective he, hnorm (s₀, t)] at hz
      simp only [r] at hz
      linarith
  have hμneg : μ (-1) < 0 := by simp [hμ, OpenPartialHomeomorph.univUnitBall_apply]
  have hμpos : 0 < μ 1 := by simp [hμ, OpenPartialHomeomorph.univUnitBall_apply]
  have hfP : range f \ φ ⁻¹' (b '' sphere 0 1) ⊆ P := (side f hf hfs).resolve_right fun hQ' => by
    have h1 := (hone_side (-1)).1 hμneg
    exact (eq_empty_iff_forall_notMem.1 hPQ) _
      ⟨h1, hQ' ⟨hlow ⟨(s₀, -1), ⟨mem_univ _, by norm_num⟩, rfl⟩, fun hs => by
        obtain ⟨z, hz, he⟩ := h1; obtain ⟨w, hw, he'⟩ := hs
        obtain rfl := hb.injective (he.trans he'.symm)
        exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hw)⟩⟩
  have hgQ : range g \ φ ⁻¹' (b '' sphere 0 1) ⊆ Q := (side g hg hgs).resolve_left fun hP' => by
    have h1 := (hone_side 1).2 hμpos
    exact (eq_empty_iff_forall_notMem.1 hPQ) _
      ⟨hP' ⟨hhigh ⟨(s₀, 1), ⟨mem_univ _, by norm_num⟩, rfl⟩, fun hs =>
        h1 (image_mono sphere_subset_closedBall hs)⟩, h1⟩
  have hmem : ∀ x, x ∈ φ ⁻¹' (b '' sphere 0 1) → x ∈ range f ∧ x ∈ range g := fun x hx => by
    rw [← hsph, ← hint] at hx
    exact hx
  have hall : ∀ x, x ∈ range f ∨ x ∈ range g := fun x => (eq_univ_iff_forall.1 hun x)
  refine ⟨f, g, hf, hg, ?_, ?_, fun s => by rw [hfs, hφc, hk0],
    fun s => by rw [hgs, hφc, hk0]⟩
  · ext x
    by_cases hS : x ∈ φ ⁻¹' (b '' sphere 0 1)
    · exact iff_of_true (hmem x hS).1 (image_mono sphere_subset_closedBall hS)
    · exact ⟨fun hx => image_mono ball_subset_closedBall (hfP ⟨hx, hS⟩), fun hx =>
        (hall x).resolve_right fun hx' => hgQ ⟨hx', hS⟩ hx⟩
  · ext x
    by_cases hS : x ∈ φ ⁻¹' (b '' sphere 0 1)
    · refine iff_of_true (hmem x hS).2 fun hP' => ?_
      obtain ⟨z, hz, he⟩ := hP'; obtain ⟨w, hw, he'⟩ := hS
      obtain rfl := hb.injective (he.trans he'.symm)
      exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hw)
    · exact ⟨fun hx hP' => hgQ ⟨hx, hS⟩ (image_mono ball_subset_closedBall hP'), fun hx =>
        (hall x).resolve_left fun hx' => hx (hfP ⟨hx', hS⟩)⟩

/-- In `Sⁿ` the complement of a point is a copy of `ℝⁿ`. -/
theorem exists_isOpenEmbedding_compl_singleton_sphere {n : ℕ}
    (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ∃ σ : EuclideanSpace ℝ (Fin n) → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      IsOpenEmbedding σ ∧ range σ = {p}ᶜ := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  refine ⟨(stereographic' n p).symm, (stereographic' n p).symm.isOpenEmbedding (by simp), ?_⟩
  rw [← image_univ, show (univ : Set (EuclideanSpace ℝ (Fin n))) = (stereographic' n p).symm.source
    by simp, OpenPartialHomeomorph.image_source_eq_target]
  simp

/-- Brown's theorem in `Sⁿ`, `n ≥ 2`: a bicollared sphere cuts `Sⁿ` into two closed balls, each
parametrised so as to agree with `s ↦ c (s, 0)` on the unit sphere. -/
theorem exists_closedBalls_of_bicollar_sphere {n : ℕ} (hn : 2 ≤ n)
    {c : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hc : IsOpenEmbedding c) :
    ∃ f g : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      IsEmbedding f ∧ IsEmbedding g ∧
      (∀ s : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f ⟨s, sphere_subset_closedBall s.2⟩ = c (s, 0)) ∧
      (∀ s : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g ⟨s, sphere_subset_closedBall s.2⟩ = c (s, 0)) ∧
      range f ∪ range g = univ ∧ range f ∩ range g = range (fun s => c (s, 0)) ∧
      c '' (univ ×ˢ Iic 0) ⊆ range f ∧ c '' (univ ×ˢ Ici 0) ⊆ range g := by
  refine exists_closedBalls_of_bicollar ?_ exists_isOpenEmbedding_compl_singleton_sphere hc
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast hn

end TopologicalFour
