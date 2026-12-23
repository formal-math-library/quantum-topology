/-
Plane sets that are stars near each of their points.
-/
import Canon.Lemmas.Jordan.PlaneOneManifold

/-!
# Plane graphs without small stars at their vertices

A compact set in the closed lower half plane is a graph when near each of its points it is a star:
finitely many arcs that begin at the point and have no other common points. Without small open stars
at finitely many points, among them the vertices, it is a compact one-manifold with boundary. Each
boundary point has a half of its component.

## Main definitions

* `Skein.IsStar`: arcs in a set that form a neighbourhood of their common first point.
* `Skein.HasStars`: a set with a star at each of its points.
* `Skein.IsStarFamily`: disjoint stars at the points of a finite set.
* `Skein.trimmed`, `Skein.tips`: the set without small open stars, and its boundary points.

## Main results

* `Skein.HasStars.exists_finite`: finitely many points meet all components.
* `Skein.HasStars.exists_isStarFamily`: disjoint stars at finitely many points.
* `Skein.IsStarFamily.exists_halves`: the trimmed set is cut into halves.

This file contains lemmas and auxiliary definitions only.
-/

open Set Topology

namespace Skein

/-- A compact one-manifold `Z` in the plane with the boundary points `B`. Each boundary point has a
half of its component, and the components are open and closed. -/
theorem exists_halves {Z B : Set ℂ} (hZ : IsCompact Z) (hBZ : B ⊆ Z)
    (h₁ : ∀ x ∈ Z \ B, ∃ g : ℝ → ℂ, ContinuousOn g (Icc (-1) 1) ∧ InjOn g (Icc (-1) 1) ∧ g 0 = x ∧
      MapsTo g (Icc (-1) 1) (Z \ B) ∧ ∃ U, IsOpen U ∧ Z ∩ U = g '' Ioo (-1) 1)
    (h₂ : ∀ x ∈ B, ∃ g : ℝ → ℂ, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧ g 0 = x ∧
      MapsTo g (Ioc 0 1) (Z \ B) ∧ ∃ U, IsOpen U ∧ Z ∩ U = g '' Ico 0 1) :
    ∃ (M : B → ℂ) (H : B → Set ℂ) (τ : B → B),
      (∀ x, τ x ≠ x ∧ τ (τ x) = x ∧ M (τ x) = M x ∧ Jordan.IsArc (H x) (M x) x ∧ H x ⊆ Z ∧
        ∀ z ∈ H x, z ∈ B → z = x) ∧
      (∀ x y, x ≠ y → ∀ z ∈ H x, z ∈ H y → y = τ x ∧ z = M x) ∧
      ∀ z ∈ Z, ∃ C ⊆ Z, z ∈ C ∧ IsClosed C ∧ IsClosed (Z \ C) ∧
        ∀ x : B, (x : ℂ) ∈ C → z ∈ H x ∪ H (τ x) := by
  have hM := Jordan.isOneManifold h₁ h₂
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hZ
  have : Finite (ConnectedComponents Z) := by
    have := hM.finite_components.to_subtype
    refine Finite.of_injective (β := range (connectedComponent : Z → Set Z))
      (fun c => ⟨_, c.out, rfl⟩) fun c d e => ?_
    have := ConnectedComponents.coe_eq_coe.2 (congrArg Subtype.val e)
    exact (Quotient.out_eq c).symm.trans (this.trans (Quotient.out_eq d))
  obtain ⟨M, H, τ, h⟩ := hM.exists_halves
  let b (x : B) : Z := ⟨x, hBZ x.2⟩
  have hbi : Function.Injective b := fun x y e =>
    Subtype.ext (congrArg (fun z : Z => (z : ℂ)) e)
  choose σ hσ using fun x : B => (⟨⟨_, (h (b x) x.2).1⟩, rfl⟩ : ∃ y, b y = τ (b x))
  have hsub (x : B) : H (b x) ⊆ connectedComponent (b x) :=
    (h (b x) x.2).2.2.2.2.2.2.2.1 ▸ subset_union_left
  refine ⟨fun x => M (b x), fun x => Subtype.val '' H (b x), σ, fun x => ?_, fun x y hxy => ?_,
    fun z hz => ?_⟩
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h (b x) x.2
    refine ⟨fun e => h₂ (by rw [← hσ, e]), hbi (by rw [hσ, hσ, h₃]), by beta_reduce; rw [hσ, h₄],
      h₆.image continuous_subtype_val.continuousOn Subtype.val_injective.injOn,
      image_subset_iff.2 fun z _ => z.2, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ hz'
    rcases h₉ z (hsub x hz) hz' with rfl | rfl
    · rfl
    · have : τ (b x) ∈ ({M (b x)} : Set Z) := h₇ ▸ ⟨hz, (h _ h₁).2.2.2.2.2.1.right_mem⟩
      exact absurd (mem_singleton_iff.1 this ▸ h₁) h₅
  · rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    obtain rfl := Subtype.val_injective e
    obtain ⟨-, -, -, -, -, -, h₇, -, h₉⟩ := h (b x) x.2
    have e : b y = τ (b x) := (h₉ (b y) (by
      rw [connectedComponent_eq (hsub x hz), ← connectedComponent_eq (hsub y hw)]
      exact mem_connectedComponent) y.2).resolve_left fun e => hxy (hbi e).symm
    refine ⟨hbi (e.trans (hσ x).symm), ?_⟩
    have : w ∈ ({M (b x)} : Set Z) := h₇ ▸ ⟨hz, e ▸ hw⟩
    exact congrArg Subtype.val (mem_singleton_iff.1 this)
  · refine ⟨Subtype.val '' connectedComponent (⟨z, hz⟩ : Z), image_subset_iff.2 fun z _ => z.2,
      ⟨_, mem_connectedComponent, rfl⟩, ?_, ?_, ?_⟩
    · exact hZ.isClosed.isClosedMap_subtype_val _ isClosed_connectedComponent
    · have := hZ.isClosed.isClosedMap_subtype_val _ ((isOpen_discrete
        {((⟨z, hz⟩ : Z) : ConnectedComponents Z)}).preimage
          ConnectedComponents.continuous_coe).isClosed_compl
      rwa [connectedComponents_preimage_singleton, image_compl_eq_range_sdiff_image
        Subtype.val_injective, Subtype.range_coe] at this
    · rintro x ⟨y, hy, e⟩
      obtain rfl : y = b x := Subtype.ext e
      have := (h (b x) x.2).2.2.2.2.2.2.2.1.ge (connectedComponent_eq hy ▸ mem_connectedComponent)
      rw [← hσ] at this
      exact this.imp (fun h => ⟨_, h, rfl⟩) fun h => ⟨_, h, rfl⟩

/-- A star in `G`: finitely many arcs in `G` begin at `z` and have no other common points. Up to any
parameter they form a set which is open in `G`. -/
structure IsStar (G : Set ℂ) (z : ℂ) {m : ℕ} (γ : Fin m → ℝ → ℂ) : Prop where
  /-- The arcs are continuous. -/
  continuousOn : ∀ i, ContinuousOn (γ i) (Icc 0 1)
  /-- The arcs are injective. -/
  injOn : ∀ i, InjOn (γ i) (Icc 0 1)
  /-- The arcs begin at the centre. -/
  zero : ∀ i, γ i 0 = z
  /-- The arcs run in `G`. -/
  mapsTo : ∀ i, MapsTo (γ i) (Icc 0 1) G
  /-- A point of two arcs is the centre. -/
  eq_of_eq : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ i s = γ j t → i = j ∨ t = 0
  /-- The beginnings of the arcs form an open set. -/
  isOpen : ∀ r ∈ Ioc (0 : ℝ) 1, ∃ U, IsOpen U ∧ G ∩ U = {z} ∪ ⋃ i, γ i '' Ico 0 r

/-- A star can be made as small as we like. -/
theorem exists_isStar {G W : Set ℂ} {z : ℂ} {m : ℕ} {γ : Fin m → ℝ → ℂ} (hz : z ∈ G)
    (h : ∀ i, ContinuousOn (γ i) (Icc 0 1) ∧ InjOn (γ i) (Icc 0 1) ∧ γ i 0 = z ∧
      MapsTo (γ i) (Icc 0 1) G)
    (hi : ∀ i j, i ≠ j → γ i '' Icc 0 1 ∩ γ j '' Icc 0 1 ⊆ {z})
    (hn : {z} ∪ ⋃ i, γ i '' Ico 0 1 ∈ 𝓝[G] z) (hW : W ∈ 𝓝 z) :
    ∃ δ : Fin m → ℝ → ℂ, IsStar G z δ ∧ ∀ i, MapsTo (δ i) (Icc 0 1) W := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨U, hU, hzU, hUG⟩ := mem_nhdsWithin.1 hn
  have key : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ i s = γ j t → i = j ∨ t = 0 := by
    refine fun i j s hs t ht e => or_iff_not_imp_left.2 fun hij => (h j).2.1 ht h0 ?_
    rw [(h j).2.2.1, ← e]
    exact hi i j hij ⟨mem_image_of_mem _ hs, e ▸ mem_image_of_mem _ ht⟩
  have hev : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ i, γ i t ∈ W ∩ U := by
    refine Filter.eventually_all.2 fun i => ?_
    have := (h i).1 0 h0
    rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE zero_lt_one, (h i).2.2.1] at this
    exact this (Filter.inter_mem hW (hU.mem_nhds hzU))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
    (Filter.inter_mem hev (Icc_mem_nhdsGE zero_lt_one))
  have hu1 : u ≤ 1 := (hsub (right_mem_Icc.2 hu.le)).2.2
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, u * t ∈ Icc (0 : ℝ) u := fun t ht =>
    ⟨mul_nonneg hu.le ht.1, mul_le_of_le_one_right hu.le ht.2⟩
  have hm1 : MapsTo (fun t => u * t) (Icc (0 : ℝ) 1) (Icc 0 1) := fun t ht =>
    Icc_subset_Icc_right hu1 (hm t ht)
  refine ⟨fun i t => γ i (u * t), ⟨fun i => (h i).1.comp (by fun_prop) hm1, fun i s hs t ht e =>
    mul_left_cancel₀ hu.ne' ((h i).2.1 (hm1 hs) (hm1 ht) e), fun i => by simp [(h i).2.2.1],
    fun i => (h i).2.2.2.comp hm1, fun i j s hs t ht e => ?_, fun r hr => ?_⟩,
    fun i t ht => ((hsub (hm t ht)).1 i).1⟩
  · exact (key i j _ (hm1 hs) _ (hm1 ht) e).imp_right fun h => (mul_eq_zero.1 h).resolve_left hu.ne'
  · have hur : 0 < u * r := mul_pos hu hr.1
    refine ⟨U \ ⋃ i, γ i '' Icc (u * r) 1, hU.sdiff (isClosed_iUnion_of_finite fun i =>
      (isCompact_Icc.image_of_continuousOn ((h i).1.mono
        (Icc_subset_Icc_left hur.le))).isClosed), ?_⟩
    ext w
    constructor
    · rintro ⟨hwG, hwU, hw⟩
      refine (hUG ⟨hwU, hwG⟩).imp_right fun hw' => ?_
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hw'
      refine mem_iUnion.2 ⟨i, t / u, ⟨div_nonneg ht.1 hu.le, ?_⟩, by
        beta_reduce
        rw [mul_div_cancel₀ _ hu.ne']⟩
      rw [div_lt_iff₀' hu]
      exact not_le.1 fun hle => hw (mem_iUnion.2 ⟨i, t, ⟨hle, ht.2.le⟩, rfl⟩)
    · rintro (rfl | hw)
      · refine ⟨hz, hzU, fun hw => ?_⟩
        obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 hw
        have := (h i).2.1 ⟨hur.le.trans ht.1, ht.2⟩ h0 (e.trans (h i).2.2.1.symm)
        exact (hur.trans_le ht.1).ne' this
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hw
        have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans hr.2⟩
        refine ⟨(h i).2.2.2 (hm1 ht1), ((hsub (hm t ht1)).1 i).2, fun hw => ?_⟩
        obtain ⟨j, s, hs, e⟩ := mem_iUnion.1 hw
        have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hur.le.trans hs.1, hs.2⟩
        rcases key i j _ (hm1 ht1) _ hs1 e.symm with rfl | hs0
        · have : u * t = s := (h i).2.1 (hm1 ht1) hs1 e.symm
          exact (mul_lt_mul_of_pos_left ht.2 hu).not_ge (this ▸ hs.1)
        · exact (hur.trans_le hs.1).ne' hs0

/-- A star of two arcs is an arc through its centre. -/
theorem IsStar.exists_arc {G : Set ℂ} {z : ℂ} {γ : Fin 2 → ℝ → ℂ} (h : IsStar G z γ) :
    ∃ g : ℝ → ℂ, ContinuousOn g (Icc (-1) 1) ∧ InjOn g (Icc (-1) 1) ∧ g 0 = z ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, g t = γ i s) ∧
      ∃ U, IsOpen U ∧ G ∩ U = g '' Ioo (-1) 1 := by
  let g (t : ℝ) : ℂ := if 0 ≤ t then γ 0 t else γ 1 (-t)
  have hpos {t : ℝ} (ht : 0 ≤ t) : g t = γ 0 t := if_pos ht
  have hneg {t : ℝ} (ht : t ≤ 0) : g t = γ 1 (-t) := by
    rcases ht.eq_or_lt with rfl | ht
    · rw [hpos le_rfl, neg_zero, h.zero, h.zero]
    · exact if_neg ht.not_ge
  have hm : MapsTo (fun t : ℝ => -t) (Icc (-1) 0) (Icc 0 1) := fun t ht =>
    ⟨neg_nonneg.2 ht.2, neg_le.1 ht.1⟩
  have key {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (-1 : ℝ) 0) (e : g s = g t) :
      s = t := by
    rw [hpos hs.1, hneg ht.2] at e
    obtain rfl : t = 0 := neg_eq_zero.1 ((h.eq_of_eq 0 1 s hs _ (hm ht) e).resolve_left (by decide))
    rw [neg_zero, h.zero, ← h.zero 0] at e
    exact h.injOn 0 hs (by norm_num) e
  refine ⟨g, ?_, fun s hs t ht e => ?_, (hpos le_rfl).trans (h.zero 0), fun t ht => ?_, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one]
    exact (((h.continuousOn 1).comp (by fun_prop) hm).congr fun t ht => hneg ht.2).union_of_isClosed
      ((h.continuousOn 0).congr fun t ht => hpos ht.1) isClosed_Icc isClosed_Icc
  · rcases le_total 0 s with hs0 | hs0 <;> rcases le_total 0 t with ht0 | ht0
    · rw [hpos hs0, hpos ht0] at e
      exact h.injOn 0 ⟨hs0, hs.2⟩ ⟨ht0, ht.2⟩ e
    · exact key ⟨hs0, hs.2⟩ ⟨ht.1, ht0⟩ e
    · exact (key ⟨ht0, ht.2⟩ ⟨hs.1, hs0⟩ e.symm).symm
    · rw [hneg hs0, hneg ht0] at e
      exact neg_injective (h.injOn 1 (hm ⟨hs.1, hs0⟩) (hm ⟨ht.1, ht0⟩) e)
  · rcases le_total 0 t with ht0 | ht0
    exacts [⟨0, t, ⟨ht0, ht.2⟩, hpos ht0⟩, ⟨1, -t, hm ⟨ht.1, ht0⟩, hneg ht0⟩]
  · obtain ⟨U, hU, hUG⟩ := h.isOpen 1 (by norm_num)
    refine ⟨U, hU, hUG.trans (Subset.antisymm ?_ ?_)⟩
    · refine union_subset (singleton_subset_iff.2 ⟨0, by norm_num, (hpos le_rfl).trans (h.zero 0)⟩)
        (iUnion_subset (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;> rintro _ ⟨t, ht, rfl⟩
      · exact ⟨t, ⟨by linarith [ht.1], ht.2⟩, hpos ht.1⟩
      · exact ⟨-t, ⟨neg_lt_neg ht.2, by linarith [ht.1]⟩, by
          rw [hneg (neg_nonpos.2 ht.1), neg_neg]⟩
    · rintro _ ⟨t, ht, rfl⟩
      rcases le_total 0 t with ht0 | ht0
      · exact .inr (mem_iUnion.2 ⟨0, t, ⟨ht0, ht.2⟩, (hpos ht0).symm⟩)
      · exact .inr (mem_iUnion.2 ⟨1, -t, ⟨neg_nonneg.2 ht0, neg_lt.1 ht.1⟩, (hneg ht0).symm⟩)

/-- Near each of its points the set `G` is a star, with two arcs at an ordinary point and one arc at
a point of the real axis. -/
def HasStars (G V : Set ℂ) : Prop :=
  ∀ z ∈ G, ∀ W ∈ 𝓝 z, ∃ (m : ℕ) (γ : Fin m → ℝ → ℂ), (z ∉ V → z.im < 0 → m = 2) ∧
    (z.im = 0 → m = 1) ∧ IsStar G z γ ∧ ∀ i, MapsTo (γ i) (Icc 0 1) W

/-- Finitely many points below the real axis meet all components. -/
theorem HasStars.exists_finite {G V : Set ℂ} (h : HasStars G V) (hG : IsCompact G)
    (h₀ : ∀ z ∈ G, z.im ≤ 0) (hE : (G ∩ {z | z.im = 0}).Finite) :
    ∃ T ⊆ G, T.Finite ∧ (∀ z ∈ T, z.im < 0) ∧
      ∀ C ⊆ G, IsClosed C → IsClosed (G \ C) → C.Nonempty → (C ∩ T).Nonempty := by
  have key : ∀ x ∈ G, ∃ N ∈ 𝓝[G] x, N ⊆ G ∧ IsPreconnected N ∧ ∃ c ∈ N, c.im < 0 := by
    intro x hx
    obtain ⟨m, γ, -, hm, hγ, hW⟩ := h x hx ((G ∩ {z | z.im = 0}) \ {x})ᶜ
      ((hE.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
    obtain ⟨U, hU, hUG⟩ := hγ.isOpen 1 (by norm_num)
    have hxU : x ∈ G ∩ U := hUG ▸ .inl rfl
    have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
    refine ⟨G ∩ U, Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (hU.mem_nhds hxU.2)), inter_subset_left, ?_, ?_⟩
    · refine isPreconnected_of_forall x fun y hy => ?_
      rcases hUG ▸ hy with rfl | hy
      · exact ⟨{y}, singleton_subset_iff.2 hxU, rfl, rfl, isPreconnected_singleton⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        exact ⟨γ i '' Ico 0 1, hUG ▸ subset_union_of_subset_right
          (subset_iUnion (fun i => γ i '' Ico 0 1) i) _, ⟨0, h0, hγ.zero i⟩, hi,
          isPreconnected_Ico.image _ ((hγ.continuousOn i).mono Ico_subset_Icc_self)⟩
    · rcases (h₀ x hx).lt_or_eq with hx0 | hx0
      · exact ⟨x, hxU, hx0⟩
      · obtain rfl := hm hx0
        have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
        refine ⟨γ 0 (1 / 2), hUG ▸ .inr (mem_iUnion.2 ⟨0, _, by norm_num, rfl⟩),
          (h₀ _ (hγ.mapsTo 0 hh)).lt_of_ne fun e => hW 0 hh ⟨⟨hγ.mapsTo 0 hh, e⟩, fun e => ?_⟩⟩
        have := hγ.injOn 0 hh (Ico_subset_Icc_self h0) (e.trans (hγ.zero 0).symm)
        norm_num at this
  choose! N hN hNG hNc c hcN hc using key
  obtain ⟨t, ht, htG⟩ := hG.elim_nhdsWithin_subcover N hN
  refine ⟨c '' t, image_subset_iff.2 fun x hx => hNG x (ht x hx) (hcN x (ht x hx)),
    t.finite_toSet.image c, forall_mem_image.2 fun x hx => hc x (ht x hx), ?_⟩
  rintro C hCG hC hC' ⟨z, hz⟩
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (htG (hCG hz))
  refine ⟨c x, ?_, mem_image_of_mem c hx⟩
  by_contra hcC
  obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 (hNc x (ht x hx)) C (G \ C) hC hC'
    ((hNG x (ht x hx)).trans_eq (union_sdiff_cancel hCG).symm) ⟨z, hzx, hz⟩
    ⟨c x, hcN x (ht x hx), hNG x (ht x hx) (hcN x (ht x hx)), hcC⟩
  exact hy'.2 hy

/-- Disjoint stars in `G` at the points of `T`, below the real axis. -/
structure IsStarFamily (G T : Set ℂ) {m : T → ℕ} (γ : (v : T) → Fin (m v) → ℝ → ℂ) : Prop where
  /-- There is a star at each point of `T`. -/
  star : ∀ v : T, IsStar G v (γ v)
  /-- The stars lie below the real axis. -/
  neg : ∀ v i, ∀ t ∈ Icc (0 : ℝ) 1, (γ v i t).im < 0
  /-- The other points of the stars are not in `T`. -/
  eq_of_mem : ∀ v i, ∀ t ∈ Icc (0 : ℝ) 1, γ v i t ∈ T → γ v i t = v
  /-- The stars are disjoint. -/
  eq_of_eq : ∀ v w i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ v i s = γ w j t → v = w

/-- There are disjoint stars at finitely many points. -/
theorem HasStars.exists_isStarFamily {G V T : Set ℂ} (h : HasStars G V) (hT : T.Finite)
    (hTG : T ⊆ G) (hT₀ : ∀ z ∈ T, z.im < 0) :
    ∃ (m : T → ℕ) (γ : (v : T) → Fin (m v) → ℝ → ℂ), (∀ v : T, (v : ℂ) ∉ V → m v = 2) ∧
      IsStarFamily G T γ := by
  obtain ⟨U, hU, hUd⟩ := hT.t2_separation
  have hd {v w : ℂ} (hv : v ∈ T) (hw : w ∈ T) {z : ℂ} (hz : z ∈ U v) (hz' : z ∈ U w) : v = w :=
    hUd.elim_set hv hw z hz hz'
  choose m γ hm _ hγ hW using fun v : T => h v (hTG v.2) (U v ∩ {z | z.im < 0}) (Filter.inter_mem
    ((hU v).2.mem_nhds (hU v).1) ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds
      (hT₀ v v.2)))
  exact ⟨m, γ, fun v hv => hm v hv (hT₀ v v.2), hγ, fun v i t ht => (hW v i ht).2,
    fun v i t ht hT' => (hd v.2 hT' (hW v i ht).1 (hU _).1).symm,
    fun v w i j s hs t ht e => Subtype.ext (hd v.2 w.2 (hW v i hs).1 (e ▸ (hW w j ht).1))⟩

/-- The set `G` without small open stars. -/
def trimmed (G : Set ℂ) {T : Set ℂ} {m : T → ℕ} (γ : (v : T) → Fin (m v) → ℝ → ℂ) : Set ℂ :=
  G \ ⋃ v : T, ({(v : ℂ)} ∪ ⋃ i, γ v i '' Ico 0 (1 / 2))

/-- The tips of the small stars and the points on the real axis. -/
def tips (G : Set ℂ) {T : Set ℂ} {m : T → ℕ} (γ : (v : T) → Fin (m v) → ℝ → ℂ) : Set ℂ :=
  range (fun l : Σ v, Fin (m v) => γ l.1 l.2 (1 / 2)) ∪ G ∩ {z | z.im = 0}

variable {G T : Set ℂ} {m : T → ℕ} {γ : (v : T) → Fin (m v) → ℝ → ℂ}

/-- The centres of the stars are not in the trimmed set. -/
theorem notMem_of_mem_trimmed {z : ℂ} (hz : z ∈ trimmed G γ) : z ∉ T := fun hz' =>
  hz.2 (mem_iUnion.2 ⟨⟨z, hz'⟩, .inl rfl⟩)

/-- The inner half of an arc of a star meets the trimmed set only in its tip. -/
theorem eq_of_mem_trimmed {v : T} {i : Fin (m v)} {z : ℂ} (hz : z ∈ γ v i '' Icc 0 (1 / 2))
    (hz' : z ∈ trimmed G γ) : z = γ v i (1 / 2) := by
  obtain ⟨t, ht, rfl⟩ := hz
  rcases ht.2.eq_or_lt with rfl | ht'
  · rfl
  · exact absurd (mem_iUnion.2 ⟨v, .inr (mem_iUnion.2 ⟨i, t, ⟨ht.1, ht'⟩, rfl⟩)⟩) hz'.2

/-- The other points of `G` are on the inner halves of the arcs or centres of stars. -/
theorem mem_of_notMem_trimmed {z : ℂ} (hz : z ∈ G) (hz' : z ∉ trimmed G γ) :
    z ∈ T ∪ ⋃ l : Σ v, Fin (m v), γ l.1 l.2 '' Icc 0 (1 / 2) := by
  obtain ⟨v, rfl | hv⟩ := mem_iUnion.1 (not_not.1 fun h => hz' ⟨hz, h⟩)
  · exact .inl v.2
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hv
    exact .inr (mem_iUnion.2 ⟨⟨v, i⟩, image_mono Ico_subset_Icc_self hi⟩)

namespace IsStarFamily

/-- Two arcs of the stars have at most their first points in common. -/
theorem eq_or_eq (h : IsStarFamily G T γ) {l k : Σ v, Fin (m v)} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (e : γ l.1 l.2 s = γ k.1 k.2 t) : l = k ∧ s = t ∨ s = 0 ∧ t = 0 := by
  obtain ⟨v, i⟩ := l
  obtain ⟨w, j⟩ := k
  obtain rfl := h.eq_of_eq v w i j s hs t ht e
  rcases (h.star v).eq_of_eq i j s hs t ht e with rfl | rfl
  · exact .inl ⟨rfl, (h.star v).injOn i hs ht e⟩
  · refine .inr ⟨(h.star v).injOn i hs (by norm_num) (e.trans ?_), rfl⟩
    rw [(h.star v).zero, (h.star v).zero]

/-- The trimmed set is compact. -/
theorem isCompact_trimmed (h : IsStarFamily G T γ) (hG : IsCompact G) :
    IsCompact (trimmed G γ) := by
  choose U hU hUG using fun v => (h.star v).isOpen (1 / 2) (by norm_num)
  rw [trimmed]
  simp_rw [← hUG, ← inter_iUnion, sdiff_self_inter]
  exact hG.diff (isOpen_iUnion hU)

/-- The outer halves of the arcs of the stars lie in the trimmed set. -/
theorem mem_trimmed (h : IsStarFamily G T γ) (v : T) (i : Fin (m v)) {t : ℝ}
    (ht : t ∈ Icc (1 / 2 : ℝ) 1) : γ v i t ∈ trimmed G γ := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (by norm_num) ht
  refine ⟨(h.star v).mapsTo i ht', fun hm => ?_⟩
  obtain ⟨w, hw | hw⟩ := mem_iUnion.1 hm
  · have := h.eq_of_mem v i t ht' (hw ▸ w.2)
    have := (h.star v).injOn i ht' (by norm_num) (this.trans ((h.star v).zero i).symm)
    linarith [ht.1]
  · obtain ⟨j, s, hs, e⟩ := mem_iUnion.1 hw
    rcases h.eq_or_eq (l := ⟨w, j⟩) (k := ⟨v, i⟩) ⟨hs.1, by linarith [hs.2]⟩ ht' e with e | e <;>
      linarith [hs.2, ht.1, e.2]

/-- There are finitely many tips. -/
theorem finite_tips (hT : T.Finite) (hE : (G ∩ {z | z.im = 0}).Finite) : (tips G γ).Finite := by
  have := hT.to_subtype
  exact (finite_range _).union hE

/-- The tips lie in the trimmed set. -/
theorem tips_subset (h : IsStarFamily G T γ) (hT₀ : ∀ z ∈ T, z.im < 0) :
    tips G γ ⊆ trimmed G γ := by
  rintro z (⟨l, rfl⟩ | ⟨hz, hz0⟩)
  · exact h.mem_trimmed l.1 l.2 (by norm_num)
  · refine ⟨hz, fun hm => ?_⟩
    obtain ⟨v, rfl | hv⟩ := mem_iUnion.1 hm
    · exact (hT₀ v v.2).ne hz0
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hv
      exact (h.neg v i t ⟨ht.1, by linarith [ht.2]⟩).ne hz0

/-- A point of the trimmed set that is no tip of a star is the centre of a star in the trimmed set,
which has no other tips. -/
theorem exists_isStar (h : IsStarFamily G T γ) (hst : HasStars G T) (hT : T.Finite)
    (hE : (G ∩ {z | z.im = 0}).Finite) {x : ℂ} (hx : x ∈ trimmed G γ)
    (hx' : ∀ v i, γ v i (1 / 2) ≠ x) :
    ∃ (k : ℕ) (δ : Fin k → ℝ → ℂ), (x.im < 0 → k = 2) ∧ (x.im = 0 → k = 1) ∧ IsStar G x δ ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, δ i t ∈ trimmed G γ ∧ (δ i t ∈ tips G γ → δ i t = x) := by
  have := hT.to_subtype
  have hW : (tips G γ \ {x} ∪ ⋃ v : T, ({(v : ℂ)} ∪ ⋃ i, γ v i '' Icc 0 (1 / 2)))ᶜ ∈ 𝓝 x := by
    refine (((finite_tips hT hE).subset sdiff_subset).isClosed.union (isClosed_iUnion_of_finite
      fun v => isClosed_singleton.union (isClosed_iUnion_of_finite fun i =>
        (isCompact_Icc.image_of_continuousOn (((h.star v).continuousOn i).mono
          (Icc_subset_Icc_right (by norm_num)))).isClosed))).isOpen_compl.mem_nhds ?_
    rintro (hx'' | hx'')
    · exact hx''.2 rfl
    · refine hx.2 ?_
      obtain ⟨v, hv⟩ := mem_iUnion.1 hx''
      refine mem_iUnion.2 ⟨v, hv.imp_right fun hv => ?_⟩
      obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 hv
      exact mem_iUnion.2 ⟨i, t, ⟨ht.1, ht.2.lt_of_ne fun e' => hx' v i (e' ▸ e)⟩, e⟩
  obtain ⟨k, δ, hk, hk', hδ, hδW⟩ := hst x hx.1 _ hW
  refine ⟨k, δ, hk fun hxT => hx.2 (mem_iUnion.2 ⟨⟨x, hxT⟩, .inl rfl⟩), hk', hδ,
    fun i t ht => ⟨⟨hδ.mapsTo i ht, fun hm => hδW i ht (.inr ?_)⟩, fun hm => ?_⟩⟩
  · exact iUnion_mono (fun v => union_subset_union_right _ (iUnion_mono fun i =>
      image_mono Ico_subset_Icc_self)) hm
  · by_contra hne
    exact hδW i ht (.inl ⟨hm, hne⟩)

/-- The trimmed set is a one-manifold whose boundary points are the tips. -/
theorem exists_halves (h : IsStarFamily G T γ) (hst : HasStars G T) (hG : IsCompact G)
    (h₀ : ∀ z ∈ G, z.im ≤ 0) (hT : T.Finite) (hT₀ : ∀ z ∈ T, z.im < 0)
    (hE : (G ∩ {z | z.im = 0}).Finite) :
    ∃ (M : tips G γ → ℂ) (H : tips G γ → Set ℂ) (τ : tips G γ → tips G γ),
      (∀ x, τ x ≠ x ∧ τ (τ x) = x ∧ M (τ x) = M x ∧ Jordan.IsArc (H x) (M x) x ∧
        H x ⊆ trimmed G γ ∧ ∀ z ∈ H x, z ∈ tips G γ → z = x) ∧
      (∀ x y, x ≠ y → ∀ z ∈ H x, z ∈ H y → y = τ x ∧ z = M x) ∧
      ∀ z ∈ trimmed G γ, ∃ C ⊆ trimmed G γ, z ∈ C ∧ IsClosed C ∧ IsClosed (trimmed G γ \ C) ∧
        ∀ x : tips G γ, (x : ℂ) ∈ C → z ∈ H x ∪ H (τ x) := by
  have hU {U S : Set ℂ} (hU : IsOpen U) (hUS : G ∩ U = S) (hS : S ⊆ trimmed G γ) :
      ∃ U, IsOpen U ∧ trimmed G γ ∩ U = S :=
    ⟨U, hU, (inter_subset_inter_left _ sdiff_subset).trans_eq hUS |>.antisymm
      (subset_inter hS (hUS ▸ inter_subset_right))⟩
  refine Skein.exists_halves (h.isCompact_trimmed hG) (h.tips_subset hT₀)
    (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨k, δ, hk, -, hδ, hm⟩ := h.exists_isStar hst hT hE hx.1 fun v i e =>
      hx.2 (.inl ⟨⟨v, i⟩, e⟩)
    obtain rfl := hk ((h₀ x hx.1.1).lt_of_ne fun e => hx.2 (.inr ⟨hx.1.1, e⟩))
    obtain ⟨g, hc, hi, h0, hg, U, hUo, hUG⟩ := hδ.exists_arc
    have hmt : MapsTo g (Icc (-1) 1) (trimmed G γ \ tips G γ) := fun t ht => by
      obtain ⟨i, s, hs, e⟩ := hg t ht
      exact e ▸ ⟨(hm i s hs).1, fun h => hx.2 ((hm i s hs).2 h ▸ h)⟩
    exact ⟨g, hc, hi, h0, hmt, hU hUo hUG (image_subset_iff.2 fun t ht =>
      (hmt (Ioo_subset_Icc_self ht)).1)⟩
  · by_cases hx' : ∃ v i, γ v i (1 / 2) = x
    · obtain ⟨v, i, rfl⟩ := hx'
      have hm : MapsTo (fun t : ℝ => (1 + t) / 2) (Icc 0 1) (Icc (1 / 2) 1) := fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hm' : MapsTo (fun t : ℝ => (1 + t) / 2) (Icc 0 1) (Icc 0 1) := fun t ht =>
        Icc_subset_Icc_left (by norm_num) (hm ht)
      obtain ⟨U, hUo, hUG⟩ := (h.star v).isOpen 1 (by norm_num)
      refine ⟨fun t => γ v i ((1 + t) / 2), ((h.star v).continuousOn i).comp (by fun_prop) hm',
        fun s hs t ht e => ?_, by norm_num, fun t ht => ⟨h.mem_trimmed v i
          (hm (Ioc_subset_Icc_self ht)), ?_⟩, U \ ⋃ j : {j // j ≠ i}, γ v j '' Icc 0 1,
        hUo.sdiff (isClosed_iUnion_of_finite fun j => (isCompact_Icc.image_of_continuousOn
          ((h.star v).continuousOn j)).isClosed), Subset.antisymm ?_ ?_⟩
      · have := (h.star v).injOn i (hm' hs) (hm' ht) e
        linarith
      · rintro (⟨l, e⟩ | e)
        · rcases h.eq_or_eq (l := l) (k := ⟨v, i⟩) (by norm_num) (hm' (Ioc_subset_Icc_self ht)) e
            with e | e <;> linarith [e.2, ht.1]
        · exact (h.neg v i _ (hm' (Ioc_subset_Icc_self ht))).ne e.2
      · rintro z ⟨hz, hzU, hz'⟩
        have hzv : z ∈ G ∩ U := ⟨hz.1, hzU⟩
        rw [hUG] at hzv
        rcases hzv with rfl | hzv
        · exact absurd (mem_iUnion.2 ⟨v, .inl rfl⟩) hz.2
        · obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 hzv
          obtain rfl : j = i := by
            by_contra hj
            exact hz' (mem_iUnion.2 ⟨⟨j, hj⟩, s, Ico_subset_Icc_self hs, rfl⟩)
          have hs' : 1 / 2 ≤ s := not_lt.1 fun hs' =>
            hz.2 (mem_iUnion.2 ⟨v, .inr (mem_iUnion.2 ⟨j, s, ⟨hs.1, hs'⟩, rfl⟩)⟩)
          exact ⟨2 * s - 1, ⟨by linarith, by linarith [hs.2]⟩, by simp⟩
      · rintro _ ⟨t, ht, rfl⟩
        have ht' := Ico_subset_Icc_self ht
        have hU : γ v i ((1 + t) / 2) ∈ G ∩ U := hUG ▸ .inr (mem_iUnion.2 ⟨i, _,
          ⟨(hm' ht').1, by linarith [ht.2]⟩, rfl⟩)
        refine ⟨h.mem_trimmed v i (hm ht'), hU.2, fun hz => ?_⟩
        obtain ⟨⟨j, hj⟩, s, hs, e⟩ := mem_iUnion.1 hz
        rcases h.eq_or_eq (l := ⟨v, j⟩) (k := ⟨v, i⟩) hs (hm' ht') e with e | e
        · exact hj (by simpa using e.1)
        · linarith [e.2, ht.1]
    · push Not at hx'
      obtain ⟨k, δ, -, hk, hδ, hm⟩ := h.exists_isStar hst hT hE (h.tips_subset hT₀ hx) hx'
      obtain rfl := hk (hx.resolve_left fun ⟨l, e⟩ => hx' l.1 l.2 e).2
      obtain ⟨U, hUo, hUG⟩ := hδ.isOpen 1 (by norm_num)
      refine ⟨δ 0, hδ.continuousOn 0, hδ.injOn 0, hδ.zero 0, fun t ht => ?_, hU hUo ?_ ?_⟩
      · have ht' := Ioc_subset_Icc_self ht
        refine ⟨(hm 0 t ht').1, fun h => ht.1.ne' (hδ.injOn 0 ht' (by norm_num) ?_)⟩
        rw [(hm 0 t ht').2 h, hδ.zero]
      · rw [hUG, ← iSup_eq_iUnion, iSup_unique, Fin.default_eq_zero, union_eq_right,
          singleton_subset_iff]
        exact ⟨0, by norm_num, hδ.zero 0⟩
      · exact image_subset_iff.2 fun t ht => (hm 0 t (Ico_subset_Icc_self ht)).1

/-- The inner half of an arc of a star. -/
theorem isArc (h : IsStarFamily G T γ) (v : T) (i : Fin (m v)) :
    Jordan.IsArc (γ v i '' Icc 0 (1 / 2)) v (γ v i (1 / 2)) := by
  have hs : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc_right (by norm_num)
  have := Jordan.IsArc.of_Icc (by norm_num) (((h.star v).continuousOn i).mono hs)
    (((h.star v).injOn i).mono hs)
  rwa [(h.star v).zero] at this

/-- When `T` meets all components of `G`, each component of the trimmed set has a tip of a star. -/
theorem exists_mem (h : IsStarFamily G T γ) (hT : T.Finite) (hTG : T ⊆ G)
    (hTC : ∀ C ⊆ G, IsClosed C → IsClosed (G \ C) → C.Nonempty → (C ∩ T).Nonempty) {C : Set ℂ}
    (hC : C ⊆ trimmed G γ) (hC₁ : IsClosed C) (hC₂ : IsClosed (trimmed G γ \ C))
    (hC₀ : C.Nonempty) : ∃ v i, γ v i (1 / 2) ∈ C := by
  by_contra! hno
  have := hT.to_subtype
  have hGC : G \ C = trimmed G γ \ C ∪ (T ∪ ⋃ l : Σ v, Fin (m v), γ l.1 l.2 '' Icc 0 (1 / 2)) := by
    refine Subset.antisymm (fun y hy => ?_) (union_subset (sdiff_subset_sdiff_left sdiff_subset)
      (union_subset (fun y hy => ⟨hTG hy, fun hyC => notMem_of_mem_trimmed (hC hyC) hy⟩)
        (iUnion_subset fun l y hy => ⟨?_, fun hyC =>
          hno l.1 l.2 (eq_of_mem_trimmed hy (hC hyC) ▸ hyC)⟩)))
    · by_cases hyt : y ∈ trimmed G γ
      exacts [.inl ⟨hyt, hy.2⟩, .inr (mem_of_notMem_trimmed hy.1 hyt)]
    · obtain ⟨t, ht, rfl⟩ := hy
      exact (h.star l.1).mapsTo l.2 ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨y, hyC, hy⟩ := hTC C (hC.trans sdiff_subset) hC₁ (hGC ▸ hC₂.union (hT.isClosed.union
    (isClosed_iUnion_of_finite fun l => (h.isArc l.1 l.2).isCompact.isClosed))) hC₀
  exact notMem_of_mem_trimmed (hC hyC) hy

end IsStarFamily

end Skein
