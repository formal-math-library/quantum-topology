/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.WallPosition
import Canon.Lemmas.Skein.Wall.CoreWidth
import Canon.Lemmas.Skein.Wall.WindowShear
import Canon.Lemmas.Skein.Wall.AmbientBridge
import Canon.Lemmas.Skein.Wall.ThinWall
import Canon.Lemmas.Skein.Wall.WallBoxes
import Canon.Lemmas.Skein.Wall.ThinSet
import Canon.Lemmas.Skein.Wall.WallWindows

/-!
# Simultaneous vertical position at a wall

Finitely many boundary tangles of a thickened surface which differ only inside a closed set off
the wall over a curve `W` are put in vertical position at the wall all at once, by one and the
same construction outside that set: the cores are put in good position by an ambient isotopy,
the parts of the bands over the wall are straightened by a second one, the bands are thinned
near the wall, and the lengthwise variable is sheared in finitely many windows.

## Main results

* `Skein.KRel.exists_isWallVertical_of_isCoreGood`: vertical position for tangles whose cores
  are in good position, with the straightening diffeotopy and the width functions.
* `Skein.KRel.exists_isWallVertical_of_runsAlong`: the tangles are isotopic to tangles with
  parametrisations in vertical position at the wall, which agree with the given ones in the
  closed set, their sets being the images of the given sets, with one set removed from all of
  them, under one injective map.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]

namespace KRel



/-- **Vertical position for cores in good position.**  Let finitely many parametrisations of
boundary tangles have cores in good position with respect to the wall, and let them run along
each other outside a closed set `B` over a closed set `Q` off the wall.  Then there are an
interior diffeotopy `Θ` of the thickened surface, fixing the points over `Q` and over the
boundary, and width functions such that the tangles made of the thinned bands, carried along by
the end of `Θ`, have parametrisations in vertical position at the wall, which agree with the
given ones at the parameters of the points of `B`; the thinning removes one and the same set
`R`, disjoint from `B`, from all of them. -/
theorem exists_isWallVertical_of_isCoreGood [T2Space S] [SecondCountableTopology S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {W : Set S}
    (hW : IsWallCurve I W) {ι : Type*} [Finite ι] {n m : ι → ℕ}
    {c : ∀ k, Fin (n k) → ℝ × ℝ → S × ℝ} {a : ∀ k, Fin (m k) → ℝ × ℝ → S × ℝ}
    (hp : ∀ k, IsTangleParam I (I.boundary S) (c k) (a k))
    (hgood : ∀ k, IsCoreGood o W (c k) (a k)) {Q : Set S} (hQ : IsClosed Q)
    (hQW : Disjoint Q W) {B : Set (S × ℝ)} (hBc : IsClosed B) (hBQ : B ⊆ Prod.fst ⁻¹' Q)
    (hB : ∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim (c k) (a k) x (s, t) ∈ B →
      ∀ t' ∈ Icc (-1 : ℝ) 1, Sum.elim (c k) (a k) x (s, t') ∈ B)
    (hrun : ∀ k l x, ∀ s ∈ coreDom (n := n k) (m := m k) x, core (c k) (a k) x s ∉ B →
      (core (c k) (a k) x s).1 ∉ I.boundary S → RunsAlongAt (c k) (a k) (c l) (a l) x s) :
    ∃ (Θ : ℝ → S × ℝ → S × ℝ) (R : Set (S × ℝ)) (ρc : ∀ k, Fin (n k) → ℝ → ℝ)
      (ρa : ∀ k, Fin (m k) → ℝ → ℝ) (c' : ∀ k, Fin (n k) → ℝ × ℝ → S × ℝ)
      (a' : ∀ k, Fin (m k) → ℝ × ℝ → S × ℝ),
      IsInteriorDiffeotopy (I.prod 𝓘(ℝ, ℝ)) Θ ∧
      (∀ u, ∀ y : S × ℝ, y.1 ∈ Q ∪ I.boundary S → Θ u y = y) ∧ Disjoint R B ∧
      ∀ k, ((∀ i, ContDiff ℝ ∞ (ρc k i)) ∧ (∀ i t, ρc k i (t + 1) = ρc k i t) ∧
          (∀ i t, ρc k i t ∈ Ioc (0 : ℝ) 1) ∧ (∀ j, ContDiff ℝ ∞ (ρa k j)) ∧
          (∀ j t, ρa k j t ∈ Ioc (0 : ℝ) 1) ∧ (∀ j, ρa k j 0 = 1) ∧ ∀ j, ρa k j 1 = 1) ∧
        IsTangleParam I (I.boundary S) (c' k) (a' k) ∧ IsWallVertical I W (c' k) (a' k) ∧
        bandSystemSet (c' k) (a' k) =
          bandSystemSet (fun i => Θ 1 ∘ c k i ∘ thinMap (ρc k i))
            (fun j => Θ 1 ∘ a k j ∘ thinMap (ρa k j)) ∧
        (∀ σ : Fin (m k) → Bool → ℤˣ, bandEnds (a' k) σ =
          bandEnds (fun j => Θ 1 ∘ a k j ∘ thinMap (ρa k j)) σ) ∧
        bandSystemSet (c' k) (a' k) = Θ 1 '' (bandSystemSet (c k) (a k) \ R) ∧
        ∀ x, ∀ s ∈ coreDom (n := n k) (m := m k) x, ∀ t ∈ Icc (-1 : ℝ) 1,
          Sum.elim (c k) (a k) x (s, t) ∈ B →
          Sum.elim (c' k) (a' k) x (s, t) = Sum.elim (c k) (a k) x (s, t) := by
  classical
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hWc : IsClosed W := hW.isClosed
  have hWbd : Disjoint W (I.boundary S) := hW.2.1
  have hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source := fun x hx => by
    obtain ⟨e, ψ, h, hx', -⟩ := exists_isWallChart hE o hW hx Filter.univ_mem
    exact ⟨e, ψ, h, hx'⟩
  have hbdry : ∀ y : S × ℝ, y ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ y.1 ∈ I.boundary S := by
    intro y
    rw [ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
  have hbdc : IsClosed ((I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) :=
    ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
  -- the straightening diffeotopy and the boxes
  set A : Set (S × ℝ) := Prod.fst ⁻¹' (Q ∪ I.boundary S) with hAdef
  have hAc : IsClosed A :=
    (hQ.union (ModelWithCorners.isClosed_boundary (n := ∞) (by simp))).preimage continuous_fst
  have hAW : Disjoint A (Prod.fst ⁻¹' W) := by
    rw [disjoint_left]
    rintro y (hy | hy) hyW
    · exact disjoint_left.1 hQW hy hyW
    · exact disjoint_left.1 hWbd hyW hy
  have hBA : B ⊆ A := fun y hy => Or.inl (hBQ hy)
  have hrunW : ∀ k l x, ∀ s ∈ coreDom (n := n k) (m := m k) x, (core (c k) (a k) x s).1 ∈ W →
      RunsAlongAt (c k) (a k) (c l) (a l) x s := by
    intro k l x s hs hsW
    refine hrun k l x s hs (fun hsB => ?_) fun hbd => ?_
    · exact disjoint_left.1 hQW (hBQ hsB) hsW
    · exact disjoint_left.1 hWbd hsW hbd
  obtain ⟨Θ, hΘ, hΘA, hΘW, hbox⟩ := exists_isWallBox_of_runsAlong hE o hW hp
    (fun k => (hgood k).1) hrunW hAc hAW
  -- the wall parameters are finite; a box for each of them
  have hfin : ∀ k, (wallParams W (c k) (a k)).Finite := by
    intro k
    have h1 : IsCoreTransverse o W (c k) (clampArc (a k)) := by
      unfold IsCoreTransverse
      rw [core_clampArc]
      exact (hgood k).1
    have h2 := h1.finite_wallParams hWc hchart (hp k).isTangleGerm_clampArc
    unfold wallParams at h2 ⊢
    rwa [core_clampArc] at h2
  have hbox' : ∀ k (q : (Fin (n k) ⊕ Fin (m k)) × ℝ), q ∈ wallParams W (c k) (a k) →
      ∃ (τ : ℝ → ℝ) (δ t₀ : ℝ), IsWallBox I W (Θ 1) (Sum.elim (c k) (a k) q.1) q.2 τ δ t₀ ∧
        Icc (q.2 - δ) (q.2 + δ) ⊆ interior (coreDom (n := n k) (m := m k) q.1) ∧
        ∀ s₁ ∈ Icc (q.2 - δ) (q.2 + δ), core (c k) (a k) q.1 s₁ ∉ A :=
    fun k q hq => hbox k q.1 q.2 (Icc_subset_coreDom q.1 hq.1) hq.2.2
  choose! τb δb tb hbx using hbox'
  -- the compact set on which the bands are thinned most
  set K : ∀ k, Fin (n k) ⊕ Fin (m k) → Set (ℝ × ℝ) := fun k x =>
    (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩ (fun p => (Sum.elim (c k) (a k) x p).1) ⁻¹' W with hK
  have hsubdom : ∀ k (x : Fin (n k) ⊕ Fin (m k)),
      Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆ coreDom (n := n k) (m := m k) x ×ˢ Icc (-1 : ℝ) 1 :=
    fun k x => prod_mono (Icc_subset_coreDom x) Subset.rfl
  have hKc : ∀ k x, IsCompact (K k x) := by
    intro k x
    have hcont : ContinuousOn (fun p => (Sum.elim (c k) (a k) x p).1)
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
      continuous_fst.comp_continuousOn (((hp k).continuousOn_elim x).mono (hsubdom k x))
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) hWc)
      inter_subset_left
  have hcorecont : ∀ k (x : Fin (n k) ⊕ Fin (m k)),
      ContinuousOn (core (c k) (a k) x) (coreDom (n := n k) (m := m k) x) := by
    intro k x
    have h1 : ContinuousOn (fun s : ℝ => Sum.elim (c k) (a k) x (s, 0))
        (coreDom (n := n k) (m := m k) x) :=
      ((hp k).continuousOn_elim x).comp (by fun_prop) fun s hs => ⟨hs, h0⟩
    exact h1.congr fun s _ => core_eq_elim _ _ x s
  set F : Set (S × ℝ) := ⋃ k, (⋃ x, (fun p : ℝ × ℝ => core (c k) (a k) x p.1) '' K k x) ∪
    ⋃ q ∈ wallParams W (c k) (a k),
      core (c k) (a k) q.1 '' Icc (q.2 - δb k q) (q.2 + δb k q) with hF
  have hFc : IsCompact F := by
    refine isCompact_iUnion fun k => IsCompact.union (isCompact_iUnion fun x => ?_)
      ((hfin k).isCompact_biUnion fun q hq => ?_)
    · refine (hKc k x).image_of_continuousOn ?_
      exact ((hcorecont k x).comp continuous_fst.continuousOn fun p hp =>
        Icc_subset_coreDom x hp.1.1)
    · exact isCompact_Icc.image_of_continuousOn ((hcorecont k q.1).mono
        ((hbx k q hq).2.1.trans interior_subset))
  set A₁ : Set (S × ℝ) := B ∪ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) with hA₁
  have hA₁A : A₁ ⊆ A := by
    rintro y (hy | hy)
    · exact hBA hy
    · exact Or.inr ((hbdry y).1 hy)
  have hA₁F : Disjoint A₁ F := by
    rw [disjoint_left]
    intro y hyA hyF
    obtain ⟨k, hyk⟩ := mem_iUnion.1 hyF
    rcases hyk with hyk | hyk
    · obtain ⟨x, ⟨s, t⟩, ⟨⟨hs, ht⟩, hsW⟩, rfl⟩ := mem_iUnion.1 hyk
      have hsd : s ∈ coreDom (n := n k) (m := m k) x := Icc_subset_coreDom x hs
      have hsW' : (Sum.elim (c k) (a k) x (s, t)).1 ∈ W := hsW
      rcases hyA with hyB | hybd
      · have h1 := hB k x s hsd 0 h0 (by rwa [← core_eq_elim]) t ht
        exact disjoint_left.1 hQW (hBQ h1) hsW'
      · have h1 := (hbdry _).1 ((hp k).1.transversal_mem_boundary hsd h0 ht
          (by rwa [← core_eq_elim]))
        exact disjoint_left.1 hWbd hsW' h1
    · obtain ⟨q, hq, s₁, hs₁, rfl⟩ := mem_iUnion₂.1 hyk
      exact (hbx k q hq).2.2 s₁ hs₁ (hA₁A hyA)
  obtain ⟨f, hf, hf01, hf0, hf1⟩ := exists_contMDiff_cutoff (I := I) (hBc.union hbdc) hFc hA₁F
  have hf0' : ∀ y ∈ A₁, f y = 0 := hf0.self_of_nhdsSet
  have hf1' : ∀ y ∈ F, f y = 1 := hf1.self_of_nhdsSet
  -- the width of the thinned bands
  obtain ⟨κ, hκ, hshear⟩ :=
    exists_isWallVertical_of_isWallWindows.{_, _, _, 0} (I := I) (S := S)
  have hfW : ∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x, ∀ t ∈ Icc (-1 : ℝ) 1,
      (Sum.elim (c k) (a k) x (s, t)).1 ∈ W → f (core (c k) (a k) x s) = 1 := by
    intro k x s hs t ht hsW
    refine hf1' _ (mem_iUnion.2 ⟨k, Or.inl (mem_iUnion.2 ⟨x, ?_⟩)⟩)
    rcases x with i | j
    · have hper := (hp k).1.1.2.1 i
      have e1 : ∀ t' : ℝ, c k i (Int.fract s, t') = c k i (s, t') := fun t' => by
        have h1 := apply_add_int_of_periodic hper ⌊s⌋ (Int.fract s) t'
        rw [Int.fract_add_floor] at h1
        exact h1.symm
      refine ⟨(Int.fract s, t), ⟨⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ht⟩, ?_⟩, ?_⟩
      · show (c k i (Int.fract s, t)).1 ∈ W
        rw [e1]
        exact hsW
      · exact e1 0
    · exact ⟨(s, t), ⟨⟨hs, ht⟩, hsW⟩, rfl⟩
  have hwin := fun k => exists_isWallWindows_of_isWallBox hW (hp k) (hgood k).2 (hfin k)
    (hΘ.contMDiff_apply 1).continuous (hΘW 1) hf01 (hfW k)
    (fun q hq => ⟨τb k q, δb k q, tb k q, (hbx k q hq).1, (hbx k q hq).2.1, fun s₁ hs₁ =>
      hf1' _ (mem_iUnion.2 ⟨k, Or.inr (mem_iUnion₂.2 ⟨q, hq, s₁, hs₁, rfl⟩)⟩)⟩) hκ
  choose w₀ hw₀pos hw₀1 hw₀ using hwin
  obtain ⟨w', hw'pos, hw'le⟩ := exists_pos_forall_le_of_finite hw₀pos
  set w : ℝ := min w' 1 with hwdef
  have hwpos : 0 < w := lt_min hw'pos one_pos
  have hw1 : w ≤ 1 := min_le_right _ _
  have hwle : ∀ k, w ≤ w₀ k := fun k => (min_le_left _ _).trans (hw'le k)
  set r : S × ℝ → ℝ := fun y => 1 - (1 - w) * f y with hrdef
  have hr : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ r := contMDiff_const.sub (contMDiff_const.mul hf)
  have hr01 : ∀ y, r y ∈ Ioc (0 : ℝ) 1 := by
    intro y
    obtain ⟨h1, h2⟩ := hf01 y
    constructor
    · show 0 < 1 - (1 - w) * f y
      nlinarith
    · show 1 - (1 - w) * f y ≤ 1
      nlinarith
  have hr1 : ∀ y ∈ A₁, r y = 1 := fun y hy => by
    show 1 - (1 - w) * f y = 1
    rw [hf0' y hy, mul_zero, sub_zero]
  have hrbd : ∀ᶠ y in 𝓝ˢ ((I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)), r y = 1 :=
    (hf0.filter_mono (nhdsSet_mono subset_union_right)).mono fun y hy => by
      show 1 - (1 - w) * f y = 1
      rw [hy, mul_zero, sub_zero]
  have hwidth := fun k => (hp k).exists_width hr hr01 hrbd
  choose ρc ρa hρc hρper hρc01 hρa hρa01 hρa0 hρa1 hρcr hρar using hwidth
  -- the thinned bands, carried along by the diffeotopy
  have hp3 : ∀ k, IsTangleParam I (I.boundary S) (fun i => Θ 1 ∘ c k i ∘ thinMap (ρc k i))
      fun j => Θ 1 ∘ a k j ∘ thinMap (ρa k j) := fun k =>
    ((hp k).thin (hρc k) (hρper k) (hρc01 k) (hρa k) (hρa01 k) (hρa0 k)
      (hρa1 k)).comp_diffeotopy hΘ h11
  have helim3 : ∀ k y, ∀ s ∈ coreDom (n := n k) (m := m k) y, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim (fun i => Θ 1 ∘ c k i ∘ thinMap (ρc k i))
        (fun j => Θ 1 ∘ a k j ∘ thinMap (ρa k j)) y (s, t) =
      Θ 1 (Sum.elim (c k) (a k) y (s, (1 - (1 - w) * f (core (c k) (a k) y s)) * t)) := by
    rintro k (i | j) s hs t ht
    · show Θ 1 (c k i (s, ρc k i s * t)) = _
      rw [hρcr k i s]
      rfl
    · show Θ 1 (a k j (s, ρa k j s * t)) = _
      rw [hρar k j s hs]
      rfl
  have hwindows := fun k => hw₀ k w ⟨hwpos, hwle k⟩ (helim3 k)
  choose Ξ hΞ kk s₀ δw τw hwinW hwinf using hwindows
  have hS := fun k => haveI := hΞ k
    hshear (hp3 k) (hwinW k)
  choose c4 a4 hp4 hvert hset4 hends4 hout4 using hS
  -- the removed set
  obtain ⟨R, hRB, hR⟩ := exists_removed_set hp hr01 (fun y hy => hr1 y (Or.inl hy))
    (fun y hy => hr1 y (Or.inr hy)) hB hrun
  refine ⟨Θ, R, ρc, ρa, c4, a4, hΘ, fun u y hy => hΘA u y hy, hRB, fun k =>
    ⟨⟨hρc k, hρper k, hρc01 k, hρa k, hρa01 k, hρa0 k, hρa1 k⟩, hp4 k, hvert k, hset4 k,
      hends4 k, ?_, ?_⟩⟩
  · rw [hset4 k]
    have e1 : bandSystemSet (fun i => Θ 1 ∘ c k i ∘ thinMap (ρc k i))
        (fun j => Θ 1 ∘ a k j ∘ thinMap (ρa k j)) =
        Θ 1 '' bandSystemSet (fun i => c k i ∘ thinMap (ρc k i))
          (fun j => a k j ∘ thinMap (ρa k j)) :=
      TangleStack.bandSystemSet_comp _ _ _
    rw [e1, bandSystemSet_thin_eq_thinSet (hρcr k) (hρar k), hR k]
  · intro x s hs t ht hmem
    have hcoreB : core (c k) (a k) x s ∈ B := by
      have h1 := hB k x s hs t ht hmem 0 h0
      rwa [← core_eq_elim] at h1
    have hf0c : f (core (c k) (a k) x s) = 0 := hf0' _ (Or.inl hcoreB)
    have hnot : ∀ ξ, kk k ξ = x → ∀ z : ℤ, δw k ξ ≤ |s - s₀ k ξ - z| := by
      intro ξ hξ z
      by_contra hlt
      rw [not_le] at hlt
      have h1 : f (core (c k) (a k) (kk k ξ) (s - z)) = 1 :=
        hwinf k ξ (s - z) (by rwa [show s - z - s₀ k ξ = s - s₀ k ξ - z by ring])
      have h2 : core (c k) (a k) (kk k ξ) (s - z) = core (c k) (a k) x s := by
        have hsub := (hwinW k).subset ξ
        rw [hξ] at hsub ⊢
        rcases x with i | j
        · have h3 := apply_add_int_of_periodic ((hp k).1.1.2.1 i) z (s - z) 0
          rw [sub_add_cancel] at h3
          exact h3.symm
        · have hmemI : s - z ∈ Icc (s₀ k ξ - δw k ξ) (s₀ k ξ + δw k ξ) := by
            obtain ⟨h3, h4⟩ := abs_lt.1 hlt
            constructor <;> linarith
          have h5 := hsub hmemI
          rw [coreDom_inr, interior_Icc] at h5
          have hs' : s ∈ Icc (0 : ℝ) 1 := hs
          have hz : z = 0 := by
            have h6 : (z : ℝ) < 1 := by linarith [h5.1, hs'.2]
            have h7 : (-1 : ℝ) < z := by linarith [h5.2, hs'.1]
            have h8 : z < 1 := by exact_mod_cast h6
            have h9 : -1 < z := by exact_mod_cast h7
            omega
          rw [hz, Int.cast_zero, sub_zero]
      rw [h2, hf0c] at h1
      exact zero_ne_one h1
    rw [hout4 k x s t ht hnot, helim3 k x s hs t ht, hf0c, mul_zero, sub_zero, one_mul]
    exact hΘA 1 _ (hBA hmem)


/-- **Simultaneous vertical position, relative to a closed set off the wall.**  Let
finitely many parametrisations of boundary tangles run along each other at all parameters whose
core point is outside a closed set `B` and not over the boundary, where `B` lies over a closed
set `Q` off the wall and contains every transversal of the bands which it meets.  Then all the
tangles are isotopic to tangles with parametrisations in vertical position at the wall, with
the same ends, which agree with the given ones at the parameters of the points of `B`, and
whose sets are the images, under one injective map `Φ` fixing the points over `Q` and over the
boundary, of the given sets with one and the same set `R`, disjoint from `B`, removed. -/
theorem exists_isWallVertical_of_runsAlong [T2Space S] [SecondCountableTopology S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {W : Set S}
    (hW : IsWallCurve I W) {ι : Type*} [Finite ι] {n m : ι → ℕ}
    {c : ∀ k, Fin (n k) → ℝ × ℝ → S × ℝ} {a : ∀ k, Fin (m k) → ℝ × ℝ → S × ℝ}
    (hp : ∀ k, IsTangleParam I (I.boundary S) (c k) (a k)) {Q : Set S} (hQ : IsClosed Q)
    (hQW : Disjoint Q W) {B : Set (S × ℝ)} (hBc : IsClosed B) (hBQ : B ⊆ Prod.fst ⁻¹' Q)
    (hB : ∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim (c k) (a k) x (s, t) ∈ B →
      ∀ t' ∈ Icc (-1 : ℝ) 1, Sum.elim (c k) (a k) x (s, t') ∈ B)
    (hrun : ∀ k l x, ∀ s ∈ coreDom (n := n k) (m := m k) x, core (c k) (a k) x s ∉ B →
      (core (c k) (a k) x s).1 ∉ I.boundary S → RunsAlongAt (c k) (a k) (c l) (a l) x s) :
    ∃ (Φ : S × ℝ → S × ℝ) (R : Set (S × ℝ)) (c' : ∀ k, Fin (n k) → ℝ × ℝ → S × ℝ)
      (a' : ∀ k, Fin (m k) → ℝ × ℝ → S × ℝ),
      Injective Φ ∧ (∀ x : S × ℝ, x.1 ∈ Q ∪ I.boundary S → Φ x = x) ∧ Disjoint R B ∧
      ∀ k, ∃ h' : IsTangleParam I (I.boundary S) (c' k) (a' k),
        IsWallVertical I W (c' k) (a' k) ∧
        (∀ σ : Fin (m k) → Bool → ℤˣ,
          (StatedTangle.ofParam (hp k) σ).IsotopicB (StatedTangle.ofParam h' σ)) ∧
        (∀ σ : Fin (m k) → Bool → ℤˣ, bandEnds (a' k) σ = bandEnds (a k) σ) ∧
        bandSystemSet (c' k) (a' k) = Φ '' (bandSystemSet (c k) (a k) \ R) ∧
        (∀ i s, ∀ t ∈ Icc (-1 : ℝ) 1, c k i (s, t) ∈ B → c' k i (s, t) = c k i (s, t)) ∧
        ∀ j, ∀ p ∈ bandRect, a k j p ∈ B → a' k j p = a k j p := by
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source := fun x hx => by
    obtain ⟨e, ψ, h, hx', -⟩ := exists_isWallChart hE o hW hx Filter.univ_mem
    exact ⟨e, ψ, h, hx'⟩
  -- the cores are put in good position
  obtain ⟨Ψ, hΨs, hΨ0, hΨfix, -, hΨgood, -⟩ := exists_diffeomorph_family_isCoreGood o
    hW.isClosed hchart (fun k => (hp k).isTangleGerm_clampArc) hQ hQW (κ := Empty)
    (K := fun k => k.elim) (U := fun k => k.elim) (fun k => k.elim) (fun k => k.elim)
    fun k => k.elim
  have hΨ : IsInteriorDiffeotopy (I.prod 𝓘(ℝ, ℝ)) fun v x => Ψ v x :=
    isInteriorDiffeotopy_of_diffeomorph hΨs hΨ0 fun v x hx => hΨfix v x (Or.inr (by
      rw [ModelWithCorners.boundary_of_boundaryless_right] at hx
      exact hx.1))
  have hfix1 : ∀ x : S × ℝ, x.1 ∈ Q ∪ I.boundary S → Ψ 1 x = x := fun x hx => hΨfix 1 x hx
  have hBfix : ∀ y ∈ B, Ψ 1 y = y := fun y hy => hfix1 y (Or.inl (hBQ hy))
  have hBmem : ∀ y, Ψ 1 y ∈ B → y ∈ B := by
    intro y hy
    have h1 : Ψ 1 (Ψ 1 y) = Ψ 1 y := hBfix _ hy
    rwa [(Ψ 1).injective h1] at hy
  have hp1 : ∀ k, IsTangleParam I (I.boundary S) (fun i => (fun x => Ψ 1 x) ∘ c k i)
      fun j => (fun x => Ψ 1 x) ∘ a k j := fun k => (hp k).comp_diffeotopy hΨ h11
  have helim1 : ∀ k x p, Sum.elim (fun i => (fun x => Ψ 1 x) ∘ c k i)
      (fun j => (fun x => Ψ 1 x) ∘ a k j) x p = Ψ 1 (Sum.elim (c k) (a k) x p) := by
    rintro k (i | j) p <;> rfl
  have hcore1 : ∀ k x s, core (fun i => (fun x => Ψ 1 x) ∘ c k i)
      (fun j => (fun x => Ψ 1 x) ∘ a k j) x s = Ψ 1 (core (c k) (a k) x s) := by
    rintro k (i | j) s <;> rfl
  have hgood1 : ∀ k, IsCoreGood o W (fun i => (fun x => Ψ 1 x) ∘ c k i)
      fun j => (fun x => Ψ 1 x) ∘ a k j := by
    intro k
    have h1 : IsCoreGood o W (fun i => (fun x => Ψ 1 x) ∘ c k i)
        (clampArc fun j => (fun x => Ψ 1 x) ∘ a k j) := hΨgood k
    unfold IsCoreGood IsCoreTransverse HasDistinctWallHeights at h1 ⊢
    rwa [core_clampArc] at h1
  have hB1 : ∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim (fun i => (fun x => Ψ 1 x) ∘ c k i) (fun j => (fun x => Ψ 1 x) ∘ a k j) x (s, t) ∈
        B → ∀ t' ∈ Icc (-1 : ℝ) 1, Sum.elim (fun i => (fun x => Ψ 1 x) ∘ c k i)
          (fun j => (fun x => Ψ 1 x) ∘ a k j) x (s, t') ∈ B := by
    intro k x s hs t ht hmem t' ht'
    rw [helim1] at hmem ⊢
    have h1 := hB k x s hs t ht (hBmem _ hmem) t' ht'
    rwa [hBfix _ h1]
  have hrun1 : ∀ k l x, ∀ s ∈ coreDom (n := n k) (m := m k) x,
      core (fun i => (fun x => Ψ 1 x) ∘ c k i) (fun j => (fun x => Ψ 1 x) ∘ a k j) x s ∉ B →
      (core (fun i => (fun x => Ψ 1 x) ∘ c k i) (fun j => (fun x => Ψ 1 x) ∘ a k j) x s).1 ∉
        I.boundary S →
      RunsAlongAt (fun i => (fun x => Ψ 1 x) ∘ c k i) (fun j => (fun x => Ψ 1 x) ∘ a k j)
        (fun i => (fun x => Ψ 1 x) ∘ c l i) (fun j => (fun x => Ψ 1 x) ∘ a l j) x s := by
    intro k l x s hs hsB hsbd
    rw [hcore1] at hsB hsbd
    have h1 : core (c k) (a k) x s ∉ B := fun h => hsB (by rwa [hBfix _ h])
    have h2 : (core (c k) (a k) x s).1 ∉ I.boundary S := fun h =>
      hsbd (by rwa [hfix1 _ (Or.inr h)])
    exact (hrun k l x s hs h1 h2).comp_left fun x => Ψ 1 x
  -- vertical position for the moved tangles
  obtain ⟨Θ, R, ρc, ρa, c', a', hΘ, hΘfix, hRB, hk⟩ :=
    exists_isWallVertical_of_isCoreGood hE o hW hp1 hgood1 hQ hQW hBc hBQ hB1 hrun1
  have hΞ := hΘ.comp hΨ
  refine ⟨Θ 1 ∘ fun x => Ψ 1 x, (fun x => Ψ 1 x) ⁻¹' R, c', a',
    (hΘ.injective 1 h11).comp (Ψ 1).injective, fun x hx => ?_, ?_, fun k => ?_⟩
  · show Θ 1 (Ψ 1 x) = x
    rw [hfix1 x hx, hΘfix 1 x hx]
  · rw [disjoint_left]
    intro y hyR hyB
    have h1 : Ψ 1 y ∈ R := hyR
    rw [hBfix y hyB] at h1
    exact disjoint_left.1 hRB h1 hyB
  · obtain ⟨⟨hρc, hper, hc01, hρa, ha01, ha0, ha1⟩, hp', hvert, hset, hends, hsetR, hpar⟩ := hk k
    refine ⟨hp', hvert, fun σ => ?_, fun σ => ?_, ?_, fun i s t ht hmem => ?_,
      fun j p hp hmem => ?_⟩
    · refine StatedTangle.isotopicB_thin_comp_diffeotopy (hp k) σ hρc hper hc01 hρa ha01 ha0 ha1
        hΞ (StatedTangle.ofParam_val _ _) ?_
      rw [StatedTangle.ofParam_val]
      exact Prod.ext hset (hends σ)
    · rw [hends σ]
      have e1 := ((hp1 k).thin hρc hper hc01 hρa ha01 ha0 ha1).bandEnds_comp_diffeotopy hΘ h11 σ
      have e2 := (hp k).bandEnds_comp_diffeotopy hΨ h11 σ
      exact e1.trans ((bandEnds_thin ha0 ha1 σ).trans e2)
    · rw [hsetR]
      have e2 : bandSystemSet (fun i => (fun x => Ψ 1 x) ∘ c k i)
          (fun j => (fun x => Ψ 1 x) ∘ a k j) = (fun x => Ψ 1 x) '' bandSystemSet (c k) (a k) :=
        TangleStack.bandSystemSet_comp _ _ _
      rw [e2, ← image_sdiff_preimage, image_image]
      rfl
    · have h1 := hpar (Sum.inl i) s (mem_univ s) t ht (by
        show Ψ 1 (c k i (s, t)) ∈ B
        rwa [hBfix _ hmem])
      exact h1.trans (hBfix _ hmem)
    · have h1 := hpar (Sum.inr j) p.1 hp.1 p.2 hp.2 (by
        show Ψ 1 (a k j p) ∈ B
        rwa [hBfix _ hmem])
      exact h1.trans (hBfix _ hmem)

end KRel

end Skein
