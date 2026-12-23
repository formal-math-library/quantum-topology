/-
Free stabilisations of numbered diagrams lead from link diagrams to link diagrams.
-/
import Canon.Lemmas.Links5.Proofs.LinkDiagram.PairedRegions

/-!
# Regions and free stabilisations

A free stabilisation of a numbered diagram whose regions pair the basepoints along the components of
a link has this property again: the new pair is inserted in the cycle of the pair that is split.

## Main results

* `Links5.mem_region_of_isFreeDisc`: the old regions outside the new circles.
* `Links5.IsPaired.of_isFreeStep`: free stabilisations keep the diagrams of links.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Links5

open FloerAnalysis FloerAnalysis.Link FloerAnalysis.BP Published5

variable {l k : ℕ}

section Disc

variable {D : PointedDiagram} {Z : Set D.Surface} {p : D.Surface} {ψ : ℂ → D.Surface} {O : Set ℂ}

/-- The points of a family of circles with one more circle. -/
theorem iUnion_eq_of_range_insert {X : Type*} {n m : ℕ} {γ : Fin n → Circle → X}
    {γ' : Fin m → Circle → X} {C : Set X}
    (h : range (range ∘ γ') = insert C (range (range ∘ γ))) :
    ⋃ i, range (γ' i) = C ∪ ⋃ i, range (γ i) := by
  rw [← sUnion_range, ← sUnion_range, ← sUnion_insert]
  exact congrArg sUnion h

/-- A region which holds the centre of a free disc and misses a round circle about it lies inside
the circle. -/
theorem region_subset_ball (h : IsFreeDisc D Z p ψ O) {c : ℂ} (hc : ‖c‖ = 1 / 2) {X : Set D.Surface}
    (hX : Disjoint X (ψ '' sphere c 1)) :
    connectedComponentIn X (ψ 0) ⊆ ψ '' ball c 1 := by
  have hb : closedBall c 1 ⊆ O := fun z hz => h.subset (by
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_closedBall_zero_iff]
    have := norm_add_le (z - c) c
    rw [sub_add_cancel] at this
    linarith)
  by_cases h0 : ψ 0 ∈ X
  · have ho := h.isDisc.isOpen_image isOpen_ball (ball_subset_closedBall.trans hb)
    have hcl : IsClosed (ψ '' closedBall c 1) := ((isCompact_closedBall c 1).image_of_continuousOn
      (h.isDisc.contMDiffOn.continuousOn.mono hb)).isClosed
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union ho hcl.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) (fun x hx => ?_)
      ⟨ψ 0, mem_connectedComponentIn h0, mem_image_of_mem ψ (by simp [hc]; norm_num)⟩
    have hxX := connectedComponentIn_subset _ _ hx
    by_cases hxb : x ∈ ψ '' closedBall c 1
    · obtain ⟨z, hz, rfl⟩ := hxb
      rcases (mem_closedBall.1 hz).lt_or_eq with hz | hz
      · exact Or.inl (mem_image_of_mem ψ hz)
      · exact absurd (mem_image_of_mem ψ hz) (disjoint_left.1 hX hxX)
    · exact Or.inr hxb
  · rw [connectedComponentIn_eq_empty h0]
    exact empty_subset _

/-- **Regions of a free stabilisation.**  Outside the new circle a point stays in the region of its
basepoint. -/
theorem mem_region_of_isFreeDisc {P : LinkPointed k} {Z : Set P.D.Surface} {p : P.D.Surface}
    {ψ : ℂ → P.D.Surface} (h : IsFreeDisc P.D Z p ψ O) {c : ℂ} (hc : ‖c‖ = 1 / 2) {n m : ℕ}
    {γ : Fin n → Circle → P.D.Surface} {γ' : Fin m → Circle → P.D.Surface}
    (hγ : ⋃ i, range (γ' i) = ψ '' sphere c 1 ∪ ⋃ i, range (γ i))
    (hu : ∀ p ∉ ⋃ i, range (γ i), ∃! m, P.D.w m ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ p)
    (hu' : ∀ p ∉ ⋃ i, range (γ' i), ∃ m,
      h.stabilised.w m ∈ connectedComponentIn (⋃ i, range (γ' i))ᶜ p) {a : Fin k}
    (ha : P.w a ∉ ⋃ i, range (γ i)) {q : P.D.Surface}
    (hq : q ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ (P.w a)) (hqb : q ∉ ψ '' closedBall c 1) :
    q ∈ connectedComponentIn (⋃ i, range (γ' i))ᶜ (P.w a) := by
  have hqγ : q ∉ ⋃ i, range (γ i) := connectedComponentIn_subset _ _ hq
  have hqγ' : q ∉ ⋃ i, range (γ' i) := by
    rw [hγ]
    exact fun h => h.elim (fun h => hqb (image_mono sphere_subset_closedBall h)) hqγ
  obtain ⟨m, hm⟩ := hu' q hqγ'
  have hsub : (⋃ i, range (γ' i))ᶜ ⊆ (⋃ i, range (γ i))ᶜ :=
    compl_subset_compl.2 (hγ ▸ subset_union_right)
  have hmem : h.stabilised.w m ∈ insert (ψ 0) (range P.D.w) := h.range_w ▸ mem_range_self m
  rcases hmem with h0 | ⟨b, hb⟩
  · rw [h0] at hm
    have hq0 : q ∈ connectedComponentIn (⋃ i, range (γ' i))ᶜ (ψ 0) := by
      rw [← connectedComponentIn_eq hm]
      exact mem_connectedComponentIn hqγ'
    exact absurd (image_mono ball_subset_closedBall (region_subset_ball h hc
      (X := (⋃ i, range (γ' i))ᶜ) (disjoint_left.2 fun x hx hx' => hx (hγ ▸ Or.inl hx')) hq0)) hqb
  · rw [← hb] at hm
    have h1 := connectedComponentIn_mono q hsub hm
    obtain ⟨a', ha'⟩ := P.range_w ▸ mem_range_self a
    have h2 : P.D.w a' ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ q := by
      rw [ha', ← connectedComponentIn_eq hq]
      exact mem_connectedComponentIn ha
    rw [← ha', ← (hu q hqγ).unique h1 h2, ← connectedComponentIn_eq hm]
    exact mem_connectedComponentIn hqγ'

end Disc

/-- The cycles of a permutation in which a last element is inserted before `c`. -/
theorem sameCycle_insert {ν : Equiv.Perm (Fin k)} {ν' : Equiv.Perm (Fin (k + 1))} {c : Fin k}
    (h1 : ∀ a, ν a ≠ c → ν' a.castSucc = (ν a).castSucc)
    (h2 : ∀ a, ν a = c → ν' a.castSucc = Fin.last k) (h3 : ν' (Fin.last k) = c.castSucc)
    {X : Type*} {C : Fin k → X} (hC : ∀ i j, C i = C j ↔ ν.SameCycle i j) (i j : Fin (k + 1)) :
    (Fin.snoc C (C c) : Fin (k + 1) → X) i = (Fin.snoc C (C c) : Fin (k + 1) → X) j ↔
      ν'.SameCycle i j := by
  set r : Fin (k + 1) → Fin k := Fin.snoc id c
  have hr : ∀ i, (Fin.snoc C (C c) : Fin (k + 1) → X) i = C (r i) := fun i => by
    refine Fin.lastCases ?_ (fun a => ?_) i <;> simp [r]
  have hlast : ν'.SameCycle (Fin.last k) c.castSucc := ⟨1, by rw [zpow_one, h3]⟩
  have hcast : ∀ i, ν'.SameCycle i (r i).castSucc := fun i => by
    refine Fin.lastCases ?_ (fun a => ?_) i
    · simpa [r] using hlast
    · simp only [r, Fin.snoc_castSucc, id]
      exact .refl _ _
  rw [hr, hr, hC]
  constructor
  · intro h
    refine (hcast i).trans
      ((sameCycle_map (f := Fin.castSucc) (fun a => ?_) h).trans (hcast j).symm)
    by_cases ha : ν a = c
    · refine ⟨2, ?_⟩
      rw [show (2 : ℤ) = 1 + 1 by norm_num, zpow_add, zpow_one, Equiv.Perm.mul_apply, h2 a ha, h3,
        ha]
    · exact ⟨1, by rw [zpow_one, h1 a ha]⟩
  · refine sameCycle_map fun x => ?_
    refine Fin.lastCases ?_ (fun a => ?_) x
    · rw [h3]
      simp only [r, Fin.snoc_last, Fin.snoc_castSucc, id]
      exact .refl _ _
    · by_cases ha : ν a = c
      · rw [h2 a ha]
        exact ⟨1, by simp [r, ha]⟩
      · rw [h1 a ha]
        exact ⟨1, by simp [r]⟩

/-- The further points of a paired diagram are distinct. -/
theorem IsPaired.z_injective {P : LinkPointed k} {comp : Fin k → Fin l} (h : IsPaired P comp) :
    Injective P.z := by
  obtain ⟨lam, -, hl, -⟩ := h.pairs
  intro i j hij
  obtain ⟨a, rfl⟩ := lam.surjective i
  obtain ⟨b, rfl⟩ := lam.surjective j
  have ha := hl a
  have hb := hl b
  have hw : ∀ i, P.w i ∉ ⋃ i, range (P.D.lower i) := fun i h => w_notMem P i (Or.inl h)
  rw [InRegion, hij] at ha
  rw [InRegion] at hb
  obtain ⟨a', ha'⟩ := P.range_w ▸ mem_range_self a
  obtain ⟨b', hb'⟩ := P.range_w ▸ mem_range_self b
  have h1 : P.D.w a' ∈ connectedComponentIn (⋃ i, range (P.D.lower i))ᶜ (P.z (lam b)) := by
    rw [ha', ← connectedComponentIn_eq ha]
    exact mem_connectedComponentIn (hw a)
  have h2 : P.D.w b' ∈ connectedComponentIn (⋃ i, range (P.D.lower i))ᶜ (P.z (lam b)) := by
    rw [hb', ← connectedComponentIn_eq hb]
    exact mem_connectedComponentIn (hw b)
  have := (P.D.lower_component _ (connectedComponentIn_subset _ _ hb)).unique h1 h2
  exact congrArg lam (P.w_injective (ha'.symm.trans ((congrArg P.D.w this).trans hb')))

/-- **Free stabilisations keep the diagrams of links.** -/
theorem IsPaired.of_isFreeStep {P : LinkPointed k} {Q : LinkPointed (k + 1)} {i : Fin k}
    {comp : Fin k → Fin l} (h : IsPaired P comp) (hf : P.IsFreeStep i Q) :
    IsPaired Q (Fin.snoc comp (comp i) : Fin (k + 1) → Fin l) := by
  obtain ⟨lam, ups, hl, hlc, hu, hc⟩ := h.pairs
  obtain ⟨ψ, O, hψ, e, ⟨-, hel, heu, -⟩, hw, hw0, hz, hz1, hzm⟩ := hf
  have hi0 : P.z i = ψ 0 := hψ.centre.symm
  obtain ⟨hzo, hzne⟩ := And.intro h.z_notMem h.z_ne_w
  -- the points in the surface of `P`
  have hl1 : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by simp
  have hu1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  have hLow := iUnion_eq_of_range_insert hψ.range_lower
  have hUp := iUnion_eq_of_range_insert hψ.range_upper
  rw [range_discCircle] at hLow hUp
  have hψc : ∀ {ζ : ℂ}, ζ ∈ closedBall (0 : ℂ) 2 →
      ψ ζ ∉ (⋃ i, range (P.D.lower i)) ∪ ⋃ j, range (P.D.upper j) := fun hζ h =>
    hψ.notMem hζ (Or.inl (Or.inl h))
  have hzb : ∀ b, b ≠ i → P.z b ∉ ψ '' closedBall 0 2 := fun b hb hmem =>
    disjoint_left.1 hψ.avoids hmem (Or.inr ⟨⟨b, rfl⟩, fun hbi => hb (h.z_injective hbi)⟩)
  have hin : ∀ {ζ : ℂ} {T : Set ℂ}, ζ ∈ closedBall (0 : ℂ) 2 → T ⊆ closedBall 0 2 → ζ ∉ T →
      ψ ζ ∉ ψ '' T := fun hζ hT hζT ⟨ξ, hξ, h⟩ =>
    hζT (hψ.isDisc.injOn (hψ.subset (hT hξ)) (hψ.subset hζ) h ▸ hξ)
  have hconn : ∀ {n : ℕ} {γ : Fin n → Circle → P.D.Surface}, (⋃ i, range (γ i)) ⊆
      (⋃ i, range (P.D.lower i)) ∪ (⋃ j, range (P.D.upper j)) → ∀ {a : Fin k} {ζ : ℂ},
      ζ ∈ closedBall (0 : ℂ) 2 → InRegion P γ a i →
      ψ ζ ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ (P.w a) := by
    intro n γ hγ a ζ hζ ha
    rw [InRegion, hi0] at ha
    rw [connectedComponentIn_eq ha]
    exact ((convex_closedBall (0 : ℂ) 2).isPreconnected.image ψ
      (hψ.isDisc.contMDiffOn.continuousOn.mono hψ.subset)).subset_connectedComponentIn
      (mem_image_of_mem ψ (mem_closedBall_self zero_le_two))
      (by rintro _ ⟨ξ, hξ, rfl⟩ h; exact hψc hξ (hγ h)) (mem_image_of_mem ψ hζ)
  -- the regions of the stabilised diagram
  have hlow : ∀ {a : Fin k} {q}, q ∈ connectedComponentIn (⋃ i, range (P.D.lower i))ᶜ (P.w a) →
      q ∉ ψ '' closedBall (-(1 / 2)) 1 →
      q ∈ connectedComponentIn (⋃ i, range (hψ.stabilised.lower i))ᶜ (P.w a) := fun {a q} h1 h2 =>
    mem_region_of_isFreeDisc hψ hl1 hLow P.D.lower_component
      (fun p hp => (hψ.stabilised.lower_component p hp).exists)
      (fun h => w_notMem P a (Or.inl h)) h1 h2
  have hupp : ∀ {a : Fin k} {q}, q ∈ connectedComponentIn (⋃ i, range (P.D.upper i))ᶜ (P.w a) →
      q ∉ ψ '' closedBall (1 / 2) 1 →
      q ∈ connectedComponentIn (⋃ i, range (hψ.stabilised.upper i))ᶜ (P.w a) := fun {a q} h1 h2 =>
    mem_region_of_isFreeDisc hψ hu1 hUp P.D.upper_component
      (fun p hp => (hψ.stabilised.upper_component p hp).exists)
      (fun h => w_notMem P a (Or.inr h)) h1 h2
  have hball : ∀ {c ζ : ℂ}, ‖c‖ = 1 / 2 → ζ ∈ ball c 1 → ∀ {n m : ℕ}
      {γ : Fin n → Circle → P.D.Surface} {γ' : Fin m → Circle → P.D.Surface},
      (⋃ i, range (γ' i)) = ψ '' sphere c 1 ∪ ⋃ i, range (γ i) → (⋃ i, range (γ i)) ⊆
        (⋃ i, range (P.D.lower i)) ∪ (⋃ j, range (P.D.upper j)) →
      ψ ζ ∈ connectedComponentIn (⋃ i, range (γ' i))ᶜ (ψ 0) := by
    intro c ζ hc hζ n m γ γ' h1 h2
    have hb := (ball_half_subset hc).2
    refine ((convex_ball c 1).isPreconnected.image ψ (hψ.isDisc.contMDiffOn.continuousOn.mono
      ((ball_subset_closedBall.trans hb.2).trans hψ.subset))).subset_connectedComponentIn
      (mem_image_of_mem ψ (by simp [hc]; norm_num)) ?_ (mem_image_of_mem ψ hζ)
    rintro _ ⟨ξ, hξ, rfl⟩ h
    rw [h1] at h
    have hξ2 := hb.2 (ball_subset_closedBall hξ)
    rcases h with h | h
    · exact hin hξ2 hb.1 (disjoint_left.1 sphere_disjoint_ball.symm hξ) h
    · exact hψc hξ2 (h2 h)
  have hel' := keepsRegions_of_homeomorph e.toHomeomorph (iUnion_eq_of_range_eq hel) univ
  have heu' := keepsRegions_of_homeomorph e.toHomeomorph (iUnion_eq_of_range_eq heu) univ
  have m1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 2 := by simp
  have m1' : (-1 : ℂ) ∈ closedBall (0 : ℂ) 2 := by simp
  have m0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 2 := by simp
  have n1 : (1 : ℂ) ∉ closedBall (-(1 / 2) : ℂ) 1 := by simp [dist_eq_norm]; norm_num
  have n1' : (-1 : ℂ) ∉ closedBall (1 / 2 : ℂ) 1 := by simp [dist_eq_norm]; norm_num
  have b1 : (1 : ℂ) ∈ ball (1 / 2 : ℂ) 1 := by simp [dist_eq_norm]; norm_num
  have b1' : (-1 : ℂ) ∈ ball (-(1 / 2) : ℂ) 1 := by simp [dist_eq_norm]; norm_num
  obtain ⟨lam', hlam⟩ := exists_equiv_succ lam
  obtain ⟨ups₀, hups⟩ := exists_equiv_succ ups
  -- the points off the circles of the stabilised diagram
  have hoff : ∀ q, q ∉ (⋃ i, range (P.D.lower i)) ∪ ⋃ j, range (P.D.upper j) →
      q ∉ ψ '' sphere (-(1 / 2)) 1 → q ∉ ψ '' sphere (1 / 2) 1 →
      e q ∉ (⋃ i, range (Q.D.lower i)) ∪ ⋃ j, range (Q.D.upper j) := by
    intro q h1 h2 h3 h
    rcases h with h | h
    · exact (hel' q trivial (by
        rw [hLow]
        exact fun h => h.elim h2 fun h => h1 (Or.inl h))).1 h
    · exact (heu' q trivial (by
        rw [hUp]
        exact fun h => h.elim h3 fun h => h1 (Or.inr h))).1 h
  have hs1 := (ball_half_subset hl1).2.1
  have hs2 := (ball_half_subset hu1).2.1
  refine ⟨fun x => ?_, fun x y => ?_, fun c => ?_, lam',
    ups₀.trans (Equiv.swap i.castSucc (Fin.last k)), fun x => ?_, fun x => ?_, fun x => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun b => ?_) x
    · rw [← hzm]
      exact hoff _ (hψc m1') (hin m1' hs1 (disjoint_left.1 sphere_disjoint_ball.symm b1'))
        (hin m1' hs2 fun h => n1' (sphere_subset_closedBall h))
    · by_cases hb : b = i
      · rw [hb, ← hz1]
        exact hoff _ (hψc m1) (hin m1 hs1 fun h => n1 (sphere_subset_closedBall h))
          (hin m1 hs2 (disjoint_left.1 sphere_disjoint_ball.symm b1))
      · rw [← hz b hb]
        exact hoff _ (hzo b) (fun h => hzb b hb (image_mono hs1 h)) fun h =>
          hzb b hb (image_mono hs2 h)
  · have hw' : ∀ {q}, (∀ c, q ≠ P.w c) → q ≠ ψ 0 → e q ≠ Q.w y := fun {q} h1 h2 => by
      refine Fin.lastCases ?_ (fun c => ?_) y
      · rw [← hw0]
        exact fun h => h2 (e.injective h)
      · rw [← hw]
        exact fun h => h1 c (e.injective h)
    have hψw : ∀ {ζ : ℂ}, ζ ∈ closedBall (0 : ℂ) 2 → ∀ c, ψ ζ ≠ P.w c := fun hζ c h =>
      hψ.notMem hζ (Or.inl (Or.inr (h ▸ P.range_w ▸ mem_range_self c)))
    have hψ0 : ∀ {ζ : ℂ}, ζ ∈ closedBall (0 : ℂ) 2 → ζ ≠ 0 → ψ ζ ≠ ψ 0 := fun hζ h h' =>
      h (hψ.isDisc.injOn (hψ.subset hζ) (hψ.subset m0) h')
    refine Fin.lastCases ?_ (fun b => ?_) x
    · rw [← hzm]
      exact hw' (hψw m1') (hψ0 m1' (by norm_num))
    · by_cases hb : b = i
      · rw [hb, ← hz1]
        exact hw' (hψw m1) (hψ0 m1 one_ne_zero)
      · rw [← hz b hb]
        exact hw' (fun c => hzne b c) fun h => hzb b hb (h ▸ mem_image_of_mem ψ m0)
  · obtain ⟨a, rfl⟩ := h.surjective c
    exact ⟨a.castSucc, Fin.snoc_castSucc ..⟩
  · refine Fin.lastCases ?_ (fun a => ?_) x
    · rw [hlam.2, InRegion, ← hzm, ← hw0]
      have h1 := hball hl1 b1' hLow subset_union_left
      exact (hel' _ trivial (connectedComponentIn_nonempty_iff.1 ⟨_, h1⟩)).2 _ trivial h1
    · have key : ∀ q, q ∈ connectedComponentIn (⋃ i, range (P.D.lower i))ᶜ (P.w a) →
          q ∉ ψ '' closedBall (-(1 / 2)) 1 →
          e q ∈ connectedComponentIn (⋃ i, range (Q.D.lower i))ᶜ (e (P.w a)) := fun q h1 h2 =>
        (hel' _ trivial (connectedComponentIn_nonempty_iff.1 ⟨_, hlow h1 h2⟩)).2 _ trivial
          (hlow h1 h2)
      rw [hlam.1, InRegion, ← hw]
      by_cases ha : lam a = i
      · rw [ha, ← hz1]
        exact key _ (hconn subset_union_left m1 (ha ▸ hl a)) (hin m1 (ball_half_subset hl1).2.2 n1)
      · rw [← hz _ ha]
        exact key _ (hl a) fun h => hzb _ ha (image_mono (ball_half_subset hl1).2.2 h)
  · refine Fin.lastCases ?_ (fun a => ?_) x
    · rw [hlam.2]
    · rw [hlam.1, Fin.snoc_castSucc, Fin.snoc_castSucc, hlc]
  · refine Fin.lastCases ?_ (fun a => ?_) x
    · rw [Equiv.trans_apply, hups.2, Equiv.swap_apply_right, InRegion, ← hz1, ← hw0]
      have h1 := hball hu1 b1 hUp subset_union_right
      exact (heu' _ trivial (connectedComponentIn_nonempty_iff.1 ⟨_, h1⟩)).2 _ trivial h1
    · have key : ∀ q, q ∈ connectedComponentIn (⋃ i, range (P.D.upper i))ᶜ (P.w a) →
          q ∉ ψ '' closedBall (1 / 2) 1 →
          e q ∈ connectedComponentIn (⋃ i, range (Q.D.upper i))ᶜ (e (P.w a)) := fun q h1 h2 =>
        (heu' _ trivial (connectedComponentIn_nonempty_iff.1 ⟨_, hupp h1 h2⟩)).2 _ trivial
          (hupp h1 h2)
      rw [Equiv.trans_apply, hups.1, InRegion, ← hw]
      by_cases ha : ups a = i
      · rw [ha, Equiv.swap_apply_left, ← hzm]
        exact key _ (hconn subset_union_right m1' (ha ▸ hu a))
          (hin m1' (ball_half_subset hu1).2.2 n1')
      · rw [Equiv.swap_apply_of_ne_of_ne (fun h => ha (Fin.castSucc_injective _ h))
          (Fin.castSucc_lt_last _).ne, ← hz _ ha]
        exact key _ (hu a) fun h => hzb _ ha (image_mono (ball_half_subset hu1).2.2 h)
  · have hc' : comp (lam.symm i) = comp i := by rw [← hlc (lam.symm i), lam.apply_symm_apply]
    rw [← hc']
    refine sameCycle_insert (fun a ha => ?_) (fun a ha => ?_) ?_ hc
    · have ha' : ups a ≠ i := fun h => ha (congrArg lam.symm h)
      show lam'.symm (Equiv.swap i.castSucc (Fin.last k) (ups₀ a.castSucc)) = _
      rw [hups.1, Equiv.swap_apply_of_ne_of_ne (fun h => ha' (Fin.castSucc_injective _ h))
        (Fin.castSucc_lt_last _).ne, Equiv.symm_apply_eq, hlam.1]
      exact congrArg Fin.castSucc (lam.apply_symm_apply _).symm
    · have ha' : ups a = i := lam.symm.injective ha
      show lam'.symm (Equiv.swap i.castSucc (Fin.last k) (ups₀ a.castSucc)) = _
      rw [hups.1, ha', Equiv.swap_apply_left, Equiv.symm_apply_eq, hlam.2]
    · show lam'.symm (Equiv.swap i.castSucc (Fin.last k) (ups₀ (Fin.last k))) = _
      rw [hups.2, Equiv.swap_apply_right, Equiv.symm_apply_eq, hlam.1, lam.apply_symm_apply]

end Links5
