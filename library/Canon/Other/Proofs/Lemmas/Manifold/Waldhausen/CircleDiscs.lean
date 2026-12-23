import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CornerSphere
import Canon.Other.Proofs.Lemmas.Topology.Plane.CollaredDisc

/-!
# Discs at the circles of a crossing

The common part of a crossing is made of finitely many circles. If one of them bounds a disc in
the first set, then so does one whose disc meets the second set in the rim alone. A disc with rim
such a circle is on one side of it in the tube, and after turning coordinates over discs in the two
sets with this rim become a pair of discs along the tube.

## Main definitions

* `Canon.circlesIn`
* `Canon.Crossing.flipRight`

## Main results

* `Canon.IsDiscMap.exists_side`
* `Canon.Crossing.exists_disc_notMem`
* `Canon.Crossing.exists_discPair`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon

/-- The circles inside a set. -/
def circlesIn {X : Type*} [TopologicalSpace X] (M : Set X) : Set (Set X) :=
  {c | ∃ γ : C(Circle, X), Injective γ ∧ range γ = c ∧ c ⊆ M}

private theorem preconnectedSpace_circle : PreconnectedSpace Circle :=
  (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace

theorem isPreconnected_of_mem_circlesIn {X : Type*} [TopologicalSpace X] {M c : Set X}
    (hc : c ∈ circlesIn M) : IsPreconnected c := by
  obtain ⟨γ, -, rfl, -⟩ := hc
  have := preconnectedSpace_circle
  exact isPreconnected_range γ.continuous

theorem nonempty_of_mem_circlesIn {X : Type*} [TopologicalSpace X] {M c : Set X}
    (hc : c ∈ circlesIn M) : c.Nonempty := by
  obtain ⟨γ, -, rfl, -⟩ := hc
  exact range_nonempty _

/-- An embedded disc in a surface lies on one side of its rim in an open band round it. -/
theorem IsDiscMap.exists_side {A B : Type*} [TopologicalSpace A] [T2Space A] [TopologicalSpace B]
    [T2Space B] (hA : HasPlaneCharts A) {g : ℂ → A} (hg : IsDiscMap g) {j : A → B}
    (hj : IsOpenEmbedding j) {k : Circle × Ioo (-1 : ℝ) 1 → B} (hk : IsOpenEmbedding k)
    (h0 : range (fun u => k (u, ⟨0, by simp⟩)) = (j ∘ g) '' sphere 0 1) :
    (∀ u b, k (u, b) ∈ (j ∘ g) '' closedBall 0 1 ↔ 0 ≤ (b : ℝ)) ∨
      ∀ u b, k (u, b) ∈ (j ∘ g) '' closedBall 0 1 ↔ (b : ℝ) ≤ 0 := by
  have := preconnectedSpace_circle
  set F := (j ∘ g) '' closedBall 0 1
  set W := (j ∘ g) '' ball 0 1
  have hW : IsOpen W := by
    simp only [W, image_comp]
    exact hj.isOpenMap _ (hg.isOpen_image_ball hA)
  have hF : IsClosed F := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
    (hj.continuous.comp_continuousOn hg.continuousOn)).isClosed
  have hWF : W ⊆ F := image_mono ball_subset_closedBall
  have hrim : ∀ u, k (u, ⟨0, by simp⟩) ∈ F := fun u =>
    image_mono sphere_subset_closedBall (h0.subset ⟨u, rfl⟩)
  have hoff : ∀ u (b : Ioo (-1 : ℝ) 1), (b : ℝ) ≠ 0 → k (u, b) ∈ F → k (u, b) ∈ W := by
    rintro u b hb ⟨z, hz, e⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact ⟨z, mem_ball_zero_iff.2 h, e⟩
    · obtain ⟨v, hv⟩ := h0.superset ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩
      exact absurd (congrArg (fun q => ((q.2 : Ioo (-1 : ℝ) 1) : ℝ))
        (hk.injective (hv.trans e))).symm hb
  have hside : ∀ J : Set ℝ, J ⊆ Ioo (-1) 1 → IsPreconnected J → (0 : ℝ) ∉ J →
      (∀ u (b : Ioo (-1 : ℝ) 1), (b : ℝ) ∈ J → k (u, b) ∈ F) ∨
        ∀ u (b : Ioo (-1 : ℝ) 1), (b : ℝ) ∈ J → k (u, b) ∉ F := by
    intro J hJ hJc hJ0
    have hJ' : IsPreconnected (Subtype.val ⁻¹' J : Set (Ioo (-1 : ℝ) 1)) :=
      (IsInducing.subtypeVal.isPreconnected_image).1 <| by
        rwa [Subtype.image_preimage_coe, inter_eq_right.2 hJ]
    rcases ((isPreconnected_univ (α := Circle)).prod hJ' |>.image k
      hk.continuous.continuousOn).subset_or_subset hW hF.isOpen_compl
      (disjoint_compl_right.mono_left hWF) (by
        rintro _ ⟨⟨u, b⟩, ⟨-, hb⟩, rfl⟩
        exact (em (k (u, b) ∈ F)).imp_left (hoff u b fun h => hJ0 (h ▸ hb))) with h | h
    · exact .inl fun u b hb => hWF (h ⟨(u, b), ⟨trivial, hb⟩, rfl⟩)
    · exact .inr fun u b hb => h ⟨(u, b), ⟨trivial, hb⟩, rfl⟩
  have hcases : ∀ b : Ioo (-1 : ℝ) 1,
      (b : ℝ) ∈ Ioo (-1) 0 ∨ (b : ℝ) = 0 ∨ (b : ℝ) ∈ Ioo (0 : ℝ) 1 := fun b =>
    (lt_trichotomy (b : ℝ) 0).imp (fun h => ⟨b.2.1, h⟩) (.imp_right fun h => ⟨h, b.2.2⟩)
  have hzero : ∀ {u} {b : Ioo (-1 : ℝ) 1}, (b : ℝ) = 0 → k (u, b) ∈ F := fun {u} {b} h => by
    rw [show b = ⟨0, by simp⟩ from Subtype.ext h]
    exact hrim u
  rcases hside (Ioo 0 1) (Ioo_subset_Ioo_left (by norm_num)) isPreconnected_Ioo (by simp) with
      hp | hp <;>
    rcases hside (Ioo (-1) 0) (Ioo_subset_Ioo_right (by norm_num)) isPreconnected_Ioo (by simp)
      with hn | hn
  · -- then the rim would be inside the disc
    exfalso
    have hrange : range k ⊆ F := by
      rintro _ ⟨⟨u, b⟩, rfl⟩
      rcases hcases b with h | h | h
      exacts [hn u b h, hzero h, hp u b h]
    obtain ⟨z, hz, e⟩ := h0.subset ⟨(1 : Circle), rfl⟩
    have hint : g z ∈ interior (g '' closedBall 0 1) := by
      refine interior_maximal (?_ : j ⁻¹' range k ⊆ _) (hk.isOpen_range.preimage hj.continuous)
        ⟨_, e.symm⟩
      intro a ha
      obtain ⟨w, hw, hwa⟩ := hrange ha
      exact ⟨w, hw, hj.injective hwa⟩
    exact hg.notMem_interior hA (mem_sphere_zero_iff_norm.1 hz) hint
  · refine .inl fun u b => ⟨fun h => ?_, fun h => ?_⟩
    · rcases hcases b with h' | h' | h'
      exacts [absurd h (hn u b h'), h'.ge, h'.1.le]
    · rcases hcases b with h' | h' | h'
      exacts [absurd h h'.2.not_ge, hzero h', hp u b h']
  · refine .inr fun u b => ⟨fun h => ?_, fun h => ?_⟩
    · rcases hcases b with h' | h' | h'
      exacts [h'.2.le, h'.le, absurd h (hp u b h')]
    · rcases hcases b with h' | h' | h'
      exacts [hn u b h', hzero h', absurd h h'.1.not_ge]
  · -- then no inner point of the disc would be near the rim
    exfalso
    obtain ⟨z, hz, e⟩ := h0.subset ⟨(1 : Circle), rfl⟩
    have hcl : j (g z) ∈ closure W := by
      simp only [W, image_comp]
      exact image_closure_subset_closure_image hj.continuous (mem_image_of_mem j
        (hg.mem_closure_image_ball (mem_sphere_zero_iff_norm.1 hz).le))
    obtain ⟨_, ⟨⟨u, b⟩, rfl⟩, w, hw, ew⟩ := mem_closure_iff_nhds.1 hcl _
      (hk.isOpen_range.mem_nhds ⟨_, e.symm⟩)
    rcases hcases b with h | h | h
    · exact hn u b h (hWF ⟨w, hw, ew⟩)
    · rw [show b = ⟨0, by simp⟩ from Subtype.ext h] at ew
      obtain ⟨z', hz', ez⟩ := h0.subset ⟨u, rfl⟩
      have := hg.injOn (ball_subset_closedBall hw) (sphere_subset_closedBall hz')
        (hj.injective (ew.trans ez.symm))
      exact (mem_ball_zero_iff.1 hw).ne (this ▸ mem_sphere_zero_iff_norm.1 hz')
    · exact hp u b h (hWF ⟨w, hw, ew⟩)

variable {X : Type*} [TopologicalSpace X] {S T O : Set X}

theorem negIoo_zero : negIoo ⟨0, by simp⟩ = ⟨0, by simp⟩ := Subtype.ext neg_zero

namespace Crossing

variable (C : Crossing S T O)

/-- A crossing with the band of the second set turned over. -/
def flipRight : Crossing S T O := C.swap.flipLeft.swap

theorem crossLeft_flipRight (p b) : C.flipRight.crossLeft (p, b) = C.crossLeft (p, negIoo b) :=
  rfl

theorem crossLeft_flipLeft (p b) : C.flipLeft.crossLeft (p, b) = C.crossLeft (p, b) := by
  refine Subtype.ext ?_
  show C.tube (p, negIoo _, b) = C.tube (p, _, b)
  rw [negIoo_zero]

theorem swap_crossLeft_flipLeft (p b) :
    C.flipLeft.swap.crossLeft (p, b) = C.swap.crossLeft (p, negIoo b) :=
  rfl

variable {C} {S' T' O' : Set X} {C' : Crossing S' T' O'}

/-- Shrinking is kept by exchanging the sets. -/
theorem IsShrunk.swap (h : C'.IsShrunk C) : C'.swap.IsShrunk C.swap := by
  obtain ⟨η, hη, hη1, h⟩ := h
  refine ⟨η, hη, hη1, fun p => ?_⟩
  obtain ⟨hp, e⟩ := h ⟨p, p.2.1.symm, p.2.2⟩
  exact ⟨⟨hp.1.symm, hp.2⟩, fun a b => e b a⟩

/-- What is shrunk from a turned crossing is shrunk from the crossing when turned back. -/
theorem IsShrunk.of_flipLeft (h : C'.IsShrunk C.flipLeft) : C'.flipLeft.IsShrunk C := by
  obtain ⟨η, hη, hη1, h⟩ := h
  refine ⟨η, hη, hη1, fun p => ?_⟩
  obtain ⟨hp, e⟩ := h p
  refine ⟨hp, fun a b => (e (negIoo a) b).trans ?_⟩
  show C.tube (⟨p, hp⟩, negIoo (shrinkIoo hη hη1 (negIoo a)), shrinkIoo hη hη1 b) = _
  congr 3
  exact Subtype.ext (by simp)

/-- What is shrunk from a turned crossing is shrunk from the crossing when turned back. -/
theorem IsShrunk.of_flipRight (h : C'.IsShrunk C.flipRight) : C'.flipRight.IsShrunk C :=
  (IsShrunk.of_flipLeft (C := C.swap) h.swap).swap

variable (C) [T2Space X]

include C in
/-- The circle in the common part is clopen in it. -/
theorem isClopen_of_mem_circlesIn (hS : HasPlaneCharts (S ∩ O : Set X)) {c : Set X}
    (hc : c ∈ circlesIn (S ∩ T ∩ O)) :
    IsClopen (Subtype.val ⁻¹' c : Set (S ∩ T ∩ O : Set X)) := by
  obtain ⟨γ, hγ, rfl, hsub⟩ := hc
  let γ' : Circle → (S ∩ T ∩ O : Set X) := fun u => ⟨γ u, hsub ⟨u, rfl⟩⟩
  convert C.isClopen_range_circle hS (γ := γ') (γ.continuous.subtype_mk _)
    fun u v h => hγ (congrArg Subtype.val h)
  ext p
  exact ⟨fun ⟨u, hu⟩ => ⟨u, Subtype.ext hu⟩, fun ⟨u, hu⟩ => ⟨u, congrArg Subtype.val hu⟩⟩

include C in
/-- Circles of the common part that meet are equal. -/
theorem eq_of_mem_circlesIn (hS : HasPlaneCharts (S ∩ O : Set X)) {c c' : Set X}
    (hc : c ∈ circlesIn (S ∩ T ∩ O)) (hc' : c' ∈ circlesIn (S ∩ T ∩ O)) {x : X} (hx : x ∈ c)
    (hx' : x ∈ c') : c = c' := by
  have key : ∀ {c c' : Set X}, c ∈ circlesIn (S ∩ T ∩ O) → c' ∈ circlesIn (S ∩ T ∩ O) →
      x ∈ c → x ∈ c' → c' ⊆ c := fun {c c'} hc hc' hx hx' => by
    have hsub : c' ⊆ S ∩ T ∩ O := let ⟨_, _, e, h⟩ := hc'; h
    have hpre : IsPreconnected (Subtype.val ⁻¹' c' : Set (S ∩ T ∩ O : Set X)) :=
      IsInducing.subtypeVal.isPreconnected_image.1 <| by
        rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
        exact isPreconnected_of_mem_circlesIn hc'
    exact fun y hy => hpre.subset_isClopen (C.isClopen_of_mem_circlesIn hS hc)
      ⟨⟨x, hsub hx'⟩, hx', hx⟩ (a := (⟨y, hsub hy⟩ : (S ∩ T ∩ O : Set X))) hy
  exact (key hc' hc hx' hx).antisymm (key hc hc' hx hx')

include C in
/-- There are only finitely many circles in the common part when they cover it. -/
theorem finite_circlesIn (hS : HasPlaneCharts (S ∩ O : Set X))
    (hcov : ∀ p ∈ S ∩ T ∩ O, ∃ c ∈ circlesIn (S ∩ T ∩ O), p ∈ c) :
    (circlesIn (S ∩ T ∩ O)).Finite := by
  have : CompactSpace (S ∩ T ∩ O : Set X) := isCompact_iff_compactSpace.1 C.isCompact_inter
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun c : circlesIn (S ∩ T ∩ O) => (Subtype.val ⁻¹' c.1 : Set (S ∩ T ∩ O : Set X)))
    (fun c => (C.isClopen_of_mem_circlesIn hS c.2).isOpen) fun p _ => by
      obtain ⟨c, hc, hp⟩ := hcov p p.2
      exact mem_iUnion.2 ⟨⟨c, hc⟩, hp⟩
  refine (t.image Subtype.val).finite_toSet.subset fun c hc => ?_
  obtain ⟨x, hx⟩ := nonempty_of_mem_circlesIn hc
  have hxM : x ∈ S ∩ T ∩ O := let ⟨_, _, _, h⟩ := hc; h hx
  obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 (ht (mem_univ ⟨x, hxM⟩))
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨d, hd, (C.eq_of_mem_circlesIn hS d.2 hc hxd hx)⟩)

omit [T2Space X] in
/-- The rim of a disc of the first set with rim in the second is a circle of the common part. -/
theorem rim_mem_circlesIn {g : ℂ → (S ∩ O : Set X)} (hg : IsDiscMap g)
    (hT : ∀ z ∈ sphere (0 : ℂ) 1, (g z : X) ∈ T) :
    (fun z => (g z : X)) '' sphere 0 1 ∈ circlesIn (S ∩ T ∩ O) := by
  have hm : ∀ u : Circle, (u : ℂ) ∈ sphere (0 : ℂ) 1 := fun u =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)
  refine ⟨⟨fun u => (g u : X), continuous_subtype_val.comp (hg.continuousOn.comp_continuous
    continuous_subtype_val fun u => sphere_subset_closedBall (hm u))⟩, ?_, ?_, ?_⟩
  · exact fun u v h => Subtype.ext (hg.injOn (sphere_subset_closedBall (hm u))
      (sphere_subset_closedBall (hm v)) (Subtype.ext h))
  · ext y
    exact ⟨fun ⟨u, hu⟩ => ⟨u, hm u, hu⟩, fun ⟨z, hz, e⟩ => ⟨⟨z, hz⟩, e⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨(g z).2.1, hT z hz⟩, (g z).2.2⟩

include C in
/-- A disc of the first set with rim in the second contains one that meets the second set in its
rim alone. -/
theorem exists_disc_notMem (hS : HasPlaneCharts (S ∩ O : Set X))
    (hcov : ∀ p ∈ S ∩ T ∩ O, ∃ c ∈ circlesIn (S ∩ T ∩ O), p ∈ c) {g : ℂ → (S ∩ O : Set X)}
    (hg : IsDiscMap g) (hT : ∀ z ∈ sphere (0 : ℂ) 1, (g z : X) ∈ T) :
    ∃ g' : ℂ → (S ∩ O : Set X), IsDiscMap g' ∧
      g' '' closedBall 0 1 ⊆ g '' closedBall 0 1 ∧ (∀ z ∈ sphere (0 : ℂ) 1, (g' z : X) ∈ T) ∧
      ∀ z ∈ ball (0 : ℂ) 1, (g' z : X) ∉ T := by
  classical
  have hfin := C.finite_circlesIn hS hcov
  induction hn : {c ∈ circlesIn (S ∩ T ∩ O) | c ⊆ (fun z => (g z : X)) '' ball 0 1}.ncard
    using Nat.strong_induction_on generalizing g with
  | _ n ih =>
    by_cases hclean : ∀ z ∈ ball (0 : ℂ) 1, (g z : X) ∉ T
    · exact ⟨g, hg, Subset.rfl, hT, hclean⟩
    simp only [not_forall, not_not] at hclean
    obtain ⟨w, hw, hwT⟩ := hclean
    obtain ⟨c, hc, hwc⟩ := hcov (g w) ⟨⟨(g w).2.1, hwT⟩, (g w).2.2⟩
    obtain ⟨γ, hγ, hγc, hγM⟩ := id hc
    have hinj : InjOn (fun z => (g z : X)) (closedBall 0 1) := fun a ha b hb e =>
      hg.injOn ha hb (Subtype.ext e)
    -- the circle lies in the open disc
    let γS : Circle → (S ∩ O : Set X) := fun u =>
      ⟨γ u, (hγM (hγc ▸ mem_range_self u)).1.1, (hγM (hγc ▸ mem_range_self u)).2⟩
    have hγS : Continuous γS := γ.continuous.subtype_mk _
    have hin : range γS ⊆ g '' ball 0 1 := by
      have := preconnectedSpace_circle
      obtain ⟨u₀, hu₀⟩ := hγc.ge hwc
      refine (isPreconnected_range hγS).subset_left_of_subset_union (hg.isOpen_image_ball hS)
        hg.isCompact_image.isClosed.isOpen_compl
        (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) ?_
        ⟨γS u₀, mem_range_self _, w, hw, Subtype.ext hu₀.symm⟩
      rintro _ ⟨u, rfl⟩
      refine or_iff_not_imp_right.2 fun hu => ?_
      obtain ⟨z, hz, e⟩ := notMem_compl_iff.1 hu
      refine ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun h => ?_), e⟩
      have hzs : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 h
      have := C.eq_of_mem_circlesIn hS (rim_mem_circlesIn hg hT) hc ⟨z, hzs, rfl⟩
        (hγc ▸ ⟨u, (congrArg Subtype.val e).symm⟩)
      obtain ⟨v, hv, ev⟩ := this.ge hwc
      exact (mem_ball_zero_iff.1 hw).ne ((hinj (sphere_subset_closedBall hv)
        (ball_subset_closedBall hw) ev) ▸ mem_sphere_zero_iff_norm.1 hv)
    let γP : Circle → ℂ := fun u => invFunOn g (closedBall 0 1) (γS u)
    have hmemP : ∀ u, γS u ∈ g '' closedBall 0 1 := fun u =>
      image_mono ball_subset_closedBall (hin (mem_range_self u))
    have hγPc : Continuous γP :=
      (continuousOn_invFunOn (isCompact_closedBall _ _) hg.continuousOn hg.injOn).comp_continuous
        hγS hmemP
    have hgP : ∀ u, g (γP u) = γS u := fun u => invFunOn_eq (hmemP u)
    have hγPi : Injective γP := fun u v h =>
      hγ (congrArg Subtype.val ((hgP u).symm.trans ((congrArg g h).trans (hgP v))))
    have hPb : ∀ u, γP u ∈ ball (0 : ℂ) 1 := fun u => by
      obtain ⟨z, hz, e⟩ := hin (mem_range_self u)
      rwa [show γP u = z from hg.injOn (invFunOn_mem (hmemP u)) (ball_subset_closedBall hz)
        ((hgP u).trans e.symm)]
    obtain ⟨F, hFc, hFi, hFs, hFo, hFb, -, hFf⟩ := exists_jordan_disc hγPc hγPi
    have hF : F '' closedBall 0 1 ⊆ ball 0 1 := by
      have hcompl : IsPreconnected (ball (0 : ℂ) 1)ᶜ := by
        rw [← interior_closedBall (0 : ℂ) one_ne_zero, ← closure_compl]
        exact (isPreconnected_compl_closedBall 0 1).closure
      rintro _ ⟨z, hz, rfl⟩
      exact closure_subset_of_frontier_subset isBounded_ball hcompl hFo hFb
        (hFf ▸ range_subset_iff.2 hPb)
        ((IsDiscMap.mk hFc hFi).mem_closure_image_ball (mem_closedBall_zero_iff.1 hz))
    have hg' : IsDiscMap (g ∘ F) :=
      hg.comp ⟨hFc, hFi⟩ fun z hz => ball_subset_closedBall (hF ⟨z, hz, rfl⟩)
    have hrim : (fun z => (g (F z) : X)) '' sphere 0 1 = c := by
      rw [← image_image (fun z => (g z : X)) F, hFs, ← range_comp, ← hγc]
      exact congrArg range (funext fun u => congrArg Subtype.val (hgP u))
    have hT' : ∀ z ∈ sphere (0 : ℂ) 1, ((g ∘ F) z : X) ∈ T := fun z hz =>
      (hγM (hrim ▸ ⟨z, hz, rfl⟩)).1.2
    have hsub : (fun z => ((g ∘ F) z : X)) '' ball 0 1 ⊆ (fun z => (g z : X)) '' ball 0 1 := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨F z, hF ⟨z, ball_subset_closedBall hz, rfl⟩, rfl⟩
    have hlt : {d ∈ circlesIn (S ∩ T ∩ O) | d ⊆ (fun z => ((g ∘ F) z : X)) '' ball 0 1}.ncard <
        n := by
      rw [← hn]
      refine ncard_lt_ncard ⟨fun d hd => ⟨hd.1, hd.2.trans hsub⟩, fun h => ?_⟩
        (hfin.subset (sep_subset _ _))
      have hcb : c ⊆ (fun z => (g z : X)) '' ball 0 1 := by
        rw [← hγc]
        rintro _ ⟨u, rfl⟩
        exact ⟨γP u, hPb u, congrArg Subtype.val (hgP u)⟩
      obtain ⟨z, hz, e⟩ := (h ⟨hc, hcb⟩).2 (hrim.subset ⟨1, by simp, rfl⟩)
      exact (mem_ball_zero_iff.1 hz).ne (by
        rw [hg'.injOn (ball_subset_closedBall hz) (by simp) (Subtype.ext e)]; simp)
    obtain ⟨g', h1, h2, h3, h4⟩ := ih _ hlt hg' hT' rfl
    refine ⟨g', h1, h2.trans ?_, h3, h4⟩
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨F z, ball_subset_closedBall (hF ⟨z, hz, rfl⟩), rfl⟩

/-- A disc on the positive side of its rim can be parametrised along the tube. -/
theorem exists_rimDisc {γ : Circle → (S ∩ T ∩ O : Set X)} (hγ : Continuous γ) (hi : Injective γ)
    {g : ℂ → (S ∩ O : Set X)} (hg : IsDiscMap g)
    (h0 : range (fun u => C.crossLeft (γ u, ⟨0, by simp⟩)) = g '' sphere 0 1)
    (hside : ∀ u b, C.crossLeft (γ u, b) ∈ g '' closedBall 0 1 ↔ 0 ≤ (b : ℝ)) :
    ∃ D : C.RimDisc, D.rim = γ ∧ D.disc '' closedBall 0 1 = g '' closedBall 0 1 ∧
      D.disc '' sphere 0 1 = g '' sphere 0 1 := by
  classical
  let toI : ℝ → Ioo (-1 : ℝ) 1 := fun s => if h : s ∈ Ioo (-1) 1 then ⟨s, h⟩ else ⟨0, by simp⟩
  have htoI : ∀ s ∈ Ioo (-1 : ℝ) 1, (toI s : ℝ) = s := fun s hs =>
    congrArg Subtype.val (dif_pos hs)
  have hIco : Ico (0 : ℝ) 1 ⊆ Ioo (-1) 1 := fun s hs => ⟨by linarith [hs.1], hs.2⟩
  let c : Circle × ℝ → (S ∩ O : Set X) := fun q => C.crossLeft (γ q.1, toI q.2)
  have hc : ContinuousOn c (univ ×ˢ Ico 0 1) := by
    refine C.continuous_crossLeft.comp_continuousOn
      ((hγ.comp_continuousOn continuousOn_fst).prodMk ?_)
    exact IsInducing.subtypeVal.continuousOn_iff.2
      (continuousOn_snd.congr fun q hq => htoI q.2 (hIco hq.2))
  have hci : InjOn c (univ ×ˢ Ico 0 1) := fun q hq r hr e => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (C.injective_crossLeft e)
    have h3 : ((toI q.2 : Ioo (-1 : ℝ) 1) : ℝ) = toI r.2 := congrArg Subtype.val h2
    rw [htoI _ (hIco hq.2), htoI _ (hIco hr.2)] at h3
    exact Prod.ext (hi h1) h3
  have hzero : toI 0 = ⟨0, by simp⟩ := Subtype.ext (htoI 0 (by simp))
  obtain ⟨G, hG, hGd, hGs, hGc⟩ := hg.exists_collared hc hci
    (fun q hq => (hside _ _).2 (by rw [htoI _ (hIco hq.2)]; exact hq.2.1))
    (by simpa only [c, hzero] using h0)
  refine ⟨⟨γ, hγ, hi, G, hG, fun u r hr => ?_, fun u b => by rw [hGd]; exact hside u b⟩,
    rfl, hGd, hGs⟩
  rw [hGc u r hr]
  refine congrArg (fun b => C.crossLeft (γ u, b)) (Subtype.ext ?_)
  rw [htoI _ (hIco ⟨by linarith [hr.2], by linarith [hr.1]⟩), halfClamp_of_abs_le]
  exact abs_le.2 ⟨by linarith [hr.2], by linarith [hr.1]⟩

/-- Discs in the two sets with a common rim, the first meeting the second set in the rim alone, are
a pair of discs along the tube once coordinates are turned over as needed. -/
theorem exists_discPair (hS : HasPlaneCharts (S ∩ O : Set X)) {g : ℂ → (S ∩ O : Set X)}
    (hg : IsDiscMap g) (hgT : ∀ z ∈ sphere (0 : ℂ) 1, (g z : X) ∈ T)
    (hgT' : ∀ z ∈ ball (0 : ℂ) 1, (g z : X) ∉ T) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (hY : HasPlaneCharts Y) {j : Y → (T ∩ O : Set X)} (hj : IsOpenEmbedding j) {d : ℂ → Y}
    (hd : IsDiscMap d)
    (hdg : (fun z => (j (d z) : X)) '' sphere 0 1 = (fun z => (g z : X)) '' sphere 0 1) :
    ∃ C₀ : Crossing S T O,
      (∀ {S' T' O' : Set X} (C' : Crossing S' T' O'), C'.IsShrunk C₀ →
        ∃ C'' : Crossing S' T' O', C''.IsShrunk C) ∧
      ∃ P : C₀.DiscPair, P.fst.disc '' closedBall 0 1 = g '' closedBall 0 1 ∧
        P.snd.disc '' closedBall 0 1 = (j ∘ d) '' closedBall 0 1 := by
  classical
  have hm : ∀ u : Circle, (u : ℂ) ∈ sphere (0 : ℂ) 1 := fun u =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)
  let γ : Circle → (S ∩ T ∩ O : Set X) := fun u =>
    ⟨g u, ⟨(g u).2.1, hgT _ (hm u)⟩, (g u).2.2⟩
  have hγ : Continuous γ := (continuous_subtype_val.comp (hg.continuousOn.comp_continuous
    continuous_subtype_val fun u => sphere_subset_closedBall (hm u))).subtype_mk _
  have hi : Injective γ := fun u v h => Subtype.ext (hg.injOn (sphere_subset_closedBall (hm u))
    (sphere_subset_closedBall (hm v)) (Subtype.ext (congrArg Subtype.val h :)))
  have hγo : IsOpenEmbedding γ :=
    ⟨(hγ.isClosedEmbedding hi).isEmbedding, (C.isClopen_range_circle hS hγ hi).isOpen⟩
  let γ' : Circle → (T ∩ S ∩ O : Set X) := fun u => ⟨γ u, (γ u).2.1.symm, (γ u).2.2⟩
  have hγ' : IsOpenEmbedding γ' :=
    (Homeomorph.setCongr (by rw [inter_comm T S]) : (S ∩ T ∩ O : Set X) ≃ₜ _).isOpenEmbedding.comp
      hγo
  -- the rims in the tubes of any crossing of the two sets
  have h0 : ∀ C₁ : Crossing S T O,
      range (fun u => C₁.crossLeft (γ u, ⟨0, by simp⟩)) = g '' sphere 0 1 := fun C₁ => by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, hm u, Subtype.ext (C₁.tube_zero (γ u)).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, Subtype.ext (C₁.tube_zero _)⟩
  have h0' : ∀ C₁ : Crossing S T O,
      range (fun u => C₁.swap.crossLeft (γ' u, ⟨0, by simp⟩)) = (j ∘ d) '' sphere 0 1 :=
    fun C₁ => by
      apply Subtype.val_injective.image_injective
      rw [← range_comp, image_image]
      refine Eq.trans ?_ hdg.symm
      ext y
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨u, hm u, (C₁.swap.tube_zero (γ' u)).symm⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, hz⟩, C₁.swap.tube_zero _⟩
  have hk : ∀ {R R' : Set X} (D : Crossing R R' O) {δ : Circle → (R ∩ R' ∩ O : Set X)},
      IsOpenEmbedding δ →
        IsOpenEmbedding fun q : Circle × Ioo (-1 : ℝ) 1 => D.crossLeft (δ q.1, q.2) :=
    fun D _ hδ => D.isOpenEmbedding_crossLeft.comp (hδ.prodMap IsOpenEmbedding.id)
  obtain ⟨C₁, hback₁, hS₁⟩ : ∃ C₁ : Crossing S T O,
      (∀ {S' T' O' : Set X} (C' : Crossing S' T' O'), C'.IsShrunk C₁ →
        ∃ C'' : Crossing S' T' O', C''.IsShrunk C) ∧
      ∀ u b, C₁.crossLeft (γ u, b) ∈ g '' closedBall 0 1 ↔ 0 ≤ (b : ℝ) := by
    rcases hg.exists_side hS IsOpenEmbedding.id (hk C hγo) (by simpa using h0 C) with h | h
    · exact ⟨C, fun C' h' => ⟨C', h'⟩, by simpa using h⟩
    · refine ⟨C.flipRight, fun C' h' => ⟨_, h'.of_flipRight⟩, fun u b => ?_⟩
      rw [C.crossLeft_flipRight]
      simpa using h u (negIoo b)
  obtain ⟨C₂, hback₂, hS₂, hT₂⟩ : ∃ C₂ : Crossing S T O,
      (∀ {S' T' O' : Set X} (C' : Crossing S' T' O'), C'.IsShrunk C₂ →
        ∃ C'' : Crossing S' T' O', C''.IsShrunk C) ∧
      (∀ u b, C₂.crossLeft (γ u, b) ∈ g '' closedBall 0 1 ↔ 0 ≤ (b : ℝ)) ∧
      ∀ u b, C₂.swap.crossLeft (γ' u, b) ∈ (j ∘ d) '' closedBall 0 1 ↔ 0 ≤ (b : ℝ) := by
    rcases hd.exists_side hY hj (hk C₁.swap hγ') (h0' C₁) with h | h
    · exact ⟨C₁, hback₁, hS₁, h⟩
    · refine ⟨C₁.flipLeft, fun C' h' => hback₁ _ h'.of_flipLeft, fun u b => ?_, fun u b => ?_⟩
      · rw [C₁.crossLeft_flipLeft]
        exact hS₁ u b
      · rw [C₁.swap_crossLeft_flipLeft]
        simpa using h u (negIoo b)
  obtain ⟨D, hDr, hDd, hDs⟩ := C₂.exists_rimDisc hγ hi hg (h0 C₂) hS₂
  have hjd : IsDiscMap (j ∘ d) := ⟨hj.continuous.comp_continuousOn hd.continuousOn,
    hj.injective.comp_injOn hd.injOn⟩
  obtain ⟨D', hDr', hDd', -⟩ :=
    C₂.swap.exists_rimDisc hγ'.continuous hγ'.injective hjd (h0' C₂) hT₂
  refine ⟨C₂, hback₂, ⟨D, D', fun u => by rw [hDr, hDr'], fun v hv hvT => ?_⟩, hDd, hDd'⟩
  obtain ⟨w, hw, e⟩ := hDd.subset ⟨v, ball_subset_closedBall hv, rfl⟩
  rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
  · exact hgT' w (mem_ball_zero_iff.2 h) (e ▸ hvT)
  · obtain ⟨z, hz, ez⟩ := hDs.superset ⟨w, mem_sphere_zero_iff_norm.2 h, rfl⟩
    exact (mem_ball_zero_iff.1 hv).ne (D.isDiscMap.injOn (sphere_subset_closedBall hz)
      (ball_subset_closedBall hv) (ez.trans e) ▸ mem_sphere_zero_iff_norm.1 hz)

end Crossing

end Canon

end
