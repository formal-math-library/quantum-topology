/-
The two sides of a collared set off the image of a map homotopic to the identity.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Connected.LocallyConnected

/-!
# The two sides of a collared set

Let a compact connected set `K` with a collar in a connected Hausdorff space be missed by a map
that is homotopic to the identity.  The circle valued function that winds once across the collar
is then null-homotopic, so it has a real lift, whose level through the middle of the collar cuts
the space into two connected open sides.

## Main results

* `CollarSides.exists_lift`: the real lift.
* `CollarSides.exists_sides`: the two sides.
* `CollarSides.subset_or_superset`, `CollarSides.isPreconnected_iInter`: far sides of disjoint
  collars are nested or disjoint, and the common part of the near sides is connected.
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace CollarSides

variable {X K : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [TopologicalSpace K]
  [CompactSpace K] [ConnectedSpace K]

section Single

variable {c : K × ℝ → X} (hc : IsOpenEmbedding c)
  {m : C(X, X)} (hm : m.Homotopic (ContinuousMap.id X)) (hdis : Disjoint (range m) (range c))

/-- The height, cut off at `-1` and `1`. -/
private def cut (s : ℝ) : ℝ := max (-1) (min 1 s)

private theorem continuous_cut : Continuous cut := by unfold cut; fun_prop

include hc hm hdis in
omit [ConnectedSpace X] in
/-- A real function whose only level `0` is the middle of the collar and that has there the sign
of the height, up to one sign for all. -/
theorem exists_lift : ∃ g : C(X, ℝ), (∀ x, g x = 0 → ∃ k, c (k, 0) = x) ∧
    (∀ k, g (c (k, 0)) = 0) ∧ ∀ k s, (0 < s → 0 < g (c (k, s))) ∧ (s < 0 → g (c (k, s)) < 0) := by
  classical
  let θ : X → Circle :=
    extend c (fun p => Circle.exp (Real.pi * (1 + cut p.2))) fun _ => 1
  have hon : ∀ k s, θ (c (k, s)) = Circle.exp (Real.pi * (1 + cut s)) := fun k s =>
    hc.injective.extend_apply _ _ (k, s)
  have hoff : ∀ x, x ∉ range c → θ x = 1 := fun x hx => extend_apply' _ _ x hx
  let S : Set X := c '' (univ ×ˢ Icc (-1) 1)
  have hS : IsClosed S :=
    ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
  have hout : EqOn θ (fun _ => 1) Sᶜ := fun x hx => by
    rcases em (x ∈ range c) with ⟨⟨k, s⟩, rfl⟩ | h
    · rw [hon]
      by_cases hs : s ≤ -1
      · simp [cut, hs]
      · have h1 : 1 ≤ s := le_of_not_gt fun h1 =>
          hx ⟨(k, s), ⟨trivial, (not_le.1 hs).le, h1.le⟩, rfl⟩
        simp [cut, h1, ← two_mul, mul_comm Real.pi 2]
    · exact hoff x h
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun x => by
    rcases em (x ∈ range c) with ⟨p, rfl⟩ | h
    · refine hc.continuousAt_iff.1 (Continuous.continuousAt ?_)
      exact ((Circle.exp.continuous.comp (continuous_const.mul
        (continuous_const.add (continuous_cut.comp continuous_snd))))).congr
          fun q => (hon q.1 q.2).symm
    · exact continuousAt_const.congr_of_eventuallyEq (hout.eventuallyEq_of_mem
        (hS.isOpen_compl.mem_nhds fun hx => h (image_subset_range _ _ hx)))
  let Θ : C(X, Circle) := ⟨θ, hθc⟩
  obtain ⟨H⟩ : (ContinuousMap.const X (1 : Circle)).Homotopic Θ := by
    have h := ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl Θ) hm
    rwa [ContinuousMap.comp_id, show Θ.comp m = ContinuousMap.const X 1 from
      ContinuousMap.ext fun x => hoff _ (disjoint_left.1 hdis (mem_range_self x))] at h
  have h0 : ∀ x, H.toContinuousMap (0, x) = Circle.exp ((ContinuousMap.const X (0 : ℝ)) x) :=
    fun x => by simp
  let L := Circle.isCoveringMap_exp.liftHomotopy H.toContinuousMap (ContinuousMap.const X 0) h0
  let f : C(X, ℝ) := L.comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩
  have hf : ∀ x, Circle.exp (f x) = θ x := fun x => by
    have := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H.toContinuousMap
      (ContinuousMap.const X 0) h0) (1, x)
    simpa [f, L, Θ] using this
  obtain ⟨k₀⟩ := (inferInstance : Nonempty K)
  let b : K × ℝ → ℝ := fun p => f (c p) - Real.pi * (1 + cut p.2)
  have hb : Continuous b :=
    (f.continuous.comp hc.continuous).sub (continuous_const.mul
      (continuous_const.add (continuous_cut.comp continuous_snd)))
  have hb1 : Circle.exp ∘ b = fun _ => 1 := funext fun p => by
    simp only [comp_apply, b, Circle.exp_sub, hf, hon p.1 p.2, div_self']
  have hconst : ∀ p, b p = b (k₀, 0) := fun p =>
    Circle.isCoveringMap_exp.const_of_comp hb (fun q r => by
      rw [show Circle.exp (b q) = 1 from congrFun hb1 q,
        show Circle.exp (b r) = 1 from congrFun hb1 r]) p (k₀, 0)
  set v := b (k₀, 0) + Real.pi
  have hval : ∀ k s, f (c (k, s)) = v + Real.pi * cut s := fun k s => by
    have := hconst (k, s)
    simp only [b] at this ⊢
    simp only [v, b]
    linarith
  refine ⟨⟨fun x => f x - v, by fun_prop⟩, fun x hx => ?_, fun k => ?_, fun k s => ⟨fun hs => ?_,
    fun hs => ?_⟩⟩
  · have hx' : θ x = Circle.exp v := by
      rw [← hf, show f x = v by simpa [sub_eq_zero] using hx]
    rcases em (x ∈ range c) with ⟨⟨k, s⟩, rfl⟩ | h
    · have h1 : Real.pi * cut s = 0 := by
        have := hval k s
        simp only [ContinuousMap.coe_mk, sub_eq_zero] at hx
        linarith
      have h2 : cut s = 0 := (mul_eq_zero.1 h1).resolve_left Real.pi_ne_zero
      refine ⟨k, ?_⟩
      rw [show s = 0 by
        rcases lt_trichotomy s 0 with hs | hs | hs
        · simp only [cut] at h2
          rcases le_total (-1) (min 1 s) with h3 | h3
          · rw [max_eq_right h3, min_eq_right (by linarith)] at h2; exact h2
          · rw [max_eq_left h3] at h2; linarith
        · exact hs
        · simp only [cut] at h2
          rcases le_total 1 s with h3 | h3
          · rw [min_eq_left h3] at h2; norm_num at h2
          · rw [min_eq_right h3, max_eq_right (by linarith)] at h2; exact h2]
    · exfalso
      have h2 : Circle.exp v = Circle.exp Real.pi := by
        simp [v, Circle.exp_add, show Circle.exp (b (k₀, 0)) = 1 from congrFun hb1 _]
      rw [hoff x h, h2] at hx'
      have h3 := congrArg (fun z : Circle => (z : ℂ).re) hx'
      norm_num at h3
  · simp [hval, cut]
  · have : 0 < cut s := lt_max_of_lt_right (lt_min one_pos hs)
    simp only [ContinuousMap.coe_mk, hval]
    nlinarith [Real.pi_pos]
  · have : cut s < 0 := max_lt (by norm_num) (min_lt_of_right_lt hs)
    simp only [ContinuousMap.coe_mk, hval]
    nlinarith [Real.pi_pos]

include hc in
omit [T2Space X] [CompactSpace K] in
/-- The side on which a function with the properties of `exists_lift` is positive is connected and
its union with the middle is closed. -/
theorem isPreconnected_side {g : C(X, ℝ)} (hg : ∀ x, g x = 0 → ∃ k, c (k, 0) = x)
    (h0 : ∀ k, g (c (k, 0)) = 0) {ε : ℝ} (hε : ∀ k s, 0 < ε * s → 0 < g (c (k, s)))
    (hε' : ∀ k s, ε * s < 0 → g (c (k, s)) < 0) (hne : ε ≠ 0) :
    IsPreconnected {x | 0 < g x} := by
  have hA : IsOpen {x | 0 < g x} := isOpen_lt continuous_const g.continuous
  let Hp : Set X := c '' (univ ×ˢ {s | 0 < ε * s})
  have hHp : IsPreconnected Hp := by
    refine (isPreconnected_univ.prod
      (Convex.isPreconnected fun s hs t ht a b ha hb hab => ?_)).image _ hc.continuous.continuousOn
    show 0 < ε * (a • s + b • t)
    rw [smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm, mul_left_comm ε b]
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab
      simpa [hab] using ht
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hs) (mul_nonneg hb ht.le)
  have hHA : Hp ⊆ {x | 0 < g x} := by
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    exact hε p.1 p.2 hp
  intro u v hu hv huv hnu hnv
  by_contra hno
  rw [not_nonempty_iff_eq_empty] at hno
  -- one part misses the half collar, so it is clopen in the whole space
  suffices key : ∀ u v : Set X, IsOpen u → IsOpen v → {x | 0 < g x} ⊆ u ∪ v →
      ({x | 0 < g x} ∩ (u ∩ v)) = ∅ → Hp ⊆ u → ({x | 0 < g x} ∩ v) = ∅ by
    rcases hHp.subset_or_subset (hA.inter hu) (hA.inter hv)
      (disjoint_left.2 fun x hx hx' => (eq_empty_iff_forall_notMem.1 hno) x ⟨hx.1, hx.2, hx'.2⟩)
      (fun x hx => (huv (hHA hx)).imp (fun h => ⟨hHA hx, h⟩) fun h => ⟨hHA hx, h⟩) with h | h
    · exact hnv.ne_empty (key u v hu hv huv hno fun x hx => (h hx).2)
    · exact hnu.ne_empty (key v u hv hu (union_comm u v ▸ huv)
        (by rwa [inter_comm v u]) fun x hx => (h hx).2)
  intro u v hu hv huv hno hHu
  set Q := {x | 0 < g x} ∩ v
  have hQ : IsClopen Q := by
    refine ⟨⟨?_⟩, hA.inter hv⟩
    have : Qᶜ = {x | g x < 0} ∪ range c ∪ ({x | 0 < g x} ∩ u) := by
      ext x
      constructor
      · intro hx
        rcases lt_trichotomy (g x) 0 with h | h | h
        · exact .inl (.inl h)
        · obtain ⟨k, hk⟩ := hg x h
          exact .inl (.inr ⟨_, hk⟩)
        · exact .inr ⟨h, (huv h).resolve_right fun hv => hx ⟨h, hv⟩⟩
      · intro h hQ
        obtain ⟨hx, hxv⟩ : 0 < g x ∧ x ∈ v := hQ
        rcases h with (h | ⟨p, rfl⟩) | h
        · exact (lt_asymm hx h).elim
        · have hp : 0 < ε * p.2 := by
            rcases lt_trichotomy (ε * p.2) 0 with h | h | h
            · exact absurd hx (hε' p.1 p.2 h).not_gt
            · rw [mul_eq_zero, or_iff_right hne] at h
              rw [show p = (p.1, 0) from Prod.ext rfl h, h0] at hx
              exact absurd hx (lt_irrefl _)
            · exact h
          exact (eq_empty_iff_forall_notMem.1 hno) _ ⟨hx, hHu ⟨p, ⟨trivial, hp⟩, rfl⟩, hxv⟩
        · exact (eq_empty_iff_forall_notMem.1 hno) _ ⟨hx, h.2, hxv⟩
    rw [this]
    exact ((isOpen_lt g.continuous continuous_const).union hc.isOpen_range).union (hA.inter hu)
  rcases isClopen_iff.1 hQ with h | h
  · exact h
  · obtain ⟨k⟩ := (inferInstance : Nonempty K)
    have : c (k, 0) ∈ Q := h ▸ mem_univ _
    exact absurd this.1 (by rw [mem_ofPred_eq, h0]; exact lt_irrefl 0)

include hc hm hdis in
/-- **The two sides.** -/
theorem exists_sides : ∃ (ε : ℝ) (A Ω : Set X), (ε = 1 ∨ ε = -1) ∧ IsOpen A ∧ IsOpen Ω ∧
    IsPreconnected A ∧ IsPreconnected Ω ∧ Disjoint A Ω ∧ A ∪ Ω = (range fun k => c (k, 0))ᶜ ∧
    range m ⊆ A ∧ ∀ k s, (0 < ε * s → c (k, s) ∈ Ω) ∧ (ε * s < 0 → c (k, s) ∈ A) := by
  obtain ⟨g, hg, h0, hsign⟩ := exists_lift hc hm hdis
  have hne : ∀ x, g (m x) ≠ 0 := fun x h =>
    let ⟨k, hk⟩ := hg _ h
    disjoint_left.1 hdis (mem_range_self x) ⟨_, hk⟩
  have hmconn : IsPreconnected (range m) := isPreconnected_range m.continuous
  obtain ⟨ε, hε, hmA, hΩ⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (∀ x, ε * g (m x) < 0) ∧
      ∀ k s, (0 < ε * s → 0 < ε * g (c (k, s))) ∧ (ε * s < 0 → ε * g (c (k, s)) < 0) := by
    rcases hmconn.subset_or_subset (isOpen_lt g.continuous continuous_const)
      (isOpen_lt continuous_const g.continuous)
      (disjoint_left.2 fun x (hx : g x < 0) (hx' : 0 < g x) => lt_asymm hx hx')
      (by rintro _ ⟨x, rfl⟩; exact (hne x).lt_or_gt) with h | h
    · refine ⟨1, .inl rfl, fun x => by simpa using h (mem_range_self x), fun k s => ?_⟩
      simpa using hsign k s
    · refine ⟨-1, .inr rfl, fun x => by simpa using h (mem_range_self x), fun k s => ?_⟩
      simpa using And.intro (hsign k s).2 (hsign k s).1
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  let g' : C(X, ℝ) := ⟨fun x => ε * g x, by fun_prop⟩
  let g'' : C(X, ℝ) := ⟨fun x => -(ε * g x), by fun_prop⟩
  have hz : ∀ x, ε * g x = 0 → ∃ k, c (k, 0) = x := fun x hx =>
    hg x ((mul_eq_zero.1 hx).resolve_left hε0)
  refine ⟨ε, {x | 0 < g'' x}, {x | 0 < g' x}, hε, isOpen_lt continuous_const g''.continuous,
    isOpen_lt continuous_const g'.continuous,
    isPreconnected_side hc (g := g'') (fun x hx => hz x (by simpa [g''] using hx))
      (fun k => by simp [g'', h0]) (ε := -ε)
      (fun k s hs => by simpa [g''] using (hΩ k s).2 (by linarith))
      (fun k s hs => by simpa [g''] using (hΩ k s).1 (by linarith)) (neg_ne_zero.2 hε0),
    isPreconnected_side hc (g := g') hz (fun k => by simp [g', h0]) (fun k s => (hΩ k s).1)
      (fun k s => (hΩ k s).2) hε0,
    disjoint_left.2 fun x hx hx' => ?_, ?_, ?_, fun k s => ⟨(hΩ k s).1, fun hs => ?_⟩⟩
  · simp only [mem_ofPred_eq, g', g'', ContinuousMap.coe_mk] at hx hx'
    linarith
  · ext x
    simp only [mem_union, mem_ofPred_eq, g', g'', ContinuousMap.coe_mk, mem_compl_iff, mem_range,
      Left.neg_pos_iff]
    refine ⟨fun h ⟨k, hk⟩ => ?_, fun h => (lt_or_gt_of_ne fun he => h (hz x he)).imp id id⟩
    subst hk
    simp [h0] at h
  · rintro _ ⟨x, rfl⟩
    simpa [g''] using hmA x
  · simpa [g''] using (hΩ k s).2 hs

end Single

variable {ι : Type*} {d : ι → K × ℝ → X} {A Ω : ι → Set X}
  (hd : ∀ i, IsOpenEmbedding (d i)) (hdd : Pairwise (Disjoint on fun i => range (d i)))
  (hA : ∀ i, IsOpen (A i)) (hΩ : ∀ i, IsOpen (Ω i)) (hdis : ∀ i, Disjoint (A i) (Ω i))
  (hun : ∀ i, A i ∪ Ω i = (range fun k => d i (k, 0))ᶜ)
  (hside : ∀ i k s, (0 < s → d i (k, s) ∈ Ω i) ∧ (s < 0 → d i (k, s) ∈ A i))

include hA hΩ hdis hun in
omit [T2Space X] [ConnectedSpace X] [TopologicalSpace K] [CompactSpace K] [ConnectedSpace K] in
/-- A connected set off the middle lies on one side. -/
theorem subset_or_subset {i : ι} {S : Set X} (hS : IsPreconnected S)
    (hoff : ∀ k, d i (k, 0) ∉ S) : S ⊆ A i ∨ S ⊆ Ω i :=
  hS.subset_or_subset (hA i) (hΩ i) (hdis i) fun x hx => by
    rw [hun i]
    rintro ⟨k, rfl⟩
    exact hoff k hx

include hd hside in
omit [T2Space X] [ConnectedSpace X] [CompactSpace K] [ConnectedSpace K] in
/-- The middle lies in the closure of each side. -/
theorem middle_subset_closure (i : ι) :
    (range fun k => d i (k, 0)) ⊆ closure (A i) ∩ closure (Ω i) := by
  rintro _ ⟨k, rfl⟩
  have hc : Continuous fun s => d i (k, s) := (hd i).continuous.comp (by fun_prop)
  refine ⟨?_, ?_⟩
  · exact mem_closure_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0)))
      (eventually_nhdsWithin_of_forall fun s hs => (hside i k s).2 hs)
  · exact mem_closure_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      (eventually_nhdsWithin_of_forall fun s hs => (hside i k s).1 hs)

variable (hAc : ∀ i, IsPreconnected (A i)) (hΩc : ∀ i, IsPreconnected (Ω i)) {x₀ : X}
  (hx₀ : ∀ i, x₀ ∈ A i)

include hd hdd hA hΩ hdis hun hside hAc hΩc hx₀ in
omit [T2Space X] [ConnectedSpace X] [CompactSpace K] in
/-- Two far sides with a common point are nested. -/
theorem subset_or_superset {i j : ι} (hij : i ≠ j) {g : X} (hgi : g ∈ Ω i) (hgj : g ∈ Ω j) :
    Ω i ⊆ Ω j ∨ Ω j ⊆ Ω i := by
  have hoff : ∀ k k', d i (k, 0) ≠ d j (k', 0) := fun k k' h =>
    disjoint_left.1 (hdd hij) (mem_range_self _) ⟨_, h.symm⟩
  rcases subset_or_subset hA hΩ hdis hun (i := j)
    (isPreconnected_range ((hd i).continuous.comp (by fun_prop) :
      Continuous fun k => d i (k, 0)))
    (fun k' ⟨k, hk⟩ => hoff k k' hk) with h | h
  · -- the closed far side of `j` misses the middle of `i`
    right
    have hS : IsPreconnected (Ω j ∪ range fun k => d j (k, 0)) :=
      (hΩc j).subset_closure subset_union_left
        (union_subset subset_closure ((middle_subset_closure hd hside j).trans inter_subset_right))
    rcases subset_or_subset hA hΩ hdis hun (i := i) hS (fun k hk => hk.elim
      (disjoint_left.1 (hdis j) (h ⟨k, rfl⟩)) fun ⟨k', hk'⟩ => hoff k k' hk'.symm) with h' | h'
    · exact absurd (h' (.inl hgj)) (fun hg => disjoint_left.1 (hdis i) hg hgi)
    · exact subset_union_left.trans h'
  · left
    have hS : IsPreconnected (A j ∪ range fun k => d j (k, 0)) :=
      (hAc j).subset_closure subset_union_left
        (union_subset subset_closure ((middle_subset_closure hd hside j).trans inter_subset_left))
    rcases subset_or_subset hA hΩ hdis hun (i := i) hS (fun k hk => hk.elim
      (fun hk => disjoint_left.1 (hdis j) hk (h ⟨k, rfl⟩)) fun ⟨k', hk'⟩ => hoff k k' hk'.symm)
      with h' | h'
    · intro x hx
      by_contra hxj
      refine disjoint_left.1 (hdis i) (h' ?_) hx
      rcases em (x ∈ range fun k => d j (k, 0)) with ht | ht
      · exact .inr ht
      · rw [← mem_compl_iff, ← hun j] at ht
        exact .inl (ht.resolve_right hxj)
    · exact absurd (h' (.inl (hx₀ j))) (disjoint_left.1 (hdis i) (hx₀ i))

include hd hdd hA hΩ hdis hun hside hx₀ in
omit [T2Space X] [CompactSpace K] in
/-- The common part of the near sides is connected. -/
theorem isPreconnected_iInter (s : Finset ι) : IsPreconnected (⋂ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPreconnected_univ
  | insert k s hk ih =>
    rw [Finset.set_biInter_insert]
    set O := ⋂ i ∈ s, A i
    have hOo : IsOpen O := isOpen_biInter_finset fun i _ => hA i
    have hx₀O : x₀ ∈ O := mem_iInter₂.2 fun i _ => hx₀ i
    by_cases hmeet : Disjoint (range (d k)) O
    · rcases subset_or_subset hA hΩ hdis hun (i := k) ih
        (fun q hq => disjoint_left.1 hmeet (mem_range_self _) hq) with h | h
      · rwa [inter_eq_right.2 h]
      · exact absurd (h hx₀O) (disjoint_left.1 (hdis k) (hx₀ k))
    have hkO : range (d k) ⊆ O := by
      obtain ⟨_, ⟨p, rfl⟩, hp⟩ := not_disjoint_iff.1 hmeet
      refine subset_iInter₂ fun i hi => ?_
      have hik : i ≠ k := fun h => hk (h ▸ hi)
      rcases subset_or_subset hA hΩ hdis hun (i := i) (isPreconnected_range (hd k).continuous)
        (fun q hq => disjoint_left.1 (hdd hik) (mem_range_self _) hq) with h | h
      · exact h
      · exact absurd (h (mem_range_self p))
          (disjoint_left.1 (hdis i) (mem_iInter₂.1 hp i hi))
    set O' := A k ∩ O
    let Hn : Set X := d k '' (univ ×ˢ Iio 0)
    have hHn : IsPreconnected Hn :=
      (isPreconnected_univ.prod isPreconnected_Iio).image _ (hd k).continuous.continuousOn
    have hHO : Hn ⊆ O' := by
      rintro _ ⟨⟨q, r⟩, ⟨-, hr⟩, rfl⟩
      exact ⟨(hside k q r).2 hr, hkO (mem_range_self _)⟩
    intro u v hu hv huv hnu hnv
    by_contra hno
    rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hno
    suffices key : ∀ u v : Set X, IsOpen u → IsOpen v → O' ⊆ u ∪ v →
        (∀ x, x ∉ O' ∩ (u ∩ v)) → Hn ⊆ u → O' ∩ v = ∅ by
      rcases hHn.subset_or_subset ((hA k).inter hOo |>.inter hu) ((hA k).inter hOo |>.inter hv)
        (disjoint_left.2 fun x hx hx' => hno x ⟨hx.1, hx.2, hx'.2⟩)
        (fun x hx => (huv (hHO hx)).imp (fun h => ⟨hHO hx, h⟩) fun h => ⟨hHO hx, h⟩) with h | h
      · exact hnv.ne_empty (key u v hu hv huv hno fun x hx => (h hx).2)
      · exact hnu.ne_empty (key v u hv hu (union_comm u v ▸ huv)
          (fun x hx => hno x ⟨hx.1, hx.2.2, hx.2.1⟩) fun x hx => (h hx).2)
    intro u v hu hv huv hno hHu
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    -- split the larger part
    obtain ⟨y, hyO, hy, hy'⟩ := ih (O' ∩ u ∪ range (d k) ∪ Ω k) (O' ∩ v)
      (((((hA k).inter hOo).inter hu).union (hd k).isOpen_range).union (hΩ k))
      (((hA k).inter hOo).inter hv) (fun z hz => by
        rcases em (z ∈ range fun q => d k (q, 0)) with ⟨q, hq⟩ | ht
        · exact .inl (.inl (.inr ⟨_, hq⟩))
        rw [← mem_compl_iff, ← hun k] at ht
        rcases ht with h | h
        · exact (huv ⟨h, hz⟩).elim (fun hu => .inl (.inl (.inl ⟨⟨h, hz⟩, hu⟩)))
            fun hv => .inr ⟨⟨h, hz⟩, hv⟩
        · exact .inl (.inr h))
      (by
        obtain ⟨q⟩ := (inferInstance : Nonempty K)
        exact ⟨d k (q, 0), hkO (mem_range_self _), .inl (.inr (mem_range_self _))⟩)
      ⟨x, hx.1.2, hx⟩
    rcases hy with (h | ⟨⟨q, r⟩, rfl⟩) | h
    · exact hno y ⟨h.1, h.2, hy'.2⟩
    · rcases lt_trichotomy r 0 with hr | rfl | hr
      · exact hno _ ⟨hy'.1, hHu ⟨(q, r), ⟨trivial, hr⟩, rfl⟩, hy'.2⟩
      · have : d k (q, 0) ∈ A k ∪ Ω k := .inl hy'.1.1
        rw [hun k] at this
        exact this ⟨q, rfl⟩
      · exact disjoint_left.1 (hdis k) hy'.1.1 ((hside k q r).1 hr)
    · exact disjoint_left.1 (hdis k) hy'.1.1 h

end CollarSides
