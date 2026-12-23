/-
Continuous families of framed flow categories.
-/
import Canon.Lemmas.StatementNotions.FlowRealization.Cells
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Between
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Box
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Relation
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Tubes

/-!
# Continuous families of framed flow categories

Let the immersions and the frames of a flow category, and the sizes of the cells of its realisation,
depend continuously on a parameter.  The cells of all members of the family together are glued to a
compact Hausdorff space that contains the realisations of all members.

## Main definitions

* `StatementNotions.KhovanovFlow.FamilyCell`, `StatementNotions.KhovanovFlow.FamilyGlues`: the cells of
  the family and their gluing.

## Main results

* `StatementNotions.KhovanovFlow.IsContinuousFamily.isGluing`: the rules for a gluing hold.
-/

universe w v u

open CategoryTheory Set Topology
open scoped unitInterval

namespace StatementNotions.KhovanovFlow

variable {Λ : Type w} [TopologicalSpace Λ] {C : Type u} [Category.{v} C]
  [∀ x y : C, TopologicalSpace (x ⟶ y)] {g : C → ℕ} {N : ℕ} {d : Fin N → ℕ}
  {J : Λ → FlowFraming C g d} (T : ∀ t, (J t).Thickening)

/-- The cell of an object in a family: the points of the cells of all members. -/
abbrev FamilyCell (x : C) : Type w :=
  {p : Λ × FlowSpace d // p.2 ∈ (T p.1).cell (g x)}

/-- The boundary of the cell of an object in a family. -/
def familyBoundary (x : C) : Set (FamilyCell T x) :=
  {a | a.1.2 ∉ (T a.1.1).interior (g x)}

/-- The gluing in a family: points of the same member are glued as in that member. -/
def FamilyGlues ⦃x y : C⦄ (a : FamilyCell T x) (b : FamilyCell T y) : Prop :=
  ∃ h : b.1.1 = a.1.1, (T a.1.1).Glues (x := x) (y := y) ⟨a.1.2, a.2⟩ ⟨b.1.2, h ▸ b.2⟩

variable {T}

omit [TopologicalSpace Λ] in
/-- The gluing in a family in terms of the tubes. -/
theorem familyGlues_iff {x y : C} {a : FamilyCell T x} {b : FamilyCell T y} :
    FamilyGlues T a b ↔ b.1.1 = a.1.1 ∧ g y < g x ∧ ∃ f : x ⟶ y, ∀ κ : FlowCoordinate d,
      a.1.2 κ = if g y ≤ κ.level ∧ κ.level < g x then
        (J a.1.1).tube f (fun k => b.1.2 (.inr k)) κ else b.1.2 κ :=
  ⟨fun ⟨h, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨h, h'⟩⟩

omit [TopologicalSpace Λ] in
/-- Gluing in a family is transitive. -/
theorem FamilyGlues.trans {x y z : C} {a : FamilyCell T x} {b : FamilyCell T y}
    {c : FamilyCell T z} (h : FamilyGlues T a b) (h' : FamilyGlues T b c) : FamilyGlues T a c := by
  obtain ⟨⟨t, a⟩, ha⟩ := a
  obtain ⟨⟨t', b⟩, hb⟩ := b
  obtain ⟨⟨t'', c⟩, hc⟩ := c
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  obtain rfl : t' = t := e
  obtain rfl : t'' = t' := e'
  exact ⟨rfl, h.trans h'⟩

omit [TopologicalSpace Λ] in
/-- If a point of a family is glued to two points, then these are equal or glued to each other. -/
theorem FamilyGlues.eq_or {x y z : C} {a : FamilyCell T x} {b : FamilyCell T y}
    {c : FamilyCell T z} (h : FamilyGlues T a b) (h' : FamilyGlues T a c) :
    (⟨y, b⟩ : Σ x, FamilyCell T x) = ⟨z, c⟩ ∨ FamilyGlues T b c ∨ FamilyGlues T c b := by
  obtain ⟨⟨t, a⟩, ha⟩ := a
  obtain ⟨⟨t', b⟩, hb⟩ := b
  obtain ⟨⟨t'', c⟩, hc⟩ := c
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  obtain rfl : t' = t := e
  obtain rfl : t'' = t' := e'
  rcases lt_trichotomy (g y) (g z) with hyz | hyz | hyz
  · exact Or.inr (Or.inr ⟨rfl, h.glues h' hyz⟩)
  · have h1 := h.eq h' hyz
    cases h1
    exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨rfl, h'.glues h hyz⟩)

/-- The point of the cell of an object in a family with a given parameter and given coordinates in
the unit interval. -/
noncomputable def familyBoxPoint (T : ∀ t, (J t).Thickening) (x : C)
    (p : Λ × (BoxCoordinate d (g x) → I)) : FamilyCell T x :=
  ⟨(p.1, boxPoint (T p.1).bound (T p.1).radius (g x) p.2),
    boxPoint_mem_cell (T p.1).bound_pos (T p.1).radius_pos (g x) p.2⟩

omit [TopologicalSpace Λ] in
/-- The parametrisation of the cells of a family is bijective. -/
theorem bijective_familyBoxPoint (x : C) : Function.Bijective (familyBoxPoint T x) := by
  constructor
  · rintro ⟨t, s⟩ ⟨t', s'⟩ h
    have h1 := congrArg Subtype.val h
    obtain rfl : t = t' := congrArg Prod.fst h1
    exact congrArg (Prod.mk t)
      (boxPoint_injective (T t).bound_pos (T t).radius_pos (g x) (congrArg Prod.snd h1))
  · rintro ⟨⟨t, b⟩, hb⟩
    obtain ⟨s, rfl⟩ := exists_boxPoint_eq (T t).bound_pos (T t).radius_pos hb
    exact ⟨(t, s), rfl⟩

namespace IsContinuousFamily

/-- The parametrisation of the cells of a continuous family is continuous. -/
theorem continuous_familyBoxPoint (hT : IsContinuousFamily T) (x : C) :
    Continuous (familyBoxPoint T x) :=
  (continuous_fst.prodMk ((continuous_boxPoint (g x)).comp
    (((hT.bound.comp continuous_fst).prodMk (hT.radius.comp continuous_fst)).prodMk
      continuous_snd))).subtype_mk _

/-- The cells of a continuous family are compact. -/
theorem compactSpace [CompactSpace Λ] (hT : IsContinuousFamily T) (x : C) :
    CompactSpace (FamilyCell T x) :=
  (bijective_familyBoxPoint x).surjective.compactSpace (hT.continuous_familyBoxPoint x)

/-- The cells of a continuous family are the products of the parameter space with cubes. -/
noncomputable def homeomorph [CompactSpace Λ] [T2Space Λ] (hT : IsContinuousFamily T) (x : C) :
    Λ × (BoxCoordinate d (g x) → I) ≃ₜ FamilyCell T x :=
  (hT.continuous_familyBoxPoint x).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (bijective_familyBoxPoint x))

/-- The boundary of a cell of a continuous family is cofibred. -/
theorem cofibred_familyBoundary [CompactSpace Λ] [T2Space Λ] (hT : IsContinuousFamily T) (x : C) :
    Cofibred (familyBoundary T x) := by
  have h := ((cofibred_empty (X := Λ)).prod
    (cofibred_cubeBoundary_of_finite (BoxCoordinate d (g x)))).image_homeomorph (hT.homeomorph x)
  convert h using 1
  ext a
  obtain ⟨⟨t, s⟩, rfl⟩ := (hT.homeomorph x).surjective a
  rw [(hT.homeomorph x).injective.mem_set_image]
  change boxPoint _ _ _ s ∉ (T t).interior (g x) ↔ _
  rw [boxPoint_mem_interior_iff (T t).bound_pos (T t).radius_pos, not_forall]
  simp only [mem_union, mem_prod, mem_univ, true_and, mem_empty_iff_false, false_and, or_false,
    mem_ofPred_eq]
  refine exists_congr fun κ => ?_
  rw [not_and_or, not_not, not_not]

/-- The gluing in a continuous family is closed. -/
theorem isClosed_familyGlues [T2Space Λ] (hT : IsContinuousFamily T) (x y : C)
    [CompactSpace (x ⟶ y)] :
    IsClosed {p : FamilyCell T x × FamilyCell T y | FamilyGlues T p.1 p.2} := by
  by_cases hxy : g y < g x
  · have h1 : IsClosed {p : (FamilyCell T x × FamilyCell T y) × (x ⟶ y) |
        ∀ κ : FlowCoordinate d, p.1.1.1.2 κ = if g y ≤ κ.level ∧ κ.level < g x then
          (J p.1.1.1.1).tube p.2 (fun k => p.1.2.1.2 (.inr k)) κ else p.1.2.1.2 κ} := by
      rw [ofPred_forall]
      refine isClosed_iInter fun κ => isClosed_eq (by fun_prop) ?_
      split_ifs
      · have h2 := (hT.continuous_tube x y).comp
          (f := fun p : (FamilyCell T x × FamilyCell T y) × (x ⟶ y) =>
            ((p.1.1.1.1, p.2), fun k => p.1.2.1.2 (.inr k))) (by fun_prop)
        fun_prop
      · fun_prop
    have h2 : IsClosed {p : (FamilyCell T x × FamilyCell T y) × (x ⟶ y) |
        p.1.2.1.1 = p.1.1.1.1} := isClosed_eq (by fun_prop) (by fun_prop)
    convert isClosedMap_fst_of_compactSpace _ (h2.inter h1) using 1
    ext p
    refine familyGlues_iff.trans ⟨?_, ?_⟩
    · rintro ⟨h2, -, f, hf⟩
      exact ⟨(p, f), ⟨h2, hf⟩, rfl⟩
    · rintro ⟨⟨p', f⟩, ⟨h2, hf⟩, rfl⟩
      exact ⟨h2, hxy, f, hf⟩
  · convert isClosed_empty using 1
    exact eq_empty_of_forall_notMem fun p hp => hxy (familyGlues_iff.1 hp).2.1

/-- Let a point `a` be glued to a point `c` of a cell of the level `i`, with small enough
coordinates.  Then the points near `a` whose coordinate `rᵢ` is zero are also glued to the cell of
`c`. -/
theorem eventually_exists_familyGlues (hT : IsContinuousFamily T) {x z : C} [CompactSpace (x ⟶ z)]
    {a : FamilyCell T x} {c : FamilyCell T z} (h : FamilyGlues T a c) {i : Fin N} (hi : g z = i)
    (hc : ∀ k : Σ i : Fin N, Fin (d i), g z ≤ k.1 → |c.1.2 (.inr k)| < (T c.1.1).radius) :
    ∀ᶠ a' in 𝓝 a, a'.1.2 (.inl i) = 0 → ∃ c' : FamilyCell T z, FamilyGlues T a' c' := by
  obtain ⟨ht, hzx, f, hf⟩ := familyGlues_iff.1 h
  obtain ⟨W, hW, h1⟩ := hT.exists_nhds_eventually_exists_tube_eq hzx a.1.1 f
    (s := fun k => c.1.2 (.inr k)) fun k hk _ => ht ▸ hc k hk
  -- the coordinates between the two levels
  let v : FamilyCell T x → FlowSpace d := fun a' => WithLp.toLp 2 (Sum.elim
    (fun j => if g z < j ∧ j < g x then a'.1.2 (.inl j) else 0)
    fun k => if g z ≤ k.1 ∧ k.1 < g x then a'.1.2 (.inr k) else 0)
  have hv : Continuous v := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun κ => ?_)
    rcases κ with j | k
    · change Continuous fun a' : FamilyCell T x => if g z < j ∧ j < g x then a'.1.2 (.inl j) else 0
      split_ifs <;> fun_prop
    · change Continuous fun a' : FamilyCell T x =>
        if g z ≤ k.1 ∧ k.1 < g x then a'.1.2 (.inr k) else 0
      split_ifs <;> fun_prop
  have hva : v a = (J a.1.1).tube f fun k => c.1.2 (.inr k) := by
    have hb := (J a.1.1).isBetween_tube f fun k => c.1.2 (.inr k)
    ext κ
    rcases κ with j | k
    · change (if g z < j ∧ j < g x then a.1.2 (.inl j) else 0) = _
      split_ifs with hj
      · exact (hf (.inl j)).trans (if_pos ⟨hj.1.le, hj.2⟩)
      · exact (hb.1 j hj).symm
    · change (if g z ≤ k.1 ∧ k.1 < g x then a.1.2 (.inr k) else 0) = _
      split_ifs with hk
      · exact (hf (.inr k)).trans (if_pos hk)
      · exact (hb.2 k hk).symm
  have h2 := hv.continuousAt.eventually (hva ▸ hW : W ∈ 𝓝 (v a))
  have h3 := (continuous_subtype_val.fst (X := FamilyCell T x)).continuousAt.eventually h1
  filter_upwards [h2, h3] with a' h4 h5 h0
  obtain ⟨f', s', hs', h6⟩ := h5 (v a') h4 ⟨fun j hj => if_neg hj, fun k hk => if_neg hk⟩ (by
    intro j
    change 0 ≤ if g z < j ∧ j < g x then a'.1.2 (.inl j) else 0
    split_ifs with hj
    · have h6 := (a'.2 j).1
      rw [if_pos hj.2] at h6
      exact h6.1
    · exact le_rfl)
  -- the point of the cell of `z`
  let e : FlowSpace d := WithLp.toLp 2 fun κ =>
    if g z ≤ κ.level ∧ κ.level < g x then Sum.elim (fun _ => 0) s' κ else a'.1.2 κ
  have hmid : ∀ κ : FlowCoordinate d, g z ≤ κ.level → κ.level < g x →
      e κ = Sum.elim (fun _ => 0) s' κ := fun κ hκ hκ' => if_pos ⟨hκ, hκ'⟩
  have hout : ∀ κ : FlowCoordinate d, ¬ (g z ≤ κ.level ∧ κ.level < g x) → e κ = a'.1.2 κ :=
    fun κ hκ => if_neg hκ
  have he : e ∈ (T a'.1.1).cell (g z) := by
    intro j
    have h7 := a'.2 j
    by_cases hj : (j : ℕ) < g z
    · have hj' : ¬ (g z ≤ j ∧ j < g x) := fun h => absurd hj (not_lt.2 h.1)
      rw [if_pos (hj.trans hzx)] at h7
      rw [if_pos hj, hout (.inl j) hj']
      refine ⟨h7.1, fun k => ?_⟩
      rw [if_pos hj, hout (.inr ⟨j, k⟩) hj']
      exact (h7.2 k).trans_eq (if_pos (hj.trans hzx))
    · by_cases hj' : (j : ℕ) < g x
      · rw [if_neg hj, hmid (.inl j) (not_lt.1 hj) hj']
        refine ⟨rfl, fun k => ?_⟩
        rw [if_neg hj, hmid (.inr ⟨j, k⟩) (not_lt.1 hj) hj']
        exact hs' _
      · rw [if_neg hj'] at h7
        rw [if_neg hj, hout (.inl j) fun h => hj' h.2]
        refine ⟨h7.1, fun k => ?_⟩
        rw [if_neg hj, hout (.inr ⟨j, k⟩) fun h => hj' h.2]
        exact (h7.2 k).trans_eq (if_neg hj')
  refine ⟨⟨(a'.1.1, e), he⟩, familyGlues_iff.2 ⟨rfl, hzx, f', fun κ => ?_⟩⟩
  split_ifs with hκ
  · change _ = (J a'.1.1).tube f' (fun k => e (.inr k)) κ
    rw [(J a'.1.1).tube_congr f' fun k hk hk' => hmid (.inr k) hk hk']
    refine Eq.trans ?_ (congrArg (fun w : FlowSpace d => w κ) h6).symm
    rcases κ with j | k
    · change _ = if g z < j ∧ j < g x then a'.1.2 (.inl j) else 0
      split_ifs with hj
      · rfl
      · obtain rfl : j = i := Fin.ext ((hκ.1.eq_of_not_lt fun h => hj ⟨h, hκ.2⟩).symm.trans hi)
        exact h0
    · exact (if_pos hκ).symm
  · exact (hout κ hκ).symm

/-- Let a point `a` be glued to an interior point of a cell of `y`.  Then every boundary point near
`a` has a coordinate `rᵢ` equal to zero, for a level `i` between those of the two cells. -/
theorem eventually_exists_eq_zero (hT : IsContinuousFamily T) {x y : C} {a : FamilyCell T x}
    {b : FamilyCell T y} (h : FamilyGlues T a b) (hb : b ∉ familyBoundary T y) :
    ∀ᶠ a' in 𝓝 a, a' ∈ familyBoundary T x →
      ∃ i : Fin N, g y ≤ i ∧ i < g x ∧ a'.1.2 (.inl i) = 0 := by
  have hR : Continuous fun a' : FamilyCell T x => (T a'.1.1).bound :=
    hT.bound.comp continuous_subtype_val.fst
  have hε : Continuous fun a' : FamilyCell T x => (T a'.1.1).radius :=
    hT.radius.comp continuous_subtype_val.fst
  obtain ⟨h1, h2, h3⟩ : (∀ i : Fin N, (i : ℕ) < g y → 0 < a.1.2 (.inl i)) ∧
      (∀ i : Fin N, a.1.2 (.inl i) < (T a.1.1).bound) ∧ ∀ k : Σ i : Fin N, Fin (d i),
        |a.1.2 (.inr k)| < if (k.1 : ℕ) < g x then (T a.1.1).bound else (T a.1.1).radius := by
    obtain ⟨⟨t, a⟩, ha⟩ := a
    obtain ⟨⟨t', b⟩, hb'⟩ := b
    obtain ⟨e, h⟩ := h
    obtain rfl : t' = t := e
    exact lt_of_glues h (not_not.1 hb)
  have h4 : ∀ᶠ a' in 𝓝 a, ∀ i : Fin N, (i : ℕ) < g y → 0 < a'.1.2 (.inl i) := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases hi : (i : ℕ) < g y
    · have hc : Continuous fun a' : FamilyCell T x => a'.1.2 (.inl i) := by fun_prop
      exact (hc.continuousAt.eventually_const_lt (h1 i hi)).mono fun _ h _ => h
    · exact .of_forall fun _ h => absurd h hi
  have h5 : ∀ᶠ a' in 𝓝 a, ∀ i : Fin N, a'.1.2 (.inl i) < (T a'.1.1).bound :=
    Filter.eventually_all.2 fun i => ContinuousAt.eventually_lt
      (f := fun a' : FamilyCell T x => a'.1.2 (.inl i)) (by fun_prop) hR.continuousAt (h2 i)
  have h6 : ∀ᶠ a' in 𝓝 a, ∀ k : Σ i : Fin N, Fin (d i), |a'.1.2 (.inr k)| <
      if (k.1 : ℕ) < g x then (T a'.1.1).bound else (T a'.1.1).radius := by
    refine Filter.eventually_all.2 fun k => ?_
    have h7 := h3 k
    split_ifs at h7 ⊢
    · exact ContinuousAt.eventually_lt (f := fun a' : FamilyCell T x => |a'.1.2 (.inr k)|)
        (by fun_prop) hR.continuousAt h7
    · exact ContinuousAt.eventually_lt (f := fun a' : FamilyCell T x => |a'.1.2 (.inr k)|)
        (by fun_prop) hε.continuousAt h7
  filter_upwards [h4, h5, h6] with a' h7 h8 h9 ha'
  by_contra h10
  refine ha' fun i => ⟨?_, fun k => h9 ⟨i, k⟩⟩
  have h11 := (a'.2 i).1
  split_ifs at h11 ⊢ with hi
  · refine ⟨?_, h8 i⟩
    by_cases hi' : (i : ℕ) < g y
    · exact h7 i hi'
    · exact h11.1.lt_of_ne fun h => h10 ⟨i, not_lt.1 hi', hi, h.symm⟩
  · exact h11

/-- Let a point `a` be glued to an interior point `b` of a cell, and let `i` be a level between
those of the two cells.  The points near `a` whose coordinate `rᵢ` is zero are glued to a cell
through which `a` is glued to `b`, or to the cell of `b`. -/
theorem eventually_exists_familyGlues_of_eq_zero [∀ x y : C, CompactSpace (x ⟶ y)]
    (hT : IsContinuousFamily T) {x y : C} {a : FamilyCell T x} {b : FamilyCell T y}
    (h : FamilyGlues T a b) (hb : b ∉ familyBoundary T y) {i : Fin N} (hi : g y ≤ i)
    (hi' : i < g x) : ∀ᶠ a' in 𝓝 a, a'.1.2 (.inl i) = 0 → ∃ (z : C) (c c' : FamilyCell T z),
      FamilyGlues T a c ∧ ((⟨z, c⟩ : Σ x, FamilyCell T x) = ⟨y, b⟩ ∨ FamilyGlues T c b) ∧
        FamilyGlues T a' c' := by
  by_cases h0 : a.1.2 (.inl i) = 0
  · obtain ⟨z, c, hz, h1, h2⟩ : ∃ (z : C) (c : FamilyCell T z), g z = i ∧ FamilyGlues T a c ∧
        ((⟨z, c⟩ : Σ x, FamilyCell T x) = ⟨y, b⟩ ∨ FamilyGlues T c b) := by
      rcases hi.eq_or_lt with hi | hi
      · exact ⟨y, b, hi, h, Or.inl rfl⟩
      · obtain ⟨⟨t, a⟩, ha⟩ := a
        obtain ⟨⟨t', b⟩, hb'⟩ := b
        obtain ⟨e, h⟩ := h
        obtain rfl : t' = t := e
        obtain ⟨z, c, hz, h1, h2⟩ := exists_glues_glues h hi hi' h0
        exact ⟨z, ⟨(t', c.1), c.2⟩, hz, ⟨rfl, h1⟩, Or.inr ⟨rfl, h2⟩⟩
    have hb' : ∀ k : Σ i : Fin N, Fin (d i), g y ≤ k.1 → |b.1.2 (.inr k)| < (T b.1.1).radius := by
      intro k hk
      have h3 := (not_not.1 hb k.1).2 k.2
      rwa [if_neg (not_lt.2 hk)] at h3
    have h3 : ∀ k : Σ i : Fin N, Fin (d i), g z ≤ k.1 → |c.1.2 (.inr k)| < (T c.1.1).radius := by
      rcases h2 with h2 | h2
      · cases h2
        exact hb'
      · obtain ⟨ht, hyz, f, hf⟩ := familyGlues_iff.1 h2
        intro k hk
        rw [hf (.inr k), if_neg fun h => absurd h.2 (not_lt.2 hk), ← ht]
        exact hb' k (hyz.le.trans hk)
    filter_upwards [hT.eventually_exists_familyGlues h1 hz h3] with a' h4 h5
    obtain ⟨c', hc'⟩ := h4 h5
    exact ⟨z, c, c', h1, h2, hc'⟩
  · have hc : Continuous fun a' : FamilyCell T x => a'.1.2 (.inl i) := by fun_prop
    exact (hc.continuousAt.eventually_ne h0).mono fun a' h1 h2 => absurd h2 h1

/-- **The cells of a continuous family are glued to a compact Hausdorff space.** -/
theorem isGluing [CompactSpace Λ] [T2Space Λ] [∀ x y : C, CompactSpace (x ⟶ y)]
    (hT : IsContinuousFamily T) : IsGluing g (familyBoundary T) (FamilyGlues T) where
  lt _ _ _ _ h := (familyGlues_iff.1 h).2.1
  mem _ _ _ _ h := fun hi => FlowFraming.Thickening.not_glues_of_mem_interior hi h.2
  trans _ _ _ _ _ _ h h' := h.trans h'
  eq_or _ _ _ _ _ _ h h' := h.eq_or h'
  isClosed_rel x y := hT.isClosed_familyGlues x y
  isClosed_boundary x := (hT.cofibred_familyBoundary x).isClosed
  eventually x y a b h hb := by
    have h1 : ∀ᶠ a' in 𝓝 a, ∀ i : Fin N, g y ≤ i → i < g x → a'.1.2 (.inl i) = 0 →
        ∃ (z : C) (c c' : FamilyCell T z), FamilyGlues T a c ∧
          ((⟨z, c⟩ : Σ x, FamilyCell T x) = ⟨y, b⟩ ∨ FamilyGlues T c b) ∧ FamilyGlues T a' c' := by
      refine Filter.eventually_all.2 fun i => ?_
      by_cases hi : g y ≤ i ∧ i < g x
      · exact (hT.eventually_exists_familyGlues_of_eq_zero h hb hi.1 hi.2).mono fun _ h _ _ => h
      · exact .of_forall fun _ h h' => absurd ⟨h, h'⟩ hi
    filter_upwards [h1, hT.eventually_exists_eq_zero h hb] with a' h2 h3 h4
    obtain ⟨i, hi, hi', h5⟩ := h3 h4
    exact h2 i hi hi' h5

end IsContinuousFamily

end StatementNotions.KhovanovFlow
