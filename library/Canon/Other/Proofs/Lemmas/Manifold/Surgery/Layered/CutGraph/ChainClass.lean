import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.NearTriangles

/-!
# Classes along chains of curves

A class exact in the curves kept passes along a chain of near curves off them, moving in the part
of each curve and bridging to that of the next. Chains which differ by triangles have the same
classes, so a loop, whose chain is filled by triangles, moves in the part of one curve only.

## Main definitions

* `CutVertex.IsBridgeChain`: the classes along a list of curves.

## Main results

* `CutVertex.isThin_of_forall_insert`
-/

noncomputable section

open Set Function CategoryTheory
open scoped Manifold ContDiff

namespace Canon.CutVertex

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {n : ℕ} {x y : CutVertex n F} {K : Set (Set F)}

/-- The classes which move in the parts of the curves of a list one after another, with bridges
between them. -/
inductive IsBridgeChain (K : Set (Set F)) :
    List (NonseparatingCurve (⋃₀ K)ᶜ) → ∀ {x y : CutVertex n F}, (x ⟶ y) → Prop
  /-- A class in the part of one curve. -/
  | single {a : NonseparatingCurve (⋃₀ K)ᶜ} {x y : CutVertex n F} {f : x ⟶ y} :
      IsExactIn (insert a.1.range K) f → IsBridgeChain K [a] f
  /-- A bridge in front. -/
  | cons {a b : NonseparatingCurve (⋃₀ K)ᶜ} {l : List (NonseparatingCurve (⋃₀ K)ᶜ)}
      {x y z : CutVertex n F} {f : x ⟶ y} {g : y ⟶ z} :
      IsBridge K a.1.range b.1.range f → IsBridgeChain K (b :: l) g →
        IsBridgeChain K (a :: b :: l) (f ≫ g)

namespace IsBridgeChain

variable {a : NonseparatingCurve (⋃₀ K)ᶜ} {l : List (NonseparatingCurve (⋃₀ K)ᶜ)} {f : x ⟶ y}

/-- A chain starts at a system with its first curve. -/
theorem subset_ranges (h : IsBridgeChain K (a :: l) f) : insert a.1.range K ⊆ x.ranges := by
  cases h with
  | single h => exact h.subset_ranges.1
  | cons h _ => exact h.subset_ranges.1

/-- A class keeping the first curve may be put in front. -/
theorem comp_left {w : CutVertex n F} {α : w ⟶ x} (hα : IsExactIn (insert a.1.range K) α)
    (h : IsBridgeChain K (a :: l) f) : IsBridgeChain K (a :: l) (α ≫ f) := by
  cases h with
  | single h => exact .single (hα.comp h)
  | cons h h' => rw [← Category.assoc]; exact .cons (h.comp_left hα) h'

end IsBridgeChain

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- Bridged curves are near. -/
theorem IsBridge.isNear {a b : NonseparatingCurve (⋃₀ K)ᶜ} {f : x ⟶ y}
    (h : IsBridge K a.1.range b.1.range f) : a.IsNear b := by
  obtain ⟨u, v, α, s, β, -, hs, -, -⟩ := h
  cases hs with
  | common _ ha hb =>
    obtain ⟨j, hj⟩ := ha
    obtain ⟨k, hk⟩ := hb
    rcases eq_or_ne j k with rfl | hjk
    · exact .inl (hj.symm.trans hk)
    · exact .of_disjoint (by rw [← hj, ← hk]; exact u.isCutSystem.1 hjk)
  | step h _ _ ha hb _ =>
    rcases h with h | h
    · exact .of_disjoint (by rw [← ha, ← hb]; exact h.1)
    · exact .inr ⟨h.1.1.of_range_eq ha.symm hb.symm, by rw [← ha, ← hb, h.1.2]⟩

/-- Chains are made of near curves. -/
theorem IsBridgeChain.isChain {l : List (NonseparatingCurve (⋃₀ K)ᶜ)} {f : x ⟶ y}
    (h : IsBridgeChain K l f) : l.IsChain NonseparatingCurve.IsNear := by
  induction h with
  | single _ => exact List.isChain_singleton _
  | cons h _ ih => exact List.IsChain.cons_cons h.isNear ih

/-- A curve of a system off the curves kept does not separate the rest. -/
theorem exists_nonseparatingCurve (hx : K ⊆ x.ranges) {j : Fin n} (hj : (x.curve j).range ∉ K) :
    ∃ a : NonseparatingCurve (⋃₀ K)ᶜ, a.1 = x.curve j := by
  refine ⟨⟨x.curve j, fun p hp ⟨S, hS, hpS⟩ => ?_, ?_⟩, rfl⟩
  · obtain ⟨k, rfl⟩ := hx hS
    exact disjoint_left.1 (x.isCutSystem.1 (i := j) (j := k) fun e => hj (by rw [e]; exact hS))
      hp hpS
  · have h := isPreconnected_compl_sUnion (x := x) (K := insert (x.curve j).range K)
      (insert_subset ⟨j, rfl⟩ hx)
    rwa [sUnion_insert, compl_union, inter_comm, ← Set.sdiff_eq] at h

variable (o : ManifoldOrientation (𝓡 2) F) (hthin : ∀ c ∉ K, IsThin n (insert c K))

include o hthin

/-- A triangle or a repetition changes no class along a chain. -/
private theorem isBridgeChain_iff_of_move {x₀ : CutVertex n F} (hx₀ : K ⊆ x₀.ranges) :
    ∀ (s : List (NonseparatingCurve (⋃₀ K)ᶜ)) {p q : List (NonseparatingCurve (⋃₀ K)ᶜ)},
      (∃ v, (∃ a, p = s ++ a :: a :: v ∧ q = s ++ a :: v) ∨
        ∃ a b c, a.IsNear b ∧ b.IsNear c ∧ a.IsNear c ∧
          p = s ++ a :: b :: c :: v ∧ q = s ++ a :: c :: v) →
      ∀ {x y : CutVertex n F} (f : x ⟶ y), IsBridgeChain K p f ↔ IsBridgeChain K q f := by
  intro s
  induction s with
  | nil =>
    rintro p q ⟨v, ⟨a, rfl, rfl⟩ | ⟨a, b, c, hab, hbc, hac, rfl, rfl⟩⟩ x y f
    · constructor
      · intro h
        cases h with | cons h h' => exact h'.comp_left h.isExactIn
      · intro h
        obtain ⟨ha, hK⟩ := insert_subset_iff.1 h.subset_ranges
        simpa using IsBridgeChain.cons (IsBridge.one hK ha ha) h
    · constructor
      · intro h
        cases h with
        | @cons _ _ _ _ y' _ s₁ g h₁ h' =>
          cases h' with
          | @cons _ _ _ _ z' _ s₂ g' h₂ h'' =>
            obtain ⟨t, ht⟩ := exists_isBridge o hx₀ hac h₁.subset_ranges.1 h''.subset_ranges
            rw [← Category.assoc,
              bridgesCompose_of_isNear o hx₀ hthin hab hbc hac s₁ s₂ t h₁ h₂ ht]
            exact .cons ht h''
      · intro h
        cases h with
        | @cons _ _ _ _ z' _ t g ht h' =>
          obtain ⟨w, hw⟩ := exists_ranges_insert o hx₀ b
          obtain ⟨s₁, h₁⟩ := exists_isBridge o hx₀ hab ht.subset_ranges.1 hw
          obtain ⟨s₂, h₂⟩ := exists_isBridge o hx₀ hbc hw h'.subset_ranges
          rw [← bridgesCompose_of_isNear o hx₀ hthin hab hbc hac s₁ s₂ t h₁ h₂ ht, Category.assoc]
          exact .cons h₁ (.cons h₂ h')
  | cons d s ih =>
    intro p q hpq x y f
    -- the lists go on with the same curve
    obtain ⟨e, p', q', hp', hq', hih⟩ : ∃ e p' q', p = d :: e :: p' ∧ q = d :: e :: q' ∧
        ∀ {x y : CutVertex n F} (f : x ⟶ y),
          IsBridgeChain K (e :: p') f ↔ IsBridgeChain K (e :: q') f := by
      cases s with
      | nil =>
        rcases hpq with ⟨v, ⟨a, rfl, rfl⟩ | ⟨a, b, c, h₁, h₂, h₃, rfl, rfl⟩⟩
        · exact ⟨a, a :: v, v, rfl, rfl, ih ⟨v, .inl ⟨a, rfl, rfl⟩⟩⟩
        · exact ⟨a, b :: c :: v, c :: v, rfl, rfl,
            ih ⟨v, .inr ⟨a, b, c, h₁, h₂, h₃, rfl, rfl⟩⟩⟩
      | cons e s =>
        rcases hpq with ⟨v, ⟨a, rfl, rfl⟩ | ⟨a, b, c, h₁, h₂, h₃, rfl, rfl⟩⟩
        · exact ⟨e, s ++ a :: a :: v, s ++ a :: v, rfl, rfl, ih ⟨v, .inl ⟨a, rfl, rfl⟩⟩⟩
        · exact ⟨e, s ++ a :: b :: c :: v, s ++ a :: c :: v, rfl, rfl,
            ih ⟨v, .inr ⟨a, b, c, h₁, h₂, h₃, rfl, rfl⟩⟩⟩
    subst hp' hq'
    constructor <;> intro h <;> cases h with
      | cons h h' => first | exact .cons h ((hih _).1 h') | exact .cons h ((hih _).2 h')

/-- Chains which differ by triangles have the same classes. -/
private theorem isBridgeChain_iff {x₀ : CutVertex n F} (hx₀ : K ⊆ x₀.ranges)
    {p q : List (NonseparatingCurve (⋃₀ K)ᶜ)}
    (h : IsTriangleHomotopic NonseparatingCurve.IsNear p q) :
    ∀ {x y : CutVertex n F} (f : x ⟶ y), IsBridgeChain K p f ↔ IsBridgeChain K q f := by
  induction h with
  | rel p q h =>
    obtain ⟨s, v, h⟩ := h
    exact fun f => isBridgeChain_iff_of_move o hthin hx₀ s ⟨v, h⟩ f
  | refl => exact fun f => Iff.rfl
  | symm _ _ _ ih => exact fun f => (ih f).symm
  | trans _ _ _ _ _ ih ih' => exact fun f => (ih f).trans (ih' f)

omit o hthin in
/-- A class exact in the curves kept passes along a chain of curves off them, if these do not
fill a system. -/
private theorem exists_isBridgeChain (hlt : K.ncard < n) {f : x ⟶ y} (hf : IsExactIn K f) :
    ∀ (a b : NonseparatingCurve (⋃₀ K)ᶜ), a.1.range ∈ x.ranges → b.1.range ∈ y.ranges →
      ∀ (l : List (NonseparatingCurve (⋃₀ K)ᶜ)) {z : CutVertex n F} (g : y ⟶ z),
        IsBridgeChain K (b :: l) g →
        ∃ l', IsBridgeChain K (a :: l') (f ≫ g) ∧
          (a :: l').getLast (by simp) = (b :: l).getLast (by simp) := by
  induction hf with
  | one x hx =>
    intro a b ha hb l z g hg
    exact ⟨b :: l, .cons (.one hx ha hb) hg, by simp⟩
  | @renumber x y h hx hy =>
    intro a b ha hb l z g hg
    have ha' : a.1.range ∈ y.ranges := by
      obtain ⟨σ, hσ⟩ := h
      obtain ⟨j, hj⟩ := ha
      exact ⟨σ j, (hσ j).symm.trans hj⟩
    refine ⟨b :: l, ?_, by simp⟩
    have h' := IsBridgeChain.cons ((IsBridge.one hy ha' hb).comp_left
      (IsExactIn.renumber h (insert_subset ha hx) (insert_subset ha' hy))) hg
    simpa using h'
  | @stepAt x y i h hx hy =>
    intro a b ha hb l z g hg
    by_cases hw : ∃ j, j ≠ i ∧ (x.curve j).range ∉ K
    · obtain ⟨j, hji, hj⟩ := hw
      obtain ⟨w, hwj⟩ := exists_nonseparatingCurve hx hj
      have hwx : w.1.range ∈ x.ranges := ⟨j, by rw [hwj]⟩
      have hwy : w.1.range ∈ y.ranges := ⟨j, by rw [hwj, h.range_eq_of_ne hji]⟩
      refine ⟨w :: b :: l, ?_, by simp⟩
      have h' := IsBridgeChain.cons (IsBridge.one hx ha hwx) (IsBridgeChain.cons
        ((IsBridge.one hy hwy hb).comp_left
          (IsExactIn.stepAt h (insert_subset hwx hx) (insert_subset hwy hy))) hg)
      simpa using h'
    · push Not at hw
      -- every rest is made of the curves kept
      obtain ⟨j, hj⟩ := ha
      obtain ⟨k, hk⟩ := hb
      replace hj : (x.curve j).range = a.1.range := hj
      replace hk : (y.curve k).range = b.1.range := hk
      obtain rfl : j = i := by_contra fun hne =>
        range_notMem_of_subset a.2.1 (hj ▸ hw j hne)
      obtain rfl : k = j := by_contra fun hne =>
        range_notMem_of_subset b.2.1 (hk ▸ h.range_eq_of_ne hne ▸ hw k hne)
      refine ⟨b :: l, .cons (.of_isPassage (.step h hx hy hj hk fun hd hpre => ?_)) hg, by simp⟩
      refine x.maximal b.1 (fun m => ?_) (?_ : IsPreconnected _)
      · rcases eq_or_ne m k with rfl | hm
        · rw [hj]; exact hd
        · rw [h.range_eq_of_ne hm, ← hk]; exact y.isCutSystem.1 hm
      · refine (congrArg IsPreconnected ?_).mpr hpre
        ext p
        simp only [mem_sdiff, mem_compl_iff, mem_iUnion, not_exists, mem_sUnion, not_and]
        refine ⟨fun hp => ⟨⟨fun S hS hpS => ?_, hj ▸ hp.1 k⟩, hp.2⟩,
          fun hp => ⟨fun m hm => ?_, hp.2⟩⟩
        · obtain ⟨m, rfl⟩ := hx hS
          exact hp.1 m hpS
        · rcases eq_or_ne m k with rfl | hmk
          exacts [hp.1.2 (hj ▸ hm), hp.1.1 _ (hw m hmk) hm]
  | @comp x y w f g hf hg ih₁ ih₂ =>
    intro a b ha hb l z t ht
    -- a curve off those kept at the middle
    obtain ⟨j, hj⟩ : ∃ j, (y.curve j).range ∉ K := by
      by_contra! hall
      have hsub : y.ranges ⊆ K := range_subset_iff.2 hall
      have hfin : K.Finite := (finite_range _).subset hg.subset_ranges.1
      have := ncard_le_ncard hsub hfin
      rw [ncard_ranges] at this
      omega
    obtain ⟨c, hc⟩ := exists_nonseparatingCurve hg.subset_ranges.1 hj
    have hcy : c.1.range ∈ y.ranges := ⟨j, by rw [hc]⟩
    obtain ⟨l₂, h₂, hl₂⟩ := ih₂ c b hcy hb l t ht
    obtain ⟨l₁, h₁, hl₁⟩ := ih₁ a c ha hcy l₂ (g ≫ t) h₂
    exact ⟨l₁, by rwa [Category.assoc], hl₁.trans hl₂⟩

/-- Classes exact in curves are determined by their ends, if those exact in one more curve are. -/
theorem isThin_of_forall_insert : IsThin n K := by
  intro x y f g hf hg
  obtain ⟨hx, hy⟩ := hf.subset_ranges
  by_cases hfull : ∀ j, (x.curve j).range ∈ K
  · -- systems with these curves only differ by numbering
    have key : ∀ {u v : CutVertex n F} (h : u ⟶ v), IsExactIn K h → u.ranges ⊆ K →
        v.ranges ⊆ K ∧ ∃ hs : u.IsRenumbering v, h = ofStep hs.isStep := by
      intro u v h hh
      induction hh with
      | one w _ => exact fun hu => ⟨hu, ⟨Equiv.refl _, fun _ => rfl⟩, (ofStep_self _).symm⟩
      | @renumber u v h _ _ =>
        refine fun hu => ⟨?_, h, rfl⟩
        obtain ⟨σ, hσ⟩ := h
        rintro _ ⟨j, rfl⟩
        exact hu ⟨σ.symm j, show (u.curve (σ.symm j)).range = _ by rw [hσ, σ.apply_symm_apply]⟩
      | @stepAt u v i h _ hv => exact fun hu => (h.range_notMem hv (hu ⟨i, rfl⟩)).elim
      | @comp u v w h₁ h₂ _ _ ih₁ ih₂ =>
        intro hu
        obtain ⟨hv, r₁, rfl⟩ := ih₁ hu
        obtain ⟨hw, r₂, rfl⟩ := ih₂ hv
        have r₃ : u.IsRenumbering w := by
          obtain ⟨σ, hσ⟩ := r₁
          obtain ⟨τ, hτ⟩ := r₂
          exact ⟨σ.trans τ, fun j => (hσ j).trans (hτ (σ j))⟩
        exact ⟨hw, r₃, ofStep_comp_neutral (.inl r₁.isIsotopyStep) (.inl r₂.isIsotopyStep)
          (.inl r₃.isIsotopyStep)⟩
    have hxK : x.ranges ⊆ K := range_subset_iff.2 hfull
    obtain ⟨-, rf, rfl⟩ := key f hf hxK
    obtain ⟨-, rg, rfl⟩ := key g hg hxK
    rfl
  push Not at hfull
  obtain ⟨j, hj⟩ := hfull
  obtain ⟨a, haj⟩ := exists_nonseparatingCurve hx hj
  have hax : a.1.range ∈ x.ranges := ⟨j, by rw [haj]⟩
  have hlt : K.ncard < n := by
    rw [← x.ncard_ranges]
    exact ncard_lt_ncard ⟨hx, fun h => hj (h ⟨j, rfl⟩)⟩ (finite_range _)
  obtain ⟨l, hl, hlast⟩ := exists_isBridgeChain hlt (hf.comp hg.inv) a a hax hax [] (𝟙 x)
    (.single (.one x (insert_subset hax hx)))
  have hloop := (isBridgeChain_iff o hthin hx
    (NonseparatingCurve.isTriangleHomotopic_isNear o (isOpen_compl_sUnion hx)
      (isPreconnected_compl_sUnion hx) a l hl.isChain hlast) _).1 hl
  cases hloop with
  | single hex =>
    have := hthin a.1.range (range_notMem_of_subset a.2.1) _ _ hex
      (.one x (insert_subset hax hx))
    rw [Category.comp_id] at this
    calc f = (f ≫ Groupoid.inv g) ≫ g := by simp
      _ = g := by rw [this, Category.id_comp]

end Canon.CutVertex
