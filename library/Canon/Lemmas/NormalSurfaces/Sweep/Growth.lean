/-
The growth of a two-dimensional skeleton along a height.
-/
import Canon.Lemmas.NormalSurfaces.Sweep.ExactGraph
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation

/-!
# Growing a skeleton by expansions and triangles

Add the vertices of a family of faces in the order of a height in which each vertex but the first
has a connected, nonempty set of lower neighbours.  A vertex comes with one edge to a lower
neighbour, the other edges down from it with a triangle each, and the remaining triangles come
last.  So every stage arises from a point by expansions and triangles, and every cochain on its
edges that sums to zero round each of its triangles is a coboundary.

## Main results

* `NormalSurfaces.isExact_of_reflTransGen`: exactness passes to every stage.
* `NormalSurfaces.exists_growth`: the stages reach the faces of at most three vertices on every
  lower set.
-/

namespace NormalSurfaces

variable {V : Type*} [DecidableEq V]

/-- One stage is followed by the next: a new vertex comes with an edge to an old one, a new edge
with a triangle on two old ones, or a triangle is filled in on three old edges.  The first edge at
a new vertex goes to a preferred old neighbour when there is one, and a vertex only comes when the
stage has all edges between its vertices. -/
inductive GrowthStep (F : Set (Finset V)) (P : V → V → Prop) :
    Finset (Finset V) → Finset (Finset V) → Prop
  /-- A new vertex with one edge. -/
  | vertex {K : Finset (Finset V)} (w u : V) (hwu : w ≠ u) (hu : {u} ∈ K) (hw : {w} ∉ K)
      (hF : {w, u} ∈ F) (hpref : ∀ x, {x} ∈ K → {w, x} ∈ F → P w x → P w u)
      (hfull : ∀ x y, x ≠ y → {x} ∈ K → {y} ∈ K → {x, y} ∈ F → {x, y} ∈ K) :
      GrowthStep F P K (K ∪ {{w}, {w, u}})
  /-- A new edge with one triangle. -/
  | edge {K : Finset (Finset V)} (w u u' : V) (hwu : w ≠ u) (hwu' : w ≠ u') (huu' : u ≠ u')
      (h₁ : {w, u} ∈ K) (h₂ : {u, u'} ∈ K) (hnew : {w, u'} ∉ K) (hF : {w, u, u'} ∈ F) :
      GrowthStep F P K (K ∪ {{w, u'}, {w, u, u'}})
  /-- A triangle on old edges. -/
  | triangle {K : Finset (Finset V)} (w u u' : V) (hwu : w ≠ u) (hwu' : w ≠ u') (huu' : u ≠ u')
      (h₁ : {w, u} ∈ K) (h₂ : {u, u'} ∈ K) (h₃ : {w, u'} ∈ K) (hF : {w, u, u'} ∈ F) :
      GrowthStep F P K (K ∪ {{w, u, u'}})

/-- A step keeps the earlier stage. -/
theorem GrowthStep.subset {F : Set (Finset V)} {P : V → V → Prop} {K K' : Finset (Finset V)}
    (h : GrowthStep F P K K') : K ⊆ K' := by
  cases h <;> exact Finset.subset_union_left

/-- With every simplex a stage has its vertices. -/
def HasVertices (K : Finset (Finset V)) : Prop :=
  ∀ s ∈ K, ∀ x ∈ s, {x} ∈ K

/-- A step keeps the vertices of the simplices. -/
theorem GrowthStep.hasVertices {F : Set (Finset V)} {P : V → V → Prop} {K K' : Finset (Finset V)}
    (h : GrowthStep F P K K') (hK : HasVertices K) : HasVertices K' := by
  intro s hs x hx
  have old : ∀ {t}, t ∈ K → x ∈ t → {x} ∈ K' := fun ht hxt => h.subset (hK _ ht x hxt)
  cases h with
  | vertex w u hwu hu hw hF _ _ =>
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hs old ⊢
    rcases hs with hs | rfl | rfl
    · exact old hs hx
    · simp_all
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · simp
      · exact old hu hx
  | edge w u u' hwu hwu' huu' h₁ h₂ hnew hF =>
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hs old ⊢
    rcases hs with hs | rfl | rfl
    · exact old hs hx
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact old h₁ (by simp)
      · exact old h₂ (by simp_all)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [old h₁ (by simp), old h₁ (by simp), old h₂ (by simp)]
  | triangle w u u' hwu hwu' huu' h₁ h₂ h₃ hF =>
    simp only [Finset.mem_union, Finset.mem_singleton] at hs old ⊢
    rcases hs with hs | rfl
    · exact old hs hx
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [old h₁ (by simp), old h₁ (by simp), old h₂ (by simp)]

/-- The graph of the edges of a stage. -/
def stageGraph (K : Finset (Finset V)) : SimpleGraph V where
  Adj a b := a ≠ b ∧ {a, b} ∈ K
  symm := ⟨fun a b h => ⟨h.1.symm, Finset.pair_comm a b ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The triples that span triangles of a stage. -/
def stageTri (K : Finset (Finset V)) (a b c : V) : Prop :=
  {a, b, c} ∈ K

/-- Cocycles on the edges of a stage are coboundaries. -/
abbrev IsExactStage (K : Finset (Finset V)) : Prop :=
  IsExactGraph (stageGraph K) (stageTri K)

/-- A point is exact. -/
theorem isExactStage_singleton (w : V) : IsExactStage ({{w}} : Finset (Finset V)) := by
  refine isExactGraph_of_forall_not_adj fun a b ⟨hab, h⟩ => ?_
  have := congrArg Finset.card (Finset.mem_singleton.1 h)
  rw [Finset.card_pair hab, Finset.card_singleton] at this
  omega

/-- A step keeps exactness. -/
theorem GrowthStep.isExact {F : Set (Finset V)} {P : V → V → Prop} {K K' : Finset (Finset V)}
    (h : GrowthStep F P K K') (hv : HasVertices K) (hK : IsExactStage K) : IsExactStage K' := by
  intro c hc ht
  have hadj : ∀ {a b}, (stageGraph K).Adj a b → (stageGraph K').Adj a b := fun hab =>
    ⟨hab.1, h.subset hab.2⟩
  obtain ⟨p, hp'⟩ := hK c hc fun a b d hm hab hbd had =>
    ht a b d (h.subset hm) (hadj hab) (hadj hbd) (hadj had)
  have hp : ∀ a b, a ≠ b → {a, b} ∈ K → c a b = p a + p b := fun a b hab hm => hp' a b ⟨hab, hm⟩
  have pair_eq : ∀ {a b w u : V}, a ≠ b → ({a, b} : Finset V) = {w, u} →
      (a = w ∧ b = u) ∨ (a = u ∧ b = w) := fun {a b w u} hab he => by
    have ha : a ∈ ({w, u} : Finset V) := he ▸ Finset.mem_insert_self a _
    have hb : b ∈ ({w, u} : Finset V) :=
      he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    grind
  have card3 : ∀ {w u u' : V}, w ≠ u → w ≠ u' → u ≠ u' → ({w, u, u'} : Finset V).card = 3 :=
    fun {w u u'} h₁ h₂ h₃ => by simp [h₁, h₂, h₃]
  cases h with
  | vertex w u hwu hu hw hF _ _ =>
    refine ⟨Function.update p w (c w u + p u), fun a b ⟨hab, hm⟩ => ?_⟩
    have hnw : ∀ {x s}, s ∈ K → x ∈ s → x ≠ w := fun hs hx h => hw (h ▸ hv _ hs _ hx)
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm | hm
    · rw [Function.update_of_ne (hnw hm (by simp)), Function.update_of_ne (hnw hm (by simp))]
      exact hp a b hab hm
    · have := congrArg Finset.card hm
      rw [Finset.card_pair hab, Finset.card_singleton] at this
      omega
    · have h2 : c w u + p u + p u = c w u := by
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := pair_eq hab hm
      · rw [Function.update_self, Function.update_of_ne hwu.symm]
        exact h2.symm
      · rw [Function.update_self, Function.update_of_ne hwu.symm, hc, add_comm]
        exact h2.symm
  | edge w u u' hwu hwu' huu' h₁ h₂ hnew hF =>
    refine ⟨p, fun a b ⟨hab, hm⟩ => ?_⟩
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
    have hnewc : c w u' = p w + p u' := by
      have hsum := ht w u u' (by simp [stageTri]) ⟨hwu, Finset.mem_union_left _ h₁⟩
        ⟨huu', Finset.mem_union_left _ h₂⟩ ⟨hwu', by simp⟩
      rw [CharTwo.add_eq_zero] at hsum
      rw [← hsum, hp w u hwu h₁, hp u u' huu' h₂]
      rw [add_assoc, ← add_assoc (p u), CharTwo.add_self_eq_zero, zero_add]
    rcases hm with hm | hm | hm
    · exact hp a b hab hm
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := pair_eq hab hm
      · exact hnewc
      · rw [hc, hnewc, add_comm]
    · have := congrArg Finset.card hm
      rw [Finset.card_pair hab, card3 hwu hwu' huu'] at this
      omega
  | triangle w u u' hwu hwu' huu' h₁ h₂ h₃ hF =>
    refine ⟨p, fun a b ⟨hab, hm⟩ => ?_⟩
    simp only [Finset.mem_union, Finset.mem_singleton] at hm
    rcases hm with hm | hm
    · exact hp a b hab hm
    · have := congrArg Finset.card hm
      rw [Finset.card_pair hab, card3 hwu hwu' huu'] at this
      omega

/-- Every stage reached from a point is exact. -/
theorem isExact_of_reflTransGen {F : Set (Finset V)} {P : V → V → Prop} {w : V}
    {K : Finset (Finset V)}
    (h : Relation.ReflTransGen (GrowthStep F P) {{w}} K) : HasVertices K ∧ IsExactStage K := by
  induction h with
  | refl => exact ⟨fun s hs x hx => by simp_all, isExactStage_singleton w⟩
  | tail _ hstep ih => exact ⟨hstep.hasVertices ih.1, hstep.isExact ih.1 ih.2⟩

variable {α : Type*} [LinearOrder α] {F : Set (Finset V)} {height : V → α}

/-- The faces of a family with at most three vertices, all of them among `D`. -/
noncomputable def lowerStage (hF : F.Finite) (D : Finset V) : Finset (Finset V) :=
  hF.toFinset.filter fun s => s.card ≤ 3 ∧ s ⊆ D

/-- Membership in a lower stage. -/
theorem mem_lowerStage {hF : F.Finite} {D : Finset V} {s : Finset V} :
    s ∈ lowerStage hF D ↔ s ∈ F ∧ s.card ≤ 3 ∧ s ⊆ D := by
  simp [lowerStage]

/-- Two lower neighbours of `w` in one face. -/
def IsLowerStep (F : Set (Finset V)) (height : V → α) (w x y : V) : Prop :=
  height x < height w ∧ height y < height w ∧ ∃ s ∈ F, w ∈ s ∧ x ∈ s ∧ y ∈ s

/-- A face whose vertices are at most `w` is in the stage up to `w`. -/
private theorem mem_lowerStage_of_le {hF : F.Finite} {D : Finset V} {w : V}
    (hdown : ∀ s ∈ F, ∀ t ⊆ s, t.Nonempty → t ∈ F) (hwD : w ∈ D)
    (hlow : ∀ x, {x} ∈ F → height x < height w → x ∈ D) {t : Finset V} (ht : t ∈ F)
    (hc : t.card ≤ 3) (hz : ∀ z ∈ t, z = w ∨ height z < height w) : t ∈ lowerStage hF D :=
  mem_lowerStage.2 ⟨ht, hc, fun z hzt => (hz z hzt).elim (fun h => h ▸ hwD) fun h =>
    hlow z (hdown _ ht _ (Finset.singleton_subset_iff.2 hzt) (Finset.singleton_nonempty _)) h⟩

/-- A stage reached from `K₀` between two given ones. -/
private def IsBetween (F : Set (Finset V)) (P : V → V → Prop) (K₀ K₁ K₂ K : Finset (Finset V)) :
    Prop :=
  Relation.ReflTransGen (GrowthStep F P) K₀ K ∧ K₁ ⊆ K ∧ K ⊆ K₂

/-- From a stage with one edge down from `w` a later one has an edge to any other vertex joined to
the first by lower steps. -/
private theorem exists_between_edge (P : V → V → Prop) {hF : F.Finite} {D : Finset V} {w : V}
    (hdown : ∀ s ∈ F, ∀ t ⊆ s, t.Nonempty → t ∈ F) (hwD : w ∈ D)
    (hlow : ∀ x, {x} ∈ F → height x < height w → x ∈ D) {K₁ : Finset (Finset V)}
    (hK₀₁ : lowerStage hF (D.erase w) ⊆ K₁) {u₀ b : V} (hu₀ : {w, u₀} ∈ K₁)
    (hb : Relation.ReflTransGen (IsLowerStep F height w) u₀ b) :
    ∀ K, IsBetween F P (lowerStage hF (D.erase w)) K₁ (lowerStage hF D) K →
      ∃ K', IsBetween F P (lowerStage hF (D.erase w)) K₁ (lowerStage hF D) K' ∧ K ⊆ K' ∧
        {w, b} ∈ K' := by
  have hne_of_lt : ∀ {x}, height x < height w → w ≠ x := fun h he => by subst he; exact h.ne rfl
  have hnb : ∀ {s x}, s ∈ F → x ∈ s → {x} ∈ F := fun hs hx =>
    hdown _ hs _ (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty _)
  set K₀ := lowerStage hF (D.erase w)
  induction hb with
  | refl => exact fun K hK => ⟨K, hK, subset_rfl, hK.2.1 hu₀⟩
  | @tail x y _ hxy ihx =>
    intro K hK
    obtain ⟨K', hK', hKK', hxK'⟩ := ihx K hK
    obtain ⟨hx, hy, s, hs, hws, hxs, hys⟩ := hxy
    by_cases hyK : ({w, y} : Finset V) ∈ K'
    · exact ⟨K', hK', hKK', hyK⟩
    have hxy' : x ≠ y := fun h => hyK (h ▸ hxK')
    have htF : {w, x, y} ∈ F := hdown _ hs _ (by simp [Finset.insert_subset_iff, *]) (by simp)
    have hxyK : ({x, y} : Finset V) ∈ K₀ := by
      refine mem_lowerStage.2 ⟨hdown _ hs _ (by simp [Finset.insert_subset_iff, *]) (by simp),
        Finset.card_le_two.trans (by omega), ?_⟩
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_erase]
      exact ⟨⟨(hne_of_lt hx).symm, hlow x (hnb hs hxs) hx⟩,
        (hne_of_lt hy).symm, hlow y (hnb hs hys) hy⟩
    refine ⟨K' ∪ {{w, y}, {w, x, y}}, ⟨hK'.1.tail (GrowthStep.edge w x y (hne_of_lt hx)
      (hne_of_lt hy) hxy' hxK' (hK'.2.1 (hK₀₁ hxyK)) hyK htF),
      hK'.2.1.trans Finset.subset_union_left, Finset.union_subset hK'.2.2 ?_⟩,
      hKK'.trans Finset.subset_union_left, by simp⟩
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨mem_lowerStage_of_le hdown hwD hlow
        (hdown _ hs _ (Finset.insert_subset hws (Finset.singleton_subset_iff.2 hys))
          (Finset.insert_nonempty _ _)) (Finset.card_le_two.trans (by omega)) (by simp [hy]),
      mem_lowerStage_of_le hdown hwD hlow htF Finset.card_le_three (by simp [hx, hy])⟩

/-- With all edges down from `w` a stage is followed by the one up to `w`. -/
private theorem exists_between_fill (P : V → V → Prop) {hF : F.Finite} {D : Finset V} {w : V}
    (hdown : ∀ s ∈ F, ∀ t ⊆ s, t.Nonempty → t ∈ F) (hlt : ∀ x ∈ D, x ≠ w → height x < height w)
    {K₁ K : Finset (Finset V)} (hK₀₁ : lowerStage hF (D.erase w) ⊆ K₁) (hw₁ : {w} ∈ K₁)
    (hK : IsBetween F P (lowerStage hF (D.erase w)) K₁ (lowerStage hF D) K)
    (hKall : ∀ b ∈ D, height b < height w → {w, b} ∈ F → {w, b} ∈ K) :
    ∃ K', IsBetween F P (lowerStage hF (D.erase w)) K₁ (lowerStage hF D) K' ∧
      lowerStage hF D ⊆ K' := by
  set K₂ := lowerStage hF D
  let Reach := IsBetween F P (lowerStage hF (D.erase w)) K₁ K₂
  -- every edge is in, and so is every simplex but some triangles at `w`
  have hin : ∀ s ∈ K₂, w ∉ s → s ∈ K := fun s hs hws => hK.2.1 (hK₀₁
    (mem_lowerStage.2 ⟨(mem_lowerStage.1 hs).1, (mem_lowerStage.1 hs).2.1,
      fun x hx => Finset.mem_erase.2 ⟨fun h => hws (h ▸ hx), (mem_lowerStage.1 hs).2.2 hx⟩⟩))
  have hedges : ∀ s ∈ K₂, s.card ≤ 2 → s ∈ K := by
    intro s hs hc
    by_cases hws : w ∈ s
    swap
    · exact hin s hs hws
    obtain ⟨hsF, -, hsD⟩ := mem_lowerStage.1 hs
    have hcard : (s.erase w).card ≤ 1 := by rw [Finset.card_erase_of_mem hws]; omega
    rcases (s.erase w).eq_empty_or_nonempty with h | ⟨b, hb⟩
    · have : s = {w} := by rw [← Finset.insert_erase hws, h]; rfl
      exact this ▸ hK.2.1 hw₁
    · have hsb : s = {w, b} := by
        rw [← Finset.insert_erase hws, Finset.eq_singleton_iff_unique_mem.2
          ⟨hb, fun y hy => Finset.card_le_one.1 hcard y hy b hb⟩]
      exact hsb ▸ hKall b (hsD (Finset.mem_of_mem_erase hb))
        (hlt b (hsD (Finset.mem_of_mem_erase hb)) (Finset.mem_erase.1 hb).1) (hsb ▸ hsF)
  have hfill : ∀ A ⊆ K₂, ∃ K', Reach K' ∧ K ⊆ K' ∧ A ⊆ K' := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact fun _ => ⟨K, hK, subset_rfl, Finset.empty_subset K⟩
    | @insert s A _ ihA =>
      intro hA
      obtain ⟨hsK₂, hAK₂⟩ := Finset.insert_subset_iff.1 hA
      obtain ⟨K', hK', hKK', hAK'⟩ := ihA hAK₂
      by_cases hs2 : s.card ≤ 2
      · exact ⟨K', hK', hKK', Finset.insert_subset (hKK' (hedges s hsK₂ hs2)) hAK'⟩
      obtain ⟨hsF, hs3, hsD⟩ := mem_lowerStage.1 hsK₂
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :=
        Finset.card_eq_three.1 (show s.card = 3 by omega)
      have hsub2 : ∀ x y, x ∈ ({a, b, c} : Finset V) → y ∈ ({a, b, c} : Finset V) →
          ({x, y} : Finset V) ∈ K' := fun x y hx hy => by
        have hxy : ({x, y} : Finset V) ⊆ {a, b, c} :=
          Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy)
        exact hKK' (hedges _ (mem_lowerStage.2 ⟨hdown _ hsF _ hxy (Finset.insert_nonempty _ _),
          Finset.card_le_two.trans (by omega), hxy.trans hsD⟩) Finset.card_le_two)
      refine ⟨K' ∪ {{a, b, c}}, ⟨hK'.1.tail (GrowthStep.triangle a b c hab hac hbc
        (hsub2 a b (by simp) (by simp)) (hsub2 b c (by simp) (by simp))
        (hsub2 a c (by simp) (by simp)) hsF), hK'.2.1.trans Finset.subset_union_left,
        Finset.union_subset hK'.2.2 (Finset.singleton_subset_iff.2 hsK₂)⟩,
        hKK'.trans Finset.subset_union_left, Finset.insert_subset (by simp)
          (hAK'.trans Finset.subset_union_left)⟩
  obtain ⟨K', hK', -, hall⟩ := hfill K₂ subset_rfl
  exact ⟨K', hK', hall⟩

/-- The stages reach every nonempty lower set of vertices on which each vertex but the first has
lower neighbours and these are connected. -/
theorem exists_growth (P : V → V → Prop) (hF : F.Finite)
    (hdown : (∀ s ∈ F, s.Nonempty) ∧ ∀ s ∈ F, ∀ t ⊆ s, t.Nonempty → t ∈ F) (D : Finset V)
        (hne : D.Nonempty)
    (hvert : ∀ w ∈ D, {w} ∈ F) (hinj : Set.InjOn height (D : Set V))
    (hlow : ∀ w ∈ D, ∀ x, {x} ∈ F → height x < height w → x ∈ D)
    (hexists : ∀ w ∈ D, (∃ x ∈ D, height x < height w) →
      ∃ s ∈ F, w ∈ s ∧ ∃ x ∈ s, height x < height w)
    (hconn : ∀ w ∈ D, ∀ (a b : V) (sa sb : Finset V), sa ∈ F → w ∈ sa → a ∈ sa →
      height a < height w → sb ∈ F → w ∈ sb → b ∈ sb → height b < height w →
        Relation.ReflTransGen (IsLowerStep F height w) a b) :
    ∃ w₀ ∈ D, (∀ x ∈ D, height w₀ ≤ height x) ∧
      Relation.ReflTransGen (GrowthStep F P) {{w₀}} (lowerStage hF D) := by
  induction D using Finset.strongInduction with
  | H D ih =>
  obtain ⟨w, hwD, hmax⟩ := D.exists_max_image height hne
  have hlt : ∀ x ∈ D, x ≠ w → height x < height w := fun x hx hxw =>
    (hmax x hx).lt_of_ne fun h => hxw (hinj hx hwD h)
  rcases (D.erase w).eq_empty_or_nonempty with he | hne'
  · have hD : D = {w} := Finset.eq_singleton_iff_unique_mem.2 ⟨hwD, fun x hx => by
      by_contra hxw
      exact Finset.eq_empty_iff_forall_notMem.1 he x (Finset.mem_erase.2 ⟨hxw, hx⟩)⟩
    refine ⟨w, hwD, fun x hx => ?_, ?_⟩
    · rw [hD, Finset.mem_singleton] at hx
      rw [hx]
    · have : lowerStage hF D = {{w}} := by
        ext s
        rw [mem_lowerStage, hD, Finset.mem_singleton]
        refine ⟨fun ⟨hs, _, hsub⟩ => ?_, fun h => by subst h; simp [hvert w hwD]⟩
        exact (Finset.subset_singleton_iff.1 hsub).resolve_left (hdown.1 s hs).ne_empty
      rw [this]
  have hsub : D.erase w ⊆ D := Finset.erase_subset w D
  obtain ⟨w₀, hw₀, hmin, hreach⟩ := ih _ (Finset.erase_ssubset hwD) hne'
    (fun x hx => hvert x (hsub hx)) (hinj.mono (Finset.coe_subset.2 hsub))
    (fun x hx y hy hyx => Finset.mem_erase.2 ⟨fun h => (hyx.trans (hlt x (hsub hx)
      (Finset.mem_erase.1 hx).1)).ne (by rw [h]), hlow x (hsub hx) y hy hyx⟩)
    (fun x hx ⟨y, hy, hyx⟩ => hexists x (hsub hx) ⟨y, hsub hy, hyx⟩)
    fun x hx => hconn x (hsub hx)
  refine ⟨w₀, hsub hw₀, fun x hx => ?_, hreach.trans ?_⟩
  · by_cases hxw : x = w
    · subst hxw; exact hmax w₀ (hsub hw₀)
    · exact hmin x (Finset.mem_erase.2 ⟨hxw, hx⟩)
  -- the simplices below `w` that are still to come
  set K₀ := lowerStage hF (D.erase w)
  set K₂ := lowerStage hF D
  have hK₀₂ : K₀ ⊆ K₂ := fun s hs =>
    mem_lowerStage.2 ⟨(mem_lowerStage.1 hs).1, (mem_lowerStage.1 hs).2.1,
      (mem_lowerStage.1 hs).2.2.trans hsub⟩
  have hnb : ∀ {s x}, s ∈ F → x ∈ s → {x} ∈ F := fun hs hx =>
    hdown.2 _ hs _ (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty _)
  have hK₂mem : ∀ {t : Finset V}, t ∈ F → t.card ≤ 3 → (∀ z ∈ t, z = w ∨ height z < height w) →
      t ∈ K₂ := mem_lowerStage_of_le hdown.2 hwD (hlow w hwD)
  obtain ⟨x₀, hx₀, hx₀w⟩ : ∃ x ∈ D, height x < height w :=
    ⟨_, hsub hne'.choose_spec, hlt _ (hsub hne'.choose_spec)
      (Finset.mem_erase.1 hne'.choose_spec).1⟩
  obtain ⟨s₁, hs₁, hws₁, u₁, hu₁, hu₁w⟩ := hexists w hwD ⟨x₀, hx₀, hx₀w⟩
  obtain ⟨s₀, u₀, hs₀, hws₀, hu₀, hu₀w, hpref⟩ : ∃ s u, s ∈ F ∧ w ∈ s ∧ u ∈ s ∧
      height u < height w ∧ ∀ x, height x < height w → {w, x} ∈ F → P w x → P w u := by
    by_cases h : ∃ x, height x < height w ∧ {w, x} ∈ F ∧ P w x
    · obtain ⟨x, hx, hxF, hxP⟩ := h
      exact ⟨{w, x}, x, hxF, by simp, by simp, hx, fun _ _ _ _ => hxP⟩
    · exact ⟨s₁, u₁, hs₁, hws₁, hu₁, hu₁w, fun x hx hxF hxP => absurd ⟨x, hx, hxF, hxP⟩ h⟩
  have hne_of_lt : ∀ {x}, height x < height w → w ≠ x := fun h he => by subst he; exact h.ne rfl
  have hpairF : ∀ {s x}, s ∈ F → w ∈ s → x ∈ s → {w, x} ∈ F := fun hs hws hxs =>
    hdown.2 _ hs _ (Finset.insert_subset hws (Finset.singleton_subset_iff.2 hxs))
      (Finset.insert_nonempty _ _)
  have hu₀K : {u₀} ∈ K₀ := mem_lowerStage.2 ⟨hnb hs₀ hu₀, by simp,
    Finset.singleton_subset_iff.2 (Finset.mem_erase.2
      ⟨(hne_of_lt hu₀w).symm, hlow w hwD u₀ (hnb hs₀ hu₀) hu₀w⟩)⟩
  have hwK : {w} ∉ K₀ := fun h => by
    simpa using (mem_lowerStage.1 h).2.2 (Finset.mem_singleton_self w)
  set K₁ := K₀ ∪ {{w}, {w, u₀}}
  have hK₁ : K₁ ⊆ K₂ := Finset.union_subset hK₀₂ (by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hK₂mem (hvert w hwD) (by simp) (by simp),
      hK₂mem (hpairF hs₀ hws₀ hu₀) (Finset.card_le_two.trans (by omega)) (by simp [hu₀w])⟩)
  -- the edges down from `w`, one after another
  have hstar : ∀ A : Finset V, ∃ K, IsBetween F P K₀ K₁ K₂ K ∧
      ∀ b ∈ A, height b < height w → {w, b} ∈ F → {w, b} ∈ K := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      refine ⟨K₁, ⟨.single (GrowthStep.vertex w u₀ (hne_of_lt hu₀w) hu₀K hwK
        (hpairF hs₀ hws₀ hu₀) (fun x hx => hpref x ?_) fun x y _ hx hy hxy =>
          mem_lowerStage.2 ⟨hxy, Finset.card_le_two.trans (by omega), Finset.insert_subset
            (Finset.singleton_subset_iff.1 (mem_lowerStage.1 hx).2.2) (mem_lowerStage.1 hy).2.2⟩),
        subset_rfl, hK₁⟩, by simp⟩
      have hxe := Finset.singleton_subset_iff.1 (mem_lowerStage.1 hx).2.2
      exact hlt x (hsub hxe) (Finset.mem_erase.1 hxe).1
    | @insert b A _ ihA =>
      obtain ⟨K, hK, hA⟩ := ihA
      by_cases hb : height b < height w ∧ {w, b} ∈ F
      · obtain ⟨K', hK', hKK', hbK'⟩ := exists_between_edge P hdown.2 hwD (hlow w hwD)
          Finset.subset_union_left (u₀ := u₀) (b := b) (by simp)
          (hconn w hwD u₀ b s₀ {w, b} hs₀ hws₀ hu₀ hu₀w hb.2 (by simp) (by simp) hb.1) K hK
        refine ⟨K', hK', fun x hx h₁ h₂ => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hx
        exacts [hbK', hKK' (hA x hx h₁ h₂)]
      · refine ⟨K, hK, fun x hx h₁ h₂ => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hx
        exacts [absurd ⟨h₁, h₂⟩ hb, hA x hx h₁ h₂]
  obtain ⟨K, hK, hKall⟩ := hstar D
  obtain ⟨K', hK', hall⟩ := exists_between_fill P hdown.2 hlt Finset.subset_union_left
    (by simp) hK hKall
  exact (Finset.Subset.antisymm hK'.2.2 hall : K' = K₂) ▸ hK'.1

end NormalSurfaces
