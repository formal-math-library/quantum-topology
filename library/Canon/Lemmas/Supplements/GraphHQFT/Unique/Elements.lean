/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.GluedSupport
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Colours
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Maps

/-!
# The maps and the elements of two composites

Let `Q` and `Q'` be composed of the same coloured cobordisms, and let a homeomorphism from `Q` to
`Q'` arise from the identity of both parts by homotopies that keep off the graphs.  Over a space of
type `K(G, 1)` it carries the homotopy class of the maps of `Q` to that of `Q'`, and the tracks of
the parts differ from those of `Q` by the same elements of `G` as from their images in `Q'`.

## Main definitions

* `Supplements.GraphHQFT.IsMove`: homotopies that keep off subsets.
* `Supplements.GraphHQFT.IsWhole`: maps that are put together from those of both parts.

## Main results

* `Supplements.GraphHQFT.exists_rep_of_isMove`: the homotopy class of the maps.
* `Supplements.GraphHQFT.keepsElements_of_isMove`: the elements of the tracks.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat HQFT Manifold
open FurtherTheory.GraphHQFT
open scoped unitInterval Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

section Moves

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {A A' : Set Y} {B : Set Z}
  {F F' : Set Y} {f g : Y → Z} {T : C(I × Y, Z)}

/-- The homotopy `T` from `f` to `g` carries no point off `A` into `B` and fixes the points of
`F`. -/
structure IsMove (A : Set Y) (B : Set Z) (F : Set Y) (f g : Y → Z) (T : C(I × Y, Z)) : Prop where
  zero : ∀ y, T (0, y) = f y
  one : ∀ y, T (1, y) = g y
  off : ∀ t, ∀ y ∉ A, T (t, y) ∉ B
  fixed : ∀ t, ∀ y ∈ F, T (t, y) = f y

namespace IsMove

variable (h : IsMove A B F f g T)

include h

theorem mono (hF : F' ⊆ F) : IsMove A B F' f g T :=
  ⟨h.zero, h.one, h.off, fun t y hy => h.fixed t y (hF hy)⟩

/-- The map of the complements with which a move begins. -/
def start : C(↥Aᶜ, ↥Bᶜ) :=
  ⟨fun y => ⟨T (0, y), h.off 0 y y.2⟩, by fun_prop⟩

theorem start_apply (y : ↥Aᶜ) : (h.start y : Z) = f y :=
  h.zero y

/-- A move is a homotopy of the complements. -/
theorem homotopicRel (hA : A ⊆ A') {f' g' : C(↥A'ᶜ, ↥Bᶜ)} (hf : ∀ y, (f' y : Z) = f y)
    (hg : ∀ y, (g' y : Z) = g y) : f'.HomotopicRel g' (Subtype.val ⁻¹' F) :=
  ⟨{toFun p := ⟨T (p.1, p.2), h.off _ _ fun hp => p.2.2 (hA hp)⟩
    continuous_toFun := by fun_prop
    map_zero_left y := Subtype.ext ((h.zero y).trans (hf y).symm)
    map_one_left y := Subtype.ext ((h.one y).trans (hg y).symm)
    prop' t y hy := Subtype.ext ((h.fixed t y hy).trans (hf y).symm)}⟩

end IsMove

/-- Homotopic maps carry a class of paths to the same class, if its ends are fixed. -/
theorem map_eq_of_fixed {f g : C(Y, Z)} {A : Set Y} (T : f.HomotopicRel g A) {a b : Y} (ha : a ∈ A)
    (hb : b ∈ A) {a' b' : Z} (ha' : a' = f a) (hb' : b' = f b) (h₁ : a' = g a) (h₂ : b' = g b)
    (β : Path.Homotopic.Quotient a b) : (β.map f).cast ha' hb' = (β.map g).cast h₁ h₂ := by
  subst ha' hb'
  obtain ⟨T⟩ := T
  induction β using Path.Homotopic.Quotient.ind with | mk β =>
  refine Path.Homotopic.Quotient.eq.2 ⟨⟨⟨⟨fun a => T (a.1, β a.2), by fun_prop⟩, fun s => ?_,
    fun s => ?_⟩, fun t s hs => ?_⟩⟩
  · simp
  · simp
  · rcases hs with rfl | rfl
    · simpa using T.eq_fst t ha
    · simpa using T.eq_fst t hb

end Moves

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- The base points of a `G`-graph. -/
def basePoints (P : GGraph X x) : Set P.space.W :=
  boundaryPoints P.space ∪ P.points

/-- The middles of the parallel copies of the strata. -/
def copies (P : GGraph X x) : Set P.space.W :=
  range fun e => (P.graph.copy e : P.space.W)

section Differs

variable {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G} {P Q : GGraph X x}
  {h : Q.mapClass.Rep} {g : P.mapClass.Rep} {Y : Type*} [TopologicalSpace Y] (f : C(Y, X))
  {i : C(↥Q.graph.supportᶜ, Y)} {j : C(↥P.graph.supportᶜ, Y)} (hi : ∀ w, f (i w) = h.1.1 w)
  (hj : ∀ w, f (j w) = g.1.1 w)

/-- The element by which two tracks differ, if their maps to `X` come from one map `f`. -/
theorem differsBy_iff_map {q : Q.Point} {w' : ↥Q.graph.supportᶜ}
    (γ' : Path.Homotopic.Quotient q.1 w') {p : P.Point} {w : ↥P.graph.supportᶜ}
    (γ : Path.Homotopic.Quotient p.1 w) (e : i w' = j w) {a : G} :
    GGraph.DiffersBy φ h g γ' γ a ↔ φ (.op (FundamentalGroup.fromPath
      ((((γ'.map i).trans ((γ.map j).symm.cast e rfl)).map f).cast
        ((hi q.1).trans (h.1.2 _ q.2)).symm ((hj p.1).trans (g.1.2 _ p.2)).symm))) = a := by
  obtain ⟨⟨h, hb⟩, hc⟩ := h
  obtain ⟨⟨g, gb⟩, gc⟩ := g
  obtain rfl : f.comp i = h := ContinuousMap.ext hi
  obtain rfl : f.comp j = g := ContinuousMap.ext hj
  refine Iff.trans (b := ∃ _ : f (j w) = f (i w'), _) Iff.rfl
    ((exists_prop_of_true (congrArg f e.symm)).trans ?_)
  refine iff_of_eq (congrArg (fun γ => φ (.op (FundamentalGroup.fromPath γ)) = a) ?_)
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  induction γ' using Path.Homotopic.Quotient.ind with | mk γ' =>
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => ?_))
  simp [Path.trans_apply]

variable {P' : GGraph X x} {Y' : Type*} [TopologicalSpace Y'] {f' : C(Y', X)}
  {h' : P'.mapClass.Rep} {g' : P.mapClass.Rep} {i' : C(↥P'.graph.supportᶜ, Y')}
  {j' : C(↥P.graph.supportᶜ, Y')} (hi' : ∀ w, f' (i' w) = h'.1.1 w)
  (hj' : ∀ w, f' (j' w) = g'.1.1 w) {θ : C(Y, Y')} {t : C(↥Q.graph.supportᶜ, ↥P'.graph.supportᶜ)}
  {A : Set Y} {A₀ : Set ↥P.graph.supportᶜ} {A₁ : Set ↥Q.graph.supportᶜ}

variable {f} in
include hi hj hi' hj' in
/-- Two tracks and their images differ by the same element, if the maps to `X` are homotopic and the
homotopies to the images fix the ends of the tracks. -/
theorem differsBy_of_homotopic (H : f.HomotopicRel (f'.comp θ) A)
    (H₀ : j'.HomotopicRel (θ.comp j) A₀) (H₁ : (θ.comp i).HomotopicRel (i'.comp t) A₁) {q : Q.Point}
    {w : ↥Q.graph.supportᶜ} {q' : P'.Point} {w' : ↥P'.graph.supportᶜ} (hq : q'.1 = t q.1)
    (hw : w' = t w) (γ : Path.Homotopic.Quotient q.1 w) {p : P.Point} {v : ↥P.graph.supportᶜ}
    (δ : Path.Homotopic.Quotient p.1 v) (hp₀ : p.1 ∈ A₀) (hv₀ : v ∈ A₀) (hq₁ : q.1 ∈ A₁)
    (hw₁ : w ∈ A₁) (hiq : i q.1 ∈ A) (hjp : j p.1 ∈ A) (e : i w = j v) {a : G}
    (ha : GGraph.DiffersBy φ h g γ δ a) :
    GGraph.DiffersBy φ h' g' ((γ.map t).cast hq hw) δ a := by
  have hiw : i' w' = θ (i w) := (congrArg i' hw).trans (H₁.fst_eq_snd hw₁).symm
  have e' : i' w' = j' v := (hiw.trans (congrArg θ e)).trans (H₀.fst_eq_snd hv₀).symm
  have aux : ∀ {a b c d a' b' c' d' : Y'} (h₁ : a = a') (h₂ : b = b') (h₃ : c = c') (h₄ : d = d')
      (α : Path.Homotopic.Quotient a' b') (β : Path.Homotopic.Quotient c' d') (e : b = d)
      (e' : b' = d'), (α.cast h₁ h₂).trans ((β.cast h₃ h₄).symm.cast e rfl) =
        (α.trans (β.symm.cast e' rfl)).cast h₁ h₃ := by
    rintro a b c d _ _ _ _ rfl rfl rfl rfl α β e _
    simp
  -- the path from one base point to the other along both tracks, and its image
  have key : ((γ.map i).trans ((δ.map j).symm.cast e rfl)).map θ =
      ((((γ.map t).cast hq hw).map i').trans ((δ.map j').symm.cast e' rfl)).cast
        ((H₁.fst_eq_snd hq₁).trans (congrArg i' hq).symm) (H₀.fst_eq_snd hp₀).symm := by
    have h₁ := map_eq_of_fixed H₁ hq₁ hw₁ rfl rfl (H₁.fst_eq_snd hq₁) (H₁.fst_eq_snd hw₁) γ
    have h₂ := map_eq_of_fixed H₀.symm hp₀ hv₀ rfl rfl (H₀.fst_eq_snd hp₀).symm
      (H₀.fst_eq_snd hv₀).symm δ
    rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.map_comp] at h₁ h₂
    have h₃ : ((γ.map i).trans ((δ.map j).symm.cast e rfl)).map θ =
        ((γ.map i).map θ).trans (((δ.map j).map θ).symm.cast (congrArg θ e) rfl) := by
      induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
      induction δ using Path.Homotopic.Quotient.ind with | mk δ =>
      exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans _ _ _)
    rw [h₃, h₁, h₂, Path.Homotopic.Quotient.map_comp]
    refine Eq.trans ?_ (aux _ hiw.symm _ (H₀.fst_eq_snd hv₀).symm _ _ (congrArg θ e) e')
    rw [Path.Homotopic.Quotient.map_cast, Path.Homotopic.Quotient.cast_cast]
  rw [differsBy_iff_map f hi hj γ δ e] at ha
  rw [differsBy_iff_map f' hi' hj' _ δ e', ← ha]
  have hx := (hi q.1).trans (h.1.2 _ q.2)
  have hx' := (hj p.1).trans (g.1.2 _ p.2)
  refine congrArg (fun γ => φ (.op (FundamentalGroup.fromPath γ))) (Eq.trans ?_
    (map_eq_of_fixed H hiq hjp hx.symm hx'.symm (hx.symm.trans (H.fst_eq_snd hiq))
      (hx'.symm.trans (H.fst_eq_snd hjp)) _).symm)
  rw [Path.Homotopic.Quotient.map_comp, key]
  exact ((congrArg (Path.Homotopic.Quotient.cast · _ _) (Path.Homotopic.Quotient.map_cast _)).trans
    (Path.Homotopic.Quotient.cast_cast _ _ _ _ _)).symm

/-- **The elements of a part** of two isomorphic graphs, if the maps to `X` are homotopic. -/
theorem keepsElements_of_isPart {P Q Q' : GGraph X x} {f : Q.Iso Q'} {m m' : P.mapClass.Rep}
    {h : Q.mapClass.Rep} {h' : Q'.mapClass.Rep} {j : P.space.W → Q.space.W}
    {j' : P.space.W → Q'.space.W} {arc arc' coupon coupon'} (F : GGraph.IsPart m h j arc coupon)
    (F' : GGraph.IsPart m' h' j' arc' coupon') (hf : ∀ s : P.graph.Stratum, ∀ z ∈ Icc (0 : ℝ) 1,
      f.toDiffeomorph (j (P.graph.rise s (1 / 2, 1 / 2) z)) = j' (P.graph.rise s (1 / 2, 1 / 2) z))
    {g : C(Y, X)} {g' : C(Y', X)} {i : C(↥Q.graph.supportᶜ, Y)} {l : C(↥P.graph.supportᶜ, Y)}
    {i' : C(↥Q'.graph.supportᶜ, Y')} {l' : C(↥P.graph.supportᶜ, Y')} (hi : ∀ w, g (i w) = h.1.1 w)
    (hl : ∀ w, g (l w) = m.1.1 w) (hi' : ∀ w, g' (i' w) = h'.1.1 w)
    (hl' : ∀ w, g' (l' w) = m'.1.1 w) {A : Set Y} {θ : C(Y, Y')} {C : Set Q.space.W}
    (H : g.HomotopicRel (g'.comp θ) A)
    (H₀ : l'.HomotopicRel (θ.comp l) (Subtype.val ⁻¹' (basePoints P ∪ copies P)))
    (H₁ : (θ.comp i).HomotopicRel (i'.comp f.mapCompl) (Subtype.val ⁻¹' (basePoints Q ∪ C)))
    (hil : ∀ (w : ↥Q.graph.supportᶜ) (v : ↥P.graph.supportᶜ), (w : Q.space.W) = j v → i w = l v)
    (hA : ∀ q : Q.Point, i q.1 ∈ A) (hA' : ∀ p : P.Point, l p.1 ∈ A) (hC : j '' copies P ⊆ C) :
    KeepsElements φ f m h m' h' (Sum.map arc coupon) (Sum.map arc' coupon') := by
  intro p q q' s δ γ γ' hγ a ha
  have hs : f.KeepsMiddle (s.map arc coupon) := fun z hz => by
    have hz' : z ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hz.1], hz.2⟩
    rw [f.map_eq_of_mapsTrack hγ, F.rise_mid s hz', hf s z hz, ← F'.rise_mid s hz']
  obtain ⟨c, c', rfl, rfl, hc⟩ := hs.exists_eq_mk (f.map_eq_of_mapsTrack hγ).symm hγ
  have hcopy : (Q.graph.copy (s.map arc coupon) : Q.space.W) = j (P.graph.copy s : P.space.W) :=
    F.rise_mid s (z := 1) (by norm_num)
  have hc' : Path.Homotopic.Quotient.mk c' = ((Path.Homotopic.Quotient.mk c).map f.mapCompl).cast
      (f.eq_of_mapsTrack hγ) (by simpa using hc 1) :=
    congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hc))
  rw [hc']
  exact differsBy_of_homotopic hi hl hi' hl' H H₀ H₁ _ _ (.mk c) δ (.inl p.2) (.inr ⟨s, rfl⟩)
    (.inl q.2) (.inr (hC ⟨_, ⟨s, rfl⟩, hcopy.symm⟩)) (hA q) (hA' p) (hil _ _ hcopy) ha

end Differs

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}
  {Q Q' : ColouredCobordism L N}

section Whole

variable (K : P.Composite R Q)

theorem mem_bothGraphs_iff₀ (w : P.space.W) : K.j₀ w ∈ bothGraphs K ↔ w ∈ P.graph.support := by
  refine ⟨?_, fun h => .inl ⟨w, h, rfl⟩⟩
  rintro (⟨v, hv, e⟩ | ⟨v, hv, e⟩)
  exacts [K.isClosedEmbedding₀.injective e ▸ hv, (mem_support_iff K e.symm).2 hv]

theorem mem_bothGraphs_iff₁ (w : R.space.W) : K.j₁ w ∈ bothGraphs K ↔ w ∈ R.graph.support := by
  refine ⟨?_, fun h => .inr ⟨w, h, rfl⟩⟩
  rintro (⟨v, hv, e⟩ | ⟨v, hv, e⟩)
  exacts [(mem_support_iff K e).1 hv, K.isClosedEmbedding₁.injective e ▸ hv]

/-- The map of the complements of the graphs of the first part and of both. -/
def offGraphs₀ : C(↥P.graph.supportᶜ, ↥(bothGraphs K)ᶜ) :=
  ⟨fun w => ⟨K.j₀ (w : P.space.W), fun h => w.2 ((mem_bothGraphs_iff₀ K _).1 h)⟩,
    (K.isClosedEmbedding₀.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The map of the complements of the graphs of the second part and of both. -/
def offGraphs₁ : C(↥R.graph.supportᶜ, ↥(bothGraphs K)ᶜ) :=
  ⟨fun w => ⟨K.j₁ (w : R.space.W), fun h => w.2 ((mem_bothGraphs_iff₁ K _).1 h)⟩,
    (K.isClosedEmbedding₁.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem bothGraphs_subset : bothGraphs K ⊆ Q.graph.support :=
  union_subset (image_support_subset₀ K) (image_support_subset₁ K)

/-- The inclusion of the complement of the graph of a composite. -/
def offGraph : C(↥Q.graph.supportᶜ, ↥(bothGraphs K)ᶜ) :=
  .inclusion (compl_subset_compl.2 (bothGraphs_subset K))

/-- A map off the graphs of both parts that is on the parts the given one. -/
structure IsWhole (g : C(↥(bothGraphs K)ᶜ, X)) : Prop where
  left : ∀ w, g (offGraphs₀ K w) = K.part₀.map.1.1 w
  right : ∀ w, g (offGraphs₁ K w) = K.part₁.map.1.1 w

/-- The maps of both parts glue. -/
theorem exists_isWhole : ∃ g, IsWhole K g := by
  have h₀ : K.j₀ ⁻¹' (bothGraphs K)ᶜ ⊆ P.graph.supportᶜ := fun v hv h => hv (.inl ⟨v, h, rfl⟩)
  have h₁ : K.j₁ ⁻¹' (bothGraphs K)ᶜ ⊆ R.graph.supportᶜ := fun v hv h => hv (.inr ⟨v, h, rfl⟩)
  obtain ⟨g, hg₀, hg₁⟩ := HQFT.Model.exists_continuousMap_sumElim
    (K.isClosedEmbedding₀.restrictPreimage (bothGraphs K)ᶜ)
    (K.isClosedEmbedding₁.restrictPreimage (bothGraphs K)ᶜ)
    (eq_univ_of_forall fun w => (K.range_union.superset (mem_univ w.1)).imp
      (fun ⟨v, hv⟩ => ⟨⟨v, mem_preimage.2 (hv ▸ w.2)⟩, Subtype.ext hv⟩)
      fun ⟨v, hv⟩ => ⟨⟨v, mem_preimage.2 (hv ▸ w.2)⟩, Subtype.ext hv⟩)
    (K.part₀.map.1.1.comp (.inclusion h₀)) (K.part₁.map.1.1.comp (.inclusion h₁))
    fun v v' e => K.map_eq _ _ (congrArg Subtype.val e)
  exact ⟨g, fun w => hg₀ ⟨w.1, (offGraphs₀ K w).2⟩, fun w => hg₁ ⟨w.1, (offGraphs₁ K w).2⟩⟩

variable {K} {K' : P.Composite R Q'} {g : C(↥(bothGraphs K)ᶜ, X)} {g' : C(↥(bothGraphs K')ᶜ, X)}

/-- Such a map is on the composite the given one. -/
theorem IsWhole.apply (hg : IsWhole K g) (w : ↥Q.graph.supportᶜ) :
    g (offGraph K w) = K.gluedMap.1.1 w := by
  rcases K.range_union.superset (mem_univ w.1) with ⟨v, hv⟩ | ⟨v, hv⟩
  · have h : v ∉ P.graph.support := fun h => w.2 (hv ▸ image_support_subset₀ K ⟨v, h, rfl⟩)
    refine Eq.trans ?_ ((hg.left ⟨v, h⟩).trans (K.part₀.isPart.2.2.2 ⟨v, h⟩ w hv.symm).symm)
    exact congrArg g (Subtype.ext hv.symm)
  · have h : v ∉ R.graph.support := fun h => w.2 (hv ▸ image_support_subset₁ K ⟨v, h, rfl⟩)
    refine Eq.trans ?_ ((hg.right ⟨v, h⟩).trans (K.part₁.isPart.2.2.2 ⟨v, h⟩ w hv.symm).symm)
    exact congrArg g (Subtype.ext hv.symm)

/-- The base points of a composite are base points of the parts. -/
theorem basePoints_subset (K : P.Composite R Q) : basePoints Q.toXGraph ⊆ bothPoints K := by
  obtain ⟨p, hp, h⟩ := K.points_eq
  refine union_subset ((ColouredXGraph.boundaryPoints_subset_of_gluing K.toManifoldGluing).trans
    (union_subset_union (image_mono subset_union_left) (image_mono subset_union_left)))
      (h.subset.trans (union_subset (union_subset_union (image_mono subset_union_right)
        (image_mono subset_union_right)) (hp.trans ?_)))
  rintro _ ⟨m, hm, rfl⟩
  exact .inl ⟨_, .inl (.inr ⟨_, P.target.image_basepoints.subset ⟨m, hm, rfl⟩, rfl⟩), rfl⟩

/-- The map of a graph in its class can be chosen on the images under both ends of a move. -/
theorem IsMove.homotopicRel_map {P : GGraph X x} {Z : Type*} [TopologicalSpace Z] {B : Set Z}
    {j j' : P.space.W → Z} {T : C(I × P.space.W, Z)}
    (h : IsMove P.graph.support B (basePoints P) j' j T) {g : C(↥Bᶜ, X)}
    {i i' : C(↥P.graph.supportᶜ, ↥Bᶜ)} (hi : ∀ w, (i w : Z) = j w) (hi' : ∀ w, (i' w : Z) = j' w)
    (m : P.mapClass.Rep) {m' : P.mapClass.Rep} (hg : ∀ w, g (i' w) = m'.1.1 w) :
    m.1.1.HomotopicRel (g.comp i) (Subtype.val ⁻¹' basePoints P) := by
  have h₀ : m.1.1.HomotopicRel m'.1.1 (Subtype.val ⁻¹' basePoints P) :=
    Quotient.exact (m.2.trans m'.2.symm)
  exact h₀.trans ((ContinuousMap.ext hg : g.comp i' = m'.1.1) ▸
    (h.homotopicRel subset_rfl hi' hi).comp_continuousMap g)

/-- **The maps of two composites** off the graphs of the parts. -/
theorem IsWhole.homotopicRel (hg : IsWhole K g) (hg' : IsWhole K' g')
    (hX : IsEilenbergMacLaneOneB G X) {θ : Q.space.W → Q'.space.W}
    {θ' : C(↥(bothGraphs K)ᶜ, ↥(bothGraphs K')ᶜ)} (hθ : ∀ w, (θ' w : Q'.space.W) = θ w)
    {T₀ : C(I × P.space.W, Q'.space.W)} {T₁ : C(I × R.space.W, Q'.space.W)}
    (h₀ : IsMove P.graph.support (bothGraphs K') (basePoints P.toXGraph) K'.j₀ (θ ∘ K.j₀) T₀)
    (h₁ : IsMove R.graph.support (bothGraphs K') (basePoints R.toXGraph) K'.j₁ (θ ∘ K.j₁) T₁) :
    g.HomotopicRel (g'.comp θ') (Subtype.val ⁻¹' bothPoints K) := by
  refine homotopicRel_of_parts hX K (g := K.part₀.map.1.1) (r := K.part₁.map.1.1)
    (g' := g'.comp (θ'.comp (offGraphs₀ K))) (r' := g'.comp (θ'.comp (offGraphs₁ K)))
    (fun w v e => ?_) (fun w v e => ?_) ?_ ?_
  · obtain rfl : offGraphs₀ K v = w := Subtype.ext e.symm
    exact ⟨hg.left v, rfl⟩
  · obtain rfl : offGraphs₁ K v = w := Subtype.ext e.symm
    exact ⟨hg.right v, rfl⟩
  · exact h₀.homotopicRel_map (fun _ => hθ _) (fun _ => rfl) _ hg'.left
  · exact h₁.homotopicRel_map (fun _ => hθ _) (fun _ => rfl) _ hg'.right

end Whole

/-- **The maps of two composites.**  A homeomorphism `f` from `Q` to `Q'` that arises from the
identity of both parts in two steps, first on each part and then on the whole, carries the homotopy
class of the maps of `Q` to that of `Q'`. -/
theorem exists_rep_of_isMove (hX : IsEilenbergMacLaneOneB G X) (K : P.Composite R Q)
    (K' : P.Composite R Q') {θ : Q.space.W → Q'.space.W} {f : Q.space.W ≃ₜ Q'.space.W}
    {T₀ : C(I × P.space.W, Q'.space.W)} {T₁ : C(I × R.space.W, Q'.space.W)}
    {T : C(I × Q.space.W, Q'.space.W)}
    (h₀ : IsMove P.graph.support (bothGraphs K') (basePoints P.toXGraph) K'.j₀ (θ ∘ K.j₀) T₀)
    (h₁ : IsMove R.graph.support (bothGraphs K') (basePoints R.toXGraph) K'.j₁ (θ ∘ K.j₁) T₁)
    (h : IsMove (bothGraphs K) (bothGraphs K') (basePoints Q.toXGraph) θ f T)
    (hs : f '' Q.graph.support = Q'.graph.support)
    (hb : f '' basePoints Q.toXGraph = basePoints Q'.toXGraph) :
    ∃ (g : Q.mapClass.Rep) (g' : Q'.mapClass.Rep), ∀ (w : ↥Q.graph.supportᶜ)
      (w' : ↥Q'.graph.supportᶜ), (w' : Q'.space.W) = f w → g'.1.1 w' = g.1.1 w := by
  obtain ⟨g, hg⟩ := exists_isWhole K
  obtain ⟨g', hg'⟩ := exists_isWhole K'
  let t : C(↥Q.graph.supportᶜ, ↥Q'.graph.supportᶜ) :=
    ⟨fun w => ⟨f w, fun hw => w.2 (f.injective.mem_set_image.1 (hs.superset hw))⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨H⟩ := hg.homotopicRel hg' hX h.start_apply h₀ h₁
  have hg₁ : g.comp (offGraph K) = K.gluedMap.1.1 := ContinuousMap.ext hg.apply
  have hg₁' : g'.comp (offGraph K') = K'.gluedMap.1.1 := ContinuousMap.ext hg'.apply
  have H : K.gluedMap.1.1.HomotopicRel (K'.gluedMap.1.1.comp t)
      (Subtype.val ⁻¹' basePoints Q.toXGraph) := by
    rw [← hg₁, ← hg₁']
    exact .trans ⟨⟨H.toHomotopy.compContinuousMap (offGraph K), fun u w hw =>
      H.eq_fst u (basePoints_subset K hw)⟩⟩ ((h.homotopicRel (bothGraphs_subset K)
        (f' := h.start.comp (offGraph K)) (g' := (offGraph K').comp t) (fun _ => h.start_apply _)
          fun _ => rfl).comp_continuousMap g')
  exact ⟨⟨K'.gluedMap.1.comap t fun w hw => hb.subset ⟨w, hw, rfl⟩, (Quotient.sound H.symm).trans
    K.gluedMap.2⟩, K'.gluedMap, fun w w' e => congrArg K'.gluedMap.1.1 (Subtype.ext e)⟩

/-- **The elements of two composites.**  If an isomorphism arises likewise from the identity of both
parts and keeps the points above the middles of their strata, then it keeps the elements of the
parts. -/
theorem keepsElements_of_isMove (hX : IsEilenbergMacLaneOneB G X) (K : P.Composite R Q)
    (K' : P.Composite R Q') {θ : Q.space.W → Q'.space.W} (f : Q.toXGraph.Iso Q'.toXGraph)
    {T₀ : C(I × P.space.W, Q'.space.W)} {T₁ : C(I × R.space.W, Q'.space.W)}
    {T : C(I × Q.space.W, Q'.space.W)}
    (h₀ : IsMove P.graph.support (bothGraphs K') (basePoints P.toXGraph ∪ copies P.toXGraph) K'.j₀
      (θ ∘ K.j₀) T₀)
    (h₁ : IsMove R.graph.support (bothGraphs K') (basePoints R.toXGraph ∪ copies R.toXGraph) K'.j₁
      (θ ∘ K.j₁) T₁)
    (h : IsMove (bothGraphs K) (bothGraphs K') (basePoints Q.toXGraph ∪
      (K.j₀ '' copies P.toXGraph ∪ K.j₁ '' copies R.toXGraph)) θ f.toDiffeomorph T)
    (hm₀ : ∀ s : P.graph.Stratum, ∀ z ∈ Icc (0 : ℝ) 1, f.toDiffeomorph
      (K.j₀ (P.graph.rise s (1 / 2, 1 / 2) z)) = K'.j₀ (P.graph.rise s (1 / 2, 1 / 2) z))
    (hm₁ : ∀ s : R.graph.Stratum, ∀ z ∈ Icc (0 : ℝ) 1, f.toDiffeomorph
      (K.j₁ (R.graph.rise s (1 / 2, 1 / 2) z)) = K'.j₁ (R.graph.rise s (1 / 2, 1 / 2) z)) :
    KeepsElements φ f K.part₀.map K.gluedMap K'.part₀.map K'.gluedMap
      (Sum.map K.part₀.arc K.part₀.coupon) (Sum.map K'.part₀.arc K'.part₀.coupon) ∧
    KeepsElements φ f K.part₁.map K.gluedMap K'.part₁.map K'.gluedMap
      (Sum.map K.part₁.arc K.part₁.coupon) (Sum.map K'.part₁.arc K'.part₁.coupon) := by
  obtain ⟨g, hg⟩ := exists_isWhole K
  obtain ⟨g', hg'⟩ := exists_isWhole K'
  have H := hg.homotopicRel hg' hX h.start_apply (h₀.mono subset_union_left)
    (h₁.mono subset_union_left)
  have Hf := h.homotopicRel (bothGraphs_subset K) (f' := h.start.comp (offGraph K))
    (g' := (offGraph K').comp f.mapCompl) (fun _ => h.start_apply _) fun _ => rfl
  exact ⟨keepsElements_of_isPart K.part₀.isPart K'.part₀.isPart hm₀ hg.apply hg.left hg'.apply
      hg'.left H (h₀.homotopicRel subset_rfl (f' := offGraphs₀ K')
        (g' := h.start.comp (offGraphs₀ K)) (fun _ => rfl) fun _ => h.start_apply _) Hf
      (fun _ _ e => Subtype.ext e) (fun q => basePoints_subset K q.2)
      (fun p => .inl ⟨_, p.2, rfl⟩) subset_union_left,
    keepsElements_of_isPart K.part₁.isPart K'.part₁.isPart hm₁ hg.apply hg.right hg'.apply
      hg'.right H (h₁.homotopicRel subset_rfl (f' := offGraphs₁ K')
        (g' := h.start.comp (offGraphs₁ K)) (fun _ => rfl) fun _ => h.start_apply _) Hf
      (fun _ _ e => Subtype.ext e) (fun q => basePoints_subset K q.2)
      (fun p => .inr ⟨_, p.2, rfl⟩) subset_union_right⟩

end Supplements.GraphHQFT
