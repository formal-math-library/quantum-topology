import Canon.Other.Proofs.FiniteType.Clasper.KnotMove
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Homotopy
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Grow
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SurgeredKnot

/-!
# Trees that realise motions

An upright tree stands in the slab over a compact set of the plane and has a special disk-leaf
whose chart is a product of three increasing maps, so that vertical lines cross it straight, with
free room above and below it. The tree realises a motion when surgery on it puts the tracks of
the motion in the place of vertical lines, up to isotopy near the slab: lines at the other
disk-leaves, any bundle of lines through the axis of the special leaf, and any lines beside it.

## Main definitions

* `Canon.Clasper.IsUpright`
* `Canon.Clasper.Realises`

## Main results

* `Canon.Clasper.IsUpright.growRoom`
* `Canon.Clasper.Realises.congr`
* `Canon.Clasper.Realises.isSimpleCkMove`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Clasper

open PlaneMotion (shadow MeetsInLines Homotopic IsTracks)
open UnknotTube (V)

variable {f : Fin 3 → ℝ → ℝ} {C S : Set ℂ} {F : PlaneMotion}

/-- The product of three maps of the coordinates. -/
def productMap (f : Fin 3 → ℝ → ℝ) (p : V) : V := !₂[f 0 (p 0), f 1 (p 1), f 2 (p 2)]

/-- The image in the plane of the rectangle `[a, b] × [c, d]` under the first two maps. -/
def planRect (f : Fin 3 → ℝ → ℝ) (a b c d : ℝ) : Set ℂ :=
  (fun x : ℝ × ℝ => (⟨f 0 x.1, f 1 x.2⟩ : ℂ)) '' (Icc a b ×ˢ Icc c d)

/-- The column over which an upright leaf has free room. -/
def freeColumn (f : Fin 3 → ℝ → ℝ) : Set ℂ := planRect f (-5) 3 (-3) 3

/-- The box on which the chart of an upright leaf is a product. -/
def workBox : Set V := {p | p 0 ∈ Icc (-5 : ℝ) 7 ∧ |p 1| ≤ 4 ∧ |p 2| ≤ 4}

/-- The axis of the disc of an upright leaf, which bundles of lines cross. -/
def leafAxis (f : Fin 3 → ℝ → ℝ) : Set ℂ :=
  (fun a => (⟨f 0 a, f 1 0⟩ : ℂ)) '' Ioo (-1 / 2 : ℝ) 4

/-- A segment beside the disc of an upright leaf, in the free room. -/
def leafSide (f : Fin 3 → ℝ → ℝ) : Set ℂ :=
  (fun b => (⟨f 0 0, f 1 b⟩ : ℂ)) '' Ioo (-3 : ℝ) (-5 / 2)

/-- The clasper lies in the slab over `C`, and near its disk-leaf `v` it is upright: the chart
there is the product of the increasing maps `f`, and over the column of the disc the
clasper has nothing else. -/
structure IsUpright (T : GraphClasper (standardOrientation 3)) (v : Fin T.numConstituents)
    (f : Fin 3 → ℝ → ℝ) (C : Set ℂ) : Prop where
  kind_eq : T.kind v = .diskLeaf
  contDiff : ∀ i, ContDiff ℝ ∞ (f i)
  strictMono : ∀ i, StrictMono (f i)
  chart_eq : EqOn (T.constituentChart v) (productMap f) workBox
  isCompact : IsCompact C
  region_subset : T.region ⊆ interior (PlaneMotion.slab C)
  column_subset : ∀ x ∈ T.region, shadow x ∈ freeColumn f →
    x ∈ T.constituentChart v '' slab

/-- Surgery on the upright tree `T` puts, up to isotopy near the slab, the tracks of `F` in the
place of vertical lines over the points `S` at the other leaves, a bundle on the axis of the disc
of `v` and points beside it. Every other line crosses a disk-leaf, and the motion keeps the
rectangle of the leaf fixed. -/
structure Realises (T : GraphClasper (standardOrientation 3)) (v : Fin T.numConstituents)
    (f : Fin 3 → ℝ → ℝ) (C S : Set ℂ) (F : PlaneMotion) : Prop where
  isTree : T.IsTree
  isStrict : T.IsStrict
  upright : IsUpright T v f C
  supportedIn : F.SupportedIn (C \ planRect f (-3) 6 (-2) 2)
  side_back : ∀ w ∈ leafSide f, F.toFun 1 w = w
  others_back : ∀ w ∈ S, F.toFun 1 w = w
  others_outside : Disjoint S (planRect f (-3) 6 (-2) 2 ∪ freeColumn f)
  others_cover : ∀ u ∈ S, ∃ w ≠ v, T.kind w = .diskLeaf ∧
    ∃ x ∈ slab, shadow (T.constituentChart w x) = u
  isFor : ∀ R ⊆ leafAxis f, ∀ Q ⊆ leafSide f, ∀ K : Knot, MeetsInLines K C (S ∪ R ∪ Q) →
    T.IsFor (range K.curve) ∧
      ∀ w ≠ v, T.kind w = .diskLeaf → ∃ P, T.DiskLeafMeets (range K.curve) w P ∧ P.card = 1
  surgery : ∃ ψ, T.IsTamingMap ψ ∧ ∀ R ⊆ leafAxis f, ∀ Q ⊆ leafSide f, ∀ (K : Knot)
    (h : MeetsInLines K C (S ∪ R ∪ Q)) (hγ : IsTracks C (S ∪ R ∪ Q) F.tracks),
    ∃ K' : Knot, K'.curve = ψ ∘ K.curve ∧
      K'.IsotopicNear (PlaneMotion.slab C) (h.insert hγ)

theorem leafAxis_subset_planRect : leafAxis f ⊆ planRect f (-3) 6 (-2) 2 := by
  rintro _ ⟨a, ⟨ha, ha'⟩, rfl⟩
  exact ⟨(a, 0), ⟨⟨by linarith, by linarith⟩, by norm_num⟩, rfl⟩

namespace IsUpright

variable {T : GraphClasper (standardOrientation 3)} {v : Fin T.numConstituents}
  (h : IsUpright T v f C)
include h

theorem shadow_chart {p : V} (hp : p ∈ workBox) :
    shadow (T.constituentChart v p) = ⟨f 0 (p 0), f 1 (p 1)⟩ := by
  rw [h.chart_eq hp]
  simp [shadow, productMap]

/-- The free room lets the tree grow at the upright leaf. -/
theorem growRoom {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) : T.GrowRoom v δ := by
  have hbox : growBox δ ⊆ workBox := fun p ⟨⟨a, a'⟩, b, c⟩ =>
    ⟨⟨by linarith [hδ.2], by linarith⟩, by linarith [hδ.2], by linarith [hδ.2]⟩
  have hcol : ∀ p ∈ growBox δ, T.constituentChart v p ∈ T.region →
      p ∈ slab := fun p hp hr => by
    obtain ⟨q, hq, e⟩ := h.column_subset _ hr (by
      rw [h.shadow_chart (hbox hp)]
      obtain ⟨⟨a, a'⟩, b, -⟩ := hp
      exact ⟨(p 0, p 1), ⟨⟨by linarith [hδ.2], by linarith⟩,
        abs_le.1 (by linarith [hδ.2])⟩, rfl⟩)
    have hinj : InjOn (T.constituentChart v) univ := by
      simpa [h.kind_eq, Constituent.domain] using
        (T.constituentChart_isPositiveEmbeddingOn v).injOn
    exact hinj (mem_univ _) (mem_univ _) e ▸ hq
  refine ⟨h.kind_eq, hδ.1, fun w hw => disjoint_left.2 ?_, fun e => disjoint_left.2 ?_⟩ <;>
    rintro _ ⟨p, hp, rfl⟩ hx
  · have hs := hcol p hp (.inl (mem_iUnion.2 ⟨w, hx⟩))
    exact disjoint_left.1 (T.constituents_disjoint hw) hx
      ⟨p, by rw [h.kind_eq]; exact hs, rfl⟩
  · have hs := hcol p hp (.inr (mem_iUnion.2 ⟨e, hx⟩))
    obtain ⟨j, -, _, ⟨r, hr, rfl⟩, heq⟩ := by
      simpa only [mem_iUnion] using T.inter_subset v e ⟨⟨p, by rw [h.kind_eq]; exact hs, rfl⟩, hx⟩
    rw [ClasperModels.turn_eq_self (by rw [h.kind_eq]; decide)] at heq
    have hinj : InjOn (T.constituentChart v) univ := by
      simpa [h.kind_eq, Constituent.domain] using
        (T.constituentChart_isPositiveEmbeddingOn v).injOn
    have := congrArg (fun x : V => x 0) (hinj (mem_univ _) (mem_univ _) heq)
    linarith [hr.1.1, hp.1.2]

end IsUpright

namespace Realises

variable {T : GraphClasper (standardOrientation 3)} {v : Fin T.numConstituents}
  (h : Realises T v f C S F)
include h

theorem rect_fixed (z : ℝ) {w : ℂ} (hw : w ∈ planRect f (-3) 6 (-2) 2) : F.toFun z w = w :=
  h.supportedIn z w fun hm => hm.2 hw

/-- The tracks of the motion are tracks of the points that the tree is used at. -/
theorem isTracks {R Q : Set ℂ} (hR : R ⊆ leafAxis f) (hQ : Q ⊆ leafSide f) {K : Knot}
    (hK : MeetsInLines K C (S ∪ R ∪ Q)) : IsTracks C (S ∪ R ∪ Q) F.tracks := by
  refine PlaneMotion.isTracks_tracks (h.supportedIn.mono sdiff_subset)
    (hK.subset.trans interior_subset) ?_
  rintro w ((hw | hw) | hw)
  · exact h.others_back w hw
  · exact h.rect_fixed 1 (leafAxis_subset_planRect (hR hw))
  · exact h.side_back w (hQ hw)

/-- A motion with homotopic tracks is realised by the same tree. -/
theorem congr {G : PlaneMotion} (hG : G.SupportedIn (C \ planRect f (-3) 6 (-2) 2))
    (hside : ∀ w ∈ leafSide f, G.toFun 1 w = w) (hS : ∀ w ∈ S, G.toFun 1 w = w)
    (hom : ∀ R ⊆ leafAxis f, ∀ Q ⊆ leafSide f, (S ∪ R ∪ Q).Finite →
      Homotopic C (S ∪ R ∪ Q) F.tracks G.tracks) :
    Realises T v f C S G where
  isTree := h.isTree
  isStrict := h.isStrict
  upright := h.upright
  supportedIn := hG
  side_back := hside
  others_back := hS
  others_outside := h.others_outside
  others_cover := h.others_cover
  isFor := h.isFor
  surgery := by
    obtain ⟨ψ, hψ, hs⟩ := h.surgery
    refine ⟨ψ, hψ, fun R hR Q hQ K hK hγ => ?_⟩
    obtain ⟨K', hK', ht⟩ := hs R hR Q hQ K hK (h.isTracks hR hQ hK)
    exact ⟨K', hK', ht.trans ((hom R hR Q hQ hK.finite).isotopicNear_insert hK)⟩

/-- With one line through the leaf the tree is simple for the lines. -/
theorem isSimpleFor {w : ℂ} (hw : w ∈ leafAxis f) {K : Knot}
    (hK : MeetsInLines K C (S ∪ {w})) : T.IsSimpleFor (range K.curve) := by
  obtain ⟨a, ha, rfl⟩ := hw
  obtain ⟨hfor, hothers⟩ := h.isFor _ (singleton_subset_iff.2 ⟨a, ha, rfl⟩) ∅ (empty_subset _) K
    ((union_empty (S ∪ {(⟨f 0 a, f 1 0⟩ : ℂ)})).symm ▸ hK)
  refine ⟨hfor, fun u hu => ?_⟩
  by_cases huv : u = v
  · subst huv
    refine ⟨{(a, 0)}, ⟨fun b hb => ?_, fun p hp => ?_⟩, Finset.card_singleton _⟩
    · rw [Finset.mem_singleton.1 hb]
      exact ⟨ha, by norm_num, by norm_num⟩
    have hpw : p ∈ workBox := by
      obtain ⟨⟨a0, a1⟩, b, c⟩ := hp
      exact ⟨⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith [b.1], by linarith [b.2]⟩,
        abs_le.2 ⟨by linarith [c.1], by linarith [c.2]⟩⟩
    have hr : T.constituentChart u p ∈ T.region :=
      .inl (mem_iUnion.2 ⟨u, mem_image_of_mem _ (by rw [hu]; exact hp)⟩)
    have hs' : T.constituentChart u p ∈ PlaneMotion.slab C :=
      interior_subset (h.upright.region_subset hr)
    rw [Finset.mem_singleton]
    constructor
    · intro hm
      have := (hK.inter_slab.subset ⟨hm, hs'⟩).1
      rcases this with hm' | hm'
      · rw [h.upright.shadow_chart hpw] at hm'
        obtain ⟨⟨a0, a1⟩, b, -⟩ := hp
        exact absurd (.inl ⟨(p 0, p 1), ⟨⟨a0, a1⟩, b⟩, rfl⟩) (disjoint_left.1 h.others_outside hm')
      · rw [h.upright.shadow_chart hpw, mem_singleton_iff, Complex.mk.injEq] at hm'
        exact Prod.ext ((h.upright.strictMono 0).injective hm'.1)
          ((h.upright.strictMono 1).injective hm'.2)
    · intro hpa
      obtain ⟨e0, e1⟩ := Prod.mk.injEq .. ▸ hpa
      exact (hK.inter_slab.symm.subset ⟨Or.inr (by
        rw [h.upright.shadow_chart hpw, e0, e1]; rfl), hs'.2⟩).1
  · exact hothers u huv hu

/-- With one line through the leaf the surgery is a simple move. -/
theorem isSimpleCkMove {w : ℂ} (hw : w ∈ leafAxis f) {K : Knot}
    (hK : MeetsInLines K C (S ∪ {w})) (hγ : IsTracks C (S ∪ {w}) F.tracks) :
    IsSimpleCkMove T.treeDegree K.type (hK.insert hγ).type := by
  have e : S ∪ {w} = S ∪ {w} ∪ ∅ := (union_empty _).symm
  obtain ⟨ψ, hψ, hs⟩ := h.surgery
  obtain ⟨K', hK', ht⟩ := hs _ (singleton_subset_iff.2 hw) ∅ (empty_subset _) K (e ▸ hK) (e ▸ hγ)
  exact ⟨K, K', T, rfl, ht.type_eq.trans (Knot.type_eq_of_curve_eq rfl), h.isTree, h.isStrict, rfl,
    h.isSimpleFor hw hK, ψ, hψ, hK'⟩

end Realises

end Canon.Clasper
