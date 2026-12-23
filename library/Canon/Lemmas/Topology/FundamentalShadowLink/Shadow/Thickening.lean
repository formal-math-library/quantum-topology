/-
The four-dimensional thickening of the polyhedron of a fundamental shadow link.
-/
import Canon.Lemmas.Checks.ShadowLink.Block
import Canon.Lemmas.Topology.ClosedMapHausdorff
import Canon.Lemmas.Topology.FundamentalShadowLink.Squeeze

/-!
# The thickening of a fundamental shadow link

A truncated tetrahedron is thickened to a four-dimensional body: over each point stands the
interval of the heights that are at most its least barycentric coordinate in absolute value.  The
bodies are glued along the facets over the truncation triangles, as the blocks of the link are.
The points of greatest and least height form the manifold of the link, and at height zero lies a
polyhedron, the points whose least coordinate is attained twice.

## Main definitions

* `FundamentalShadowLink.Thickening`: the glued space, Hausdorff and compact.
* `FundamentalShadowLink.polyhedron`: the polyhedron in it.
* `FundamentalShadowLink.toThickening`: the map of the manifold into it.

## Main results

* `FundamentalShadowLink.mk_thick_eq_iff`: the fibres of the gluing.
* `FundamentalShadowLink.toThickening_injective`, `continuous_toThickening`.
-/

noncomputable section

open Set Topology
open Checks.ShadowLinkBlocks

namespace FundamentalShadowLink

/-- A thick block: the points of the truncated tetrahedron with a height, which in absolute value is
at most each barycentric coordinate. -/
def ThickBlock : Type := {x : Block × ℝ // ∀ i, |x.2| ≤ x.1.1 i}

instance : TopologicalSpace ThickBlock := inferInstanceAs (TopologicalSpace {_x : Block × ℝ // _})

instance : T2Space ThickBlock := inferInstanceAs (T2Space {_x : Block × ℝ // _})

/-- The barycentric coordinates are continuous. -/
theorem continuous_coord (i : Fin 4) : Continuous fun p : Block => p.1 i :=
  (continuous_apply i).comp continuous_subtype_val

instance : CompactSpace ThickBlock := by
  have hc : IsClosed {x : Block × ℝ | ∀ i, |x.2| ≤ x.1.1 i} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le continuous_snd.abs ((continuous_coord i).comp continuous_fst)
  exact isCompact_iff_compactSpace.1 ((isCompact_univ.prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset hc fun x hx =>
      ⟨mem_univ _, abs_le.1 ((hx 0).trans ((x.1.2.1 0).2.trans (by norm_num)))⟩)

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The height on the other side of an edge of the graph. -/
def flipHeight (e : Fin g × Fin 4) (t : ℝ) : ℝ :=
  if Equiv.Perm.sign (D.gluing e) = 1 then -t else t

/-- The point glued to a point of the facet at the corner `i`. -/
def acrossFacet (x : Fin g × ThickBlock) (i : Fin 4) : Fin g × ThickBlock :=
  ((D.partner (x.1, i)).1,
    ⟨(permBlock (D.gluing (x.1, i)) x.2.1.1, D.flipHeight (x.1, i) x.2.1.2), fun _ => by
      have h := x.2.2
      simp only [flipHeight, permBlock]
      split_ifs
      exacts [(abs_neg _).trans_le (h _), h _]⟩)

/-- The identifications: the facet at an end of an edge goes to the facet at its partner. -/
def ThickGlued (x y : Fin g × ThickBlock) : Prop :=
  ∃ i, x.2.1.1.1 i = 2 / 3 ∧ D.acrossFacet x i = y

/-- The thickening: the thick blocks, glued along their facets. -/
def Thickening : Type := Quot D.ThickGlued

instance : TopologicalSpace D.Thickening := inferInstanceAs (TopologicalSpace (Quot _))

instance : CompactSpace D.Thickening := inferInstanceAs (CompactSpace (Quot _))

/-- The polyhedron: the points of height zero whose least coordinate is attained twice. -/
def polyhedron : Set D.Thickening :=
  Quot.mk D.ThickGlued '' {x | x.2.1.2 = 0 ∧
    ∃ i j, i ≠ j ∧ x.2.1.1.1 i = x.2.1.1.1 j ∧ ∀ k, x.2.1.1.1 i ≤ x.2.1.1.1 k}

/-- Gluing twice returns. -/
theorem acrossFacet_acrossFacet (x : Fin g × ThickBlock) (i : Fin 4) :
    D.acrossFacet (D.acrossFacet x i) (D.gluing (x.1, i) i) = x := by
  have h1 : D.gluing (x.1, i) i = (D.partner (x.1, i)).2 := D.gluing_apply (x.1, i)
  have h2 : D.partner ((D.partner (x.1, i)).1, (D.partner (x.1, i)).2) = (x.1, i) :=
    D.partner_partner _
  have h3 : D.gluing ((D.partner (x.1, i)).1, (D.partner (x.1, i)).2) = (D.gluing (x.1, i))⁻¹ :=
    D.gluing_partner _
  obtain ⟨v, ⟨q, t⟩, hx⟩ := x
  simp only [acrossFacet] at *
  rw [h1]
  have h4 : (D.partner ((D.partner (v, i)).1, (D.partner (v, i)).2)).1 = v := by rw [h2]
  refine Prod.ext h4 (Subtype.ext (Prod.ext (Subtype.ext (funext fun j => ?_)) ?_))
  · show q.1 ((D.gluing (v, i)).symm ((D.gluing ((D.partner (v, i)).1, _)).symm j)) = q.1 j
    rw [h3, Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.symm_apply_apply]
  · show D.flipHeight _ (D.flipHeight _ t) = t
    simp only [flipHeight, h3, Equiv.Perm.sign_inv]
    split_ifs <;> simp

/-- A glued point lies on a facet again. -/
theorem acrossFacet_apply_gluing {x : Fin g × ThickBlock} {i : Fin 4} (hi : x.2.1.1.1 i = 2 / 3) :
    (D.acrossFacet x i).2.1.1.1 (D.gluing (x.1, i) i) = 2 / 3 := by
  simpa [acrossFacet, permBlock] using hi

/-- The identifications are symmetric. -/
theorem thickGlued_symm {x y : Fin g × ThickBlock} (h : D.ThickGlued x y) : D.ThickGlued y x := by
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨_, D.acrossFacet_apply_gluing hi, D.acrossFacet_acrossFacet x i⟩

/-- **The fibres of the gluing.** -/
theorem mk_thick_eq_iff {x y : Fin g × ThickBlock} :
    Quot.mk D.ThickGlued x = Quot.mk D.ThickGlued y ↔ x = y ∨ D.ThickGlued x y := by
  have he : Equivalence fun x y => x = y ∨ D.ThickGlued x y := by
    refine ⟨fun x => Or.inl rfl, fun h => h.imp Eq.symm D.thickGlued_symm, fun {x y z} h h' => ?_⟩
    rcases h with rfl | ⟨i, hi, rfl⟩
    · exact h'
    · rcases h' with rfl | ⟨j, hj, rfl⟩
      · exact Or.inr ⟨i, hi, rfl⟩
      · obtain rfl := eq_of_eq_two_thirds _ hj (D.acrossFacet_apply_gluing hi)
        exact Or.inl (D.acrossFacet_acrossFacet x i).symm
  constructor
  · intro h
    exact he.eqvGen_iff.1 (Relation.EqvGen.mono (fun _ _ => Or.inr) _ _ (Quot.eqvGen_exact h))
  · rintro (rfl | h)
    exacts [rfl, Quot.sound h]

/-- Crossing a facet is continuous. -/
theorem continuous_acrossFacet (i : Fin 4) : Continuous fun x => D.acrossFacet x i := by
  refine continuous_iff_continuousAt.2 fun ⟨v, x⟩ => ?_
  have h : ∀ᶠ y : Fin g × ThickBlock in 𝓝 (v, x), y.1 = v :=
    ((isOpen_discrete {v}).preimage continuous_fst).mem_nhds rfl
  have hval : Continuous fun y : Fin g × ThickBlock => y.2.1 :=
    continuous_subtype_val.comp continuous_snd
  refine ContinuousAt.congr (f := fun y : Fin g × ThickBlock => D.acrossFacet (v, y.2) i) ?_
    (h.mono fun y hy => by simp only [← hy])
  have hperm : Continuous fun y : Fin g × ThickBlock => permBlock (D.gluing (v, i)) y.2.1.1 :=
    Continuous.subtype_mk (continuous_pi fun j =>
      (continuous_coord _).comp (continuous_fst.comp hval)) _
  have hflip : Continuous fun y : Fin g × ThickBlock => D.flipHeight (v, i) y.2.1.2 := by
    simp only [flipHeight]
    split_ifs
    exacts [(continuous_snd.comp hval).neg, continuous_snd.comp hval]
  have hpair : Continuous fun y : Fin g × ThickBlock => (D.acrossFacet (v, y.2) i).2 :=
    Continuous.subtype_mk (hperm.prodMk hflip) _
  exact ((continuous_const (y := (D.partner (v, i)).1)).prodMk hpair).continuousAt

/-- The gluing is a closed map. -/
theorem isClosedMap_mk_thick : IsClosedMap (Quot.mk D.ThickGlued) := by
  intro C hC
  refine isQuotientMap_quot_mk.isClosed_preimage.1 ?_
  have : Quot.mk D.ThickGlued ⁻¹' (Quot.mk D.ThickGlued '' C) =
      C ∪ ⋃ i, {x | x.2.1.1.1 i = 2 / 3} ∩ (fun x => D.acrossFacet x i) ⁻¹' C := by
    ext x
    simp only [mem_preimage, mem_image, mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, h⟩
      rcases D.mk_thick_eq_iff.1 h.symm with rfl | ⟨i, hi, rfl⟩
      exacts [Or.inl hy, Or.inr ⟨i, hi, hy⟩]
    · rintro (h | ⟨i, hi, h⟩)
      exacts [⟨x, h, rfl⟩, ⟨_, h, (D.mk_thick_eq_iff.2 (Or.inr ⟨i, hi, rfl⟩)).symm⟩]
  rw [this]
  exact hC.union (isClosed_iUnion_of_finite fun i => (isClosed_eq ((continuous_coord i).comp
    (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))) continuous_const).inter
      (hC.preimage (D.continuous_acrossFacet i)))

instance : T2Space D.Thickening :=
  Topology.t2Space_of_isClosedMap D.isClosedMap_mk_thick Quot.mk_surjective fun y => by
    obtain ⟨x, rfl⟩ := Quot.mk_surjective y
    have h := D.isClosedMap_mk_thick {x} isClosed_singleton
    rw [image_singleton] at h
    exact h.preimage continuous_quot_mk

/-- The point of a thick block over a point of one of the two layers. -/
def layerPoint (x : Fin g × Block × Bool) : Fin g × ThickBlock :=
  (x.1, ⟨(x.2.1, height x.2), fun i => (abs_height x.2).trans_le (low_le _ i)⟩)

/-- The least coordinate does not depend on the order of the coordinates. -/
theorem low_permBlock (σ : Equiv.Perm (Fin 4)) (q : Block) : low (permBlock σ q).1 = low q.1 :=
  le_antisymm (le_low_iff.2 fun i => (low_le _ (σ i)).trans_eq (by simp [permBlock]))
    (le_low_iff.2 fun i => low_le _ (σ.symm i))

/-- Crossing a triangle and crossing a facet agree. -/
theorem layerPoint_acrossTriangle (x : Fin g × Block × Bool) (i : Fin 4) :
    layerPoint (D.acrossTriangle x i) = D.acrossFacet (layerPoint x) i := by
  refine Prod.ext rfl (Subtype.ext (Prod.ext rfl ?_))
  simp only [layerPoint, acrossTriangle, acrossFacet, height, flipLayer, flipHeight, low_permBlock]
  split_ifs <;> simp_all

/-- The two layers agree in height on the faces. -/
theorem layerPoint_eq_iff {x y : Fin g × Block × Bool} :
    layerPoint x = layerPoint y ↔ SameBlockPoint x y := by
  obtain ⟨v, q, b⟩ := x
  obtain ⟨w, r, c⟩ := y
  constructor
  · intro h
    obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val h')
    obtain rfl : q = r := h1
    refine ⟨rfl, rfl, or_iff_not_imp_left.2 fun hne => ?_⟩
    obtain ⟨i, hi⟩ := exists_low_eq q.1
    refine ⟨i, ?_⟩
    have h3 : height (q, b) = height (q, c) := h2
    simp only [height] at h3
    show q.1 i = 0
    rcases b with _ | _ <;> rcases c with _ | _ <;> simp at hne h3 <;> linarith
  · rintro ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    subst h1 h2
    refine Prod.ext rfl (Subtype.ext (Prod.ext rfl ?_))
    show height (q, b) = height (q, c)
    rcases h3 with rfl | ⟨i, hi⟩
    · rfl
    · have : low q.1 = 0 := le_antisymm ((low_le _ i).trans_eq hi) (low_nonneg _)
      simp [height, this]

/-- The map of the manifold of the link into the thickening. -/
def toThickening : D.Space → D.Thickening :=
  Quot.lift (fun x => Quot.mk D.ThickGlued (layerPoint x)) fun x y h => by
    rcases D.mk_eq_mk_iff.1 (Quot.sound h) with h | ⟨i, hi, h⟩
    · rw [layerPoint_eq_iff.2 h]
    · rw [← layerPoint_eq_iff.2 h, D.layerPoint_acrossTriangle]
      exact Quot.sound ⟨i, hi, rfl⟩

/-- The map into the thickening is injective. -/
theorem toThickening_injective : Function.Injective D.toThickening := by
  rintro ⟨x⟩ ⟨y⟩ h
  refine D.mk_eq_mk_iff.2 ?_
  rcases D.mk_thick_eq_iff.1 h with h | ⟨i, hi, h⟩
  · exact Or.inl (layerPoint_eq_iff.1 h)
  · exact Or.inr ⟨i, hi, layerPoint_eq_iff.1 ((D.layerPoint_acrossTriangle x i).trans h)⟩

/-- The height of a point of a layer is continuous. -/
theorem continuous_height : Continuous height := by
  have h1 : Continuous fun x : Block × Bool => low x.1.1 :=
    continuous_low.comp (continuous_subtype_val.comp continuous_fst)
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h : ∀ᶠ y in 𝓝 x, y.2 = x.2 :=
    ((isOpen_discrete {x.2}).preimage continuous_snd).mem_nhds rfl
  refine ContinuousAt.congr (f := fun y => if x.2 then low y.1.1 else -low y.1.1) ?_
    (h.mono fun y hy => by simp only [height, hy])
  split_ifs
  exacts [h1.continuousAt, h1.neg.continuousAt]

/-- The point of a thick block depends continuously on the point of a layer. -/
theorem continuous_layerPoint : Continuous (layerPoint (g := g)) :=
  continuous_fst.prodMk (Continuous.subtype_mk ((continuous_fst.comp continuous_snd).prodMk
    (continuous_height.comp continuous_snd)) _)

/-- The map into the thickening is continuous. -/
theorem continuous_toThickening : Continuous D.toThickening :=
  continuous_quot_lift _ (continuous_quot_mk.comp continuous_layerPoint)

/-- The manifold of the link is Hausdorff. -/
theorem t2Space_space : T2Space D.Space :=
  .of_injective_continuous D.toThickening_injective D.continuous_toThickening

end FundamentalShadowLink
