/-
A space with a collar, minus a circle in the collar.
-/
import Canon.Lemmas.FundamentalGroup.UnionGeneration
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.GroupTheory.CommutingCoprod
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.PuncturedBox

/-!
# A collar without a circle

Let `Y` have a collar `S × (-2, 1]` of a compact space `S`, and let a band on `S` have the circle
`c`. Off the circle `c × 0` the space is the union of a copy of `Y`, the complement of
`c × [0, 1]`, and of the band times the collar without the circle. So when the complement of `c`
on the top fills the group of `Y`, the top fills the group off the circle, and when `c` is a
member of a basis of a free group of rank two, the group off the circle is `ℤ² ∗ ℤ`.

## Main definitions

* `Manifold3.SeifertIsotopy.CollarBand`: a collar with a band on its base.

## Main results

* `Manifold3.SeifertIsotopy.CollarBand.surjective_map_top`
* `Manifold3.SeifertIsotopy.CollarBand.exists_latticeEquiv`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Function Topology FundamentalGroup NormalSurfaces.SeifertClass Monoid
open scoped unitInterval

universe u v

namespace FundamentalGroup

/-- Homotopy inverse maps are bijective on fundamental groups. -/
theorem bijective_map_of_homotopy_inverse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {g : C(Y, X)} (hgf : (g.comp f).Homotopic (ContinuousMap.id X))
    (hfg : (f.comp g).Homotopic (ContinuousMap.id Y)) (x : X) : Bijective (map f x) := by
  have h := bijective_map_of_homotopic_id hgf x
  rw [show (map (g.comp f) x : _ → _) = map g (f x) ∘ map f x from
    funext fun p => map_comp_apply _ _ _ p] at h
  have h' := bijective_map_of_homotopic_id hfg (f x)
  rw [show (map (f.comp g) (f x) : _ → _) = map f (g (f x)) ∘ map g (f x) from
    funext fun p => map_comp_apply _ _ _ p] at h'
  refine ⟨h.1.of_comp, fun y => ?_⟩
  obtain ⟨z, hz⟩ := h.2 (map g (f x) y)
  exact ⟨z, h'.1.of_comp hz⟩

end FundamentalGroup

namespace Manifold3.SeifertIsotopy

/-- A collar of `S` in `Y` and a band on `S`. -/
structure CollarBand (Y : Type u) (S : Type v) [TopologicalSpace Y] [TopologicalSpace S] where
  /-- The collar. -/
  collar : S × ↥(Ioc (-2 : ℝ) 1) → Y
  isOpenEmbedding_collar : IsOpenEmbedding collar
  /-- The band. -/
  band : Circle × ℝ → S
  isOpenEmbedding_band : IsOpenEmbedding band

namespace CollarBand

variable {Y : Type u} {S : Type v} [TopologicalSpace Y] [TopologicalSpace S] (D : CollarBand Y S)

/-- The thickened band in the collar. -/
def box (a : boxTorus) : Y :=
  D.collar (D.band (a.1.2, a.1.1.re), ⟨a.1.1.im, a.2⟩)

theorem isOpenEmbedding_box : IsOpenEmbedding D.box := by
  let e : boxTorus ≃ₜ (Circle × ℝ) × ↥(Ioc (-2 : ℝ) 1) :=
    { toFun := fun a => ((a.1.2, a.1.1.re), ⟨a.1.1.im, a.2⟩)
      invFun := fun p => ⟨((p.1.2 : ℂ) + (p.2 : ℝ) * Complex.I, p.1.1), by
        show ((p.1.2 : ℂ) + (p.2 : ℝ) * Complex.I).im ∈ Ioc (-2 : ℝ) 1
        simp [p.2.2]⟩
      left_inv := fun a => Subtype.ext (Prod.ext (Complex.re_add_im _) rfl)
      right_inv := fun p => Prod.ext (Prod.ext rfl (by simp)) (Subtype.ext (by simp))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (D.isOpenEmbedding_collar.comp
    (D.isOpenEmbedding_band.prodMap IsOpenEmbedding.id)).comp e.isOpenEmbedding

/-- The circle on the base. -/
def core : Set S := range fun v => D.band (v, 0)

/-- The circle in the collar. -/
def circle : Set Y := D.box '' {a | (a : ℂ × Circle).1 = 0}

/-- The upper strip over the circle. -/
def slit : Set Y := D.collar '' {p | p.1 ∈ D.core ∧ (0 : ℝ) ≤ p.2}

/-- A point of the box is on the strip exactly over the circle, above. -/
theorem box_mem_slit_iff (a : boxTorus) :
    D.box a ∈ D.slit ↔ (a : ℂ × Circle).1.re = 0 ∧ 0 ≤ (a : ℂ × Circle).1.im := by
  constructor
  · rintro ⟨⟨p, r⟩, ⟨⟨v, hv⟩, hr⟩, h⟩
    have h1 := D.isOpenEmbedding_collar.injective h
    simp only [Prod.ext_iff, Subtype.ext_iff] at h1
    refine ⟨?_, h1.2 ▸ hr⟩
    exact (congrArg Prod.snd (D.isOpenEmbedding_band.injective (hv.trans h1.1))).symm
  · rintro ⟨h1, h2⟩
    exact ⟨_, ⟨⟨(a : ℂ × Circle).2, by simp [h1]⟩, h2⟩, rfl⟩

theorem circle_subset_slit : D.circle ⊆ D.slit := by
  rintro _ ⟨a, ha, rfl⟩
  exact (D.box_mem_slit_iff a).2 (by simp [show (a : ℂ × Circle).1 = 0 from ha])

/-- Off the circle: the space. -/
abbrev Rest : Type u := ↥(D.circle)ᶜ

/-- The box without the circle. -/
def boxMap : C(puncturedBox, D.Rest) :=
  ⟨fun a => ⟨D.box ⟨a.1, a.2.1⟩, fun ⟨b, hb, h⟩ => a.2.2 (by
    rw [D.isOpenEmbedding_box.injective h] at hb
    exact hb)⟩, (D.isOpenEmbedding_box.continuous.comp (by fun_prop)).subtype_mk _⟩

/-- The top of the collar. -/
def top : C(S, D.Rest) :=
  ⟨fun p => ⟨D.collar (p, ⟨1, by norm_num, le_rfl⟩), fun ⟨b, hb, h⟩ => by
    have h1 := congrArg (fun q : S × ↥(Ioc (-2 : ℝ) 1) => (q.2 : ℝ))
      (D.isOpenEmbedding_collar.injective h)
    simp [show (b : ℂ × Circle).1 = 0 from hb] at h1⟩,
    (D.isOpenEmbedding_collar.continuous.comp (by fun_prop)).subtype_mk _⟩

/-- The base point. -/
abbrev restBase : D.Rest := D.boxMap boxBase

/-! ### Pushing down -/

/-- The push of a height. -/
def pushHeight (t : ℝ) (r : ℝ) : ℝ := (1 - t) * r + t * min r ((r + 1 / 2) / 6 - 1 / 2)

theorem pushHeight_mem (t : I) (r : ↥(Ioc (-2 : ℝ) 1)) :
    pushHeight t r ∈ Ioc (-2 : ℝ) 1 ∧ pushHeight t r ≤ (r : ℝ) := by
  obtain ⟨h1, h2⟩ := r.2
  have hm : min (r : ℝ) ((r + 1 / 2) / 6 - 1 / 2) ∈ Ioc (-2 : ℝ) 1 :=
    ⟨lt_min h1 (by linarith), (min_le_left _ _).trans h2⟩
  have hc := (convex_Ioc (-2 : ℝ) 1) r.2 hm (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 _)
  refine ⟨hc, ?_⟩
  have := mul_le_mul_of_nonneg_left (min_le_left (r : ℝ) ((r + 1 / 2) / 6 - 1 / 2)) t.2.1
  unfold pushHeight
  linarith

theorem pushHeight_eq_self (t : ℝ) {r : ℝ} (hr : r ≤ -1 / 2) : pushHeight t r = r := by
  rw [pushHeight, min_eq_left (by linarith)]
  ring

theorem pushHeight_one_neg (r : ↥(Ioc (-2 : ℝ) 1)) : pushHeight 1 r < 0 := by
  rw [pushHeight, sub_self, zero_mul, zero_add, one_mul]
  exact lt_of_le_of_lt (min_le_right _ _) (by linarith [r.2.2])

/-- The push down of the collar. -/
def push (x : I × Y) : Y :=
  extend D.collar (fun p => D.collar (p.1, ⟨pushHeight x.1 p.2, (pushHeight_mem x.1 p.2).1⟩)) id x.2

theorem push_collar (t : I) (p : S × ↥(Ioc (-2 : ℝ) 1)) :
    D.push (t, D.collar p) = D.collar (p.1, ⟨pushHeight t p.2, (pushHeight_mem t p.2).1⟩) :=
  D.isOpenEmbedding_collar.injective.extend_apply _ _ p

theorem push_of_notMem (t : I) {y : Y} (hy : y ∉ range D.collar) : D.push (t, y) = y :=
  extend_apply' _ _ _ hy

theorem continuous_push [T2Space Y] [CompactSpace S] : Continuous D.push := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x.2 ∈ range D.collar
  · obtain ⟨t, y⟩ := x
    obtain ⟨p, rfl⟩ := hx
    have he : IsOpenEmbedding (Prod.map (id : I → I) D.collar) :=
      IsOpenEmbedding.id.prodMap D.isOpenEmbedding_collar
    refine (he.continuousAt_iff (g := D.push) (x := (t, p))).1 ?_
    have e : D.push ∘ Prod.map (id : I → I) D.collar = fun q =>
        D.collar (q.2.1, ⟨pushHeight q.1 q.2.2, (pushHeight_mem q.1 q.2.2).1⟩) :=
      funext fun q => D.push_collar q.1 q.2
    rw [e]
    exact (D.isOpenEmbedding_collar.continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk
        (by unfold pushHeight; fun_prop) _))).continuousAt
  · -- the part that moves is closed
    let C : Set Y := (fun p : S × ↥(Icc (-1 / 2 : ℝ) 1) =>
      D.collar (p.1, ⟨p.2, by linarith [p.2.2.1], p.2.2.2⟩)) '' univ
    have hC : IsClosed C := (isCompact_univ.image
      (D.isOpenEmbedding_collar.continuous.comp (by fun_prop))).isClosed
    have hxC : x.2 ∉ C := fun ⟨p, _, hp⟩ => hx ⟨_, hp⟩
    refine continuousAt_snd.congr (Filter.eventuallyEq_iff_exists_mem.2
      ⟨Prod.snd ⁻¹' Cᶜ, continuousAt_snd.preimage_mem_nhds (hC.isOpen_compl.mem_nhds hxC),
        fun y hy => ?_⟩)
    by_cases hyr : y.2 ∈ range D.collar
    · obtain ⟨t, y⟩ := y
      obtain ⟨p, rfl⟩ := hyr
      have hp : (p.2 : ℝ) ≤ -1 / 2 := by
        by_contra hlt
        exact hy ⟨(p.1, ⟨p.2, (not_le.1 hlt).le, p.2.2.2⟩), trivial, rfl⟩
      exact ((D.push_collar t p).trans (congrArg D.collar (Prod.ext
        (x := (p.1, (⟨pushHeight t p.2, (pushHeight_mem t p.2).1⟩ : ↥(Ioc (-2 : ℝ) 1)))) (y := p)
        rfl (Subtype.ext (pushHeight_eq_self _ hp))))).symm
    · exact (D.push_of_notMem _ hyr).symm

theorem push_notMem_slit (t : I) {y : Y} (hy : y ∉ D.slit) : D.push (t, y) ∉ D.slit := by
  by_cases hyr : y ∈ range D.collar
  · obtain ⟨p, rfl⟩ := hyr
    rw [D.push_collar]
    rintro ⟨q, hq, h⟩
    rw [D.isOpenEmbedding_collar.injective h] at hq
    exact hy ⟨p, ⟨hq.1, hq.2.trans (pushHeight_mem t p.2).2⟩, rfl⟩
  · rwa [D.push_of_notMem _ hyr]

theorem push_one_notMem_slit (y : Y) : D.push (1, y) ∉ D.slit := by
  by_cases hyr : y ∈ range D.collar
  · obtain ⟨p, rfl⟩ := hyr
    rw [D.push_collar]
    rintro ⟨q, hq, h⟩
    rw [D.isOpenEmbedding_collar.injective h] at hq
    exact not_lt.2 hq.2 (pushHeight_one_neg p.2)
  · rw [D.push_of_notMem _ hyr]
    rintro ⟨q, _, h⟩
    exact hyr ⟨q, h⟩

theorem push_zero (y : Y) : D.push (0, y) = y := by
  by_cases hyr : y ∈ range D.collar
  · obtain ⟨p, rfl⟩ := hyr
    rw [D.push_collar]
    exact congrArg D.collar (Prod.ext rfl (Subtype.ext (by simp [pushHeight])))
  · exact D.push_of_notMem _ hyr

/-- The part off the strip, in the space off the circle. -/
def below : Set D.Rest := {x | (x : Y) ∉ D.slit}

/-- The box, in the space off the circle. -/
def beside : Set D.Rest := range D.boxMap

/-- The inclusion of the part off the strip in the whole space. -/
def belowIncl : C(D.below, Y) := ⟨fun x => x.1.1, by fun_prop⟩

variable [T2Space Y] [CompactSpace S]

/-- The push onto the part off the strip. -/
def pushDown : C(Y, D.below) :=
  ⟨fun y => ⟨⟨D.push (1, y), fun h => D.push_one_notMem_slit y (D.circle_subset_slit h)⟩,
    D.push_one_notMem_slit y⟩,
    ((D.continuous_push.comp (continuous_const.prodMk continuous_id)).subtype_mk _).subtype_mk _⟩

theorem belowIncl_comp_pushDown_homotopic :
    (D.belowIncl.comp D.pushDown).Homotopic (ContinuousMap.id Y) :=
  ⟨{ toFun := fun x => D.push (unitInterval.symm x.1, x.2)
     continuous_toFun := D.continuous_push.comp (by fun_prop)
     map_zero_left := fun y => by simp only [unitInterval.symm_zero]; rfl
     map_one_left := fun y => by simp only [unitInterval.symm_one]; exact D.push_zero y }⟩

theorem pushDown_comp_belowIncl_homotopic :
    (D.pushDown.comp D.belowIncl).Homotopic (ContinuousMap.id D.below) :=
  ⟨{ toFun := fun x => ⟨⟨D.push (unitInterval.symm x.1, x.2.1.1), fun h =>
          D.push_notMem_slit _ x.2.2 (D.circle_subset_slit h)⟩, D.push_notMem_slit _ x.2.2⟩
     continuous_toFun := ((D.continuous_push.comp (by fun_prop)).subtype_mk _).subtype_mk _
     map_zero_left := fun y => Subtype.ext (Subtype.ext (by simp only [unitInterval.symm_zero]; rfl))
     map_one_left := fun y => Subtype.ext (Subtype.ext (by
       simp only [unitInterval.symm_one]; exact D.push_zero _)) }⟩

/-- **The part off the strip has the group of the whole space.** -/
theorem bijective_map_belowIncl (x : D.below) : Bijective (FundamentalGroup.map D.belowIncl x) :=
  bijective_map_of_homotopy_inverse D.pushDown_comp_belowIncl_homotopic
    D.belowIncl_comp_pushDown_homotopic x

omit [CompactSpace S] in
theorem isOpen_below : IsOpen D.below := by
  have hcore : IsCompact D.core := isCompact_range
    (D.isOpenEmbedding_band.continuous.comp (by fun_prop))
  have hIcc : IsCompact {r : ↥(Ioc (-2 : ℝ) 1) | (0 : ℝ) ≤ r} := by
    refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    convert isCompact_Icc (a := (0 : ℝ)) (b := 1) using 1
    ext r
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨hr, r.2.2⟩
    · rintro ⟨h0, h1⟩
      exact ⟨⟨r, by linarith, h1⟩, h0, rfl⟩
  have hs : IsClosed D.slit :=
    ((hcore.prod hIcc).image D.isOpenEmbedding_collar.continuous).isClosed
  exact hs.isOpen_compl.preimage continuous_subtype_val

omit [T2Space Y] [CompactSpace S] in
theorem isOpen_beside : IsOpen D.beside := by
  rw [show D.beside = Subtype.val ⁻¹' range D.box from ?_]
  · exact D.isOpenEmbedding_box.isOpen_range.preimage continuous_subtype_val
  ext x
  refine ⟨fun ⟨a, h⟩ => h ▸ ⟨_, rfl⟩, fun ⟨b, hb⟩ => ⟨⟨b.1, b.2, fun h0 => x.2 ?_⟩, ?_⟩⟩
  · exact ⟨b, h0, hb⟩
  · exact Subtype.ext hb

omit [T2Space Y] [CompactSpace S] in
theorem below_union_beside : D.below ∪ D.beside = univ := by
  refine eq_univ_of_forall fun x => ?_
  by_cases hx : (x : Y) ∈ D.slit
  · obtain ⟨⟨p, r⟩, ⟨⟨v, hv⟩, hr⟩, h⟩ := hx
    have hb : ((((r : ℝ) : ℂ) * Complex.I, v) : ℂ × Circle) ∈ boxTorus := by
      show (((r : ℝ) : ℂ) * Complex.I).im ∈ Ioc (-2 : ℝ) 1
      exact ⟨by simpa using r.2.1, by simpa using r.2.2⟩
    have he : D.box ⟨_, hb⟩ = x := by
      rw [← h]
      exact congrArg D.collar (Prod.ext (by simpa using hv) (Subtype.ext (by simp)))
    refine Or.inr ⟨⟨_, hb, fun h0 => x.2 ⟨⟨_, hb⟩, h0, he⟩⟩, Subtype.ext he⟩
  · exact Or.inl hx

omit [T2Space Y] [CompactSpace S] in
theorem boxMap_mem_below_iff (a : puncturedBox) :
    D.boxMap a ∈ D.below ↔ (a : ℂ × Circle) ∈ overlapBox := by
  show D.box ⟨a.1, a.2.1⟩ ∉ D.slit ↔ _
  rw [D.box_mem_slit_iff, not_and_or, not_le]
  exact ⟨fun h => ⟨a.2.1, h⟩, fun h => h.2⟩

omit [T2Space Y] [CompactSpace S] in
theorem below_inter_beside :
    D.below ∩ D.beside = D.boxMap '' {a | (a : ℂ × Circle) ∈ overlapBox} := by
  ext x
  constructor
  · rintro ⟨h, a, rfl⟩
    exact ⟨a, (D.boxMap_mem_below_iff a).1 h, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(D.boxMap_mem_below_iff a).2 ha, a, rfl⟩

omit [T2Space Y] [CompactSpace S] in
theorem isEmbedding_boxMap : IsEmbedding D.boxMap :=
  IsEmbedding.of_comp D.boxMap.continuous continuous_subtype_val
    (D.isOpenEmbedding_box.isEmbedding.comp (IsEmbedding.inclusion puncturedBox_subset_boxTorus))

omit [T2Space Y] [CompactSpace S] in
theorem isPathConnected_below_inter_beside : IsPathConnected (D.below ∩ D.beside) := by
  rw [D.below_inter_beside]
  refine IsPathConnected.image ?_ D.boxMap.continuous
  rw [IsEmbedding.subtypeVal.isInducing.isPathConnected_iff]
  convert isPathConnected_overlapBox using 1
  ext a
  exact ⟨fun ⟨b, hb, e⟩ => e ▸ hb, fun h => ⟨⟨a, overlapBox_subset_puncturedBox h⟩, h, rfl⟩⟩

omit [T2Space Y] [CompactSpace S] in
theorem isPathConnected_beside : IsPathConnected D.beside := by
  have : PathConnectedSpace puncturedBox := by
    refine isPathConnected_iff_pathConnectedSpace.1 ?_
    refine ⟨((1 : ℂ), (1 : Circle)), boxBase.2, fun {a} ha => ?_⟩
    have hO : ∀ b ∈ overlapBox, JoinedIn puncturedBox ((1 : ℂ), (1 : Circle)) b := fun b hb =>
      (isPathConnected_overlapBox.joinedIn _ (overlapCircle 1).2 _ hb).mono
        overlapBox_subset_puncturedBox
    by_cases h : a.1.re ≠ 0 ∨ a.1.im < 0
    · exact hO a ⟨ha.1, h⟩
    push Not at h
    obtain ⟨hre, him⟩ := h
    have him' : 0 < a.1.im := lt_of_le_of_ne him fun e => ha.2 (Complex.ext hre e.symm)
    refine (hO (a.1 + 1, a.2) ⟨by simpa using ha.1, Or.inl (by simp [hre])⟩).trans ?_
    refine ⟨⟨⟨fun t => (a.1 + (1 - (t : ℝ) : ℂ), a.2), by fun_prop⟩, by simp, by simp⟩,
      fun t => ⟨by simpa using ha.1, fun e => ?_⟩⟩
    have := congrArg Complex.im e
    simp at this
    linarith
  exact isPathConnected_range D.boxMap.continuous

theorem isPathConnected_below [PathConnectedSpace Y] : IsPathConnected D.below := by
  have := pathConnectedSpace_of_deform (D := D)
  exact isPathConnected_iff_pathConnectedSpace.2 this
where
  pathConnectedSpace_of_deform {Y : Type u} {S : Type v} [TopologicalSpace Y] [TopologicalSpace S]
      {D : CollarBand Y S} [T2Space Y] [CompactSpace S] [PathConnectedSpace Y] :
      PathConnectedSpace D.below :=
    pathConnectedSpace_of_homotopic_id D.pushDown_comp_belowIncl_homotopic

/-! ### Generation -/

/-- The complement of the circle on the top, in the part off the strip. -/
def topRim : C(↥(D.core)ᶜ, D.below) :=
  ⟨fun p => ⟨D.top p, fun h => by
    obtain ⟨q, hq, e⟩ := h
    rw [D.isOpenEmbedding_collar.injective e] at hq
    exact p.2 hq.1⟩, (D.top.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The point of the top over the base point. -/
def topBase : ↥(D.core)ᶜ :=
  ⟨D.band (1, 1), fun ⟨v, hv⟩ => by
    simpa using congrArg Prod.snd (D.isOpenEmbedding_band.injective hv)⟩

omit [T2Space Y] [CompactSpace S] in
/-- The box at height one is the top. -/
theorem boxMap_eq_top {a : puncturedBox} (h : (a : ℂ × Circle).1.im = 1) :
    D.boxMap a = D.top (D.band ((a : ℂ × Circle).2, (a : ℂ × Circle).1.re)) :=
  Subtype.ext (congrArg D.collar (Prod.ext rfl (Subtype.ext h)))

/-- **The top fills the group off the circle**, when its part off the circle fills that of the
space. -/
theorem surjective_map_top [PathConnectedSpace Y] (hc : IsPathConnected (D.core)ᶜ)
    (hgen : Surjective (FundamentalGroup.map (D.belowIncl.comp D.topRim) D.topBase)) :
    Surjective (FundamentalGroup.map D.top D.topBase) := by
  obtain ⟨a, b, v₁, top', v₂, low, hv₁, htop, hv₂, hlow, ha, hb, hmer⟩ := boxMeridian_homotopic
  have haT : D.boxMap a = D.top D.topBase := by
    rw [D.boxMap_eq_top (by simp [ha]), ha]
    simp [topBase]
  let v : Path D.restBase (D.top D.topBase) :=
    (v₁.map D.boxMap.continuous).cast rfl haT.symm
  have hvb : ∀ t, v t ∈ D.below := fun t =>
    (D.boxMap_mem_below_iff _).2 ⟨(v₁ t).2.1, Or.inl (hv₁ t).ne'⟩
  -- the top, moved to the base point
  let H : Subgroup (FundamentalGroup D.Rest D.restBase) :=
    (FundamentalGroup.map D.top D.topBase).range.comap
      (fundamentalGroupMulEquivOfPath v).toMonoidHom
  let U : C(D.below, D.Rest) := ⟨Subtype.val, continuous_subtype_val⟩
  have hbelow : ∀ q : Path D.restBase D.restBase, (∀ t, q t ∈ D.below) →
      fromPath (Path.Homotopic.Quotient.mk q) ∈ H := by
    intro q hq
    let w : Path (⟨D.restBase, by simpa using hq 0⟩ : D.below) (D.topRim D.topBase) :=
      { toFun := fun t => ⟨v t, hvb t⟩
        continuous_toFun := v.continuous.subtype_mk hvb
        source' := Subtype.ext v.source
        target' := Subtype.ext v.target }
    let g : FundamentalGroup D.below ⟨D.restBase, by simpa using hq 0⟩ :=
      fromPath (Path.Homotopic.Quotient.mk (q.subtypeMk hq))
    obtain ⟨l, hl⟩ := hgen (FundamentalGroup.map D.belowIncl _ (fundamentalGroupMulEquivOfPath w g))
    rw [map_comp_apply] at hl
    have hl' := (D.bijective_map_belowIncl _).1 hl
    refine ⟨FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ D.topBase l, ?_⟩
    show _ = fundamentalGroupMulEquivOfPath v (fromPath (Path.Homotopic.Quotient.mk q))
    have h1 := congrArg (FundamentalGroup.map U (D.topRim D.topBase)) hl'
    rw [map_fundamentalGroupMulEquivOfPath, ← map_comp_apply] at h1
    refine ((map_comp_apply D.top ⟨Subtype.val, continuous_subtype_val⟩ D.topBase l).symm.trans
      h1).trans ?_
    rfl
  have hbox : (FundamentalGroup.map D.boxMap boxBase).range ≤ H := by
    rw [MonoidHom.range_eq_map, ← closure_boxClasses, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, rfl | rfl, rfl⟩
    · -- the meridian
      rw [hmer]
      let s : ↥(D.core)ᶜ := ⟨D.band (1, -1), fun ⟨v, hv⟩ => by
        simpa using congrArg Prod.snd (D.isOpenEmbedding_band.injective hv)⟩
      have : PathConnectedSpace ↥(D.core)ᶜ := isPathConnected_iff_pathConnectedSpace.1 hc
      let γ : Path s D.topBase := PathConnectedSpace.somePath _ _
      have hbT : D.boxMap b = D.top s := by
        rw [D.boxMap_eq_top (by simp [hb]), hb]
        simp [s]
      let topS : Path (D.band (1, 1)) (D.band (1, -1)) :=
        { toFun := fun t => D.band (1, (top' t : ℂ × Circle).1.re)
          continuous_toFun := D.isOpenEmbedding_band.continuous.comp (by fun_prop)
          source' := by rw [top'.source, ha]; simp
          target' := by rw [top'.target, hb]; simp }
      have hts : (top'.map D.boxMap.continuous).cast haT.symm hbT.symm =
          topS.map D.top.continuous := by
        refine Path.ext (funext fun t => ?_)
        show D.boxMap (top' t) = D.top (topS t)
        rw [D.boxMap_eq_top (htop t).1, (htop t).2]
        rfl
      let T : Path (D.top D.topBase) (D.top s) := (top'.map D.boxMap.continuous).cast haT.symm hbT.symm
      let G : Path (D.top s) (D.top D.topBase) := (γ.map continuous_subtype_val).map D.top.continuous
      let P₂ : Path (D.top s) (D.boxMap boxLeft) := (v₂.map D.boxMap.continuous).cast hbT.symm rfl
      let L : Path (D.boxMap boxLeft) D.restBase := low.map D.boxMap.continuous
      have e : FundamentalGroup.map D.boxMap boxBase (fromPath (Path.Homotopic.Quotient.mk
          ((v₁.trans (top'.trans v₂)).trans low))) =
          fromPath (Path.Homotopic.Quotient.mk ((v.trans (T.trans P₂)).trans L)) :=
        congrArg (fun p : Path D.restBase D.restBase => fromPath (Path.Homotopic.Quotient.mk p))
          (Path.ext (funext fun t => by
            show D.boxMap (((v₁.trans (top'.trans v₂)).trans low) t) = _
            simp only [Path.trans_apply, v, T, P₂, L, Path.cast_coe, Path.map_coe, comp_apply]
            split_ifs <;> rfl))
      rw [e]
      have e2 : fromPath (Path.Homotopic.Quotient.mk ((v.trans (T.trans P₂)).trans L)) =
          fromPath (Path.Homotopic.Quotient.mk (v.trans (G.symm.trans (P₂.trans L)))) *
            fromPath (Path.Homotopic.Quotient.mk (v.trans ((T.trans G).trans v.symm))) := by
        rw [mul_def]
        refine congrArg fromPath ?_
        simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.trans_assoc]
        rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk v).symm,
          Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
          ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk G),
          Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
      rw [e2]
      refine mul_mem (hbelow _ ?_) ?_
      · refine Path.trans_mem hvb (Path.trans_mem (Path.symm_mem fun t => ?_)
          (Path.trans_mem (fun t => ?_) fun t => ?_))
        · exact (D.topRim ⟨_, (γ t).2⟩).2
        · exact (D.boxMap_mem_below_iff _).2 ⟨(v₂ t).2.1, Or.inl (hv₂ t).ne⟩
        · exact (D.boxMap_mem_below_iff _).2 (hlow t)
      · refine ⟨fromPath (Path.Homotopic.Quotient.mk (topS.trans (γ.map continuous_subtype_val))), ?_⟩
        show fromPath (Path.Homotopic.Quotient.mk ((topS.trans
            (γ.map continuous_subtype_val)).map D.top.continuous)) =
          fundamentalGroupMulEquivOfPath v
            (fromPath (Path.Homotopic.Quotient.mk (v.trans ((T.trans G).trans v.symm))))
        rw [Path.map_trans, fundamentalGroupMulEquivOfPath_apply, ← hts]
        refine congrArg fromPath ?_
        show Path.Homotopic.Quotient.mk (T.trans G) = _
        simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl]
        rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk v).symm,
          Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    · -- the longitude
      rw [boxLongitude, ← mk_slopePath]
      refine hbelow _ fun t => (D.boxMap_mem_below_iff _).2 ?_
      refine ⟨(boxTorusMap _).2.1, Or.inl ?_⟩
      show ((((1 : Circle) * Circle.exp (2 * Real.pi * (t : ℝ)) ^ (0 : ℤ) : Circle)) : ℂ).re ≠ 0
      simp
  have hH : H = ⊤ := eq_top_of_isOpen_union D.isOpen_below D.isOpen_beside D.below_union_beside
    D.isPathConnected_below D.isPathConnected_beside D.isPathConnected_below_inter_beside
    (w := D.restBase) ⟨(D.boxMap_mem_below_iff _).2 (overlapCircle 1).2, boxBase, rfl⟩ H hbelow
    fun q hq => hbox (by
      let E := D.isEmbedding_boxMap.toHomeomorph
      have hs : E.symm ⟨D.restBase, boxBase, rfl⟩ = boxBase := E.symm_apply_apply boxBase
      let q' : Path boxBase boxBase :=
        { toFun := fun t => E.symm ⟨q t, hq t⟩
          continuous_toFun := E.symm.continuous.comp (q.continuous.subtype_mk hq)
          source' := (congrArg E.symm (Subtype.ext q.source)).trans hs
          target' := (congrArg E.symm (Subtype.ext q.target)).trans hs }
      exact ⟨fromPath (Path.Homotopic.Quotient.mk q'), congrArg fromPath
        (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t =>
          congrArg Subtype.val (E.apply_symm_apply ⟨q t, hq t⟩))))⟩)
  intro y
  obtain ⟨x, rfl⟩ := (fundamentalGroupMulEquivOfPath v).surjective y
  exact (hH ▸ Subgroup.mem_top x : x ∈ H)

/-! ### The group off the circle -/

/-- The lattice read on the box. -/
def boxLattice : CoprodI.LatticeFactor true ≃* FundamentalGroup puncturedBox boxBase :=
  (({ toFun := fun w => (Multiplicative.ofAdd (Multiplicative.toAdd w 0),
        Multiplicative.ofAdd (Multiplicative.toAdd w 1))
      invFun := fun p => Multiplicative.ofAdd ![p.1.toAdd, p.2.toAdd]
      left_inv := fun w => Multiplicative.toAdd.injective (funext fun i => by fin_cases i <;> rfl)
      right_inv := fun p => rfl
      map_mul' := fun a b => rfl } :
    CoprodI.LatticeFactor true ≃* Multiplicative ℤ × Multiplicative ℤ).trans
      (torusEquiv (1 : Circle) (1 : Circle)).symm).trans
        (MulEquiv.ofBijective _ bijective_map_boxTorusMap)

/-- The longitude in the lattice. -/
theorem boxLattice_longitude : boxLattice (Multiplicative.ofAdd ![0, 1]) = boxLongitude := rfl

/-- The longitude as a circle. -/
def boxLongitudeCircle : C(Circle, puncturedBox) :=
  ⟨fun z => ⟨(overlapCircle z).1, overlapBox_subset_puncturedBox (overlapCircle z).2⟩,
    by fun_prop⟩

/-- The circle gives the longitude. -/
theorem map_boxLongitudeCircle :
    FundamentalGroup.map boxLongitudeCircle 1 (circleClass (ContinuousMap.id Circle)) =
      boxLongitude := by
  rw [boxLongitude, ← mk_slopePath]
  refine congrArg (fun q : Path boxBase boxBase => fromPath (Path.Homotopic.Quotient.mk q))
    (Path.ext (funext fun t => Subtype.ext ?_) :
      ((circleLoop (ContinuousMap.id Circle)).map boxLongitudeCircle.continuous : Path boxBase boxBase) =
        (slopePath ((1 : Circle), (1 : Circle)) 0 1).map boxTorusMap.continuous)
  show ((1 : ℂ), Circle.exp (2 * Real.pi * (t : ℝ))) =
    ((((1 : Circle) * Circle.exp (2 * Real.pi * (t : ℝ)) ^ (0 : ℤ) : Circle) : ℂ),
      (1 : Circle) * Circle.exp (2 * Real.pi * (t : ℝ)) ^ (1 : ℤ))
  simp

omit [T2Space Y] [CompactSpace S] in
/-- The circle carries the group of the overlap of the two parts. -/
theorem surjective_map_circle (c : C(Circle, ↥(D.below ∩ D.beside)))
    (hc : ∀ z, (c z : D.Rest) = D.boxMap (boxLongitudeCircle z)) :
    Surjective (FundamentalGroup.map c 1) := by
  let Eo : ↥overlapBox ≃ₜ ↥(D.below ∩ D.beside) :=
    (Topology.IsEmbedding.toHomeomorph
      (D.isEmbedding_boxMap.comp (IsEmbedding.inclusion overlapBox_subset_puncturedBox))).trans
      (Homeomorph.setCongr (by
        rw [D.below_inter_beside]
        ext x
        exact ⟨fun ⟨a, ha⟩ => ⟨_, a.2, ha⟩, fun ⟨a, ha, e⟩ => ⟨⟨a.1, ha⟩, e⟩⟩))
  obtain rfl : c = (Eo : C(↥overlapBox, ↥(D.below ∩ D.beside))).comp overlapCircle :=
    ContinuousMap.ext fun z => Subtype.ext (hc z)
  intro y
  obtain ⟨z, hz⟩ := (map_homeomorph_bijective Eo (overlapCircle 1)).2 y
  obtain ⟨z', rfl⟩ := (bijective_map_overlapCircle 1).2 z
  exact ⟨z', (map_comp_apply _ overlapCircle 1 z').trans hz⟩

/-- A free group of rank two and a lattice glued along a member of a basis and a lattice vector
of a basis give `ℤ² ∗ ℤ`. -/
theorem exists_coprodEquiv {G : Type u} {A B : Type*} [Group G] [Group A] [Group B]
    (e₁ : A ≃* FreeGroup (Fin 2)) (e₂ : B ≃* CoprodI.LatticeFactor true) (i₁ : A →* G)
    (i₂ : B →* G) {a : A} {b : B} (ha : e₁ a = .of 0)
    (hb : e₂ b = Multiplicative.ofAdd ![0, 1]) (hab : i₁ a = i₂ b)
    (hUP : ∀ {H : Type u} [Group H] (f : A →* H) (g : B →* H), f a = g b →
      ∃! h : G →* H, h.comp i₁ = f ∧ h.comp i₂ = g) :
    ∃ Ψ : CoprodI CoprodI.LatticeFactor ≃* G,
      ∀ x, Ψ (CoprodI.of (i := true) x) = i₂ (e₂.symm x) := by
  let free : CoprodI.LatticeFactor false →* G :=
    (zpowersHom _ (i₁ (e₁.symm (.of 1)))).comp (AddMonoidHom.toMultiplicative
      (Pi.evalAddMonoidHom (fun _ : Fin (Bool.toNat false + 1) => ℤ) 0))
  let back : CoprodI CoprodI.LatticeFactor →* G :=
    CoprodI.lift fun s => match s with
      | true => i₂.comp e₂.symm.toMonoidHom
      | false => free
  let f₀ : FreeGroup (Fin 2) →* CoprodI CoprodI.LatticeFactor := FreeGroup.lift
    ![CoprodI.of (i := true) (Multiplicative.ofAdd ![0, 1]),
      CoprodI.of (i := false) (Multiplicative.ofAdd ![1])]
  let up : CoprodI CoprodI.LatticeFactor ≃* ULift.{u} (CoprodI CoprodI.LatticeFactor) :=
    MulEquiv.ulift.symm
  obtain ⟨h, ⟨hh₁, hh₂⟩, -⟩ := hUP ((up.toMonoidHom.comp f₀).comp e₁.toMonoidHom)
    ((up.toMonoidHom.comp (CoprodI.of (i := true))).comp e₂.toMonoidHom) (by simp [f₀, ha, hb])
  obtain ⟨_, -, huniq⟩ := hUP i₁ i₂ hab
  let there : G →* CoprodI CoprodI.LatticeFactor := up.symm.toMonoidHom.comp h
  have hth₁ : ∀ x, there (i₁ x) = f₀ (e₁ x) := fun x => by
    show up.symm ((h.comp i₁) x) = _
    rw [hh₁]
    simp
  have hth₂ : ∀ x, there (i₂ x) = CoprodI.of (i := true) (e₂ x) := fun x => by
    show up.symm ((h.comp i₂) x) = _
    rw [hh₂]
    simp
  have hback₀ : back.comp f₀ = i₁.comp e₁.symm.toMonoidHom := FreeGroup.ext_hom _ _ fun i => by
    fin_cases i
    · show back (f₀ (.of 0)) = i₁ (e₁.symm (.of 0))
      rw [show e₁.symm (.of 0) = a by rw [← ha, e₁.symm_apply_apply], hab]
      simp only [f₀, back, FreeGroup.lift_apply_of, Matrix.cons_val_zero, CoprodI.lift_of,
        MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      rw [← hb, e₂.symm_apply_apply]
    · simp [f₀, back, free]
  have hret : back.comp there = MonoidHom.id G := by
    refine (huniq _ ⟨?_, ?_⟩).trans (huniq _ ⟨MonoidHom.id_comp _, MonoidHom.id_comp _⟩).symm
    · ext x
      show back (there (i₁ x)) = _
      rw [hth₁, ← MonoidHom.comp_apply back f₀, hback₀]
      simp
    · ext x
      show back (there (i₂ x)) = _
      rw [hth₂]
      simp [back]
  have hsec : there.comp back = MonoidHom.id _ := by
    refine CoprodI.ext_hom _ _ fun s => MonoidHom.ext fun x => ?_
    cases s
    · have hx : x = (Multiplicative.ofAdd ![(1 : ℤ)] : CoprodI.LatticeFactor false) ^
          Multiplicative.toAdd x 0 :=
        Multiplicative.toAdd.injective (funext fun i => by fin_cases i; simp)
      rw [hx, map_zpow, map_zpow]
      congr 1
      simp [back, free, hth₁, f₀]
    · simp [back, hth₂]
  exact ⟨MonoidHom.toMulEquiv back there hsec hret, fun x => by simp [back]⟩

/-- **The group off the circle is `ℤ² ∗ ℤ`**, when the circle is a member of a basis. -/
theorem exists_latticeEquiv [PathConnectedSpace Y]
    (e : FundamentalGroup Y (D.restBase : Y) ≃* FreeGroup (Fin 2))
    (he : e (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(D.Rest, Y)) D.restBase
      (FundamentalGroup.map D.boxMap boxBase boxLongitude)) = .of 0) :
    ∃ Ψ : CoprodI CoprodI.LatticeFactor ≃* FundamentalGroup D.Rest D.restBase,
      ∀ x, Ψ (CoprodI.of (i := true) x) =
        FundamentalGroup.map D.boxMap boxBase (boxLattice x) := by
  have hb0 : D.restBase ∈ D.below := (D.boxMap_mem_below_iff _).2 (overlapCircle 1).2
  have hb1 : D.restBase ∈ D.beside := ⟨boxBase, rfl⟩
  let E : ↥puncturedBox ≃ₜ ↥D.beside := D.isEmbedding_boxMap.toHomeomorph
  let e₁ : FundamentalGroup D.below ⟨D.restBase, hb0⟩ ≃* FreeGroup (Fin 2) :=
    (MulEquiv.ofBijective _ (D.bijective_map_belowIncl ⟨D.restBase, hb0⟩)).trans e
  let e₂ : FundamentalGroup D.beside ⟨D.restBase, hb1⟩ ≃* CoprodI.LatticeFactor true :=
    (boxLattice.trans (MulEquiv.ofBijective
      (FundamentalGroup.map (E : C(puncturedBox, D.beside)) boxBase)
      (map_homeomorph_bijective E boxBase))).symm
  let c : C(Circle, ↥(D.below ∩ D.beside)) :=
    ⟨fun z => ⟨D.boxMap (boxLongitudeCircle z),
      (D.boxMap_mem_below_iff _).2 (overlapCircle z).2, _, rfl⟩, by fun_prop⟩
  let c₁ : C(Circle, D.below) := (ContinuousMap.inclusion inter_subset_left).comp c
  let c₂ : C(Circle, D.beside) := (ContinuousMap.inclusion inter_subset_right).comp c
  let gen : FundamentalGroup Circle 1 := circleClass (ContinuousMap.id Circle)
  have hgen : ∀ z : FundamentalGroup Circle 1, ∃ n : ℤ, z = gen ^ n := fun z =>
    ⟨(Circle.fundamentalGroupEquiv 1 z).toAdd, (Circle.fundamentalGroupEquiv 1).injective (by
      refine Eq.trans ?_ (map_zpow _ gen _).symm
      rw [show Circle.fundamentalGroupEquiv 1 gen = Multiplicative.ofAdd 1 from
        Circle.fundamentalGroupEquiv_circleClass_id, ← ofAdd_zsmul, zsmul_one, Int.cast_id,
        ofAdd_toAdd])⟩
  let a : FundamentalGroup D.below ⟨D.restBase, hb0⟩ := FundamentalGroup.map c₁ 1 gen
  let b : FundamentalGroup D.beside ⟨D.restBase, hb1⟩ := FundamentalGroup.map c₂ 1 gen
  let i₁ : C(D.below, D.Rest) := ⟨Subtype.val, continuous_subtype_val⟩
  let i₂ : C(D.beside, D.Rest) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨Ψ, hΨ⟩ := exists_coprodEquiv e₁ e₂ (FundamentalGroup.map i₁ ⟨D.restBase, hb0⟩)
    (FundamentalGroup.map i₂ ⟨D.restBase, hb1⟩) (a := a) (b := b)
    (by
      rw [← he, ← map_boxLongitudeCircle]
      exact congrArg e ((map_comp_apply D.belowIncl c₁ 1 gen).symm.trans
        ((map_comp_apply (⟨Subtype.val, continuous_subtype_val⟩ : C(D.Rest, Y))
          (D.boxMap.comp boxLongitudeCircle) 1 gen).trans (congrArg _
            (map_comp_apply D.boxMap boxLongitudeCircle 1 gen)))))
    (e₂.symm.injective ((e₂.symm_apply_apply b).trans
      ((map_comp_apply (E : C(puncturedBox, D.beside)) boxLongitudeCircle 1 gen).trans
        (congrArg _ (map_boxLongitudeCircle.trans boxLattice_longitude.symm)))))
    ((map_comp_apply i₁ c₁ 1 gen).symm.trans (map_comp_apply i₂ c₂ 1 gen))
    (fun f g hfg => existsUnique_monoidHom_of_isOpen_union D.isOpen_below D.isOpen_beside
      D.below_union_beside D.isPathConnected_below D.isPathConnected_beside
      D.isPathConnected_below_inter_beside hb0 hb1 f g fun y => by
        obtain ⟨z, rfl⟩ := D.surjective_map_circle c (fun _ => rfl) y
        obtain ⟨n, rfl⟩ := hgen z
        exact (congrArg f ((map_comp_apply _ c 1 _).symm.trans (map_zpow _ gen n))).trans
          (((map_zpow f a n).trans (congrArg (· ^ n) hfg)).trans
            ((map_zpow g b n).symm.trans
              (congrArg g ((map_comp_apply _ c 1 _).symm.trans (map_zpow _ gen n))).symm)))
  refine ⟨Ψ, fun x => (hΨ x).trans ?_⟩
  show FundamentalGroup.map _ _ (FundamentalGroup.map (E : C(puncturedBox, D.beside)) boxBase
    (boxLattice x)) = _
  rw [← map_comp_apply]
  rfl

end CollarBand

end Manifold3.SeifertIsotopy

end
