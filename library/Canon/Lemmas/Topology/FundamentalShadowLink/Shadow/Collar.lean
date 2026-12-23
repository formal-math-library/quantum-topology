/-
Open parts of the thickening of a fundamental shadow link.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Wedge

/-!
# Collars of the facets

The thickening of a fundamental shadow link is covered by open parts of wedges and of thick blocks:
the thick blocks without their facets, and for each edge of the graph a collar on both sides of the
facet where two blocks are glued.

## Main results

* `FundamentalShadowLink.isOpenEmbedding_inner`: the blocks without their facets.
* `FundamentalShadowLink.isOpenEmbedding_collar`: the collars.
-/

noncomputable section

open Set Topology
open Checks.ShadowLinkBlocks

/-- Two closed parts of a space that are embedded as open sets and then glued along their
intersection give an open embedding of the space. -/
theorem Topology.isOpenEmbedding_of_two_sides {X Y M : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace M] {q : X → Y} (hq : IsQuotientMap q) {A B : Set M}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ) {a : A → X} {b : B → X}
    (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b) (hab : ∀ m n, a m ≠ b n) {c : M → Y}
    (hca : ∀ m, c m.1 = q (a m)) (hcb : ∀ m, c m.1 = q (b m))
    (hfib : ∀ m x, q x = c m → (∃ h, x = a ⟨m, h⟩) ∨ ∃ h, x = b ⟨m, h⟩) : IsOpenEmbedding c := by
  have hcont : Continuous c := by
    rw [← continuousOn_univ, ← hAB]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (hq.continuous.comp ha.continuous).congr fun m => (hca m).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (hq.continuous.comp hb.continuous).congr fun m => (hcb m).symm
  refine .of_continuous_injective_isOpenMap hcont (fun m n h => ?_) fun U hU => ?_
  · rcases hAB ▸ mem_univ m with hm | hm
    · rcases hfib n (a ⟨m, hm⟩) ((hca ⟨m, hm⟩).symm.trans h) with ⟨hn, e⟩ | ⟨hn, e⟩
      · exact congrArg Subtype.val (ha.injective e)
      · exact absurd e (hab _ _)
    · rcases hfib n (b ⟨m, hm⟩) ((hcb ⟨m, hm⟩).symm.trans h) with ⟨hn, e⟩ | ⟨hn, e⟩
      · exact absurd e.symm (hab _ _)
      · exact congrArg Subtype.val (hb.injective e)
  · have : q ⁻¹' (c '' U) = a '' (Subtype.val ⁻¹' U) ∪ b '' (Subtype.val ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨m, hm, h⟩
        rcases hfib m x h.symm with ⟨h, rfl⟩ | ⟨h, rfl⟩
        exacts [Or.inl ⟨_, hm, rfl⟩, Or.inr ⟨_, hm, rfl⟩]
      · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
        exacts [⟨m, hm, hca m⟩, ⟨m, hm, hcb m⟩]
    rw [← hq.isOpen_preimage, this]
    exact (ha.isOpenMap _ (hU.preimage continuous_subtype_val)).union
      (hb.isOpenMap _ (hU.preimage continuous_subtype_val))

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- Open parts of a thick block away from the facets are open in the thickening. -/
theorem isOpenEmbedding_inner (v : Fin g) {U : Set ThickBlock} (hU : IsOpen U)
    (h : ∀ x ∈ U, ∀ i, x.1.1.1 i < 2 / 3) :
    IsOpenEmbedding fun x : U => Quot.mk D.ThickGlued (v, x.1) := by
  have hfib (x : U) (y : Fin g × ThickBlock)
      (hxy : Quot.mk D.ThickGlued (v, x.1) = Quot.mk D.ThickGlued y) : (v, x.1) = y := by
    rcases D.mk_thick_eq_iff.1 hxy with hxy | ⟨i, hi, -⟩
    exacts [hxy, absurd hi (h x x.2 i).ne]
  refine .of_continuous_injective_isOpenMap (continuous_quot_mk.comp (continuous_const.prodMk
    continuous_subtype_val)) (fun x y h => Subtype.ext (Prod.ext_iff.1 (hfib x _ h)).2)
    fun V hV => isQuotientMap_quot_mk.isOpen_preimage.1 ?_
  have : Quot.mk D.ThickGlued ⁻¹' ((fun x : U => Quot.mk D.ThickGlued (v, x.1)) '' V) =
      {v} ×ˢ (Subtype.val '' V) := by
    ext y
    constructor
    · rintro ⟨x, hx, h⟩
      obtain rfl := hfib x y h
      exact ⟨rfl, x, hx, rfl⟩
    · obtain ⟨w, y⟩ := y
      rintro ⟨rfl, x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [this]
  exact (isOpen_discrete _).prod (hU.isOpenMap_subtype_val _ hV)

/-- The part of the wedge around the facets. -/
def Belt : Type := {m : Wedge // 2 / 9 < m.sum ∧ m.sum < 1 / 2}

instance : TopologicalSpace Belt := inferInstanceAs (TopologicalSpace {_m : Wedge // _})

namespace Belt

/-- The sum on the other side of the facet. -/
theorem sum_scale_inv {m : Wedge} (h : 0 < m.sum) :
    (m.scale (inv_nonneg.2 (by positivity : 0 ≤ 9 * m.sum ^ 2))).sum = (9 * m.sum)⁻¹ := by
  rw [Wedge.sum_scale]
  field_simp

/-- The reflection of the belt in the facet: it keeps the ratios of the coordinates. -/
def reflect (m : Belt) : Belt :=
  ⟨m.1.scale (inv_nonneg.2 (by positivity : 0 ≤ 9 * m.1.sum ^ 2)), by
    have h0 : 0 < m.1.sum := lt_trans (by norm_num) m.2.1
    rw [sum_scale_inv h0]
    exact ⟨(lt_inv_comm₀ (by norm_num) (by positivity)).2 (by linarith [m.2.2]),
      (inv_lt_comm₀ (by positivity) (by norm_num)).2 (by linarith [m.2.1])⟩⟩

/-- The sum on the other side of the facet. -/
theorem sum_reflect (m : Belt) : m.reflect.1.sum = (9 * m.1.sum)⁻¹ :=
  sum_scale_inv (lt_trans (by norm_num) m.2.1)

/-- The sum is positive. -/
theorem sum_pos (m : Belt) : 0 < m.1.sum := lt_trans (by norm_num) m.2.1

/-- Reflecting twice is the identity. -/
theorem reflect_reflect (m : Belt) : m.reflect.reflect = m := by
  have h0 := m.sum_pos
  have h : (9 * m.reflect.1.sum ^ 2)⁻¹ * (9 * m.1.sum ^ 2)⁻¹ = 1 := by
    rw [sum_reflect]
    field_simp
  refine Subtype.ext (Subtype.ext (Prod.ext (funext fun k => ?_) ?_))
  · show (9 * m.reflect.1.sum ^ 2)⁻¹ * ((9 * m.1.sum ^ 2)⁻¹ * m.1.1.1 k) = m.1.1.1 k
    rw [← mul_assoc, h, one_mul]
  · show (9 * m.reflect.1.sum ^ 2)⁻¹ * ((9 * m.1.sum ^ 2)⁻¹ * m.1.1.2) = m.1.1.2
    rw [← mul_assoc, h, one_mul]

/-- The reflection is continuous. -/
theorem continuous_reflect : Continuous reflect := by
  have h : Continuous fun m : Belt => (9 * m.1.sum ^ 2)⁻¹ :=
    (continuous_const.mul ((Wedge.continuous_sum.comp continuous_subtype_val).pow 2)).inv₀
      fun m => (mul_pos (by norm_num) (pow_pos (sum_pos m) 2)).ne'
  exact Continuous.subtype_mk (Continuous.subtype_mk ((continuous_pi fun k =>
    h.mul ((Wedge.continuous_coord k).comp continuous_subtype_val)).prodMk
      (h.mul (Wedge.continuous_height.comp continuous_subtype_val))) _) _

/-- The points on one side of the facet lie in a thick block. -/
theorem isSide {m : Belt} (h : 1 / 3 ≤ m.1.sum) : m.1.IsSide := by
  have hle (k : Fin 3) : m.1.1.1 k ≤ m.1.sum := by
    refine Finset.single_le_sum (f := m.1.1.1) (fun j _ => ?_) (Finset.mem_univ k)
    exact (abs_nonneg _).trans (m.1.2 j)
  refine ⟨h, ?_, fun k => ?_⟩
  · have := (m.1.2 0).trans (hle 0)
    linarith [m.2.2]
  · linarith [hle k, m.2.2]

/-- The side of the facet that lies in the first block. -/
def upper : Set Belt := {m | 1 / 3 ≤ m.1.sum}

/-- The reflection exchanges the sides. -/
theorem reflect_mem_upper_iff {m : Belt} : m.reflect ∈ upper ↔ m.1.sum ≤ 1 / 3 := by
  show 1 / 3 ≤ m.reflect.1.sum ↔ _
  rw [sum_reflect, le_inv_comm₀ (by norm_num) (mul_pos (by norm_num) m.sum_pos)]
  constructor <;> intro h <;> linarith

/-- On the facet the reflection is the identity. -/
theorem reflect_eq_self {m : Belt} (h : m.1.sum = 1 / 3) : m.reflect = m := by
  have h0 : (9 * m.1.sum ^ 2)⁻¹ = 1 := by rw [h]; norm_num
  refine Subtype.ext (Subtype.ext (Prod.ext (funext fun k => ?_) ?_))
  · show (9 * m.1.sum ^ 2)⁻¹ * m.1.1.1 k = m.1.1.1 k
    rw [h0, one_mul]
  · show (9 * m.1.sum ^ 2)⁻¹ * m.1.1.2 = m.1.1.2
    rw [h0, one_mul]

/-- The side of the facet that lies in the other block. -/
def lower : Set Belt := {m | m.1.sum ≤ 1 / 3}

/-- The reflection of the lower side onto the upper one. -/
def reflectHomeo : lower ≃ₜ upper :=
  Homeomorph.subtype ⟨⟨reflect, reflect, reflect_reflect, reflect_reflect⟩, continuous_reflect,
    continuous_reflect⟩ fun _ => reflect_mem_upper_iff.symm

end Belt

/-- The points of a thick block near a facet. -/
def cornerPoint (i : Fin 4) (m : Belt.upper) : ThickBlock :=
  (Wedge.sideHomeo i).symm ⟨m.1.1, Belt.isSide m.2⟩

/-- The coordinates other than the `i`th. -/
theorem ofThick_cornerPoint (i : Fin 4) (m : Belt.upper) :
    Wedge.ofThick i (cornerPoint i m) = m.1.1 :=
  congrArg Subtype.val ((Wedge.sideHomeo i).apply_symm_apply ⟨m.1.1, Belt.isSide m.2⟩)

/-- The coordinate of the facet. -/
theorem cornerPoint_apply_same (i : Fin 4) (m : Belt.upper) :
    (cornerPoint i m).1.1.1 i = 1 - m.1.1.sum := by
  rw [← ofThick_cornerPoint i m, Wedge.sum_ofThick, sub_sub_cancel]

/-- These are the points whose coordinate exceeds `1 / 2`. -/
theorem range_cornerPoint (i : Fin 4) : range (cornerPoint i) = {x | 1 / 2 < x.1.1.1 i} := by
  ext x
  constructor
  · rintro ⟨m, rfl⟩
    show 1 / 2 < (cornerPoint i m).1.1.1 i
    rw [cornerPoint_apply_same]
    linarith [m.1.2.2]
  · intro hx
    have h := Wedge.sum_ofThick i x
    have h1 := (x.1.1.2.1 i).2
    have h2 : 1 / 2 < x.1.1.1 i := hx
    refine ⟨⟨⟨Wedge.ofThick i x, ?_⟩, ?_⟩, (Wedge.sideHomeo i).symm_apply_apply x⟩
    · rw [h]; constructor <;> linarith
    · show 1 / 3 ≤ (Wedge.ofThick i x).sum
      rw [h]; linarith

/-- The points near a facet are an open part of the block. -/
theorem isOpenEmbedding_cornerPoint (i : Fin 4) : IsOpenEmbedding (cornerPoint i) := by
  have h1 : Continuous fun m : Belt.upper => m.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  have h2 : IsEmbedding fun m : Belt.upper =>
      (⟨m.1.1, Belt.isSide m.2⟩ : {m : Wedge // m.IsSide}) :=
    .of_comp (h1.subtype_mk _) continuous_subtype_val
      (show IsEmbedding fun m : Belt.upper => m.1.1 from
        IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  refine ⟨(Wedge.sideHomeo i).symm.isEmbedding.comp h2, ?_⟩
  · rw [range_cornerPoint]
    exact isOpen_lt continuous_const ((continuous_coord i).comp
      (continuous_fst.comp continuous_subtype_val))

/-- Crossing a facet is an open embedding of a block. -/
theorem isOpenEmbedding_acrossFacet (v : Fin g) (i : Fin 4) :
    IsOpenEmbedding fun x : ThickBlock => D.acrossFacet (v, x) i := by
  have hl : Function.LeftInverse (fun y => (D.acrossFacet y (D.gluing (v, i) i)).2)
      fun x : ThickBlock => D.acrossFacet (v, x) i := fun x =>
    (Prod.ext_iff.1 (D.acrossFacet_acrossFacet (v, x) i)).2
  refine ⟨.of_leftInverse hl (continuous_snd.comp (D.continuous_acrossFacet _))
    ((D.continuous_acrossFacet i).comp (continuous_const.prodMk continuous_id)), ?_⟩
  have : range (fun x : ThickBlock => D.acrossFacet (v, x) i) =
      Prod.fst ⁻¹' {(D.partner (v, i)).1} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      rfl
    · obtain ⟨w, y⟩ := y
      rintro rfl
      have h1 : ((D.partner (v, i)).1, D.gluing (v, i) i) = D.partner (v, i) :=
        Prod.ext rfl (D.gluing_apply (v, i))
      have h2 := D.acrossFacet_acrossFacet ((D.partner (v, i)).1, y) (D.gluing (v, i) i)
      have h3 : D.gluing ((D.partner (v, i)).1, D.gluing (v, i) i) (D.gluing (v, i) i) = i := by
        rw [h1, D.gluing_partner, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      have h4 : (D.acrossFacet ((D.partner (v, i)).1, y) (D.gluing (v, i) i)).1 = v := by
        show (D.partner ((D.partner (v, i)).1, D.gluing (v, i) i)).1 = v
        rw [h1, D.partner_partner]
      refine ⟨(D.acrossFacet ((D.partner (v, i)).1, y) (D.gluing (v, i) i)).2, ?_⟩
      rw [h3] at h2
      have h5 : (v, (D.acrossFacet ((D.partner (v, i)).1, y) (D.gluing (v, i) i)).2) =
          D.acrossFacet ((D.partner (v, i)).1, y) (D.gluing (v, i) i) := Prod.ext h4.symm rfl
      exact (congrArg (fun z => D.acrossFacet z i) h5).trans h2
  rw [this]
  exact (isOpen_discrete _).preimage continuous_fst

/-- The coordinate of the facet exceeds `1 / 2`. -/
theorem half_lt_cornerPoint (i : Fin 4) (m : Belt.upper) : 1 / 2 < (cornerPoint i m).1.1.1 i :=
  (range_cornerPoint i).le (mem_range_self m)

/-- Only one coordinate can exceed `1 / 2`. -/
theorem eq_of_half_lt (q : Block) {i j : Fin 4} (hi : 1 / 2 < q.1 i) (hj : 1 / 2 < q.1 j) :
    i = j := by
  by_contra h
  have := Finset.add_le_sum (fun k _ => (q.2.1 k).1) (Finset.mem_univ i) (Finset.mem_univ j) h
  rw [q.2.2] at this
  linarith

/-- The collar on both sides of the facet at an end of an edge of the graph. -/
def collar (e : Fin g × Fin 4) (m : Belt) : D.Thickening :=
  if h : 1 / 3 ≤ m.1.sum then Quot.mk D.ThickGlued (e.1, cornerPoint e.2 ⟨m, h⟩)
  else Quot.mk D.ThickGlued (D.acrossFacet
    (e.1, cornerPoint e.2 (Belt.reflectHomeo ⟨m, (not_le.1 h).le⟩)) e.2)

/-- The collar on the lower side. -/
theorem collar_of_le (e : Fin g × Fin 4) (m : Belt.lower) : D.collar e m = Quot.mk D.ThickGlued
    (D.acrossFacet (e.1, cornerPoint e.2 (Belt.reflectHomeo m)) e.2) := by
  by_cases h : 1 / 3 ≤ m.1.1.sum
  · have h1 : m.1.1.sum = 1 / 3 := le_antisymm m.2 h
    have h2 : Belt.reflectHomeo m = ⟨m, h⟩ := Subtype.ext (Belt.reflect_eq_self h1)
    rw [h2]
    refine (dif_pos h).trans (Quot.sound ⟨e.2, ?_, rfl⟩)
    show (cornerPoint e.2 ⟨m, h⟩).1.1.1 e.2 = 2 / 3
    rw [cornerPoint_apply_same, h1]
    norm_num
  · exact dif_neg h

/-- **The collars are open** in the thickening. -/
theorem isOpenEmbedding_collar (e : Fin g × Fin 4) : IsOpenEmbedding (D.collar e) := by
  obtain ⟨v, i⟩ := e
  have hv : IsOpenEmbedding (Prod.mk v : ThickBlock → Fin g × ThickBlock) := by
    refine ⟨isEmbedding_prodMkRight v, ?_⟩
    have : range (Prod.mk v : ThickBlock → Fin g × ThickBlock) = Prod.fst ⁻¹' {v} := by
      ext ⟨w, y⟩
      simp [eq_comm]
    rw [this]
    exact (isOpen_discrete _).preimage continuous_fst
  have hsum : Continuous fun m : Belt => m.1.sum :=
    Wedge.continuous_sum.comp continuous_subtype_val
  have hcollar (m : Belt.upper) :
      D.collar (v, i) m = Quot.mk D.ThickGlued (v, cornerPoint i m) := dif_pos m.2
  refine Topology.isOpenEmbedding_of_two_sides (A := Belt.upper) (B := Belt.lower)
    isQuotientMap_quot_mk (isClosed_le continuous_const hsum) (isClosed_le hsum continuous_const)
    (eq_univ_of_forall fun m => le_total (1 / 3) m.1.sum) (hv.comp (isOpenEmbedding_cornerPoint i))
    (((D.isOpenEmbedding_acrossFacet v i).comp (isOpenEmbedding_cornerPoint i)).comp
      Belt.reflectHomeo.isOpenEmbedding) (fun m n h => ?_) hcollar (D.collar_of_le (v, i))
    fun m x h => ?_
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h3 : 1 / 2 < (cornerPoint i m).1.1.1 (D.gluing (v, i) i) := by
      have h4 : cornerPoint i m = (D.acrossFacet (v, cornerPoint i (Belt.reflectHomeo n)) i).2 := h2
      rw [h4]
      simpa [acrossFacet, permBlock] using half_lt_cornerPoint i (Belt.reflectHomeo n)
    refine D.partner_ne (v, i) (Prod.ext h1.symm ?_)
    rw [← D.gluing_apply]
    exact eq_of_half_lt _ h3 (half_lt_cornerPoint i m)
  · have hglue (k : Belt.upper) (j : Fin 4) (hj : (cornerPoint i k).1.1.1 j = 2 / 3) :
        j = i ∧ k.1.1.sum = 1 / 3 := by
      obtain rfl : j = i :=
        eq_of_half_lt _ (by rw [hj]; norm_num) (half_lt_cornerPoint i k)
      rw [cornerPoint_apply_same] at hj
      exact ⟨rfl, by linarith⟩
    by_cases hm : m ∈ Belt.upper
    · rw [hcollar ⟨m, hm⟩] at h
      rcases D.mk_thick_eq_iff.1 h.symm with h | ⟨j, hj, h⟩
      · exact Or.inl ⟨hm, h.symm⟩
      · obtain ⟨rfl, h1⟩ := hglue ⟨m, hm⟩ j hj
        refine Or.inr ⟨h1.le, h.symm.trans ?_⟩
        have h2 : Belt.reflectHomeo ⟨m, h1.le⟩ = ⟨m, hm⟩ := Subtype.ext (Belt.reflect_eq_self h1)
        show _ = D.acrossFacet (v, cornerPoint j (Belt.reflectHomeo ⟨m, h1.le⟩)) j
        rw [h2]
    · have hm' : m.1.sum ≤ 1 / 3 := (not_le.1 hm).le
      rw [D.collar_of_le (v, i) ⟨m, hm'⟩] at h
      rcases D.mk_thick_eq_iff.1 h.symm with h | ⟨j, hj, h⟩
      · exact Or.inr ⟨hm', h.symm⟩
      · obtain ⟨h1, h2⟩ := hglue (Belt.reflectHomeo ⟨m, hm'⟩) ((D.gluing (v, i)).symm j) hj
        have h3 : (9 * m.1.sum)⁻¹ = 1 / 3 := (Belt.sum_reflect m).symm.trans h2
        refine absurd ?_ hm
        show 1 / 3 ≤ m.1.sum
        have h4 := m.sum_pos
        field_simp at h3
        linarith

end FundamentalShadowLink
