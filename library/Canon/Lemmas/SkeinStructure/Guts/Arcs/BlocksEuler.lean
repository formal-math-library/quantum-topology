/-
The Euler characteristic of blocks glued along rectangles.
-/
import Canon.Lemmas.SingularHomology.EulerCover
import Canon.Lemmas.SkeinStructure.Guts.Arcs.RimCaps
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The Euler characteristic of blocks

A union of `b` blocks glued along `k` pairs of rectangles has Euler characteristic `b - k`.  It is
covered by the blocks without their rectangles and by thickenings of the rectangles into convex
neighbourhoods of the arcs: all of these are contractible, and so is each of the `2k` pieces in
which they meet.

## Main result

* `SkeinStructure.Guts.Blocks.eulerCharacteristic_eq`: the count.
-/

open Set Topology Metric AlgebraicTopology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- A part of the closed disc that contains the open disc is convex, and so is its part in a
convex set. -/
theorem convex_inter_of_ball_subset {N T : Set ℂ} (hN : Convex ℝ N) (hT : T ⊆ closedBall 0 1)
    (hb : ball (0 : ℂ) 1 ⊆ T) : Convex ℝ (N ∩ T) := by
  intro x hx y hy u v hu hv huv
  refine ⟨hN hx.1 hy.1 hu hv huv, ?_⟩
  rcases eq_or_ne x y with rfl | hne
  · rw [← add_smul, huv, one_smul]
    exact hx.2
  rcases hu.eq_or_lt with rfl | hu
  · obtain rfl : v = 1 := by linarith
    simpa using hy.2
  rcases hv.eq_or_lt with rfl | hv
  · obtain rfl : u = 1 := by linarith
    simpa using hx.2
  apply hb
  rw [← interior_closedBall (0 : ℂ) one_ne_zero]
  exact strictConvex_closedBall ℝ (0 : ℂ) 1 (hT hx.2) (hT hy.2) hne hu hv huv

/-- A continuous map of a compact space to a Hausdorff space carries a saturated contractible
part on which it is injective to a contractible one. -/
theorem contractibleSpace_image {A Y : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace Y] [T2Space Y] (f : C(A, Y)) {S : Set A} (hsat : f ⁻¹' (f '' S) = S)
    (hinj : InjOn f S) [ContractibleSpace S] : ContractibleSpace ↥(f '' S) := by
  have hcl : IsClosedMap ((f '' S).restrictPreimage f) :=
    IsClosedMap.restrictPreimage f.continuous.isClosedMap _
  have hbij : Function.Bijective ((f '' S).restrictPreimage f) := by
    refine ⟨fun x y h => Subtype.ext (hinj (hsat.subset x.2) (hsat.subset y.2)
      (congrArg Subtype.val h)), ?_⟩
    rintro ⟨_, a, ha, rfl⟩
    exact ⟨⟨a, a, ha, rfl⟩, rfl⟩
  let e : ↥S ≃ₜ ↥(f '' S) := (Homeomorph.setCongr hsat.symm).trans
    (isHomeomorph_iff_continuous_isClosedMap_bijective.2
      ⟨f.continuous.restrictPreimage, hcl, hbij⟩).homeomorph
  exact e.symm.toHomotopyEquiv.contractibleSpace

/-- The part of the cylinder over a convex part of the disc is contractible. -/
theorem contractibleSpace_over {T : Set (closedBall (0 : ℂ) 1)}
    (hT : Convex ℝ (Subtype.val '' T)) (hne : T.Nonempty) :
    ContractibleSpace ↥{p : closedBall (0 : ℂ) 1 × I | p.1 ∈ T} := by
  let φ : closedBall (0 : ℂ) 1 × I → ℂ × ℝ := Prod.map Subtype.val Subtype.val
  have hφ : IsEmbedding φ := IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  have himg : φ '' {p | p.1 ∈ T} = (Subtype.val '' T) ×ˢ Icc (0 : ℝ) 1 := by
    ext ⟨z, s⟩
    constructor
    · rintro ⟨p, hp, h⟩
      exact h ▸ ⟨mem_image_of_mem _ hp, p.2.2⟩
    · rintro ⟨⟨w, hw, rfl⟩, hs⟩
      exact ⟨(w, ⟨s, hs⟩), hw, rfl⟩
  have : ContractibleSpace ↥((Subtype.val '' T) ×ˢ Icc (0 : ℝ) 1) :=
    (hT.prod (convex_Icc 0 1)).contractibleSpace
      ((hne.image _).prod (nonempty_Icc.2 zero_le_one))
  exact ((hφ.homeomorphImage _).trans (Homeomorph.setCongr himg)).toHomotopyEquiv.contractibleSpace

namespace Blocks

variable {X : Type} [TopologicalSpace X] {P W : Set X} {b k : ℕ} (B : Blocks P W b k)

/-- A block as a map into the union. -/
def blockMap (r : Fin b) : C(closedBall (0 : ℂ) 1 × I, ↥W) :=
  ⟨fun p => ⟨B.block r p, B.iUnion_range.subset (mem_iUnion_of_mem r (mem_range_self p))⟩,
    (B.block r).continuous.subtype_mk _⟩

/-- All blocks together. -/
def cover : C(Fin b × (closedBall (0 : ℂ) 1 × I), ↥W) :=
  ⟨fun q => B.blockMap q.1 q.2,
    continuous_prod_of_discrete_left.2 fun r => (B.blockMap r).continuous⟩

/-- The blocks cover the union. -/
theorem surjective_cover : Function.Surjective B.cover := fun w => by
  obtain ⟨r, p, hp⟩ := mem_iUnion.1 (B.iUnion_range.symm.subset w.2)
  exact ⟨(r, p), Subtype.ext hp⟩

/-- A part of the union is open when it is open in every block. -/
theorem isOpen_of_forall [T2Space X] {U : Set ↥W} (h : ∀ r, IsOpen (B.blockMap r ⁻¹' U)) :
    IsOpen U := by
  rw [← (IsClosedMap.isQuotientMap B.cover.continuous.isClosedMap B.cover.continuous
    B.surjective_cover).isOpen_preimage]
  have : B.cover ⁻¹' U = ⋃ r, {r} ×ˢ (B.blockMap r ⁻¹' U) := by
    ext ⟨r, p⟩
    simp [cover]
  rw [this]
  exact isOpen_iUnion fun r => (isOpen_discrete _).prod (h r)

/-- The part of a block outside its closed arcs. -/
def core (r : Fin b) : Set (closedBall (0 : ℂ) 1) :=
  {z | ∀ j, B.owner j = r → z ∉ range (B.arc j)}

/-- The arcs are closed. -/
theorem isOpen_core (r : Fin b) : IsOpen (B.core r) := by
  have : B.core r = (⋃ j ∈ {j | B.owner j = r}, range (B.arc j))ᶜ := by
    ext z
    simp [core]
  rw [this]
  exact ((toFinite _).isClosed_biUnion fun j _ =>
    (isCompact_range (continuous_rimArc _ _)).isClosed).isOpen_compl

/-- The open disc is in every core. -/
theorem mem_core_of_norm_lt {r : Fin b} {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ < 1) :
    z ∈ B.core r := by
  rintro j - ⟨t, rfl⟩
  exact (lt_irrefl (1 : ℝ)) (lt_of_eq_of_lt (Circle.norm_coe _).symm hz)

/-- A point over a core has no other name. -/
theorem eq_of_mem_core {r r' : Fin b} {p p' : closedBall (0 : ℂ) 1 × I} (hp : p.1 ∈ B.core r)
    (h : B.blockMap r p = B.blockMap r' p') : r = r' ∧ p = p' := by
  rcases B.eq_of_block_eq r r' p p' (congrArg Subtype.val h) with h | ⟨j, t, hr, hp1, -⟩
  · exact h
  · exact absurd ⟨t, hp1.symm⟩ (hp j hr.symm)

/-- Two names of one point are equal or on the two arcs of a pair. -/
theorem eq_or_mem_arcs {r r' : Fin b} {p p' : closedBall (0 : ℂ) 1 × I}
    (h : B.blockMap r p = B.blockMap r' p') :
    (r = r' ∧ p = p') ∨ ∃ j t, r = B.owner j ∧ p.1 = B.arc j t ∧ r' = B.owner (otherArc j) ∧
      p'.1 = B.arc (otherArc j) t ∧ p'.2 = turnHeight (B.flip j.1) p.2 :=
  B.eq_of_block_eq r r' p p' (congrArg Subtype.val h)

variable {N : Fin k × Bool → Set ℂ}

/-- The thickenings of the arcs: open and convex in the plane, disjoint within a block. -/
structure IsThickening (N : Fin k × Bool → Set ℂ) : Prop where
  isOpen (j : Fin k × Bool) : IsOpen (N j)
  convex (j : Fin k × Bool) : Convex ℝ (N j)
  arc_mem (j : Fin k × Bool) (t : I) : (B.arc j t : ℂ) ∈ N j
  disjoint : Pairwise fun i j => B.owner i = B.owner j → Disjoint (N i) (N j)

/-- Thickenings exist. -/
theorem exists_isThickening : ∃ N, B.IsThickening N := by
  obtain ⟨N, h, hd⟩ := exists_convex_nhds_rimArc B.owner B.first B.last B.first_ne_last
    B.abs_sub_lt B.disjoint_arcs
  exact ⟨N, fun j => (h j).1, fun j => (h j).2.1, fun j => (h j).2.2, hd⟩

variable {B} (hN : B.IsThickening N)
include hN

/-- A thickening meets only its own arc. -/
theorem IsThickening.eq_of_arc_mem {i j : Fin k × Bool} (ho : B.owner i = B.owner j) {t : I}
    (h : (B.arc i t : ℂ) ∈ N j) : i = j :=
  by_contra fun hij => disjoint_left.1 (hN.disjoint hij ho) (hN.arc_mem i t) h

omit hN in
/-- The block without its arcs, in the union. -/
theorem blockMap_mem_image_core {r r' : Fin b} {p : closedBall (0 : ℂ) 1 × I} :
    B.blockMap r' p ∈ B.blockMap r '' {p | p.1 ∈ B.core r} ↔ r' = r ∧ p.1 ∈ B.core r := by
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨rfl, rfl⟩ := B.eq_of_mem_core hq h
    exact ⟨rfl, hq⟩
  · rintro ⟨rfl, hp⟩
    exact mem_image_of_mem _ hp

/-- The thickened rectangle of a pair. -/
theorem IsThickening.blockMap_mem_image {e : Fin k} {r : Fin b} {p : closedBall (0 : ℂ) 1 × I} :
    B.blockMap r p ∈ ⋃ s : Bool, B.blockMap (B.owner (e, s)) '' {p | (p.1 : ℂ) ∈ N (e, s)} ↔
      ∃ s, B.owner (e, s) = r ∧ (p.1 : ℂ) ∈ N (e, s) := by
  constructor
  · intro h
    obtain ⟨s, q, hq, h⟩ := mem_iUnion.1 h
    rcases B.eq_or_mem_arcs h with ⟨rfl, rfl⟩ | ⟨j, t, hr, hq1, hr', hp1, -⟩
    · exact ⟨s, rfl, hq⟩
    · obtain rfl : j = (e, s) := hN.eq_of_arc_mem hr.symm (t := t) (hq1 ▸ hq)
      exact ⟨!s, hr'.symm, hp1 ▸ hN.arc_mem _ t⟩
  · rintro ⟨s, rfl, hp⟩
    exact mem_iUnion.2 ⟨s, mem_image_of_mem _ hp⟩

/-- A core point near an arc. -/
theorem IsThickening.exists_near (j : Fin k × Bool) :
    ∃ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ N j ∧ z ∈ B.core (B.owner j) := by
  have hcl : (B.arc j 0 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact (B.arc j 0).2
  obtain ⟨z, hzN, hz⟩ := mem_closure_iff.1 hcl _ (hN.isOpen j) (hN.arc_mem j 0)
  exact ⟨⟨z, ball_subset_closedBall hz⟩, hzN, B.mem_core_of_norm_lt (mem_ball_zero_iff.1 hz)⟩

omit hN in
/-- The image of a core is convex, and so is its part in a convex set. -/
theorem convex_core {K : Set ℂ} (hK : Convex ℝ K) (r : Fin b) :
    Convex ℝ (Subtype.val '' {z | (z : ℂ) ∈ K ∧ z ∈ B.core r}) := by
  have : Subtype.val '' {z | (z : ℂ) ∈ K ∧ z ∈ B.core r} = K ∩ Subtype.val '' B.core r := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw.1, w, hw.2, rfl⟩
    · rintro ⟨hz, w, hw, rfl⟩
      exact ⟨w, ⟨hz, hw⟩, rfl⟩
  rw [this]
  exact convex_inter_of_ball_subset hK (by rintro _ ⟨w, -, rfl⟩; exact w.2) fun z hz =>
    ⟨⟨z, ball_subset_closedBall hz⟩, B.mem_core_of_norm_lt (mem_ball_zero_iff.1 hz), rfl⟩

/-- The thickened rectangle of a pair is contractible. -/
theorem IsThickening.contractibleSpace_rectangle [T2Space X] (e : Fin k) :
    ContractibleSpace
      ↥(⋃ s : Bool, B.blockMap (B.owner (e, s)) '' {p | (p.1 : ℂ) ∈ N (e, s)}) := by
  classical
  set Q := ⋃ s : Bool, B.blockMap (B.owner (e, s)) '' {p | (p.1 : ℂ) ∈ N (e, s)}
  -- the names of the points of the rectangle, and the side of each
  let T : Set (Fin b × (closedBall (0 : ℂ) 1 × I)) := B.cover ⁻¹' Q
  let π : T → Q := Q.restrictPreimage B.cover
  have hπ : IsProperMap π := isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨B.cover.continuous.restrictPreimage,
      IsClosedMap.restrictPreimage B.cover.continuous.isClosedMap Q, fun y => by
        rw [IsInducing.subtypeVal.isCompact_iff]
        have : Subtype.val '' (π ⁻¹' {y}) = B.cover ⁻¹' {(y : ↥W)} := by
          ext q
          exact ⟨fun ⟨q', h, hq⟩ => hq ▸ congrArg Subtype.val h,
            fun h => ⟨⟨q, show B.cover q ∈ Q from (show B.cover q = y from h) ▸ y.2⟩,
              Subtype.ext h, rfl⟩⟩
        rw [this]
        exact (isClosed_singleton.preimage B.cover.continuous).isCompact⟩
  have hπs : Function.Surjective π := Q.restrictPreimage_surjective B.surjective_cover
  have hside : ∀ q : T, ∃ s, B.owner (e, s) = q.1.1 ∧ (q.1.2.1 : ℂ) ∈ N (e, s) := fun q =>
    hN.blockMap_mem_image.1 q.2
  choose side hside1 hside2 using hside
  have huniq : ∀ (q : T) (s : Bool), B.owner (e, s) = q.1.1 → (q.1.2.1 : ℂ) ∈ N (e, s) →
      side q = s := fun q s h1 h2 => by
    by_contra hne
    exact disjoint_left.1 (hN.disjoint (i := (e, side q)) (j := (e, s))
      (fun h => hne (congrArg Prod.snd h)) ((hside1 q).trans h1.symm)) (hside2 q) h2
  have hsc : Continuous side := by
    refine (IsLocallyConstant.iff_exists_open side).2 (fun q =>
      ⟨{x : T | B.owner (e, side q) = x.1.1 ∧ (x.1.2.1 : ℂ) ∈ N (e, side q)}, ?_,
        ⟨hside1 q, hside2 q⟩, fun x hx => huniq x (side q) hx.1 hx.2⟩) |>.continuous
    exact ((isOpen_discrete {r | B.owner (e, side q) = r}).preimage
      (continuous_fst.comp continuous_subtype_val)).inter ((hN.isOpen (e, side q)).preimage
        (continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp
          continuous_subtype_val))))
  choose ρ hρ using fun j => exists_retraction_rimArc (B.first_ne_last j) (B.abs_sub_lt j)
  let par : C(T, I) := ⟨fun q => ρ (e, side q) q.1.2.1, by
    have : Continuous fun a : Bool × closedBall (0 : ℂ) 1 => ρ (e, a.1) a.2 :=
      continuous_prod_of_discrete_left.2 fun s => (ρ (e, s)).continuous
    exact this.comp (hsc.prodMk (by fun_prop))⟩
  let move : C(I × T, closedBall (0 : ℂ) 1) :=
    ⟨fun x => ⟨(1 - (x.1 : ℝ)) • (x.2.1.2.1 : ℂ) + (x.1 : ℝ) • (B.arc (e, side x.2) (par x.2) : ℂ),
      (convex_closedBall 0 1) x.2.1.2.1.2 (B.arc _ _).2 (by linarith [x.1.2.2]) x.1.2.1
        (by ring)⟩, by
      have : Continuous fun a : Bool × I => B.arc (e, a.1) a.2 :=
        continuous_prod_of_discrete_left.2 fun s => continuous_rimArc (B.first (e, s)) (B.last (e, s))
      have hc := this.comp ((hsc.comp continuous_snd).prodMk
        (par.continuous.comp (continuous_snd (X := I) (Y := T))))
      refine Continuous.subtype_mk ?_ _
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (by fun_prop)).add ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp hc))⟩
  have hmove : ∀ x : I × T, (move x : ℂ) ∈ N (e, side x.2) := fun x =>
    (hN.convex _) (hside2 x.2) (hN.arc_mem _ _) (by linarith [x.1.2.2]) x.1.2.1 (by ring)
  let H : C(I × T, Q) := ⟨fun x => ⟨B.cover (x.2.1.1, (move x, x.2.1.2.2)),
      hN.blockMap_mem_image.2 ⟨side x.2, hside1 x.2, hmove x⟩⟩,
    (B.cover.continuous.comp (by fun_prop)).subtype_mk _⟩
  let height : C(T, I) := ⟨fun q => turnHeight (side q && B.flip e) q.1.2.2, by
    have : Continuous fun a : Bool × I => turnHeight (a.1 && B.flip e) a.2 :=
      continuous_prod_of_discrete_left.2 fun s => continuous_turnHeight (s && B.flip e)
    exact this.comp (hsc.prodMk (by fun_prop))⟩
  -- the definitions agree on the names of one point
  have hfib : ∀ q q' : T, π q = π q' →
      (∀ τ, H (τ, q) = H (τ, q')) ∧ par q = par q' ∧ height q = height q' := by
    rintro ⟨⟨r, z, s⟩, hq⟩ ⟨⟨r', z', s'⟩, hq'⟩ h
    rcases B.eq_or_mem_arcs (congrArg Subtype.val h : B.blockMap r (z, s) = B.blockMap r' (z', s'))
      with ⟨rfl, h2⟩ | ⟨j, t, hr, hz, hr', hz', hs'⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      exact ⟨fun _ => rfl, rfl, rfl⟩
    have hj : j = (e, side ⟨(r, z, s), hq⟩) :=
      hN.eq_of_arc_mem (hr.symm.trans (hside1 ⟨(r, z, s), hq⟩).symm) (t := t)
        (hz ▸ hside2 ⟨(r, z, s), hq⟩)
    have hj' : otherArc j = (e, side ⟨(r', z', s'), hq'⟩) :=
      hN.eq_of_arc_mem (hr'.symm.trans (hside1 ⟨(r', z', s'), hq'⟩).symm) (t := t)
        (hz' ▸ hside2 ⟨(r', z', s'), hq'⟩)
    have hp : par ⟨(r, z, s), hq⟩ = t := by
      show ρ _ z = t
      rw [← hj]
      exact (congrArg (ρ j) hz).trans (hρ j t)
    have hp' : par ⟨(r', z', s'), hq'⟩ = t := by
      show ρ _ z' = t
      rw [← hj']
      exact (congrArg (ρ _) hz').trans (hρ _ t)
    have hm : ∀ τ : I, move (τ, ⟨(r, z, s), hq⟩) = z := fun τ => Subtype.ext (by
      show (1 - (τ : ℝ)) • (z : ℂ) + (τ : ℝ) • (B.arc _ _ : ℂ) = z
      rw [hp, ← hj, ← show z = B.arc j t from hz, ← add_smul, sub_add_cancel, one_smul])
    have hm' : ∀ τ : I, move (τ, ⟨(r', z', s'), hq'⟩) = z' := fun τ => Subtype.ext (by
      show (1 - (τ : ℝ)) • (z' : ℂ) + (τ : ℝ) • (B.arc _ _ : ℂ) = z'
      rw [hp', ← hj', ← show z' = B.arc (otherArc j) t from hz', ← add_smul, sub_add_cancel,
        one_smul])
    refine ⟨fun τ => Subtype.ext ?_, hp.trans hp'.symm, ?_⟩
    · show B.cover (r, move (τ, _), s) = B.cover (r', move (τ, _), s')
      rw [hm, hm']
      exact congrArg Subtype.val h
    · show turnHeight _ s = turnHeight _ s'
      have hs2 : side ⟨(r', z', s'), hq'⟩ = !side ⟨(r, z, s), hq⟩ := by
        rw [hj] at hj'
        exact (congrArg Prod.snd hj').symm
      have he : j.1 = e := congrArg Prod.fst hj
      have hs'' : s' = turnHeight (B.flip e) s := he ▸ hs'
      rw [hs2, hs'']
      cases side ⟨(r, z, s), hq⟩
      · exact (turnHeight_turnHeight (B.flip e) s).symm
      · rfl
  have hquot : IsQuotientMap (Prod.map (id : I → I) π) :=
    (isProperMap_id.prodMap hπ).isClosedMap.isQuotientMap (continuous_id.prodMap hπ.continuous)
      (Function.surjective_id.prodMap hπs)
  have hquot' : IsQuotientMap π := hπ.isClosedMap.isQuotientMap hπ.continuous hπs
  let πC : C(T, Q) := ⟨π, hπ.continuous⟩
  let πI : C(I × T, I × Q) := ⟨Prod.map id π, continuous_id.prodMap hπ.continuous⟩
  have hFc : Function.FactorsThrough H πI := by
    rintro ⟨τ, q⟩ ⟨τ', q'⟩ hxy
    obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
    obtain rfl : τ = τ' := h1
    exact (hfib q q' h2).1 τ
  let F : C(I × Q, Q) := IsQuotientMap.lift (f := πI) hquot H hFc
  have hF : ∀ τ q, F (τ, π q) = H (τ, q) := fun τ q =>
    congrFun (congrArg DFunLike.coe (IsQuotientMap.lift_comp (f := πI) hquot H hFc)) (τ, q)
  have hcc : Function.FactorsThrough (par.prodMk height) πC := fun x y hxy =>
    Prod.ext (hfib x y hxy).2.1 (hfib x y hxy).2.2
  let coord : C(Q, I × I) := IsQuotientMap.lift (f := πC) hquot' (par.prodMk height) hcc
  have hcoord : ∀ q, coord (π q) = (par q, height q) := fun q =>
    congrFun (congrArg DFunLike.coe
      (IsQuotientMap.lift_comp (f := πC) hquot' (par.prodMk height) hcc)) q
  let rect : C(I × I, Q) := ⟨fun x => ⟨B.blockMap (B.owner (e, false))
      (B.arc (e, false) x.1, x.2), mem_iUnion.2 ⟨false, mem_image_of_mem _ (hN.arc_mem _ _)⟩⟩,
    ((B.blockMap _).continuous.comp
      (((continuous_rimArc _ _).comp continuous_fst).prodMk continuous_snd)).subtype_mk _⟩
  have hhom : (ContinuousMap.id Q).Homotopic (rect.comp coord) := by
    refine ⟨⟨F, fun x => ?_, fun x => ?_⟩⟩
    · obtain ⟨q, rfl⟩ := hπs x
      show F (0, π q) = π q
      rw [hF]
      refine Subtype.ext ?_
      show B.cover (q.1.1, move (0, q), q.1.2.2) = B.cover q.1
      rw [show move (0, q) = q.1.2.1 from Subtype.ext (by simp [move])]
    · obtain ⟨q, rfl⟩ := hπs x
      show F (1, π q) = rect (coord (π q))
      rw [hF, hcoord]
      refine Subtype.ext (Subtype.ext ?_)
      show B.block q.1.1 (move (1, q), q.1.2.2) =
        B.block (B.owner (e, false)) (B.arc (e, false) (par q), turnHeight _ q.1.2.2)
      rw [show move (1, q) = B.arc (e, side q) (par q) from Subtype.ext (by simp [move]),
        ← hside1 q]
      cases side q
      · rfl
      · exact B.glue (e, true) _ _
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨y, hy⟩ := (id_nullhomotopic (I × I))
  exact ⟨rect y, hhom.trans ((ContinuousMap.Homotopic.refl rect).comp
    (hy.comp (ContinuousMap.Homotopic.refl coord)))⟩

omit hN in
/-- **The Euler characteristic of blocks.**  A union of `b` blocks glued along `k` pairs of
rectangles has Euler characteristic `b - k`. -/
theorem eulerCharacteristic_eq [T2Space X] (B : Blocks P W b k) :
    eulerCharacteristic ↥W = (b : ℤ) - k := by
  obtain ⟨N, hN⟩ := B.exists_isThickening
  let Pr : Fin b → Set ↥W := fun r => B.blockMap r '' {p | p.1 ∈ B.core r}
  let Qe : Fin k → Set ↥W := fun e =>
    ⋃ s : Bool, B.blockMap (B.owner (e, s)) '' {p | (p.1 : ℂ) ∈ N (e, s)}
  let Ij : Fin k × Bool → Set ↥W := fun j => B.blockMap (B.owner j) ''
    {p | p.1 ∈ {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ N j ∧ z ∈ B.core (B.owner j)}}
  have hmemI : ∀ {j r p}, B.blockMap r p ∈ Ij j ↔
      r = B.owner j ∧ (p.1 : ℂ) ∈ N j ∧ p.1 ∈ B.core r := fun {j r p} => by
    constructor
    · rintro ⟨q, hq, h⟩
      obtain ⟨rfl, rfl⟩ := B.eq_of_mem_core hq.2 h
      exact ⟨rfl, hq⟩
    · rintro ⟨rfl, hp⟩
      exact ⟨p, hp, rfl⟩
  have hcore : ∀ r, Continuous (Prod.fst : closedBall (0 : ℂ) 1 × I → _) ∧
      IsOpen {p : closedBall (0 : ℂ) 1 × I | p.1 ∈ B.core r} := fun r =>
    ⟨continuous_fst, (B.isOpen_core r).preimage continuous_fst⟩
  have hPo : ∀ r, IsOpen (Pr r) := fun r => B.isOpen_of_forall fun r' => by
    rw [show B.blockMap r' ⁻¹' Pr r = {p | r' = r ∧ p.1 ∈ B.core r} from
      ext fun p => blockMap_mem_image_core]
    exact isOpen_const.inter (hcore r).2
  have hQo : ∀ e, IsOpen (Qe e) := fun e => B.isOpen_of_forall fun r => by
    rw [show B.blockMap r ⁻¹' Qe e = ⋃ s : Bool, {p | B.owner (e, s) = r ∧ (p.1 : ℂ) ∈ N (e, s)}
      from ext fun p => by
        rw [mem_preimage, hN.blockMap_mem_image, mem_iUnion]; rfl]
    exact isOpen_iUnion fun s => isOpen_const.inter
      ((hN.isOpen _).preimage (continuous_subtype_val.comp continuous_fst))
  have hIo : ∀ j, IsOpen (Ij j) := fun j => B.isOpen_of_forall fun r => by
    rw [show B.blockMap r ⁻¹' Ij j = {p | r = B.owner j ∧ (p.1 : ℂ) ∈ N j ∧ p.1 ∈ B.core r}
      from ext fun p => hmemI]
    exact isOpen_const.inter
      (((hN.isOpen _).preimage (continuous_subtype_val.comp continuous_fst)).inter (hcore r).2)
  have hPc : ∀ r, ContractibleSpace ↥(Pr r) := fun r => by
    have := contractibleSpace_over (T := B.core r)
      (by simpa using B.convex_core convex_univ r)
      ⟨⟨0, mem_closedBall_self zero_le_one⟩, B.mem_core_of_norm_lt (by simp)⟩
    exact contractibleSpace_image (B.blockMap r)
      (ext fun p => blockMap_mem_image_core.trans (and_iff_right rfl))
      fun p hp q _ h => (B.eq_of_mem_core hp h).2
  have hQc : ∀ e, ContractibleSpace ↥(Qe e) := fun e => hN.contractibleSpace_rectangle e
  have hIc : ∀ j, ContractibleSpace ↥(Ij j) := fun j => by
    have := contractibleSpace_over (B.convex_core (hN.convex j) (B.owner j)) (hN.exists_near j)
    exact contractibleSpace_image (B.blockMap _)
      (ext fun p => hmemI.trans (and_iff_right rfl))
      fun p hp q _ h => (B.eq_of_mem_core hp.2 h).2
  have hsurj : ∀ x : ↥W, ∃ r p, B.blockMap r p = x := fun x =>
    let ⟨q, hq⟩ := B.surjective_cover x
    ⟨q.1, q.2, hq⟩
  have := eulerCharacteristic_eq_of_contractible_cover Pr Qe Ij hPo hQo hIo ?_ ?_ ?_ ?_ ?_
  · rw [this, Nat.card_fin, Nat.card_fin, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card,
      Fintype.card_bool]
    push_cast
    ring
  · intro r r' x hx hx'
    obtain ⟨s, p, rfl⟩ := hsurj x
    exact (blockMap_mem_image_core.1 hx).1.symm.trans (blockMap_mem_image_core.1 hx').1
  · intro e e' x hx hx'
    obtain ⟨r, p, rfl⟩ := hsurj x
    obtain ⟨s, h1, h2⟩ := hN.blockMap_mem_image.1 hx
    obtain ⟨s', h1', h2'⟩ := hN.blockMap_mem_image.1 hx'
    by_contra hne
    exact disjoint_left.1 (hN.disjoint (i := (e, s)) (j := (e', s'))
      (fun h => hne (congrArg Prod.fst h)) (h1.trans h1'.symm)) h2 h2'
  · intro j j' x hx hx'
    obtain ⟨r, p, rfl⟩ := hsurj x
    obtain ⟨h1, h2, -⟩ := hmemI.1 hx
    obtain ⟨h1', h2', -⟩ := hmemI.1 hx'
    by_contra hne
    exact disjoint_left.1 (hN.disjoint hne (h1.symm.trans h1')) h2 h2'
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨r, p, rfl⟩ := hsurj x
    by_cases hp : p.1 ∈ B.core r
    · exact Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hp⟩)
    · simp only [core, mem_ofPred_eq, not_forall, not_not, mem_range, exists_prop] at hp
      obtain ⟨⟨e, s⟩, hr, t, ht⟩ := hp
      exact Or.inr (mem_iUnion.2 ⟨e, hN.blockMap_mem_image.2 ⟨s, hr, ht ▸ hN.arc_mem _ t⟩⟩)
  · ext x
    obtain ⟨r, p, rfl⟩ := hsurj x
    constructor
    · rintro ⟨hP, hQ⟩
      obtain ⟨r', hr'⟩ := mem_iUnion.1 hP
      obtain ⟨rfl, hc⟩ := blockMap_mem_image_core.1 hr'
      obtain ⟨e, he⟩ := mem_iUnion.1 hQ
      obtain ⟨s, h1, h2⟩ := hN.blockMap_mem_image.1 he
      exact mem_iUnion.2 ⟨(e, s), hmemI.2 ⟨h1.symm, h2, hc⟩⟩
    · intro hI
      obtain ⟨⟨e, s⟩, hj⟩ := mem_iUnion.1 hI
      obtain ⟨rfl, h2, hc⟩ := hmemI.1 hj
      exact ⟨mem_iUnion.2 ⟨_, blockMap_mem_image_core.2 ⟨rfl, hc⟩⟩,
        mem_iUnion.2 ⟨e, hN.blockMap_mem_image.2 ⟨s, rfl, h2⟩⟩⟩

end Blocks

end SkeinStructure.Guts
