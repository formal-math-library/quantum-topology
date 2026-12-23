/-
A flip at a tetrahedron next to the star of the mark.
-/
import Canon.Lemmas.SpineCalculus.Moves.AdjustedStep
import Canon.Lemmas.SpineCalculus.Moves.Weights.RecutFlip

/-!
# A flip at a tetrahedron next to the star of the mark

Let a 2–3 flip change two tetrahedra away from the marked vertex, one of them beyond a frontier
side of its star. The tetrahedron in the star and these two are a region on six vertices. Growing
twice before the flip makes the region a cone at the mark, growing twice after it gives six
tetrahedra that one more flip makes from the cone, up to an isotopy that fixes the vertices. So
the flip is absorbed.

## Main results

* `SpineCalculus.LinkedTriangulation.Marked.absorbs_of_frontier_flip`: the flip is absorbed.
-/

noncomputable section

open Finset Relation TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic SpineCalculus.Flip
open scoped unitInterval

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M]

/-- The corners of a tetrahedron are one of them and those of the side glued to the opposite
one. -/
theorem range_cornerPoint_eq_insert {T : GluedTetrahedra M} (hT : T.IsQuasiRegular) (t : T.Tet)
    (a : Fin 4) :
    Set.range (cornerPoint hT t) = insert (cornerPoint hT t a)
      (cornerPoint hT (T.neighbourSide t a).1 '' {c | c ≠ (T.neighbourSide t a).2}) := by
  ext m
  constructor
  · rintro ⟨b, rfl⟩
    obtain rfl | hb := eq_or_ne b a
    · exact Set.mem_insert _ _
    · refine Or.inr ⟨_, fun e => hb ((T.gluingPerm t a).injective ?_),
        cornerPoint_neighbourSide hT hb⟩
      rw [gluingPerm_apply_self]
      exact e
  · rintro (rfl | ⟨c, hc, rfl⟩)
    · exact Set.mem_range_self a
    · obtain ⟨b, rfl⟩ := (T.gluingPerm t a).surjective c
      refine ⟨b, (cornerPoint_neighbourSide hT fun e => hc ?_).symm⟩
      rw [e, gluingPerm_apply_self]

namespace LinkedTriangulation

/-- The faces on the boundary of the patch that are not on the side towards the mark `0`. -/
abbrev hexagonFaces : Finset (Finset (Fin 6)) :=
  {{1, 2, 4}, {1, 3, 4}, {1, 2, 5}, {1, 3, 5}, {2, 3, 5}}

/-- The tetrahedron in the star of the mark `0` and the two of the flip. -/
abbrev hexagonCells : Finset (Finset (Fin 6)) :=
  {{0, 2, 3, 4}, {1, 2, 3, 4}, {1, 2, 3, 5}}

variable [T2Space M]

namespace Marked

variable {P : Marked M} {Pp : Finset (Fin 5)}

omit [T2Space M] in
/-- The six vertices and the region of a flip next to the star of the mark. -/
theorem exists_hexagon (s : P.base.FlipSite Pp) (hP : Pp.card = 2)
    (hv : ∀ n, s.nameVertex n ≠ P.mark) {x : P.base.tri.Tet × Fin 4}
    (hx : IsFrontier P.base.quasiRegular P.mark x) {p : ↥Pp}
    (hp : (P.base.tri.neighbourSide x.1 x.2).1 = s.tet p) :
    ∃ (pt : Fin 6 → M) (R : Set M), Function.Injective pt ∧ pt 0 = P.mark ∧
      s.nameVertex '' ↑Pp = pt '' ↑({4, 5} : Finset (Fin 6)) ∧
      s.nameVertex '' ↑Ppᶜ = pt '' ↑({1, 2, 3} : Finset (Fin 6)) ∧
      (∀ q, s.tet q ∈ cellsIn P.base.quasiRegular R) ∧
      Recut P.base R pt hexagonFaces hexagonCells P.base := by
  classical
  have hT := P.base.quasiRegular
  obtain ⟨p', hp'⟩ := card_eq_one.1 (show (Pp.erase p).card = 1 by
    rw [card_erase_of_mem p.2, hP])
  have hp'mem : p' ∈ Pp ∧ p' ≠ p := by
    have := (hp'.symm ▸ mem_singleton_self p' : p' ∈ Pp.erase p)
    exact ⟨mem_of_mem_erase this, ne_of_mem_erase this⟩
  let pb : ↥Pp := ⟨p', hp'mem.1⟩
  have hpb : pb ≠ p := fun e => hp'mem.2 (congrArg Subtype.val e)
  have hpair : ∀ w ∈ Pp, w = (p : Fin 5) ∨ w = p' := fun w hw => by
    obtain rfl | h := eq_or_ne w p
    · exact Or.inl rfl
    · exact Or.inr (mem_singleton.1 (hp' ▸ mem_erase.2 ⟨h, hw⟩))
  -- the frontier side leads to an outer side of the patch
  set q : Fin 5 := name p (s.order p) (P.base.tri.neighbourSide x.1 x.2).2 with hqdef
  have hqp : q ≠ p := name_ne _ _ _
  have hb : (P.base.tri.neighbourSide x.1 x.2).2 = place p (s.order p) q := (place_name _ _ _).symm
  have hq : q ∈ Ppᶜ := by
    refine mem_compl.2 fun hqP => ?_
    have hqp' : q = p' := (hpair q hqP).resolve_left hqp
    have h1 := (s.glue p pb hpb.symm).1
    have h2 := P.base.tri.neighbourSide_neighbourSide x.1 x.2
    rw [hp, hb, hqp', show (p' : Fin 5) = ((pb : ↥Pp) : Fin 5) from rfl, h1] at h2
    obtain ⟨a, ha⟩ := mem_vertexStar.1 hx.1
    have h3 : s.tet pb = x.1 := congrArg Prod.fst h2
    refine hv _ ((s.cornerPoint_tet pb a).symm.trans ?_)
    rw [h3, ha]
  obtain ⟨r, r', hrr, hrest⟩ := card_eq_two.1 (show (Ppᶜ.erase q).card = 2 by
    rw [card_erase_of_mem hq, card_compl, hP]; rfl)
  let f : Fin 5 → Fin 5 := ![q, r, r', p', p]
  have hf : Function.Surjective f := fun w => by
    by_cases hw : w ∈ Pp
    · rcases hpair w hw with rfl | rfl
      exacts [⟨4, rfl⟩, ⟨3, rfl⟩]
    · obtain rfl | hwq := eq_or_ne w q
      · exact ⟨0, rfl⟩
      · have : w ∈ Ppᶜ.erase q := mem_erase.2 ⟨hwq, mem_compl.2 hw⟩
        rw [hrest, mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        exacts [⟨1, rfl⟩, ⟨2, rfl⟩]
  let e : Fin 5 ≃ Fin 5 := Equiv.ofBijective f (Finite.surjective_iff_bijective.1 hf)
  let pt : Fin 6 → M := Fin.cons P.mark fun i => s.nameVertex (e i)
  have hinjpt : Function.Injective pt := Fin.cons_injective_iff.2
    ⟨fun ⟨i, hi⟩ => hv _ hi, s.nameVertex_injective.comp e.injective⟩
  have hset : ∀ S : Finset (Fin 5),
      s.nameVertex '' (e '' ↑S) = pt '' ↑(S.image Fin.succ) := fun S => by
    rw [coe_image, Set.image_image, Set.image_image]
    rfl
  have hPp : (↑Pp : Set (Fin 5)) = e '' ↑({3, 4} : Finset (Fin 5)) := by
    rw [coe_pair, Set.image_pair]
    ext w
    simp only [mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun hw => (hpair w hw).symm, fun h => h.elim (fun h => h ▸ hp'mem.1) fun h => h ▸ p.2⟩
  -- the corners of the three tetrahedra
  have hcpl : ∀ S : Finset (Fin 5), e '' ↑Sᶜ = (e '' ↑S)ᶜ := fun S => by
    rw [coe_compl]
    exact Set.image_compl_eq e.bijective
  have hmiss : ∀ k : Fin 5, {w : Fin 5 | w ≠ e k} = e '' ↑({k} : Finset (Fin 5))ᶜ := fun k => by
    rw [hcpl, coe_singleton, Set.image_singleton]
    rfl
  have hrp : Set.range (cornerPoint hT (s.tet p)) = pt '' ↑({1, 2, 3, 4} : Finset (Fin 6)) := by
    rw [s.range_cornerPoint_tet, show {w : Fin 5 | w ≠ (p : Fin 5)} = _ from hmiss 4, hset,
      show (({4} : Finset (Fin 5))ᶜ).image Fin.succ = ({1, 2, 3, 4} : Finset (Fin 6)) by decide]
  have hrb : Set.range (cornerPoint hT (s.tet pb)) = pt '' ↑({1, 2, 3, 5} : Finset (Fin 6)) := by
    rw [s.range_cornerPoint_tet, show {w : Fin 5 | w ≠ (pb : Fin 5)} = _ from hmiss 3, hset,
      show (({3} : Finset (Fin 5))ᶜ).image Fin.succ = ({1, 2, 3, 5} : Finset (Fin 6)) by decide]
  have hrx : Set.range (cornerPoint hT x.1) = pt '' ↑({0, 2, 3, 4} : Finset (Fin 6)) := by
    have h := range_cornerPoint_eq_insert hT x.1 x.2
    rw [hx.corner_eq, hp, hb] at h
    have himg : cornerPoint hT (s.tet p) '' {c | c ≠ place p (s.order p) q} =
        s.nameVertex '' (e '' ↑({0, 4} : Finset (Fin 5))ᶜ) := by
      rw [hcpl, coe_pair, Set.image_pair]
      ext m
      constructor
      · rintro ⟨c, hc, rfl⟩
        refine ⟨name p (s.order p) c, ?_, (s.cornerPoint_tet p c).symm⟩
        rintro (e | e)
        · exact hc ((place_name _ _ _).symm.trans (congrArg (place (p : Fin 5) (s.order p)) e))
        · exact name_ne _ _ _ e
      · rintro ⟨w, hw, rfl⟩
        have hwp : w ≠ p := fun e => hw (Or.inr e)
        exact ⟨_, fun e => hw (Or.inl (Patch.place_injOn hwp hqp e)),
          s.cornerPoint_place hwp.symm⟩
    rw [h, himg, hset, show ((({0, 4} : Finset (Fin 5))ᶜ).image Fin.succ) =
      ({2, 3, 4} : Finset (Fin 6)) by decide]
    exact (Set.image_insert_eq (f := pt) (a := 0)).symm.trans
      (congrArg (pt '' ·) (coe_insert 0 ({2, 3, 4} : Finset (Fin 6))).symm)
  let D : Set P.base.tri.Tet := {x.1, s.tet p, s.tet pb}
  let R : Set M := ⋃ t ∈ D, Set.range (tetMap hT t)
  have hcells : cellsIn hT R = D := cellsIn_biUnion_range hT D
  have hR : IsRegion hT R := isRegion_biUnion_range hT D
  -- the weights tell the points of the region apart
  have hxv : ∀ q' b, cornerPoint hT (s.tet q') b ≠ cornerPoint hT x.1 x.2 := fun q' b e =>
    hv _ ((s.cornerPoint_tet q' b).symm.trans (e.trans hx.corner_eq))
  have hxp : ∀ {y z}, pointWeight hT (tetMap hT x.1 y) = pointWeight hT (tetMap hT (s.tet p) z) →
      tetMap hT x.1 y = tetMap hT (s.tet p) z := fun h => tetMap_eq_of_neighbour hp (hxv p) h
  have hpp : ∀ {y z}, pointWeight hT (tetMap hT (s.tet p) y) =
      pointWeight hT (tetMap hT (s.tet pb) z) →
      tetMap hT (s.tet p) y = tetMap hT (s.tet pb) z := fun h =>
    tetMap_eq_of_neighbour (congrArg Prod.fst (s.glue p pb hpb.symm).1) (fun b e => by
      rw [s.cornerPoint_tet, s.cornerPoint_place
        (Subtype.coe_injective.ne hpb.symm)] at e
      exact name_ne _ _ _ (s.nameVertex_injective e)) h
  have hxb : ∀ {y z}, pointWeight hT (tetMap hT x.1 y) = pointWeight hT (tetMap hT (s.tet pb) z) →
      tetMap hT x.1 y = tetMap hT (s.tet pb) z := fun {y z} h => by
    obtain ⟨y', hy'⟩ := exists_tetMap_neighbour_eq (hT := hT) (t := x.1) (a := x.2) (x := y)
      ((congrFun h _).trans (pointWeight_tetMap_of_ne hT (hxv pb) z))
    rw [hp] at hy'
    rw [← hy'] at h ⊢
    exact hpp h
  have hinj : Set.InjOn (pointWeight hT) R := fun m hm m' hm' h => by
    obtain ⟨t, ht, y, rfl⟩ := Set.mem_iUnion₂.1 hm
    obtain ⟨u, hu, z, rfl⟩ := Set.mem_iUnion₂.1 hm'
    rcases ht with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl
    exacts [congrArg _ (tetMap_eq_of_pointWeight_eq h), hxp h, hxb h,
      (hxp h.symm).symm, congrArg _ (tetMap_eq_of_pointWeight_eq h), hpp h,
      (hxb h.symm).symm, (hpp h.symm).symm, congrArg _ (tetMap_eq_of_pointWeight_eq h)]
  refine ⟨pt, R, hinjpt, rfl, ?_, ?_, fun q' => ?_,
    Recut.refl hR hinj (fun t ht => ?_) fun c hc => ?_⟩
  · rw [hPp, hset, show ({3, 4} : Finset (Fin 5)).image Fin.succ = ({4, 5} : Finset (Fin 6)) by
      decide]
  · rw [coe_compl, hPp, ← hcpl, hset, show ({3, 4} : Finset (Fin 5))ᶜ.image Fin.succ =
      ({1, 2, 3} : Finset (Fin 6)) by decide]
  · rw [hcells]
    rcases hpair q' q'.2 with h | h
    · exact Or.inr (Or.inl (congrArg s.tet (Subtype.ext h)))
    · exact Or.inr (Or.inr (congrArg s.tet (Subtype.ext h)))
  · rw [hcells] at ht
    rcases ht with rfl | rfl | rfl
    exacts [⟨_, by decide, hrx⟩, ⟨_, by decide, hrp⟩, ⟨_, by decide, hrb⟩]
  · rw [hcells]
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    exacts [⟨_, Or.inl rfl, hrx⟩, ⟨_, Or.inr (Or.inl rfl), hrp⟩, ⟨_, Or.inr (Or.inr rfl), hrb⟩]

/-- A flip away from the mark at a tetrahedron beyond a frontier side of its star is absorbed:
after two growing moves on either side one more flip and an isotopy that fixes the vertices are
left. -/
theorem absorbs_of_frontier_flip (s : P.base.FlipSite Pp) (hP : Pp.card = 2)
    (ord : ↥Ppᶜ → Equiv.Perm (Fin 4)) {P' : Marked M} (hb : P'.base = s.flip ord)
    (hm : P'.mark = P.mark) (hv : ∀ n, s.nameVertex n ≠ P.mark) {x : P.base.tri.Tet × Fin 4}
    (hx : IsFrontier P.base.quasiRegular P.mark x) {p : ↥Pp}
    (hp : (P.base.tri.neighbourSide x.1 x.2).1 = s.tet p) :
    Absorbs (IsAdjusted IsStep) P P' := by
  obtain ⟨B, m, hfree⟩ := P'
  obtain rfl : B = s.flip ord := hb
  obtain rfl : m = P.mark := hm
  obtain ⟨pt, R, hpt, h0, hA, hB, hs, HT⟩ := exists_hexagon s hP hv hx hp
  let o : ↥polesᶜ → Equiv.Perm (Fin 4) := fun _ => 1
  -- before the flip: two growing moves make a cone
  obtain ⟨g₁, hg₁, H₁⟩ := HT.exists_growFlip hpt (i := 0) (j := 1) (F := {2, 3, 4}) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) o
  obtain ⟨g₂, hg₂, H₂⟩ := H₁.exists_growFlip hpt (i := 0) (j := 5) (F := {1, 2, 3}) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) o
  obtain ⟨g, -, H₃⟩ := H₂.exists_growFlip hpt (i := 5) (j := 4) (F := {0, 1, 2}) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) o
  -- after the flip: two growing moves
  have K₀ := HT.flip hpt s ord hs hA hB (by decide) (by decide)
  obtain ⟨k₁, hk₁, K₁⟩ := K₀.exists_growFlip hpt (i := 0) (j := 5) (F := {2, 3, 4}) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) o
  obtain ⟨k₂, hk₂, K₂⟩ := K₁.exists_growFlip hpt (i := 0) (j := 1) (F := {3, 4, 5}) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) o
  rw [h0] at hg₁ hg₂ hk₁ hk₂
  let U : Marked M := (P.grown g₁ o).grown g₂ o
  let P₁ : Marked M := (⟨s.flip ord, P.mark, hfree⟩ : Marked M).grown k₁ o
  let G : Marked M := P₁.grown k₂ o
  have hU : ReflTransGen Grow P U :=
    (ReflTransGen.single (P.grow_grown g₁ o hg₁)).tail ((P.grown g₁ o).grow_grown g₂ o hg₂)
  have hG : ReflTransGen Grow ⟨s.flip ord, P.mark, hfree⟩ G :=
    (ReflTransGen.single (Marked.grow_grown _ k₁ o hk₁)).tail (P₁.grow_grown k₂ o hk₂)
  refine Or.inr ⟨U, G, hU, hG, Or.inr ⟨⟨g.flip o, Or.inl (g.isFlipStep rfl o), ?_⟩, rfl⟩, ?_⟩
  · rw [show flipCells ({0, 1} : Finset (Fin 6)) {3, 4, 5}
        (flipCells {0, 5} {2, 3, 4} (flipCells {4, 5} {1, 2, 3} hexagonCells)) =
      flipCells {5, 4} {0, 1, 2}
        (flipCells {0, 5} {1, 2, 3} (flipCells {0, 1} {2, 3, 4} hexagonCells)) by decide] at K₂
    obtain ⟨h, hc, hz, hC, hfix⟩ :=
      HT.exists_isotopy H₂ H₃ K₂ (o := 0) (by decide) (by decide)
    refine ⟨h, hc, hz, hC, fun m hm => ?_⟩
    obtain ⟨⟨t, a, rfl⟩, -⟩ := (isFree_iff_notMem_carrier _).1 hm
    exact hfix t a
  · exact ((P.grown g₁ o).grow_grown g₂ o hg₂).outside_lt.trans (P.grow_grown g₁ o hg₁).outside_lt

end Marked

end LinkedTriangulation

end SpineCalculus

end
