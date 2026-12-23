/-
The boundaries of cylinders and of manifolds with collars.
-/
import Canon.StatementNotions.PLCollar

/-!
# The boundaries of cylinders and collars

The boundary of a cylinder consists of its ends and its side; the boundary of a manifold with a
collar on a part of the boundary consists of the rest of the boundary and of the end and the side of
the collar.

## Main results

* `PLBlob.Manifold.mem_range_cylinder_incl`, `PLBlob.BoundaryPart.mem_range_collar_incl`.
-/

open Set PLTopology

noncomputable section

namespace PLBlob

variable {k : ℕ}

namespace Manifold

theorem mem_range_incl {X : Manifold (k + 1)} {x : X} :
    x ∈ range X.incl ↔ x.1 ∈ X.boundary.carrier :=
  ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨x.1, h⟩, rfl⟩⟩

variable (Y : Manifold k) {J J' : OneBall}

theorem mem_bdry_carrier {x : Fin Y.ambientDim → ℝ} :
    x ∈ Y.bdry.carrier ↔ x ∈ rimSet k Y.carrier := by
  cases k with
  | zero => exact iff_of_false (fun ⟨_, h, _⟩ => h) id
  | succ k =>
    change x ∈ Subtype.val '' range Y.incl ↔ x ∈ Y.boundary.carrier
    constructor
    · rintro ⟨-, ⟨y, rfl⟩, rfl⟩
      exact y.2
    · exact fun h => ⟨_, mem_range_self ⟨x, h⟩, rfl⟩

theorem isPL_bdryIncl : IsPL Y.bdryIncl :=
  isPL_inclusion (P := Y.bdry.carrier) (Q := Y.carrier) (Subtype.coe_image_subset _ _)

theorem bdryIncl_injective : Function.Injective Y.bdryIncl :=
  fun _ _ h => Subtype.ext (congrArg (fun y : Y => y.1) h)

theorem bdryIncl_mem_rim (y : Y.bdry) : Y.bdryIncl y ∈ Y.rim := by
  obtain ⟨_, y, hy, rfl⟩ := y
  exact hy

variable {Y} in
theorem cylinder_ext {q r : Y.cylinder J} (h : Y.cylinderHeight J q = Y.cylinderHeight J r)
    (h' : Y.cylinderProj J q = Y.cylinderProj J r) : q = r :=
  Subtype.ext (funext (Fin.cases (congrArg Subtype.val h) fun i =>
    congrFun (congrArg (fun y : Y => y.1) h') i))

/-- The boundary of a cylinder. -/
theorem mem_range_cylinder_incl {q : Y.cylinder J} : q ∈ range (Y.cylinder J).incl ↔
    q ∈ range (Y.cylinderStart J) ∨ q ∈ range (Y.cylinderEnd J) ∨ q ∈ range (Y.cylinderSide J) := by
  refine mem_range_incl.trans
    ((mem_boundarySet_prodSet_iff J.2 q.2 (Y.isLocallyCube _ q.2.2)).trans ?_)
  refine or_congr ⟨fun h => ?_, ?_⟩ (or_congr ⟨fun h => ?_, ?_⟩ ⟨fun h => ?_, ?_⟩)
  · exact ⟨Y.cylinderProj J q, Subtype.ext (cons_tail_eq h)⟩
  · rintro ⟨y, rfl⟩
    rfl
  · exact ⟨Y.cylinderProj J q, Subtype.ext (cons_tail_eq h)⟩
  · rintro ⟨y, rfl⟩
    rfl
  · exact ⟨⟨q.1, q.2.1, Y.mem_bdry_carrier.2 h⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact Y.mem_bdry_carrier.1 y.2.2

end Manifold

/-- The boundary points of an embedded manifold. -/
theorem mem_rimSet_image {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {X : Manifold k} {Q : Set V} {i : X → Q} (hi : IsPL i)
    (hinj : Function.Injective i) {x : X} :
    (i x : V) ∈ rimSet k (Subtype.val '' range i) ↔ x.1 ∈ rimSet k X.carrier := by
  cases k with
  | zero => exact Iff.rfl
  | succ k =>
    obtain ⟨e, he⟩ := exists_plHomeo_range hi hinj
    exact he x ▸ (mem_boundarySet_iff_of_germ subset_rfl subset_rfl e.toHomeomorph x
      self_mem_nhdsWithin self_mem_nhdsWithin).symm

namespace BoundaryPart

variable {M : Manifold (k + 1)} {Y : Manifold k} (p : BoundaryPart M Y) {J : OneBall} {m : ℝ}
  {hm : m = J.1.fst ∨ m = J.1.snd}

theorem mem_rimSet_partSet {y : Y} :
    (M.incl (p.incl y)).1 ∈ rimSet k p.partSet ↔ y ∈ range Y.bdryIncl := by
  rw [partSet, ← image_eq_range]
  refine (mem_rimSet_image p.isPL_incl p.incl_injective).trans (Y.mem_bdry_carrier.symm.trans ?_)
  exact ⟨fun h => ⟨⟨y.1, h⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩

/-- The height of a point of a manifold with a collar. -/
def collarHeight (q : p.collar J m hm) : J.carrier :=
  ⟨q.1 (0 : Fin (M.ambientDim + 1)), height_mem q.2⟩

theorem exists_collarCylinder_eq {q : p.collar J m hm} (hq : Fin.tail q.1 ∈ p.partSet) :
    ∃ r, p.collarCylinder J hm r = q ∧ Y.cylinderHeight J r = p.collarHeight q ∧
      (M.incl (p.incl (Y.cylinderProj J r))).1 = Fin.tail q.1 := by
  obtain ⟨y, hy⟩ := hq
  exact ⟨⟨Fin.cons (p.collarHeight q).1 y.1, (p.collarHeight q).2, y.2⟩,
    Subtype.ext ((congrArg _ hy).trans (Fin.cons_self_tail q.1)), rfl, hy⟩

/-- The boundary of a manifold with a collar. -/
theorem mem_range_collar_incl {q : p.collar J m hm} : q ∈ range (p.collar J m hm).incl ↔
    q ∈ range (p.collarRest J hm) ∨
      (∃ r, p.collarCylinder J hm r = q ∧ (Y.cylinderHeight J r).1 = J.1.fst + J.1.snd - m) ∨
        q ∈ range (p.collarCylinder J hm ∘ Y.cylinderSide J) := by
  refine Manifold.mem_range_incl.trans ((p.isLocallyCube_collar hm q.2).2.trans ?_)
  refine or_congr ⟨?_, ?_⟩ (or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩)
  · rintro ⟨h, y, hy⟩
    exact ⟨y, Subtype.ext ((congrArg _ hy).trans (cons_tail_eq h))⟩
  · rintro ⟨y, rfl⟩
    exact ⟨rfl, y, rfl⟩
  · rintro ⟨h, hy⟩
    obtain ⟨r, hr, hr0, -⟩ := p.exists_collarCylinder_eq hy
    exact ⟨r, hr, (congrArg Subtype.val hr0).trans h⟩
  · rintro ⟨r, rfl, h⟩
    exact ⟨h, _, rfl⟩
  · rintro ⟨h, hy⟩
    obtain ⟨r, rfl, -, hr⟩ := p.exists_collarCylinder_eq (rimSet_subset _ hy)
    obtain ⟨y, hy⟩ := p.mem_rimSet_partSet.1 (hr ▸ hy)
    exact ⟨⟨r.1, r.2.1, (congrArg Subtype.val hy).subst (motive := (· ∈ _)) y.2⟩, rfl⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r.2.1, p.mem_rimSet_partSet.2 ⟨Y.bdry.cylinderProj J r, rfl⟩⟩

/-- The boundary of a manifold with a collar at its right. -/
theorem mem_range_collar_right_incl {q : p.collar J J.1.fst (.inl rfl)} :
    q ∈ range (p.collar J J.1.fst (.inl rfl)).incl ↔ q ∈ range (p.collarRest J (.inl rfl)) ∨
      q ∈ range (p.collarCylinder J (.inl rfl) ∘ Y.cylinderEnd J) ∨
        q ∈ range (p.collarCylinder J (.inl rfl) ∘ Y.cylinderSide J) := by
  refine p.mem_range_collar_incl.trans (or_congr_right (or_congr_left ⟨?_, ?_⟩))
  · rintro ⟨r, rfl, h⟩
    exact ⟨Y.cylinderProj J r, congrArg (p.collarCylinder J _) (Manifold.cylinder_ext
      (Subtype.ext (h.trans (add_sub_cancel_left _ _)).symm) rfl)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, rfl, (add_sub_cancel_left _ _).symm⟩

/-- The boundary of a manifold with a collar at its left. -/
theorem mem_range_collar_left_incl {q : p.collar J J.1.snd (.inr rfl)} :
    q ∈ range (p.collar J J.1.snd (.inr rfl)).incl ↔ q ∈ range (p.collarRest J (.inr rfl)) ∨
      q ∈ range (p.collarCylinder J (.inr rfl) ∘ Y.cylinderStart J) ∨
        q ∈ range (p.collarCylinder J (.inr rfl) ∘ Y.cylinderSide J) := by
  refine p.mem_range_collar_incl.trans (or_congr_right (or_congr_left ⟨?_, ?_⟩))
  · rintro ⟨r, rfl, h⟩
    exact ⟨Y.cylinderProj J r, congrArg (p.collarCylinder J _) (Manifold.cylinder_ext
      (Subtype.ext (h.trans (add_sub_cancel_right _ _)).symm) rfl)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, rfl, (add_sub_cancel_right _ _).symm⟩

end BoundaryPart

end PLBlob

end
