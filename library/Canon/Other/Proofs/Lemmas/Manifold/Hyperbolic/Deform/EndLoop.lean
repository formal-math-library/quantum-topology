import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CoreSimplyConnected
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CuspClass
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Primitive
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# The commutator loop of an end

In the strip below a horoball the meridian and the longitude act by translations, so paths of
cells from a cell to its translates exist, and their commutator loop is, in the free group on the
edges, a product of conjugates of triangles of the strip.

## Main results

* `Canon.CoreCover.endTriples`
* `Canon.CoreCover.IsEndPath`
* `Canon.IsCoreCover.exists_loopWord_mem_normalClosure`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3 CoreCover

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {c : V → UpperHalfSpace3} {r : ℝ}

namespace CoreCover

/-- The triples whose cells have a common point in the strip below the horoball `i`. -/
def endTriples (g : ι → SL(2, ℂ)) (h : ι → ℝ) (c : V → UpperHalfSpace3) (r : ℝ) (i : ι) :
    Set (Fin 3 → Γ × V) :=
  {s | ((⋂ j, cell g h c r (s j)) ∩ endStrip g h r i).Nonempty}

/-- Consecutive cells of the path meet in the strip below the horoball `i`, and it runs from `x`
to `y`. -/
def IsEndPath (g : ι → SL(2, ℂ)) (h : ι → ℝ) (c : V → UpperHalfSpace3) (r : ℝ) (i : ι)
    (x y : Γ × V) (P : List (Γ × V)) : Prop :=
  P.IsChain (fun p q => (cell g h c r p ∩ cell g h c r q ∩ endStrip g h r i).Nonempty) ∧
    P.head? = some x ∧ P.getLast? = some y

/-- The triangles of an end meet. -/
theorem meets_of_mem_endTriples {i : ι} {s : Fin 3 → Γ × V} (hs : s ∈ endTriples g h c r i) :
    Meets g h c r s :=
  hs.mono inter_subset_left

/-- A path in an end is a meeting path. -/
theorem IsEndPath.isMeetingPath {i : ι} {x y : Γ × V} {P : List (Γ × V)}
    (hP : IsEndPath g h c r i x y P) : IsMeetingPath g h c r x y P :=
  ⟨hP.1.imp fun p q ⟨z, ⟨hp, hq⟩, _⟩ => ⟨z, mem_iInter.2 fun j => by fin_cases j <;> assumption⟩,
    hP.2⟩

/-- The word of a translated path. -/
theorem translateWord_pathWord (γ : Γ) (P : List (Γ × V)) :
    translateWord γ (pathWord P) = pathWord (P.map fun p => (γ * p.1, p.2)) := by
  induction P with
  | nil => simp [pathWord_nil]
  | cons p P ih =>
    cases P with
    | nil => simp [pathWord_singleton]
    | cons q P =>
      simp only [pathWord_cons_cons, List.map_cons, map_mul]
      rw [ih]
      rfl

end CoreCover

namespace IsCuspData

variable {m l : ι → Γ} {τ : ι → ℂ} (hD : IsCuspData Γ g h m l τ)

include hD

/-- The meridian and the longitude of a cusp commute. -/
theorem meridian_mul_longitude (i : ι) : m i * l i = l i * m i := by
  rw [← inv_inj, ← mul_inv_eq_one, inv_inv]
  refine hD.eq_one_of_smul_eq _ (g i • default) ?_
  rw [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul, hD.meridian_smul, hD.longitude_smul,
    hD.longitude_smul, hD.meridian_smul]
  refine congrArg (g i • ·) (UpperHalfSpace3.ext ?_ (by simp))
  simp only [translationMatrix_smul_base]
  ring

/-- The lattice of a cusp preserves the strip below its horoball. -/
theorem lattice_smul_mem_endStrip_iff (i : ι) (a b : ℤ) {p : UpperHalfSpace3} :
    (m i ^ a * l i ^ b) • p ∈ endStrip g h r i ↔ p ∈ endStrip g h r i := by
  simp only [endStrip, mem_ofPred_eq, hD.height_lattice_smul]

end IsCuspData

namespace IsCoreCover

variable (hC : IsCoreCover Γ g h c r)

include hC

/-- Below every horoball there are paths of cells from a cell to its translates by the meridian
and the longitude whose commutator loop is in the normal closure of the triangles of the end. -/
theorem exists_loopWord_mem_normalClosure [Finite ι] {m l : ι → Γ} {τ : ι → ℂ}
    (hD : IsCuspData Γ g h m l τ) (i : ι) :
    ∃ (x : Γ × V) (P Q : List (Γ × V)), x ∈ endIndices g h c r i ∧
      IsEndPath g h c r i x (m i * x.1, x.2) P ∧ IsEndPath g h c r i x (l i * x.1, x.2) Q ∧
      loopWord (m i) (l i) P Q ∈
        Subgroup.normalClosure (triangleWord '' endTriples g h c r i) := by
  classical
  have := simplyConnectedSpace_endStrip (g := g) (hD.height_pos i) hC.radius_pos
  have := isOpenEmbedding_toEuclidean.locallyPathConnectedSpace
  set U : Γ × V → Set UpperHalfSpace3 := fun x => cell g h c r x ∩ endStrip g h r i
  have hSo : IsOpen (endStrip g h r i) :=
    (isOpen_lt continuous_const (continuous_height.comp (continuous_const_smul _))).inter
      (isOpen_lt (continuous_height.comp (continuous_const_smul _)) continuous_const)
  have hUo : ∀ x, IsOpen (U x) := fun x => (isOpen_cell hD x).inter hSo
  have hcov : endStrip g h r i ⊆ ⋃ x, U x := fun p hp => by
    obtain ⟨x, hx⟩ := mem_iUnion.1
      (hC.coreRegion_subset_iUnion_cell (hC.endStrip_subset_coreRegion i hp))
    exact mem_iUnion.2 ⟨x, hx, hp⟩
  set N := Subgroup.normalClosure (triangleWord '' endTriples (Γ := Γ) g h c r i)
  obtain ⟨b, hb⟩ := exists_primitive hSo hUo (fun x => hC.isPreconnected_cell_endStrip x i)
    (fun x => inter_subset_right) hcov
    (fun p q => (QuotientGroup.mk' N (FreeGroup.of (p, q))))
    (fun p q k ⟨z, ⟨⟨hp, hz⟩, hq, _⟩, hk, _⟩ => by
      have hmem : triangleWord ![p, q, k] ∈ N := Subgroup.subset_normalClosure
        (mem_image_of_mem _ ⟨z, mem_iInter.2 fun j => by fin_cases j <;> assumption, hz⟩)
      rw [← QuotientGroup.eq_one_iff] at hmem
      rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← map_mul]
      exact hmem)
  -- along a path in the end the word is the quotient of the primitive at the ends
  have hpath : ∀ (P : List (Γ × V)) (x y : Γ × V), IsEndPath g h c r i x y P →
      QuotientGroup.mk' N (pathWord P) = b x * (b y)⁻¹ := by
    intro P
    induction P with
    | nil => simp [IsEndPath]
    | cons p P ih =>
      intro x y ⟨hch, hx, hy⟩
      obtain rfl : p = x := by simpa using hx
      cases P with
      | nil =>
        obtain rfl : p = y := by simpa using hy
        simp [pathWord_singleton]
      | cons q P =>
        rw [List.isChain_cons_cons] at hch
        obtain ⟨⟨z, ⟨hzp, hzq⟩, hzs⟩, hch⟩ := hch
        rw [pathWord_cons_cons, map_mul, ih q y ⟨hch, rfl, by simpa using hy⟩,
          hb p q ⟨z, ⟨hzp, hzs⟩, hzq, hzs⟩]
        group
  -- translates of paths
  have hlat : ∀ (a d : ℤ) (x y : Γ × V) (P : List (Γ × V)), IsEndPath g h c r i x y P →
      IsEndPath g h c r i (m i ^ a * l i ^ d * x.1, x.2) (m i ^ a * l i ^ d * y.1, y.2)
        (P.map fun p => (m i ^ a * l i ^ d * p.1, p.2)) := by
    intro a d x y P ⟨hch, hx, hy⟩
    refine ⟨(List.isChain_map _).2 (hch.imp ?_), ?_, ?_⟩
    · rintro p q ⟨z, ⟨hzp, hzq⟩, hzs⟩
      exact ⟨(m i ^ a * l i ^ d) • z, ⟨(smul_mem_cell_iff _ p).2 hzp,
        (smul_mem_cell_iff _ q).2 hzq⟩,
        (hD.lattice_smul_mem_endStrip_iff i a d).2 hzs⟩
    · simp [List.head?_map, hx]
    · simp [List.getLast?_map, hy]
  -- a cell in the strip and paths to its translates
  have hh := hD.height_pos i
  have hne : (endStrip g h r i).Nonempty := by
    refine ⟨g i • ⟨0, h i * Real.exp (-(r / 2)), mul_pos hh (Real.exp_pos _)⟩, ?_⟩
    simp only [endStrip, mem_ofPred_eq, inv_smul_smul]
    exact ⟨mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith [hC.radius_pos])) hh,
      mul_lt_of_lt_one_right hh (Real.exp_lt_one_iff.2 (by linarith [hC.radius_pos]))⟩
  obtain ⟨p, hp⟩ := hne
  obtain ⟨x, hx⟩ := mem_iUnion.1 (hcov hp)
  have hreach : ∀ a d : ℤ, ∃ P, IsEndPath g h c r i x (m i ^ a * l i ^ d * x.1, x.2) P := by
    intro a d
    set y : Γ × V := (m i ^ a * l i ^ d * x.1, x.2)
    set R : Γ × V → Γ × V → Prop := fun p q => (U p ∩ U q).Nonempty
    have hxy : Relation.ReflTransGen R x y := by
      have hsc : IsPreconnected (endStrip g h r i) :=
        isPreconnected_iff_preconnectedSpace.2 inferInstance
      have := eq_of_forall_meet hsc hUo hcov (fun k => Relation.ReflTransGen R x k)
        (fun p q hpq => propext ⟨fun hr => hr.tail hpq, fun hr => hr.tail (by
          show (U q ∩ U p).Nonempty
          rwa [inter_comm])⟩) (i := x) (j := y) ⟨_, hx, hp⟩
        ⟨(m i ^ a * l i ^ d) • p, ⟨(smul_mem_cell_iff _ x).2 hx.1,
          (hD.lattice_smul_mem_endStrip_iff i a d).2 hp⟩,
          (hD.lattice_smul_mem_endStrip_iff i a d).2 hp⟩
      exact this ▸ .refl
    obtain ⟨L, hch, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen hxy
    refine ⟨x :: L, hch.imp fun p q ⟨z, ⟨hzp, hzs⟩, hzq, _⟩ => ⟨z, ⟨hzp, hzq⟩, hzs⟩, rfl, ?_⟩
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hlast]
  obtain ⟨P, hP⟩ := hreach 1 0
  obtain ⟨Q, hQ⟩ := hreach 0 1
  simp only [zpow_one, zpow_zero, mul_one, one_mul] at hP hQ
  refine ⟨x, P, Q, ⟨p, hx⟩, hP, hQ, ?_⟩
  rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply]
  have hQ' := hlat 1 0 _ _ Q hQ
  have hP' := hlat 0 1 _ _ P hP
  simp only [zpow_one, zpow_zero, mul_one, one_mul] at hP' hQ'
  simp only [loopWord, map_mul, map_inv, translateWord_pathWord]
  rw [hpath P _ _ hP, hpath Q _ _ hQ, hpath _ _ _ hP', hpath _ _ _ hQ', ← mul_assoc (l i),
    ← hD.meridian_mul_longitude i, mul_assoc (m i)]
  group

end IsCoreCover

end Canon

end
