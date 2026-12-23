/-
The groups of tangles in the slab up to congruence as monoids of string links.
-/
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Degree
import Canon.Lemmas.Links5.Proofs.SlabTangle.Congruence
import Canon.Published5.StringLinkTower

/-!
# Classes of tangles and of string links

Without fixed lines only even weights matter, and the group of tangles modulo a weight is the
monoid of string links in the thickened plane modulo `C_k`-equivalence, where `k` is half the
weight, rounded up. Its levels are the submonoids of the string links that are `C_j`-equivalent to
the trivial one. In a product the first tangle is on top and the first string link at the bottom, so
that the products are opposite.

With fixed lines `C_k`-equivalence still implies congruence modulo the weight `2 * k`.

## Main definitions

- `Links5.tangleClass`: the class of a string link as a class of tangles;
- `Links5.classesEquiv`: without fixed lines, the isomorphism of the monoids of classes.

## Main results

- `Links5.cEquiv_le_ker_tangleClass`: `C_k`-equivalent string links are congruent tangles;
- `Links5.cEquiv_mk_verticalEquiv_iff`: without fixed lines the two relations agree;
- `Links5.classesEquiv_cProjection`: the projections agree;
- `Links5.mem_cFiltrationQuot_iff`: the levels agree.
-/

open Clasper StringLinkClass MulOpposite
open Canon (SlabTangle)
open Canon.SlabTangle (Classes cls project level IsCongruent)
open scoped Manifold ContDiff

noncomputable section

namespace Links5

attribute [local instance] fact_finrank_plane

variable {n h k v w : ℕ}

/-- **Tangles whose string links have `C_k`-equivalent classes are congruent** modulo `2 * k`. -/
theorem isCongruent_of_cEquiv (hk : 1 ≤ k) {X Y : SlabTangle n h}
    (hXY : cEquiv (planeOrientation n h) (feet n h) k (mk (verticalEquiv n h X))
      (mk (verticalEquiv n h Y))) : IsCongruent (2 * k) X Y :=
  isCongruent_of_isCkEquivalent hk ((cEquiv_mk_iff_isCkEquivalent hk).1 hXY)

/-- Without fixed lines congruence modulo a weight is that modulo the next even number. -/
theorem isCongruent_iff_two_mul {X Y : SlabTangle n 0} :
    IsCongruent w X Y ↔ IsCongruent (2 * ((w + 1) / 2)) X Y := by
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' w
  · rw [show (2 * a + 1) / 2 = a by omega]
  · rw [show (2 * a + 1 + 1) / 2 = a + 1 by omega]
    exact ⟨fun h => h.succ_of_odd, fun h => h.of_le (by omega)⟩

/-- **Congruence of tangles without fixed lines is `C_k`-equivalence of classes**, where `k` is half
the weight. -/
theorem cEquiv_mk_verticalEquiv_iff (hw : 1 ≤ w) {X Y : SlabTangle n 0} :
    cEquiv (planeOrientation n 0) (feet n 0) ((w + 1) / 2) (mk (verticalEquiv n 0 X))
      (mk (verticalEquiv n 0 Y)) ↔ IsCongruent w X Y := by
  have hk : 1 ≤ (w + 1) / 2 := by omega
  rw [isCongruent_iff_two_mul]
  exact (cEquiv_mk_iff_isCkEquivalent hk).trans (isCongruent_iff_isCkEquivalent hk).symm

variable (n h w) in
/-- The class of a string link as the class of a tangle. The products are opposite. -/
def tangleClass : StringLinkClass (𝓡 2) (feet n h) →* (Classes n h w)ᵐᵒᵖ where
  toFun := Quot.lift (fun γ => op (cls w ((verticalEquiv n h).symm γ))) fun γ γ' hγ =>
    congrArg op (SlabTangle.IsIsotopic.cls_congr (isotopic_verticalEquiv_iff.1 (by simpa using hγ)))
  map_one' := congrArg op (congrArg (cls w) ((Equiv.symm_apply_eq _).2 verticalEquiv_straight.symm))
  map_mul' := by
    rintro ⟨γ⟩ ⟨γ'⟩
    refine congrArg op (congrArg (cls w) ((Equiv.symm_apply_eq _).2 ?_))
    rw [verticalEquiv_stackOn, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The class of the string link of a tangle. -/
@[simp] theorem tangleClass_mk_verticalEquiv (X : SlabTangle n h) :
    tangleClass n h w (mk (verticalEquiv n h X)) = op (cls w X) :=
  congrArg op (congrArg (cls w) ((verticalEquiv n h).symm_apply_apply X))

/-- Every class of string links is that of a tangle. -/
theorem exists_mk_verticalEquiv_eq (a : StringLinkClass (𝓡 2) (feet n h)) :
    ∃ X : SlabTangle n h, mk (verticalEquiv n h X) = a := by
  obtain ⟨γ, rfl⟩ := exists_mk_eq a
  exact ⟨(verticalEquiv n h).symm γ, by rw [Equiv.apply_symm_apply]⟩

/-- Every class of tangles is that of a string link. -/
theorem tangleClass_surjective : Function.Surjective (tangleClass n h w) := fun q => by
  obtain ⟨X, hX⟩ := SlabTangle.cls_surjective w (unop q)
  exact ⟨mk (verticalEquiv n h X), by rw [tangleClass_mk_verticalEquiv, hX, op_unop]⟩

/-- **`C_k`-equivalent string links are congruent tangles** modulo `2 * k`. -/
theorem cEquiv_le_ker_tangleClass (hk : 1 ≤ k) :
    cEquiv (planeOrientation n h) (feet n h) k ≤ Con.ker (tangleClass n h (2 * k)) := by
  intro a b hab
  obtain ⟨X, rfl⟩ := exists_mk_verticalEquiv_eq a
  obtain ⟨Y, rfl⟩ := exists_mk_verticalEquiv_eq b
  rw [Con.ker_apply, tangleClass_mk_verticalEquiv, tangleClass_mk_verticalEquiv]
  exact congrArg op (SlabTangle.cls_eq_iff.2 (isCongruent_of_cEquiv hk hab))

/-- **Without fixed lines the two relations agree.** -/
theorem ker_tangleClass (hw : 1 ≤ w) : Con.ker (tangleClass n 0 w) =
    cEquiv (planeOrientation n 0) (feet n 0) ((w + 1) / 2) := by
  ext a b
  obtain ⟨X, rfl⟩ := exists_mk_verticalEquiv_eq a
  obtain ⟨Y, rfl⟩ := exists_mk_verticalEquiv_eq b
  rw [Con.ker_apply, tangleClass_mk_verticalEquiv, tangleClass_mk_verticalEquiv, op_inj,
    SlabTangle.cls_eq_iff, cEquiv_mk_verticalEquiv_iff hw]

variable (n) in
/-- **The monoid of string links in the thickened plane modulo `C_k`-equivalence** is the group of
tangles without fixed lines modulo a weight, where `k` is half the weight. -/
def classesEquiv (hw : 1 ≤ w) : (cEquiv (planeOrientation n 0) (feet n 0) ((w + 1) / 2)).Quotient ≃*
    (Classes n 0 w)ᵐᵒᵖ :=
  (Con.congr (.refl _) (by rw [← ker_tangleClass hw]; rfl)).trans
    (Con.quotientKerEquivOfSurjective (tangleClass n 0 w) tangleClass_surjective)

/-- The isomorphism on classes. -/
@[simp] theorem classesEquiv_mk' (hw : 1 ≤ w) (a : StringLinkClass (𝓡 2) (feet n 0)) :
    classesEquiv n hw ((cEquiv (planeOrientation n 0) (feet n 0) _).mk' a) = tangleClass n 0 w a :=
  rfl

/-- **The projections agree.** -/
theorem classesEquiv_cProjection (hv : 1 ≤ v) (hvw : v ≤ w)
    (q : (cEquiv (planeOrientation n 0) (feet n 0) ((w + 1) / 2)).Quotient) :
    classesEquiv n hv (Published5.cProjection (cEquiv_le (by omega) (by omega)) q) =
      op (project hvw (unop (classesEquiv n (hv.trans hvw) q))) := by
  obtain ⟨a, rfl⟩ := Con.mk'_surjective q
  obtain ⟨X, rfl⟩ := exists_mk_verticalEquiv_eq a
  show classesEquiv n hv ((cEquiv _ _ _).mk' _) = _
  rw [classesEquiv_mk', classesEquiv_mk', tangleClass_mk_verticalEquiv,
    tangleClass_mk_verticalEquiv, unop_op, SlabTangle.project_cls]

/-- **The levels agree.** -/
theorem mem_cFiltrationQuot_iff (hv : 1 ≤ v) (hw : 1 ≤ w)
    (q : (cEquiv (planeOrientation n 0) (feet n 0) ((w + 1) / 2)).Quotient) :
    q ∈ cFiltrationQuot (planeOrientation n 0) (feet n 0) ((v + 1) / 2) ((w + 1) / 2) ↔
      unop (classesEquiv n hw q) ∈ level n 0 w v := by
  obtain ⟨a, rfl⟩ := Con.mk'_surjective q
  obtain ⟨X, rfl⟩ := exists_mk_verticalEquiv_eq a
  have hl : cls w X ∈ level n 0 w v ↔ IsCongruent (min v w) X (SlabTangle.straight n 0) := by
    rw [level, MonoidHom.mem_ker, SlabTangle.project_cls, ← SlabTangle.cls_straight,
      SlabTangle.cls_eq_iff]
  rw [classesEquiv_mk', tangleClass_mk_verticalEquiv, unop_op, hl,
    ← cEquiv_mk_verticalEquiv_iff (le_min hv hw), mk_verticalEquiv_straight]
  constructor
  · rintro ⟨b, hb, hab⟩
    exact (cEquiv _ _ _).trans ((cEquiv _ _ _).symm (cEquiv_le (by omega) (by omega)
      ((Con.eq _).1 hab))) (cEquiv_le (by omega) (by omega) hb)
  · intro h
    rcases le_total v w with hvw | hvw
    · rw [min_eq_left hvw] at h
      exact ⟨_, h, rfl⟩
    · rw [min_eq_right hvw] at h
      exact ⟨1, one_mem _, (Con.eq _).2 ((cEquiv _ _ _).symm h)⟩

end Links5
