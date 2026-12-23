/-
The transport of strands across a corner and the morphisms that commute with it.
-/
import Canon.Lemmas.QuantumMatrix.Basic
import Canon.Lemmas.SLnSkein.VectorCategory

/-!
# Transport of strands across a corner

Let `T x`, for the two directions `x` of a strand, be matrices over an algebra `B`, the values of
the two simple arcs at a corner. A word of strands crosses the corner with the product of the
entries of its strands, the bottom strand first. A morphism of words is equivariant for `T` when
it can be moved across the corner.

The equivariant morphisms are closed under composition, tensor product and sums. If the matrix of
one direction is a quantum matrix and the matrix of the other is, bent by the turns, its inverse
on both sides, then all crossings, all turns and all twists are equivariant: a web may be moved
across the corner.

## Main definitions

* `SLnSkein.wordTransport v T u`: the transport of a word.
* `SLnSkein.IsEquivariant v T f`: `f` moves across the corner.
* `SLnSkein.IsCorner v T`: the relations of the values at one corner.

## Main results

* `SLnSkein.IsCorner.isEquivariant_crossing`, `SLnSkein.IsCorner.isEquivariant_cupMat`,
  `SLnSkein.IsCorner.isEquivariant_capMat`: the generators are equivariant.
* `SLnSkein.IsCorner.isEquivariant_braid`, `SLnSkein.IsCorner.isEquivariant_twist`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe u w

namespace SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} {B : Type w} [Ring B] [Algebra R B] {v : Rˣ}
  {T : Bool → Fin n → Fin n → B}

/-- The transport of a word across a corner: the product of the entries of the strands, the bottom
strand first. -/
def wordTransport (v : Rˣ) (T : Bool → Fin n → Fin n → B) :
    ∀ u : Word Bool, ((vectorBraiding n v).val u).ι → ((vectorBraiding n v).val u).ι → B
  | .unit => fun _ _ => 1
  | .gen x => T x
  | .tensor l r => fun p q => wordTransport v T r p.2 q.2 * wordTransport v T l p.1 q.1

omit [Algebra R B] in
/-- The transport of a juxtaposition. -/
theorem wordTransport_tensor (l r : Word Bool)
    (p q : ((vectorBraiding n v).val (.tensor l r)).ι) :
    wordTransport v T (.tensor l r) p q =
      wordTransport v T r p.2 q.2 * wordTransport v T l p.1 q.1 := rfl

/-- A morphism of words is equivariant for `T` when it gives the same value on either side of the
corner. -/
def IsEquivariant (v : Rˣ) (T : Bool → Fin n → Fin n → B) {u w : Word Bool}
    (f : (vectorBraiding (R := R) n v).val u ⟶ (vectorBraiding n v).val w) : Prop :=
  ∀ p q, ∑ j, f p j • wordTransport v T w j q = ∑ i, f i q • wordTransport v T u p i

namespace IsEquivariant

/-- Identities are equivariant. -/
theorem id (u : Word Bool) :
    IsEquivariant v T (u := u) (w := u) (𝟙 ((vectorBraiding (R := R) n v).val u)) := fun p q => by
  simp [RMat.id_apply]

/-- Composites of equivariant morphisms are equivariant. -/
theorem comp {u w z : Word Bool} {f : (vectorBraiding (R := R) n v).val u ⟶ (vectorBraiding n v).val w}
    {g : (vectorBraiding (R := R) n v).val w ⟶ (vectorBraiding n v).val z}
    (hf : IsEquivariant v T f) (hg : IsEquivariant v T g) : IsEquivariant v T (f ≫ g) := by
  intro p q
  calc ∑ k, (f ≫ g) p k • wordTransport v T z k q
      = ∑ j, f p j • ∑ k, g j k • wordTransport v T z k q := by
        simp only [RMat.comp_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
        exact Finset.sum_comm
    _ = ∑ j, f p j • ∑ l, g l q • wordTransport v T w j l := by simp only [hg _ q]
    _ = ∑ l, g l q • ∑ j, f p j • wordTransport v T w j l := by
        simp only [Finset.smul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    _ = ∑ l, g l q • ∑ i, f i l • wordTransport v T u p i := by simp only [hf p]
    _ = ∑ i, (f ≫ g) i q • wordTransport v T u p i := by
        simp only [RMat.comp_apply, Finset.sum_smul, Finset.smul_sum, smul_smul, mul_comm (g _ q)]
        exact Finset.sum_comm

/-- Sums of equivariant morphisms are equivariant. -/
theorem add {u w : Word Bool}
    {f g : (vectorBraiding (R := R) n v).val u ⟶ (vectorBraiding n v).val w}
    (hf : IsEquivariant v T f) (hg : IsEquivariant v T g) : IsEquivariant v T (f + g) := fun p q => by
  simp only [RMat.add_apply, add_smul, Finset.sum_add_distrib, hf p q, hg p q]

/-- Multiples of equivariant morphisms are equivariant. -/
theorem smul {u w : Word Bool}
    {f : (vectorBraiding (R := R) n v).val u ⟶ (vectorBraiding n v).val w}
    (hf : IsEquivariant v T f) (c : R) : IsEquivariant v T (c • f) := fun p q => by
  simp only [RMat.smul_apply, mul_smul, ← Finset.smul_sum, hf p q]

/-- The inverse of an equivariant isomorphism is equivariant. -/
theorem inv {u w : Word Bool}
    {e : (vectorBraiding (R := R) n v).val u ≅ (vectorBraiding n v).val w}
    (h : IsEquivariant v T e.hom) : IsEquivariant v T e.inv := by
  intro p q
  have hi : ∀ a b, ∑ k, e.inv a k * e.hom k b = if a = b then (1 : R) else 0 := fun a b => by
    rw [← RMat.comp_apply, e.inv_hom_id, RMat.id_apply]
  have ho : ∀ a b, ∑ k, e.hom a k * e.inv k b = if a = b then (1 : R) else 0 := fun a b => by
    rw [← RMat.comp_apply, e.hom_inv_id, RMat.id_apply]
  calc ∑ j, e.inv p j • wordTransport v T u j q
      = ∑ j, e.inv p j • ∑ b, (if b = q then (1 : R) else 0) • wordTransport v T u j b := by
        simp
    _ = ∑ j, e.inv p j • ∑ i, e.inv i q • ∑ b, e.hom b i • wordTransport v T u j b := by
        refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
        simp only [Finset.smul_sum, smul_smul, mul_comm (e.inv _ q)]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_smul, ho]
    _ = ∑ j, e.inv p j • ∑ i, e.inv i q • ∑ k, e.hom j k • wordTransport v T w k i := by
        simp only [h _ _]
    _ = ∑ i, e.inv i q • ∑ k, (∑ j, e.inv p j * e.hom j k) • wordTransport v T w k i := by
        simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring_nf
    _ = ∑ i, e.inv i q • wordTransport v T w p i := by simp [hi]

/-- Whiskering on the left keeps a morphism equivariant. -/
theorem whiskerLeft (x : Word Bool) {u w : Word Bool}
    {f : (vectorBraiding (R := R) n v).val u ⟶ (vectorBraiding n v).val w}
    (hf : IsEquivariant v T f) :
    IsEquivariant v T (u := .tensor x u) (w := .tensor x w)
      ((vectorBraiding n v).val x ◁ f) := fun p q => by
  rw [RMat.sum_tensorObj, RMat.sum_tensorObj]
  simp only [RMat.whiskerLeft_apply, ite_smul, zero_smul, wordTransport_tensor]
  rw [Finset.sum_comm, Finset.sum_comm (γ := ((vectorBraiding n v).val x).ι)]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← smul_mul_assoc,
    ← Finset.sum_mul, hf p.2 q.2]

/-- Whiskering on the right keeps a morphism equivariant. -/
theorem whiskerRight {u w : Word Bool}
    {f : (vectorBraiding (R := R) n v).val u ⟶ (vectorBraiding n v).val w}
    (hf : IsEquivariant v T f) (x : Word Bool) :
    IsEquivariant v T (u := .tensor u x) (w := .tensor w x)
      (f ▷ (vectorBraiding n v).val x) := fun p q => by
  rw [RMat.sum_tensorObj, RMat.sum_tensorObj]
  simp only [RMat.whiskerRight_apply, ite_smul, zero_smul, wordTransport_tensor,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [← mul_smul_comm, ← Finset.mul_sum, hf p.1 q.1]

/-- A bijection of indices that carries one transport to the other is equivariant. -/
theorem of_perm {u w : Word Bool}
    {e : ((vectorBraiding (R := R) n v).val u).ι → ((vectorBraiding (R := R) n v).val w).ι}
    (he : Function.Bijective e)
    (h : ∀ p q, wordTransport v T w (e p) (e q) = wordTransport v T u p q) :
    IsEquivariant v T (RMat.perm (R := R) e) := fun p q => by
  obtain ⟨i, rfl⟩ := he.2 q
  simp [RMat.perm, he.1.eq_iff, h]

/-- The associator is equivariant. -/
theorem associator (x y z : Word Bool) :
    IsEquivariant v T (u := .tensor (.tensor x y) z) (w := .tensor x (.tensor y z))
      (α_ ((vectorBraiding (R := R) n v).val x) ((vectorBraiding n v).val y)
        ((vectorBraiding n v).val z)).hom :=
  of_perm (u := .tensor (.tensor x y) z) (w := .tensor x (.tensor y z))
    ⟨fun _ _ h => congrArg (RMat.assocInvFun _ _ _) h,
      fun q => ⟨RMat.assocInvFun _ _ _ q, rfl⟩⟩ fun _ _ => mul_assoc _ _ _

/-- The left unitor is equivariant. -/
theorem leftUnitor (x : Word Bool) :
    IsEquivariant v T (u := .tensor .unit x) (w := x)
      (λ_ ((vectorBraiding (R := R) n v).val x)).hom :=
  of_perm (u := .tensor .unit x) (w := x)
    ⟨fun _ _ h => Prod.ext rfl h, fun q => ⟨(PUnit.unit, q), rfl⟩⟩ fun _ _ => (mul_one _).symm

/-- The right unitor is equivariant. -/
theorem rightUnitor (x : Word Bool) :
    IsEquivariant v T (u := .tensor x .unit) (w := x)
      (ρ_ ((vectorBraiding (R := R) n v).val x)).hom :=
  of_perm (u := .tensor x .unit) (w := x)
    ⟨fun _ _ h => Prod.ext h rfl, fun q => ⟨(q, PUnit.unit), rfl⟩⟩ fun _ _ => (one_mul _).symm

/-- The inverse associator is equivariant. -/
theorem associator_inv (x y z : Word Bool) :
    IsEquivariant v T (u := .tensor x (.tensor y z)) (w := .tensor (.tensor x y) z)
      (α_ ((vectorBraiding (R := R) n v).val x) ((vectorBraiding n v).val y)
        ((vectorBraiding n v).val z)).inv :=
  inv (u := .tensor (.tensor x y) z) (w := .tensor x (.tensor y z)) (associator x y z)

/-- The inverse left unitor is equivariant. -/
theorem leftUnitor_inv (x : Word Bool) :
    IsEquivariant v T (u := x) (w := .tensor .unit x)
      (λ_ ((vectorBraiding (R := R) n v).val x)).inv :=
  inv (u := .tensor .unit x) (w := x) (leftUnitor x)

/-- The inverse right unitor is equivariant. -/
theorem rightUnitor_inv (x : Word Bool) :
    IsEquivariant v T (u := x) (w := .tensor x .unit)
      (ρ_ ((vectorBraiding (R := R) n v).val x)).inv :=
  inv (u := .tensor x .unit) (w := x) (rightUnitor x)

end IsEquivariant

/-- The relations between the values of the two simple arcs at a corner: those of one direction
form a quantum matrix, and those of the other, bent by the turns, are its inverse on both
sides. -/
structure IsCorner (v : Rˣ) (T : Bool → Fin n → Fin n → B) : Prop where
  /-- The arcs of one direction form a quantum matrix. -/
  isQMatrix : QuantumGroup.IsQMatrix (qParam n v)⁻¹ (T true)
  /-- A turn moves across the corner from the right. -/
  cup : ∀ a b : Fin n, ∑ r, (wallConst v r : R) • (T false r.rev b * T true r a) =
    if b = a.rev then algebraMap R B (wallConst v a : R) else 0
  /-- A turn moves across the corner from the left. -/
  cap : ∀ a b : Fin n, ∑ r, (↑(wallConst v r)⁻¹ : R) • (T true b r * T false a r.rev) =
    if a = b.rev then algebraMap R B (↑(wallConst v b)⁻¹ : R) else 0

/-- Moving a crossing across a corner, in entries. -/
theorem isEquivariant_pairMat_iff {x y x' y' : Bool} (W : Fin n → Fin n → Fin n → Fin n → R) :
    IsEquivariant v T (u := .tensor (.gen x) (.gen y)) (w := .tensor (.gen x') (.gen y'))
        (pairMat W) ↔
      ∀ a b e f, ∑ c, ∑ d, W a b c d • (T y' d f * T x' c e) =
        ∑ c, ∑ d, W c d e f • (T y b d * T x a c) := by
  refine ⟨fun h a b e f => ?_, fun h p q => ?_⟩
  · exact ((RMat.sum_tensorObj _).symm.trans (h (a, b) (e, f))).trans (RMat.sum_tensorObj _)
  · exact ((RMat.sum_tensorObj _).trans (h p.1 p.2 q.1 q.2)).trans (RMat.sum_tensorObj _).symm

/-- The turn bent around a crossing, as a composite. -/
theorem pairMat_bend_eq (W : Fin n → Fin n → Fin n → Fin n → R)
    (hc : ∀ a b c d, bend v W a b c d = bend v W c d a b) :
    (pairMat (bend v W) : strandObj R n ⊗ strandObj R n ⟶ _) =
      (ρ_ _).inv ≫ (strandObj R n ⊗ strandObj R n) ◁ cupMat v ≫ (α_ _ _ _).hom ≫
        strandObj R n ◁ ((α_ _ _ _).inv ≫ pairMat W ▷ strandObj R n ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv ≫ capMat v ▷ (strandObj R n ⊗ strandObj R n) ≫ (λ_ _).hom := by
  ext ⟨a, b⟩ ⟨e, d⟩
  rw [RMat.rightUnitor_inv, RMat.perm_comp_apply, RMat.whiskerLeft_comp_apply]
  refine Eq.trans ?_ (RMat.sum_tensorObj _).symm
  simp only [RMat.associator_comp_apply, RMat.whiskerLeft_comp_apply]
  have hin : ∀ (r t : Fin n) (x : (strandObj R n ⊗ (strandObj R n ⊗ strandObj R n)).ι),
      ((α_ (strandObj R n) (strandObj R n) (strandObj R n)).inv ≫
        (pairMat W ▷ strandObj R n) ≫ (α_ _ _ _).hom) (b, r, t) x =
        if t = x.2.2 then W b r x.1 x.2.1 else 0 := fun r t x => by
    exact ((RMat.associator_inv_comp_apply _ _ _).trans (RMat.comp_associator_apply _ _ _)).trans
      (RMat.whiskerRight_apply _ _ _ _)
  have hout : ∀ x : (strandObj R n ⊗ (strandObj R n ⊗ strandObj R n)).ι,
      ((α_ (strandObj R n) (strandObj R n) (strandObj R n ⊗ strandObj R n)).inv ≫
        capMat v ▷ (strandObj R n ⊗ strandObj R n) ≫ (λ_ _).hom) (a, x) (e, d) =
        if x.2 = (e, d) then capMat v (a, x.1) PUnit.unit else 0 := fun x => by
    refine ((RMat.associator_inv_comp_apply _ _ _).trans
      (RMat.whiskerRight_comp_apply _ _ _ _ _)).trans ((RMat.sum_unitObj _).trans ?_)
    rw [RMat.leftUnitor_hom, RMat.perm]
    simp
  simp only [hin, hout]
  simp only [RMat.sum_tensorObj, pairMat, cupMat, capMat, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single d.rev (fun x _ hx => ?_) (by simp), Finset.sum_eq_single a.rev
    (fun x _ hx => ?_) (by simp)]
  · simp only [Fin.rev_rev, if_true]
    rw [hc, bend, inv_wallConst_eq v a.rev d.rev, Fin.rev_rev, Fin.rev_rev]
    simp only [Units.val_mul, mul_inv]
    linear_combination -((wallConst v a : R) * ↑(wallConst v d)⁻¹ * W b d.rev a.rev e) *
      Units.mul_inv (wallConst v d.rev)
  · rw [if_neg (fun h => hx (by rw [h, Fin.rev_rev]))]
  · simp [show x.rev ≠ d from fun h => hx (by rw [← h, Fin.rev_rev])]

namespace IsCorner

variable (hT : IsCorner v T)

include hT in
/-- A turn with the first direction above, with its ends on the right, is equivariant. -/
theorem isEquivariant_cupMat_true :
    IsEquivariant v T (u := .unit) (w := .tensor (.gen true) (.gen false)) (cupMat v) := by
  intro p q
  refine ((RMat.sum_tensorObj _).trans ?_).trans (RMat.sum_unitObj _).symm
  refine Eq.trans ?_ ((hT.cup q.1 q.2).trans ?_)
  · refine Finset.sum_congr rfl fun r _ => ?_
    simp [cupMat, wordTransport, Finset.sum_ite_eq', ite_smul]
  · simp only [cupMat, wordTransport]
    split_ifs <;> simp [Algebra.algebraMap_eq_smul_one]

include hT in
/-- A turn with the second direction above, with its ends on the left, is equivariant. -/
theorem isEquivariant_capMat_true :
    IsEquivariant v T (u := .tensor (.gen false) (.gen true)) (w := .unit) (capMat v) := by
  intro p q
  refine ((RMat.sum_unitObj _).trans ?_).trans (RMat.sum_tensorObj _).symm
  refine Eq.trans (Eq.trans ?_ (hT.cap p.1 p.2).symm) ?_
  · simp only [capMat, wordTransport]
    split_ifs <;> simp [Algebra.algebraMap_eq_smul_one]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [capMat, wordTransport, Finset.sum_ite_eq', ite_smul]

include hT in
/-- **The positive crossing of two strands of the first direction moves across the corner.** -/
theorem isEquivariant_rPos :
    IsEquivariant v T (u := .tensor (.gen true) (.gen true))
      (w := .tensor (.gen true) (.gen true)) (pairMat (rPos v)) := by
  rw [isEquivariant_pairMat_iff]
  intro a b e f
  obtain ⟨hrow, hcol, hanti, hdiag⟩ := hT.isQMatrix
  have hl : ∑ c, ∑ d, rPos v a b c d • (T true d f * T true c e) =
      posSwap v a b • (T true a f * T true b e) + posStay v a b • (T true b f * T true a e) := by
    simp [rPos, add_smul, Finset.sum_add_distrib, ite_smul, ite_and]
  have hr : ∑ c, ∑ d, rPos v c d e f • (T true b d * T true a c) =
      posSwap v e f • (T true b e * T true a f) + posStay v e f • (T true b f * T true a e) := by
    simp [rPos, posSwap, eq_comm, add_smul, Finset.sum_add_distrib, ite_smul, ite_and]
  rw [hl, hr]
  have hq : (qParam n v : R) * ↑(qParam n v)⁻¹ = 1 := Units.mul_inv _
  simp only [posSwap, posStay, inv_inv] at *
  rcases lt_trichotomy a b with hab | rfl | hab <;> rcases lt_trichotomy e f with hef | rfl | hef
  all_goals try simp only [hab, hab.ne, hab.ne', hab.not_gt, if_true, if_false]
  all_goals try simp only [hef, hef.ne, hef.ne', hef.not_gt, if_true, if_false]
  all_goals try simp only [lt_irrefl, if_true, if_false]
  all_goals simp only [Units.val_pow_eq_pow_val]
  · rw [hanti a b e f hab hef]
  · rw [hcol a b e hab]
    match_scalars
    linear_combination -(↑v⁻¹ : R) ^ 2 * hq
  · rw [hdiag a b f e hab hef, hanti a b f e hab hef]
    match_scalars <;> ring
  · rw [hrow a e f hef]
    match_scalars
    linear_combination (↑v⁻¹ : R) ^ 2 * hq
  · rw [hrow a f e hef]
    match_scalars
    ring
  · rw [hdiag b a e f hab hef]
    match_scalars <;> ring
  · rw [hcol b a e hab]
    match_scalars
    ring
  · rw [hanti b a f e hab hef]

include hT in
/-- The negative crossing of two strands of the first direction. -/
theorem isEquivariant_rNeg :
    IsEquivariant v T (u := .tensor (.gen true) (.gen true))
      (w := .tensor (.gen true) (.gen true)) (pairMat (rNeg v)) := by
  have h := hT.isEquivariant_rPos
  have := IsEquivariant.inv (e := crossing v true true) (u := .tensor (.gen true) (.gen true))
    (w := .tensor (.gen true) (.gen true)) (by simpa [crossing, crossWeight] using h)
  simpa [crossing, crossInvWeight] using this

include hT in
/-- Bending a crossing with a strand of the first direction gives one with the second. -/
theorem isEquivariant_bend {y : Bool} {W : Fin n → Fin n → Fin n → Fin n → R}
    (hc : ∀ a b c d, bend v W a b c d = bend v W c d a b)
    (hW : IsEquivariant v T (u := .tensor (.gen y) (.gen true))
      (w := .tensor (.gen true) (.gen y)) (pairMat W)) :
    IsEquivariant v T (u := .tensor (.gen false) (.gen y)) (w := .tensor (.gen y) (.gen false))
      (pairMat (bend v W)) := by
  rw [pairMat_bend_eq W hc]
  exact (IsEquivariant.rightUnitor_inv (.tensor (.gen false) (.gen y))).comp
    ((hT.isEquivariant_cupMat_true.whiskerLeft (.tensor (.gen false) (.gen y))).comp
      ((IsEquivariant.associator (.gen false) (.gen y) (.tensor (.gen true) (.gen false))).comp
        ((((IsEquivariant.associator_inv (.gen y) (.gen true) (.gen false)).comp
            ((hW.whiskerRight (.gen false)).comp
              (IsEquivariant.associator (.gen true) (.gen y) (.gen false)))).whiskerLeft
                (.gen false)).comp
          ((IsEquivariant.associator_inv (.gen false) (.gen true)
              (.tensor (.gen y) (.gen false))).comp
            ((hT.isEquivariant_capMat_true.whiskerRight (.tensor (.gen y) (.gen false))).comp
              (IsEquivariant.leftUnitor (.tensor (.gen y) (.gen false))))))))

include hT in
/-- **All crossings move across the corner.** -/
theorem isEquivariant_crossing (x y : Bool) :
    IsEquivariant v T (u := .tensor (.gen x) (.gen y)) (w := .tensor (.gen y) (.gen x))
      (crossing v x y).hom := by
  have h1 : IsEquivariant v T (u := .tensor (.gen false) (.gen true))
      (w := .tensor (.gen true) (.gen false)) (crossing v false true).hom := by
    have := hT.isEquivariant_bend (bend_comm (rNeg_rev v) (rNeg_eq_zero v)) hT.isEquivariant_rNeg
    simpa [crossing, crossWeight, bend_rNeg] using this
  have h2 : IsEquivariant v T (u := .tensor (.gen true) (.gen false))
      (w := .tensor (.gen false) (.gen true)) (crossing v true false).hom := by
    have h := hT.isEquivariant_bend (bend_comm (rPos_rev v) (rPos_eq_zero v)) hT.isEquivariant_rPos
    rw [bend_rPos] at h
    have e : (crossing (n := n) v true false).symm.hom = pairMat (mixPos v) := by
      simp [crossing, crossInvWeight]
    have := IsEquivariant.inv (e := (crossing v true false).symm)
      (u := .tensor (.gen false) (.gen true)) (w := .tensor (.gen true) (.gen false))
      (by rw [e]; exact h)
    simpa using this
  cases x <;> cases y
  · have hb : ∀ a b c d : Fin n, bend v (mixNeg v) a b c d =
        bend v (mixNeg v) c d a b := fun a b c d => by
      rw [bend_mixNeg]
      exact rNeg_comm v a b c d
    have h := hT.isEquivariant_bend (y := false) hb
      (by simpa [crossing, crossWeight] using h1)
    rw [bend_mixNeg] at h
    have e : (crossing (n := n) v false false).symm.hom = pairMat (rNeg v) := by
      simp [crossing, crossInvWeight]
    have := IsEquivariant.inv (e := (crossing v false false).symm)
      (u := .tensor (.gen false) (.gen false)) (w := .tensor (.gen false) (.gen false))
      (by rw [e]; exact h)
    simpa using this
  · exact h1
  · exact h2
  · simpa [crossing, crossWeight] using hT.isEquivariant_rPos

include hT in
/-- **All turns with their ends on the right move across the corner.** -/
theorem isEquivariant_cupMat (x : Bool) :
    IsEquivariant v T (u := .unit) (w := .tensor (.gen x) (.gen !x)) (cupMat v) := by
  cases x
  · have h := (hT.isEquivariant_cupMat_true.comp (hT.isEquivariant_crossing true false)).smul
      (curlConst n v : R)
    rw [show cupMat v ≫ (crossing (n := n) v true false).hom = _ from cupMat_crossing v true,
      smul_smul, Units.mul_inv, one_smul] at h
    exact h
  · exact hT.isEquivariant_cupMat_true

include hT in
/-- **All turns with their ends on the left move across the corner.** -/
theorem isEquivariant_capMat (x : Bool) :
    IsEquivariant v T (u := .tensor (.gen !x) (.gen x)) (w := .unit) (capMat v) := by
  cases x
  · have h := ((hT.isEquivariant_crossing true false).comp hT.isEquivariant_capMat_true).smul
      (curlConst n v : R)
    rw [show (crossing (n := n) v true false).hom ≫ capMat v = _ from crossing_capMat v true,
      smul_smul, Units.mul_inv, one_smul] at h
    exact h
  · exact hT.isEquivariant_capMat_true

include hT in
/-- The braiding of a word past a strand is equivariant. -/
theorem isEquivariant_braidR : ∀ (u : Word Bool) (a : Bool),
    IsEquivariant v T (u := .tensor u (.gen a)) (w := .tensor (.gen a) u)
      ((vectorBraiding n v).braidR u a).hom
  | .unit, a => (IsEquivariant.leftUnitor (.gen a)).comp (IsEquivariant.rightUnitor_inv (.gen a))
  | .gen c, a => hT.isEquivariant_crossing c a
  | .tensor l r, a =>
    (IsEquivariant.associator l r (.gen a)).comp
      (((isEquivariant_braidR r a).whiskerLeft l).comp
        ((IsEquivariant.associator_inv l (.gen a) r).comp
          (((isEquivariant_braidR l a).whiskerRight r).comp
            (IsEquivariant.associator (.gen a) l r))))

include hT in
/-- **The braiding of two words moves across the corner.** -/
theorem isEquivariant_braid : ∀ u w : Word Bool,
    IsEquivariant v T (u := .tensor u w) (w := .tensor w u) ((vectorBraiding n v).braid u w).hom
  | u, .unit => (IsEquivariant.rightUnitor u).comp (IsEquivariant.leftUnitor_inv u)
  | u, .gen a => hT.isEquivariant_braidR u a
  | u, .tensor l r =>
    (IsEquivariant.associator_inv u l r).comp
      (((isEquivariant_braid u l).whiskerRight r).comp
        ((IsEquivariant.associator l u r).comp
          (((isEquivariant_braid u r).whiskerLeft l).comp
            (IsEquivariant.associator_inv l r u))))

include hT in
/-- **The twist of a word moves across the corner.** -/
theorem isEquivariant_twist : ∀ u : Word Bool,
    IsEquivariant v T (u := u) (w := u) ((vectorBraiding n v).twist u).hom
  | .unit => IsEquivariant.id .unit
  | .gen a => (IsEquivariant.id (.gen a)).smul _
  | .tensor l r => by
    have h : ((vectorBraiding (R := R) n v).twist (.tensor l r)).hom =
        ((vectorBraiding n v).braid l r).hom ≫ ((vectorBraiding n v).braid r l).hom ≫
          (((vectorBraiding n v).twist l).hom ▷ (vectorBraiding n v).val r ≫
            (vectorBraiding n v).val l ◁ ((vectorBraiding n v).twist r).hom) := by
      rw [← MonoidalCategory.tensorHom_def]; rfl
    rw [h]
    exact (hT.isEquivariant_braid l r).comp ((hT.isEquivariant_braid r l).comp
      (((isEquivariant_twist l).whiskerRight r).comp ((isEquivariant_twist r).whiskerLeft l)))

end IsCorner

end SLnSkein
