/-
Annular tangles and the closing of the last string on planar algebras given by generators and
relations.
-/
import Canon.PlanarAlgebra.Presented
import Canon.PlanarAlgebra.Trace
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Annular tangles act on presented planar algebras

The consequences of a set of relations are stable under all annular tangles.  So a linear map on
combinations of tangles that kills the consequences of the relations descends to the algebra of
the planar algebra, every annular tangle acts between the algebras, and in particular the last
string can be closed around the right.

## Main definitions and statements

* `PlanarAlgebraB.Presented.liftLinear`: the linear map on the `k`-th algebra induced by a linear
  map on combinations of tangles that vanishes on the consequences of the relations.
* `PlanarAlgebraB.Presented.exists_act`: an annular tangle acts on the algebras.
* `PlanarAlgebraB.Presented.closeRight`: closing the last string around the right, as a linear map
  from the `(k + 1)`-st to the `k`-th algebra.
* `PlanarAlgebraB.Presented.closeRight_incl_mul_mul_incl`: closing the last string commutes with
  products by elements with one string less.
-/

universe u w

namespace PlanarAlgebraB

variable {L : ℕ → Type u}

/-- Closing the last string of a product whose outer factors have a straight last string: the
closing string may be moved past these factors. -/
theorem TangleB.closeRight_addStrand_mul_mul_addStrand {k : ℕ} (X Y : TangleB L false k k)
    (T : TangleB L false (k + 1) (k + 1)) :
    TangleB.closeRight (X.addStrand * T * Y.addStrand) = X * T.closeRight * Y := by
  obtain ⟨x, hx⟩ := X
  obtain ⟨y, hy⟩ := Y
  obtain ⟨t, ht⟩ := T
  have hx0 : x.map (Slice.shift 0) = x := by
    rw [List.map_congr_left (fun g _ => Slice.shift_zero g), List.map_id']
  have hy0 : y.map (Slice.shift 0) = y := by
    rw [List.map_congr_left (fun g _ => Slice.shift_zero g), List.map_id']
  have hcup : Valid (L := L) false (k + 2) [Slice.cup k] k := ⟨Nat.le_refl (k + 2), rfl⟩
  have hv₁ : Valid false k (Slice.cap k :: (x ++ t ++ y ++ [Slice.cup k])) k :=
    ⟨Nat.le_refl k,
      ((((hx.add_right 1).append ht).append (hy.add_right 1)).add_right 1).append hcup⟩
  have hcap : Valid false k (Slice.cap k :: (t ++ [Slice.cup k])) k :=
    ⟨Nat.le_refl k, (ht.add_right 1).append hcup⟩
  have hv₃ : Valid false k (x ++ (Slice.cap k :: (t ++ [Slice.cup k])) ++ y) k :=
    (hx.append hcap).append hy
  refine (IsotopicB.ofWord_eq (w := Slice.cap k :: (x ++ t ++ y ++ [Slice.cup k]))
    (w' := x ++ (Slice.cap k :: (t ++ [Slice.cup k])) ++ y) ?_ hv₁ hv₃)
  -- the cup is moved above `y`
  have e₁ : Slice.cap k :: (x ++ t ++ y ++ [Slice.cup k]) =
      (Slice.cap k :: (x ++ t)) ++ (y.map (Slice.shift 0) ++ [(0 + k + 0, Sum.inl false)]) ++
        [] := by
    simp [hy0, Slice.cup]
  have h₁ := IsotopicB.block_up (s := false) (a := k) (b := k) y 0 0 (Sum.inl false) hy
    (Slice.cap k :: (x ++ t)) [] (e₁ ▸ hv₁)
  -- the cap is moved below `x`
  have e₂ : (Slice.cap k :: (x ++ t)) ++ ((0 + k + 0, Sum.inl false) :: y.map (Slice.shift 0)) ++
        [] =
      [] ++ ((0 + k + 0, Sum.inl true) :: x.map (Slice.shift 0)) ++ (t ++ Slice.cup k :: y) := by
    simp [hx0, hy0, Slice.cup, Slice.cap]
  have e₃ : x ++ (Slice.cap k :: (t ++ [Slice.cup k])) ++ y =
      [] ++ (x.map (Slice.shift 0) ++ [(0 + k + 0, Sum.inl true)]) ++ (t ++ Slice.cup k :: y) := by
    simp [hx0, Slice.cap]
  have h₂ := IsotopicB.block_up (s := false) (a := k) (b := k) x 0 0 (Sum.inl true) hx
    [] (t ++ Slice.cup k :: y) (e₃ ▸ hv₃)
  rw [e₁]
  refine Relation.EqvGen.trans _ _ _ h₁ ?_
  rw [e₂, e₃]
  exact Relation.EqvGen.symm _ _ h₂

/-- Equal lists of slices have the same class, whatever the proofs that they are valid. -/
theorem TangleB.ofWord_congr {s : Bool} {a b : ℕ} {w w' : List (Slice L)} (e : w = w')
    (h : Valid s a w b) (h' : Valid s a w' b) : TangleB.ofWord w h = TangleB.ofWord w' h' := by
  subst e
  rfl

/-- A list of slices put on the strings `p`, …, `p + j - 1` of `n` strings, the region on the
left of string `p` being unshaded, is valid. -/
theorem valid_map_shift {p j n : ℕ} (hp : shade false p = false) (hn : p + j ≤ n)
    {t : List (Slice L)} (ht : Valid false j t j) : Valid false n (t.map (Slice.shift p)) n := by
  have h : Valid (shade false p) j t j := by rw [hp]; exact ht
  have := h.shift (n - (p + j))
  have e : p + j + (n - (p + j)) = n := by omega
  rwa [e] at this

/-- Putting a tangle on the strings `p`, …, `p + j - 1` of `n` straight strings, the region on
the left of string `p` being unshaded, is the action of an annular tangle. -/
theorem AnnularTangle.exists_act_eq_map_shift {p j n : ℕ} (hp : shade false p = false)
    (hn : p + j ≤ n) :
    ∃ A : AnnularTangle L j n, ∀ (t : List (Slice L)) (ht : Valid false j t j),
      A.act (TangleB.ofWord t ht) =
        TangleB.ofWord (t.map (Slice.shift p)) (valid_map_shift hp hn ht) := by
  have hv : Valid (L := Holed L) false n [(p, Sum.inr ⟨j, none⟩)] n ∧
      holes (L := L) [(p, Sum.inr ⟨j, none⟩)] = [j] := by
    refine ⟨⟨⟨hn, hp⟩, ?_⟩, rfl⟩
    show n - j + j = n
    omega
  refine ⟨AnnularTangle.ofWord _ hv, fun t ht => ?_⟩
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  show fill t [(p, Sum.inr ⟨j, none⟩)] = t.map (Slice.shift p)
  simp [fill, Slice.fill]

variable (K : Type w) [CommRing K] (R : Set (Σ j : ℕ, MonoidAlgebra K (TangleB L false j j)))

namespace Presented

/-- The linear map on the `k`-th algebra of a planar algebra given by generators and relations
that is induced by a linear map on combinations of tangles vanishing on the consequences of the
relations. -/
noncomputable def liftLinear {M : Type*} [AddCommGroup M] [Module K M] (k : ℕ)
    (f : MonoidAlgebra K (TangleB L false k k) →ₗ[K] M)
    (h : relationSpan K R k ≤ LinearMap.ker f) : Presented K R k →ₗ[K] M :=
  ((LinearMap.ker (mk K R k).toLinearMap).liftQ f fun x hx =>
      h ((mk_eq_zero_iff K R k x).1 hx)).comp
    ((mk K R k).toLinearMap.quotKerEquivOfSurjective (mk_surjective K R k)).symm.toLinearMap

/-- The induced linear map sends the class of a combination of tangles to its image under the
given map. -/
theorem liftLinear_mk {M : Type*} [AddCommGroup M] [Module K M] (k : ℕ)
    (f : MonoidAlgebra K (TangleB L false k k) →ₗ[K] M)
    (h : relationSpan K R k ≤ LinearMap.ker f) (x : MonoidAlgebra K (TangleB L false k k)) :
    liftLinear K R k f h (mk K R k x) = f x := by
  have e : ((mk K R k).toLinearMap.quotKerEquivOfSurjective (mk_surjective K R k)).symm
      (mk K R k x) = Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  rw [liftLinear, LinearMap.comp_apply, LinearEquiv.coe_coe, e, Submodule.liftQ_apply]

/-- The consequences of the relations are stable under annular tangles. -/
theorem mapDomain_act_mem_relationSpan {j k : ℕ} (A : AnnularTangle L j k)
    {y : MonoidAlgebra K (TangleB L false j j)} (hy : y ∈ relationSpan K R j) :
    MonoidAlgebra.mapDomainLinearMap K K A.act y ∈ relationSpan K R k := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, r, B, hr, rfl⟩ := hy
    obtain ⟨C, hC⟩ := AnnularTangle.exists_comp A B
    refine Submodule.subset_span ⟨i, r, C, hr, ?_⟩
    show MonoidAlgebra.ofCoeff (Finsupp.mapDomain A.act (Finsupp.mapDomain B.act r.coeff)) =
      MonoidAlgebra.ofCoeff (Finsupp.mapDomain C.act r.coeff)
    rw [← Finsupp.mapDomain_comp]
    exact congrArg (fun f => MonoidAlgebra.ofCoeff (Finsupp.mapDomain f r.coeff))
      (funext fun T => (hC T).symm)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy

/-- The action of an annular tangle on combinations of tangles, followed by the passage to
classes, vanishes on the consequences of the relations. -/
theorem relationSpan_le_ker_act {j k : ℕ} (A : AnnularTangle L j k) :
    relationSpan K R j ≤ LinearMap.ker
      ((mk K R k).toLinearMap.comp (MonoidAlgebra.mapDomainLinearMap K K A.act)) := by
  intro y hy
  rw [LinearMap.mem_ker, LinearMap.comp_apply]
  exact (mk_eq_zero_iff K R k _).2 (mapDomain_act_mem_relationSpan K R A hy)

/-- An annular tangle acts on the algebras of a planar algebra given by generators and
relations. -/
theorem exists_act {j k : ℕ} (A : AnnularTangle L j k) :
    ∃ F : Presented K R j →ₗ[K] Presented K R k, ∀ T : TangleB L false j j,
      F (mk K R j (MonoidAlgebra.of K _ T)) = mk K R k (MonoidAlgebra.of K _ (A.act T)) := by
  refine ⟨liftLinear K R j
    ((mk K R k).toLinearMap.comp (MonoidAlgebra.mapDomainLinearMap K K A.act))
    (relationSpan_le_ker_act K R A), fun T => ?_⟩
  rw [liftLinear_mk, LinearMap.comp_apply]
  show mk K R k (MonoidAlgebra.mapDomainLinearMap K K A.act (MonoidAlgebra.single T 1)) = _
  rw [MonoidAlgebra.mapDomainLinearMap_single]
  rfl

/-- Putting the tangles on the strings `p`, …, `p + j - 1` of `n` straight strings acts on the
algebras of a planar algebra given by generators and relations. -/
theorem exists_map_shift {p j n : ℕ} (hp : shade false p = false) (hn : p + j ≤ n) :
    ∃ F : Presented K R j →ₗ[K] Presented K R n, ∀ (t : List (Slice L)) (ht : Valid false j t j),
      F (mk K R j (MonoidAlgebra.of K _ (TangleB.ofWord t ht))) =
        mk K R n (MonoidAlgebra.of K _
          (TangleB.ofWord (t.map (Slice.shift p)) (valid_map_shift hp hn ht))) := by
  obtain ⟨A, hA⟩ := AnnularTangle.exists_act_eq_map_shift (L := L) hp hn
  obtain ⟨F, hF⟩ := exists_act K R A
  exact ⟨F, fun t ht => by rw [hF, hA]⟩

/-- Closing the last string around the right, on the algebras of a planar algebra given by
generators and relations. -/
noncomputable def closeRight (k : ℕ) : Presented K R (k + 1) →ₗ[K] Presented K R k :=
  liftLinear K R (k + 1)
    ((mk K R k).toLinearMap.comp (MonoidAlgebra.mapDomainLinearMap K K TangleB.closeRight))
    (by
      obtain ⟨A, hA⟩ := TangleB.exists_act_eq_closeRight (L := L) k
      have e : (TangleB.closeRight : TangleB L false (k + 1) (k + 1) → TangleB L false k k) = A.act :=
        funext fun T => (hA T).symm
      rw [e]
      exact relationSpan_le_ker_act K R A)

/-- Closing the last string around the right sends the class of a tangle to the class of the
closed tangle. -/
theorem closeRight_mk_of (k : ℕ) (T : TangleB L false (k + 1) (k + 1)) :
    closeRight K R k (mk K R (k + 1) (MonoidAlgebra.of K _ T)) =
      mk K R k (MonoidAlgebra.of K _ T.closeRight) := by
  rw [closeRight, liftLinear_mk, LinearMap.comp_apply]
  show mk K R k (MonoidAlgebra.mapDomainLinearMap K K TangleB.closeRight
    (MonoidAlgebra.single T 1)) = _
  rw [MonoidAlgebra.mapDomainLinearMap_single]
  rfl

/-- The map to the next level sends the class of a tangle to the class of the tangle with one
more string on the right. -/
theorem incl_mk_of_tangle (k : ℕ) (T : TangleB L false k k) :
    incl K R k (mk K R k (MonoidAlgebra.of K _ T)) =
      mk K R (k + 1) (MonoidAlgebra.of K _ T.addStrand) := by
  show mk K R (k + 1) (MonoidAlgebra.mapDomain TangleB.addStrand (MonoidAlgebra.single T 1)) = _
  rw [MonoidAlgebra.mapDomain_single]
  rfl

/-- Closing the last string commutes with products by elements with one string less. -/
theorem closeRight_incl_mul_mul_incl (k : ℕ) (X Y : Presented K R k) (T : Presented K R (k + 1)) :
    closeRight K R k (incl K R k X * T * incl K R k Y) = X * closeRight K R k T * Y := by
  obtain ⟨x, rfl⟩ := mk_surjective K R k X
  obtain ⟨y, rfl⟩ := mk_surjective K R k Y
  obtain ⟨t, rfl⟩ := mk_surjective K R (k + 1) T
  induction x using MonoidAlgebra.induction_on with
  | of X =>
    induction y using MonoidAlgebra.induction_on with
    | of Y =>
      induction t using MonoidAlgebra.induction_on with
      | of T =>
        have hL : incl K R k (mk K R k (MonoidAlgebra.of K _ X)) *
            mk K R (k + 1) (MonoidAlgebra.of K _ T) *
              incl K R k (mk K R k (MonoidAlgebra.of K _ Y)) =
            mk K R (k + 1) (MonoidAlgebra.of K _ (X.addStrand * T * Y.addStrand)) := by
          rw [incl_mk_of_tangle, incl_mk_of_tangle, map_mul, map_mul, map_mul, map_mul]
        have hR : mk K R k (MonoidAlgebra.of K _ X) * mk K R k (MonoidAlgebra.of K _ T.closeRight) *
            mk K R k (MonoidAlgebra.of K _ Y) =
            mk K R k (MonoidAlgebra.of K _ (X * T.closeRight * Y)) := by
          rw [map_mul, map_mul, map_mul, map_mul]
        rw [hL, closeRight_mk_of, closeRight_mk_of, hR,
          TangleB.closeRight_addStrand_mul_mul_addStrand]
      | add t t' ht ht' =>
        rw [map_add, mul_add, add_mul, map_add, ht, ht', map_add, mul_add, add_mul]
      | smul c t ht =>
        rw [map_smul, mul_smul_comm, smul_mul_assoc, map_smul, ht, map_smul, mul_smul_comm,
          smul_mul_assoc]
    | add y y' hy hy' =>
      rw [map_add, map_add, mul_add, map_add, hy, hy', mul_add]
    | smul c y hy =>
      rw [map_smul, map_smul, mul_smul_comm, map_smul, hy, mul_smul_comm]
  | add x x' hx hx' =>
    rw [map_add, map_add, add_mul, add_mul, map_add, hx, hx', add_mul, add_mul]
  | smul c x hx =>
    rw [map_smul, map_smul, smul_mul_assoc, smul_mul_assoc, map_smul, hx, smul_mul_assoc,
      smul_mul_assoc]

end Presented

end PlanarAlgebraB
