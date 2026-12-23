/-
Elements on which a field is locally nilpotent.
-/
import Canon.Lemmas.MainEquivalence.AffineImages.PrincipalOpen
import Canon.Lemmas.MainEquivalence.Irregular.ActionFields

/-!
# Elements on which a vector field is locally nilpotent

Let the commutator with an element of a ring be locally nilpotent. In a module the elements that are
killed by a power of this element form a submodule. This applies to the locally nilpotent
derivations of a smooth algebra, in the ring of differential operators.

## Main definitions

* `AddMonoidHom.nilpotentPart`: the elements on which an additive map is locally nilpotent.
* `Subring.commutatorNilpotent`: this, for the commutator with an element of a ring.
* `Submodule.nilpotentPart`: the submodule.

## Main results

* `AddMonoidHom.mem_nilpotentPart_of_leibniz`: products.
* `Derivation.exists_iterate_commutator_eq_zero`: commutators with a locally nilpotent derivation.
-/

noncomputable section

universe u

open DerivedGeometry DerivedGeometry.SmoothCrystals

namespace AddMonoidHom

variable {N : Type*} [AddCommGroup N]

/-- The elements on which an additive map is locally nilpotent. -/
def nilpotentPart (g : N →+ N) : AddSubgroup N where
  carrier := {x | ∃ n, g^[n] x = 0}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [iterate_map_add, Function.iterate_add_apply g m n y, hn, add_comm m,
      Function.iterate_add_apply, hm, iterate_map_zero, iterate_map_zero, add_zero]
  neg_mem' := fun {x} ⟨n, hn⟩ => ⟨n, by rw [iterate_map_neg, hn, neg_zero]⟩

/-- An additive map that satisfies the rule of Leibniz for a product is locally nilpotent on the
product of two elements on which the maps of the factors are. -/
theorem mem_nilpotentPart_of_leibniz {A M : Type*} [Zero A] [Zero M] {t : A → M → N}
    (ht : ∀ x, t 0 x = 0) (ht' : ∀ a, t a 0 = 0) {f : A → A} {h : M → M} {g : N →+ N}
    (hg : ∀ a x, g (t a x) = t (f a) x + t a (h x)) {a : A} {x : M} (ha : ∃ p, f^[p] a = 0)
    (hx : ∃ q, h^[q] x = 0) : t a x ∈ g.nilpotentPart := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq⟩ := hx
  have key (n p q : ℕ) (hn : p + q ≤ n) (a : A) (x : M) (ha : f^[p] a = 0) (hx : h^[q] x = 0) :
      g^[n] (t a x) = 0 := by
    induction n generalizing p q a x with
    | zero =>
      obtain rfl : p = 0 := by omega
      obtain rfl : a = 0 := ha
      exact ht x
    | succ n ih =>
      rcases p with _ | p
      · obtain rfl : a = 0 := ha
        rw [ht, iterate_map_zero]
      rcases q with _ | q
      · obtain rfl : x = 0 := hx
        rw [ht', iterate_map_zero]
      rw [Function.iterate_succ_apply, hg, iterate_map_add, ih p (q + 1) (by omega) (f a) x ha hx,
        ih (p + 1) q (by omega) a (h x) ha hx, add_zero]
  exact ⟨p + q, key _ p q le_rfl a x hp hq⟩

end AddMonoidHom

/-- The elements of a ring on which the commutator with `d` is locally nilpotent. -/
def Subring.commutatorNilpotent {D : Type*} [Ring D] (d : D) : Subring D :=
  { (AddMonoidHom.mulLeft d - AddMonoidHom.mulRight d).nilpotentPart with
    one_mem' := ⟨1, by
      change d * 1 - 1 * d = 0
      rw [mul_one, one_mul, sub_self]⟩
    mul_mem' := fun hP hQ => AddMonoidHom.mem_nilpotentPart_of_leibniz
      (t := fun P Q : D => P * Q) zero_mul mul_zero (fun P Q => by
        change d * (P * Q) - P * Q * d = (d * P - P * d) * Q + P * (d * Q - Q * d)
        noncomm_ring) hP hQ }

namespace Submodule

variable {D : Type*} [Ring D] {d : D} (hd : ∀ P, ∃ p, (fun P => d * P - P * d)^[p] P = 0)
  (M : Type*) [AddCommGroup M] [Module D M]

/-- **The elements on which an element of a ring is locally nilpotent**, in a module. The commutator
with this element is locally nilpotent. -/
def nilpotentPart : Submodule D M :=
  { (DistribSMul.toAddMonoidHom M d).nilpotentPart with
    smul_mem' := fun P _ hx => AddMonoidHom.mem_nilpotentPart_of_leibniz
      (t := fun (P : D) (x : M) => P • x) (zero_smul D) smul_zero (fun P x => by
        change d • P • x = (d * P - P * d) • x + P • d • x
        rw [sub_smul, mul_smul, mul_smul, sub_add_cancel]) (hd P) hx }

variable {M} in
theorem mem_nilpotentPart {x : M} : x ∈ nilpotentPart hd M ↔ ∃ n : ℕ, d ^ n • x = 0 :=
  exists_congr fun n => by rw [← congrFun (smul_iterate d n) x]; rfl

end Submodule

namespace Derivation

/-- The bracket with a locally nilpotent derivation of an algebra of finite type is locally
nilpotent. -/
theorem exists_iterate_lie_eq_zero {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] {w : Derivation k R R} (hw : ∀ r, ∃ n, w^[n] r = 0)
    (E : Derivation k R R) : ∃ p, (fun E => ⁅w, E⁆)^[p] E = 0 := by
  have key (r : R) : ∃ p, ∀ n, p ≤ n → (fun E => ⁅w, E⁆)^[n] E r = 0 := by
    obtain ⟨q, hq⟩ := hw r
    induction q generalizing r with
    | zero =>
      obtain rfl : r = 0 := hq
      exact ⟨0, fun n _ => map_zero _⟩
    | succ q ih =>
      obtain ⟨p, hp⟩ := ih (w r) hq
      obtain ⟨m, hm⟩ := hw ((fun E => ⁅w, E⁆)^[p] E r)
      have h (j : ℕ) : (fun E => ⁅w, E⁆)^[p + j] E r = w^[j] ((fun E => ⁅w, E⁆)^[p] E r) := by
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [← add_assoc, Function.iterate_succ_apply', Derivation.commutator_apply, ih,
            hp _ (Nat.le_add_right p j), sub_zero, Function.iterate_succ_apply']
      refine ⟨p + m, fun n hn => ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [add_assoc, h, add_comm, Function.iterate_add_apply, hm, iterate_map_zero]
  choose p hp using key
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k R).FG)
  exact ⟨s.sup p, Derivation.ext_of_adjoin_eq_top _ hs fun r hr => hp r _ (Finset.le_sup hr)⟩

/-- The commutator with a locally nilpotent derivation of a smooth algebra is locally nilpotent on
the differential operators. -/
theorem exists_iterate_commutator_eq_zero {k R : Type u} [Field k] [CharZero k] [CommRing R]
    [Algebra k R] [Algebra.Smooth k R] {w : Derivation k R R} (hw : ∀ r, ∃ n, w^[n] r = 0)
    (P : differentialOperators k R) :
    ∃ p, (fun P => w.toOperator * P - P * w.toOperator)^[p] P = 0 := by
  have := DivisionRing.toRatAlgebra (R := k)
  refine SatakeTheory.CoarseFunctor.Spencer.mem_of_derivationOperator_mem
    (Subring.commutatorNilpotent w.toOperator) (fun r => ?_) (fun E => ?_) P
  · obtain ⟨n, hn⟩ := hw r
    have h : Function.Semiconj (mulOperator (k := k) (A := R)) w
        fun P => w.toOperator * P - P * w.toOperator := fun r =>
      Subtype.ext (LinearMap.ext fun s => by
        change w r * s = w (r * s) - r * w s
        rw [w.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_left, mul_comm])
    exact ⟨n, (h.iterate_right n r).symm.trans ((congrArg _ hn).trans (map_zero _))⟩
  · obtain ⟨n, hn⟩ := exists_iterate_lie_eq_zero hw E
    have h : Function.Semiconj (toOperator (k := k) (R := R)) (fun E => ⁅w, E⁆)
        fun P => w.toOperator * P - P * w.toOperator := fun E => rfl
    exact ⟨n, (h.iterate_right n E).symm.trans (congrArg _ hn)⟩

end Derivation
