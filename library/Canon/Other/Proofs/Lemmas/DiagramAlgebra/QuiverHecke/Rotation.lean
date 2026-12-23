import Canon.Other.Proofs.DiagramAlgebra.QuiverHeckeCategory
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.Diagrams

/-!
# Rotating diagrams of the quiver Hecke category by a half turn

A half turn reverses the strands and the order of composition. Together with a change of sign of
the crossings of equal colours it sends the quiver Hecke relations to relations, as soon as
`Q j i (u, v) = Q i j (v, u)`.

## Main definitions

* `Canon.QuiverHecke.rotate`: the half turn of combinations of diagrams.

## Main statements

* `Canon.QuiverHecke.rotate_relation`: relations go to relations.
-/

noncomputable section

namespace Canon

universe u

variable {I : Type u} {k Γ : Type*} [CommRing k] [AddCommGroup Γ]

namespace KLR

/-- An algebra map to an opposite algebra exchanges the arguments of a polynomial. -/
lemma unop_map_evalPair {A B : Type*} [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]
    (f : A →ₐ[k] Bᵐᵒᵖ) (p : MvPolynomial (Fin 2) k) (a b : A) :
    (f (evalPair p a b)).unop =
      evalPair (MvPolynomial.rename (Equiv.swap 0 1) p) (f b).unop (f a).unop := by
  classical
  unfold evalPair
  rw [MvPolynomial.support_rename_of_injective (Equiv.injective _),
    Finset.sum_image fun m _ n _ hmn => Finsupp.mapDomain_injective (Equiv.injective _) hmn,
    map_sum, Finset.unop_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_rename_mapDomain _ (Equiv.injective _),
    Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply]
  simp

end KLR

namespace QuiverHecke

open Generator TwoPresentation
open GradedTwoQuiver hiding degree source target

variable {deg : Generator I → Γ}

/-- The sign with which a half turn takes a generator to itself: `-1` for a crossing of equal
colours. -/
def rotationSign (k : Type*) [CommRing k] : Generator I → k
  | dot _ => 1
  | cross i j => open scoped Classical in if i = j then -1 else 1

variable (k deg) in
/-- The half turn as an algebra map to the opposite algebra. -/
def rotateHom : (quiver deg).DiagramAlgebra k →ₐ[k] ((quiver deg).DiagramAlgebra k)ᵐᵒᵖ :=
  MonoidAlgebra.lift k _ _ (FreeMonoid.lift fun s : (quiver deg).Slice =>
    MulOpposite.op (rotationSign k s.gen •
      (quiver deg).slice k s.right.reverse s.gen s.left.reverse))

variable (k deg) in
/-- The half turn of combinations of diagrams. -/
def rotate : (quiver deg).DiagramAlgebra k →ₗ[k] (quiver deg).DiagramAlgebra k :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ (rotateHom k deg).toLinearMap

lemma rotate_apply (a : (quiver deg).DiagramAlgebra k) :
    rotate k deg a = (rotateHom k deg a).unop :=
  rfl

/-- A half turn reverses products. -/
@[simp] lemma rotate_mul (a b : (quiver deg).DiagramAlgebra k) :
    rotate k deg (a * b) = rotate k deg b * rotate k deg a := by
  simp [rotate_apply]

@[simp] lemma rotate_one : rotate k deg 1 = 1 := by
  simp [rotate_apply]

/-- A half turn of a slice. -/
@[simp] lemma rotate_slice (l : List I) (g : Generator I) (r : List I) :
    rotate k deg ((quiver deg).slice k l g r) =
      rotationSign k g • (quiver deg).slice k r.reverse g l.reverse := by
  simp [rotate_apply, rotateHom, GradedTwoQuiver.slice, MonoidAlgebra.lift_single]

@[simp] lemma rotationSign_dot (i : I) : rotationSign k (dot i) = 1 :=
  rfl

@[simp] lemma rotationSign_cross_self (i : I) : rotationSign k (cross i i) = -1 :=
  if_pos rfl

@[simp] lemma rotationSign_cross {i j : I} (h : i ≠ j) : rotationSign k (cross i j) = 1 :=
  if_neg h

lemma reverse_source (g : Generator I) : (Generator.source g).reverse = Generator.target g := by
  cases g <;> rfl

lemma reverse_target (g : Generator I) : (Generator.target g).reverse = Generator.source g := by
  cases g <;> rfl

/-- The half turn of a combination from `x` to `y` leads from the reverse of `y` to that of
`x`. -/
lemma rotate_mem {x y : List I} {a : (quiver deg).DiagramAlgebra k}
    (ha : a ∈ (quiver deg).diagrams k x y) :
    rotate k deg a ∈ (quiver deg).diagrams k y.reverse x.reverse := by
  rw [diagrams, MonoidAlgebra.supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | mem e he =>
    obtain ⟨p, hp, rfl⟩ := he
    revert hp
    suffices ∀ (q : List (quiver deg).Slice) (x : List I), IsDiagram x q y →
        rotate k deg (MonoidAlgebra.single (FreeMonoid.ofList q) 1) ∈
          (quiver deg).diagrams k y.reverse x.reverse by
      intro hp
      simpa using this (FreeMonoid.toList p) x hp
    intro q
    induction q with
    | nil =>
      intro x hx
      cases hx
      rw [FreeMonoid.ofList_nil, ← MonoidAlgebra.one_def, rotate_one]
      exact one_mem_diagrams _
    | cons s q ih =>
      intro x hx
      obtain ⟨rfl, hq⟩ := hx
      rw [single_cons, rotate_mul, rotate_slice]
      refine mul_mem_diagrams (ih _ hq) (Submodule.smul_mem _ _ ?_)
      exact slice_mem_diagrams_of_eq _ _ _
        (by simp [Slice.target, ← reverse_target]) (by simp [Slice.source, ← reverse_source])
  | zero => simp
  | add e e' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c e _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

variable {Q : I → I → MvPolynomial (Fin 2) k}

/-- Dots on three strands of colours `i`, `j`, `i`: a product of the middle one with the others,
read backwards. -/
lemma congr_dots_exchange (x : PUnit.{1}) (i j : I) (a b : ℕ) :
    (presentation deg Q).Congr x [i, j, i] [i, j, i]
      (dotAt k deg [i] j [i] ^ b *
        ∑ n ∈ Finset.range a, dotAt k deg [] i [j, i] ^ n * dotAt k deg [i, j] i [] ^ (a - 1 - n))
      ((∑ n ∈ Finset.range a,
          dotAt k deg [] i [j, i] ^ n * dotAt k deg [i, j] i [] ^ (a - 1 - n)) *
        dotAt k deg [i] j [i] ^ b) := by
  let S := presentation deg Q
  let w : List I := [i, j, i]
  have hx : dotAt k deg [] i [j, i] ∈ S.endDiagrams w := slice_mem_diagrams_of_eq _ _ _ rfl rfl
  have hy : dotAt k deg [i] j [i] ∈ S.endDiagrams w := slice_mem_diagrams_of_eq _ _ _ rfl rfl
  have hz : dotAt k deg [i, j] i [] ∈ S.endDiagrams w := slice_mem_diagrams_of_eq _ _ _ rfl rfl
  have h₁ : Commute (S.toEndRing x w ⟨_, hx⟩) (S.toEndRing x w ⟨_, hy⟩) := by
    show _ * _ = _ * _
    rw [← map_mul, ← map_mul]
    refine (toEndRing_eq_iff _).2 ?_
    simpa [S, w, dotAt, GradedTwoQuiver.whisker_slice, Generator.source, Generator.target] using
      slide (S := S) (lam := x) (u := []) (m := []) (v := [i])
        (slice_mem_diagrams (k := k) (Q := quiver deg) [] (dot i) [])
        (slice_mem_diagrams (k := k) (Q := quiver deg) [] (dot j) [])
  have h₂ : Commute (S.toEndRing x w ⟨_, hy⟩) (S.toEndRing x w ⟨_, hz⟩) := by
    show _ * _ = _ * _
    rw [← map_mul, ← map_mul]
    refine (toEndRing_eq_iff _).2 ?_
    simpa [S, w, dotAt, GradedTwoQuiver.whisker_slice, Generator.source, Generator.target] using
      slide (S := S) (lam := x) (u := [i]) (m := []) (v := [])
        (slice_mem_diagrams (k := k) (Q := quiver deg) [] (dot j) [])
        (slice_mem_diagrams (k := k) (Q := quiver deg) [] (dot i) [])
  let v : S.endDiagrams w := ⟨_, hy⟩ ^ b
  let r : S.endDiagrams w := ∑ n ∈ Finset.range a, ⟨_, hx⟩ ^ n * ⟨_, hz⟩ ^ (a - 1 - n)
  have h : S.toEndRing x w (v * r) = S.toEndRing x w (r * v) := by
    simp only [v, r, map_mul, map_sum, map_pow]
    exact (Commute.sum_right _ _ _ fun n _ =>
      ((h₁.symm.pow_pow b n).mul_right (h₂.pow_pow b _))).eq
  have h' := (toEndRing_eq_iff _).1 h
  simpa [v, r] using h'

/-- A half turn sends relations to combinations that vanish. -/
theorem rotate_relation (hQ : ∀ i j, MvPolynomial.rename (Equiv.swap 0 1) (Q i j) = Q j i)
    {x : PUnit.{1}} {s t : List I} {r : (quiver deg).DiagramAlgebra k}
    (h : Relation deg Q x s t r) :
    rotate k deg r ∈ (presentation deg Q).relations x t.reverse s.reverse := by
  have key : ∀ {s t : List I} {r' : (quiver deg).DiagramAlgebra k}, Relation deg Q x s t r' →
      r' ∈ (presentation deg Q).relations x s t := fun h =>
    Congr.of_relation (S := presentation deg Q) h
  cases h with
  | nilHeckeLeft i =>
    show _ ∈ (presentation deg Q).relations x [i, i] [i, i]
    have h := key (Relation.nilHeckeLeft (deg := deg) (Q := Q) x i)
    convert h using 1
    simp [dotAt, crossAt]
    abel
  | nilHeckeRight i =>
    show _ ∈ (presentation deg Q).relations x [i, i] [i, i]
    have h := key (Relation.nilHeckeRight (deg := deg) (Q := Q) x i)
    convert h using 1
    simp [dotAt, crossAt]
    abel
  | @dotSlideLeft i j hij =>
    show _ ∈ (presentation deg Q).relations x [i, j] [j, i]
    have h := neg_mem (key (Relation.dotSlideLeft (deg := deg) (Q := Q) x hij))
    convert h using 1
    simp [dotAt, crossAt, hij]
  | @dotSlideRight i j hij =>
    show _ ∈ (presentation deg Q).relations x [i, j] [j, i]
    have h := neg_mem (key (Relation.dotSlideRight (deg := deg) (Q := Q) x hij))
    convert h using 1
    simp [dotAt, crossAt, hij]
  | crossSquare i j =>
    show _ ∈ (presentation deg Q).relations x [j, i] [j, i]
    have h := key (Relation.crossSquare (deg := deg) (Q := Q) x j i)
    convert h using 1
    rw [map_sub, rotate_apply (KLR.evalPair _ _ _), KLR.unop_map_evalPair, hQ,
      ← rotate_apply, ← rotate_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp [dotAt, crossAt]
    · simp [dotAt, crossAt, hij, hij.symm]
  | braid i j l hil =>
    show _ ∈ (presentation deg Q).relations x [i, j, l] [l, j, i]
    have h := Submodule.smul_mem _
      (-(rotationSign k (cross i j) * rotationSign k (cross i l) * rotationSign k (cross j l)))
      (key (Relation.braid (deg := deg) (Q := Q) x i j l hil))
    convert h using 1
    simp only [crossAt, map_sub, rotate_mul, rotate_slice, List.reverse_nil, List.reverse_cons,
      List.nil_append, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc, neg_smul,
      smul_sub]
    rw [neg_sub_neg]
    congr 2
    ring
  | @braidDifference i j hij =>
    have e : rotate k deg (KLR.dividedDiff (Q i j) (dotAt k deg [] i [j, i])
          (dotAt k deg [i] j [i]) (dotAt k deg [i, j] i [])) =
        ∑ m ∈ (Q i j).support, MvPolynomial.coeff m (Q i j) • (dotAt k deg [i] j [i] ^ m 1 *
          ∑ n ∈ Finset.range (m 0),
            dotAt k deg [] i [j, i] ^ n * dotAt k deg [i, j] i [] ^ (m 0 - 1 - n)) := by
      rw [KLR.dividedDiff, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, rotate_mul, map_sum]
      have ep : ∀ (a : (quiver deg).DiagramAlgebra k) (n : ℕ),
          rotate k deg (a ^ n) = rotate k deg a ^ n := fun a n => by
        simp [rotate_apply]
      simp only [rotate_mul, ep]
      congr 2
      · simp [dotAt]
      · rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Nat.sub_sub_self (Nat.le_sub_one_of_lt (Finset.mem_range.1 hn))]
        simp [dotAt]
    have hd : ∀ m ∈ (Q i j).support, MvPolynomial.coeff m (Q i j) •
          (dotAt k deg [i] j [i] ^ m 1 * ∑ n ∈ Finset.range (m 0),
            dotAt k deg [] i [j, i] ^ n * dotAt k deg [i, j] i [] ^ (m 0 - 1 - n)) -
        MvPolynomial.coeff m (Q i j) • ((∑ n ∈ Finset.range (m 0),
            dotAt k deg [] i [j, i] ^ n * dotAt k deg [i, j] i [] ^ (m 0 - 1 - n)) *
          dotAt k deg [i] j [i] ^ m 1) ∈
        (presentation deg Q).relations x [i, j, i] [i, j, i] := fun m _ => by
      rw [← smul_sub]
      exact Submodule.smul_mem _ _ (congr_dots_exchange x i j (m 0) (m 1))
    have hs := sum_mem hd
    rw [Finset.sum_sub_distrib, ← e] at hs
    have h := sub_mem (key (Relation.braidDifference (deg := deg) (Q := Q) x hij)) hs
    show _ ∈ (presentation deg Q).relations x [i, j, i] [i, j, i]
    convert h using 1
    simp [crossAt, hij, hij.symm, KLR.dividedDiff, ← mul_assoc]
    abel

end QuiverHecke

end Canon
