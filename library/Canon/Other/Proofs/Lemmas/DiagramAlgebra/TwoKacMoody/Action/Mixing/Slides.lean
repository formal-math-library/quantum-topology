import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Sliding inverse differences of dots through crossings

How the inverse of the difference of two dots passes through crossings, and the divided difference
as a quotient by the difference of the outer dots.

## Main statements

* `Canon.TwoKacMoody.Action.dotSubOuter_evalDiff₃`: the divided difference times the difference.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.TwoKacMoody.Action

open SignedIndex MixedCrossings

universe u v w z

variable {k : Type z} [CommRing k] {D : Type v} [Category.{w} D]

/-- What intertwines two maps intertwines their inverses. -/
lemma inv_intertwine {M N : D} {x rx : M ⟶ M} {y ry : N ⟶ N} {P : M ⟶ N}
    (h : x ≫ P = P ≫ y) (hx : rx ≫ x = 𝟙 M) (hy : y ≫ ry = 𝟙 N) : rx ≫ P = P ≫ ry := by
  rw [← Category.comp_id (rx ≫ P), ← hy, Category.assoc, ← reassoc_of% h, reassoc_of% hx]

variable [Preadditive D] [Linear k D] {I : Type u}

/-- Inverses of maps whose commutator is the identity. -/
lemma inv_commutator {M : D} {a ra b rb t : M ⟶ M} (h : a ≫ t - t ≫ b = 𝟙 M)
    (ha : ra ≫ a = 𝟙 M) (hb : b ≫ rb = 𝟙 M) : t ≫ rb - ra ≫ t = ra ≫ rb := by
  calc t ≫ rb - ra ≫ t = ra ≫ (a ≫ t - t ≫ b) ≫ rb := by
        simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, hb,
          reassoc_of% ha, Category.comp_id]
    _ = ra ≫ rb := by rw [h, Category.id_comp]

lemma dotPow_app_eq_pow (A : Action k D I) (i : I) (n : ℕ) (M : D) :
    End.of ((A.dotPow i n).app M) = End.of ((A.dot i).app M) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', ← ih]; rfl

lemma map_dotPow_app (A : Action k D I) (F : D ⥤ D) (i : I) (n : ℕ) (M : D) :
    End.of (F.map ((A.dotPow i n).app M)) = End.of (F.map ((A.dot i).app M)) ^ n :=
  (congrArg (F.mapEnd ((A.G (pos i)).obj M)) (dotPow_app_eq_pow A i n M)).trans (map_pow _ _ _)

lemma map_evalPair₂_rename (A B C : Action k D I) (p : MvPolynomial (Fin 2) k) (i j : I) (M : D) :
    (A.G (pos i)).map (evalPair₂ C B (rename (Equiv.swap 0 1) p) j i M) =
      ∑ m ∈ p.support, coeff m p •
        ((A.G (pos i)).map ((C.G (pos j)).map ((B.dotPow i (m 0)).app M)) ≫
          (A.G (pos i)).map ((C.dotPow j (m 1)).app _)) := by
  classical
  have hs : Function.Injective (Equiv.swap (0 : Fin 2) 1) := (Equiv.swap _ _).injective
  rw [evalPair₂, support_rename_of_injective hs,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hs h, Functor.map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h0 : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m 0 = m 1 := by
    conv_lhs => arg 2; rw [show (0 : Fin 2) = Equiv.swap 0 1 1 by simp]
    exact Finsupp.mapDomain_apply hs m 1
  have h1 : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m 1 = m 0 := by
    conv_lhs => arg 2; rw [show (1 : Fin 2) = Equiv.swap 0 1 0 by simp]
    exact Finsupp.mapDomain_apply hs m 0
  rw [coeff_rename_mapDomain _ hs, h0, h1, Functor.map_smul, ← Functor.map_comp]
  exact congrArg _ (congrArg _ ((C.dotPow j (m 1)).naturality _).symm)

/-- The difference of the outer dots times the divided difference of `p`. -/
theorem dotSubOuter_evalDiff₃ (A C B : Action k D I) (p : MvPolynomial (Fin 2) k) (i j : I)
    (M : D) :
    dotSubOuter A C B i j M ≫ evalDiff₃ A C B p i j M =
      evalPair₂ A C p i j ((B.G (pos i)).obj M) -
        (A.G (pos i)).map (evalPair₂ C B (rename (Equiv.swap 0 1) p) j i M) := by
  rw [map_evalPair₂_rename, evalPair₂, evalDiff₃, ← Finset.sum_sub_distrib, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Linear.comp_smul, ← smul_sub]
  refine congrArg _ ?_
  set U := End.of ((A.dot i).app ((C.G (pos j)).obj ((B.G (pos i)).obj M)))
  set W := End.of ((A.G (pos i)).map ((C.G (pos j)).map ((B.dot i).app M)))
  have hUW : Commute U W :=
    ((A.dot i).naturality ((C.G (pos j)).map ((B.dot i).app M)) : _ = _)
  have hU : ∀ n, End.of ((A.dotPow i n).app ((C.G (pos j)).obj ((B.G (pos i)).obj M))) = U ^ n :=
    fun n => dotPow_app_eq_pow A i n _
  have hW : ∀ n, End.of ((A.G (pos i)).map ((C.G (pos j)).map ((B.dotPow i n).app M))) = W ^ n :=
    fun n => map_dotPow_app B (C.G (pos j) ⋙ A.G (pos i)) i n M
  set V := End.of ((A.G (pos i)).map ((C.dotPow j (m 1)).app ((B.G (pos i)).obj M)))
  show End.of ((U - W : End _) ≫ ∑ n ∈ Finset.range (m 0), (_ ≫ _) ≫ V) = _ ≫ V - _ ≫ V
  rw [← Preadditive.sum_comp, ← Category.assoc, ← Preadditive.sub_comp]
  refine congrArg (· ≫ V) ?_
  refine Eq.trans ?_ (congrArg₂ (fun x y : End _ => x - y) (hU (m 0)).symm (hW (m 0)).symm)
  refine (congrArg (fun x => (U - W : End _) ≫ x) (Finset.sum_congr rfl fun n _ =>
    (show _ = U ^ n * W ^ (m 0 - 1 - n) from ?_))).trans
    (show (∑ n ∈ Finset.range (m 0), U ^ n * W ^ (m 0 - 1 - n)) * (U - W) = _ from ?_)
  · rw [(hUW.pow_pow _ _).eq, ← hU, ← hW]
    rfl
  exact hUW.geom_sum₂_mul (m 0)

end Canon.TwoKacMoody.Action

end
