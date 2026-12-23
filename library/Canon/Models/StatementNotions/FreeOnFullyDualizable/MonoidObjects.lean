/-
Fully dualizable objects of commutative monoids.
-/
import Canon.HigherCat.Adjoints.Sanity
import Canon.HigherCat.Duals
import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.GammaMonoid

/-!
# Fully dualizable objects of commutative monoids

A commutative monoid is a symmetric monoidal `(∞, n)`-category with only identity morphisms.  Its
fully dualizable objects have inverses.

## Main results

* `HigherCat.isAddUnit_of_isFullyDualizable`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {n : ℕ} {M : Type u} [AddCommMonoid M]

/-- In a commutative monoid an element with an adjoint has an inverse. -/
theorem isAddUnit_of_isAdjointPair {a r : Fin 1 → M} (h : AdmitsAdjoints.IsAdjointPair
    ((deloopingSpace ((gammaConst n).obj (AddCommMonCat.of M))).cells 1) a r) :
    IsAddUnit (a 0) := by
  let Y := (deloopingSpace ((gammaConst n).obj (AddCommMonCat.of M))).cells 1
  have hY (u : HoArrow (Y _⦋1⦌)) : u.src = u.tgt := by
    obtain ⟨e, rfl⟩ := HoArrow.exists_eq_ofEdge (hasConstantPaths_discrete _) u
    rfl
  obtain ⟨ω, ⟨T, T', η, -, -, -, -, -, -, -, -, -, -, -, hs, ht, -⟩, ⟨e, -, hes, het⟩, -⟩ := h
  have h13 := congrFun (hs.symm.trans ((hY η).trans ht)) (0 : Fin 1)
  have h12 := congrFun (hes.symm.trans ((hY e).trans het)) (0 : Fin 1)
  have key (ω : Fin 4 → M) : edgeOf Y ω 1 1 (0 : Fin 1) = (0 : M) ∧
      edgeOf Y ω 1 2 (0 : Fin 1) = ω 1 ∧ edgeOf Y ω 1 3 (0 : Fin 1) = ω 1 + ω 2 := by
    have he (a b : Fin 5) : edgeOf Y ω a b (0 : Fin 1) =
      ∑ i : Fin 4, if cutIndex (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left).toOrderHom i.succ = 1
        then ω i else 0 := rfl
    refine ⟨(he _ _).trans ((Fin.sum_univ_four _).trans ?_),
      (he _ _).trans ((Fin.sum_univ_four _).trans ?_),
      (he _ _).trans ((Fin.sum_univ_four _).trans ?_)⟩
    · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      simp
    · rw [if_neg (by decide), if_pos (by decide), if_neg (by decide), if_neg (by decide)]
      simp
    · rw [if_neg (by decide), if_pos (by decide), if_pos (by decide), if_neg (by decide)]
      simp
  obtain ⟨h0, h1, h2⟩ := key ω
  exact IsAddUnit.of_add_eq_zero _ ((congrArg (· + _) (h12.trans h1)).trans
    (h2.symm.trans (h13.symm.trans h0)))

/-- In a commutative monoid the fully dualizable objects have inverses. -/
theorem isAddUnit_of_isFullyDualizable {x : Fin 1 → M}
    (h : IsFullyDualizable ((gammaConst n).obj (AddCommMonCat.of M)) x) : IsAddUnit (x 0) := by
  obtain ⟨D, F, d, -, hD, e⟩ := h
  obtain rfl := eq_of_isEquivalentObj_const_discrete (S := Fin 1 → M) e
  let t := toZero ((unconsFunctor n).obj ((cellIndexFunctor 1 n.succ).obj (⦋1⦌, ⦋0⦌))).2
  obtain ⟨r, hr⟩ := (hD.1 (((D.obj (1 : ℕ)).map t.op).app (op ⦋0⦌) d)).2
  have h := isAddUnit_of_isAdjointPair (hr.map (Functor.curry.map (Functor.whiskerLeft _
    (Functor.whiskerLeft _ ((deloopingSpaceFunctor n).map F)))))
  have e := ConcreteCategory.congr_hom
    (NatTrans.congr_app ((F.app (1 : ℕ)).naturality t.op) (op ⦋0⦌)) d
  exact (congrArg (fun z : Fin 1 → M => IsAddUnit (z 0)) e).mp h

end HigherCat
