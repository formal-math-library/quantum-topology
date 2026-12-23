import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternCanonicalClass
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.Subfamily

/-!
# The straight classes between families of one order

Two families of points of one order are joined by one preferred class of paths, through their
canonical classes. These classes compose and commute with renumbering.

## Main definitions

* `Canon.GluingPattern.straightHom`: the straight class between families of one order.

## Main results

* `Canon.GluingPattern.straightHom_trans`, `Canon.GluingPattern.map_subfamily_straightHom`
* `Canon.GluingPattern.straightHom_standardFamily`: to a standard family it is the canonical class.
* `Canon.GluingPattern.pathHom_eq_straightHom`: paths with continuous positions and one order are
  straight.
-/

open CategoryTheory Set Topology Complex
open scoped unitInterval

noncomputable section

namespace Canon.GluingPattern

variable {n : ℕ} {P : GluingPattern n} {r : ℕ}

/-- The class of the image of a path. -/
theorem map_pathHom {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {a b : X}
    (p : Path a b) :
    (FundamentalGroupoid.map f).map (pathHom p) = pathHom (p.map f.continuous) :=
  (Path.Homotopic.Quotient.mk_map p f).symm

variable (P) in
/-- The straight class between families of one order. -/
def straightHom (c c' : P.PointFamily r) (h : P.order c = P.order c') :
    (FundamentalGroupoid.mk c : FundamentalGroupoid (P.PointFamily r)) ⟶ ⟨c'⟩ :=
  P.canonicalHom c h ≫ inv (P.canonicalHom c' rfl)

theorem straightHom_eq {c c' : P.PointFamily r} {ν : Equiv.Perm (Fin r)} (h : P.order c = ν)
    (h' : P.order c' = ν) :
    P.straightHom c c' (h.trans h'.symm) = P.canonicalHom c h ≫ inv (P.canonicalHom c' h') := by
  subst h'
  rfl

@[simp]
theorem straightHom_self (c : P.PointFamily r) (h : P.order c = P.order c) :
    P.straightHom c c h = 𝟙 _ := by
  simp [straightHom]

@[simp]
theorem straightHom_trans {c c' c'' : P.PointFamily r} (h : P.order c = P.order c')
    (h' : P.order c' = P.order c'') :
    P.straightHom c c' h ≫ P.straightHom c' c'' h' = P.straightHom c c'' (h.trans h') := by
  rw [straightHom_eq (h.trans h') h', straightHom, straightHom]
  simp

/-- The inverse of a straight class is straight. -/
theorem inv_straightHom {c c' : P.PointFamily r} (h : P.order c = P.order c') :
    inv (P.straightHom c c' h) = P.straightHom c' c h.symm :=
  IsIso.inv_eq_of_hom_inv_id ((straightHom_trans h h.symm).trans (straightHom_self c _))

theorem straightHom_of_eq {c c' : P.PointFamily r} (e : c = c') :
    P.straightHom c c' (by rw [e]) = eqToHom (by rw [e]) := by
  subst e
  simp

/-- The straight class to a standard family is the canonical class. -/
theorem straightHom_standardFamily {c : P.PointFamily r} {ν : Equiv.Perm (Fin r)}
    (h : P.order c = ν) :
    P.straightHom c (P.standardFamily ν) (h.trans (P.order_standardFamily ν).symm) =
      P.canonicalHom c h := by
  rw [straightHom_eq h (P.order_standardFamily ν), canonicalHom_standardFamily, IsIso.inv_id,
    Category.comp_id]

variable (P) in
theorem subfamily_standardFamily (τ ν : Equiv.Perm (Fin r)) :
    P.subfamily τ τ.injective (P.standardFamily ν) = P.standardFamily (τ⁻¹ * ν) :=
  rfl

theorem order_subfamily (τ : Equiv.Perm (Fin r)) (c : P.PointFamily r) :
    P.order (P.subfamily τ τ.injective c) = τ⁻¹ * P.order c :=
  P.order_eq_of_point_eq fun _ => rfl

/-- Renumbering keeps canonical classes. -/
theorem map_subfamily_canonicalHom (τ : Equiv.Perm (Fin r)) {c : P.PointFamily r}
    {ν : Equiv.Perm (Fin r)} (h : P.order c = ν) :
    (FundamentalGroupoid.map (P.subfamily τ τ.injective)).map (P.canonicalHom c h) =
      P.canonicalHom (P.subfamily τ τ.injective c) (ν := τ⁻¹ * ν) (by rw [order_subfamily, h]) := by
  have key (ν' : Equiv.Perm (Fin r)) (hν' : ν' = τ⁻¹ * ν)
      (h₁ : P.order (P.raise c 1) = P.order (P.standardFamily ν))
      (h₂ : P.order (P.raise (P.subfamily τ τ.injective c) 1) =
        P.order (P.standardFamily ν')) (t : I) :
      P.subfamily τ τ.injective (((P.raisePath c).trans (P.straightPath _ _
        (P.inHalfPlane_raise c) (P.inHalfPlane_standardFamily ν) h₁)) t) =
      ((P.raisePath (P.subfamily τ τ.injective c)).trans (P.straightPath _ _
        (P.inHalfPlane_raise _) (P.inHalfPlane_standardFamily ν') h₂)) t := by
    subst hν'
    simp only [Path.trans_apply]
    split_ifs <;> rfl
  subst h
  rw [canonicalHom, map_pathHom, canonicalHom]
  exact congrArg pathHom (Path.ext (funext fun t =>
    key _ (order_subfamily τ c) (by simp) (by simp) t))

/-- Renumbering keeps straight classes. -/
theorem map_subfamily_straightHom (τ : Equiv.Perm (Fin r)) (c c' : P.PointFamily r)
    (h : P.order c = P.order c') :
    (FundamentalGroupoid.map (P.subfamily τ τ.injective)).map (P.straightHom c c' h) =
      P.straightHom (P.subfamily τ τ.injective c) (P.subfamily τ τ.injective c')
        (by rw [order_subfamily, order_subfamily, h]) := by
  rw [straightHom, Functor.map_comp, Functor.map_inv]
  simp only [map_subfamily_canonicalHom]
  exact (straightHom_eq _ _).symm

/-- A path with continuous positions, framings in the slit plane and one order is straight. -/
theorem pathHom_eq_straightHom {c c' : P.PointFamily r} (p : Path c c')
    (hpos : ∀ i, Continuous fun t => P.position ((p t).point i))
    (hs : ∀ t i, (p t).framing i ∈ slitPlane) (hord : ∀ t, P.order (p t) = P.order c) :
    pathHom p = P.straightHom c c' (by simpa using (hord 1).symm) := by
  have h' : P.order c' = P.order c := by simpa using hord 1
  rw [straightHom_eq rfl h', IsIso.eq_comp_inv]
  exact P.pathHom_comp_canonicalHom p hpos hs hord rfl h'

end Canon.GluingPattern

end
