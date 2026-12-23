/-
Bistellar flips of disjoint patches commute.
-/
import Canon.Lemmas.SpineCalculus.Moves.Flip.Flipped

/-!
# Disjoint flips commute

A patch that has no tetrahedron in common with another is still a patch after the flip of the
other, with the same maps of its tetrahedra. Since the maps after a flip are told by those of the
patch, flipping the two in either order gives the same maps of the tetrahedra, up to the evident
bijection of the tetrahedra.

## Main definitions

* `SpineCalculus.Flip.Patch.lift`: a patch after the flip of a disjoint one.
* `SpineCalculus.Flip.Patch.swapEquiv`: the tetrahedra after two flips in either order.

## Main results

* `SpineCalculus.Flip.Patch.point_swapEquiv`: the maps after two flips in either order.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic

namespace SpineCalculus.Flip.Patch

variable {M : Type*} [TopologicalSpace M] [T2Space M] {T : GluedTetrahedra M}
  {P P' : Finset (Fin 5)}

/-- Two patches without a common tetrahedron. -/
def IsApart (X : Patch T P) (Y : Patch T P') : Prop :=
  ∀ p q, X.tet p ≠ Y.tet q

variable {X : Patch T P} {Y : Patch T P'}

omit [T2Space M] in
/-- Being apart is symmetric. -/
theorem IsApart.symm (h : X.IsApart Y) : Y.IsApart X :=
  fun q p => (h p q).symm

omit [T2Space M] in
/-- A tetrahedron of a patch is outside a patch apart from it. -/
theorem IsApart.notMem_range (h : X.IsApart Y) (q : ↥P') : Y.tet q ∉ Set.range X.tet :=
  fun ⟨p, hp⟩ => h p q hp

variable (ord : ↥Pᶜ → Perm (Fin 4)) (ord' : ↥P'ᶜ → Perm (Fin 4)) (hI : ∀ t a, ¬ T.ideal t a)
  (hP : P.Nonempty) (hQ : Pᶜ.Nonempty) (hP' : P'.Nonempty) (hQ' : P'ᶜ.Nonempty)

/-- A patch after the flip of one apart from it. -/
@[reducible]
def lift (h : X.IsApart Y) : Patch (X.flipped ord hI hP hQ) P' where
  tet q := .inl ⟨Y.tet q, h.notMem_range q⟩
  tet_injective _ _ e := Y.tet_injective (congrArg Subtype.val (Sum.inl_injective e))
  order := Y.order
  glue p q hne := by
    obtain ⟨h1, h2⟩ := Y.glue p q hne
    have hn : X.Corresp ord (T.neighbourSide (Y.tet p) (place p (Y.order p) q))
        (.inl ⟨Y.tet q, h.notMem_range q⟩, place q (Y.order q) p) 1 := by
      rw [h1]
      exact .keep ⟨Y.tet q, h.notMem_range q⟩ _
    obtain ⟨g1, g2⟩ := X.glue_flipped ord hI hP hQ
      (.outer (Corresp.keep ⟨Y.tet p, h.notMem_range p⟩ _) hn)
    exact ⟨g1, g2.trans (by rw [one_mul, inv_one, mul_one]; exact h2)⟩

/-- The tetrahedron in the other order of two flips. -/
def swapTet (h : X.IsApart Y) :
    (lift ord hI hP hQ h).NewTet → (lift ord' hI hP' hQ' h.symm).NewTet
  | .inl ⟨.inl t, ht⟩ => .inl ⟨.inl ⟨t.1, fun ⟨q, hq⟩ => ht ⟨q, congrArg Sum.inl (Subtype.ext hq)⟩⟩,
      fun ⟨p, hp⟩ => t.2 ⟨p, congrArg Subtype.val (Sum.inl_injective hp)⟩⟩
  | .inl ⟨.inr q, _⟩ => .inr q
  | .inr q => .inl ⟨.inr q, fun ⟨_, hp⟩ => Sum.inl_ne_inr hp⟩

/-- The tetrahedra after two flips in either order. -/
def swapEquiv (h : X.IsApart Y) :
    (lift ord hI hP hQ h).NewTet ≃ (lift ord' hI hP' hQ' h.symm).NewTet where
  toFun := swapTet ord ord' hI hP hQ hP' hQ' h
  invFun := swapTet ord' ord hI hP' hQ' hP hQ h.symm
  left_inv := by rintro (⟨t | q, _⟩ | q) <;> rfl
  right_inv := by rintro (⟨t | q, _⟩ | q) <;> rfl

/-- Two flips of patches apart give the same maps in either order. -/
theorem point_swapEquiv (h : X.IsApart Y) (z : (lift ord hI hP hQ h).NewTet)
    (x : stdSimplex ℝ (Fin 4)) :
    point ((lift ord hI hP hQ h).flipped ord' (X.not_ideal_flipped ord hI hP hQ) hP' hQ')
        ((lift ord hI hP hQ h).not_ideal_flipped ord' _ hP' hQ') z x =
      point ((lift ord' hI hP' hQ' h.symm).flipped ord (Y.not_ideal_flipped ord' hI hP' hQ') hP hQ)
        ((lift ord' hI hP' hQ' h.symm).not_ideal_flipped ord _ hP hQ)
        (swapEquiv ord ord' hI hP hQ hP' hQ' h z) x := by
  rcases z with ⟨t | q, _⟩ | q <;> rfl

end SpineCalculus.Flip.Patch

end
