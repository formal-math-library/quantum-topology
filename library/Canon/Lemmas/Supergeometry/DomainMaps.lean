import Canon.Lemmas.Supergeometry.DomainPoints
import Canon.Supergeometry.EuclideanLine

/-!
# Morphisms into superdomains with given coordinates

## Main definitions

* `Supermanifold.toDomain X Θ`: the morphism into a superdomain with the coordinates `X` and `Θ`.

## Main results

* `Supermanifold.hom_ext_coordinates`: morphisms into a superdomain that agree on the coordinates
  are equal.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

variable {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))} {M N : Supermanifold.{u}}

theorem restrict_onGlobal (f : Hom M N) {U : Opens N.space} (a : N.functions ⊤) :
    M.restrict le_top (f.onGlobal a) = f.pullback U (N.restrict le_top a) :=
  (M.restrict_restrict _ _ _).trans (f.pullback_restrict le_top a).symm

theorem evalAt_onGlobal (f : Hom M N) (a : N.functions ⊤) (x : M.space) :
    M.evalAt (⟨x, trivial⟩ : (⊤ : Opens M.space)) (f.onGlobal a) =
      N.evalAt (⟨f x, trivial⟩ : (⊤ : Opens N.space)) a :=
  (evalAt_restrict _ (⟨x, trivial⟩ : (⊤ : Opens M.space)) _).trans
    (evalAt_pullback (U := ⊤) f a ⟨x, trivial⟩)

variable {T : Supermanifold.{0}}

theorem evalAt_onGlobal_evenCoordinate (f : Hom T (superDomain p q W)) (i : Fin p) (x : T.space) :
    T.evalAt (⟨x, trivial⟩ : (⊤ : Opens T.space)) (f.onGlobal (evenCoordinate i)) = (f x).1 i :=
  (evalAt_onGlobal f _ x).trans (evalAt_evenCoordinate (V := ⊤) ⟨f x, trivial⟩ i)

/-- Morphisms into a superdomain that agree on the coordinates are equal. -/
theorem hom_ext_coordinates {f g : Hom T (superDomain p q W)}
    (h : ∀ i, f.onGlobal (evenCoordinate i) = g.onGlobal (evenCoordinate i))
    (h' : ∀ j, f.onGlobal (oddCoordinate j) = g.onGlobal (oddCoordinate j)) : f = g :=
  (existsUnique_hom T (fun i => g.onGlobal (evenCoordinate i))
    (fun j => g.onGlobal (oddCoordinate j))
    (fun i => by rw [← g.onGlobal.map_parity, parity_evenCoordinate])
    (fun j => by rw [← g.onGlobal.map_parity, parity_oddCoordinate, map_neg])
    fun x => ⟨(g x.1).1, (g x.1).2, fun i => evalAt_onGlobal_evenCoordinate g i x.1⟩).unique
      ⟨h, h'⟩ ⟨fun _ => rfl, fun _ => rfl⟩

section

variable (X : Fin p → T.functions ⊤) (Θ : Fin q → T.functions ⊤)
  (hX : ∀ i, (T.functions ⊤).parity (X i) = X i) (hΘ : ∀ j, (T.functions ⊤).parity (Θ j) = -Θ j)
  (hW : ∀ x : (⊤ : Opens T.space), ∃ b ∈ W, ∀ i, T.evalAt x (X i) = b i)

/-- The morphism into a superdomain with given coordinates. -/
def toDomain : Hom T (superDomain p q W) :=
  (existsUnique_hom T X Θ hX hΘ hW).choose

theorem toDomain_evenCoordinate (i : Fin p) :
    (toDomain X Θ hX hΘ hW).onGlobal (evenCoordinate i) = X i :=
  (existsUnique_hom T X Θ hX hΘ hW).choose_spec.1.1 i

theorem toDomain_oddCoordinate (j : Fin q) :
    (toDomain X Θ hX hΘ hW).onGlobal (oddCoordinate j) = Θ j :=
  (existsUnique_hom T X Θ hX hΘ hW).choose_spec.1.2 j

theorem toDomain_apply (x : T.space) (i : Fin p) :
    (toDomain X Θ hX hΘ hW x).1 i = T.evalAt (⟨x, trivial⟩ : (⊤ : Opens T.space)) (X i) := by
  rw [← evalAt_onGlobal_evenCoordinate, toDomain_evenCoordinate]

end

end Supermanifold

end
