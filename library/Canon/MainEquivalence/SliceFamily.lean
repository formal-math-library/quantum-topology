import Canon.MainEquivalence.IrreducibleLocalSystem
import Mathlib.RingTheory.LaurentSeries

/-!
# Families of local systems with an action of the multiplicative group

A reducible local system is a member of families over `R[a, b]`, `a b = s`, whose members with `s`
invertible are irreducible. The multiplicative group acts on them, with weight `1` on `a` and `-1`
on `b`. Up to this action isomorphisms with their members extend over punctured formal arcs.

## Main definitions

* `MainEquivalence.EquivariantFamily`: actions of a torus on a family.
* `MainEquivalence.SliceFamily`: the families over `R[a, b]`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands
open scoped PowerSeries LaurentSeries

namespace MainEquivalence

/-- A family of local systems on which the torus with characters `Λ` acts: a point of the torus
moves the maps from the family to a local system. -/
structure EquivariantFamily {k : Type u} [CommRing k] (X G : Over (Spec (CommRingCat.of k)))
    [GrpObj G] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] (Λ : Type u)
    [AddCommGroup Λ] where
  /-- The family. -/
  family : LocalSystemPoint X G
  /-- The action of a point of the torus. -/
  move {ρ : LocalSystemPoint X G} (t : Multiplicative Λ →* ρ.toBunPoint.algebra)
    (m : family ⟶ ρ) : family ⟶ ρ
  one_move {ρ : LocalSystemPoint X G} (m : family ⟶ ρ) : move 1 m = m
  mul_move {ρ : LocalSystemPoint X G} (t t' : Multiplicative Λ →* ρ.toBunPoint.algebra)
    (m : family ⟶ ρ) : move (t * t') m = move t (move t' m)
  move_comp {ρ ρ' : LocalSystemPoint X G} (t : Multiplicative Λ →* ρ.toBunPoint.algebra)
    (m : family ⟶ ρ) (f : ρ ⟶ ρ') :
    move t m ≫ f = move ((f.toBunHom.map.hom : _ →* _).comp t) (m ≫ f)

/-- A family of local systems over `R[a, b]`, `a b = s`, with an action of the multiplicative group.
-/
structure SliceFamily {k : Type u} [Field k] [IsAlgClosed k] (H : Type u) [CommRing H]
    [HopfAlgebra k H] (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]
    [SmoothOfRelativeDimension 1 X.hom] {R : Type u}
    [CommRing R] [Algebra k R] (s : R) extends
    EquivariantFamily X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (ULift ℤ) where
  /-- The invariant parameters. -/
  param : R →ₐ[k] family.toBunPoint.algebra
  param_injective : Function.Injective param
  /-- The parameter `a`. -/
  pos : family.toBunPoint.algebra
  /-- The parameter `b`. -/
  neg : family.toBunPoint.algebra
  pos_mul_neg : pos * neg = param s
  exists_eq (x : family.toBunPoint.algebra) :
    ∃ p : MvPolynomial Bool R, p.eval₂ (param : R →+* _) (Bool.rec neg pos) = x
  move_param {ρ : LocalSystemPoint X _} (t) (m : family ⟶ ρ) (r : R) :
    (move t m).toBunHom.map.hom (param r) = m.toBunHom.map.hom (param r)
  move_pos {ρ : LocalSystemPoint X _} (t) (m : family ⟶ ρ) :
    (move t m).toBunHom.map.hom pos = t (.ofAdd ⟨1⟩) * m.toBunHom.map.hom pos
  move_neg {ρ : LocalSystemPoint X _} (t) (m : family ⟶ ρ) :
    (move t m).toBunHom.map.hom neg = t (.ofAdd ⟨-1⟩) * m.toBunHom.map.hom neg
  /-- The members with `s = 0` are reducible. -/
  not_isIrreducible {ρ : LocalSystemPoint X _} (m : family ⟶ ρ) (_ : IsField ρ.toBunPoint.algebra)
    (_ : m.toBunHom.map.hom (param s) = 0) : ¬ ρ.IsIrreducible
  /-- The other members are irreducible. -/
  isIrreducible {ρ : LocalSystemPoint X _} (m : family ⟶ ρ)
    (_ : Function.Bijective (algebraMap k ρ.toBunPoint.algebra))
    (_ : m.toBunHom.map.hom (param s) ≠ 0) : ρ.IsIrreducible
  /-- A member over `k⸨X⸩` that comes from a local system over `k⟦X⟧` comes from a member over
  `k⟦X⟧`, up to the action. -/
  exists_comp_eq_move {τ ρ : LocalSystemPoint X _} (e : τ.toBunPoint.algebra ≃ₐ[k] k⟦X⟧)
    (e' : ρ.toBunPoint.algebra ≃ₐ[k] k⸨X⸩) (n : τ ⟶ ρ) (m : family ⟶ ρ)
    (_ : ∀ x, e' (n.toBunHom.map.hom x) = algebraMap k⟦X⟧ k⸨X⸩ (e x))
    (_ : ∀ r, e' (m.toBunHom.map.hom (param r)) ∈ Set.range (algebraMap k⟦X⟧ k⸨X⸩)) :
    ∃ t, ∃ i : family ⟶ τ, i ≫ n = move t m

end MainEquivalence

end
