import Canon.NumberTheory.PAdicHodge.Period
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Action.Basic

universe u v w

open CategoryTheory

variable (E : Type u) [Field E] (G : Type v) [Group G]

/-- A *period ring* over `E` for `G`: a commutative `E`-algebra `B` with an action of `G` through
`E`-algebra maps (an `(E,G)`-ring, bundled), an object of `Action (CommAlgCat E) G`.
This names Brinon–Conrad's terminology: `B_HT`, the coefficient ring of Faltings' Hodge–Tate
comparison, and every ring Fontaine introduced to compare two `p`-adic cohomology theories, is a
period ring (for `E = ℚ_p`, `G = G_K`); no regularity is imposed. Morphisms are the
`G`-equivariant `E`-algebra maps.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 24, unnumbered (prose
discussing the de Rham isomorphism analogy).
Catalogue: nt-def-period-ring. -/
abbrev PeriodRing :=
  Action (CommAlgCat.{w} E) G

namespace PeriodRing

variable {E G}

/-- The period ring of an `(E,G)`-ring `B`, given by the typeclass pattern of
`Canon.NumberTheory.PAdicHodge.Admissible`: the commutative `E`-algebra `B` with `g` acting by the
`E`-algebra map `b ↦ g • b`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 24, unnumbered (prose
discussing the de Rham isomorphism analogy).
Catalogue: nt-def-period-ring. -/
def of (B : Type w) [CommRing B] [Algebra E B] [MulSemiringAction G B] [SMulCommClass G E B] :
    PeriodRing E G where
  V := CommAlgCat.of E B
  ρ :=
    { toFun := fun g => CommAlgCat.ofHom (MulSemiringAction.toAlgHom E B g)
      map_one' := CommAlgCat.hom_ext (AlgHom.ext fun b => one_smul G b)
      map_mul' := fun g h => CommAlgCat.hom_ext (AlgHom.ext fun b => mul_smul g h b) }

section Plumbing

variable (B : PeriodRing.{u, v, w} E G)

/-- The action of `G` on the carrier of a period ring `B`, `g • b = (B.ρ g) b`, by ring maps:
the converse of `PeriodRing.of`, so that the functors `D_B`, `D*_B`, the periods, the space of
periods and `B`-admissibility of `Canon.NumberTheory.PAdicHodge.Admissible` apply to `B.V`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 24, unnumbered (prose
discussing the de Rham isomorphism analogy).
Catalogue: nt-def-period-ring. -/
instance mulSemiringAction : MulSemiringAction G B.V where
  smul g b := (B.ρ g).hom b
  one_smul b := by
    change (B.ρ 1).hom b = b
    rw [B.ρ.map_one]
    rfl
  mul_smul g h b := by
    change (B.ρ (g * h)).hom b = (B.ρ g).hom ((B.ρ h).hom b)
    rw [B.ρ.map_mul]
    rfl
  smul_zero g := map_zero (B.ρ g).hom
  smul_add g := map_add (B.ρ g).hom
  smul_one g := map_one (B.ρ g).hom
  smul_mul g := map_mul (B.ρ g).hom

/-- `G` acts on the carrier of a period ring `B` by `E`-linear maps.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 24, unnumbered (prose
discussing the de Rham isomorphism analogy).
Catalogue: nt-def-period-ring. -/
instance smulCommClass : SMulCommClass G E B.V :=
  ⟨fun g c b => map_smul (B.ρ g).hom c b⟩

end Plumbing

end PeriodRing

namespace Representation

variable {E G} (B : Type w) [CommRing B] [Algebra E B] [MulSemiringAction G B]
  [SMulCommClass G E B] {V : Type*} [AddCommGroup V] [Module E V] (ρ : Representation E G V)

/-- The *space of `p`-adic periods* of `V`: the `F`-subspace of `B`, `F = B^G`, spanned by the
values `d(v)`, `v ∈ V`, of all the `G`-equivariant `E`-linear maps `d : V → B` (the periods of
`V`). For `B = B_dR`, `E = ℚ_p`, `G = G_K` (so `F = K`) it is the `K`-subspace of `B_dR` spanned
by the `ℚ_p[G_K]`-linear maps `V → B_dR`, the only part of `B_dR` seen by `D*_dR(V)`. Defined
for every `(E,G)`-ring `B` and every `V` (no regularity, no finiteness); for `V = 0` it is `0`, for
the trivial line `V = E` it is `F`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §6.1, unnumbered (prose).
Catalogue: nt-def-space-of-p-adic-periods. -/
def periodSpace : Submodule (FixedPoints.subalgebra E B G) B :=
  Submodule.span (FixedPoints.subalgebra E B G) (periods B ρ)

end Representation
