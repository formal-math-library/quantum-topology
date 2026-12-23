import Canon.AlgebraicGeometry.EtaleCohomology.DirectImage

universe u v' u'

open CategoryTheory Limits Opposite

set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme

/-- The *glueing functors* of an open–closed decomposition `Z →ⁱ X ←ʲ U` of a scheme, on sheaves
with values in `A` on the small étale sites: `i^*, i_*, i^!` between `S(X_et)` and `S(Z_et)`, and
`j_!, j^*, j_*` between `S(U_et)` and `S(X_et)`. The record carries the six functors only: it
is not tied to `i` or `j`, and any six functors of these types form a term. The adjunctions
`i^* ⊣ i_* ⊣ i^!` and `j_! ⊣ j^* ⊣ j_*` are statements about the canonical bundle
`etaleGluingFunctors j i h`, not properties of every term.
See more: Milne, Arithmetic duality theorems, Chapter II, §0, prose (diagram before Proposition 0.1),
p. 140.
Catalogue: nt-con-six-functor-formalism-for-an-open-closed-decomposition. -/
structure EtaleGluingFunctors (A : Type u') [Category.{v'} A] (U X Z : Scheme.{u}) where
  /-- The inverse image `i^* : S(X_et) → S(Z_et)`. -/
  iUpperStar : Sheaf (smallEtaleTopology X) A ⥤ Sheaf (smallEtaleTopology Z) A
  /-- The direct image `i_* : S(Z_et) → S(X_et)`. -/
  iLowerStar : Sheaf (smallEtaleTopology Z) A ⥤ Sheaf (smallEtaleTopology X) A
  /-- The exceptional inverse image `i^! : S(X_et) → S(Z_et)`. -/
  iUpperShriek : Sheaf (smallEtaleTopology X) A ⥤ Sheaf (smallEtaleTopology Z) A
  /-- The extension by zero `j_! : S(U_et) → S(X_et)`. -/
  jLowerShriek : Sheaf (smallEtaleTopology U) A ⥤ Sheaf (smallEtaleTopology X) A
  /-- The restriction `j^* : S(X_et) → S(U_et)`. -/
  jUpperStar : Sheaf (smallEtaleTopology X) A ⥤ Sheaf (smallEtaleTopology U) A
  /-- The direct image `j_* : S(U_et) → S(X_et)`. -/
  jLowerStar : Sheaf (smallEtaleTopology U) A ⥤ Sheaf (smallEtaleTopology X) A

variable {U X Z : Scheme.{u}} (A : Type u') [Category.{v'} A]

/-- The glueing functors of the decomposition `X = j(U) ⊔ i(Z)`, `j` an open and `i` a closed
immersion with complementary images: `i^* = ` inverse image, `i_* G = G(- ×_X Z)`,
`i^! F = i^*(F_Z)`, `j_! = ` extension by zero, `j^* F = F|_U`, `j_* G = G(- ×_X U)`.
See more: Milne, Arithmetic duality theorems, Chapter II, §0, prose (diagram before Proposition 0.1),
p. 140.
Catalogue: nt-con-six-functor-formalism-for-an-open-closed-decomposition. -/
noncomputable def etaleGluingFunctors (j : U ⟶ X) (i : Z ⟶ X) [IsOpenImmersion j]
    [IsClosedImmersion i] (_h : IsCompl (Set.range j.base) (Set.range i.base))
    [HasZeroMorphisms A] [HasLimitsOfShape WalkingParallelPair A]
    [HasWeakSheafify (smallEtaleTopology Z) A] [HasWeakSheafify (smallEtaleTopology X) A]
    [∀ P : X.Etaleᵒᵖ ⥤ A, i.etaleBaseChange.op.HasLeftKanExtension P]
    [∀ P : U.Etaleᵒᵖ ⥤ A, j.etaleCompose.op.HasLeftKanExtension P]
    [i.etaleBaseChange.IsContinuous (smallEtaleTopology X) (smallEtaleTopology Z)]
    [j.etaleBaseChange.IsContinuous (smallEtaleTopology X) (smallEtaleTopology U)]
    [j.etaleCompose.IsContinuous (smallEtaleTopology U) (smallEtaleTopology X)] :
    EtaleGluingFunctors A U X Z where
  iUpperStar := i.etaleInverseImage A
  iLowerStar :=
    i.etaleBaseChange.sheafPushforwardContinuous A (smallEtaleTopology X) (smallEtaleTopology Z)
  iUpperShriek := i.etaleExceptionalInverseImage A
  jLowerShriek := j.etaleExtensionByZero A
  jUpperStar :=
    j.etaleCompose.sheafPushforwardContinuous A (smallEtaleTopology U) (smallEtaleTopology X)
  jLowerStar :=
    j.etaleBaseChange.sheafPushforwardContinuous A (smallEtaleTopology X) (smallEtaleTopology U)

end AlgebraicGeometry.Scheme
