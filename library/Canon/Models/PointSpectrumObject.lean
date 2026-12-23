import Canon.AlgebraicTopology.Spectrum.Excisive

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SSet

namespace PointSpectrumObject

/-- Two maps into a product of terminal simplicial sets agree.
See more: none; a support lemma, not in Lurie.
-/
theorem hom_ext_tensor_of_isTerminal {A B W : SSet.{u}} (hA : IsTerminal A) (hB : IsTerminal B)
    (a b : W ⟶ A ⊗ B) : a = b :=
  CartesianMonoidalCategory.hom_ext _ _ (hA.hom_ext _ _) (hB.hom_ext _ _)

/-- A pullback of terminal simplicial sets over a product of terminal ones is terminal.
See more: none; a support lemma, not in Lurie.
-/
noncomputable def isTerminalPullback {P Q A B : SSet.{u}} (f : P ⟶ A ⊗ B) (g : Q ⟶ A ⊗ B)
    (hP : IsTerminal P) (hQ : IsTerminal Q) (hA : IsTerminal A) (hB : IsTerminal B) :
    IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom
    (fun W => pullback.lift (hP.from W) (hQ.from W) (hom_ext_tensor_of_isTerminal hA hB _ _))
    (fun _ _ => pullback.hom_ext (hP.hom_ext _ _) (hQ.hom_ext _ _))

/-- Exponentials of a terminal simplicial set are terminal.
See more: none; a support lemma, not in Lurie.
-/
noncomputable def isTerminalIhom {X : SSet.{u}} (hX : IsTerminal X) (K : SSet.{u}) :
    IsTerminal ((ihom K).obj X) :=
  hX.isTerminalObj (ihom K) X

/-- The path spaces of a terminal simplicial set are terminal.
See more: none; a support lemma, not in Lurie.
-/
noncomputable def isTerminalHomSpace {X : SSet.{u}} (hX : IsTerminal X) (a b : X _⦋0⦌) :
    IsTerminal (homSpace X a b) :=
  isTerminalPullback _ _ (isTerminalIhom hX _) stdSimplex.isTerminalObj₀ hX hX

/-- The map to the point from a terminal simplicial set is a trivial fibration.
See more: none; a support lemma, not in Lurie.
-/
theorem trivialFibrations_toUnit_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) :
    trivialFibrations (toUnit X) :=
  have := isIso_of_isTerminal hX isTerminalTensorUnit (toUnit X)
  MorphismProperty.rlp_of_isIso _ _

/-- Every vertex of a terminal simplicial set is final.
See more: none; a support lemma, not in Lurie.
-/
theorem isHomTerminal_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (v : X _⦋0⦌) :
    IsHomTerminal X v :=
  fun w => trivialFibrations_toUnit_of_isTerminal (isTerminalHomSpace hX w v)

/-- Cone spaces in a terminal simplicial set are terminal.
See more: none; a support lemma, not in Lurie.
-/
noncomputable def isTerminalConeSpace {X : SSet.{u}} (hX : IsTerminal X) {K : SSet.{u}}
    (p : K ⟶ X) : IsTerminal (coneSpace p) :=
  isTerminalPullback _ _ (isTerminalIhom (isTerminalIhom hX _) _) hX
    (isTerminalIhom (isTerminalIhom hX _) _) (isTerminalIhom (isTerminalIhom hX _) _)

/-- Every functor into a terminal simplicial set is `n`-excisive: each cube is cartesian, with
the unique cone of its terminal cone space.
See more: none; a support lemma, not in Lurie.
-/
theorem isNExcisive_of_isTerminal {C D : SSet.{u}} (hD : IsTerminal D) (F : C ⟶ D) (n : ℕ) :
    IsNExcisive n F := fun _ _ ↦
  ⟨yonedaEquiv ((isTerminalConeSpace hD _).from Δ[0]),
    yonedaEquiv.symm.injective (hD.hom_ext _ _), hD.hom_ext _ _,
    isHomTerminal_of_isTerminal (isTerminalConeSpace hD _) _⟩

/-- Every functor into a terminal simplicial set carries initial objects to final ones.
See more: none; a support lemma, not in Lurie.
-/
theorem mapsInitialToTerminal_of_isTerminal {C D : SSet.{u}} (hD : IsTerminal D) (F : C ⟶ D) :
    MapsInitialToTerminal F := fun _ _ ↦ isHomTerminal_of_isTerminal hD _

/-- The unique functor `S^fin_* ⟶ Δ[0]`, a vertex of `Fun(S^fin_*, Δ[0])`.
See more: none; a support lemma, not in Lurie.
-/
noncomputable def pointFunctor :
    ((ihom (pointedFiniteSpaces.{u} : SSet.{u + 1})).obj (Δ[0] : SSet.{u + 1})) _⦋0⦌ :=
  yonedaEquiv ((isTerminalIhom stdSimplex.isTerminalObj₀ _).from Δ[0])

/-- The zero spectrum object of `Sp(Δ[0])`: the unique functor `S^fin_* ⟶ Δ[0]`, which is
`1`-excisive and reduced. A degenerate example: `Sp(Δ[0])` has no other object.
See more: none; a support lemma, not in Lurie.
-/
noncomputable def pointSpectrumObject :
    (excSpectrumObjects.{u} (Δ[0] : SSet.{u + 1}) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨pointFunctor, by
    unfold excSpectrumObjects excZero
    intro f
    rw [Subsingleton.elim f (𝟙 _), op_id, Functor.map_id_apply]
    exact ⟨isNExcisive_of_isTerminal stdSimplex.isTerminalObj₀ _ 1,
      mapsInitialToTerminal_of_isTerminal stdSimplex.isTerminalObj₀ _⟩⟩

end PointSpectrumObject
