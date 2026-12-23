import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SatakeWindows

/-!
# The members of the Satake category are linear

Extending a map of members to the systems is linear, so taking the members at a window is an
additive and linear functor on the objects of its level.

## Main results

* `CategoryTheory.StableSystemCat.extendHom_smul`.
* `LanglandsSatake.memberFunctor_additive`, `LanglandsSatake.memberFunctor_linear`, and the same
  for `satakeMember`, as instances.
-/

noncomputable section

universe w v u

namespace SatakePackage.LanglandsSatake

open CategoryTheory _root_.CategoryTheory CategoryTheory.Limits StableSystem

variable {R : Type w} [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)]
  {F : ∀ n, C n ⥤ C (n + 1)} [∀ n, (F n).Additive] [∀ n, (F n).Linear R]
  {A B : StableSystemCat R F} {n : ℕ}

/-- Extension of maps from a level commutes with scalars. -/
theorem extendHom_smul (hA : StableSystem.start A ≤ n) (hB : StableSystem.start B ≤ n) (r : R)
    (g : StableSystem.obj A n ⟶ StableSystem.obj B n) :
    StableSystemCat.extendHom (R := R) hA hB (r • g) =
      r • StableSystemCat.extendHom hA hB g := by
  obtain ⟨f, hf, hfc⟩ := StableSystemCat.exists_germ_extend (R := R) hA hB g
  subst hf
  rw [← StableSystemCat.germ_eq_extendHom hA hB hfc]
  exact (StableSystemCat.germ_eq_extendHom hA hB (f := r • f) fun i hi hA' hB' => by
    simp [hfc i hi hA' hB']).symm

end SatakePackage.LanglandsSatake

namespace SatakePackage.LanglandsSatake

open CategoryTheory _root_.CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  _root_.AlgebraicGeometry DerivedGeometry _root_.DerivedGeometry ClassicalLanglands
  _root_.ClassicalLanglands LanglandsStatement _root_.LanglandsStatement
  LanglandsStatement.MatrixRealisation _root_.LanglandsStatement.MatrixRealisation

attribute [local instance] smooth_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X) {a b : ℕ}

/-- The members are additive. -/
instance memberFunctor_additive (hab : a ≤ b) : (memberFunctor ρ P hab).Additive where
  map_add {A B f g} := ObjectProperty.hom_ext _ <| (bijective_extendHom_member
      (start_le_of_satakeLevel_le A.property) (start_le_of_satakeLevel_le B.property)).1 <| by
    change StableSystemCat.extendHom _ _ (memberMap ρ P A.property B.property (f.hom + g.hom)) =
      StableSystemCat.extendHom _ _
        (memberMap ρ P A.property B.property f.hom + memberMap ρ P A.property B.property g.hom)
    rw [map_add, extendHom_memberMap, extendHom_memberMap, extendHom_memberMap]
    rfl

/-- The members are linear. -/
instance memberFunctor_linear (hab : a ≤ b) : (memberFunctor ρ P hab).Linear k where
  map_smul {A B} f r := ObjectProperty.hom_ext _ <| (bijective_extendHom_member
      (start_le_of_satakeLevel_le A.property) (start_le_of_satakeLevel_le B.property)).1 <| by
    change StableSystemCat.extendHom _ _ (memberMap ρ P A.property B.property (r • f.hom)) =
      StableSystemCat.extendHom _ _ (r • memberMap ρ P A.property B.property f.hom)
    rw [extendHom_smul, extendHom_memberMap, extendHom_memberMap]
    rfl

/-- The members at all windows are additive. -/
instance satakeMember_additive (a b : ℕ) : (satakeMember ρ P a b).Additive := by
  unfold satakeMember
  split
  · infer_instance
  · exact ⟨fun {_ _ _ _} => ObjectProperty.hom_ext _ ((isZero_zero _).eq_of_src _ _)⟩

/-- The members at all windows are linear. -/
instance satakeMember_linear (a b : ℕ) : (satakeMember ρ P a b).Linear k := by
  unfold satakeMember
  split
  · infer_instance
  · exact ⟨fun {_ _} _ _ => ObjectProperty.hom_ext _ ((isZero_zero _).eq_of_src _ _)⟩

end SatakePackage.LanglandsSatake

end
