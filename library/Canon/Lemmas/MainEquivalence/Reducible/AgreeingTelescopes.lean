import Canon.Lemmas.MainEquivalence.Reducible.TelescopeProducts

/-!
# Telescopes and functors that agree on labels

Let `A` be the telescope of the symmetric powers of a label that begins to move.  If two homological
functors agree on products of labels, so do their composites with the product with `A`.

## Main results

* `SatakeTheory.MainEquivalence.AgreeOnLabels.of_iso`: the relation is kept under isomorphisms.
* `SatakeTheory.MainEquivalence.LabelTelescope.agreeOnLabels`: products with a telescope.
-/

noncomputable section

universe w t v' v u' u

open CategoryTheory Limits MonoidalCategory Pretriangulated BraidRep

namespace SatakeTheory.MainEquivalence

variable {𝒟 𝒲 𝒥 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] [Category* 𝒲] [MonoidalCategory 𝒲]
  [Category* 𝒥]

/-- Functors that are isomorphic to functors that agree on labels agree on labels. -/
theorem AgreeOnLabels.of_iso {𝒞 𝒰 : Type*} [Category* 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
    [Category* 𝒰] {Ψ : 𝒟 ⥤ 𝒞} [Ψ.Monoidal] {C : 𝒲 ⥤ 𝒞} [C.OplaxMonoidal] {e : 𝒥 ⥤ 𝒟} {j : 𝒥 ⥤ 𝒲}
    {ι : e ⋙ Ψ ⟶ j ⋙ C} {F F' G G' : 𝒞 ⥤ 𝒰} (h : AgreeOnLabels ι F F') (a : F ≅ G) (a' : F' ≅ G') :
    AgreeOnLabels ι G G' := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨fun s => a.symm.app _ ≪≫ φ s ≪≫ a'.app _, fun hf => by simp [reassoc_of% hφ hf]⟩

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [SymmetricCategory 𝒞] {Ψ : 𝒟 ⥤ 𝒞}
  [Ψ.Monoidal] {C : 𝒲 ⥤ 𝒞} [C.OplaxMonoidal] {e : 𝒥 ⥤ 𝒟} {j : 𝒥 ⥤ 𝒲} {ι : e ⋙ Ψ ⟶ j ⋙ C} {J : 𝒥}
  {𝒯 : Type u'} [Category.{v'} 𝒯] [Preadditive 𝒯] [HasZeroObject 𝒯] [HasShift 𝒯 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯] [HasCoproducts.{w} 𝒯] {Q : 𝒞 ⥤ 𝒯}
  {A : 𝒞} (F F' : 𝒯 ⥤ AddCommGrpCat.{t}) [F.IsHomological] [F'.IsHomological]
  [PreservesColimitsOfShape (Discrete ℕ) F] [PreservesColimitsOfShape (Discrete ℕ) F']
  [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) F]
  [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) F']

/-- **Functors that agree on labels** agree on their products with a telescope. -/
theorem LabelTelescope.agreeOnLabels [Q.Full] [IsIdempotentComplete 𝒯]
    [HasColimitsOfShape (Discrete ℕ) 𝒯] (h𝒯 : ∀ n : ℕ, n ≠ 0 → ∀ X : 𝒯, IsIso (n • 𝟙 X))
    (hQ : ∀ P : 𝒞, ∃ (t : 𝒯 ⥤ 𝒯) (_ : t.CommShift ℤ), t.IsTriangulated ∧
      PreservesColimitsOfShape (Discrete ℕ) t ∧
        PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) t ∧ Nonempty (Q ⋙ t ≅ tensorRight P ⋙ Q))
    (T : LabelTelescope.{w} (Ψ := Ψ) (J := e.obj J) (ι.app J) Q (Q.obj A))
    (h : AgreeOnLabels ι (Q ⋙ F) (Q ⋙ F')) :
    AgreeOnLabels ι (tensorLeft A ⋙ Q ⋙ F) (tensorLeft A ⋙ Q ⋙ F') := by
  obtain ⟨φ, Θ, h, -⟩ := T.exists_agree F F' h𝒯 hQ h
  exact ⟨Θ, fun hf => (h hf).2⟩

end SatakeTheory.MainEquivalence

end
