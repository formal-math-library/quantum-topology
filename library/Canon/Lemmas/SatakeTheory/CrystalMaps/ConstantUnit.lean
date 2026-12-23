import Canon.Lemmas.SatakeTheory.CrystalMaps.FieldSums

/-!
# The unit of an adjunction that is constant on functions

Let `P` have a right adjoint and let it be bijective on the arrows from the suspensions of the
generator `O` of a triangulated category over a field to `O`.  Then the unit at `O` has a sum of
desuspensions as cofibre, so exact functors that preserve sums carry it to an arrow bijective on the
arrows from any object without arrows to such sums.

## Main results

* `SatakeTheory.bijective_comp_map_unit_of_desuspensions`.
-/

universe w

noncomputable section

open CategoryTheory Category Limits Pretriangulated LanglandsTheory

open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

namespace SatakeTheory

variable {A B : Type*} [Category* A] [Category* B] {P : A ⥤ B} {R : B ⥤ A} (adj : P ⊣ R)

/-- Composition with the unit of an adjunction is the left adjoint on arrows. -/
theorem bijective_comp_preimage_unit {C : Type*} [Category* C] (E : C ⥤ A) [E.IsEquivalence]
    {X Y V : C} {I : A} (e : E.obj Y ≅ I) (i : E.obj V ≅ R.obj (P.obj I))
    (h : Function.Bijective ((E ⋙ P).map : (X ⟶ Y) → _)) :
    Function.Bijective fun f : X ⟶ Y => f ≫ E.preimage (e.hom ≫ adj.unit.app I ≫ i.inv) := by
  let F := Functor.FullyFaithful.ofFullyFaithful E
  have key : (fun f : X ⟶ Y => f ≫ E.preimage (e.hom ≫ adj.unit.app I ≫ i.inv)) =
      F.homEquiv.symm ∘ Iso.homCongr (Iso.refl _) i.symm ∘ adj.homEquiv _ _ ∘
        Iso.homCongr (Iso.refl _) (P.mapIso e) ∘ (E ⋙ P).map := funext fun f => by
    refine E.map_injective ?_
    have h₀ := adj.unit_naturality (E.map f ≫ e.hom)
    simp [F, Functor.FullyFaithful.homEquiv, adj.homEquiv_unit] at h₀ ⊢
  rw [key]
  exact (Equiv.bijective _).comp ((Equiv.bijective _).comp ((Equiv.bijective _).comp
    ((Equiv.bijective _).comp h)))

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
  [HasCoproducts.{w} C] [LocallySmall.{w} C] {O : C} {K : Type*} [Field K] {ρ : K →+* End O}
  (hρ : Function.Bijective ρ) (hc : factorsFiniteSums.{w} C O)
  (hgen : ∀ X : C, (∀ (n : ℤ) (f : O⟦n⟧ ⟶ X), f = 0) → IsZero X)
  (hO : ∀ a b : ℤ, a ≠ b → ∀ f : O⟦a⟧ ⟶ O⟦b⟧, f = 0)
  {D : Type*} [Category* D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [HasZeroObject D] [Pretriangulated D]

include hρ hc hgen hO in
/-- **Images of a unit that is constant on functions.** -/
theorem bijective_comp_map_unit_of_desuspensions (E : C ⥤ A) [E.IsEquivalence] {I : A}
    (e : E.obj O ≅ I) (hP : ∀ n : ℤ, 0 ≤ n → Function.Bijective ((E ⋙ P).map : (O⟦n⟧ ⟶ O) → _))
    {T : A ⥤ D} [(E ⋙ T).CommShift ℤ] [(E ⋙ T).IsTriangulated]
    (hT : ∀ J : Type w, PreservesColimitsOfShape (Discrete J) (E ⋙ T)) {M : D}
    (hM : ∀ (J : Type w) (n : J → ℤ), (∀ j, n j < 0) → ∀ (X : D) (i : ∀ j, (T.obj I)⟦n j⟧ ⟶ X),
      Nonempty (IsColimit (Cofan.mk X i)) → ∀ f : M ⟶ X, f = 0) :
    Function.Bijective fun f : M ⟶ T.obj I => f ≫ T.map (adj.unit.app I) := by
  let V := E.objPreimage (R.obj (P.obj I))
  let i : E.obj V ≅ R.obj (P.obj I) := E.objObjPreimageIso _
  have h := bijective_comp_map_of_desuspensions hρ hc hgen hO (Θ := E ⋙ T)
    (u := E.preimage (e.hom ≫ adj.unit.app I ≫ i.inv))
    (fun n hn => bijective_comp_preimage_unit adj E e i (hP n hn)) hT (M := M)
    fun J n hn X c hc => by
      obtain ⟨hc'⟩ := hc
      exact hM J n hn X _ (nonempty_isColimit_cofan_of_iso
        (fun j => (shiftFunctor D (n j)).mapIso (T.mapIso e.symm)) hc')
  have key : (fun f : M ⟶ T.obj I => f ≫ T.map (adj.unit.app I)) =
      Iso.homCongr (Iso.refl _) (T.mapIso i) ∘ (fun f : M ⟶ (E ⋙ T).obj O =>
        f ≫ (E ⋙ T).map (E.preimage (e.hom ≫ adj.unit.app I ≫ i.inv))) ∘
          Iso.homCongr (Iso.refl _) (T.mapIso e.symm) := funext fun f => by
    simp [← Functor.map_comp]
  rw [key]
  exact (Equiv.bijective _).comp (h.comp (Equiv.bijective _))

end SatakeTheory

end
