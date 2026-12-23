import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.LocalPoints
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.Modifications

/-!
# Multiples of sheaves on which an algebra acts

The tensor product of a sheaf with a sheaf on which an algebra acts is a sheaf on which the algebra
acts.  These multiples are compatible with inverse images, depend on the factor in a triangulated
way, and live where the factor does.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsMultiple`
* `SatakeTheory.MainEquivalence.exists_isMultiple`: the functor of multiples.
* `SatakeTheory.MainEquivalence.IsMultiple.pullback`: inverse images.
* `SatakeTheory.MainEquivalence.IsMultiple.vanishesOff`: supports.
-/

universe u

open CategoryTheory MonoidalCategory Limits Pretriangulated DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

noncomputable section

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] (F : C ⥤ D)
  [F.IsEquivalence]

/-- The inverse of an additive equivalence is additive. -/
theorem Functor.additive_inv [hF : F.Additive] : F.inv.Additive :=
  have : F.asEquivalence.functor.Additive := hF
  F.asEquivalence.inverse_additive

/-- The inverse of a linear equivalence is linear. -/
theorem Functor.linear_inv (k : Type*) [Semiring k] [CategoryTheory.Linear k C]
    [CategoryTheory.Linear k D] [F.Linear k] : F.inv.Linear k where
  map_smul f r := F.map_injective (by
    rw [F.map_smul]
    simp [Functor.inv])

end CategoryTheory

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k} {A : Type*} [Semiring A]
  [Algebra k A] {F G G' K K' : StableHomotopy (isStableCategory_qcoh Y)}

/-- The comparison with the monoidal category of sheaves. -/
abbrev colours (Y : Prestack k) : StableHomotopy (isStableCategory_qcoh Y) ⥤ sheafColours Y :=
  toSheafColours Y

instance : (colours Y).IsEquivalence :=
  have := quasicategory_dgAlgebra k
  inferInstanceAs (toColours (isCoCartesianFamily_moduleFamilyProj k) Y).IsEquivalence

/-- Inverse images of sheaves, in the monoidal categories. -/
def coloursPull (f : X ⟶ Y) : hoPull f ⋙ colours X ≅ colours Y ⋙ colourPullback f :=
  haveI := quasicategory_dgAlgebra k
  toColoursPull (isCoCartesianFamily_moduleFamilyProj k) f

/-- A sheaf on which an algebra acts is a *multiple* of another one by a sheaf if it is the tensor
product, with the action on the second factor. -/
def IsMultiple (K : StableHomotopy (isStableCategory_qcoh Y)) (α : A →ₐ[k] End F)
    (β : A →ₐ[k] End G) : Prop :=
  ∃ e : (colours Y).obj G ≅ (colours Y).obj K ⊗ (colours Y).obj F, ∀ a,
    (colours Y).map (β a) ≫ e.hom = e.hom ≫ _ ◁ (colours Y).map (α a)

variable {α : A →ₐ[k] End F} {β : A →ₐ[k] End G} {β' : A →ₐ[k] End G'}

/-- Multiples by isomorphic sheaves. -/
theorem IsMultiple.of_iso_left (h : IsMultiple K α β) (i : K ≅ K') : IsMultiple K' α β := by
  obtain ⟨e, he⟩ := h
  refine ⟨e ≪≫ whiskerRightIso ((colours Y).mapIso i) _, fun a => ?_⟩
  simp [reassoc_of% he a, whisker_exchange]

/-- Sheaves that are isomorphic to multiples. -/
theorem IsMultiple.of_iso_right (h : IsMultiple K α β) (i : G' ≅ G)
    (hi : ∀ a, β' a ≫ i.hom = i.hom ≫ β a) : IsMultiple K α β' := by
  obtain ⟨e, he⟩ := h
  refine ⟨(colours Y).mapIso i ≪≫ e, fun a => ?_⟩
  have := (colours Y).congr_map (hi a)
  rw [Functor.map_comp, Functor.map_comp] at this
  simp [reassoc_of% this, he]

/-- **Multiples are unique**, with the action. -/
theorem IsMultiple.exists_iso (h : IsMultiple K α β) (h' : IsMultiple K α β') :
    ∃ e : G ≅ G', ∀ a, β a ≫ e.hom = e.hom ≫ β' a := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨(colours Y).preimageIso (e ≪≫ e'.symm), fun a => (colours Y).map_injective ?_⟩
  rw [Functor.map_comp, Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage]
  simp [reassoc_of% he a, he', ← cancel_mono e'.hom]

/-- **A sheaf is its multiple by the structure sheaf.** -/
theorem isMultiple_unitObject : IsMultiple (unitObject Y) α α := by
  have := quasicategory_dgAlgebra k
  obtain ⟨i⟩ := nonempty_toColours_unitObject_iso (isCoCartesianFamily_moduleFamilyProj k) Y
  refine ⟨(λ_ _).symm ≪≫ whiskerRightIso i.symm _, fun a => ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc, ← whisker_exchange]
  exact leftUnitor_inv_naturality_assoc ((colours Y).map (α a)) _

/-- **Inverse images of multiples** are multiples. -/
theorem IsMultiple.pullback (h : IsMultiple K α β) (f : X ⟶ Y) :
    IsMultiple ((hoPull f).obj K) (((hoPull f).mapEndAlgHom F).comp α)
      (((hoPull f).mapEndAlgHom G).comp β) := by
  obtain ⟨e, he⟩ := h
  refine ⟨(coloursPull f).app G ≪≫ (colourPullback f).mapIso e ≪≫
    (Functor.Monoidal.μIso (colourPullback f) _ _).symm ≪≫
      (((coloursPull f).app K).symm ⊗ᵢ ((coloursPull f).app F).symm), fun a => ?_⟩
  have h₁ := (coloursPull f).hom.naturality (β a)
  have h₂ := (coloursPull f).inv.naturality (α a)
  have h₃ := (colourPullback f).congr_map (he a)
  change (colours X).map ((hoPull f).map (β a)) ≫ _ =
    _ ≫ _ ◁ (colours X).map ((hoPull f).map (α a))
  dsimp at h₁ h₂ h₃ ⊢
  rw [Functor.map_comp, Functor.map_comp] at h₃
  have h₄ := congrArg (fun g => (colours X).obj ((hoPull f).obj K) ◁ g) h₂
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp] at h₄
  rw [reassoc_of% h₁, reassoc_of% h₃]
  simp [MonoidalCategory.tensorHom_def, ← h₄,
    ← whisker_exchange_assoc _ ((colourPullback f).map ((colours Y).map (α a)))]

/-- Multiples by an inverse image. -/
theorem IsMultiple.isMultipleBy {f : X ⟶ Y} {F G : StableHomotopy (isStableCategory_qcoh X)}
    {K : StableHomotopy (isStableCategory_qcoh Y)} {α : A →ₐ[k] End F} {β : A →ₐ[k] End G}
    (h : IsMultiple ((hoPull f).obj K) α β) :
    IsMultipleBy (colourPullback f) (fun a => (toSheafColours X).map (β a))
      (fun a => (toSheafColours X).map (α a)) := by
  obtain ⟨e, he⟩ := h
  exact ⟨(colours Y).obj K, e ≪≫ whiskerRightIso ((coloursPull f).app K) _, fun a => by
    simp [reassoc_of% he a, whisker_exchange]⟩

open AlgebraicGeometry in
/-- Inverse images of multiples along maps of schemes are multiples. -/
theorem IsMultiple.inverseImage {S T : Over (Spec (CommRingCat.of k))} {F G K : SchemeCrystals T}
    {α : A →ₐ[k] End F} {β : A →ₐ[k] End G} (h : IsMultiple K α β) (f : S ⟶ T) :
    IsMultiple ((schemeInverse f).obj K) (((schemeInverse f).mapEndAlgHom F).comp α)
      (((schemeInverse f).mapEndAlgHom G).comp β) :=
  h.pullback _

open AlgebraicGeometry LanglandsTheory in
/-- **Multiples live where the factor does.** -/
theorem IsMultiple.vanishesOff {S : Over (Spec (CommRingCat.of k))} {U : Set S.left}
    {F G K : StableHomotopy (isStableCategory_qcoh ((schemeDeRham k).obj S))}
    {α : A →ₐ[k] End F} {β : A →ₐ[k] End G} (h : IsMultiple K α β)
    (hK : vanishesOff S U K) : vanishesOff S U G := by
  obtain ⟨F, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective F
  obtain ⟨G, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective G
  obtain ⟨K, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective K
  obtain ⟨e, -⟩ := h
  refine vanishesOff_of_sheafClass_eq_mul (c := sheafClass F) (M := K) ?_ hK
  rw [mul_comm]
  exact sheafClass_eq_mul_iff.2 ⟨e⟩

section Functor

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftRightColours
  isTriangulatedRightColours linearColours monoidalLinearColours

/-- **The multiples of a sheaf with an action** are the values of a triangulated functor of the
factor, and the action is natural. -/
theorem exists_isMultiple (α : A →ₐ[k] End F) :
    ∃ (P : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_qcoh Y))
      (_ : P.CommShift ℤ) (β : ∀ K, A →ₐ[k] End (P.obj K)), P.IsTriangulated ∧
        (∀ ⦃K K'⦄ (u : K ⟶ K') a, β K a ≫ P.map u = P.map u ≫ β K' a) ∧
          ∀ K, IsMultiple K α (β K) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let _ : (toColours hm Y).CommShift ℤ := (chosenColours hm Y).commShift
  have : (toColours hm Y).IsTriangulated := (chosenColours hm Y).isTriangulated
  let adj : toColours hm Y ⊣ (toColours hm Y).inv := (toColours hm Y).asEquivalence.toAdjunction
  let _ : (toColours hm Y).inv.CommShift ℤ := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have : (toColours hm Y).inv.IsTriangulated := adj.isTriangulated_rightAdjoint
  have := (toColours hm Y).additive_inv
  have := (toColours hm Y).linear_inv k
  let Q (K : StableHomotopy (isStableCategory_qcoh Y)) :=
    toColours hm Y ⋙ tensorLeft ((toColours hm Y).obj K) ⋙ (toColours hm Y).inv
  refine ⟨toColours hm Y ⋙ tensorRight ((toColours hm Y).obj F) ⋙ (toColours hm Y).inv,
    inferInstance, fun K => ((Q K).mapEndAlgHom F).comp α, inferInstance, fun K K' u a => ?_,
    fun K => ⟨(toColours hm Y).asEquivalence.counitIso.app _, fun a =>
      (toColours hm Y).asEquivalence.counitIso.hom.naturality _⟩⟩
  exact ((toColours hm Y).inv.map_comp _ _).symm.trans ((congrArg (toColours hm Y).inv.map
    (whisker_exchange _ _)).trans ((toColours hm Y).inv.map_comp _ _))

end Functor

end SatakeTheory.MainEquivalence

end
