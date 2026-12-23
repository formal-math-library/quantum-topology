/-
Laws of tensor products of 1-morphisms of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Squares
import Canon.StatementNotions.Dicategory.TensorOne

/-!
# Laws of tensor products of 1-morphisms

Tensor products of 1-morphisms are compatible with composition and identities up to equivalence,
and the associators and unitors of the 1-cells are isomorphisms over those of the 0-cells.

## Main results

* `StatementNotions.HoCat.oneClass_tensorOne_idOne`,
  `StatementNotions.HoCat.oneClass_tensorOne_hcomp`: identities and composites.
* `StatementNotions.HomBicategory.hasSquare_associator`,
  `StatementNotions.HomBicategory.hasSquare_leftUnitor`,
  `StatementNotions.HomBicategory.hasSquare_rightUnitor`: the constraints.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions

open HomBicategory HoCat CellClasses Smc

attribute [local instance] monoidal symmetric braided

variable {C : Dicategory smc.{u, v}} {a a' a'' b b' b'' c c' d d' : C.C₀.carrier}

namespace HomBicategory

/-- The tensor product of two 1-morphisms is isomorphic to that of the 1-cells. -/
theorem hasSquare_tensorOne (D : HomBicategory C a a') (E : HomBicategory C b b') :
    HasSquare C (tensorator C.s₀ D.1 E.1).hom (tensorator C.t₀ D.1 E.1).hom (tensorOne D E).1
      (D.1 ⊗ E.1) := by
  obtain ⟨D, rfl, rfl⟩ := D
  obtain ⟨E, rfl, rfl⟩ := E
  refine (IsomorphicOver.symm (hasSquare_moveEnds _ _ _)).congr ?_ ?_
  · simpa using isEqUpTo_refl _
  · simpa using isEqUpTo_refl _

/-- The tensor product of 1-cells is isomorphic to that of the 1-morphisms. -/
theorem tensorOne_hasSquare (D : HomBicategory C a a') (E : HomBicategory C b b') :
    HasSquare C (tensorator C.s₀ D.1 E.1).inv (tensorator C.t₀ D.1 E.1).inv (D.1 ⊗ E.1)
      (tensorOne D E).1 :=
  (hasSquare_tensorOne D E).symm

/-! ### Isomorphisms of 1-cells -/

/-- Squares have a tensor product. -/
theorem HasSquare.tensor {D : HomBicategory C a a'} {E : HomBicategory C b b'}
    {D' : HomBicategory C c c'} {E' : HomBicategory C d d'} {φ : a ⟶ c} {ψ : a' ⟶ c'} {φ' : b ⟶ d}
    {ψ' : b' ⟶ d'} (h : HasSquare C φ ψ D.1 D'.1) (h' : HasSquare C φ' ψ' E.1 E'.1) :
    HasSquare C (φ ⊗ₘ φ') (ψ ⊗ₘ ψ') (tensorOne D E).1 (tensorOne D' E').1 := by
  obtain ⟨D, rfl, rfl⟩ := D
  obtain ⟨E, rfl, rfl⟩ := E
  obtain ⟨D', rfl, rfl⟩ := D'
  obtain ⟨E', rfl, rfl⟩ := E'
  obtain ⟨i, is, it⟩ := h
  obtain ⟨j, js, jt⟩ := h'
  obtain rfl := eq_of_isEqUpTo is
  obtain rfl := eq_of_isEqUpTo it
  obtain rfl := eq_of_isEqUpTo js
  obtain rfl := eq_of_isEqUpTo jt
  refine ((hasSquare_tensorOne _ _).trans ((IsomorphicOver.of_iso (i ⊗ᵢ j)).trans
    (tensorOne_hasSquare _ _))).congr (isEqUpTo_of_eq ?_) (isEqUpTo_of_eq ?_)
  · rw [← Category.assoc, Iso.comp_inv_eq]
    exact (Functor.LaxMonoidal.μ_natural C.s₀.toFunctor i.hom j.hom).symm
  · rw [← Category.assoc, Iso.comp_inv_eq]
    exact (Functor.LaxMonoidal.μ_natural C.t₀.toFunctor i.hom j.hom).symm

/-- The tensor product of identities is isomorphic to an identity. -/
theorem hasSquare_tensorOne_idOne (a b : C.C₀.carrier) : HasSquare C (𝟙 (a ⊗ b)) (𝟙 (a ⊗ b))
    (tensorOne (idOne C a) (idOne C b)).1 (C.idCell₁ (a ⊗ b)) := by
  refine ((hasSquare_tensorOne _ _).trans (IsomorphicOver.symm (φ := tensorator ..)
    (ψ := tensorator ..) (isomorphicOver_id_tensor C.id₁_source C.id₁_target a b))).congr ?_ ?_
  · exact (isEqUpTo_of_eq (Iso.hom_inv_id _)).trans
      (isEqUpTo_id (congrArg₂ (· ⊗ ·) (C.src₀_idCell₁ a) (C.src₀_idCell₁ b)))
  · exact (isEqUpTo_of_eq (Iso.hom_inv_id _)).trans
      (isEqUpTo_id (congrArg₂ (· ⊗ ·) (C.tgt₀_idCell₁ a) (C.tgt₀_idCell₁ b)))

/-- Tensor products of 1-morphisms are associative over the associator of 0-cells. -/
theorem hasSquare_associator (D : HomBicategory C a a') (E : HomBicategory C b b')
    (F : HomBicategory C c c') : HasSquare C (α_ a b c).hom (α_ a' b' c').hom
      (tensorOne (tensorOne D E) F).1 (tensorOne D (tensorOne E F)).1 := by
  obtain ⟨D, rfl, rfl⟩ := D
  obtain ⟨E, rfl, rfl⟩ := E
  obtain ⟨F, rfl, rfl⟩ := F
  have h₁ := HasSquare.tensor (D' := ⟨D ⊗ E, rfl, rfl⟩)
    (hasSquare_tensorOne ⟨D, rfl, rfl⟩ ⟨E, rfl, rfl⟩) (.refl ⟨F, rfl, rfl⟩)
  have h₂ := hasSquare_tensorOne (C := C) ⟨D ⊗ E, rfl, rfl⟩ ⟨F, rfl, rfl⟩
  have h₃ := tensorOne_hasSquare (C := C) ⟨D, rfl, rfl⟩ ⟨E ⊗ F, rfl, rfl⟩
  have h₄ := HasSquare.tensor (E := ⟨E ⊗ F, rfl, rfl⟩) (.refl ⟨D, rfl, rfl⟩)
    (tensorOne_hasSquare ⟨E, rfl, rfl⟩ ⟨F, rfl, rfl⟩)
  exact (h₁.trans (h₂.trans ((IsomorphicOver.of_iso (α_ D E F)).trans (h₃.trans h₄)))).congr
    (isEqUpTo_of_eq (tensorator_associator C.s₀ D E F))
    (isEqUpTo_of_eq (tensorator_associator C.t₀ D E F))

/-- The identity of the unit is isomorphic to the unit of the 1-cells. -/
theorem hasSquare_idOne_unit : HasSquare C (unitComparison C.s₀).hom (unitComparison C.t₀).hom
    (idOne C (𝟙_ C.C₀.carrier)).1 (𝟙_ C.C₁.carrier) :=
  ⟨(unitComparison C.id₁).symm,
    isEqUpTo_inv (g := C.s₀.toFunctor.mapIso (unitComparison C.id₁))
      (isEqUpTo_unitComparison C.id₁_source),
    isEqUpTo_inv (g := C.t₀.toFunctor.mapIso (unitComparison C.id₁))
      (isEqUpTo_unitComparison C.id₁_target)⟩

/-- The identity of the unit is a left unit over the left unitor of 0-cells. -/
theorem hasSquare_leftUnitor (D : HomBicategory C a a') : HasSquare C (λ_ a).hom (λ_ a').hom
    (tensorOne (idOne C (𝟙_ C.C₀.carrier)) D).1 D.1 := by
  obtain ⟨D, rfl, rfl⟩ := D
  have h := HasSquare.tensor (D' := ⟨𝟙_ C.C₁.carrier, rfl, rfl⟩) hasSquare_idOne_unit
    (.refl ⟨D, rfl, rfl⟩)
  refine (h.trans ((hasSquare_tensorOne (C := C) ⟨𝟙_ C.C₁.carrier, rfl, rfl⟩ ⟨D, rfl, rfl⟩).trans
    (IsomorphicOver.of_iso (λ_ D)))).congr ?_ ?_
  · rw [Functor.LaxMonoidal.left_unitality C.s₀.toFunctor D, tensorHom_id]
    exact isEqUpTo_refl _
  · rw [Functor.LaxMonoidal.left_unitality C.t₀.toFunctor D, tensorHom_id]
    exact isEqUpTo_refl _

/-- The identity of the unit is a right unit over the right unitor of 0-cells. -/
theorem hasSquare_rightUnitor (D : HomBicategory C a a') : HasSquare C (ρ_ a).hom (ρ_ a').hom
    (tensorOne D (idOne C (𝟙_ C.C₀.carrier))).1 D.1 := by
  obtain ⟨D, rfl, rfl⟩ := D
  have h := HasSquare.tensor (E' := ⟨𝟙_ C.C₁.carrier, rfl, rfl⟩) (.refl ⟨D, rfl, rfl⟩)
    hasSquare_idOne_unit
  refine (h.trans ((hasSquare_tensorOne (C := C) ⟨D, rfl, rfl⟩ ⟨𝟙_ C.C₁.carrier, rfl, rfl⟩).trans
    (IsomorphicOver.of_iso (ρ_ D)))).congr ?_ ?_
  · rw [Functor.LaxMonoidal.right_unitality C.s₀.toFunctor D, id_tensorHom]
    exact isEqUpTo_refl _
  · rw [Functor.LaxMonoidal.right_unitality C.t₀.toFunctor D, id_tensorHom]
    exact isEqUpTo_refl _

end HomBicategory

/-! ### Classes of 1-morphisms -/

namespace HoCat

/-- The tensor product of identities is an identity. -/
theorem oneClass_tensorOne_idOne (a b : C.C₀.carrier) :
    oneClass (tensorOne (idOne C a) (idOne C b)) = 𝟙 (⟨a ⊗ b⟩ : HoCat C) :=
  oneClass_eq_of_hasSquare (hasSquare_tensorOne_idOne a b)

/-- Tensor products of composites are composites of tensor products. -/
theorem oneClass_tensorOne_hcomp (D : HomBicategory C a a') (D' : HomBicategory C a' a'')
    (E : HomBicategory C b b') (E' : HomBicategory C b' b'') :
    oneClass (tensorOne (hcomp D D') (hcomp E E')) =
      oneClass (tensorOne D E) ≫ oneClass (tensorOne D' E') := by
  have hs : C.s₀.toFunctor.obj (hcomp D D').1 ⊗ C.s₀.toFunctor.obj (hcomp E E').1 = a ⊗ b :=
    congrArg₂ (· ⊗ ·) (hcomp D D').2.1 (hcomp E E').2.1
  have ht : C.t₀.toFunctor.obj (hcomp D D').1 ⊗ C.t₀.toFunctor.obj (hcomp E E').1 = a'' ⊗ b'' :=
    congrArg₂ (· ⊗ ·) (hcomp D D').2.2 (hcomp E E').2.2
  have h := isomorphicOver_comp_tensor C.hcomp_source C.hcomp_target
    ⟨(tensorOne D E).1, (tensorOne D' E').1, composable _ _⟩ ⟨D.1, D'.1, composable _ _⟩
    ⟨E.1, E'.1, composable _ _⟩ (φ := 𝟙 _) (ψ := 𝟙 _) (ψ' := 𝟙 _) (χ := 𝟙 _)
    (by simpa using hasSquare_tensorOne D E) (by simpa using hasSquare_tensorOne D' E')
    (isEqUpTo_id (congrArg₂ (· ⊗ ·) (composable D D') (composable E E'))) (φ' := 𝟙 _) (χ' := 𝟙 _)
    (isEqUpTo_id (congrArg₂ (· ⊗ ·) (D.2.1.trans (hcomp D D').2.1.symm)
      (E.2.1.trans (hcomp E E').2.1.symm)))
    (isEqUpTo_id (congrArg₂ (· ⊗ ·) (D'.2.2.trans (hcomp D D').2.2.symm)
      (E'.2.2.trans (hcomp E E').2.2.symm)))
  refine oneClass_eq_of_hasSquare (E := hcomp (tensorOne D E) (tensorOne D' E'))
    (((hasSquare_tensorOne (hcomp D D') (hcomp E E')).trans
      (IsomorphicOver.symm (φ := Iso.refl _ ≪≫ tensorator ..)
        (ψ := Iso.refl _ ≪≫ tensorator ..) h)).congr ?_ ?_)
  · simpa using isEqUpTo_id hs
  · simpa using isEqUpTo_id ht

/-- The tensor product of the 1-morphisms of isomorphisms is that of their tensor product. -/
theorem oneClass_tensorOne_companionOne (φ : a ⟶ a') (ψ : b ⟶ b') :
    oneClass (tensorOne (companionOne φ) (companionOne ψ)) =
      oneClass (companionOne (φ ⊗ₘ ψ)) := by
  have h : HasSquare C (φ ⊗ₘ ψ) (𝟙 _) (tensorOne (companionOne φ) (companionOne ψ)).1
      (idOne C (a' ⊗ b')).1 :=
    ((HasSquare.tensor (D' := idOne C a') (E' := idOne C b') (companionOne_hasSquare φ)
      (companionOne_hasSquare ψ)).trans (hasSquare_tensorOne_idOne a' b')).congr
        (isEqUpTo_of_eq (Category.comp_id _)) (isEqUpTo_of_eq (by simp))
  have e := h.commutes
  rw [oneClass_companionOne_id, Category.comp_id] at e
  exact e.trans (Category.comp_id (oneClass (companionOne (φ ⊗ₘ ψ))))

end HoCat

end StatementNotions
