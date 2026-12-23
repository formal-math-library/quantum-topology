/-
The traces of Radford's isomorphism of a finite tensor category.
-/
import Canon.Lemmas.DrinfeldCenter.LeftDual
import Canon.Lemmas.TensorCat.DeligneGaussSum
import Canon.Lemmas.TensorCat.RadfordEquivalence.EnvelopeTrace
import Canon.Lemmas.TensorCat.RadfordEquivalence.MapTrace

/-!
# Traces of Radford's isomorphism

Let `T` be a tensor category whose distinguished invertible object is isomorphic to the unit object.
The functor `(X, Y) ↦ X ⊠ Y` to the enveloping category is monoidal, so that the traces of Radford's
isomorphism `Vᘁᘁ ≅ ᘁᘁV` in the enveloping category are traces in `T`: the trace of `t : V ⟶ ᘁᘁV` is
the trace of `ᘁᘁV ≅ Vᘁᘁ` and of the mate `ᘁV ⟶ Vᘁ` of `t`.

## Main results

* `CategoryTheory.EnvelopingCategory.boxFunctor`: the functor `(X, Y) ↦ X ⊠ Y`.
* `CategoryTheory.EnvelopingCategory.trace_radfordIso`: the traces of Radford's isomorphism.
-/

universe w v₁ u₁ v₃ u₃

namespace CategoryTheory.EnvelopingCategory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalOpposite

variable {k : Type w} [Field k] {T : Type u₁} [Category.{v₁} T] [Preadditive T] [Linear k T]
  [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P]

/-- The monoidal functor `(X, Y) ↦ X ⊠ Y` from `T × Tᴹᵒᵖ` to the enveloping category. -/
abbrev boxFunctor (E : EnvelopingCategory k T P) : T × Tᴹᵒᵖ ⥤ P :=
  Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor

instance (E : EnvelopingCategory k T P) : E.boxFunctor.Monoidal := E.tensorMonoidal

theorem boxFunctor_map_left (E : EnvelopingCategory k T P) {X X' : T} (f : X ⟶ X') :
    E.boxFunctor.map (Prod.mkHom f (𝟙 (𝟙_ Tᴹᵒᵖ))) = (E.tensor.map f).app (𝟙_ T) :=
  (congrArg _ ((E.tensor.obj X').map_id (𝟙_ T))).trans (Category.comp_id _)

theorem boxFunctor_map_right (E : EnvelopingCategory k T P) {X X' : T} (f : X ⟶ X') :
    E.boxFunctor.map (Prod.mkHom (𝟙 (𝟙_ T)) f.mop) = (E.tensor.obj (𝟙_ T)).map f := by
  have h : (E.tensor.map (𝟙 (𝟙_ T))).app X = 𝟙 _ := by rw [E.tensor.map_id, NatTrans.id_app]
  exact (congrArg (fun x => x ≫ (E.tensor.obj (𝟙_ T)).map f) h).trans (Category.id_comp _)

/-- The exact pairing of `(X, 𝟙)` and `(Y, 𝟙)` by an exact pairing of `X` and `Y`. -/
@[reducible]
def leftPairing (X Y : T) [ExactPairing X Y] :
    ExactPairing ((X, 𝟙_ Tᴹᵒᵖ) : T × Tᴹᵒᵖ) (Y, 𝟙_ Tᴹᵒᵖ) :=
  TensorCat.prodExactPairing X Y (𝟙_ Tᴹᵒᵖ) (𝟙_ Tᴹᵒᵖ)

/-- The exact pairing of `(𝟙, Y)` and `(𝟙, X)` by an exact pairing of `X` and `Y`. -/
@[reducible]
def rightPairing (X Y : T) [ExactPairing X Y] :
    ExactPairing ((𝟙_ T, mop Y) : T × Tᴹᵒᵖ) (𝟙_ T, mop X) :=
  letI := exactPairingMop X Y
  TensorCat.prodExactPairing (𝟙_ T) (𝟙_ T) (mop Y) (mop X)

variable [MonoidalLeftAction P T] in
/-- Endomorphisms `s` and `s'` of the unit object with `s ⊠ 𝟙 = 𝟙 ⊠ s'` are equal. -/
theorem eq_of_map_eq {E : EnvelopingCategory k T P}
    (φ : E.tensor ⋙ (Functor.whiskeringRight T P (T ⥤ T)).obj (curriedAction P T) ≅
      curriedTensor T ⋙ Functor.whiskeringLeft T T T ⋙
        (Functor.whiskeringLeft T (T ⥤ T) (T ⥤ T)).obj (curriedTensor T).flip) (s s' : 𝟙_ T ⟶ 𝟙_ T)
    (h : (E.tensor.map s).app (𝟙_ T) = (E.tensor.obj (𝟙_ T)).map s') : s = s' := by
  have h1 := leftActionUnitIso_naturality φ s
  have h2 := rightActionUnitIso_naturality φ s'
  rw [h, leftActionUnitIso_unit, h2] at h1
  exact ((cancel_epi _).1 h1).symm

section

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable (E : EnvelopingCategory k T P) [RightRigidCategory P] [RigidCategory T]
  (e₁ : ∀ V : T, (((E.tensor.obj V).obj (𝟙_ T))ᘁ : P) ≅ (E.tensor.obj (Vᘁ)).obj (𝟙_ T))
  (e₂ : ∀ V : T, (((E.tensor.obj (𝟙_ T)).obj V)ᘁ : P) ≅ (E.tensor.obj (𝟙_ T)).obj (ᘁV))

omit [RightRigidCategory P] in
/-- The evaluation of `V ⊠ 𝟙` is the value of the functor `(X, Y) ↦ X ⊠ Y` at that of `V`. -/
theorem boxRightDualEvaluation_eq (V : T) :
    letI := leftPairing V (Vᘁ : T)
    E.boxRightDualEvaluation V = μ E.boxFunctor ((Vᘁ : T), 𝟙_ Tᴹᵒᵖ) (V, 𝟙_ Tᴹᵒᵖ) ≫
      E.boxFunctor.map (ε_ (V, 𝟙_ Tᴹᵒᵖ) ((Vᘁ : T), 𝟙_ Tᴹᵒᵖ)) ≫ η E.boxFunctor := by
  have hu : ε_ (𝟙_ Tᴹᵒᵖ) (𝟙_ Tᴹᵒᵖ) = (λ_ (𝟙_ Tᴹᵒᵖ)).hom := unitors_equal.symm
  rw [boxRightDualEvaluation, ← hu]
  rfl

/-- The trace of `g ⊠ 𝟙 : X ⊠ 𝟙 ⟶ Vᘁᘁ ⊠ 𝟙 ≅ (V ⊠ 𝟙)ᘁᘁ` and `f ⊠ 𝟙 : Y ⊠ 𝟙 ⟶ Vᘁ ⊠ 𝟙 ≅ (V ⊠ 𝟙)ᘁ`. -/
theorem trace_left (he : E.IsBoxDualIso e₁ e₂) (V : T) {X Y : T} [ExactPairing X Y]
    (g : X ⟶ ((Vᘁ)ᘁ : T)) (f : Y ⟶ (Vᘁ : T)) :
    letI := leftPairing X Y
    letI := Functor.Monoidal.mapExactPairing E.boxFunctor (X, 𝟙_ Tᴹᵒᵖ) (Y, 𝟙_ Tᴹᵒᵖ)
    η_ (E.boxFunctor.obj (X, 𝟙_ Tᴹᵒᵖ)) (E.boxFunctor.obj (Y, 𝟙_ Tᴹᵒᵖ)) ≫
        ((E.tensor.map g).app (𝟙_ T) ≫ (E.boxDoubleDualIso e₁ V).inv) ▷ _ ≫
          _ ◁ ((E.tensor.map f).app (𝟙_ T) ≫ (e₁ V).inv) ≫ ε_ _ _ =
      ε E.boxFunctor ≫ (E.tensor.map (η_ X Y ≫ g ▷ Y ≫ (Vᘁ)ᘁ ◁ f ≫ ε_ _ _)).app (𝟙_ T) ≫
        η E.boxFunctor := by
  let := leftPairing X Y
  let := leftPairing V (Vᘁ : T)
  let := leftPairing (Vᘁ : T) ((Vᘁ)ᘁ : T)
  have h' : (e₁ (Vᘁ)).inv ▷ ((E.tensor.obj (Vᘁ)).obj (𝟙_ T)) ≫ ε_ _ _ =
      μ E.boxFunctor (((Vᘁ : T)ᘁ : T), 𝟙_ Tᴹᵒᵖ) ((Vᘁ : T), 𝟙_ Tᴹᵒᵖ) ≫
      E.boxFunctor.map (ε_ ((Vᘁ : T), 𝟙_ Tᴹᵒᵖ) (((Vᘁ : T)ᘁ : T), 𝟙_ Tᴹᵒᵖ)) ≫
        η E.boxFunctor := by
    have hu : ε_ (𝟙_ Tᴹᵒᵖ) (𝟙_ Tᴹᵒᵖ) = (λ_ (𝟙_ Tᴹᵒᵖ)).hom := unitors_equal.symm
    refine (he.1 (Vᘁ)).trans ?_
    rw [boxRightDualEvaluation, ← hu]
    rfl
  have h := Functor.Monoidal.map_trace E.boxFunctor (e₁ V) (e₁ (Vᘁ)) (X := (V, 𝟙_ Tᴹᵒᵖ))
    (Y := (Vᘁ, 𝟙_ Tᴹᵒᵖ)) (Z := ((Vᘁ)ᘁ, 𝟙_ Tᴹᵒᵖ)) (X' := (X, 𝟙_ Tᴹᵒᵖ)) (Y' := (Y, 𝟙_ Tᴹᵒᵖ))
    h' (Prod.mkHom g (𝟙 _)) (Prod.mkHom f (𝟙 _))
  rw [boxFunctor_map_left, boxFunctor_map_left] at h
  refine Eq.trans h ?_
  rw [← boxFunctor_map_left]
  congr 3
  refine Prod.ext rfl ?_
  simp only [prod_comp, prodMonoidal_whiskerRight, prodMonoidal_whiskerLeft]
  simp
  exact (ρ_ (𝟙_ Tᴹᵒᵖ)).inv_hom_id

/-- The trace of `𝟙 ⊠ t : 𝟙 ⊠ V ⟶ 𝟙 ⊠ ᘁᘁV ≅ (𝟙 ⊠ V)ᘁᘁ`. -/
theorem trace_right (he : E.IsBoxDualIso e₁ e₂) (V : T) (t : V ⟶ ᘁᘁV) :
    η_ ((E.tensor.obj (𝟙_ T)).obj V) (((E.tensor.obj (𝟙_ T)).obj V)ᘁ : P) ≫
        ((E.tensor.obj (𝟙_ T)).map t ≫ (E.boxDoubleDualIsoOp e₂ V).inv) ▷ _ ≫ ε_ _ _ =
      ε E.boxFunctor ≫ (E.tensor.obj (𝟙_ T)).map
        (η_ (ᘁV : T) V ≫ (ᘁV : T) ◁ t ≫ ε_ (ᘁᘁV : T) (ᘁV : T)) ≫ η E.boxFunctor := by
  let := rightPairing (ᘁV : T) V
  let := rightPairing (ᘁᘁV : T) (ᘁV : T)
  have hu : ε_ (𝟙_ T) (𝟙_ T) = (λ_ (𝟙_ T)).hom := unitors_equal.symm
  have h₁ : (e₂ V).inv ▷ ((E.tensor.obj (𝟙_ T)).obj V) ≫ ε_ _ _ =
      μ E.boxFunctor (𝟙_ T, mop (ᘁV)) (𝟙_ T, mop V) ≫
        E.boxFunctor.map (ε_ (𝟙_ T, mop V) (𝟙_ T, mop (ᘁV))) ≫ η E.boxFunctor := by
    refine (he.2 V).trans ?_
    rw [boxLeftDualEvaluation, ← hu]
    rfl
  have h₂ : (e₂ (ᘁV)).inv ▷ ((E.tensor.obj (𝟙_ T)).obj (ᘁV)) ≫ ε_ _ _ =
      μ E.boxFunctor (𝟙_ T, mop (ᘁᘁV)) (𝟙_ T, mop (ᘁV)) ≫
        E.boxFunctor.map (ε_ (𝟙_ T, mop (ᘁV)) (𝟙_ T, mop (ᘁᘁV))) ≫ η E.boxFunctor := by
    refine (he.2 (ᘁV)).trans ?_
    rw [boxLeftDualEvaluation, ← hu]
    rfl
  have h := Functor.Monoidal.map_trace_self E.boxFunctor (e₂ V) (e₂ (ᘁV)) (X := (𝟙_ T, mop V))
    (Y := (𝟙_ T, mop (ᘁV))) (Z := (𝟙_ T, mop (ᘁᘁV))) h₁ h₂ (Prod.mkHom (𝟙 _) t.mop)
  rw [boxFunctor_map_right] at h
  refine Eq.trans h ?_
  rw [← boxFunctor_map_right]
  congr 3
  refine Prod.ext ?_ rfl
  simp
  exact (ρ_ (𝟙_ T)).inv_hom_id

variable [MonoidalLeftAction P T] [MonoidalLeftAction.HasInternalHom P T]

variable {E e₁ e₂} in
/-- The trace of `t : V ⟶ ᘁᘁV` is the trace of Radford's isomorphism `ᘁᘁV ≅ Vᘁᘁ` and of the mate
`t' : ᘁV ⟶ Vᘁ` of `t`, if the form of the canonical algebra is not zero at the unit. -/
theorem trace_radfordIso
    (φ : E.tensor ⋙ (Functor.whiskeringRight T P (T ⥤ T)).obj (curriedAction P T) ≅
      curriedTensor T ⋙ Functor.whiskeringLeft T T T ⋙
        (Functor.whiskeringLeft T (T ⥤ T) (T ⥤ T)).obj (curriedTensor T).flip)
    {hE : E.IsNaturalAction} (D : E.DualDistinguishedObject hE) (u : 𝟙_ T ≅ D.obj)
    (he : E.IsBoxDualIso e₁ e₂) {a : k} (ha : a ≠ 0)
    (hD : (MonObj.one : 𝟙_ P ⟶ (internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ≫
      (internalEndUnitIso D u).hom ≫ formOfDualIso D.iso = a • 𝟙 (𝟙_ P))
    (V : T) (t : V ⟶ ᘁᘁV) (t' : (ᘁV : T) ⟶ (Vᘁ : T))
    (ht : t' ▷ V ≫ ε_ V (Vᘁ : T) = (ᘁV : T) ◁ t ≫ ε_ (ᘁᘁV : T) (ᘁV : T)) :
    η_ (ᘁV : T) V ≫ (ᘁV : T) ◁ t ≫ ε_ (ᘁᘁV : T) (ᘁV : T) =
      η_ (ᘁᘁV : T) (ᘁV : T) ≫ (radfordIso φ D u e₁ e₂ V).inv ▷ (ᘁV : T) ≫
        ((Vᘁ : T)ᘁ : T) ◁ t' ≫ ε_ (Vᘁ : T) ((Vᘁ : T)ᘁ : T) := by
  let := leftPairing (ᘁᘁV : T) (ᘁV : T)
  let p : ExactPairing ((E.tensor.obj (ᘁᘁV)).obj (𝟙_ T)) ((E.tensor.obj (ᘁV)).obj (𝟙_ T)) :=
    Functor.Monoidal.mapExactPairing E.boxFunctor (ᘁᘁV, 𝟙_ Tᴹᵒᵖ) (ᘁV, 𝟙_ Tᴹᵒᵖ)
  have hl := trace_left E e₁ e₂ he V (radfordIso φ D u e₁ e₂ V).inv t'
  have hr := trace_right E e₁ e₂ he V t
  have h0 : ((E.tensor.map t').app (𝟙_ T) ≫ (e₁ V).inv) ▷ (E.tensor.obj V).obj (𝟙_ T) ≫ ε_ _ _ =
      (E.tensor.obj (ᘁV)).obj (𝟙_ T) ◁ (E.tensor.map t).app (𝟙_ T) ≫
        ε_ ((E.tensor.obj (ᘁᘁV)).obj (𝟙_ T)) ((E.tensor.obj (ᘁV)).obj (𝟙_ T)) := by
    let := leftPairing V (Vᘁ : T)
    have h := Functor.Monoidal.map_whiskerRight_evaluation E.boxFunctor (X := (V, 𝟙_ Tᴹᵒᵖ))
      (Y := ((Vᘁ : T), 𝟙_ Tᴹᵒᵖ)) (X' := (ᘁᘁV, 𝟙_ Tᴹᵒᵖ)) (Y' := (ᘁV, 𝟙_ Tᴹᵒᵖ))
      (Prod.mkHom t' (𝟙 (𝟙_ Tᴹᵒᵖ))) (Prod.mkHom t (𝟙 (𝟙_ Tᴹᵒᵖ))) (Prod.ext ht (by simp; rfl))
    rw [boxFunctor_map_left, boxFunctor_map_left] at h
    rw [comp_whiskerRight, Category.assoc, he.1 V, boxRightDualEvaluation_eq E V]
    exact h
  have key := trace_radfordBoxIso φ D u e₁ e₂ V t
    (a • ((E.tensor.map t').app (𝟙_ T) ≫ (e₁ V).inv)) (by
      rw [hD, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, h0, Linear.comp_smul,
        Linear.comp_smul, Category.comp_id])
  rw [hD] at key
  have h1 : (E.tensor.obj (𝟙_ T)).map t ≫ (ρ_ _).inv ≫ _ ◁ (a • 𝟙 (𝟙_ P)) ≫ (ρ_ _).hom ≫
      (E.boxDoubleDualIsoOp e₂ V).inv =
      a • ((E.tensor.obj (𝟙_ T)).map t ≫ (E.boxDoubleDualIsoOp e₂ V).inv) := by
    simp
  have h2 : (radfordBoxIso φ D u e₁ e₂ V).hom =
      (E.tensor.map (radfordIso φ D u e₁ e₂ V).inv).app (𝟙_ T) ≫ (E.boxDoubleDualIso e₁ V).inv :=
    rfl
  rw [h1, h2] at key
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul] at key
  have key' := (smul_right_injective _ ha) key
  have e := (hr.symm.trans key').trans hl
  rw [← boxFunctor_map_right, ← boxFunctor_map_left] at e
  have e' := Functor.Monoidal.map_eq_of_unit_comp E.boxFunctor e
  exact (eq_of_map_eq φ _ _ ((boxFunctor_map_left E _).symm.trans
    (e'.symm.trans (boxFunctor_map_right E _)))).symm

end

end CategoryTheory.EnvelopingCategory
