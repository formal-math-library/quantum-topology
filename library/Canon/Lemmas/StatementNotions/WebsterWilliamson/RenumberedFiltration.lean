import Canon.StatementNotions.WebsterWilliamson.FilteredObject

/-!
# Filtrations with their steps renumbered

If the steps of a filtration are renumbered by a shift, then the pages of its spectral sequence stay
the same, with their gradings shifted.

## Main definitions and results

* `WebsterWilliamson.SpectralObject.renumber W d`: the filtration whose step `i` is the step `i + d`
  of `W`.
* `WebsterWilliamson.SpectralObject.nonempty_page_renumber_iso`: its pages.
-/

open CategoryTheory Limits Pretriangulated ComposableArrows

noncomputable section

namespace WebsterWilliamson.SpectralObject

/-- The map that adds `d` to the numbers of the steps. -/
def addIndex (d : ℤ) : EInt →o EInt where
  toFun := WithBot.map (WithTop.map (· + d))
  monotone' := WithBot.monotone_map_iff.2 (WithTop.monotone_map_iff.2 fun _ _ h ↦ by simpa using h)

variable {C A : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* A] [Abelian A]

/-- The boundary maps of the values of a homological functor. -/
theorem mapHomologicalFunctor_δ_eq {ι : Type*} [Category* ι] (V : Triangulated.SpectralObject C ι)
    (H : C ⥤ A) [H.IsHomological] {i j k : ι} (f : i ⟶ j) (g : j ⟶ k) (n n' : ℤ)
    (hn : n + 1 = n') :
    letI := Functor.ShiftSequence.tautological H ℤ
    (V.mapHomologicalFunctor H).δ f g n n' hn =
      H.map ((V.δ f g)⟦n⟧' ≫ (shiftFunctorAdd' C 1 n n' (by lia)).inv.app _) := by
  rw [H.map_comp]
  exact congrArg (_ ≫ ·) (Category.id_comp _)

section Precomp

variable {ι ι' : Type*} [Category* ι] [Category* ι'] (W : Triangulated.SpectralObject C ι)
  (τ : ι' ⥤ ι)

/-- The values of a renumbered spectral object. -/
def precompIso {i j : ι'} (f : i ⟶ j) :
    (W.precomp τ).ω₁.obj (mk₁ f) ≅ W.ω₁.obj (mk₁ (τ.map f)) :=
  W.ω₁.mapIso (τ.mapComposableArrowsObjMk₁Iso f)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
attribute [local simp] Precomp.map Precomp.obj Triangulated.SpectralObject.δ in
/-- They are compatible with the boundary maps. -/
theorem precomp_δ {i j k : ι'} (f : i ⟶ j) (g : j ⟶ k) :
    (W.precomp τ).δ f g ≫ (precompIso W τ f).hom⟦(1 : ℤ)⟧' =
      (precompIso W τ g).hom ≫ W.δ (τ.map f) (τ.map g) := by
  have h := W.δ'.naturality (τ.mapComposableArrowsObjMk₂Iso f g).hom
  have h₁ : (W.ω₁.map (τ.mapComposableArrowsObjMk₁Iso f).inv)⟦(1 : ℤ)⟧' ≫
      (W.ω₁.map (τ.mapComposableArrowsObjMk₁Iso f).hom)⟦(1 : ℤ)⟧' = 𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
  have e₁ : (functorArrows ι 1 2 2).map (τ.mapComposableArrowsObjMk₂Iso f g).hom = 𝟙 _ := by
    ext <;> rfl
  have e₂ : (functorArrows ι 0 1 2).map (τ.mapComposableArrowsObjMk₂Iso f g).hom = 𝟙 _ := by
    ext <;> rfl
  have h₂ : W.δ'.app ((τ.mapComposableArrows 2).obj (mk₂ f g)) =
      W.δ'.app (mk₂ (τ.map f) (τ.map g)) := by
    have a₁ := congrArg W.ω₁.map e₁
    have a₂ := congrArg (fun x ↦ (W.ω₁.map x)⟦(1 : ℤ)⟧') e₂
    exact ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·)
      (a₂.trans ((congrArg (·⟦(1 : ℤ)⟧') (W.ω₁.map_id _)).trans
        (CategoryTheory.Functor.map_id _ _))).symm)).trans (h.symm.trans
          ((congrArg (· ≫ _) (a₁.trans (W.ω₁.map_id _))).trans (Category.id_comp _)))
  have key : (W.precomp τ).δ f g = W.ω₁.map (τ.mapComposableArrowsObjMk₁Iso g).hom ≫
      W.δ'.app ((τ.mapComposableArrows 2).obj (mk₂ f g)) ≫
        (W.ω₁.map (τ.mapComposableArrowsObjMk₁Iso f).inv)⟦(1 : ℤ)⟧' := rfl
  have key' : ((W.precomp τ).δ f g ≫ (precompIso W τ f).hom⟦(1 : ℤ)⟧' : _ ⟶ _) =
      W.ω₁.map (τ.mapComposableArrowsObjMk₁Iso g).hom ≫
        W.δ'.app ((τ.mapComposableArrows 2).obj (mk₂ f g)) :=
    (congrArg (· ≫ _) key).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans (Category.comp_id _)))))
  exact key'.trans (congrArg (_ ≫ ·) h₂)

/-- The objects of the pages of a renumbered spectral object. -/
theorem nonempty_E_precomp_iso (H : C ⥤ A) [H.IsHomological] {i j k l : ι'} (f : i ⟶ j) (g : j ⟶ k)
    (h : k ⟶ l) (n₀ n₁ n₂ : ℤ) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂) :
    letI := Functor.ShiftSequence.tautological H ℤ
    Nonempty (((W.precomp τ).mapHomologicalFunctor H).E f g h n₀ n₁ n₂ hn₁ hn₂ ≅
      (W.mapHomologicalFunctor H).E (τ.map f) (τ.map g) (τ.map h) n₀ n₁ n₂ hn₁ hn₂) := by
  let := Functor.ShiftSequence.tautological H ℤ
  let e (n : ℤ) {i j : ι'} (f : i ⟶ j) :
      (((W.precomp τ).mapHomologicalFunctor H).H n).obj (mk₁ f) ≅
        ((W.mapHomologicalFunctor H).H n).obj (mk₁ (τ.map f)) :=
    H.mapIso ((shiftFunctor C n).mapIso (precompIso W τ f))
  have key {i j k : ι'} (f : i ⟶ j) (g : j ⟶ k) (n n' : ℤ) (hn : n + 1 = n') :
      (e n g).hom ≫ (W.mapHomologicalFunctor H).δ (τ.map f) (τ.map g) n n' hn =
        ((W.precomp τ).mapHomologicalFunctor H).δ f g n n' hn ≫ (e n' f).hom := by
    have h₂ := (shiftFunctorAdd' C 1 n n' (by lia)).inv.naturality (precompIso W τ f).hom
    refine (congrArg ((e n g).hom ≫ ·) (mapHomologicalFunctor_δ_eq W H _ _ n n' hn)).trans (Eq.trans
      ((H.map_comp _ _).symm.trans ((congrArg H.map ?_).trans (H.map_comp _ _)))
        (congrArg (· ≫ (e n' f).hom)
          (mapHomologicalFunctor_δ_eq (W.precomp τ) H f g n n' hn)).symm)
    refine (Category.assoc _ _ _).symm.trans (((congrArg (· ≫ _) (((shiftFunctor C n).map_comp _
      _).symm.trans ((congrArg (·⟦n⟧') (precomp_δ W τ f g).symm).trans
        ((shiftFunctor C n).map_comp _ _)))).trans (Category.assoc _ _ _)).trans
          ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm))
  exact ⟨ShortComplex.homologyMapIso (ShortComplex.isoMk (e n₀ h) (e n₁ g) (e n₂ f)
    (key g h n₀ n₁ hn₁) (key f g n₁ n₂ hn₂))⟩

end Precomp

/-- The filtration whose step `i` is the step `i + d` of `W`. -/
def renumber (W : Triangulated.SpectralObject C EInt) (d : ℤ) : Triangulated.SpectralObject C EInt :=
  W.precomp (addIndex d).monotone.functor

variable (W : Triangulated.SpectralObject C EInt) (d : ℤ)

/-- The quotients of the steps of a renumbered filtration. -/
def quotientRenumberIso {i j : EInt} (h : i ≤ j) :
    (renumber W d).quotient h ≅ W.quotient ((addIndex d).monotone h) :=
  precompIso W (addIndex d).monotone.functor (homOfLE h)

/-- The graded pieces of a renumbered filtration. -/
def gradedRenumberIso (i : ℤ) : (renumber W d).graded i ≅ W.graded (i + d) :=
  quotientRenumberIso W d _ ≪≫ eqToIso (by
    have h : addIndex d ((i - 1 : ℤ) : EInt) = ((i + d - 1 : ℤ) : EInt) :=
      congrArg WithBotTop.coe (by lia)
    unfold Triangulated.SpectralObject.graded
    congr 1)

/-- A renumbered finite filtration is finite. -/
theorem finite_renumber {W : Triangulated.SpectralObject C EInt}
    (hW : ∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
      ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤))) :
    ∃ a b : ℤ, (∀ i ≤ a, IsZero ((renumber W d).quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
      ∀ i ≥ b, IsZero ((renumber W d).quotient (le_top : (i : EInt) ≤ ⊤)) := by
  obtain ⟨a, b, ha, hb⟩ := hW
  exact ⟨a - d, b - d, fun i hi ↦ (ha (i + d) (by lia)).of_iso (quotientRenumberIso W d _),
    fun i hi ↦ (hb (i + d) (by lia)).of_iso (quotientRenumberIso W d _)⟩

/-- **Renumbering the steps of a filtration shifts the gradings of the pages** of its spectral
sequence. -/
theorem nonempty_page_renumber_iso (H : C ⥤ A) [H.IsHomological]
    {W : Triangulated.SpectralObject C EInt}
    (hW : ∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
      ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤)))
    (hW' : ∃ a b : ℤ, (∀ i ≤ a, IsZero ((renumber W d).quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
      ∀ i ≥ b, IsZero ((renumber W d).quotient (le_top : (i : EInt) ≤ ⊤)))
    {r p q p' q' : ℤ} (hr : 1 ≤ r) (hp : p' = p - d) (hq : q' = q + d) :
    Nonempty (((filtrationSpectralSequence (renumber W d) hW' H).1.page r).X (p, q) ≅
      ((filtrationSpectralSequence W hW H).1.page r).X (p', q')) := by
  subst hp hq
  let := Functor.ShiftSequence.tautological H ℤ
  obtain ⟨e⟩ := nonempty_E_precomp_iso W (addIndex d).monotone.functor H
    (homOfLE (Abelian.SpectralObject.coreE₁.le₀₁ r (p, q)))
    (homOfLE (Abelian.SpectralObject.coreE₁.le₁₂ (p, q)))
    (homOfLE (Abelian.SpectralObject.coreE₁.le₂₃ r (p, q))) (p + q - 1) (p + q) (p + q + 1)
    (by lia) rfl
  exact ⟨Abelian.SpectralObject.spectralSequencePageXIso _ Abelian.SpectralObject.coreE₁ r hr (p, q)
    _ _ _ _ rfl rfl rfl rfl (p + q - 1) (p + q) (p + q + 1) rfl ≪≫ e ≪≫
      (Abelian.SpectralObject.spectralSequencePageXIso _ Abelian.SpectralObject.coreE₁ r hr
        (p - d, q + d) _ _ _ _ (congrArg WithBotTop.coe (by dsimp; lia))
          (congrArg WithBotTop.coe (by dsimp; lia)) (congrArg WithBotTop.coe (by dsimp; lia))
            (congrArg WithBotTop.coe (by dsimp; lia)) (p + q - 1) (p + q) (p + q + 1)
              (by simp [Abelian.SpectralObject.coreE₁])).symm⟩

end WebsterWilliamson.SpectralObject
