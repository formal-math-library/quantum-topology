import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.Invariance

/-!
# Lifting paths of maps into Kan complexes

Consecutive homotopies into a Kan complex are two sides of a triangle, projections from products
with Kan complexes are Kan fibrations, and families of paths lift along suitable maps with
prescribed ends.

## Main results

* `Canon.exists_triangle`
* `Canon.fibration_fst_of_kanComplex`, `Canon.fibration_snd_of_kanComplex`
* `Canon.exists_path_lift`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HomotopicalAlgebra Limits
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

namespace Canon

variable {A B E P Z : SSet.{u}}

/-- Two consecutive homotopies into a Kan complex are two sides of a triangle. -/
theorem exists_triangle [SSet.KanComplex B] (h h' : Z ⊗ Δ[1] ⟶ B)
    (w : SSet.ι₁ ≫ h = SSet.ι₀ ≫ h') :
    ∃ T : Z ⊗ Δ[2] ⟶ B, Z ◁ SSet.stdSimplex.δ (2 : Fin 3) ≫ T = h ∧
      Z ◁ SSet.stdSimplex.δ (0 : Fin 3) ≫ T = h' := by
  let f : ∀ (j : Fin 3) (_ : j ≠ 1), (Δ[1] : SSet.{u}) ⟶ (ihom Z).obj B :=
    fun j _ ↦ if j = 0 then curry h' else curry h
  obtain ⟨φ, hφ⟩ := SSet.horn.IsCompatible.exists_lift_of_kanComplex (n := 1) (i := 1) (f := f)
    (fun j k hj hk hjk ↦ by
      obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 2 := by fin_cases j <;> fin_cases k <;> simp_all
      show SSet.stdSimplex.δ (1 : Fin 2) ≫ curry h' = SSet.stdSimplex.δ (0 : Fin 2) ≫ curry h
      rw [δ_one_curry, δ_zero_curry, w])
  refine ⟨uncurry φ, ?_, ?_⟩
  · rw [← uncurry_natural_left]
    exact (congrArg uncurry (hφ 2 (by decide))).trans (uncurry_curry h)
  · rw [← uncurry_natural_left]
    exact (congrArg uncurry (hφ 0 (by decide))).trans (uncurry_curry h')

/-- The first projection of a product with a Kan complex is a Kan fibration. -/
theorem fibration_fst_of_kanComplex (A B : SSet.{u}) [SSet.KanComplex B] : Fibration (fst A B) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro K L j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨m, ⟨i⟩⟩ := hj
  refine ⟨fun {u v} w ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_horn_extension i (u ≫ snd A B)
  refine CommSq.HasLift.mk' ⟨CartesianMonoidalCategory.lift v b,
    CartesianMonoidalCategory.hom_ext _ _ (by simpa using w.w.symm) (by simpa using hb),
    CartesianMonoidalCategory.lift_fst _ _⟩

/-- The second projection of a product with a Kan complex is a Kan fibration. -/
theorem fibration_snd_of_kanComplex (A B : SSet.{u}) [SSet.KanComplex A] : Fibration (snd A B) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro K L j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨m, ⟨i⟩⟩ := hj
  refine ⟨fun {u v} w ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_horn_extension i (u ≫ fst A B)
  refine CommSq.HasLift.mk' ⟨CartesianMonoidalCategory.lift a v,
    CartesianMonoidalCategory.hom_ext _ _ (by simpa using ha) (by simpa using w.w.symm),
    CartesianMonoidalCategory.lift_snd _ _⟩

/-- A family of paths in the source of a map lifting against the union of a sub-family with the
ends, such as a trivial fibration, or a fibration over an anodyne extension, extends with
prescribed ends and prescribed image. -/
theorem exists_path_lift {p : E ⟶ P} (i : A ⟶ B) [Mono i]
    (hp : HasLiftingProperty
      ((SSet.Subcomplex.range i).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι p)
    (H : A ⊗ Δ[1] ⟶ E) (e₀ e₁ : B ⟶ E) (τ : B ⊗ Δ[1] ⟶ P)
    (hH₀ : SSet.ι₀ ≫ H = i ≫ e₀) (hH₁ : SSet.ι₁ ≫ H = i ≫ e₁) (hH : H ≫ p = i ▷ _ ≫ τ)
    (he₀ : e₀ ≫ p = SSet.ι₀ ≫ τ) (he₁ : e₁ ≫ p = SSet.ι₁ ≫ τ) :
    ∃ G : B ⊗ Δ[1] ⟶ E, i ▷ _ ≫ G = H ∧ SSet.ι₀ ≫ G = e₀ ∧ SSet.ι₁ ≫ G = e₁ ∧ G ≫ p = τ := by
  let S := SSet.Subcomplex.range i
  let T : (Δ[1] : SSet.{u}).Subcomplex := ∂Δ[1]
  let r : A ≅ (S : SSet) := asIso (SSet.Subcomplex.toRange i)
  have hr : r.inv ≫ i = S.ι := by
    rw [Iso.inv_comp_eq]
    rfl
  obtain ⟨φ, hφ⟩ := BoundaryColimit.exists_desc_one ![homVertexEquiv e₁, homVertexEquiv e₀]
  have hj : ∀ j, B ◁ SSet.boundary.ι j ≫ uncurry φ = fst B Δ[0] ≫ ![e₁, e₀] j := fun j ↦ by
    rw [← uncurry_natural_left, hφ]
    fin_cases j <;> exact uncurry_curry _
  have compat : S.ι ▷ (T : SSet) ≫ uncurry φ = (S : SSet) ◁ T.ι ≫ r.inv ▷ _ ≫ H := by
    refine curry_injective (SSet.boundary.hom_ext fun j ↦ uncurry_injective ?_)
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
      whisker_exchange_assoc, hj, ← whiskerLeft_comp_assoc, SSet.boundary.ι_ι,
      whisker_exchange_assoc, CartesianMonoidalCategory.whiskerRight_fst_assoc, ← hr]
    revert j
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · refine (congrArg (fst (S : SSet) Δ[0] ≫ ·) (Category.assoc r.inv i e₁)).trans ?_
      rw [← hH₁, ← CartesianMonoidalCategory.whiskerRight_fst_assoc]
      exact congrArg (r.inv ▷ Δ[0] ≫ ·) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ H) (fst_comp_ι A).2))
    · refine (congrArg (fst (S : SSet) Δ[0] ≫ ·) (Category.assoc r.inv i e₀)).trans ?_
      rw [← hH₀, ← CartesianMonoidalCategory.whiskerRight_fst_assoc]
      exact congrArg (r.inv ▷ Δ[0] ≫ ·) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ H) (fst_comp_ι A).1))
  let u := (SSet.Subcomplex.unionProd.isPushout S T).desc (uncurry φ) (r.inv ▷ _ ≫ H) compat
  have e₁' : SSet.Subcomplex.unionProd.ι₁ S T ≫ u = uncurry φ := IsPushout.inl_desc _ _ _ _
  have e₂' : SSet.Subcomplex.unionProd.ι₂ S T ≫ u = r.inv ▷ _ ≫ H := IsPushout.inr_desc _ _ _ _
  have : HasLiftingProperty (S.unionProd T).ι p := hp
  have sq : CommSq u (S.unionProd T).ι p τ := by
    refine ⟨(SSet.Subcomplex.unionProd.isPushout S T).hom_ext ?_ ?_⟩
    · rw [reassoc_of% e₁', SSet.Subcomplex.unionProd.ι₁_ι_assoc]
      refine curry_injective (SSet.boundary.hom_ext fun j ↦ uncurry_injective ?_)
      rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
        reassoc_of% hj, ← whiskerLeft_comp_assoc, SSet.boundary.ι_ι]
      revert j
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · exact (congrArg (fst B Δ[0] ≫ ·) he₁).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ τ) (fst_comp_ι B).2))
      · exact (congrArg (fst B Δ[0] ≫ ·) he₀).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ τ) (fst_comp_ι B).1))
    · rw [reassoc_of% e₂', SSet.Subcomplex.unionProd.ι₂_ι_assoc, hH, ← comp_whiskerRight_assoc, hr]
  have g₁ : B ◁ T.ι ≫ sq.lift = uncurry φ := by
    rw [← SSet.Subcomplex.unionProd.ι₁_ι S T, Category.assoc, sq.fac_left, e₁']
  have g₂ : S.ι ▷ _ ≫ sq.lift = r.inv ▷ _ ≫ H := by
    rw [← SSet.Subcomplex.unionProd.ι₂_ι S T, Category.assoc, sq.fac_left, e₂']
  have hi : i = r.hom ≫ S.ι := rfl
  refine ⟨sq.lift, ?_, ?_, ?_, sq.fac_right⟩
  · rw [hi, comp_whiskerRight_assoc, g₂, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
      id_whiskerRight, Category.id_comp]
  · refine homVertexEquiv.injective ?_
    show (curry (fst B Δ[0] ≫ _) : (Δ[0] : SSet.{u}) ⟶ (ihom B).obj E) = curry (fst B Δ[0] ≫ _)
    refine congrArg curry ?_
    rw [← Category.assoc, (fst_comp_ι B).1, ← SSet.boundary.ι_ι 1, whiskerLeft_comp_assoc, g₁, hj]
    rfl
  · refine homVertexEquiv.injective ?_
    show (curry (fst B Δ[0] ≫ _) : (Δ[0] : SSet.{u}) ⟶ (ihom B).obj E) = curry (fst B Δ[0] ≫ _)
    refine congrArg curry ?_
    rw [← Category.assoc, (fst_comp_ι B).2, ← SSet.boundary.ι_ι 0, whiskerLeft_comp_assoc, g₁, hj]
    rfl

end Canon
