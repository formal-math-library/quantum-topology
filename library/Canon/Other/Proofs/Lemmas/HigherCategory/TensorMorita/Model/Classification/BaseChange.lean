import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DiscreteFibration

/-!
# Base change of discrete fibrations

Discrete fibrations are stable under base change, their sources are discretely fibrant over such
targets, and the fibre product of Segal spaces along one is a Segal space.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

universe u

namespace Canon.SimplicialSpace

variable {P X₁ X₂ X₀ : SimplicialSpace.{u}} {p₁ : P ⟶ X₁} {p₂ : P ⟶ X₂}
    {q₁ : X₁ ⟶ X₀} {q₂ : X₂ ⟶ X₀}

/-- Maps out of a discrete simplicial space preserve fibre products. -/
theorem isPullback_discretePostcomp (sq : IsPullback p₁ p₂ q₁ q₂) (K : SSet.{u}) :
    IsPullback (discretePostcomp p₁ K) (discretePostcomp p₂ K) (discretePostcomp q₁ K)
      (discretePostcomp q₂ K) := by
  refine IsPullback.of_forall_isPullback_app fun l ↦ ?_
  rw [Types.isPullback_iff]
  refine ⟨ConcreteCategory.hom_ext _ _ fun φ ↦ ?_, fun φ ψ h ↦ sq.hom_ext h.1 h.2,
    fun φ ψ h ↦ ⟨sq.lift φ ψ h, sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩⟩
  exact (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) sq.w).trans (Category.assoc _ _ _).symm)

/-- The relative restriction of a base change is a base change of the relative restriction. -/
theorem exists_isPullback_relativeRestriction (sq : IsPullback p₁ p₂ q₁ q₂) {K L : SSet.{u}}
    (c : K ⟶ L) : ∃ t, IsPullback (discretePostcomp p₁ L) (relativeRestriction p₂ c)
      (relativeRestriction q₁ c) t := by
  refine ⟨pullback.lift (pullback.fst _ _ ≫ discretePostcomp q₂ L)
    (pullback.snd _ _ ≫ discretePostcomp p₁ K) ?_, IsPullback.mk' ?_ ?_ ?_⟩
  · rw [Category.assoc, discretePostcomp_precomp, ← Category.assoc, pullback.condition,
      Category.assoc, Category.assoc, (isPullback_discretePostcomp sq K).w]
  · refine pullback.hom_ext ?_ ?_
    · simp only [relativeRestriction, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      exact (isPullback_discretePostcomp sq L).w
    · simp only [relativeRestriction, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
      exact (discretePostcomp_precomp p₁ c).symm.symm
  · intro T u u' h₁ h₂
    refine (isPullback_discretePostcomp sq L).hom_ext h₁ ?_
    simpa [relativeRestriction] using h₂ =≫ pullback.fst _ _
  · intro T u v h
    have h₁ := h =≫ pullback.fst _ _
    have h₂ := h =≫ pullback.snd _ _
    simp only [relativeRestriction, Category.assoc, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
    refine ⟨(isPullback_discretePostcomp sq L).lift u (v ≫ pullback.fst _ _)
      (by simpa using h₁), IsPullback.lift_fst _ _ _ _, pullback.hom_ext ?_ ?_⟩
    · simp [relativeRestriction]
    · refine (isPullback_discretePostcomp sq K).hom_ext ?_ ?_
      · simp only [relativeRestriction, Category.assoc, pullback.lift_snd_assoc]
        rw [← discretePostcomp_precomp, IsPullback.lift_fst_assoc]
        exact h₂
      · simp only [relativeRestriction, Category.assoc, pullback.lift_snd_assoc]
        rw [← discretePostcomp_precomp, IsPullback.lift_snd_assoc, Category.assoc,
          pullback.condition]

variable {X Y : SimplicialSpace.{u}} {F : X ⟶ Y}

/-- The source of a discrete fibration onto a discretely fibrant simplicial space is discretely
fibrant. -/
theorem IsDiscreteFibration.isDiscretelyFibrant (hF : IsDiscreteFibration F)
    (hY : Y.IsDiscretelyFibrant) : X.IsDiscretelyFibrant := fun K L c hc ↦ by
  have := hF c hc
  have := hY c hc
  have := fibration_pullback_snd (mapSpace.precomp (discreteSpaceMap c) Y) (discretePostcomp F K)
  rw [show mapSpace.precomp (discreteSpaceMap c) X = relativeRestriction F c ≫ pullback.snd _ _
    from (pullback.lift_snd _ _ _).symm]
  infer_instance

/-- Discrete fibrations are stable under base change. -/
theorem IsDiscreteFibration.of_isPullback (sq : IsPullback p₁ p₂ q₁ q₂)
    (hq : IsDiscreteFibration q₁) : IsDiscreteFibration p₂ := fun K L c hc ↦ by
  obtain ⟨t, ht⟩ := exists_isPullback_relativeRestriction sq c
  have := hq c hc
  rw [fibration_iff]
  exact MorphismProperty.of_isPullback ht ((fibration_iff _).1 inferInstance)

/-- The fibre product of discretely fibrant Segal spaces along a discrete fibration is a Segal
space. -/
theorem IsSegalSpace.of_isPullback (sq : IsPullback p₁ p₂ q₁ q₂) (hq : IsDiscreteFibration q₁)
    (h₁ : X₁.IsDiscretelyFibrant) (h₂ : X₂.IsDiscretelyFibrant) (h₀ : X₀.IsDiscretelyFibrant)
    (s₁ : X₁.IsSegalSpace) (s₂ : X₂.IsSegalSpace) (s₀ : X₀.IsSegalSpace) : P.IsSegalSpace := by
  have hP := (hq.of_isPullback sq).isDiscretelyFibrant h₂
  have hK : ∀ a, SSet.KanComplex (P.obj a) := fun a ↦ by
    have := hP.kanComplex_mapSpace (SSet.stdSimplex.{u}.obj a.unop)
    exact isFibrant_of_fibration (evalStd a.unop P).inv
  refine ⟨hK, fun m l ↦ (hP.isHomotopyPullback_iff hK m l).2 ?_⟩
  obtain ⟨e⟩ := nonempty_arrowIso_spineMap P m l
  refine (MorphismProperty.rlp _).arrow_mk_iso_iff e |>.1 ?_
  obtain ⟨t, ht⟩ := exists_isPullback_relativeRestriction sq
    (pairShape (frontIncl m l) (backIncl m l)).ι
  have hs := innerAnodyne_spine m l
  rw [show mapSpace.precomp (discreteSpaceMap (pairShape (frontIncl m l) (backIncl m l)).ι) P =
    relativeRestriction p₂ _ ≫ pullback.snd _ _ from (pullback.lift_snd _ _ _).symm]
  exact MorphismProperty.comp_mem _ _ _
    (MorphismProperty.of_isPullback ht (rlp_relativeRestriction hq h₁ h₀ _
      (restrictionEquivalences_of_innerAnodyne h₁ s₁ hs)
      (restrictionEquivalences_of_innerAnodyne h₀ s₀ hs)))
    (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _)
      (restrictionEquivalences_of_innerAnodyne h₂ s₂ hs))

end Canon.SimplicialSpace
