import Canon.Lemmas.MainEquivalence.Families.KeptComponents

/-!
# Points over kept colours

If all points over the operations of kept colours come from the points of these colours, then points
over the operations between some operators give points over the operations of their kept colours.

## Main results

* `SatakeTheory.MainEquivalence.existsUnique_keptPoints`: these points.
* `SatakeTheory.MainEquivalence.IsKeptPoints.square`: they are natural.
-/

universe w

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {O O' D D' : Type w} [Category.{0} O] [Category.{0} O'] [Category.{0} D] [Category.{0} D']
  {C : O ⥤ O'} {π : O ⥤ FinPtd.{w}} {π' : O' ⥤ FinPtd.{w}} {κ : PositionEmbedding C π π'}
  {Ψ : D ⥤ O} {W W' Z Z' : SSet.{w}} {ω : W ⟶ nerve (Operation π)}
  {ω' : W' ⟶ nerve (Operation π')} {α : pullback (nerveMap (KeptOperation.toKept κ)) ω' ⟶ W}
  (hα : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole κ))

/-- The points of kept colours as points over their operations. -/
abbrev toKeptPoints : pullback (nerveMap (KeptOperation.toKept κ)) ω' ⟶
    pullback (nerveMap (KeptOperation.toWhole κ)) ω :=
  pullback.lift (pullback.fst _ _) α hα.symm

/-- All points over the operations of kept colours are points of these colours if this is so in each
dimension. -/
theorem isIso_toKeptPoints [Mono α]
    (hfull : ∀ (d : SimplexCategoryᵒᵖ) (w : W.obj d)
      (τ : ComposableArrows (KeptOperation κ) d.unop.len),
      ω.app d w = τ ⋙ KeptOperation.toWhole κ → ∃ a, α.app d a = w)
    (hinj : ∀ {n : ℕ} {τ τ' : ComposableArrows (KeptOperation κ) n},
      τ ⋙ KeptOperation.toWhole κ = τ' ⋙ KeptOperation.toWhole κ → τ = τ') :
    IsIso (toKeptPoints hα) := by
  have : Mono (toKeptPoints hα) := mono_of_mono_fac (pullback.lift_snd _ _ hα.symm)
  have h₁ := fun d z => ConcreteCategory.congr_hom (NatTrans.congr_app (show toKeptPoints hα ≫
    pullback.fst _ _ = pullback.fst _ _ from pullback.lift_fst _ _ _) d) z
  have h₂ := fun d z => ConcreteCategory.congr_hom (NatTrans.congr_app (show toKeptPoints hα ≫
    pullback.snd _ _ = α from pullback.lift_snd _ _ _) d) z
  have hd (d : SimplexCategoryᵒᵖ) : IsIso ((toKeptPoints hα).app d) := (isIso_iff_bijective _).2
    ⟨(mono_iff_injective ((toKeptPoints hα).app d)).1 inferInstance, fun z => by
      have hz := ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := nerveMap (KeptOperation.toWhole κ)) (g := ω)) d) z
      obtain ⟨a, ha⟩ := hfull d _ ((pullback.fst (nerveMap (KeptOperation.toWhole κ)) ω).app d z)
        hz.symm
      refine ⟨a, app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ((h₂ d a).trans ha)⟩
      refine (h₁ d a).trans (hinj ?_)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hα d) a).symm.trans
        ((congrArg (ω.app d) ha).trans hz.symm)⟩
  exact NatIso.isIso_of_isIso_app _

variable [IsIso (toKeptPoints hα)] {a : nerve (Operation (Ψ ⋙ π)) ⊗ Z ⟶ W}
  (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along Ψ π))

include hα hω in
/-- **Points over kept colours.** -/
theorem existsUnique_keptPoints : ∃! a' : nerve (Operation ((Ψ ⋙ C) ⋙ π')) ⊗ Z ⟶ W',
    ∃ h : a' ≫ ω' = fst _ _ ≫ nerveMap (Operation.along (Ψ ⋙ C) π'),
      IsKeptPoints (κ := κ) (α := α) (a := a) h := by
  let q : nerve (Operation ((Ψ ⋙ C) ⋙ π')) ⊗ Z ⟶ pullback (nerveMap (KeptOperation.toWhole κ)) ω :=
    pullback.lift (fst _ _ ≫ nerveMap (keptOperation κ Ψ ⋙ comapOperation κ Ψ))
      (nerveMap (keptOperation κ Ψ ⋙ KeptOperation.toWhole (κ.comap Ψ)) ▷ Z ≫ a) (by
        rw [Category.assoc, Category.assoc, hω, whiskerRight_fst_assoc]
        rfl)
  have e₁ : inv (toKeptPoints hα) ≫ pullback.fst _ _ = pullback.fst _ _ :=
    (IsIso.inv_comp_eq _).2 (pullback.lift_fst _ _ _).symm
  have e₂ : inv (toKeptPoints hα) ≫ α = pullback.snd _ _ :=
    (IsIso.inv_comp_eq _).2 (pullback.lift_snd _ _ hα.symm).symm
  have h₁ : (q ≫ inv (toKeptPoints hα)) ≫ pullback.fst _ _ =
      fst _ _ ≫ nerveMap (keptOperation κ Ψ ⋙ comapOperation κ Ψ) := by
    rw [Category.assoc, e₁, pullback.lift_fst]
  refine ⟨(q ≫ inv (toKeptPoints hα)) ≫ pullback.snd _ _, ⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc, h₁]
    exact congrArg (fst _ _ ≫ nerveMap ·) (keptOperation_toKept κ Ψ)
  · refine Eq.trans (b := (q ≫ inv (toKeptPoints hα)) ≫ α) (congrArg (· ≫ α) (pullback.hom_ext
      ((pullback.lift_fst _ _ _).trans h₁.symm) (pullback.lift_snd _ _ _))) ?_
    rw [Category.assoc, e₂, pullback.lift_snd]
  · rintro a' ⟨h, h'⟩
    have h₂ : pullback.lift (fst _ _ ≫ nerveMap (keptOperation κ Ψ ⋙ comapOperation κ Ψ)) a' (by
        rw [h, Category.assoc]
        exact congrArg (fst _ _ ≫ nerveMap ·) (keptOperation_toKept κ Ψ)) ≫ toKeptPoints hα = q :=
      pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, pullback.lift_fst,
        pullback.lift_fst]) (by rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]; exact h')
    rw [← h₂, Category.assoc _ (toKeptPoints hα), IsIso.hom_inv_id, Category.comp_id,
      pullback.lift_snd]

variable {T : D' ⥤ D} {a₁ : nerve (Operation ((T ⋙ Ψ) ⋙ π)) ⊗ Z' ⟶ W} {g : Z ⟶ Z'}
  {a' : nerve (Operation ((Ψ ⋙ C) ⋙ π')) ⊗ Z ⟶ W'}
  {hω' : a' ≫ ω' = fst _ _ ≫ nerveMap (Operation.along (Ψ ⋙ C) π')}
  {a₁' : nerve (Operation ((T ⋙ Ψ ⋙ C) ⋙ π')) ⊗ Z' ⟶ W'}
  {hω₁' : a₁' ≫ ω' = fst _ _ ≫ nerveMap (Operation.along (T ⋙ Ψ ⋙ C) π')}

include hα hω in
/-- **They are natural** in the operators and in the space. -/
theorem IsKeptPoints.square (h' : IsKeptPoints (κ := κ) (α := α) (a := a) hω')
    (h₁' : IsKeptPoints (κ := κ) (Ψ := T ⋙ Ψ) (α := α) (a := a₁) hω₁')
    (h : nerveMap (Operation.along T (Ψ ⋙ π)) ▷ Z ≫ a = _ ◁ g ≫ a₁) :
    nerveMap (Operation.along T ((Ψ ⋙ C) ⋙ π')) ▷ Z ≫ a' = _ ◁ g ≫ a₁' := by
  have h₂ : (nerveMap (Operation.along T (Ψ ⋙ π)) ▷ Z ≫ a) ≫ ω =
      fst _ _ ≫ nerveMap (Operation.along (T ⋙ Ψ) π) := by
    rw [Category.assoc, hω, whiskerRight_fst_assoc]
    rfl
  let A := Operation.along T ((Ψ ⋙ C) ⋙ π')
  refine (existsUnique_keptPoints (Ψ := T ⋙ Ψ) hα h₂).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rw [Category.assoc, hω', whiskerRight_fst_assoc]
    rfl
  · refine Eq.trans ?_ (congrArg (nerveMap A ▷ Z ≫ ·) h')
    refine Eq.trans (congrArg (· ≫ α) (pullback.hom_ext ?_ ?_)) (Category.assoc _ _ _)
    · refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm)
      rw [whiskerRight_fst_assoc]
      rfl
    · exact (pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm
  · rw [Category.assoc, hω₁', whiskerLeft_fst_assoc]
    rfl
  · refine Eq.trans ?_ ((congrArg (_ ◁ g ≫ ·) h₁').trans ?_)
    · refine Eq.trans (congrArg (· ≫ α) (pullback.hom_ext ?_ ?_)) (Category.assoc _ _ _)
      · refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm)
        rw [whiskerLeft_fst_assoc]
      · exact (pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm
    · rw [whisker_exchange_assoc, ← h]

end SatakeTheory.MainEquivalence

end
