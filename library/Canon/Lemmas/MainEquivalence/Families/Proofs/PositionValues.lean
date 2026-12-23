import Canon.Lemmas.MainEquivalence.Families.Proofs.IdentityReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadPositions

/-!
# The values of readings at one position

Some positions of the objects of a family are read at the points of a prestack.  The reading at one
position is the sheaf there, on this prestack.

## Main results

* `SatakeTheory.MainEquivalence.exists_readPositions_obj_eq`
-/

universe w u

open CategoryTheory InfinityCat DerivedGeometry SSet Limits LanglandsSpectral LanglandsTheory
  MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SatakeTheory.CoarseFunctor
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Points

variable {O D : Type w} [Category.{0} O] [Category.{0} D] {π : O ⥤ FinPtd.{w}} {κ : D ⥤ O}
  {Φ : D ⥤ FinPtd.{w}} (ι : PositionEmbedding Φ (κ ⋙ π) (𝟭 FinPtd.{w})) {W Z : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {a : nerve (KeptOperation ι) ⊗ Z ⟶ W}
  (hω : a ≫ ω = fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along κ π))

/-- **The points at a position that is read.** -/
theorem constantPartPoint_partialPoints {d : D} (i : Fin (Φ.obj d).card) :
    (constantPartPoint Z (σ := ComposableArrows.mk₀ d ⋙ Φ) ⟨0, 0, 0, le_rfl, le_rfl, i⟩ ≫
        toPoints _ _ _ ≫ partPoints.span ι (partialPoints ι a) (partialPoints_operation ι a hω)
          (ComposableArrows.mk₀ d)) ≫ pullback.snd _ _ =
      lift (SSet.const (nerveEquiv.symm ⟨d, d, 𝟙 d, i⟩)) (𝟙 Z) ≫ a := by
  have e := partPoints.span_snd ι (partialPoints ι a) (partialPoints_operation ι a hω)
    (ComposableArrows.mk₀ d)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) e))).trans ?_)
  let v := constantPartPoint Z (σ := ComposableArrows.mk₀ d ⋙ Φ) ⟨0, 0, 0, le_rfl, le_rfl, i⟩ ≫
    toPoints _ _ _ ≫ partPoints.toKept ι (ComposableArrows.mk₀ d)
  have h₁ : v ≫ pullback.snd _ _ ≫ snd _ _ = 𝟙 Z := by
    simp only [v, Category.assoc]
    rw [partPoints.toKept, pullback.lift_snd_assoc, reassoc_of% toPoints_snd]
    exact constantPartPoint_snd _ _
  have h₂ : v ≫ pullback.fst _ _ = SSet.const (nerveEquiv.symm ⟨d, d, 𝟙 d, i⟩) := by
    simp only [v, Category.assoc]
    rw [partPoints.toKept, pullback.lift_fst, toPoints, pullback.lift_fst_assoc, ← Category.assoc]
    exact (congrArg (· ≫ _) (SSet.comp_const _ _)).trans ((SSet.const_comp _ _).trans
      (congrArg SSet.const (ComposableArrows.ext₀ rfl)))
  rw [← h₁, ← h₂, ← comp_lift, Category.assoc]
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

end Points

variable {k : Type u} [Field k] [CharZero k] {O D : Type (u + 1)} [Category.{0} O] [Category.{0} D]
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}
  {𝒳 : SSet.{u + 1}} {q : 𝒳 ⟶ nerve O} {j : 𝒳 ⟶ correspondenceFamily ω β (moduleFamilyProj k)}
  (hj : j ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = q) {Y : Prestack k} {κ : D ⥤ O}
  {Φ : D ⥤ FinPtd.{u + 1}} (ι : PositionEmbedding Φ (κ ⋙ π) (𝟭 FinPtd.{u + 1}))
  {a : nerve (KeptOperation ι) ⊗ (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ W}
  (hω : a ≫ ω = fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along κ π))
  (hβ : a ≫ β = snd _ _ ≫ Prestack.dgPoints.algebra Y) (hq : IsCoCartesianFibration q)

/-- **The reading of an object at one position** is its value there. -/
theorem exists_readPositions_obj_eq {d : D} (hd : Φ.obj d = FinPtd.of 1) (i : Fin (Φ.obj d).card)
    {x : 𝒳 _⦋0⦌} (h : (indexFunctor q).obj (HomotopyCategory.mk x) = κ.obj d) :
    ∃ c : (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ partPoints ω (j.app _ x).1,
      c ≫ pullback.snd _ _ = lift (SSet.const (nerveEquiv.symm ⟨d, d, 𝟙 d, i⟩)) (𝟙 _) ≫ a ∧
        ∀ {N : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
          (_ : Prestack.sectionMap _ N = c ≫ (j.app _ x).2.1),
          (readPositions hj ι hω hβ hq).obj ⟨d, HomotopyCategory.mk x, h⟩ =
            ((valueColours Y).obj ((toSheafColours Y).obj (hoObj N))).1 := by
  have := quasicategory_dgAlgebra k
  obtain ⟨z, hz, h₁, h₂⟩ := exists_baseChangeHo_eq κ hq h
  let o := overOperators hj κ
  have hc := (pullback.condition (f := nerveMap κ) (g := q)).trans
    ((congrArg (_ ≫ ·) hj.symm).trans (Category.assoc _ _ _).symm)
  have h₁' : (pullback.fst (nerveMap κ) (correspondenceFamily.proj ω β (moduleFamilyProj k))).app _
      (o.app _ z) = ComposableArrows.mk₀ d :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ hc) (op ⦋0⦌)) z).trans h₁
  have h₂' : (pullback.snd (nerveMap κ) (correspondenceFamily.proj ω β (moduleFamilyProj k))).app _
      (o.app _ z) = j.app _ x :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ hc) (op ⦋0⦌)) z).trans
      (congrArg (j.app (op ⦋0⦌)) h₂)
  have hσ : ComposableArrows.mk₀ d ⋙ κ = (j.app _ x).1 := by
    have e := CorrespondenceSimplex.fst_comp (moduleFamilyProj k) (o.app _ z)
    rw [h₁', h₂'] at e
    exact e
  let S := CorrespondenceSimplex.span ι (moduleFamilyProj k) (partialPoints ι a)
    (partialPoints_operation ι a hω) (partialPoints_base ι a hβ) (ComposableArrows.mk₀ d)
      (j.app _ x) hσ
  have e : (partialReading ι (moduleFamilyProj k) a hω hβ).app _ (o.app _ z) = S :=
    CorrespondenceSimplex.span_congr ι (moduleFamilyProj k) (partialPoints ι a)
      (partialPoints_operation ι a hω) (partialPoints_base ι a hβ) h₁' h₂'
        (CorrespondenceSimplex.fst_comp _ _) hσ
  have key {τ : ComposableArrows O 0} (h : ComposableArrows.mk₀ d ⋙ κ = τ) :
      eqToHom (congrArg (partPoints ω) h) ≫ pullback.snd _ _ = pullback.snd _ _ := by
    subst h
    exact Category.id_comp _
  refine ⟨constantPartPoint _ (σ := ComposableArrows.mk₀ d ⋙ Φ) ⟨0, 0, 0, le_rfl, le_rfl, i⟩ ≫
    toPoints _ _ _ ≫ partPoints.span ι (partialPoints ι a) (partialPoints_operation ι a hω)
      (ComposableArrows.mk₀ d) ≫ eqToHom (congrArg (partPoints ω) hσ), ?_, fun {N} hN => ?_⟩
  · have e' := constantPartPoint_partialPoints ι hω i
    simp only [Category.assoc] at e' ⊢
    rw [key hσ, e']
  · have e₁ := ofSections_app_eq S.2.2 (ComposableArrows.ext₀ hd) ⟨0, 0, 0, le_rfl, le_rfl, i⟩
      (N := N) ((Prestack.sectionMap_eq _).symm.trans (hN.trans (by
        simp only [Category.assoc]
        rfl)))
    have e₂ := (e.trans e₁.symm).trans (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((exists_constantTuples (isCoCartesianFamily_moduleFamilyProj k).1
        (hasPartitionExtensions_moduleFamilyProj k)).choose_spec.2.2.2 _) (op ⦋0⦌)) _).symm
    exact (congrArg (mapHo (o ≫ partialReading ι (moduleFamilyProj k) a hω hβ)).obj hz).trans
      (congrArg (HomotopyCategory.mk (V := (truncation 2).obj (constantFamily _ _))) e₂)

end SatakeTheory.MainEquivalence
