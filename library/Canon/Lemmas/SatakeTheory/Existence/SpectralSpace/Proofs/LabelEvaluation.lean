import Canon.Lemmas.LanglandsStatement.RankOne.PoincareHomotopy
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.LabelTransport
import Canon.Lemmas.SatakeTheory.Existence.Strata.LabelledSpace
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafClass

/-!
# Evaluation at a label

The points over an operation of the spaces of tuples with a point of `W` for each class of labels
have a point of `W` at each label of the output.  Along a map of operations, transport of points
keeps the point of `W` at a label up to homotopy, so classes of sheaves on `W` pull back equally.

## Main definitions and results

* `SatakeTheory.IsLabelAt`: the label with a given number, of the points over an operation.
* `SatakeTheory.labelEval`: the points of `W` at a label.
* `SatakeTheory.classAtLabel`: the class of a sheaf on `W`, pulled back along the points at a label.
* `SatakeTheory.pullbackClass_classAtLabel`: these classes along transport of points.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral ClassicalLanglands
  CartesianMonoidalCategory SSet

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

section Points

variable {T T' : SSet.{u + 1}}

/-- The point of `W` at a label of a tuple with a point for each class. -/
def labelPoint (t : T ⟶ (spectralSpace X W).left) (c : T ⟶ (labelsOver X).left)
    (h : t ≫ (spectralSpace X W).hom = c ≫ (labelsOver X).hom) : T ⟶ W.points :=
  pullback.lift t c h ≫ labelledSpace.classValue X W

/-- The point is over the algebra. -/
theorem labelPoint_proj (t : T ⟶ (spectralSpace X W).left) (c : T ⟶ (labelsOver X).left)
    (h : t ≫ (spectralSpace X W).hom = c ≫ (labelsOver X).hom) :
    labelPoint t c h ≫ W.proj = t ≫ spectralSpace.toAlgebras X W := by
  have e : labelledSpace.toAlgebras X W = pullback.fst _ _ ≫ spectralSpace.toAlgebras X W := by
    refine Eq.symm ((pullback.condition_assoc _).trans (congrArg (pullback.snd _ _ ≫ ·) ?_))
    exact (congrArg (· ≫ operationTuples.toAlgebras X) (Over.w (labelIncidence X)).symm).trans
      (Category.assoc _ _ _)
  rw [labelPoint, Category.assoc, labelledSpace.classValue_proj, e, pullback.lift_fst_assoc]

/-- Points at labels restrict along maps. -/
theorem comp_labelPoint (g : T' ⟶ T) (t : T ⟶ (spectralSpace X W).left)
    (c : T ⟶ (labelsOver X).left) (h : t ≫ (spectralSpace X W).hom = c ≫ (labelsOver X).hom)
    {t' : T' ⟶ (spectralSpace X W).left} {c' : T' ⟶ (labelsOver X).left} (ht : g ≫ t = t')
    (hc : g ≫ c = c') (h' : t' ≫ (spectralSpace X W).hom = c' ≫ (labelsOver X).hom) :
    g ≫ labelPoint t c h = labelPoint t' c' h' := by
  subst ht hc
  rw [labelPoint, labelPoint, ← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]

end Points

variable {ρ σ : FactorisationOperation.{u + 1}}

/-- The family of the labels with number `j` of the points over an operation. -/
structure IsLabelAt (ρ : FactorisationOperation.{u + 1}) (j : ℕ)
    (c : operationPoints (spectralSpace.toOperation X W) ρ ⟶ (labelsOver X).left) : Prop where
  hom_eq : pullback.snd _ _ ≫ (spectralSpace X W).hom = c ≫ (labelsOver X).hom
  labelNumber_eq (x : (operationPoints (spectralSpace.toOperation X W) ρ) _⦋0⦌) :
    labelNumber (c.app _ x) = j

/-- The labels of the points over an operation with Hecke output. -/
theorem exists_isLabelAt (hρ : (FactorisationOperation.colour ρ).isHecke = true)
    (j : FactorisationOperation.Label ρ) :
    ∃ c : operationPoints (spectralSpace.toOperation X W) ρ ⟶ (labelsOver X).left,
      IsLabelAt ρ j c := by
  have ht : (pullback.snd _ _ ≫ (spectralSpace X W).hom : operationPoints _ ρ ⟶ _) ≫
      (operationTuples X).hom ≫ fst _ _ = SSet.const (nerveEquiv.symm ρ) :=
    (Category.assoc _ _ _).trans ((pullback.condition (f := (SSet.const (nerveEquiv.symm ρ) :
      Δ[0] ⟶ _)) (g := spectralSpace.toOperation X W)).symm.trans (SSet.comp_const _ _))
  obtain ⟨c, hc, hj⟩ := exists_labels ht hρ j
  exact ⟨c, hc.symm, hj⟩

variable (hV : leftFibrations (lift (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W)))

/-- **The points of `W` at a label** of the points over an operation. -/
def labelEval {j : ℕ} {c : operationPoints (spectralSpace.toOperation X W) ρ ⟶ (labelsOver X).left}
    (hc : IsLabelAt ρ j c) :
    operationPrestack (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W) hV ρ ⟶ W :=
  ObjectProperty.homMk (Over.homMk (labelPoint _ _ hc.hom_eq) (labelPoint_proj _ _ _))

variable [Algebra ℚ k]

/-- **Transport keeps the point at a label**, so classes pull back equally. -/
theorem pullbackClass_labelEval {f : ρ ⟶ σ}
    {h : operationPrestack (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W) hV ρ ⟶
      operationPrestack (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W) hV σ}
    (hh : IsPointTransport hV f h) {j : FactorisationOperation.Label σ}
    {c₀ : operationPoints (spectralSpace.toOperation X W) ρ ⟶ (labelsOver X).left}
    {c₁ : operationPoints (spectralSpace.toOperation X W) σ ⟶ (labelsOver X).left}
    (h₀ : IsLabelAt ρ (FactorisationOperation.labelMap f j) c₀) (h₁ : IsLabelAt σ j c₁)
    (u : SheafClasses W) :
    pullbackClass (labelEval hV h₀) u = pullbackClass h (pullbackClass (labelEval hV h₁) u) := by
  obtain ⟨L, hL, hLa, hL₀, hL₁⟩ := hh
  have e₀ : c₀ ≫ (labelsOver X).hom = ι₀ ≫ L ≫ (spectralSpace X W).hom := by
    rw [← Category.assoc, hL₀, h₀.hom_eq]
  have e₁ : (Hom.points h ≫ c₁) ≫ (labelsOver X).hom = ι₁ ≫ L ≫ (spectralSpace X W).hom := by
    refine (Category.assoc _ _ _).trans ((congrArg (Hom.points h ≫ ·) h₁.hom_eq.symm).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (spectralSpace X W).hom) hL₁.symm).trans (Category.assoc _ _ _))
  obtain ⟨C, hC, hC₀, hC₁⟩ := exists_homotopy_of_labelNumber
    ((Category.assoc _ _ _).trans hL) e₀ e₁ h₀.labelNumber_eq fun x => h₁.labelNumber_eq _
  obtain ⟨M, rfl⟩ := exists_sheafClass_eq u
  rw [pullbackClass_pullbackClass, pullbackClass_sheafClass, pullbackClass_sheafClass]
  refine sheafClass_eq_iff.2 (nonempty_iso_underlyingPullback_of_homotopy
    (labelPoint L C hC.symm) ?_ ?_ ?_ M)
  · exact (labelPoint_proj _ _ _).trans hLa
  · exact comp_labelPoint _ _ _ _ hL₀ hC₀ h₀.hom_eq
  · have e : (Hom.points h ≫ pullback.snd _ _) ≫ (spectralSpace X W).hom =
        (Hom.points h ≫ c₁) ≫ (labelsOver X).hom :=
      (Category.assoc _ _ _).trans ((congrArg (Hom.points h ≫ ·) h₁.hom_eq).trans
        (Category.assoc _ _ _).symm)
    exact (comp_labelPoint ι₁ L C hC.symm hL₁ hC₁ e).trans
      (comp_labelPoint (Hom.points h) (pullback.snd _ _) c₁ h₁.hom_eq rfl rfl e).symm

/-- **The class of a sheaf on `W` at a label** of the points over an operation. -/
def classAtLabel (hρ : (FactorisationOperation.colour ρ).isHecke = true)
    (j : FactorisationOperation.Label ρ) (u : SheafClasses W) :
    SheafClasses (operationPrestack (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W)
      hV ρ) :=
  pullbackClass (labelEval hV (exists_isLabelAt hρ j).choose_spec) u

/-- It is given by any family of the labels. -/
theorem classAtLabel_eq (hρ : (FactorisationOperation.colour ρ).isHecke = true)
    {j : FactorisationOperation.Label ρ}
    {c : operationPoints (spectralSpace.toOperation X W) ρ ⟶ (labelsOver X).left}
    (hc : IsLabelAt ρ j c) (u : SheafClasses W) :
    classAtLabel hV hρ j u = pullbackClass (labelEval hV hc) u := by
  obtain rfl : c = (exists_isLabelAt (X := X) (W := W) hρ j).choose :=
    labels_hom_ext (hc.hom_eq.symm.trans (exists_isLabelAt hρ j).choose_spec.hom_eq) fun x =>
      (hc.labelNumber_eq x).trans ((exists_isLabelAt hρ j).choose_spec.labelNumber_eq x).symm
  rfl

/-- **Transport and classes at labels.** -/
theorem pullbackClass_classAtLabel {f : ρ ⟶ σ}
    {h : operationPrestack (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W) hV ρ ⟶
      operationPrestack (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W) hV σ}
    (hh : IsPointTransport hV f h) (hσ : (FactorisationOperation.colour σ).isHecke = true)
    (j : FactorisationOperation.Label σ) (u : SheafClasses W) :
    pullbackClass h (classAtLabel hV hσ j u) =
      classAtLabel hV (isHecke_of_hom f hσ) (FactorisationOperation.labelMap f j) u :=
  (pullbackClass_labelEval hV hh _ _ u).symm

end SatakeTheory
