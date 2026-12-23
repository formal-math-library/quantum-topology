import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.LabelSections
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Labels

/-!
# Labels along a map of operations

A label of a tuple is determined by the tuple and its number.  Along a map of operations the labels
of the end have numbers at the start, given by the map of labels, so a label moves back over a
homotopy of tuples.

## Main definitions and results

* `SatakeTheory.labelNumber`: the number of a label.
* `SatakeTheory.labels_hom_ext`: families of labels with the same tuples and numbers are equal.
* `SatakeTheory.exists_homotopy_of_labelNumber`: labels with corresponding numbers are joined over a
  homotopy of tuples.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement ClassicalLanglands CartesianMonoidalCategory SSet

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The element of a label. -/
abbrev labelElement (z : (labelsOver X).left _⦋0⦌) : PresheafElements (tupleLabels X) :=
  nerveEquiv ((pullback.snd (tupleNerve X)
    (nerveMap (PresheafElements.proj (tupleLabels X)))).app _ z)

/-- The number of a label. -/
def labelNumber (z : (labelsOver X).left _⦋0⦌) : ℕ :=
  (labelElement z).elt.down.1.val

/-- A label is determined by its tuple and its number. -/
theorem labelsOver_ext {z z' : (labelsOver X).left _⦋0⦌}
    (h : (labelsOver X).hom.app _ z = (labelsOver X).hom.app _ z')
    (hn : labelNumber z = labelNumber z') : z = z' := by
  have key : ∀ e e' : PresheafElements (tupleLabels X), e.base = e'.base →
      e.elt.down.1.val = e'.elt.down.1.val → e = e' := by
    rintro ⟨b, ⟨⟨i, hi⟩⟩⟩ ⟨_, ⟨⟨i', hi'⟩⟩⟩ rfl h
    obtain rfl : i = i' := Fin.ext h
    rfl
  refine variablePower.pullbackPoint_ext _ _ h (nerveEquiv.injective (key _ _ ?_ hn))
  have hb : ∀ z : (labelsOver X).left _⦋0⦌, (labelElement z).base =
      nerveEquiv ((tupleNerve X).app _ ((labelsOver X).hom.app _ z)) := fun z =>
    congrArg nerveEquiv (variablePower.app_snd_pullback (tupleNerve X)
      (nerveMap (PresheafElements.proj (tupleLabels X))) z)
  rw [hb, hb, h]

/-- Families of labels with the same tuples and the same numbers are equal. -/
theorem labels_hom_ext {K : SSet.{u + 1}} {c c' : K ⟶ (labelsOver X).left}
    (h : c ≫ (labelsOver X).hom = c' ≫ (labelsOver X).hom)
    (hn : ∀ x, labelNumber (c.app _ x) = labelNumber (c'.app _ x)) : c = c' :=
  (isDiscreteRightFibration_labelsOver X).hom_ext h fun x =>
    labelsOver_ext (ConcreteCategory.congr_hom (NatTrans.congr_app h _) x) (hn x)

/-- **The labels of the tuples over one operation**: those with a given number. -/
theorem exists_labels {K : SSet.{u + 1}} {t : K ⟶ (operationTuples X).left}
    {ρ : FactorisationOperation.{u + 1}}
    (ht : t ≫ (operationTuples X).hom ≫ fst _ _ = SSet.const (nerveEquiv.symm ρ))
    (hρ : (FactorisationOperation.colour ρ).isHecke = true) (j : FactorisationOperation.Label ρ) :
    ∃ c : K ⟶ (labelsOver X).left, c ≫ (labelsOver X).hom = t ∧
      ∀ x, labelNumber (c.app _ x) = j := by
  have h : ∀ x : K _⦋0⦌, (tupleAt t x).1.1 = ρ := fun x => (isOverId_tupleAlong ht (Edge.id x)).1
  let l : ∀ x : K _⦋0⦌, LabelOverTuple X (tupleAt t x) := fun x =>
    ⟨cast (congrArg FactorisationOperation.Label (h x).symm) j, (h x).symm ▸ hρ⟩
  have hl : ∀ x, (l x).1.val = j.val := fun x => by
    have key : ∀ {σ : FactorisationOperation.{u + 1}} (h : σ = ρ),
        (cast (congrArg FactorisationOperation.Label h.symm) j).val = j.val := by
      rintro _ rfl
      rfl
    exact key (h x)
  obtain ⟨s, hs, hsv⟩ := exists_toElements.{u, u + 1} (P := tupleLabels X) (t ≫ tupleNerve X)
    (fun x => ⟨l x⟩) fun {x y} a => by
      refine ULift.ext _ _ (Subtype.ext (Fin.ext ?_))
      obtain ⟨h₀, h₁, h₂⟩ := isOverId_tupleAlong ht a
      have key : ∀ {σ σ' : FactorisationOperation.{u + 1}} (f : σ ⟶ σ') (h : σ = ρ) (h' : σ' = ρ)
          (i : FactorisationOperation.Label σ'), f = eqToHom (h.trans h'.symm) →
            (FactorisationOperation.labelMap f i).val = i.val := by
        rintro _ _ _ rfl rfl i rfl
        exact congrArg Fin.val (FactorisationOperation.labelMap_id i)
      exact (key _ h₀ h₁ _ h₂).trans ((hl y).trans (hl x).symm)
  refine ⟨pullback.lift t s hs.symm, pullback.lift_fst _ _ _, fun x => ?_⟩
  have e := (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd t s hs.symm) _)
    x).trans (hsv x)
  exact (congrArg (fun e : (nerve (PresheafElements (tupleLabels X))) _⦋0⦌ =>
    (nerveEquiv e).elt.down.1.val) e).trans (hl x)

section Homotopy

variable {ρ σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ}

variable (f) in
/-- The maps of operations with algebras that take labels as `f` does. -/
def TakesLabelsAs {p p' : OperationWithAlgebra k} (g : p ⟶ p') : Prop :=
  ∀ (j : FactorisationOperation.Label σ) (j' : FactorisationOperation.Label p'.1), j'.val = j.val →
    (FactorisationOperation.labelMap g.1 j').val = (FactorisationOperation.labelMap f j).val

/-- Renaming the ends. -/
theorem TakesLabelsAs.eqToHom_comp {p p' p₁ p₂ : OperationWithAlgebra k} {g : p ⟶ p'}
    (hg : TakesLabelsAs f g) (h₁ : p₁ = p) (h₂ : p' = p₂) :
    TakesLabelsAs f (eqToHom h₁ ≫ g ≫ eqToHom h₂) := by
  subst h₁ h₂
  simpa using hg

/-- The map of an edge takes labels as the map of its chain does. -/
theorem TakesLabelsAs.homEquiv {x y : ComposableArrows (OperationWithAlgebra k) 0}
    {e : (nerve (OperationWithAlgebra k)).Edge x y}
    {c : ComposableArrows (OperationWithAlgebra k) 1} (hc : e.edge = c)
    (h : TakesLabelsAs f c.hom) : TakesLabelsAs f (nerve.homEquiv e) := by
  subst hc
  rw [nerve.homEquiv_apply]
  exact h.eqToHom_comp _ _

/-- **The number of a label at the start** of an edge over a map of operations. -/
theorem labelNumber_source {a b : (labelsOver X).left _⦋0⦌} (e : Edge a b)
    (he : ((operationTuples X).hom.app _ ((labelsOver X).hom.app _ e.edge)).1 =
      (nerve.edgeMk f).edge) {j : FactorisationOperation.Label σ} (hj : labelNumber b = j) :
    labelNumber a = FactorisationOperation.labelMap f j := by
  let q := pullback.snd (tupleNerve X) (nerveMap (PresheafElements.proj (tupleLabels X)))
  let Q := PresheafElements.proj (tupleLabels X) ⋙ CategoryOfElements.π (operationTupleFunctor X)
  let g := nerve.homEquiv (e.map q)
  have h₁ : Q.map g = nerve.homEquiv (e.map (q ≫ nerveMap Q)) :=
    (homEquiv_map_nerveMap Q (e.map q)).symm
  have h₂ : q ≫ nerveMap Q = (labelsOver X).hom ≫ (operationTuples X).hom ≫ reducedChains := by
    refine (pullback.condition_assoc (f := tupleNerve X)
      (g := nerveMap (PresheafElements.proj (tupleLabels X)))
      (nerveMap (CategoryOfElements.π (operationTupleFunctor X)))).symm.trans ?_
    exact congrArg ((labelsOver X).hom ≫ ·) pullback.condition.symm
  have key : ∀ z : (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k : SSet.{u + 1}) _⦋1⦌,
      z.1 = (nerve.edgeMk f).edge → TakesLabelsAs f
        ((reducedChains (k := k)).app _ z : ComposableArrows (OperationWithAlgebra k) 1).hom := by
    rintro ⟨_, A⟩ rfl j j' h
    obtain rfl : j' = j := Fin.ext h
    rfl
  have h₃ : TakesLabelsAs f (Q.map g) := by
    rw [h₁, homEquiv_map_eq_of_eq h₂ e]
    exact (TakesLabelsAs.homEquiv rfl (key _ he)).eqToHom_comp _ _
  refine Eq.trans ?_ (h₃ j (labelElement b).elt.down.1 hj)
  exact congrArg (fun i => i.down.1.val) g.2.symm

/-- **Labels with corresponding numbers are joined** over a homotopy of tuples over a map of
operations. -/
theorem exists_homotopy_of_labelNumber {K : SSet.{u + 1}} {L : K ⊗ Δ[1] ⟶ (operationTuples X).left}
    (hL : L ≫ (operationTuples X).hom ≫ fst _ _ =
      snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    {j : FactorisationOperation.Label σ} {c₀ c₁ : K ⟶ (labelsOver X).left}
    (h₀ : c₀ ≫ (labelsOver X).hom = ι₀ ≫ L) (h₁ : c₁ ≫ (labelsOver X).hom = ι₁ ≫ L)
    (hj₀ : ∀ x, labelNumber (c₀.app _ x) = FactorisationOperation.labelMap f j)
    (hj₁ : ∀ x, labelNumber (c₁.app _ x) = j) :
    ∃ C : K ⊗ Δ[1] ⟶ (labelsOver X).left,
      C ≫ (labelsOver X).hom = L ∧ ι₀ ≫ C = c₀ ∧ ι₁ ≫ C = c₁ := by
  let i := (⊥ : K.Subcomplex).ι
  have empty : ∀ {U : SSet.{u + 1}} (v v' : ((⊥ : K.Subcomplex) : SSet.{u + 1}) ⊗ Δ[1] ⟶ U),
      v = v' := fun v v' => by ext d z; exact z.1.2.elim
  have empty' : ∀ {U : SSet.{u + 1}} (v v' : ((⊥ : K.Subcomplex) : SSet.{u + 1}) ⟶ U), v = v' :=
    fun v v' => by ext d z; exact z.2.elim
  obtain ⟨C, hC, -, hC₁⟩ := exists_homotopy_lift
    (isDiscreteRightFibration_labelsOver X).isRightFibration i L (fst _ _ ≫ i ≫ c₁) c₁ (empty _ _)
      h₁ (empty' _ _)
  have he : ∀ x : K _⦋0⦌, ((operationTuples X).hom.app _ ((labelsOver X).hom.app _
      (homotopyEdge C x).edge)).1 = (nerve.edgeMk f).edge := fun x => by
    refine (congrArg (fun z => ((operationTuples X).hom.app _ z).1)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hC (op ⦋1⦌)) _)).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋1⦌)) _).trans ?_
    change (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge : (Δ[1] : SSet.{u + 1}) ⟶ _).app _
      (SSet.yonedaEquiv (𝟙 Δ[1])) = _
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  refine ⟨C, hC, labels_hom_ext ?_ fun x => ?_, hC₁⟩
  · rw [Category.assoc, hC, h₀]
  · refine (labelNumber_source (homotopyEdge C x) (he x) (j := j) ?_).trans (hj₀ x).symm
    rw [hC₁]
    exact hj₁ x

end Homotopy

end SatakeTheory
