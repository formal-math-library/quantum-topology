import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Free
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.FunctorBicategory
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.StructureNaturality

/-!
# Modifications out of a presented symmetric monoidal bicategory

Let `θ` and `θ'` be transformations between homomorphisms out of `P.Free`. A choice of 2-cells
between their components at the generating objects extends in one way to a family compatible with
`Π` and `M`; if that family is natural at the generating 1-morphisms, it is the one symmetric
monoidal modification with the chosen components. If the choices are invertible, so is it.
-/

universe w v u u'

namespace Canon.SymmetricMonoidalPresentation.Free

open CategoryTheory Bicategory SymmetricMonoidalComputad SymmetricMonoidalBicategoryData
  SymmetricMonoidalTransformation

variable {P : SymmetricMonoidalPresentation.{u}} {C : Type u'} [Bicategory.{w, v} C]
  [SymmetricMonoidalBicategory C] {H K : SymmetricMonoidalHomomorphism P.Free C}
  (θ θ' : SymmetricMonoidalTransformation H K)

/-- There is one 2-cell at the unit compatible with `M`. -/
theorem exists_unitCell :
    ∃ x : θ.app (⟨.unit⟩ : P.Free) ⟶ θ'.app ⟨.unit⟩,
      H.unitComparison.hom ◁ x = θ.unitSquare.inv ≫ θ'.unitSquare.hom :=
  (WeakInverse.ofEquivalence H.unitComparison).exists_whiskerLeft_eq _

/-- There is one 2-cell at a product compatible with `Π` and given 2-cells at the factors. -/
theorem exists_tensorCell (a b : P.Free) (x : θ.app a ⟶ θ'.app a) (y : θ.app b ⟶ θ'.app b) :
    ∃ z : θ.app (tensorObj a b) ⟶ θ'.app (tensorObj a b), (H.tensorComparison a b).hom ◁ z =
      (θ.tensorCell a b).inv ≫ tensorHom₂ x y ▷ (K.tensorComparison a b).hom ≫
        (θ'.tensorCell a b).hom :=
  (WeakInverse.ofEquivalence (H.tensorComparison a b)).exists_whiskerLeft_eq _

variable (m₀ : ∀ x : P.Obj, θ.app (⟨.of x⟩ : P.Free) ⟶ θ'.app ⟨.of x⟩)

/-- The 2-cells at words extending given ones at the generating objects compatibly with `Π` and
`M`. -/
noncomputable def wordCell : ∀ w : Word P.Obj, θ.app (⟨w⟩ : P.Free) ⟶ θ'.app ⟨w⟩
  | .unit => (exists_unitCell θ θ').choose
  | .of x => m₀ x
  | .tensor a b => (exists_tensorCell θ θ' ⟨a⟩ ⟨b⟩ (wordCell a) (wordCell b)).choose

/-- The extension of a family of 2-cells at the generating objects to all objects. -/
noncomputable def extendCell (a : P.Free) : θ.app a ⟶ θ'.app a :=
  wordCell θ θ' m₀ a.word

/-- The extension restricts to the given family. -/
theorem extendCell_of (x : P.Obj) : extendCell θ θ' m₀ ⟨.of x⟩ = m₀ x :=
  rfl

/-- The extension is compatible with `Π` and `M`. -/
theorem isStructureCompatible_extendCell :
    IsStructureCompatible θ θ' (extendCell θ θ' m₀) where
  tensor a b := by
    have h : (H.tensorComparison a b).hom ◁ extendCell θ θ' m₀ (tensorObj a b) = _ :=
      (exists_tensorCell θ θ' a b (extendCell θ θ' m₀ a) (extendCell θ θ' m₀ b)).choose_spec
    rw [BicatSquare.IsNatural, h, Iso.hom_inv_id_assoc]
  unit := by
    have h : H.unitComparison.hom ◁ extendCell θ θ' m₀ SymmetricMonoidalBicategoryData.unit = _ :=
      (exists_unitCell θ θ').choose_spec
    rw [BicatSquare.IsNatural, h, Iso.hom_inv_id_assoc, id_whiskerRight, Category.id_comp]

variable {θ θ' m₀} {m m' : ∀ a : P.Free, θ.app a ⟶ θ'.app a}

/-- A family compatible with `Π` and `M` is determined by the generating objects. -/
theorem eq_of_isStructureCompatible (hm : IsStructureCompatible θ θ' m)
    (hm' : IsStructureCompatible θ θ' m') (h : ∀ x : P.Obj, m ⟨.of x⟩ = m' ⟨.of x⟩) : m = m' := by
  funext ⟨w⟩
  induction w with
  | unit =>
    refine whiskerLeft_injective_of_iso H.unitComparison.counit ?_
    exact (cancel_epi θ.unitSquare.hom).1 (hm.unit.symm.trans hm'.unit)
  | of x => exact h x
  | tensor a b iha ihb =>
    refine whiskerLeft_injective_of_iso (H.tensorComparison ⟨a⟩ ⟨b⟩).counit ?_
    refine (cancel_epi (θ.tensorCell ⟨a⟩ ⟨b⟩).hom).1 ((hm.tensor ⟨a⟩ ⟨b⟩).symm.trans ?_)
    rw [iha, ihb]
    exact hm'.tensor ⟨a⟩ ⟨b⟩

/-- A family compatible with `Π` and `M` which is natural at the generating 1-morphisms is
natural at every 1-morphism. -/
theorem isNaturalAt_of_generators (hm : IsStructureCompatible θ θ' m)
    (hgen : ∀ {a b : Word P.Obj} (f : P.Hom a b), IsNaturalAt θ θ' m (ofHom f)) {a b : P.Free}
    (f : a ⟶ b) : IsNaturalAt θ θ' m f := by
  suffices h : ∀ (x y : Word P.Obj) (g : Sentence P.Hom x y),
      IsNaturalAt θ θ' m (show (⟨x⟩ : P.Free) ⟶ ⟨y⟩ from g) from h a.word b.word f
  intro x y g
  induction g with
  | of g => exact hgen g
  | id x => exact isNaturalAt_id (B := P.Free) ⟨x⟩
  | idInv x =>
    exact (isNaturalAt_id (B := P.Free) ⟨x⟩).inverse
      ⟨cohIso (Coherence.idUnit x), cohIso (Coherence.idCounit x)⟩
  | assoc x y z => exact isNaturalAt_associator hm ⟨x⟩ ⟨y⟩ ⟨z⟩
  | assocInv x y z =>
    exact (isNaturalAt_associator hm ⟨x⟩ ⟨y⟩ ⟨z⟩).inverse (WeakInverse.ofEquivalence _)
  | leftUnitor x => exact isNaturalAt_leftUnitor hm ⟨x⟩
  | leftUnitorInv x =>
    exact (isNaturalAt_leftUnitor hm ⟨x⟩).inverse (WeakInverse.ofEquivalence _)
  | rightUnitor x => exact isNaturalAt_rightUnitor hm ⟨x⟩
  | rightUnitorInv x =>
    exact (isNaturalAt_rightUnitor hm ⟨x⟩).inverse (WeakInverse.ofEquivalence _)
  | braiding x y => exact isNaturalAt_braiding hm ⟨x⟩ ⟨y⟩
  | braidingInv x y =>
    exact (isNaturalAt_braiding hm ⟨x⟩ ⟨y⟩).inverse
      ⟨cohIso (Coherence.braidingUnit x y), cohIso (Coherence.braidingCounit x y)⟩
  | comp g g' ih ih' => exact ih.comp ih'
  | tensor g g' ih ih' => exact IsNaturalAt.tensor hm ih ih'

/-- The components of a modification are compatible with `Π` and `M`. -/
theorem isStructureCompatible_app (μ : SymmetricMonoidalModification θ θ') :
    IsStructureCompatible θ θ' μ.app where
  tensor a b := (μ.tensorCell_compatible a b).symm
  unit := by
    simp only [BicatSquare.IsNatural, Iso.trans_hom, Iso.symm_hom, id_whiskerRight,
      Category.id_comp, Category.assoc]
    rw [cancel_epi, Iso.eq_inv_comp, μ.unitCell_compatible]
    simp

/-- A modification is determined by its components at the generating objects. -/
theorem modification_ext {μ μ' : SymmetricMonoidalModification θ θ'}
    (h : ∀ x : P.Obj, μ.app ⟨.of x⟩ = μ'.app ⟨.of x⟩) : μ = μ' :=
  SymmetricMonoidalModification.ext
    (eq_of_isStructureCompatible (isStructureCompatible_app μ) (isStructureCompatible_app μ') h)

/-- A family compatible with `Π` and `M` and natural at the generating 1-morphisms, as a
modification. -/
def modificationOfFamily (hm : IsStructureCompatible θ θ' m)
    (hgen : ∀ {a b : Word P.Obj} (f : P.Hom a b), IsNaturalAt θ θ' m (ofHom f)) :
    SymmetricMonoidalModification θ θ' where
  app := m
  naturality f := (isNaturalAt_iff f).1 (isNaturalAt_of_generators hm hgen f)
  tensorCell_compatible a b := (hm.tensor a b).symm
  unitCell_compatible := by
    have h := hm.unit
    simp only [BicatSquare.IsNatural, Iso.trans_hom, Iso.symm_hom, id_whiskerRight,
      Category.id_comp, Category.assoc, cancel_epi] at h
    rw [← cancel_mono θ'.unitCell.inv, Category.assoc, Iso.hom_inv_id, Category.comp_id, h,
      Iso.hom_inv_id_assoc]

/-- Components at the generating objects natural at the generating 1-morphisms extend to exactly
one modification. -/
theorem existsUnique_modification (m₀ : ∀ x : P.Obj, θ.app (⟨.of x⟩ : P.Free) ⟶ θ'.app ⟨.of x⟩)
    (hgen : ∀ {a b : Word P.Obj} (f : P.Hom a b),
      IsNaturalAt θ θ' (extendCell θ θ' m₀) (ofHom f)) :
    ∃! μ : SymmetricMonoidalModification θ θ', ∀ x : P.Obj, μ.app ⟨.of x⟩ = m₀ x :=
  ⟨modificationOfFamily (isStructureCompatible_extendCell θ θ' m₀) hgen,
    fun x => extendCell_of θ θ' m₀ x,
    fun _ hμ => modification_ext fun x => (hμ x).trans (extendCell_of θ θ' m₀ x).symm⟩

/-- A modification invertible at the generating objects is invertible everywhere. -/
theorem isIso_app_of_generators (μ : SymmetricMonoidalModification θ θ')
    (h : ∀ x : P.Obj, IsIso (μ.app ⟨.of x⟩)) (a : P.Free) : IsIso (μ.app a) := by
  obtain ⟨w⟩ := a
  induction w with
  | unit =>
    obtain ⟨y, hy⟩ := (WeakInverse.ofEquivalence H.unitComparison).exists_whiskerLeft_eq
      (θ'.unitCell.hom ≫ θ.unitCell.inv)
    have e : H.unitComparison.hom ◁ μ.app ⟨.unit⟩ = θ.unitCell.hom ≫ θ'.unitCell.inv := by
      rw [μ.unitCell_compatible]; simp; rfl
    exact ⟨y, whiskerLeft_injective_of_iso H.unitComparison.counit (by simp [hy, e]),
      whiskerLeft_injective_of_iso H.unitComparison.counit (by simp [hy, e])⟩
  | of x => exact h x
  | tensor a b iha ihb =>
    let W := whiskerRightIso (tensorIso (asIso (μ.app ⟨a⟩)) (asIso (μ.app ⟨b⟩)))
      (K.tensorComparison ⟨a⟩ ⟨b⟩).hom
    have e : (H.tensorComparison ⟨a⟩ ⟨b⟩).hom ◁ μ.app (tensorObj ⟨a⟩ ⟨b⟩) =
        (θ.tensorCell ⟨a⟩ ⟨b⟩).inv ≫ W.hom ≫ (θ'.tensorCell ⟨a⟩ ⟨b⟩).hom := by
      rw [Iso.eq_inv_comp]
      exact μ.tensorCell_compatible ⟨a⟩ ⟨b⟩
    obtain ⟨y, hy⟩ := (WeakInverse.ofEquivalence (H.tensorComparison ⟨a⟩ ⟨b⟩)).exists_whiskerLeft_eq
      ((θ'.tensorCell ⟨a⟩ ⟨b⟩).inv ≫ W.inv ≫ (θ.tensorCell ⟨a⟩ ⟨b⟩).hom)
    clear_value W
    change IsIso (μ.app (tensorObj (⟨a⟩ : P.Free) ⟨b⟩))
    exact ⟨y, whiskerLeft_injective_of_iso (H.tensorComparison ⟨a⟩ ⟨b⟩).counit
        (by rw [whiskerLeft_comp, hy, e]; simp),
      whiskerLeft_injective_of_iso (H.tensorComparison ⟨a⟩ ⟨b⟩).counit
        (by rw [whiskerLeft_comp, hy, e]; simp)⟩

/-- A modification invertible at the generating objects is an isomorphism of transformations. -/
theorem isIso_of_generators (μ : θ ⟶ θ') (h : ∀ x : P.Obj, IsIso (μ.app ⟨.of x⟩)) : IsIso μ := by
  have := isIso_app_of_generators μ h
  exact (SymmetricMonoidalModification.isoMk (fun a => asIso (μ.app a)) μ.naturality
    μ.tensorCell_compatible μ.unitCell_compatible).isIso_hom

end Canon.SymmetricMonoidalPresentation.Free
