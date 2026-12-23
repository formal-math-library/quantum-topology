/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Algebra/Homology/SpectralObject/Page.lean
  Copyright (c) 2026 Joël Riou. Authors: Joël Riou
Mathlib/Algebra/Homology/SpectralObject/SpectralSequence.lean
  Copyright (c) 2026 Joël Riou. Authors: Joël Riou
-/
import Canon.CategoryTheory.Triangulated.SpectralObject.SpectralSequence

/-!
# Maps of spectral sequences

Maps of spectral objects in an abelian category are maps of their spectral sequences.

## Main definitions

* `WebsterWilliamson.SpectralObject.spectralSequenceFunctor`: the spectral sequence of a spectral
  object, as a functor.
* `WebsterWilliamson.SpectralObject.mapHomological`: the spectral object of an abelian category
  given by a homological functor, as a functor.
-/

open CategoryTheory Limits ComposableArrows Abelian Abelian.SpectralObject

noncomputable section

namespace WebsterWilliamson.SpectralObject

variable {C ι : Type*} [Category* C] [Abelian C]

section Page

variable [Category* ι] {X X' X'' : SpectralObject C ι} (φ : X ⟶ X') (φ' : X' ⟶ X'')
  {i j k l : ι} (f₁ : i ⟶ j) (f₂ : j ⟶ k) (f₃ : k ⟶ l) (n₀ n₁ n₂ n₃ : ℤ)

/-- A map of spectral objects on a piece of the exact sequence. -/
@[simps]
def shortComplexHom (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    X.shortComplex f₁ f₂ f₃ n₀ n₁ n₂ ⟶ X'.shortComplex f₁ f₂ f₃ n₀ n₁ n₂ where
  τ₁ := (φ.hom n₀).app _
  τ₂ := (φ.hom n₁).app _
  τ₃ := (φ.hom n₂).app _
  comm₁₂ := (φ.comm n₀ n₁ hn₁ f₂ f₃).symm
  comm₂₃ := (φ.comm n₁ n₂ hn₂ f₁ f₂).symm

/-- A map of spectral objects on the objects of the pages. -/
def homE (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    X.E f₁ f₂ f₃ n₀ n₁ n₂ ⟶ X'.E f₁ f₂ f₃ n₀ n₁ n₂ :=
  ShortComplex.homologyMap (shortComplexHom φ f₁ f₂ f₃ n₀ n₁ n₂)

theorem homE_id (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    homE (𝟙 X) f₁ f₂ f₃ n₀ n₁ n₂ = 𝟙 _ :=
  ShortComplex.homologyMap_id _

theorem homE_comp (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    homE (φ ≫ φ') f₁ f₂ f₃ n₀ n₁ n₂ = homE φ f₁ f₂ f₃ n₀ n₁ n₂ ≫ homE φ' f₁ f₂ f₃ n₀ n₁ n₂ :=
  ShortComplex.homologyMap_comp (shortComplexHom φ f₁ f₂ f₃ n₀ n₁ n₂) (shortComplexHom φ' ..)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem map_homE {i' j' k' l' : ι} (f₁' : i' ⟶ j') (f₂' : j' ⟶ k') (f₃' : k' ⟶ l')
    (α : mk₃ f₁ f₂ f₃ ⟶ mk₃ f₁' f₂' f₃') (hn₁ : n₀ + 1 = n₁ := by lia)
    (hn₂ : n₁ + 1 = n₂ := by lia) :
    X.map f₁ f₂ f₃ f₁' f₂' f₃' α n₀ n₁ n₂ ≫ homE φ f₁' f₂' f₃' n₀ n₁ n₂ =
      homE φ f₁ f₂ f₃ n₀ n₁ n₂ ≫ X'.map f₁ f₂ f₃ f₁' f₂' f₃' α n₀ n₁ n₂ := by
  dsimp only [map, homE]
  rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
  congr 1
  ext <;> exact (φ.hom _).naturality _

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem toCycles_πE_homE (f₁₂ : i ⟶ k) (h₁₂ : f₁ ≫ f₂ = f₁₂) (hn₁ : n₀ + 1 = n₁ := by lia)
    (hn₂ : n₁ + 1 = n₂ := by lia) :
    X.toCycles f₁ f₂ f₁₂ h₁₂ n₁ ≫ X.πE f₁ f₂ f₃ n₀ n₁ n₂ ≫ homE φ f₁ f₂ f₃ n₀ n₁ n₂ =
      (φ.hom n₁).app (mk₁ f₁₂) ≫ X'.toCycles f₁ f₂ f₁₂ h₁₂ n₁ ≫ X'.πE f₁ f₂ f₃ n₀ n₁ n₂ := by
  have h : X.toCycles f₁ f₂ f₁₂ h₁₂ n₁ ≫ (X.cyclesIso f₁ f₂ f₃ n₀ n₁ n₂).inv ≫
      ShortComplex.cyclesMap (shortComplexHom φ f₁ f₂ f₃ n₀ n₁ n₂) =
        (φ.hom n₁).app (mk₁ f₁₂) ≫ X'.toCycles f₁ f₂ f₁₂ h₁₂ n₁ ≫
          (X'.cyclesIso f₁ f₂ f₃ n₀ n₁ n₂).inv := by
    simp [← cancel_mono (ShortComplex.iCycles _)]
  simp [πE, homE, reassoc_of% h]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem homE_d {i₀ i₁ i₂ i₃ i₄ i₅ : ι} (f₁ : i₀ ⟶ i₁) (f₂ : i₁ ⟶ i₂) (f₃ : i₂ ⟶ i₃)
    (f₄ : i₃ ⟶ i₄) (f₅ : i₄ ⟶ i₅) (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia)
    (hn₃ : n₂ + 1 = n₃ := by lia) :
    homE φ f₃ f₄ f₅ n₀ n₁ n₂ ≫ X'.d f₁ f₂ f₃ f₄ f₅ n₀ n₁ n₂ n₃ =
      X.d f₁ f₂ f₃ f₄ f₅ n₀ n₁ n₂ n₃ ≫ homE φ f₁ f₂ f₃ n₁ n₂ n₃ := by
  rw [← cancel_epi (X.πE f₃ f₄ f₅ n₀ n₁ n₂), ← cancel_epi (X.toCycles f₃ f₄ _ rfl n₁),
    toCycles_πE_homE_assoc φ f₃ f₄ f₅ n₀ n₁ n₂ _ rfl,
    X'.toCycles_πE_d f₁ f₂ f₃ f₄ f₅ _ rfl _ rfl n₀ n₁ n₂ n₃,
    X.toCycles_πE_d_assoc f₁ f₂ f₃ f₄ f₅ _ rfl _ rfl n₀ n₁ n₂ n₃,
    toCycles_πE_homE φ f₁ f₂ f₃ n₁ n₂ n₃ _ rfl, Hom.comm_assoc]

end Page

section Sequence

variable [Preorder ι] {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  (data : SpectralSequenceDataCore ι c r₀) {X X' : SpectralObject C ι}
  [X.HasSpectralSequence data] [X'.HasSpectralSequence data] (φ : X ⟶ X')

/-- A map of spectral objects on a page. -/
def pageHom (r : ℤ) (hr : r₀ ≤ r) (pq : κ) :
    ((X.spectralSequence data).page r).X pq ⟶ ((X'.spectralSequence data).page r).X pq :=
  (X.spectralSequencePageXIso data r hr pq _ _ _ _ rfl rfl rfl rfl (data.deg pq - 1) _
    (data.deg pq + 1) rfl).hom ≫ homE φ _ _ _ _ _ _ ≫
      (X'.spectralSequencePageXIso data r hr pq _ _ _ _ rfl rfl rfl rfl _ _ _ rfl).inv

theorem pageHom_eq (r : ℤ) (hr : r₀ ≤ r) (pq : κ) {i₀ i₁ i₂ i₃ : ι} (h₀ : i₀ = data.i₀ r pq)
    (h₁ : i₁ = data.i₁ pq) (h₂ : i₂ = data.i₂ pq) (h₃ : i₃ = data.i₃ r pq) (n₀ n₁ n₂ : ℤ)
    (h : n₁ = data.deg pq) (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    pageHom data φ r hr pq =
      (X.spectralSequencePageXIso data r hr pq i₀ i₁ i₂ i₃ h₀ h₁ h₂ h₃ n₀ n₁ n₂ h).hom ≫
        homE φ _ _ _ n₀ n₁ n₂ ≫
          (X'.spectralSequencePageXIso data r hr pq i₀ i₁ i₂ i₃ h₀ h₁ h₂ h₃ n₀ n₁ n₂ h).inv := by
  obtain rfl : n₀ = n₁ - 1 := by lia
  subst h hn₂ h₀ h₁ h₂ h₃
  rfl

theorem pageHom_d (r : ℤ) (hr : r₀ ≤ r) (pq pq' : κ) (hpq : (c r).Rel pq pq') :
    pageHom data φ r hr pq ≫ ((X'.spectralSequence data).page r).d pq pq' =
      ((X.spectralSequence data).page r).d pq pq' ≫ pageHom data φ r hr pq' := by
  have h (Y : SpectralObject C ι) [Y.HasSpectralSequence data] :=
    Y.spectralSequence_page_d_eq data r hr pq pq' hpq (homOfLE (data.le₀₁ r pq'))
      (homOfLE (data.le₁₂' pq' rfl (data.hc₀₂ r pq pq' hpq))) (homOfLE (data.le₀₁ r pq))
      (homOfLE (data.le₁₂ pq)) (homOfLE (data.le₂₃ r pq)) rfl rfl rfl rfl rfl rfl
      (data.deg pq - 1) (data.deg pq) (data.deg pq + 1) (data.deg pq + 2) rfl
  rw [h, h, pageHom_eq data φ r hr pq rfl rfl rfl rfl (data.deg pq - 1) _ (data.deg pq + 1) rfl,
    pageHom_eq data φ r hr pq' rfl rfl (data.hc₀₂ r pq pq' hpq) (data.hc₁₃ r pq pq' hpq)
      (data.deg pq) (data.deg pq + 1) (data.deg pq + 2) (data.hc r pq pq' hpq)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [homE_d_assoc ..]

/-- A map of spectral objects as a map of complexes. -/
def pageComplexHom (r : ℤ) (hr : r₀ ≤ r := by lia) :
    (X.spectralSequence data).page r ⟶ (X'.spectralSequence data).page r where
  f := pageHom data φ r hr
  comm' := pageHom_d data φ r hr

set_option backward.isDefEq.respectTransparency false in
theorem homologyMap_pageComplexHom (r r' : ℤ) (pq : κ) (hrr' : r + 1 = r' := by lia)
    (hr : r₀ ≤ r := by lia) :
    HomologicalComplex.homologyMap (pageComplexHom data φ r hr) pq ≫
        ((X'.spectralSequence data).iso r r' pq).hom =
      ((X.spectralSequence data).iso r r' pq).hom ≫ pageHom data φ r' (by lia) pq := by
  let H (Y : SpectralObject C ι) [Y.HasSpectralSequence data] :=
    (Y.spectralSequenceHomologyData data r r' hrr' hr _ pq _ rfl rfl _ _ _ _ _ _ rfl rfl rfl rfl rfl
      rfl (data.deg pq - 1) (data.deg pq) (data.deg pq + 1) rfl).left
  have aux {A A' B B' D D' : C} {m : A ⟶ B} {m' : A' ⟶ B'} {e : D ≅ B} {e' : B' ⟶ D'} {h : B ⟶ B'}
      {h' : A ⟶ A'} (w : m ≫ h = h' ≫ m') : h' ≫ m' ≫ e' = (m ≫ e.inv) ≫ e.hom ≫ h ≫ e' := by
    simp [reassoc_of% w]
  let Φ := (HomologicalComplex.shortComplexFunctor' C (c r) ((c r).prev pq) pq
    ((c r).next pq)).map (pageComplexHom data φ r hr)
  have hi : homE φ (homOfLE _) (homOfLE _) (homOfLE _) _ _ _ ≫ (H X').i = (H X).i ≫ Φ.τ₂ := by
    dsimp [H]
    exact aux (map_homE φ ..)
  let γ : ShortComplex.LeftHomologyMapData Φ (H X) (H X') :=
    { φK := homE φ _ _ _ _ _ _
      φH := homE φ _ _ _ _ _ _
      commi := hi
      commf' := by
        rw [← cancel_mono (H X').i, Category.assoc, Category.assoc, hi, (H X').f'_i,
          ← Category.assoc, (H X).f'_i, Φ.comm₁₂]
      commπ := by
        dsimp [H]
        exact map_homE φ .. }
  have hY (Y : SpectralObject C ι) [Y.HasSpectralSequence data] :
      ((Y.spectralSequence data).iso r r' pq).hom = (H Y).homologyIso.hom ≫
        (Y.spectralSequencePageXIso data r' (by lia) pq _ _ _ _ rfl rfl rfl rfl (data.deg pq - 1)
          (data.deg pq) (data.deg pq + 1) rfl).inv := by
    rw [Y.spectralSequence_iso data r r' hrr' hr _ pq _ rfl rfl _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
      (data.deg pq - 1) (data.deg pq) (data.deg pq + 1) rfl]
    simp [H]
  rw [hY, hY]
  exact aux γ.homologyMap_comm.symm

variable [∀ X : SpectralObject C ι, X.HasSpectralSequence data]

/-- **The spectral sequence of a spectral object**, as a functor. -/
@[simps]
def spectralSequenceFunctor : SpectralObject C ι ⥤ SpectralSequence C c r₀ where
  obj X := X.spectralSequence data
  map φ :=
    { hom r hr := pageComplexHom data φ r hr
      comm r r' pq hrr' hr := homologyMap_pageComplexHom data φ r r' pq hrr' hr }
  map_id X := by
    ext r hr pq
    simp [pageComplexHom, pageHom, homE_id]
  map_comp φ φ' := by
    ext r hr pq
    simp [pageComplexHom, pageHom, homE_comp]

end Sequence

variable {C A : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* A] [Abelian A] (F : C ⥤ A)
  [F.IsHomological] [F.ShiftSequence ℤ] (ι : Type*) [Category* ι]

/-- The functor between categories of spectral objects that is induced by a homological functor. -/
@[simps]
def mapHomological :
    Triangulated.SpectralObject C ι ⥤ Abelian.SpectralObject A ι where
  obj W := W.mapHomologicalFunctor F
  map φ :=
    { hom n := Functor.whiskerRight φ.hom (F.shift n)
      comm n₀ n₁ h _ _ _ f g := (F.shiftMap_comp _ _ n₀ n₁ (by lia)).symm.trans
        ((congrArg (F.shiftMap · n₀ n₁ (by lia)) (φ.comm f g)).trans (F.shiftMap_comp' ..)) }

end WebsterWilliamson.SpectralObject
