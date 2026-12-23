import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColoursInTurn
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LetterComparisons
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ReadColours

/-!
# Comparisons of colours as maps of kernels

A colour that acts on the module has a sheaf on the chains with one modification.  If these sheaves
are the values of a functor on kernels, comparisons of colours are maps of their kernels.

## Main definitions

* `SatakeTheory.MainEquivalence.IsKernelFunctor`, `SatakeTheory.MainEquivalence.LetterKernels`: the
  sheaves of a family of colours are those of its kernels.
* `SatakeTheory.MainEquivalence.LetterKernels.kernelMap`: the map of kernels of a comparison.

## Main results

* `SatakeTheory.MainEquivalence.LetterKernels.bijective_kernelMap`: these are all maps of kernels.
* `SatakeTheory.MainEquivalence.LetterKernels.kernelMap_trans`,
  `SatakeTheory.MainEquivalence.LetterKernels.kernelMap_ofHom`
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open CategoryTheory.Functor (BaseChange)
open LanglandsTheory (IsNodeBijective)
open SatakeTheory.ModuleFibre (mapOperation)

noncomputable section

namespace SatakeTheory.MainEquivalence

section General

variable {k : Type u} [CommRing k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳 𝒜 : Type*} [Category* 𝒳] [Category* 𝒜] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}

variable {𝒟 : Type*} [Category* 𝒟] {n : ℕ}

/-- Maps of the sheaves of kernels, in one position, are maps of the kernels. -/
structure IsKernelFunctor (Ω : 𝒟 ⥤ ((SSet.truncation 2).obj (ImagedTuples hlift hfac
    (mapOperation (heckeMap.{u + 1} n)).toOperationObj)).HomotopyCategory) : Prop where
  isHomLift_map {M N : 𝒟} (g : M ⟶ N) :
    (imagedIndex hlift hfac _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (Ω.map g)
  existsUnique {M N : 𝒟} {f : Ω.obj M ⟶ Ω.obj N}
    (_ : (imagedIndex hlift hfac _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) f) : ∃! g, Ω.map g = f

/-- **Sheaves of colours are kernels**: they are the values of a functor on the kernels. -/
structure LetterKernels (R : ColourReadings hlift hfac P) (c : 𝒜 ⥤ 𝒳) (𝒦 : 𝒜 ⥤ 𝒟)
    (Ω : 𝒟 ⥤ ((SSet.truncation 2).obj (ImagedTuples hlift hfac
      (mapOperation (heckeMap.{u + 1} n)).toOperationObj)).HomotopyCategory) where
  isHomLift {A B : 𝒜} (f : A ⟶ B) : P.IsHomLift (𝟙 (heckeObject n).points) (c.map f)
  /-- The sheaves are those of the kernels. -/
  iso : R.readColours (X₀ := ⟨(heckeObject n).points, 0⟩) c isHomLift
    (toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl) ≅ 𝒦 ⋙ Ω
  isHomLift_iso (A : 𝒜) :
    (imagedIndex hlift hfac _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (iso.hom.app A)

end General

variable {k : Type u} [CommRing k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ 𝒳₃ 𝒜₁ 𝒜₂ 𝒜₃ 𝒟 : Type*} [Category* 𝒳₁] [Category* 𝒳₂] [Category* 𝒳₃] [Category* 𝒜₁]
  [Category* 𝒜₂] [Category* 𝒜₃] [Category* 𝒟] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {P₃ : 𝒳₃ ⥤ FactorisationOperad.{u + 1}}
  {R₁ : ColourReadings hlift hfac P₁} {R₂ : ColourReadings hlift hfac P₂}
  {R₃ : ColourReadings hlift hfac P₃} {n : ℕ}
  {Ω : 𝒟 ⥤ ((SSet.truncation 2).obj (ImagedTuples hlift hfac
    (mapOperation (heckeMap.{u + 1} n)).toOperationObj)).HomotopyCategory} (hΩ : IsKernelFunctor Ω)
  {c₁ : 𝒜₁ ⥤ 𝒳₁} {c₂ : 𝒜₂ ⥤ 𝒳₂} {c₃ : 𝒜₃ ⥤ 𝒳₃} {𝒦₁ : 𝒜₁ ⥤ 𝒟} {𝒦₂ : 𝒜₂ ⥤ 𝒟} {𝒦₃ : 𝒜₃ ⥤ 𝒟}
  (l₁ : LetterKernels R₁ c₁ 𝒦₁ Ω) (l₂ : LetterKernels R₂ c₂ 𝒦₂ Ω) (l₃ : LetterKernels R₃ c₃ 𝒦₃ Ω)

/-- A single position is the pointed set with one point. -/
theorem part_single_eq {ρ : Operation HeckeActionOperad.toFinPtd.{u + 1}}
    {X : HeckeActionOperad.{u + 1}} {i : Fin X.positions}
    (v : ρ ⟶ Operation.identity (π := HeckeActionOperad.toFinPtd.{u + 1}) X i) :
    (RootTuple.part ρ).obj (RootTuple.single v) = FinPtd.of.{u + 1} 1 :=
  ULift.ext _ _ (PartTuple.card_ofSet_singleton (F := toFinPtd) _)

namespace ColourComparison

/-- Maps of the sheaves of colours are maps in one position. -/
theorem isHomLift_letter {K₁ : 𝒳₁} {K₂ : 𝒳₂} (d : ColourComparison R₁ R₂ K₁ K₂)
    (h₁ : P₁.obj K₁ = (heckeObject n).points) (h₂ : P₂.obj K₂ = (heckeObject n).points) :
    (imagedIndex hlift hfac _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (d.letter h₁ h₂) :=
  part_single_eq (toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl) ▸
    (d.app (X := ⟨_, 0⟩) h₁ h₂).isHomLift (ρ := (mapOperation (heckeMap n)).toOperationObj) rfl _
      rfl rfl

end ColourComparison

namespace LetterKernels

include l₁ in
theorem obj_eq (A : 𝒜₁) : P₁.obj (c₁.obj A) = (heckeObject n).points :=
  have := l₁.isHomLift (𝟙 A)
  IsHomLift.domain_eq P₁ (𝟙 (heckeObject n).points) (c₁.map (𝟙 A))

/-- The sheaf of a colour is its kernel. -/
def letterIso (A : 𝒜₁) : R₁.letter (l₁.obj_eq A) ≅ Ω.obj (𝒦₁.obj A) := l₁.iso.app A

include hΩ in
theorem existsUnique_map_eq {A : 𝒜₁} {B : 𝒜₂}
    {f : R₁.letter (l₁.obj_eq A) ⟶ R₂.letter (l₂.obj_eq B)}
    (hf : (imagedIndex hlift hfac _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) f) :
    ∃! g : 𝒦₁.obj A ⟶ 𝒦₂.obj B, Ω.map g = (l₁.letterIso A).inv ≫ f ≫ (l₂.letterIso B).hom := by
  have h₁ : (imagedIndex hlift hfac _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (l₁.letterIso A).hom :=
    l₁.isHomLift_iso A
  have h₂ : (imagedIndex hlift hfac _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (l₂.letterIso B).hom :=
    l₂.isHomLift_iso B
  have h₁' := IsHomLift.lift_id_inv (imagedIndex hlift hfac _) (FinPtd.of.{u + 1} 1)
    (l₁.letterIso A)
  refine hΩ.existsUnique ?_
  have h : (imagedIndex hlift hfac _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1) ≫ 𝟙 _ ≫ 𝟙 _)
    ((l₁.letterIso A).inv ≫ f ≫ (l₂.letterIso B).hom) := inferInstance
  simpa using h

/-- **The map of the kernels** of a comparison of colours. -/
def kernelMap {A : 𝒜₁} {B : 𝒜₂} (d : ColourComparison R₁ R₂ (c₁.obj A) (c₂.obj B)) :
    𝒦₁.obj A ⟶ 𝒦₂.obj B :=
  (existsUnique_map_eq hΩ l₁ l₂ (d.isHomLift_letter (l₁.obj_eq A) (l₂.obj_eq B))).choose

theorem map_kernelMap {A : 𝒜₁} {B : 𝒜₂} (d : ColourComparison R₁ R₂ (c₁.obj A) (c₂.obj B)) :
    Ω.map (kernelMap hΩ l₁ l₂ d) =
      (l₁.letterIso A).inv ≫ d.letter (l₁.obj_eq A) (l₂.obj_eq B) ≫ (l₂.letterIso B).hom :=
  (existsUnique_map_eq hΩ l₁ l₂ (d.isHomLift_letter (l₁.obj_eq A) (l₂.obj_eq B))).choose_spec.1

include hΩ in
/-- Maps of kernels are equal if their sheaves are. -/
theorem map_injective {M N : 𝒟} {f g : M ⟶ N} (h : Ω.map f = Ω.map g) : f = g :=
  (hΩ.existsUnique (hΩ.isHomLift_map g)).unique h rfl

theorem kernelMap_trans {A : 𝒜₁} {B : 𝒜₂} {C : 𝒜₃}
    (d : ColourComparison R₁ R₂ (c₁.obj A) (c₂.obj B))
    (e : ColourComparison R₂ R₃ (c₂.obj B) (c₃.obj C)) :
    kernelMap hΩ l₁ l₃ (d.trans e) = kernelMap hΩ l₁ l₂ d ≫ kernelMap hΩ l₂ l₃ e := by
  refine map_injective hΩ ?_
  rw [Ω.map_comp, map_kernelMap, map_kernelMap, map_kernelMap]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact congrArg (_ ≫ ·) (Category.assoc _ _ _)

theorem kernelMap_ofHom {A B : 𝒜₁} (f : A ⟶ B) :
    kernelMap hΩ l₁ l₁ (.ofHom (c₁.map f) (l₁.isHomLift f)) = 𝒦₁.map f := by
  refine map_injective hΩ ?_
  rw [map_kernelMap]
  exact (Iso.inv_comp_eq _).2 (l₁.iso.hom.naturality f)

end LetterKernels

/-- **Maps of kernels are comparisons of colours.** -/
theorem LetterKernels.bijective_kernelMap {k : Type u} [Field k] [CharZero k] {Q : Type (u + 1)}
    [Category.{u} Q] {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
      (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
    {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
      q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
    (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
      (pullImaged (hlift := hlift) (hfac := hfac)
        (ModuleOperation.toOperation.map o)).IsEquivalence)
    {R₁ : ColourReadings hlift hfac P₁} {R₂ : ColourReadings hlift hfac P₂} (H₁ : R₁.IsRead)
    (H₂ : R₂.IsRead)
    {Ω : 𝒟 ⥤ ((SSet.truncation 2).obj (ImagedTuples hlift hfac
      (mapOperation (heckeMap.{u + 1} n)).toOperationObj)).HomotopyCategory}
    (hΩ : IsKernelFunctor Ω) (l₁ : LetterKernels R₁ c₁ 𝒦₁ Ω) (l₂ : LetterKernels R₂ c₂ 𝒦₂ Ω)
    (A : 𝒜₁) (B : 𝒜₂) : Function.Bijective
      (kernelMap hΩ l₁ l₂ : ColourComparison R₁ R₂ (c₁.obj A) (c₂.obj B) → _) := by
  have key {f : R₁.letter (l₁.obj_eq A) ⟶ R₂.letter (l₂.obj_eq B)}
      (hf : (imagedIndex hlift hfac _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) f) :=
    ColourComparison.existsUnique_of_letter hE H₁ H₂ (l₁.obj_eq A) (l₂.obj_eq B) (f := f)
      ((part_single_eq (toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl)).symm ▸ hf)
  refine ⟨fun d e h => ?_, fun g => ?_⟩
  · have h' := (map_kernelMap hΩ l₁ l₂ d).symm.trans ((congrArg Ω.map h).trans
      (map_kernelMap hΩ l₁ l₂ e))
    refine (key (e.isHomLift_letter (l₁.obj_eq A) (l₂.obj_eq B))).unique ?_ rfl
    exact (cancel_mono _).1 ((cancel_epi _).1 h')
  · have h₁ : (imagedIndex hlift hfac _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (l₁.letterIso A).hom :=
      l₁.isHomLift_iso A
    have h₂ : (imagedIndex hlift hfac _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (l₂.letterIso B).hom :=
      l₂.isHomLift_iso B
    have h₂' := IsHomLift.lift_id_inv (imagedIndex hlift hfac _) (FinPtd.of.{u + 1} 1)
      (l₂.letterIso B)
    have := hΩ.isHomLift_map g
    have h : (imagedIndex hlift hfac _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1) ≫ 𝟙 _ ≫ 𝟙 _)
      ((l₁.letterIso A).hom ≫ Ω.map g ≫ (l₂.letterIso B).inv) := inferInstance
    obtain ⟨d, hd, -⟩ := key (by simpa using h)
    refine ⟨d, map_injective hΩ ?_⟩
    rw [map_kernelMap, hd]
    simp

end SatakeTheory.MainEquivalence

end
