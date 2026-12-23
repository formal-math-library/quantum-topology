import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.RibbonDiagram.Factorization

/-!
# Marked evaluations of ribbon diagrams

Let `I` be an ideal of a ribbon category.  A row of signed colours is admissible when one of
its colours is in `I`.  To a diagram `D` we attach the set `marks θ hI D` of factorizations of
its Reshetikhin–Turaev evaluation through objects of `I`: one cuts `D` along an admissible row
next to one of its elementary graphs.  Any two of them are equivalent
(`RibbonDiagramB.equiv_of_mem_marks`), and this remains true across an isotopy
(`RibbonDiagramB.equiv_of_isotopic`).
-/

universe v u

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

section Adm

variable {C : Type u} [Category.{v} C]

/-- A row of signed colours is admissible for a class `I` of objects when one of its colours
belongs to `I`. -/
def Adm (I : ObjectProperty C) : FreeMonoidalCategory (C × Bool) → Prop
  | FreeMonoidalCategory.of p => I p.1
  | FreeMonoidalCategory.unit => False
  | FreeMonoidalCategory.tensor X Y => Adm I X ∨ Adm I Y

@[simp] theorem adm_of (I : ObjectProperty C) (p : C × Bool) :
    Adm I (FreeMonoidalCategory.of p) ↔ I p.1 := Iff.rfl

@[simp] theorem adm_unit (I : ObjectProperty C) :
    Adm I (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ↔ False := Iff.rfl

@[simp] theorem adm_unit' (I : ObjectProperty C) :
    Adm I (𝟙_ (FreeMonoidalCategory (C × Bool))) ↔ False := Iff.rfl

@[simp] theorem adm_tensor (I : ObjectProperty C) (X Y : FreeMonoidalCategory (C × Bool)) :
    Adm I (X.tensor Y) ↔ Adm I X ∨ Adm I Y := Iff.rfl

@[simp] theorem adm_tensorObj (I : ObjectProperty C) (X Y : FreeMonoidalCategory (C × Bool)) :
    Adm I (X ⊗ Y) ↔ Adm I X ∨ Adm I Y := Iff.rfl

/-- Rows that differ by a rebracketing are admissible together. -/
theorem adm_iff_of_hom (I : ObjectProperty C) {X Y : FreeMonoidalCategory (C × Bool)}
    (s : X ⟶ Y) : Adm I X ↔ Adm I Y := by
  induction s using Quotient.inductionOn with
  | _ s =>
    induction s with
    | id X => exact Iff.rfl
    | α_hom X Y Z => exact or_assoc
    | α_inv X Y Z => exact or_assoc.symm
    | l_hom X => exact Iff.of_eq (false_or _)
    | l_inv X => exact (Iff.of_eq (false_or _)).symm
    | ρ_hom X => exact Iff.of_eq (or_false _)
    | ρ_inv X => exact (Iff.of_eq (or_false _)).symm
    | comp f g ihf ihg => exact ihf.trans ihg
    | whiskerLeft X f ih => exact or_congr Iff.rfl ih
    | whiskerRight f Y ih => exact or_congr ih Iff.rfl
    | tensor f g ihf ihg => exact or_congr ihf ihg

end Adm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {I : ObjectProperty C}

/-- An ideal of a monoidal category with duals contains the duals of its objects. -/
theorem ideal_rightDual (hI : ModifiedTrace.IsIdeal I) {V : C} (h : I V) : I Vᘁ := by
  have h' : I (Vᘁ ⊗ (V ⊗ Vᘁ)) := (hI.2 _ _ ((hI.2 _ Vᘁ h).1)).2
  refine hI.1.of_retract (Y := Vᘁ ⊗ (V ⊗ Vᘁ)) ?_ h'
  refine ⟨(ρ_ _).inv ≫ Vᘁ ◁ η_ V Vᘁ, (α_ _ _ _).inv ≫ ε_ V Vᘁ ▷ Vᘁ ≫ (λ_ _).hom, ?_⟩
  have := ExactPairing.coevaluation_evaluation V Vᘁ
  simp only [Category.assoc]
  rw [reassoc_of% this]
  simp

/-- The object attached to an admissible row is in the ideal. -/
theorem mem_obj_of_adm (hI : ModifiedTrace.IsIdeal I) :
    ∀ {X : FreeMonoidalCategory (C × Bool)}, Adm I X → I (obj X)
  | FreeMonoidalCategory.of (_, true), h => h
  | FreeMonoidalCategory.of (_, false), h => ideal_rightDual hI h
  | FreeMonoidalCategory.unit, h => h.elim
  | FreeMonoidalCategory.tensor X Y, h =>
    h.elim (fun h => (hI.2 _ (obj Y) (mem_obj_of_adm hI h)).1)
      (fun h => (hI.2 _ (obj X) (mem_obj_of_adm hI h)).2)

/-- Two factorizations of the same morphism between the objects attached to two rows, one of
which is admissible, are equivalent. -/
theorem equiv_of_adm (hI : ModifiedTrace.IsIdeal I) {X Y : FreeMonoidalCategory (C × Bool)}
    (h : Adm I X ∨ Adm I Y) {φ ψ : Fac I (obj X) (obj Y)} (e : φ.hom = ψ.hom) :
    Fac.Equiv φ ψ :=
  h.elim (fun h => Fac.equiv_of_dom (mem_obj_of_adm hI h) e)
    (fun h => Fac.equiv_of_cod (mem_obj_of_adm hI h) e)

/-- The trivial factorizations of a morphism between the objects attached to two rows. -/
def bdMarks (I : ObjectProperty C) (X Y : FreeMonoidalCategory (C × Bool))
    (f : obj X ⟶ obj Y) : Set (Fac I (obj X) (obj Y)) :=
  {φ | (Adm I X ∧ ∃ h : I (obj X), φ = Fac.ofDom h f) ∨
    (Adm I Y ∧ ∃ h : I (obj Y), φ = Fac.ofCod h f)}

theorem adm_of_mem_bdMarks {X Y : FreeMonoidalCategory (C × Bool)} {f : obj X ⟶ obj Y}
    {φ : Fac I (obj X) (obj Y)} (h : φ ∈ bdMarks I X Y f) : Adm I X ∨ Adm I Y :=
  h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)

theorem hom_of_mem_bdMarks {X Y : FreeMonoidalCategory (C × Bool)} {f : obj X ⟶ obj Y}
    {φ : Fac I (obj X) (obj Y)} (h : φ ∈ bdMarks I X Y f) : φ.hom = f := by
  rcases h with ⟨-, h, rfl⟩ | ⟨-, h, rfl⟩
  · exact Fac.hom_ofDom h f
  · exact Fac.hom_ofCod h f

theorem bdMarks_nonempty (hI : ModifiedTrace.IsIdeal I) {X Y : FreeMonoidalCategory (C × Bool)}
    (f : obj X ⟶ obj Y) (h : Adm I X ∨ Adm I Y) : (bdMarks I X Y f).Nonempty :=
  h.elim (fun h => ⟨_, Or.inl ⟨h, mem_obj_of_adm hI h, rfl⟩⟩)
    (fun h => ⟨_, Or.inr ⟨h, mem_obj_of_adm hI h, rfl⟩⟩)

variable [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) (hI : ModifiedTrace.IsIdeal I)

/-- The marked evaluations of a diagram: the factorizations of its evaluation through objects
of the ideal obtained by cutting the diagram along an admissible row next to one of its
elementary graphs. -/
def marks : {X Y : FreeMonoidalCategory (C × Bool)} → RibbonDiagramB C X Y →
    Set (Fac I (obj X) (obj Y))
  | _, _, RibbonDiagramB.comp f g =>
    (fun φ => φ.postcomp (eval θ g)) '' marks f ∪ (fun φ => φ.precomp (eval θ f)) '' marks g
  | _, _, RibbonDiagramB.tensor f g =>
    (fun φ => φ.tensorR hI (eval θ g)) '' marks f ∪ (fun φ => φ.tensorL hI (eval θ f)) '' marks g
  | X, Y, D => bdMarks I X Y (eval θ D)

/-- Some row next to an elementary graph of the diagram is admissible. -/
def HasAdm (I : ObjectProperty C) : {X Y : FreeMonoidalCategory (C × Bool)} →
    RibbonDiagramB C X Y → Prop
  | _, _, RibbonDiagramB.comp f g => HasAdm I f ∨ HasAdm I g
  | _, _, RibbonDiagramB.tensor f g => HasAdm I f ∨ HasAdm I g
  | X, Y, _ => Adm I X ∨ Adm I Y

theorem mem_marks_comp {X Y Z : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y)
    (g : RibbonDiagramB C Y Z) (φ : Fac I (obj X) (obj Z)) :
    φ ∈ marks θ hI (f.comp g) ↔
      (∃ φ₁ ∈ marks θ hI f, φ₁.postcomp (eval θ g) = φ) ∨
        ∃ φ₂ ∈ marks θ hI g, φ₂.precomp (eval θ f) = φ := Iff.rfl

theorem mem_marks_tensor {X₁ Y₁ X₂ Y₂ : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB C X₁ Y₁) (g : RibbonDiagramB C X₂ Y₂)
    (φ : Fac I (obj (X₁.tensor X₂)) (obj (Y₁.tensor Y₂))) :
    φ ∈ marks θ hI (f.tensor g) ↔
      (∃ φ₁ ∈ marks θ hI f, φ₁.tensorR hI (eval θ g) = φ) ∨
        ∃ φ₂ ∈ marks θ hI g, φ₂.tensorL hI (eval θ f) = φ := Iff.rfl

variable {θ hI}

/-- Every marked evaluation of a diagram factorizes its evaluation. -/
theorem hom_of_mem_marks {X Y : FreeMonoidalCategory (C × Bool)} {D : RibbonDiagramB C X Y}
    {φ : Fac I (obj X) (obj Y)} (h : φ ∈ marks θ hI D) : φ.hom = eval θ D := by
  induction D with
  | comp f g ihf ihg =>
    rcases h with ⟨φ₁, h₁, rfl⟩ | ⟨φ₂, h₂, rfl⟩
    · exact (Fac.hom_postcomp φ₁ (eval θ g)).trans (congrArg (· ≫ eval θ g) (ihf h₁))
    · exact (Fac.hom_precomp (eval θ f) φ₂).trans (congrArg (eval θ f ≫ ·) (ihg h₂))
  | tensor f g ihf ihg =>
    rcases h with ⟨φ₁, h₁, rfl⟩ | ⟨φ₂, h₂, rfl⟩
    · exact (Fac.hom_tensorR hI φ₁ (eval θ g)).trans (congrArg (· ⊗ₘ eval θ g) (ihf h₁))
    · exact (Fac.hom_tensorL hI (eval θ f) φ₂).trans (congrArg (eval θ f ⊗ₘ ·) (ihg h₂))
  | _ => exact hom_of_mem_bdMarks h

/-- A diagram has a marked evaluation exactly when a row next to one of its elementary graphs
is admissible. -/
theorem marks_nonempty_iff {X Y : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y) :
    (marks θ hI D).Nonempty ↔ HasAdm I D := by
  induction D with
  | comp f g ihf ihg =>
    rw [HasAdm, ← ihf, ← ihg]
    constructor
    · rintro ⟨φ, ⟨φ₁, h₁, rfl⟩ | ⟨φ₂, h₂, rfl⟩⟩
      · exact Or.inl ⟨_, h₁⟩
      · exact Or.inr ⟨_, h₂⟩
    · rintro (⟨φ₁, h₁⟩ | ⟨φ₂, h₂⟩)
      · exact ⟨_, Or.inl ⟨φ₁, h₁, rfl⟩⟩
      · exact ⟨_, Or.inr ⟨φ₂, h₂, rfl⟩⟩
  | tensor f g ihf ihg =>
    rw [HasAdm, ← ihf, ← ihg]
    constructor
    · rintro ⟨φ, ⟨φ₁, h₁, rfl⟩ | ⟨φ₂, h₂, rfl⟩⟩
      · exact Or.inl ⟨_, h₁⟩
      · exact Or.inr ⟨_, h₂⟩
    · rintro (⟨φ₁, h₁⟩ | ⟨φ₂, h₂⟩)
      · exact ⟨_, Or.inl ⟨φ₁, h₁, rfl⟩⟩
      · exact ⟨_, Or.inr ⟨φ₂, h₂, rfl⟩⟩
  | _ => exact ⟨fun ⟨_, h⟩ => adm_of_mem_bdMarks h, bdMarks_nonempty hI _⟩

omit [BraidedCategory C] in
/-- A diagram with an admissible source or target row has an admissible row next to one of
its elementary graphs. -/
theorem hasAdm_of_adm {X Y : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y)
    (h : Adm I X ∨ Adm I Y) : HasAdm I D := by
  induction D with
  | comp f g ihf ihg =>
    exact h.elim (fun h => Or.inl (ihf (Or.inl h))) (fun h => Or.inr (ihg (Or.inr h)))
  | tensor f g ihf ihg =>
    rcases h with (h | h) | (h | h)
    · exact Or.inl (ihf (Or.inl h))
    · exact Or.inr (ihg (Or.inl h))
    · exact Or.inl (ihf (Or.inr h))
    · exact Or.inr (ihg (Or.inr h))
  | _ => exact h

/-- Marked evaluations of two composites are pairwise equivalent as soon as this holds for
the factors and the factors have the same evaluations. -/
theorem equiv_of_mem_marks_comp {X Y Z : FreeMonoidalCategory (C × Bool)}
    {f f' : RibbonDiagramB C X Y} {g g' : RibbonDiagramB C Y Z} (ef : eval θ f = eval θ f')
    (eg : eval θ g = eval θ g')
    (hf : ∀ φ ∈ marks θ hI f, ∀ ψ ∈ marks θ hI f', Fac.Equiv φ ψ)
    (hg : ∀ φ ∈ marks θ hI g, ∀ ψ ∈ marks θ hI g', Fac.Equiv φ ψ) :
    ∀ φ ∈ marks θ hI (f.comp g), ∀ ψ ∈ marks θ hI (f'.comp g'), Fac.Equiv φ ψ := by
  rintro φ (⟨φ₁, h₁, rfl⟩ | ⟨φ₂, h₂, rfl⟩) ψ (⟨ψ₁, k₁, rfl⟩ | ⟨ψ₂, k₂, rfl⟩)
  · exact eg ▸ (hf φ₁ h₁ ψ₁ k₁).postcomp (eval θ g)
  · have := (Fac.rel_postcomp_precomp φ₁ ψ₂).equiv
    rw [hom_of_mem_marks h₁, hom_of_mem_marks k₂, ← eg, ef] at this
    exact this
  · have := (Fac.rel_postcomp_precomp ψ₁ φ₂).equiv.symm
    rw [hom_of_mem_marks k₁, hom_of_mem_marks h₂, ← ef, eg] at this
    exact this
  · exact ef ▸ (hg φ₂ h₂ ψ₂ k₂).precomp (eval θ f)

/-- Marked evaluations of two juxtapositions are pairwise equivalent as soon as this holds for
the factors and the factors have the same evaluations. -/
theorem equiv_of_mem_marks_tensor {X₁ Y₁ X₂ Y₂ : FreeMonoidalCategory (C × Bool)}
    {f f' : RibbonDiagramB C X₁ Y₁} {g g' : RibbonDiagramB C X₂ Y₂} (ef : eval θ f = eval θ f')
    (eg : eval θ g = eval θ g')
    (hf : ∀ φ ∈ marks θ hI f, ∀ ψ ∈ marks θ hI f', Fac.Equiv φ ψ)
    (hg : ∀ φ ∈ marks θ hI g, ∀ ψ ∈ marks θ hI g', Fac.Equiv φ ψ) :
    ∀ φ ∈ marks θ hI (f.tensor g), ∀ ψ ∈ marks θ hI (f'.tensor g'), Fac.Equiv φ ψ := by
  rintro φ (⟨φ₁, h₁, rfl⟩ | ⟨φ₂, h₂, rfl⟩) ψ (⟨ψ₁, k₁, rfl⟩ | ⟨ψ₂, k₂, rfl⟩)
  · exact eg ▸ (hf φ₁ h₁ ψ₁ k₁).tensorR hI (eval θ g)
  · have := Fac.equiv_tensorR_tensorL hI φ₁ ψ₂
    rw [hom_of_mem_marks h₁, hom_of_mem_marks k₂, ← eg, ef] at this
    exact this
  · have := (Fac.equiv_tensorR_tensorL hI ψ₁ φ₂).symm
    rw [hom_of_mem_marks k₁, hom_of_mem_marks h₂, ← ef, eg] at this
    exact this
  · exact ef ▸ (hg φ₂ h₂ ψ₂ k₂).tensorL hI (eval θ f)

/-- Any two marked evaluations of a diagram are equivalent. -/
theorem equiv_of_mem_marks {X Y : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y) :
    ∀ φ ∈ marks θ hI D, ∀ ψ ∈ marks θ hI D, Fac.Equiv φ ψ := by
  induction D with
  | comp f g ihf ihg => exact equiv_of_mem_marks_comp rfl rfl ihf ihg
  | tensor f g ihf ihg => exact equiv_of_mem_marks_tensor rfl rfl ihf ihg
  | _ =>
    intro φ hφ ψ hψ
    exact equiv_of_adm hI (adm_of_mem_bdMarks hφ)
      ((hom_of_mem_bdMarks hφ).trans (hom_of_mem_bdMarks hψ).symm)

section HasAdmLemmas

omit [BraidedCategory C]

variable (I)

theorem hasAdm_comp {X Y Z : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y)
    (g : RibbonDiagramB C Y Z) : HasAdm I (f.comp g) ↔ HasAdm I f ∨ HasAdm I g := Iff.rfl

theorem hasAdm_tensor {X₁ Y₁ X₂ Y₂ : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB C X₁ Y₁) (g : RibbonDiagramB C X₂ Y₂) :
    HasAdm I (f.tensor g) ↔ HasAdm I f ∨ HasAdm I g := Iff.rfl

theorem hasAdm_id (X : FreeMonoidalCategory (C × Bool)) :
    HasAdm I (RibbonDiagramB.id X) ↔ Adm I X ∨ Adm I X := Iff.rfl

theorem hasAdm_struct {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    HasAdm I (RibbonDiagramB.struct s) ↔ Adm I X ∨ Adm I Y := Iff.rfl

theorem hasAdm_crossing (X Y : FreeMonoidalCategory (C × Bool)) :
    HasAdm I (RibbonDiagramB.crossing X Y) ↔ Adm I (X.tensor Y) ∨ Adm I (Y.tensor X) := Iff.rfl

theorem hasAdm_crossingInv (X Y : FreeMonoidalCategory (C × Bool)) :
    HasAdm I (RibbonDiagramB.crossingInv X Y) ↔ Adm I (Y.tensor X) ∨ Adm I (X.tensor Y) :=
  Iff.rfl

theorem hasAdm_twist (X : FreeMonoidalCategory (C × Bool)) :
    HasAdm I (RibbonDiagramB.twist X) ↔ Adm I X ∨ Adm I X := Iff.rfl

theorem hasAdm_twistInv (X : FreeMonoidalCategory (C × Bool)) :
    HasAdm I (RibbonDiagramB.twistInv X) ↔ Adm I X ∨ Adm I X := Iff.rfl

theorem hasAdm_cup (V : C) : HasAdm I (RibbonDiagramB.cup V) ↔ False ∨ (I V ∨ I V) := Iff.rfl

theorem hasAdm_cap (V : C) : HasAdm I (RibbonDiagramB.cap V) ↔ (I V ∨ I V) ∨ False := Iff.rfl

theorem hasAdm_coupon (X Y : FreeMonoidalCategory (C × Bool)) (f : obj X ⟶ obj Y) :
    HasAdm I (RibbonDiagramB.coupon X Y f) ↔ Adm I X ∨ Adm I Y := Iff.rfl

end HasAdmLemmas

omit [BraidedCategory C] in
theorem hasAdm_of_adm_dom {X Y : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y)
    (h : Adm I X) : HasAdm I D := hasAdm_of_adm D (Or.inl h)

omit [BraidedCategory C] in
theorem hasAdm_of_adm_cod {X Y : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y)
    (h : Adm I Y) : HasAdm I D := hasAdm_of_adm D (Or.inr h)

omit [BraidedCategory C] in
/-- Isotopic diagrams have admissible rows together. -/
theorem hasAdm_iff_of_isotopic {X Y : FreeMonoidalCategory (C × Bool)}
    {D D' : RibbonDiagramB C X Y} (h : IsotopicB D D') : HasAdm I D ↔ HasAdm I D' := by
  induction h with
  | refl f => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂
  | tensor _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂
  | id_comp f =>
    have := hasAdm_of_adm_dom (I := I) f
    simp only [hasAdm_comp, hasAdm_id]; grind
  | comp_id f =>
    have := hasAdm_of_adm_cod (I := I) f
    simp only [hasAdm_comp, hasAdm_id]; grind
  | assoc f g h => simp only [hasAdm_comp]; grind
  | tensor_id X Y => simp only [hasAdm_tensor, hasAdm_id, adm_tensor]; grind
  | tensor_comp f₁ g₁ f₂ g₂ => simp only [hasAdm_comp, hasAdm_tensor]; grind
  | struct_id X => exact Iff.rfl
  | struct_comp s s' =>
    have := adm_iff_of_hom I s
    simp only [hasAdm_comp, hasAdm_struct]; grind
  | struct_tensor s s' =>
    simp only [hasAdm_tensor, hasAdm_struct, adm_tensorObj]; grind
  | alpha_naturality f g h =>
    have hf := hasAdm_of_adm_dom (I := I) f
    have hg := hasAdm_of_adm_dom (I := I) g
    have hh := hasAdm_of_adm_dom (I := I) h
    have hf' := hasAdm_of_adm_cod (I := I) f
    have hg' := hasAdm_of_adm_cod (I := I) g
    have hh' := hasAdm_of_adm_cod (I := I) h
    simp only [hasAdm_comp, hasAdm_tensor, hasAdm_struct, adm_tensor, adm_tensorObj]; grind
  | lambda_naturality f =>
    have hf := hasAdm_of_adm_dom (I := I) f
    have hf' := hasAdm_of_adm_cod (I := I) f
    simp only [hasAdm_comp, hasAdm_tensor, hasAdm_struct, hasAdm_id, adm_tensor,
      adm_unit]
    grind
  | rho_naturality f =>
    have hf := hasAdm_of_adm_dom (I := I) f
    have hf' := hasAdm_of_adm_cod (I := I) f
    simp only [hasAdm_comp, hasAdm_tensor, hasAdm_struct, hasAdm_id, adm_tensor,
      adm_unit]
    grind
  | coupon_struct s f s' =>
    have := adm_iff_of_hom I s
    have := adm_iff_of_hom I s'
    simp only [hasAdm_comp, hasAdm_struct, hasAdm_coupon]; grind
  | crossing_crossingInv X Y =>
    simp only [hasAdm_comp, hasAdm_crossing, hasAdm_crossingInv, hasAdm_id, adm_tensor]; grind
  | crossingInv_crossing X Y =>
    simp only [hasAdm_comp, hasAdm_crossing, hasAdm_crossingInv, hasAdm_id, adm_tensor]; grind
  | crossing_naturality f g =>
    have hf := hasAdm_of_adm_dom (I := I) f
    have hg := hasAdm_of_adm_dom (I := I) g
    have hf' := hasAdm_of_adm_cod (I := I) f
    have hg' := hasAdm_of_adm_cod (I := I) g
    simp only [hasAdm_comp, hasAdm_tensor, hasAdm_crossing, adm_tensor]; grind
  | hexagon_forward X Y Z =>
    simp only [hasAdm_comp, hasAdm_tensor, hasAdm_struct, hasAdm_crossing, hasAdm_id,
      adm_tensor, adm_tensorObj]
    grind
  | hexagon_reverse X Y Z =>
    simp only [hasAdm_comp, hasAdm_tensor, hasAdm_struct, hasAdm_crossing, hasAdm_id,
      adm_tensor, adm_tensorObj]
    grind
  | twist_twistInv X => simp only [hasAdm_comp, hasAdm_twist, hasAdm_twistInv, hasAdm_id]; grind
  | twistInv_twist X => simp only [hasAdm_comp, hasAdm_twist, hasAdm_twistInv, hasAdm_id]; grind
  | twist_naturality f =>
    have hf := hasAdm_of_adm_dom (I := I) f
    have hf' := hasAdm_of_adm_cod (I := I) f
    simp only [hasAdm_comp, hasAdm_twist]; grind
  | twist_tensor X Y =>
    simp only [hasAdm_comp, hasAdm_tensor, hasAdm_twist, hasAdm_crossing, adm_tensor]; grind
  | cup_cap V =>
    simp only [hasAdm_comp, hasAdm_tensor, hasAdm_struct, hasAdm_id, hasAdm_cup, hasAdm_cap,
      adm_tensor, adm_tensorObj, adm_unit, adm_of]
    grind
  | cap_cup V =>
    simp only [hasAdm_comp, hasAdm_tensor, hasAdm_struct, hasAdm_id, hasAdm_cup, hasAdm_cap,
      adm_tensor, adm_tensorObj, adm_unit, adm_of]
    grind
  | twist_cup V =>
    simp only [hasAdm_comp, hasAdm_tensor, hasAdm_twist, hasAdm_id, hasAdm_cup, adm_of]

/-- Reduction of the comparison of the marked evaluations of two isotopic diagrams to the case
where neither the source nor the target row is admissible. -/
theorem equiv_of_isotopic_aux (hθ : TensorCat.IsRibbon θ)
    {X Y : FreeMonoidalCategory (C × Bool)} {D D' : RibbonDiagramB C X Y} (h : IsotopicB D D')
    (hB : ∀ φ ∈ marks θ hI D, (Adm I X ∨ Adm I Y) ∨ ∃ χ ∈ marks θ hI D', Fac.Equiv φ χ) :
    ∀ φ ∈ marks θ hI D, ∀ ψ ∈ marks θ hI D', Fac.Equiv φ ψ := by
  intro φ hφ ψ hψ
  rcases hB φ hφ with hA | ⟨χ, hχ, e⟩
  · exact equiv_of_adm hI hA ((hom_of_mem_marks hφ).trans
      ((eval_eq_of_isotopic hθ h).trans (hom_of_mem_marks hψ).symm))
  · exact e.trans (equiv_of_mem_marks D' χ hχ ψ hψ)

theorem fac_id_comp {X Y : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y) :
    ∀ φ ∈ marks θ hI ((RibbonDiagramB.id X).comp f),
      (Adm I X ∨ Adm I Y) ∨ ∃ χ ∈ marks θ hI f, Fac.Equiv φ χ := by
  rintro φ (⟨φ₀, h₀, rfl⟩ | ⟨φ₁, h₁, rfl⟩)
  · exact Or.inl (Or.inl ((adm_of_mem_bdMarks h₀).elim _root_.id _root_.id))
  · refine Or.inr ⟨φ₁, h₁, Fac.Equiv.of_hom (𝟙 _) ?_ ?_⟩
    · exact (Category.comp_id _).trans (Category.id_comp _)
    · exact Category.id_comp _

theorem fac_comp_id {X Y : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y) :
    ∀ φ ∈ marks θ hI (f.comp (RibbonDiagramB.id Y)),
      (Adm I X ∨ Adm I Y) ∨ ∃ χ ∈ marks θ hI f, Fac.Equiv φ χ := by
  rintro φ (⟨φ₁, h₁, rfl⟩ | ⟨φ₀, h₀, rfl⟩)
  · refine Or.inr ⟨φ₁, h₁, Fac.Equiv.of_hom (𝟙 _) ?_ ?_⟩
    · exact Category.comp_id _
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact Or.inl (Or.inr ((adm_of_mem_bdMarks h₀).elim _root_.id _root_.id))

theorem fac_assoc {W X Y Z : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C W X)
    (g : RibbonDiagramB C X Y) (h : RibbonDiagramB C Y Z) :
    ∀ φ ∈ marks θ hI ((f.comp g).comp h),
      (Adm I W ∨ Adm I Z) ∨ ∃ χ ∈ marks θ hI (f.comp (g.comp h)), Fac.Equiv φ χ := by
  rintro φ (⟨φ', (⟨φ₁, h₁, rfl⟩ | ⟨φ₂, h₂, rfl⟩), rfl⟩ | ⟨φ₃, h₃, rfl⟩)
  · refine Or.inr ⟨φ₁.postcomp (eval θ (g.comp h)), Or.inl ⟨φ₁, h₁, rfl⟩,
      Fac.Equiv.of_hom (𝟙 _) ?_ ?_⟩
    · exact Category.comp_id _
    · exact (Category.id_comp _).trans (Category.assoc _ _ _).symm
  · exact Or.inr ⟨(φ₂.postcomp (eval θ h)).precomp (eval θ f),
      Or.inr ⟨φ₂.postcomp (eval θ h), Or.inl ⟨φ₂, h₂, rfl⟩, rfl⟩, Fac.Equiv.refl _⟩
  · refine Or.inr ⟨(φ₃.precomp (eval θ g)).precomp (eval θ f),
      Or.inr ⟨φ₃.precomp (eval θ g), Or.inr ⟨φ₃, h₃, rfl⟩, rfl⟩, Fac.Equiv.of_hom (𝟙 _) ?_ ?_⟩
    · exact (Category.comp_id _).trans (Category.assoc _ _ _)
    · exact Category.id_comp _

theorem fac_tensor_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : FreeMonoidalCategory (C × Bool)}
    (f₁ : RibbonDiagramB C X₁ Y₁) (g₁ : RibbonDiagramB C Y₁ Z₁)
    (f₂ : RibbonDiagramB C X₂ Y₂) (g₂ : RibbonDiagramB C Y₂ Z₂) :
    ∀ φ ∈ marks θ hI ((f₁.comp g₁).tensor (f₂.comp g₂)),
      (Adm I (X₁.tensor X₂) ∨ Adm I (Z₁.tensor Z₂)) ∨
        ∃ χ ∈ marks θ hI ((f₁.tensor f₂).comp (g₁.tensor g₂)), Fac.Equiv φ χ := by
  rintro φ (⟨φ', (⟨φ₁, h₁, rfl⟩ | ⟨φ₂, h₂, rfl⟩), rfl⟩ |
    ⟨φ', (⟨φ₃, h₃, rfl⟩ | ⟨φ₄, h₄, rfl⟩), rfl⟩)
  · refine Or.inr ⟨(φ₁.tensorR hI (eval θ f₂)).postcomp (eval θ (g₁.tensor g₂)),
      Or.inl ⟨φ₁.tensorR hI (eval θ f₂), Or.inl ⟨φ₁, h₁, rfl⟩, rfl⟩,
      Fac.Equiv.of_hom (𝟙 _) ?_ ?_⟩
    · exact Category.comp_id _
    · exact (Category.id_comp _).trans (tensorHom_comp_tensorHom _ _ _ _)
  · refine Or.inr ⟨(φ₂.tensorR hI (eval θ g₂)).precomp (eval θ (f₁.tensor f₂)),
      Or.inr ⟨φ₂.tensorR hI (eval θ g₂), Or.inl ⟨φ₂, h₂, rfl⟩, rfl⟩,
      Fac.Equiv.of_hom (φ₂.mid ◁ eval θ f₂) ?_ ?_⟩
    · show (eval θ f₁ ≫ φ₂.inc) ▷ obj X₂ ≫ φ₂.mid ◁ eval θ f₂ =
        (eval θ f₁ ⊗ₘ eval θ f₂) ≫ φ₂.inc ▷ obj Y₂
      rw [← tensorHom_def, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    · show φ₂.mid ◁ eval θ f₂ ≫ (φ₂.proj ⊗ₘ eval θ g₂) = φ₂.proj ⊗ₘ (eval θ f₂ ≫ eval θ g₂)
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  · refine Or.inr ⟨(φ₃.tensorL hI (eval θ f₁)).postcomp (eval θ (g₁.tensor g₂)),
      Or.inl ⟨φ₃.tensorL hI (eval θ f₁), Or.inr ⟨φ₃, h₃, rfl⟩, rfl⟩,
      Fac.Equiv.of_hom (𝟙 _) ?_ ?_⟩
    · exact Category.comp_id _
    · exact (Category.id_comp _).trans (tensorHom_comp_tensorHom _ _ _ _)
  · refine Or.inr ⟨(φ₄.tensorL hI (eval θ g₁)).precomp (eval θ (f₁.tensor f₂)),
      Or.inr ⟨φ₄.tensorL hI (eval θ g₁), Or.inr ⟨φ₄, h₄, rfl⟩, rfl⟩,
      Fac.Equiv.of_hom (eval θ f₁ ▷ φ₄.mid) ?_ ?_⟩
    · show obj X₁ ◁ (eval θ f₂ ≫ φ₄.inc) ≫ eval θ f₁ ▷ φ₄.mid =
        (eval θ f₁ ⊗ₘ eval θ f₂) ≫ obj Y₁ ◁ φ₄.inc
      rw [← tensorHom_def', ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    · show eval θ f₁ ▷ φ₄.mid ≫ (eval θ g₁ ⊗ₘ φ₄.proj) = (eval θ f₁ ≫ eval θ g₁) ⊗ₘ φ₄.proj
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]

theorem fac_alpha_naturality {X₁ Y₁ X₂ Y₂ X₃ Y₃ : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB C X₁ Y₁) (g : RibbonDiagramB C X₂ Y₂) (h : RibbonDiagramB C X₃ Y₃) :
    ∀ φ ∈ marks θ hI
        (((f.tensor g).tensor h).comp (RibbonDiagramB.struct (α_ Y₁ Y₂ Y₃).hom)),
      (Adm I ((X₁.tensor X₂).tensor X₃) ∨ Adm I (Y₁.tensor (Y₂.tensor Y₃))) ∨
        ∃ χ ∈ marks θ hI ((RibbonDiagramB.struct (α_ X₁ X₂ X₃).hom).comp
          (f.tensor (g.tensor h))), Fac.Equiv φ χ := by
  rintro φ (⟨φ', (⟨φ'', (⟨φ₁, h₁, rfl⟩ | ⟨φ₂, h₂, rfl⟩), rfl⟩ | ⟨φ₃, h₃, rfl⟩), rfl⟩ |
    ⟨φ₀, h₀, rfl⟩)
  · refine Or.inr ⟨(φ₁.tensorR hI (eval θ (g.tensor h))).precomp
        (eval θ (RibbonDiagramB.struct (α_ X₁ X₂ X₃).hom)),
      Or.inr ⟨_, Or.inl ⟨φ₁, h₁, rfl⟩, rfl⟩,
      Fac.Equiv.of_hom (α_ φ₁.mid (obj X₂) (obj X₃)).hom ?_ ?_⟩
    · exact associator_naturality_left _ _ _
    · exact (associator_naturality _ _ _).symm
  · refine Or.inr ⟨((φ₂.tensorR hI (eval θ h)).tensorL hI (eval θ f)).precomp
        (eval θ (RibbonDiagramB.struct (α_ X₁ X₂ X₃).hom)),
      Or.inr ⟨_, Or.inr ⟨_, Or.inl ⟨φ₂, h₂, rfl⟩, rfl⟩, rfl⟩,
      Fac.Equiv.of_hom (α_ (obj X₁) φ₂.mid (obj X₃)).hom ?_ ?_⟩
    · exact associator_naturality_middle _ _ _
    · exact (associator_naturality _ _ _).symm
  · refine Or.inr ⟨((φ₃.tensorL hI (eval θ g)).tensorL hI (eval θ f)).precomp
        (eval θ (RibbonDiagramB.struct (α_ X₁ X₂ X₃).hom)),
      Or.inr ⟨_, Or.inr ⟨_, Or.inr ⟨φ₃, h₃, rfl⟩, rfl⟩, rfl⟩,
      Fac.Equiv.of_hom (α_ (obj X₁) (obj X₂) φ₃.mid).hom ?_ ?_⟩
    · exact associator_naturality_right _ _ _
    · exact (associator_naturality _ _ _).symm
  · refine Or.inl (Or.inr ?_)
    exact (adm_of_mem_bdMarks h₀).elim or_assoc.1 _root_.id

theorem fac_lambda_naturality {X Y : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB C X Y) :
    ∀ φ ∈ marks θ hI (((RibbonDiagramB.id FreeMonoidalCategory.unit).tensor f).comp
        (RibbonDiagramB.struct (λ_ Y).hom)),
      (Adm I (FreeMonoidalCategory.unit.tensor X) ∨ Adm I Y) ∨
        ∃ χ ∈ marks θ hI ((RibbonDiagramB.struct (λ_ X).hom).comp f), Fac.Equiv φ χ := by
  rintro φ (⟨φ', (⟨φ₀, h₀, rfl⟩ | ⟨φ₁, h₁, rfl⟩), rfl⟩ | ⟨φ₀, h₀, rfl⟩)
  · exact ((adm_of_mem_bdMarks h₀).elim _root_.id _root_.id).elim
  · refine Or.inr ⟨φ₁.precomp (eval θ (RibbonDiagramB.struct (λ_ X).hom)),
      Or.inr ⟨φ₁, h₁, rfl⟩, Fac.Equiv.of_hom (λ_ φ₁.mid).hom ?_ ?_⟩
    · exact leftUnitor_naturality _
    · show (λ_ φ₁.mid).hom ≫ φ₁.proj = (𝟙 (𝟙_ C) ⊗ₘ φ₁.proj) ≫ (λ_ (obj Y)).hom
      rw [id_tensorHom, leftUnitor_naturality]
  · exact Or.inl (Or.inr ((adm_of_mem_bdMarks h₀).elim (fun h => h.elim False.elim _root_.id)
      _root_.id))

theorem fac_rho_naturality {X Y : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB C X Y) :
    ∀ φ ∈ marks θ hI ((f.tensor (RibbonDiagramB.id FreeMonoidalCategory.unit)).comp
        (RibbonDiagramB.struct (ρ_ Y).hom)),
      (Adm I (X.tensor FreeMonoidalCategory.unit) ∨ Adm I Y) ∨
        ∃ χ ∈ marks θ hI ((RibbonDiagramB.struct (ρ_ X).hom).comp f), Fac.Equiv φ χ := by
  rintro φ (⟨φ', (⟨φ₁, h₁, rfl⟩ | ⟨φ₀, h₀, rfl⟩), rfl⟩ | ⟨φ₀, h₀, rfl⟩)
  · refine Or.inr ⟨φ₁.precomp (eval θ (RibbonDiagramB.struct (ρ_ X).hom)),
      Or.inr ⟨φ₁, h₁, rfl⟩, Fac.Equiv.of_hom (ρ_ φ₁.mid).hom ?_ ?_⟩
    · exact rightUnitor_naturality _
    · show (ρ_ φ₁.mid).hom ≫ φ₁.proj = (φ₁.proj ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ (obj Y)).hom
      rw [tensorHom_id, rightUnitor_naturality]
  · exact ((adm_of_mem_bdMarks h₀).elim _root_.id _root_.id).elim
  · exact Or.inl (Or.inr ((adm_of_mem_bdMarks h₀).elim (fun h => h.elim _root_.id False.elim)
      _root_.id))

theorem fac_crossing_naturality {X₁ Y₁ X₂ Y₂ : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB C X₁ Y₁) (g : RibbonDiagramB C X₂ Y₂) :
    ∀ φ ∈ marks θ hI ((f.tensor g).comp (RibbonDiagramB.crossing Y₁ Y₂)),
      (Adm I (X₁.tensor X₂) ∨ Adm I (Y₂.tensor Y₁)) ∨
        ∃ χ ∈ marks θ hI ((RibbonDiagramB.crossing X₁ X₂).comp (g.tensor f)),
          Fac.Equiv φ χ := by
  rintro φ (⟨φ', (⟨φ₁, h₁, rfl⟩ | ⟨φ₂, h₂, rfl⟩), rfl⟩ | ⟨φ₀, h₀, rfl⟩)
  · refine Or.inr ⟨(φ₁.tensorL hI (eval θ g)).precomp (eval θ (RibbonDiagramB.crossing X₁ X₂)),
      Or.inr ⟨_, Or.inr ⟨φ₁, h₁, rfl⟩, rfl⟩,
      Fac.Equiv.of_hom (β_ φ₁.mid (obj X₂)).hom ?_ ?_⟩
    · exact BraidedCategory.braiding_naturality_left _ _
    · exact (BraidedCategory.braiding_naturality _ _).symm
  · refine Or.inr ⟨(φ₂.tensorR hI (eval θ f)).precomp (eval θ (RibbonDiagramB.crossing X₁ X₂)),
      Or.inr ⟨_, Or.inl ⟨φ₂, h₂, rfl⟩, rfl⟩,
      Fac.Equiv.of_hom (β_ (obj X₁) φ₂.mid).hom ?_ ?_⟩
    · exact BraidedCategory.braiding_naturality_right _ _
    · exact (BraidedCategory.braiding_naturality _ _).symm
  · exact Or.inl (Or.inr ((adm_of_mem_bdMarks h₀).elim Or.symm _root_.id))

theorem fac_twist_naturality {X Y : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB C X Y) :
    ∀ φ ∈ marks θ hI (f.comp (RibbonDiagramB.twist Y)),
      (Adm I X ∨ Adm I Y) ∨
        ∃ χ ∈ marks θ hI ((RibbonDiagramB.twist X).comp f), Fac.Equiv φ χ := by
  rintro φ (⟨φ₁, h₁, rfl⟩ | ⟨φ₀, h₀, rfl⟩)
  · refine Or.inr ⟨φ₁.precomp (eval θ (RibbonDiagramB.twist X)), Or.inr ⟨φ₁, h₁, rfl⟩,
      Fac.Equiv.of_hom (θ.hom.app φ₁.mid) ?_ ?_⟩
    · exact θ.hom.naturality φ₁.inc
    · exact (θ.hom.naturality φ₁.proj).symm
  · exact Or.inl (Or.inr ((adm_of_mem_bdMarks h₀).elim _root_.id _root_.id))

/-- The comparison of the marked evaluations of two isotopic diagrams when every admissible
row of the first diagram forces its source or target row to be admissible. -/
theorem equiv_of_isotopic_aux' (hθ : TensorCat.IsRibbon θ)
    {X Y : FreeMonoidalCategory (C × Bool)} {D D' : RibbonDiagramB C X Y} (h : IsotopicB D D')
    (hB : HasAdm I D → Adm I X ∨ Adm I Y) :
    ∀ φ ∈ marks θ hI D, ∀ ψ ∈ marks θ hI D', Fac.Equiv φ ψ :=
  equiv_of_isotopic_aux hθ h fun φ hφ => Or.inl (hB ((marks_nonempty_iff D).1 ⟨φ, hφ⟩))

/-- Marked evaluations of isotopic diagrams are equivalent. -/
theorem equiv_of_isotopic (hθ : TensorCat.IsRibbon θ) {X Y : FreeMonoidalCategory (C × Bool)}
    {D D' : RibbonDiagramB C X Y} (h : IsotopicB D D') :
    ∀ φ ∈ marks θ hI D, ∀ ψ ∈ marks θ hI D', Fac.Equiv φ ψ := by
  induction h with
  | refl f => exact equiv_of_mem_marks f
  | symm _ ih => exact fun φ hφ ψ hψ => (ih ψ hψ φ hφ).symm
  | trans h₁ _ ih₁ ih₂ =>
    intro φ hφ ψ hψ
    obtain ⟨χ, hχ⟩ := (marks_nonempty_iff (θ := θ) (hI := hI) _).2
      ((hasAdm_iff_of_isotopic h₁).1 ((marks_nonempty_iff _).1 ⟨φ, hφ⟩))
    exact (ih₁ φ hφ χ hχ).trans (ih₂ χ hχ ψ hψ)
  | comp h₁ h₂ ih₁ ih₂ =>
    exact equiv_of_mem_marks_comp (eval_eq_of_isotopic hθ h₁) (eval_eq_of_isotopic hθ h₂) ih₁ ih₂
  | tensor h₁ h₂ ih₁ ih₂ =>
    exact equiv_of_mem_marks_tensor (eval_eq_of_isotopic hθ h₁) (eval_eq_of_isotopic hθ h₂)
      ih₁ ih₂
  | id_comp f => exact equiv_of_isotopic_aux hθ (IsotopicB.id_comp f) (fac_id_comp f)
  | comp_id f => exact equiv_of_isotopic_aux hθ (IsotopicB.comp_id f) (fac_comp_id f)
  | assoc f g h => exact equiv_of_isotopic_aux hθ (IsotopicB.assoc f g h) (fac_assoc f g h)
  | tensor_id X Y =>
    refine equiv_of_isotopic_aux' hθ (IsotopicB.tensor_id X Y) ?_
    simp only [hasAdm_tensor, hasAdm_id, adm_tensor]; grind
  | tensor_comp f₁ g₁ f₂ g₂ =>
    exact equiv_of_isotopic_aux hθ (IsotopicB.tensor_comp f₁ g₁ f₂ g₂)
      (fac_tensor_comp f₁ g₁ f₂ g₂)
  | struct_id X => exact equiv_of_isotopic_aux' hθ (IsotopicB.struct_id X) _root_.id
  | struct_comp s s' => exact equiv_of_isotopic_aux' hθ (IsotopicB.struct_comp s s') _root_.id
  | struct_tensor s s' =>
    exact equiv_of_isotopic_aux' hθ (IsotopicB.struct_tensor s s') _root_.id
  | alpha_naturality f g h =>
    exact equiv_of_isotopic_aux hθ (IsotopicB.alpha_naturality f g h)
      (fac_alpha_naturality f g h)
  | lambda_naturality f =>
    exact equiv_of_isotopic_aux hθ (IsotopicB.lambda_naturality f) (fac_lambda_naturality f)
  | rho_naturality f =>
    exact equiv_of_isotopic_aux hθ (IsotopicB.rho_naturality f) (fac_rho_naturality f)
  | coupon_struct s f s' =>
    refine equiv_of_isotopic_aux' hθ (IsotopicB.coupon_struct s f s') ?_
    have := adm_iff_of_hom I s
    have := adm_iff_of_hom I s'
    simp only [hasAdm_comp, hasAdm_struct, hasAdm_coupon]; grind
  | crossing_crossingInv X Y =>
    refine equiv_of_isotopic_aux' hθ (IsotopicB.crossing_crossingInv X Y) ?_
    simp only [hasAdm_comp, hasAdm_crossing, hasAdm_crossingInv, adm_tensor]; grind
  | crossingInv_crossing X Y =>
    refine equiv_of_isotopic_aux' hθ (IsotopicB.crossingInv_crossing X Y) ?_
    simp only [hasAdm_comp, hasAdm_crossing, hasAdm_crossingInv, adm_tensor]; grind
  | crossing_naturality f g =>
    exact equiv_of_isotopic_aux hθ (IsotopicB.crossing_naturality f g)
      (fac_crossing_naturality f g)
  | hexagon_forward X Y Z =>
    refine equiv_of_isotopic_aux' hθ (IsotopicB.hexagon_forward X Y Z) ?_
    simp only [hasAdm_comp, hasAdm_struct, hasAdm_crossing,
      adm_tensor, adm_tensorObj]
    grind
  | hexagon_reverse X Y Z =>
    refine equiv_of_isotopic_aux' hθ (IsotopicB.hexagon_reverse X Y Z) ?_
    simp only [hasAdm_comp, hasAdm_struct, hasAdm_crossing,
      adm_tensor, adm_tensorObj]
    grind
  | twist_twistInv X =>
    refine equiv_of_isotopic_aux' hθ (IsotopicB.twist_twistInv X) ?_
    simp only [hasAdm_comp, hasAdm_twist, hasAdm_twistInv]; grind
  | twistInv_twist X =>
    refine equiv_of_isotopic_aux' hθ (IsotopicB.twistInv_twist X) ?_
    simp only [hasAdm_comp, hasAdm_twist, hasAdm_twistInv]; grind
  | twist_naturality f =>
    exact equiv_of_isotopic_aux hθ (IsotopicB.twist_naturality f) (fac_twist_naturality f)
  | twist_tensor X Y => exact equiv_of_isotopic_aux' hθ (IsotopicB.twist_tensor X Y) _root_.id
  | cup_cap V =>
    refine equiv_of_isotopic_aux' hθ (IsotopicB.cup_cap V) ?_
    simp only [hasAdm_comp, hasAdm_tensor, hasAdm_struct, hasAdm_id, hasAdm_cup, hasAdm_cap,
      adm_tensor, adm_tensorObj, adm_unit, adm_of]
    grind
  | cap_cup V =>
    refine equiv_of_isotopic_aux' hθ (IsotopicB.cap_cup V) ?_
    simp only [hasAdm_comp, hasAdm_tensor, hasAdm_struct, hasAdm_id, hasAdm_cup, hasAdm_cap,
      adm_tensor, adm_tensorObj, adm_unit, adm_of]
    grind
  | twist_cup V =>
    refine equiv_of_isotopic_aux' hθ (IsotopicB.twist_cup V) ?_
    simp only [hasAdm_comp, hasAdm_tensor, hasAdm_twist, hasAdm_id, hasAdm_cup, adm_tensor,
      adm_unit, adm_of]
    grind

end RibbonDiagramB
