/-
The cell of alpha induction at a 1-morphism in the opposite endofunctors.
-/
import Canon.HigherFusion.FusionTwo.HalfBraiding
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.Alpha
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.CellLaw
import Canon.Lemmas.TopologicalTheories.Fusion.OppositeEnd.Coherence

/-!
# The cell of alpha induction at a 1-morphism

Given passings of `x` and of `x'`, alpha induction at `f : x ⟶ x'` has a cell over it.

* `FarTopology.Fusion.alphaCell`: the cell.
* `FarTopology.Fusion.alphaCell_app`: its component.
* `FarTopology.Fusion.alphaCell_map₂`, `FarTopology.Fusion.alphaCell_id`,
  `FarTopology.Fusion.alphaCell_comp`: compatibility with 2-morphisms and constraints.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor

/-- A composite of whiskered 2-cells around a middle one, with its 1-morphisms replaced by equal
ones. -/
theorem heq_sandwich {D : Type*} [Bicategory D] {a b c d : D} {r r₀ : a ⟶ b} {l l₀ : c ⟶ d}
    {s s' : a ⟶ c} {t t' : b ⟶ d} (es : s = s') (et : t = t') (A : r₀ ⟶ r) (C : l ⟶ l₀)
    {P : r ≫ t ⟶ s ≫ l} {P' : r ≫ t' ⟶ s' ≫ l} (hP : P ≍ P') :
    A ▷ t ≫ P ≫ s ◁ C ≍ A ▷ t' ≫ P' ≫ s' ◁ C := by
  subst es et
  rw [eq_of_heq hP]

/-- Passing commutes with a 2-morphism, between identity 2-cells. -/
theorem core_cellCompatible {D : Type*} [Bicategory D] {a b c d : D} {J : a ⟶ a} {K : c ⟶ c}
    {af ag : a ⟶ b} {Tf Tg : d ⟶ c} {p t : a ⟶ d} {p' t' : b ⟶ c} (et : p = t) (et' : p' = t')
    (i : J ⟶ 𝟙 a) (j : 𝟙 c ⟶ K) {φ : af ⟶ ag} {ψ : Tf ⟶ Tg} {Pf : af ≫ p' ⟶ p ≫ Tf}
    {Pg : ag ≫ p' ⟶ p ≫ Tg} (hn : φ ▷ p' ≫ Pg = Pf ≫ p ◁ ψ)
    {Df : (J ≫ af) ≫ t' ⟶ t ≫ Tf ≫ K} {Dg : (J ≫ ag) ≫ t' ⟶ t ≫ Tg ≫ K}
    (hf : Df ≍ (i ▷ af ≫ (λ_ af).hom) ▷ p' ≫ Pf ≫ p ◁ ((ρ_ Tf).inv ≫ Tf ◁ j))
    (hg : Dg ≍ (i ▷ ag ≫ (λ_ ag).hom) ▷ p' ≫ Pg ≫ p ◁ ((ρ_ Tg).inv ≫ Tg ◁ j))
    {M₁ : J ⟶ J} {M₂ : K ⟶ K} (h₁ : M₁ = 𝟙 J) (h₂ : M₂ = 𝟙 K) :
    (M₁ ▷ af ≫ J ◁ φ) ▷ t' ≫ Dg = Df ≫ t ◁ (ψ ▷ K ≫ Tg ◁ M₂) := by
  subst et et' h₁ h₂
  rw [eq_of_heq hf, eq_of_heq hg]
  simp only [id_whiskerRight, Category.id_comp, Bicategory.whiskerLeft_id, Category.comp_id]
  calc
    _ = (i ▷ af ≫ (λ_ af).hom) ▷ p' ≫ (φ ▷ p' ≫ Pg) ≫ p ◁ ((ρ_ Tg).inv ≫ Tg ◁ j) := by
      rw [← comp_whiskerRight_assoc, whisker_exchange_assoc, leftUnitor_naturality]
      simp
    _ = _ := by
      rw [hn]
      simp only [Category.assoc, ← Bicategory.whiskerLeft_comp]
      rw [whisker_exchange, ← rightUnitor_inv_naturality_assoc]

/-- Passing an identity is an identity, between identity 2-cells. -/
theorem core_cellId {D : Type*} [Bicategory D] {a c : D} {J af : a ⟶ a} {Tf Ti : c ⟶ c}
    {p t : a ⟶ c} (et : p = t) (i : J ⟶ 𝟙 a) (j : Ti ≅ 𝟙 c) {φ : af ⟶ 𝟙 a} {ψ : Tf ⟶ Ti}
    {P : af ≫ p ⟶ p ≫ Tf} (hn : P ≫ p ◁ (ψ ≫ j.hom) = φ ▷ p ≫ (λ_ p).hom ≫ (ρ_ p).inv)
    {Df : (J ≫ af) ≫ t ⟶ t ≫ Tf ≫ 𝟙 c}
    (hf : Df ≍ (i ▷ af ≫ (λ_ af).hom) ▷ p ≫ P ≫ p ◁ ((ρ_ Tf).inv ≫ Tf ◁ 𝟙 (𝟙 c)))
    {M₁ : J ⟶ J} {M₂ : 𝟙 c ⟶ 𝟙 c} (h₁ : M₁ = 𝟙 J) (h₂ : M₂ = 𝟙 (𝟙 c))
    {R₁ : J ≫ 𝟙 a ⟶ 𝟙 a} {R₂ : 𝟙 c ⟶ Ti ≫ 𝟙 c} (hR₁ : R₁ = (ρ_ J).hom ≫ i)
    (hR₂ : R₂ = j.inv ≫ (ρ_ Ti).inv) :
    (M₁ ▷ af ≫ J ◁ φ) ▷ t ≫ R₁ ▷ t ≫ (λ_ t).hom ≫ (ρ_ t).inv ≫ t ◁ R₂ =
      Df ≫ t ◁ (ψ ▷ 𝟙 c ≫ Ti ◁ M₂) := by
  subst et h₁ h₂ hR₁ hR₂
  rw [eq_of_heq hf]
  simp only [id_whiskerRight, Category.id_comp, Bicategory.whiskerLeft_id, Category.comp_id,
    Category.assoc, ← Bicategory.whiskerLeft_comp, ← rightUnitor_inv_naturality]
  calc
    _ = (i ▷ af ≫ (λ_ af).hom) ▷ p ≫ (φ ▷ p ≫ (λ_ p).hom ≫ (ρ_ p).inv) ≫
          p ◁ (j.inv ≫ (ρ_ Ti).inv) := by
      simp only [Category.assoc]
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
      congr 2
      rw [Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc, unitors_equal,
        ← rightUnitor_naturality]
    _ = _ := by
      rw [← hn]
      simp

/-- Passing a composite is the composite of the passings, between identity 2-cells. -/
theorem core_cellComp {D : Type*} [Bicategory D] {a a' a'' c c' c'' : D} {J : a ⟶ a}
    {J' : a' ⟶ a'} {af : a ⟶ a'} {ag : a' ⟶ a''} {afg : a ⟶ a''} {Tf : c ⟶ c'}
    {Tg : c' ⟶ c''} {Tfg T₀ : c ⟶ c''} {p t : a ⟶ c} {p' t' : a' ⟶ c'} {p'' t'' : a'' ⟶ c''}
    (et : p = t) (et' : p' = t') (et'' : p'' = t'') (i : J ⟶ 𝟙 a) (i' : J' ⟶ 𝟙 a')
    {φ : afg ⟶ af ≫ ag} {ψ : Tfg ⟶ T₀} (μ : T₀ ≅ Tf ≫ Tg)
    {Pfg : afg ≫ p'' ⟶ p ≫ Tfg} {Pf : af ≫ p' ⟶ p ≫ Tf} {Pg : ag ≫ p'' ⟶ p' ≫ Tg}
    (hn : Pfg ≫ p ◁ (ψ ≫ μ.hom) = φ ▷ p'' ≫ (α_ _ _ _).hom ≫ af ◁ Pg ≫ (α_ _ _ _).inv ≫
      Pf ▷ Tg ≫ (α_ _ _ _).hom)
    {Df : (J ≫ af) ≫ t' ⟶ t ≫ Tf ≫ 𝟙 c'} {Dg : (J' ≫ ag) ≫ t'' ⟶ t' ≫ Tg ≫ 𝟙 c''}
    {Dfg : (J ≫ afg) ≫ t'' ⟶ t ≫ Tfg ≫ 𝟙 c''}
    (hf : Df ≍ (i ▷ af ≫ (λ_ af).hom) ▷ p' ≫ Pf ≫ p ◁ ((ρ_ Tf).inv ≫ Tf ◁ 𝟙 (𝟙 c')))
    (hg : Dg ≍ (i' ▷ ag ≫ (λ_ ag).hom) ▷ p'' ≫ Pg ≫ p' ◁ ((ρ_ Tg).inv ≫ Tg ◁ 𝟙 (𝟙 c'')))
    (hfg : Dfg ≍
      (i ▷ afg ≫ (λ_ afg).hom) ▷ p'' ≫ Pfg ≫ p ◁ ((ρ_ Tfg).inv ≫ Tfg ◁ 𝟙 (𝟙 c'')))
    {M₁ : J ⟶ J} {M₂ : 𝟙 c'' ⟶ 𝟙 c''} (h₁ : M₁ = 𝟙 J) (h₂ : M₂ = 𝟙 (𝟙 c''))
    {R : J ≫ af ≫ ag ⟶ (J ≫ af) ≫ J' ≫ ag}
    {L : (Tf ≫ 𝟙 c') ≫ Tg ≫ 𝟙 c'' ⟶ T₀ ≫ 𝟙 c''}
    (hR : R ≫ (i ▷ af ≫ (λ_ af).hom) ▷ (J' ≫ ag) ≫ af ◁ (i' ▷ ag ≫ (λ_ ag).hom) =
      i ▷ (af ≫ ag) ≫ (λ_ _).hom)
    (hL : (ρ_ Tf).inv ▷ Tg ≫ (Tf ≫ 𝟙 c') ◁ (ρ_ Tg).inv ≫ L = μ.inv ≫ (ρ_ T₀).inv) :
    (M₁ ▷ afg ≫ J ◁ φ) ▷ t'' ≫ R ▷ t'' ≫ (α_ _ _ _).hom ≫ (J ≫ af) ◁ Dg ≫ (α_ _ _ _).inv ≫
        Df ▷ (Tg ≫ 𝟙 c'') ≫ (α_ _ _ _).hom ≫ t ◁ L =
      Dfg ≫ t ◁ (ψ ▷ 𝟙 c'' ≫ T₀ ◁ M₂) := by
  subst et et' et'' h₁ h₂
  rw [eq_of_heq hf, eq_of_heq hg, eq_of_heq hfg]
  simp only [id_whiskerRight, Category.id_comp, Bicategory.whiskerLeft_id, Category.comp_id]
  calc
    _ = (J ◁ φ) ▷ p'' ≫
          (R ≫ (i ▷ af ≫ (λ_ af).hom) ▷ (J' ≫ ag) ≫ af ◁ (i' ▷ ag ≫ (λ_ ag).hom)) ▷ p'' ⊗≫
          af ◁ Pg ⊗≫ Pf ▷ Tg ⊗≫
          p ◁ ((ρ_ Tf).inv ▷ Tg ≫ (Tf ≫ 𝟙 c') ◁ (ρ_ Tg).inv ≫ L) := by
      calc
        _ = 𝟙 _ ⊗≫ (J ◁ φ) ▷ p'' ⊗≫ R ▷ p'' ⊗≫
              ((J ≫ af) ◁ ((i' ▷ ag ≫ (λ_ ag).hom) ▷ p'' ≫ Pg ≫ p' ◁ (ρ_ Tg).inv) ≫
                (i ▷ af ≫ (λ_ af).hom) ▷ (p' ≫ Tg ≫ 𝟙 c'')) ⊗≫ Pf ▷ (Tg ≫ 𝟙 c'') ⊗≫
              p ◁ (ρ_ Tf).inv ▷ (Tg ≫ 𝟙 c'') ⊗≫ p ◁ L := by bicategory
        _ = 𝟙 _ ⊗≫ (J ◁ φ) ▷ p'' ⊗≫ R ▷ p'' ⊗≫
              ((i ▷ af ≫ (λ_ af).hom) ▷ ((J' ≫ ag) ≫ p'') ≫
                af ◁ ((i' ▷ ag ≫ (λ_ ag).hom) ▷ p'')) ⊗≫ af ◁ Pg ⊗≫
              ((af ≫ p') ◁ (ρ_ Tg).inv ≫ Pf ▷ (Tg ≫ 𝟙 c'')) ⊗≫
              p ◁ (ρ_ Tf).inv ▷ (Tg ≫ 𝟙 c'') ⊗≫ p ◁ L := by
          rw [whisker_exchange]; bicategory
        _ = 𝟙 _ ⊗≫ (J ◁ φ) ▷ p'' ⊗≫ R ▷ p'' ⊗≫
              ((i ▷ af ≫ (λ_ af).hom) ▷ ((J' ≫ ag) ≫ p'') ≫
                af ◁ ((i' ▷ ag ≫ (λ_ ag).hom) ▷ p'')) ⊗≫ af ◁ Pg ⊗≫ Pf ▷ Tg ⊗≫
              p ◁ (Tf ◁ (ρ_ Tg).inv ≫ (ρ_ Tf).inv ▷ (Tg ≫ 𝟙 c'')) ⊗≫ p ◁ L := by
          rw [whisker_exchange (Pf) (ρ_ Tg).inv]; bicategory
        _ = _ := by rw [whisker_exchange (ρ_ Tf).inv (ρ_ Tg).inv]; bicategory
    _ = 𝟙 _ ⊗≫ (J ◁ φ ≫ i ▷ (af ≫ ag)) ▷ p'' ⊗≫ af ◁ Pg ⊗≫ Pf ▷ Tg ⊗≫
          p ◁ μ.inv ⊗≫ p ◁ (ρ_ T₀).inv := by
      rw [hR, hL]; bicategory
    _ = 𝟙 _ ⊗≫ i ▷ afg ▷ p'' ⊗≫ (φ ▷ p'' ≫ (α_ _ _ _).hom ≫ af ◁ Pg ≫ (α_ _ _ _).inv ≫
          Pf ▷ Tg ≫ (α_ _ _ _).hom) ⊗≫ p ◁ μ.inv ⊗≫ p ◁ (ρ_ T₀).inv := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ i ▷ afg ▷ p'' ⊗≫ Pfg ⊗≫ p ◁ ψ ⊗≫ p ◁ (μ.hom ≫ μ.inv) ⊗≫
          p ◁ (ρ_ T₀).inv := by
      rw [← hn]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The composition constraint of a tensor with an identity on the right, between identity
2-cells. -/
theorem core_rightComp {D : Type*} [Bicategory D] {a a' a'' : D} {J J₂ : a ⟶ a} {J' : a' ⟶ a'}
    {af : a ⟶ a'} {ag : a' ⟶ a''} {i : J ⟶ 𝟙 a} {i' : J' ⟶ 𝟙 a'} {N : J ≫ af ⟶ af ≫ J'}
    {M : J ⟶ J₂} {K : J₂ ⟶ J ≫ J} (hN : N ≫ af ◁ i' = i ▷ af ≫ (λ_ af).hom ≫ (ρ_ af).inv)
    (hu : M ≫ K ≫ i ▷ J ≫ (λ_ J).hom = 𝟙 J) {R : J ≫ af ≫ ag ⟶ (J ≫ af) ≫ J' ≫ ag}
    (hR : R = (M ▷ (af ≫ ag) ≫ J₂ ◁ 𝟙 (af ≫ ag)) ≫ K ▷ (af ≫ ag) ≫ (α_ _ _ _).hom ≫
      J ◁ ((α_ _ _ _).inv ≫ N ▷ ag ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) :
    R ≫ (i ▷ af ≫ (λ_ af).hom) ▷ (J' ≫ ag) ≫ af ◁ (i' ▷ ag ≫ (λ_ ag).hom) =
      i ▷ (af ≫ ag) ≫ (λ_ _).hom := by
  subst hR
  calc
    _ = 𝟙 _ ⊗≫ (M ≫ K) ▷ (af ≫ ag) ⊗≫ (J ◁ N ≫ i ▷ (af ≫ J')) ▷ ag ⊗≫
          af ◁ i' ▷ ag ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (M ≫ K ≫ i ▷ J ≫ (λ_ J).hom) ▷ (af ≫ ag) ⊗≫ (N ≫ af ◁ i') ▷ ag ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [hu, hN]; bicategory

/-- The inverse composition constraint of a tensor with an identity on the left, between identity
2-cells. -/
theorem core_leftComp {D : Type*} [Bicategory D] {c c' c'' : D} {Tf : c ⟶ c'} {Tg : c' ⟶ c''}
    {T₀ : c ⟶ c''} (μ : T₀ ≅ Tf ≫ Tg) {M : T₀ ⟶ T₀} (hM : M = 𝟙 T₀)
    {Lh : T₀ ≫ 𝟙 c'' ⟶ (Tf ≫ 𝟙 c') ≫ Tg ≫ 𝟙 c''} {L : (Tf ≫ 𝟙 c') ≫ Tg ≫ 𝟙 c'' ⟶ T₀ ≫ 𝟙 c''}
    (hLh : Lh = (M ▷ 𝟙 c'' ≫ T₀ ◁ (ρ_ (𝟙 c'')).inv) ≫ μ.hom ▷ (𝟙 c'' ≫ 𝟙 c'') ≫
      (α_ _ _ _).hom ≫ Tf ◁ ((α_ _ _ _).inv ≫ ((ρ_ Tg).hom ≫ (λ_ Tg).inv) ▷ 𝟙 c'' ≫
        (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) (hL : Lh ≫ L = 𝟙 _) :
    (ρ_ Tf).inv ▷ Tg ≫ (Tf ≫ 𝟙 c') ◁ (ρ_ Tg).inv ≫ L = μ.inv ≫ (ρ_ T₀).inv := by
  have h : (ρ_ T₀).inv ≫ Lh = μ.hom ≫ (ρ_ Tf).inv ▷ Tg ≫ (Tf ≫ 𝟙 c') ◁ (ρ_ Tg).inv := by
    subst hM hLh
    calc
      _ = 𝟙 _ ⊗≫ μ.hom ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by bicategory
  rw [Iso.eq_inv_comp, ← reassoc_of% h, hL, Category.comp_id]

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)
  (k : Type w₀) [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] [LocallyLinear k B] [(algModule MB μ η).IsLinear k]
  (hlin : MB.IsLinear k)

/-- A family passes `x`: its components are the comparisons of the endofunctor at `x`. -/
structure IsPassing (x : B)
    (h : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
      ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x)) : Prop where
  trans_eq (X : LinearModuleEnd k (algModule MB μ η)) : (h X).hom.trans = passTrans X.1 x
  comparison_eq (X : LinearModuleEnd k (algModule MB μ η)) (c : B)
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    ((h X).hom.comparison c m).hom ≍ (passComparison X.1 β x c m).hom

variable {H k hlin} {x x' : B}
  {h : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x)}
  {h' : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x')}

/-- **The cell of alpha induction at `f`.** -/
def alphaCell (hh : IsPassing H k hlin x h) (hh' : IsPassing H k hlin x' h') (f : x ⟶ x') :
    CellOver (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator h h'
      ((alphaPseudo (μ := μ) (η := η) H k hlin).map f) := fun X =>
  InducedBicategory.isoMk
    (whiskerRightIso (whiskerRightIso (postWhiskerIdIso X.1 _) _ ≪≫ λ_ _) (h' X).hom ≪≫
      passCell H X.1 f (h X).hom (h' X).hom (hh.trans_eq X) (hh'.trans_eq X)
        (hh.comparison_eq X) (hh'.comparison_eq X) ≪≫
      whiskerLeftIso (h X).hom
        (whiskerLeftIso _ (preWhiskerIdIso _ X.1) ≪≫ ρ_ _).symm)

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The component of the cell. -/
theorem alphaCell_app (hh : IsPassing H k hlin x h) (hh' : IsPassing H k hlin x' h') (f : x ⟶ x')
    (X : LinearModuleEnd k (algModule MB μ η)) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    let A := algModule MB μ η
    let p : A.actHom f (𝟙 (X.1.obj m)) ≫ X.1.χApp x' m ≅ X.1.χApp x m ≫
        X.1.map (A.actHom f (𝟙 m)) := passNat X.1 f m
    let i := (algActFunctor (μ := μ) (η := η) H x).toPseudofunctor.mapId (X.1.obj m)
    (alphaCell hh hh' f X).hom.hom.1.as.app m ≍
      (i.hom ▷ A.actHom f (𝟙 (X.1.obj m)) ≫ (λ_ _).hom) ▷ X.1.χApp x' m ≫ p.hom ≫
        X.1.χApp x m ◁ ((ρ_ (X.1.map (A.actHom f (𝟙 m)))).inv ≫
          X.1.map (A.actHom f (𝟙 m)) ◁ 𝟙 (𝟙 _)) := by
  intro A p i
  have hp := passCell_app H X.1 f (h X).hom (h' X).hom (hh.trans_eq X) (hh'.trans_eq X)
    (hh.comparison_eq X) (hh'.comparison_eq X) m
  exact heq_sandwich (congrArg (fun t => t.app m) (hh.trans_eq X))
    (congrArg (fun t => t.app m) (hh'.trans_eq X)) _ _ hp

/-- Passing is natural in the passing 1-morphism. -/
theorem passNat_map₂ {C : Type*} [Bicategory C] {MC : MonoidalBicategory C} {M : Type*}
    [Bicategory M] {A : ModuleTwoCategory MC M} (F : ModuleTwoFunctor A A) {c c' : C}
    {f g : c ⟶ c'} (θ : f ⟶ g) (m : M) :
    A.act.map₂ (f := f ×ₘ 𝟙 (F.obj m)) (g := g ×ₘ 𝟙 (F.obj m)) (θ ×ₘ 𝟙 (𝟙 (F.obj m))) ▷
          F.χApp c' m ≫ (passNat F g m).hom =
      (passNat F f m).hom ≫
        F.χApp c m ◁ F.map₂ (A.act.map₂ (f := f ×ₘ 𝟙 m) (g := g ×ₘ 𝟙 m) (θ ×ₘ 𝟙 (𝟙 m))) := by
  have h : A.act.map₂ (f := f ×ₘ F.map (𝟙 m)) (g := g ×ₘ F.map (𝟙 m))
        (θ ×ₘ F.map₂ (𝟙 (𝟙 m))) ▷ F.χApp c' m ≫ (F.χNat g (𝟙 m)).hom =
      (F.χNat f (𝟙 m)).hom ≫
        F.χApp c m ◁ F.map₂ (A.act.map₂ (f := f ×ₘ 𝟙 m) (g := g ×ₘ 𝟙 m) (θ ×ₘ 𝟙 (𝟙 m))) :=
    F.χ.naturality_naturality (a := (c, m)) (b := (c', m)) (f := f ×ₘ 𝟙 m) (g := g ×ₘ 𝟙 m)
      (θ ×ₘ 𝟙 (𝟙 m))
  simp only [passNat, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, ActionData.actHomIso,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc]
  rw [← h, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← PrelaxFunctor.map₂_comp,
    ← PrelaxFunctor.map₂_comp]
  congr 3
  exact Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.id_comp _).trans ((congrArg (_ ≫ ·) (F.map₂_id _)).trans (Category.comp_id _)).symm)

/-- Passing an identity is the identity. -/
theorem passNat_id {C : Type*} [Bicategory C] {MC : MonoidalBicategory C} {M : Type*}
    [Bicategory M] {A : ModuleTwoCategory MC M} (F : ModuleTwoFunctor A A) (c : C) (m : M) :
    (passNat F (𝟙 c) m).hom ≫ F.χApp c m ◁ (F.map₂ (A.actIdIso c m).hom ≫ (F.mapId _).hom) =
      (A.actIdIso c (F.obj m)).hom ▷ F.χApp c m ≫ (λ_ (F.χApp c m)).hom ≫
        (ρ_ (F.χApp c m)).inv := by
  have h := chiNat_id_legsComm F c m
  unfold LegsComm at h
  simp only [idNat, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv] at h
  simp only [passNat, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, ActionData.actHomIso,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc]
  rw [← h, ← comp_whiskerRight_assoc, ← Category.assoc (A.act.map₂ _),
    ← PrelaxFunctor.map₂_comp]
  congr 2
  refine (congrArg (fun t => A.act.map₂ t ≫ _) ?_).trans
    ((congrArg (· ≫ _) (A.act.map₂_id _)).trans (Category.id_comp _))
  exact Prod.ext (Category.comp_id _) (Iso.inv_hom_id _)

/-- Passing a composite is the composite of the passings. -/
theorem passNat_comp {C : Type*} [Bicategory C] {MC : MonoidalBicategory C} {M : Type*}
    [Bicategory M] {A : ModuleTwoCategory MC M} (F : ModuleTwoFunctor A A) {c c' c'' : C}
    (f : c ⟶ c') (g : c' ⟶ c'') (m : M) :
    (passNat F (f ≫ g) m).hom ≫ F.χApp c m ◁ (F.map₂ (Twist.actTransComp A f g m).hom ≫
        (F.mapComp (A.actHom f (𝟙 m)) (A.actHom g (𝟙 m))).hom) =
      (Twist.actTransComp A f g (F.obj m)).hom ▷ F.χApp c'' m ≫ (α_ _ _ _).hom ≫
        A.actHom f (𝟙 (F.obj m)) ◁ (passNat F g m).hom ≫ (α_ _ _ _).inv ≫
          (passNat F f m).hom ▷ F.map (A.actHom g (𝟙 m)) ≫ (α_ _ _ _).hom := by
  let κ := F.toPseudofunctor.mapId m
  let a₁ := A.actHomIso (Iso.refl f) κ
  let a₂ := A.actHomIso (Iso.refl g) κ
  have hpass : ∀ {d d' : C} (p : d ⟶ d'), LegsComm (passNat F p m) (F.χNat p (𝟙 m))
      (A.actHomIso (Iso.refl p) κ).inv (𝟙 _) := fun p => by simp [LegsComm, passNat, κ]
  have h₁ : LegsComm (Bicategory.sqVPaste (passNat F f m) (passNat F g m))
      (Bicategory.sqVPaste (F.χNat f (𝟙 m)) (F.χNat g (𝟙 m)))
      (a₁.inv ▷ A.actHom g (𝟙 (F.obj m)) ≫ A.actHom f (F.map (𝟙 m)) ◁ a₂.inv) (𝟙 _) := by
    simpa using LegsComm.sqVPaste (hpass f) (hpass g)
  have h₂ : LegsComm (Bicategory.sqVPaste (F.χNat f (𝟙 m)) (F.χNat g (𝟙 m)))
      (F.χNat (f ≫ g) (𝟙 m ≫ 𝟙 m))
      ((A.actComp f g (F.map (𝟙 m)) (F.map (𝟙 m))).hom ≫
        A.act.map₂ (f := (f ≫ g) ×ₘ (F.map (𝟙 m) ≫ F.map (𝟙 m)))
          (g := (f ≫ g) ×ₘ F.map (𝟙 m ≫ 𝟙 m)) (𝟙 (f ≫ g) ×ₘ (F.mapComp (𝟙 m) (𝟙 m)).inv))
      ((F.mapComp (A.actHom f (𝟙 m)) (A.actHom g (𝟙 m))).inv ≫
        F.map₂ (A.actComp f g (𝟙 m) (𝟙 m)).hom) :=
    F.χ.naturality_sqVPaste (f ×ₘ 𝟙 m : (c, m) ⟶ (c', m)) (g ×ₘ 𝟙 m)
  have h : LegsComm (Bicategory.sqVPaste (passNat F f m) (passNat F g m))
      (passNat F (f ≫ g) m) (Twist.actTransComp A f g (F.obj m)).inv
      ((F.mapComp (A.actHom f (𝟙 m)) (A.actHom g (𝟙 m))).inv ≫
        F.map₂ (Twist.actTransComp A f g m).inv) := by
    refine LegsComm.of_eq
      (h₁.comp (h₂.comp (chiNat_pass_legsComm F (f ≫ g) (λ_ (𝟙 m))))) ?_ ?_
    · have hn : a₁.inv ▷ A.actHom g (𝟙 (F.obj m)) ≫ A.actHom f (F.map (𝟙 m)) ◁ a₂.inv ≫
            (A.actComp f g (F.map (𝟙 m)) (F.map (𝟙 m))).hom =
          (A.actComp f g (𝟙 (F.obj m)) (𝟙 (F.obj m))).hom ≫
            A.act.map₂ (f := (f ≫ g) ×ₘ (𝟙 (F.obj m) ≫ 𝟙 (F.obj m)))
              (g := (f ≫ g) ×ₘ (F.map (𝟙 m) ≫ F.map (𝟙 m)))
              (𝟙 (f ≫ g) ×ₘ (κ.inv ▷ 𝟙 (F.obj m) ≫ F.map (𝟙 m) ◁ κ.inv)) := by
        have e : (𝟙 (f ≫ g) ×ₘ (κ.inv ▷ 𝟙 (F.obj m) ≫ F.map (𝟙 m) ◁ κ.inv) :
              ((f ≫ g) ×ₘ (𝟙 (F.obj m) ≫ 𝟙 (F.obj m)) : (c, F.obj m) ⟶ (c'', F.obj m)) ⟶
                (f ≫ g) ×ₘ (F.map (𝟙 m) ≫ F.map (𝟙 m))) =
            ((Iso.prod (Iso.refl f) κ.symm).hom :
                (f ×ₘ 𝟙 (F.obj m) : (c, F.obj m) ⟶ (c', F.obj m)) ⟶ f ×ₘ F.map (𝟙 m)) ▷
                  (g ×ₘ 𝟙 (F.obj m) : (c', F.obj m) ⟶ (c'', F.obj m)) ≫
              (f ×ₘ F.map (𝟙 m) : (c, F.obj m) ⟶ (c', F.obj m)) ◁
                ((Iso.prod (Iso.refl g) κ.symm).hom :
                  (g ×ₘ 𝟙 (F.obj m) : (c', F.obj m) ⟶ (c'', F.obj m)) ⟶ g ×ₘ F.map (𝟙 m)) :=
          Prod.ext (by simp) rfl
        rw [e, A.act.map₂_comp, A.act.map₂_whisker_left, A.act.map₂_whisker_right]
        simp [a₁, a₂, ActionData.actComp, ActionData.actHomIso]
      simp only [Twist.actTransComp, Iso.trans_inv, Iso.symm_inv, Category.assoc, reassoc_of% hn,
        ActionData.actHomIso, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
        ← PrelaxFunctor.map₂_comp]
      congr 2
      refine Prod.ext (by simp) ?_
      change (κ.inv ▷ 𝟙 (F.obj m) ≫ F.map (𝟙 m) ◁ κ.inv) ≫
        (F.mapComp (𝟙 m) (𝟙 m)).inv ≫ F.map₂ (λ_ (𝟙 m)).hom ≫ κ.hom = (λ_ (𝟙 (F.obj m))).hom
      have e := mapId_inv_whisker_mapComp F.toPseudofunctor m
      dsimp only [κ]
      rw [← Category.assoc (F.mapComp (𝟙 m) (𝟙 m)).inv, ← Category.assoc, e, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    · simp [Twist.actTransComp, ActionData.actHomIso]
  have h' := LegsComm.inv (Twist.actTransComp A f g (F.obj m)).symm
    ((F.toPseudofunctor.mapComp (A.actHom f (𝟙 m)) (A.actHom g (𝟙 m))).symm ≪≫
      F.toPseudofunctor.map₂Iso (Twist.actTransComp A f g m).symm) h
  unfold LegsComm at h'
  simp only [Iso.symm_inv, Iso.trans_inv, PrelaxFunctor.map₂Iso_inv] at h'
  rw [← h']
  simp [Bicategory.sqVPaste]

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- **The image of a 2-morphism is compatible with the cells.** -/
theorem alphaCell_map₂ (hh : IsPassing H k hlin x h) (hh' : IsPassing H k hlin x' h')
    {f g : x ⟶ x'} (θ : f ⟶ g) :
    CellCompatible (alphaCell hh hh' f) (alphaCell hh hh' g)
      ((alphaPseudo (μ := μ) (η := η) H k hlin).map₂ θ) := by
  intro X
  refine InducedBicategory.hom₂_ext (modification_ext fun m => ?_)
  refine core_cellCompatible (congrArg (fun t => t.app m) (hh.trans_eq X)).symm
    (congrArg (fun t => t.app m) (hh'.trans_eq X)).symm _ (𝟙 _) ?_
    (alphaCell_app hh hh' f X m) (alphaCell_app hh hh' g X m) ?_ ?_
  · exact passNat_map₂ X.1 θ m
  · exact (algActFunctor (μ := μ) (η := η) H x).toPseudofunctor.map₂_id (𝟙 (X.1.obj m))
  · rfl

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- **The unit constraint is compatible with the cells.** -/
theorem alphaCell_id (hh : IsPassing H k hlin x h) :
    CellCompatible (alphaCell hh hh (𝟙 x)) (idCell h)
      ((alphaPseudo (μ := μ) (η := η) H k hlin).mapId x).hom := by
  intro X
  refine InducedBicategory.hom₂_ext (modification_ext fun m => ?_)
  have e := alphaCell_app hh hh (𝟙 x) X m
  have et := congrArg (fun t => t.app m) (hh.trans_eq X)
  refine core_cellId et.symm
    ((algActFunctor (μ := μ) (η := η) H x).toPseudofunctor.mapId (X.1.obj m)).hom
    (X.1.toPseudofunctor.mapId ((algModule MB μ η).actObj x m))
    (φ := ((curryPseudo (algModule MB μ η).act).mapId x).hom.as.app (X.1.obj m))
    (ψ := X.1.map₂ (((curryPseudo (algModule MB μ η).act).mapId x).hom.as.app m)) ?_ e ?_ ?_ ?_ ?_
  · rw [curryPseudo_mapId_app, curryPseudo_mapId_app]
    exact passNat_id X.1 x m
  · exact (algActFunctor (μ := μ) (η := η) H x).toPseudofunctor.map₂_id (𝟙 (X.1.obj m))
  · rfl
  · exact hcompId_hom_app X.1.toPseudofunctor
      (algActFunctor (μ := μ) (η := η) H x).toPseudofunctor m
  · change ((X.1.mapId ((algModule MB μ η).actObj x m)).inv ≫ (ρ_ _).inv) ≫
        X.1.map (𝟙 ((algModule MB μ η).actObj x m)) ◁ 𝟙 (𝟙 _) = _
    rw [Bicategory.whiskerLeft_id]
    exact Category.comp_id _

variable {x'' : B}
  {h'' : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x'')}

/-- The image of the left unitor of an identity, between the constraints. -/
theorem core_mapId_leftUnitor {C : Type*} [Bicategory C] {D : Type*} [Bicategory D] (G : C ⥤ᵖ D)
    (a : C) :
    G.map₂ (λ_ (𝟙 a)).inv ≫ (G.mapComp (𝟙 a) (𝟙 a)).hom ≫
      (G.mapId a).hom ▷ G.map (𝟙 a) ≫ (λ_ (G.map (𝟙 a))).hom = 𝟙 (G.map (𝟙 a)) := by
  rw [← G.map₂_left_unitor, ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id, G.map₂_id]

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- **The composition constraint is compatible with the cells.** -/
theorem alphaCell_comp (hh : IsPassing H k hlin x h) (hh' : IsPassing H k hlin x' h')
    (hh'' : IsPassing H k hlin x'' h'') (f : x ⟶ x') (g : x' ⟶ x'') :
    CellCompatible (alphaCell hh hh'' (f ≫ g))
      (compCell (alphaCell hh hh' f) (alphaCell hh' hh'' g))
      ((alphaPseudo (μ := μ) (η := η) H k hlin).mapComp f g).hom := by
  intro X
  refine InducedBicategory.hom₂_ext (modification_ext fun m => ?_)
  have ef := alphaCell_app hh hh' f X m
  have eg := alphaCell_app hh' hh'' g X m
  have efg := alphaCell_app hh hh'' (f ≫ g) X m
  let A := algModule MB μ η
  refine core_cellComp (congrArg (fun t => t.app m) (hh.trans_eq X)).symm
    (congrArg (fun t => t.app m) (hh'.trans_eq X)).symm
    (congrArg (fun t => t.app m) (hh''.trans_eq X)).symm
    ((algActFunctor (μ := μ) (η := η) H x).toPseudofunctor.mapId (X.1.obj m)).hom
    ((algActFunctor (μ := μ) (η := η) H x').toPseudofunctor.mapId (X.1.obj m)).hom
    (X.1.toPseudofunctor.mapComp (A.actHom f (𝟙 m)) (A.actHom g (𝟙 m)))
    (φ := ((curryPseudo A.act).mapComp f g).hom.as.app (X.1.obj m))
    (ψ := X.1.map₂ (((curryPseudo A.act).mapComp f g).hom.as.app m)) ?_ ef eg efg ?_ ?_ ?_ ?_
  · rw [curryPseudo_mapComp_app, curryPseudo_mapComp_app]
    exact passNat_comp X.1 f g m
  · exact (algActFunctor (μ := μ) (η := η) H x).toPseudofunctor.map₂_id (𝟙 (X.1.obj m))
  · rfl
  · exact core_rightComp
      (((curryPseudo A.act).map f).naturality_id (X.1.obj m))
      (core_mapId_leftUnitor (algActFunctor (μ := μ) (η := η) H x).toPseudofunctor (X.1.obj m))
      (congrArg (_ ≫ ·) (hcompComp_hom_app (𝟙 X.1.toPseudofunctor) (𝟙 X.1.toPseudofunctor)
        ((curryPseudo A.act).map f) ((curryPseudo A.act).map g) m))
  · refine core_leftComp (X.1.toPseudofunctor.mapComp (A.actHom f (𝟙 m)) (A.actHom g (𝟙 m)))
      (Lh := (leftComp (S := (OppEnd.monoidal k A).toTensorAssociator) X
        ((alphaPseudo (μ := μ) (η := η) H k hlin).map f)
        ((alphaPseudo (μ := μ) (η := η) H k hlin).map g)).hom.hom.1.as.app m)
      (M := X.1.map₂ (𝟙 _)) (X.1.map₂_id _) ?_ ?_
    · have e := hcompComp_hom_app ((curryPseudo A.act).map f) ((curryPseudo A.act).map g)
        (𝟙 X.1.toPseudofunctor) (𝟙 X.1.toPseudofunctor) m
      refine Eq.trans ?_ (congrArg (fun z => (X.1.map₂ (𝟙 (A.actHom f (𝟙 m) ≫
        A.actHom g (𝟙 m))) ▷ 𝟙 _ ≫ X.1.map _ ◁ (ρ_ (𝟙 _)).inv) ≫ z) e)
      rfl
    · exact congrArg (fun t => t.hom.1.as.app m)
        (Iso.hom_inv_id (leftComp (S := (OppEnd.monoidal k A).toTensorAssociator) X
          ((alphaPseudo (μ := μ) (η := η) H k hlin).map f)
          ((alphaPseudo (μ := μ) (η := η) H k hlin).map g)))

end FarTopology.Fusion

end
