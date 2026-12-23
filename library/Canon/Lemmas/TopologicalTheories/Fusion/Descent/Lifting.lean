/-
The 2-morphism over a 2-morphism of the centre.
-/
import Canon.Lemmas.Bicategory.OverCell
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.TopologicalTheories.Fusion.CentreCellClosure
import Canon.Lemmas.TopologicalTheories.Fusion.Descent.Squares
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.SquareCancel

/-!
# 2-morphisms over 2-morphisms of the centre

Squares along a central homomorphism whose cells are 2-morphisms of the centre compose, and
between two of them every invertible 2-morphism of the centre lies over a 2-morphism of the
source as soon as the lift is full and faithful.

## Main results

* `FarTopology.Fusion.Descent.cellCompatible_compOver`, `cellCompatible_idOver`: closure.
* `FarTopology.Fusion.Descent.exists_iso_overCell`: existence.
* `FarTopology.Fusion.Descent.overCell_unique`: uniqueness.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod
open HigherFusion

noncomputable section

namespace FarTopology.Fusion.Descent

section Cells

variable {M : Type u₂} [Bicategory.{w₂, v₂} M] {S : TensorAssociator M} {a a' a'' : M}
  {h : BraidFamily S a} {h' : BraidFamily S a'} {h'' : BraidFamily S a''}

/-- A whiskering on the left of a compatible 2-morphism is compatible. -/
theorem cellCompatible_whiskerLeft {f : a ⟶ a'} {g g' : a' ⟶ a''} (γ : CellOver S h h' f)
    {δ : CellOver S h' h'' g} {δ' : CellOver S h' h'' g'} {θ : g ⟶ g'}
    (hθ : CellCompatible δ δ' θ) : CellCompatible (compCell γ δ) (compCell γ δ') (f ◁ θ) := by
  simpa using CellCompatible.compCell (CellCompatible.id γ) hθ

/-- A whiskering on the right of a compatible 2-morphism is compatible. -/
theorem cellCompatible_whiskerRight {f f' : a ⟶ a'} {g : a' ⟶ a''} {γ : CellOver S h h' f}
    {γ' : CellOver S h h' f'} {η : f ⟶ f'} (hη : CellCompatible γ γ' η)
    (δ : CellOver S h' h'' g) : CellCompatible (compCell γ δ) (compCell γ' δ) (η ▷ g) := by
  simpa using CellCompatible.compCell hη (CellCompatible.id δ)

/-- A commuting pair of pastings below the same square along an equivalence commutes below. -/
theorem legsComm_of_sqVPaste_left {p q r p' q' r' : M} {u : p ⟶ q} {v : p' ⟶ q'}
    {x : p ⟶ p'} {y : q ⟶ q'} {z : r ⟶ r'} {u' u'' : q ⟶ r} {v' v'' : q' ⟶ r'}
    {n : u ≫ y ≅ x ≫ v} {m : u' ≫ z ≅ y ≫ v'} {m' : u'' ≫ z ≅ y ≫ v''} {s : u' ⟶ u''}
    {t : v' ⟶ v''} (hu : Bicategory.IsEquivalence u)
    (h : LegsComm (Bicategory.sqVPaste n m) (Bicategory.sqVPaste n m') (u ◁ s) (v ◁ t)) :
    LegsComm m m' s t := by
  unfold LegsComm at h ⊢
  simp only [Bicategory.sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc] at h
  refine SymBicatGeneral.whiskerLeft_injective_of_isEquivalence hu _ _ ?_
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    ← associator_naturality_right, ← whisker_exchange_assoc, comp_whiskerLeft] at h
  simp only [Category.assoc, Iso.inv_hom_id_assoc, cancel_epi] at h
  rw [← cancel_mono (α_ u y v'').inv, ← cancel_mono (n.hom ▷ v''),
    ← cancel_mono (α_ x v v'').hom]
  simpa using h

/-- A 2-morphism is compatible when its whiskering with an equivalence with a cell is. -/
theorem cellCompatible_of_whiskerLeft {f : a ⟶ a'} (hf : Bicategory.IsEquivalence f)
    {g g' : a' ⟶ a''} {γ : CellOver S h h' f} {δ : CellOver S h' h'' g}
    {δ' : CellOver S h' h'' g'} {θ : g ⟶ g'}
    (hθ : CellCompatible (compCell γ δ) (compCell γ δ') (f ◁ θ)) : CellCompatible δ δ' θ := by
  intro x
  have h₁ : LegsComm (compCell γ δ x) (compCell γ δ' x) ((tensorRightBy S x).map₂ (f ◁ θ))
      ((tensorLeftBy S x).map₂ (f ◁ θ)) := hθ x
  rw [Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_left] at h₁
  have h₂ := ((FarTopology.Fusion.legsComm_sqVPaste_compCell γ δ x).comp h₁).comp
    (LegsComm.inv (rightComp f g' x).symm (leftComp x f g').symm
      (FarTopology.Fusion.legsComm_sqVPaste_compCell γ δ' x))
  refine legsComm_of_sqVPaste_left (n := γ x)
    (SymBicatGeneral.isEquivalence_pseudofunctor_map (tensorRightBy S x) hf) ?_
  refine h₂.of_eq ?_ ?_
  · change (((tensorRightBy S x).mapComp f g).inv ≫ _) ≫ ((tensorRightBy S x).mapComp f g').hom =
      _
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  · change (((tensorLeftBy S x).mapComp f g).inv ≫ _) ≫ ((tensorLeftBy S x).mapComp f g').hom =
      _
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rfl

end Cells

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {MZ : MonoidalBicategory Z} {C : MonoidalBicategory M}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  (K : CentralHomomorphism Br C)
  {a a' a'' : M} {h : BraidFamily C.toTensorAssociator a}
  {h' : BraidFamily C.toTensorAssociator a'} {h'' : BraidFamily C.toTensorAssociator a''}
  {b b' b'' : Z} {e : a ⟶ K.obj b} {e' : a' ⟶ K.obj b'} {e'' : a'' ⟶ K.obj b''}
  (γe : CellOver C.toTensorAssociator h (K.halfBraiding b).app e)
  (γe' : CellOver C.toTensorAssociator h' (K.halfBraiding b').app e')
  {γe'' : CellOver C.toTensorAssociator h'' (K.halfBraiding b'').app e''}

/-- A composite of squares of the centre is a square of the centre. -/
theorem cellCompatible_compOver {u : a ⟶ a'} {v : a' ⟶ a''} {p : b ⟶ b'} {q : b' ⟶ b''}
    {γu : CellOver C.toTensorAssociator h h' u} {γv : CellOver C.toTensorAssociator h' h'' v}
    {n : u ≫ e' ≅ e ≫ K.map p} {m : v ≫ e'' ≅ e' ≫ K.map q}
    (hn : CellCompatible (compCell γu γe') (compCell γe (K.cell p)) n.hom)
    (hm : CellCompatible (compCell γv γe'') (compCell γe' (K.cell q)) m.hom) :
    CellCompatible (compCell (compCell γu γv) γe'') (compCell γe (K.cell (p ≫ q)))
      ((hom K).toPseudofunctor.compOver n m).hom := by
  simp only [Pseudofunctor.compOver, Bicategory.sqVPaste, Iso.trans_hom, Iso.symm_hom,
    Category.assoc]
  exact (cellCompatible_associator γu γv γe'').comp <|
    (cellCompatible_whiskerLeft γu hm).comp <|
    (CellCompatible.symm (e := α_ _ _ _) (cellCompatible_associator γu γe' (K.cell q))).comp <|
    (cellCompatible_whiskerRight hn (K.cell q)).comp <|
    (cellCompatible_associator γe (K.cell p) (K.cell q)).comp <|
    cellCompatible_whiskerLeft γe (CellCompatible.symm (K.cell_comp p q))

/-- An identity square is a square of the centre. -/
theorem cellCompatible_idOver :
    CellCompatible (compCell (idCell h) γe) (compCell γe (K.cell (𝟙 b)))
      ((hom K).toPseudofunctor.idOver e).hom :=
  (cellCompatible_leftUnitor γe).comp <|
    (CellCompatible.symm (cellCompatible_rightUnitor γe)).comp <|
    cellCompatible_whiskerLeft γe (CellCompatible.symm (K.cell_id b))

variable {u u' : a ⟶ a'} {p p' : b ⟶ b'} {n : u ≫ e' ≅ e ≫ K.map p}
  {n' : u' ≫ e' ≅ e ≫ K.map p'}

/-- There is at most one 2-morphism over a given one when the lift is faithful. -/
theorem overCell_unique [(K.lift b b').Faithful] (he : Bicategory.IsEquivalence e) {t : u ⟶ u'}
    {s s' : p ⟶ p'} (hs : (hom K).toPseudofunctor.OverCell n n' t s)
    (hs' : (hom K).toPseudofunctor.OverCell n n' t s') : s = s' :=
  (K.lift b b').map_injective (Subtype.ext (LegsComm.unique_right he hs hs'))

/-- An invertible 2-morphism of the centre between squares of the centre lies over an invertible
2-morphism when the lift is full and faithful. -/
theorem exists_iso_overCell [(K.lift b b').Full] [(K.lift b b').Faithful]
    (he : Bicategory.IsEquivalence e) {γu : CellOver C.toTensorAssociator h h' u}
    {γu' : CellOver C.toTensorAssociator h h' u'}
    (hn : CellCompatible (compCell γu γe') (compCell γe (K.cell p)) n.hom)
    (hn' : CellCompatible (compCell γu' γe') (compCell γe (K.cell p')) n'.hom)
    {t : u ≅ u'} (ht : CellCompatible γu γu' t.hom) :
    ∃ s : p ≅ p', (hom K).toPseudofunctor.OverCell n n' t.hom s.hom := by
  obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ := id he
  obtain ⟨φ, hφ⟩ := (whiskerLeftIsoEquiv η ε (K.map p) (K.map p')).surjective
    (n.symm ≪≫ whiskerRightIso t e' ≪≫ n')
  have hφ' : e ◁ φ.hom = n.inv ≫ t.hom ▷ e' ≫ n'.hom := congrArg Iso.hom hφ
  have hc : CellCompatible (K.cell p) (K.cell p') φ.hom := by
    refine cellCompatible_of_whiskerLeft he (γ := γe) ?_
    rw [hφ']
    exact (CellCompatible.symm hn).comp ((cellCompatible_whiskerRight ht γe').comp hn')
  let ψ : (K.lift b b').obj p ≅ (K.lift b b').obj p' :=
    ⟨⟨φ.hom, hc⟩, ⟨φ.inv, CellCompatible.symm hc⟩, Subtype.ext φ.hom_inv_id,
      Subtype.ext φ.inv_hom_id⟩
  refine ⟨(Functor.FullyFaithful.ofFullyFaithful (K.lift b b')).preimageIso ψ, ?_⟩
  have hs : K.map₂ ((Functor.FullyFaithful.ofFullyFaithful (K.lift b b')).preimageIso ψ).hom =
      φ.hom := congrArg Subtype.val ((K.lift b b').map_preimage ψ.hom)
  unfold Pseudofunctor.OverCell LegsComm
  erw [hs, hφ']
  exact (n.hom_inv_id_assoc _).symm

end FarTopology.Fusion.Descent
