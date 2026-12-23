/-
Transformations between diagrams of finite families of locally presentable categories that are read
by diagrams of categories.
-/
import Canon.Lemmas.BraidedDualizability.FreeRelativeProduct
import Canon.Lemmas.PrTensor.Proofs.PrOp2.Members

/-!
# Readings of diagrams of families

A reading of a diagram of finite families of locally presentable linear categories is an equivalence
from a diagram of categories to the diagram of the products of the families.  A transformation
between two diagrams of families that keeps the indices is determined by its composite with a
reading, and it exists as soon as functors between the members of the families give this composite.

## Main definitions and results

* `PrTensor.readFunctor ρ`: the composites of transformations with a reading.
* `PrTensor.existsUnique_readFunctor_map_eq`: it is fully faithful on transformations with the same
  maps of indices.
* `PrTensor.exists_readFunctor_obj_iso`: transformations from functors between the members.
* `PrTensor.nonempty_iso_id_of_transfers`: transformations that exchange two readings are inverse to
  each other.
* `PrTensor.exists_onCells`: transformations that keep the indices are functors between the members.
* `PrTensor.full_of_written`, `PrTensor.faithful_of_written`, `PrTensor.exists_iso_of_written`: a
  family of transformations is compared with its composites with a reading.
-/

universe v v₁ v₂ u u₁ u₂ w

open CategoryTheory Simplicial SSet Published2.DuskinNerve
open BraidedDualizability (isCocontinuousLinear_inv)
open ComparisonTheorems.TCPresentation (CatDiagram CatTrans Diagrams)

namespace PrTensor

variable {k : Type w} [Field k] {K : SSet.{w + 2}} {X Y Z : Diagrams K (PrOp2.{w} k)}
  {P : CatDiagram.{w + 2, v₁, u₁} K} {Q : CatDiagram.{w + 2, v₂, u₂} K}
  (ρ : CatTrans P (totalDiagram X.as))

/-- The composites of the transformations from a diagram of families with a reading of it. -/
abbrev readFunctor : (X ⟶ Y) ⥤ CatTrans P (totalDiagram Y.as) :=
  totalFunctor ⋙ CatTrans.precomp ρ

/-- The identity carries a reading to itself. -/
def transferId : (readFunctor ρ).obj (𝟙 X) ≅ ρ :=
  CatTrans.isoMk (fun _ => Functor.rightUnitor _) fun e p => by
    have h : (((readFunctor ρ).obj (𝟙 X)).naturality e).hom.app p = (ρ.naturality e).hom.app p :=
      (CatTrans.compNaturality_hom_app ρ (totalFunctor.obj (𝟙 X)) e p).trans
        ((congrArg (· ≫ _) (Category.comp_id (𝟙 _))).trans (Category.id_comp _))
    exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans ((Category.id_comp _).trans
      (h.symm.trans (Category.comp_id _).symm))

/-- Transformations that carry readings to readings are composed. -/
def transferComp {ρ : CatTrans P (totalDiagram X.as)} {ρ' : CatTrans P (totalDiagram Y.as)}
    {ρ'' : CatTrans P (totalDiagram Z.as)} {σ : X ⟶ Y} {τ : Y ⟶ Z}
    (e : (readFunctor ρ).obj σ ≅ ρ') (e' : (readFunctor ρ').obj τ ≅ ρ'') :
    (readFunctor ρ).obj (σ ≫ τ) ≅ ρ'' :=
  (CatTrans.precomp ρ).mapIso (totalFunctorComp σ τ) ≪≫
    (CatTrans.compAssoc ρ (totalFunctor.obj σ) (totalFunctor.obj τ)).symm ≪≫
      (CatTrans.postcomp (totalFunctor.obj τ)).mapIso e ≪≫ e'

section Readings

variable (hρ : ∀ s, (ρ.app s).IsEquivalence)

include hρ

/-- A modification between the composites of two transformations with a reading is one of the
transformations, if these have the same maps of indices. -/
theorem existsUnique_readFunctor_map_eq {σ τ : X ⟶ Y} (h : ∀ s, (σ.app s).index = (τ.app s).index)
    (m : (readFunctor ρ).obj σ ⟶ (readFunctor ρ).obj τ) :
    ∃! α : σ ⟶ τ, (readFunctor ρ).map α = m := by
  have := CatTrans.full_precomp (T := totalDiagram Y.as) ρ hρ
  have := CatTrans.faithful_precomp (T := totalDiagram Y.as) ρ hρ
  obtain ⟨m, rfl⟩ := (CatTrans.precomp ρ).map_surjective m
  obtain ⟨α, rfl⟩ := exists_totalFunctor_map_eq h m
  exact ⟨α, rfl, fun β hβ => (readFunctor ρ).map_injective hβ⟩

/-- Transformations with the same maps of indices and isomorphic composites with a reading are
isomorphic. -/
theorem nonempty_iso_of_readFunctor {σ τ : X ⟶ Y} (h : ∀ s, (σ.app s).index = (τ.app s).index)
    (m : (readFunctor ρ).obj σ ≅ (readFunctor ρ).obj τ) : Nonempty (σ ≅ τ) := by
  have := CatTrans.faithful_precomp (T := totalDiagram X.as) ρ hρ
  have := CatTrans.faithful_precomp (T := totalDiagram Y.as) ρ hρ
  obtain ⟨α, hα, -⟩ := existsUnique_readFunctor_map_eq ρ hρ h m.hom
  obtain ⟨β, hβ, -⟩ := existsUnique_readFunctor_map_eq ρ hρ (fun s => (h s).symm) m.inv
  exact ⟨⟨α, β,
    (readFunctor ρ).map_injective (by
      rw [Functor.map_comp, hα, hβ, m.hom_inv_id, CategoryTheory.Functor.map_id]),
    (readFunctor ρ).map_injective (by
      rw [Functor.map_comp, hα, hβ, m.inv_hom_id, CategoryTheory.Functor.map_id])⟩⟩

/-- A transformation from a reading is the composite with a transformation of diagrams of families
that keeps the indices if it is given by functors between the members. -/
theorem exists_readFunctor_obj_iso (h : SameIndices X Y)
    (hs : ∀ s, (Y.as.obj s).size = (X.as.obj s).size)
    (F : ∀ s j, (X.as.obj s).cat (Fin.cast (hs s) j) ⥤ (Y.as.obj s).cat j)
    (hF : ∀ s j, IsCocontinuousLinear k (F s j)) (ψ : CatTrans P (totalDiagram Y.as))
    (κ : ∀ s j, ρ.app s ⋙ Pi.eval (fun i => ((X.as.obj s).cat i : Type (w + 1)))
        (Fin.cast (hs s) j) ⋙ F s j ≅
      ψ.app s ⋙ Pi.eval (fun j => ((Y.as.obj s).cat j : Type (w + 1))) j) :
    ∃ σ : X ⟶ Y, KeepsIndices σ ∧ Nonempty ((readFunctor ρ).obj σ ≅ ψ) := by
  let κ' (s) : ρ.app s ⋙ (ofMembers (hs s) (F s) (hF s)).functor ≅ ψ.app s := NatIso.pi' (κ s)
  obtain ⟨σ, hσ, e⟩ := exists_totalFunctor_obj_eq (fun s => ofMembers (hs s) (F s) (hF s))
    (ρ.descend ψ (fun s => (ofMembers (hs s) (F s) (hF s)).functor) κ') (fun _ => rfl)
    fun {s s'} e => funext fun i => Option.map_injective Fin.val_injective
      (Option.map_bind.trans (Option.map_eq_bind.symm.trans
        (h e i (Fin.cast (hs s).symm i) rfl)))
  refine ⟨σ, fun s i => ?_, ⟨(CatTrans.precomp ρ).mapIso (eqToIso e) ≪≫
    ρ.compDescendIso ψ (fun s => (ofMembers (hs s) (F s) (hF s)).functor) κ'⟩⟩
  rw [hσ]
  rfl

end Readings

/-- Transformations that carry a reading of a diagram to one of another diagram and back are inverse
to each other if they keep the indices. -/
theorem nonempty_iso_id_of_transfers {ρ : CatTrans P (totalDiagram X.as)}
    {ρ' : CatTrans P (totalDiagram Y.as)} (hρ : ∀ s, (ρ.app s).IsEquivalence) {σ : X ⟶ Y}
    {τ : Y ⟶ X} (hσ : KeepsIndices σ) (hτ : KeepsIndices τ) (e : (readFunctor ρ).obj σ ≅ ρ')
    (e' : (readFunctor ρ').obj τ ≅ ρ) : Nonempty (σ ≫ τ ≅ 𝟙 X) :=
  nonempty_iso_of_readFunctor ρ hρ ((hσ.comp hτ).index_eq (keepsIndices_id X))
    (transferComp e e' ≪≫ (transferId ρ).symm)

section Cells

variable {ρ} {ρ' : CatTrans Q (totalDiagram Y.as)} {σ : X ⟶ Y} {φ : CatTrans P Q}
  (e : φ.comp ρ' ≅ (readFunctor ρ).obj σ)

/-- An equivalence is moved to the other side of an isomorphism. -/
noncomputable def isoCompInv {C D E F : Type*} [Category C] [Category D] [Category E] [Category F]
    {a : C ⥤ D} {b : D ⥤ E} [b.IsEquivalence] {c : C ⥤ F} {d : F ⥤ E} (e : a ⋙ b ≅ c ⋙ d) :
    a ≅ c ⋙ d ⋙ b.inv :=
  Functor.isoWhiskerLeft a b.asEquivalence.unitIso ≪≫ Functor.isoWhiskerRight e b.inv

include e

/-- The transformation of readings of a transformation that keeps the indices is given by
cocontinuous linear functors between the categories that the members are read as. -/
theorem exists_onCells (hσ : KeepsIndices σ) {s : K _⦋0⦌} {i : Fin (X.as.obj s).size}
    {j : Fin (Y.as.obj s).size} (h : (i : ℕ) = j)
    {C : Type (w + 1)} [Category.{w} C] [Preadditive C] [Linear k C]
    {D : Type (w + 1)} [Category.{w} D] [Preadditive D] [Linear k D]
    {c : P.obj s ⥤ C} {a : C ⥤ (X.as.obj s).cat i} (ha : IsCocontinuousLinear k a)
    (hc : ρ.app s ⋙ Pi.eval (fun i => ((X.as.obj s).cat i : Type (w + 1))) i = c ⋙ a)
    {d : Q.obj s ⥤ D} {b : D ⥤ (Y.as.obj s).cat j} [b.IsEquivalence]
    (hb : IsCocontinuousLinear k b)
    (hd : ρ'.app s ⋙ Pi.eval (fun j => ((Y.as.obj s).cat j : Type (w + 1))) j = d ⋙ b) :
    ∃ F : C ⥤ D, IsCocontinuousLinear k F ∧ Nonempty (φ.app s ⋙ d ≅ c ⋙ F) := by
  have hi (i') : (σ.app s).index i' = some j ↔ i' = i := by
    rw [← (Option.map_injective Fin.val_injective).eq_iff, hσ s i', Option.map_some,
      Option.some_inj, ← h, Fin.val_inj]
  obtain ⟨M, hM, e₁⟩ := exists_functor_comp_eval_eq (σ.app s) ((hi i).2 rfl) fun i' => (hi i').1
  refine ⟨(a ⋙ M) ⋙ b.inv, (ha.comp k hM).comp k (isCocontinuousLinear_inv hb),
    ⟨isoCompInv (b := b) (d := a ⋙ M) ?_⟩⟩
  exact Functor.isoWhiskerLeft (φ.app s) (eqToIso hd.symm) ≪≫
    Functor.isoWhiskerRight (CatTrans.appIso e s) (Pi.eval _ j) ≪≫
      Functor.isoWhiskerLeft (ρ.app s) (eqToIso e₁) ≪≫ Functor.isoWhiskerRight (eqToIso hc) M

/-- The transformation of readings is an equivalence at the vertices at which the transformation of
diagrams of families is one. -/
theorem isEquivalence_app {s : K _⦋0⦌} [(ρ.app s).IsEquivalence] [(ρ'.app s).IsEquivalence]
    (h : (σ.app s).functor.IsEquivalence) : (φ.app s).IsEquivalence :=
  have : ((totalFunctor.obj σ).app s).IsEquivalence := h
  have : (((readFunctor ρ).obj σ).app s).IsEquivalence :=
    Functor.isEquivalence_trans (ρ.app s) ((totalFunctor.obj σ).app s)
  have := Functor.isEquivalence_of_iso (CatTrans.appIso e s).symm
  Functor.isEquivalence_of_comp_right _ (ρ'.app s)

end Cells

section Written

variable {C : Type u} [Category.{v} C] {M : Type*} [Category* M] {F : C ⥤ (X ⟶ Y)} {E : C ⥤ M}
  {W : M ⥤ CatTrans P (totalDiagram Y.as)} (hρ : ∀ s, (ρ.app s).IsEquivalence)
  (e : F ⋙ readFunctor ρ ≅ E ⋙ W)

include hρ e

/-- A family of transformations has all modifications if the composites with a reading have them. -/
theorem full_of_written [E.Full] [W.Full] : F.Full :=
  have := CatTrans.faithful_precomp (T := totalDiagram Y.as) ρ hρ
  have : (F ⋙ readFunctor ρ).Full := Functor.Full.of_iso e.symm
  Functor.Full.of_comp_faithful F (readFunctor ρ)

omit hρ in
/-- A family of transformations is faithful if the composites with a reading are so. -/
theorem faithful_of_written [E.Faithful] [W.Faithful] : F.Faithful :=
  have : (F ⋙ readFunctor ρ).Faithful := Functor.Faithful.of_iso e.symm
  Functor.Faithful.of_comp F (readFunctor ρ)

/-- A family of transformations that keep the indices contains, up to isomorphism, every such
transformation whose composite with a reading is one of those that the family is written by. -/
theorem exists_iso_of_written [E.EssSurj] (hF : ∀ c, KeepsIndices (F.obj c)) {σ : X ⟶ Y}
    (hσ : KeepsIndices σ) {G : M} (g : (readFunctor ρ).obj σ ≅ W.obj G) :
    ∃ c, Nonempty (F.obj c ≅ σ) :=
  ⟨E.objPreimage G, nonempty_iso_of_readFunctor ρ hρ ((hF _).index_eq hσ)
    (e.app _ ≪≫ W.mapIso (E.objObjPreimageIso G) ≪≫ g.symm)⟩

end Written

end PrTensor
