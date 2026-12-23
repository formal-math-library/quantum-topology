import Canon.CategoryTheory.Linear.FiniteAbelian
import Canon.Lemmas.ComplementaryLemmas.CompactProjective.FreeLinear
import Canon.Lemmas.Supplements.CauchyAgreement.AbsoluteWeight

/-!
# Cauchy complete linear categories have all absolute colimits

A linear category is Cauchy complete if it has all absolute colimits, that is, the colimits with a
weight such that every linear functor preserves them.  This file shows that it is enough to have
finite direct sums and splittings of idempotents.

* `Supplements.CauchyAgreement.isCauchyComplete_iff_hasAbsoluteColimits`

An absolute weight has a finite dual basis, and the colimit splits the idempotent matrix of the
coordinates of the basis elements.  Conversely, the maps that an idempotent matrix keeps are a
weight with a finite dual basis, and its colimit splits the matrix.

See more: R. Street, *Absolute colimits in enriched categories*; arXiv:1509.06811, Definition 2.6
and Proposition 2.11.
-/

universe u v

open CategoryTheory MonoidalCategory Limits Opposite TensorProduct
open ComplementaryLemmas.CompactProjective (linearEnrichment linearFunctor comp act)

noncomputable section

namespace Supplements.CauchyAgreement

attribute [local instance] MonoidalClosed.enrichedCategorySelf
attribute [local instance 10] linearEnrichment
attribute [local instance] DualBasis.fintype

variable {k : Type u} [CommRing k] {C : Type v} [Category.{u} C] [Preadditive C] [Linear k C]

section Weighted

variable {D : Type u} [EnrichedCategory (ModuleCat.{u} k) D]
  {W : EnrichedFunctor (ModuleCat.{u} k) Dᵒᵖ (ModuleCat.{u} k)}
  (F : EnrichedFunctor (ModuleCat.{u} k) D C)

/-- In a linear category with finite direct sums in which idempotents split there are all colimits
whose weight has a finite dual basis. -/
theorem DualBasis.hasWeightedColimit (B : DualBasis W) [HasFiniteBiproducts C]
    [IsIdempotentComplete C] : Enriched.HasWeightedColimit W F := by
  let X (i : B.ι) : C := F.obj (B.obj i)
  let m {d d' : D} (f : d ⟶[ModuleCat.{u} k] d') : F.obj d ⟶ F.obj d' := (F.map d d').hom f
  have hm {a b c : D} (f : a ⟶[ModuleCat.{u} k] b) (g : b ⟶[ModuleCat.{u} k] c) :
      m (comp f g) = m f ≫ m g := map_comp_apply F f g
  -- the coordinates of an element, as a map to the sum of the values at the basis objects
  let t (d : D) : W.obj (op d) →ₗ[k] (F.obj d ⟶ ⨁ X) := {
    toFun w := biproduct.lift fun i => m (B.coord i d w)
    map_add' w w' := biproduct.hom_ext _ _ fun i => by
      rw [Preadditive.add_comp, biproduct.lift_π, biproduct.lift_π, biproduct.lift_π]
      exact (congrArg m (map_add (B.coord i d) w w')).trans (map_add (F.map d (B.obj i)).hom _ _)
    map_smul' a w := biproduct.hom_ext _ _ fun i => by
      rw [RingHom.id_apply, Linear.smul_comp, biproduct.lift_π, biproduct.lift_π]
      exact (congrArg m (map_smul (B.coord i d) a w)).trans (map_smul (F.map d (B.obj i)).hom _ _) }
  have hπ (d : D) (w : W.obj (op d)) (i : B.ι) : t d w ≫ biproduct.π X i = m (B.coord i d w) :=
    biproduct.lift_π _ _
  have ht {d d' : D} (f : d ⟶[ModuleCat.{u} k] d') (w : W.obj (op d')) :
      t d (act W f w) = m f ≫ t d' w := biproduct.hom_ext _ _ fun i => by
    rw [Category.assoc, hπ, hπ]
    exact (congrArg m (B.coord_act i f w)).trans (hm _ _)
  let e : ⨁ X ⟶ ⨁ X := ∑ i, biproduct.π X i ≫ t (B.obj i) (B.elt i)
  have he (d : D) (w : W.obj (op d)) : t d w ≫ e = t d w := by
    conv_rhs => rw [← B.sum_act d w, map_sum]
    rw [Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [ht, ← hπ, Category.assoc]
  obtain ⟨Y, s, r, hsr, hrs⟩ := IsIdempotentComplete.idempotents_split (⨁ X) e (by
    rw [Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, he])
  let c : Enriched.WeightedCocone W F := {
    pt := Y
    ι d := ModuleCat.ofHom (Y := ModuleCat.of k (F.obj d ⟶ Y)) (Linear.rightComp k _ r ∘ₗ t d)
    naturality d d' := ModuleCat.MonoidalCategory.tensor_ext fun f w =>
      (congrArg (· ≫ r) (ht f w)).trans (Category.assoc _ _ _) }
  refine ⟨c, (B.isColimit_iff_exists c).2 ⟨fun i => s ≫ biproduct.π X i, fun d w i => ?_, ?_⟩⟩
  · change (t d w ≫ r) ≫ s ≫ biproduct.π X i = m (B.coord i d w)
    rw [Category.assoc, reassoc_of% hrs, reassoc_of% he, hπ]
  · change ∑ i, (s ≫ biproduct.π X i) ≫ t (B.obj i) (B.elt i) ≫ r = (1 : k) • 𝟙 Y
    have h : s ≫ e ≫ r = 𝟙 Y := by rw [← hrs, Category.assoc, hsr, Category.comp_id, hsr]
    rw [one_smul, ← h, Preadditive.sum_comp, Preadditive.comp_sum]
    simp only [Category.assoc]

end Weighted

section Matrix

variable {J : Type u} [Fintype J] (X : J → C) (e : ∀ i j, X i ⟶ X j)

variable (k) in
/-- The maps to the objects `X i` that an idempotent matrix `e` keeps. -/
def fixedSubmodule (x : C) : Submodule k (∀ i, x ⟶ X i) where
  carrier := {f | ∀ l, ∑ i, f i ≫ e i l = f l}
  add_mem' hf hg l := by
    simp only [Pi.add_apply, Preadditive.add_comp, Finset.sum_add_distrib, hf l, hg l]
  zero_mem' l := by simp
  smul_mem' a f hf l := by
    simp only [Pi.smul_apply, Linear.smul_comp, ← Finset.smul_sum, hf l]

variable (k) in
/-- The maps that an idempotent matrix keeps, as a weight on the full subcategory of the objects. -/
def matrixWeight : EnrichedFunctor (ModuleCat.{u} k) (InducedCategory C X)ᵒᵖ (ModuleCat.{u} k) where
  obj c := ModuleCat.of k (fixedSubmodule k X e (X c.unop))
  map c c' := ModuleCat.ofHom (X := c'.unop ⟶ c.unop) {
    toFun g := ModuleCat.ofHom {
      toFun f := (⟨fun i => g.hom ≫ f.1 i, fun l => by
        simp only [Category.assoc, ← Preadditive.comp_sum, f.2 l]⟩ :
          fixedSubmodule k X e (X c'.unop))
      map_add' f f' := Subtype.ext (funext fun i => Preadditive.comp_add _ _ _ _ _ _)
      map_smul' a f := Subtype.ext (funext fun i => Linear.comp_smul _ _ _ _ _ _) }
    map_add' g g' := ModuleCat.hom_ext (LinearMap.ext fun f => Subtype.ext (funext fun i =>
      Preadditive.add_comp _ _ _ _ _ _))
    map_smul' a g := ModuleCat.hom_ext (LinearMap.ext fun f => Subtype.ext (funext fun i =>
      Linear.smul_comp _ _ _ _ _ _)) }
  map_id c := ModuleCat.hom_ext (LinearMap.ext_ring (ModuleCat.hom_ext (LinearMap.ext fun f =>
    Subtype.ext (funext fun i => (congrArg (· ≫ f.1 i) (one_smul k (𝟙 (X c.unop)))).trans
      ((Category.id_comp (f.1 i)).trans (one_smul k (f.1 i)).symm)))))
  map_comp c c' c'' := ModuleCat.MonoidalCategory.tensor_ext fun g h => ModuleCat.hom_ext
    (LinearMap.ext fun f => Subtype.ext (funext fun i => Category.assoc _ _ (f.1 i)))

variable {X e} in
/-- The rows of an idempotent matrix are a dual basis of the maps that it keeps. -/
def matrixDualBasis (he : ∀ i l, ∑ j, e i j ≫ e j l = e i l) : DualBasis (matrixWeight k X e) where
  ι := J
  fintype := inferInstance
  obj i := i
  elt i := (⟨e i, he i⟩ : fixedSubmodule k X e (X i))
  coord i _ := {
    toFun f := InducedCategory.homMk (f.1 i)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  coord_act _ _ _ _ _ := rfl
  sum_act c f := Subtype.ext (funext fun l => (map_sum (LinearMap.proj (R := k) l ∘ₗ
    (fixedSubmodule k X e (X c)).subtype) _ _).trans (f.2 l))

variable {X e} in
/-- In a linear category with all absolute colimits every idempotent matrix splits. -/
theorem exists_splitting [Enriched.HasAbsoluteColimits (ModuleCat.{u} k) C]
    (he : ∀ i l, ∑ j, e i j ≫ e j l = e i l) : ∃ (P : C) (s : ∀ i, P ⟶ X i) (r : ∀ i, X i ⟶ P),
      (∀ i j, r i ≫ s j = e i j) ∧ ∑ i, s i ≫ r i = 𝟙 P := by
  let B := matrixDualBasis (k := k) he
  obtain ⟨c, hc⟩ := (Enriched.HasAbsoluteColimits.hasWeightedColimit _ _ B.isAbsoluteWeight
    (linearFunctor (inducedFunctor X))).exists_isColimit
  obtain ⟨s, h₁, h₂⟩ := (B.isColimit_iff_exists c).1 hc
  exact ⟨c.pt, s, fun i => (c.ι i).hom (B.elt i), fun i j => h₁ i (B.elt i) j,
    h₂.trans (one_smul k (𝟙 c.pt))⟩

end Matrix

variable (k C) in
/-- **Cauchy complete linear categories**: a linear category has finite direct sums and splittings
of idempotents exactly if it has all absolute colimits, that is, the colimits with a weight such
that every linear functor preserves them. -/
theorem isCauchyComplete_iff_hasAbsoluteColimits :
    IsCauchyComplete C ↔ Enriched.HasAbsoluteColimits (ModuleCat.{u} k) C := by
  constructor
  · intro h
    refine ⟨fun D _ W hW F => ?_⟩
    obtain ⟨B⟩ := isAbsoluteWeight_iff.1 hW
    exact B.hasWeightedColimit F
  · intro h
    have h₁ : HasFiniteBiproducts C := ⟨fun n => ⟨fun F => by
      obtain ⟨P, s, r, h, h'⟩ := exists_splitting (k := k) (J := ULift.{u} (Fin n))
        (X := fun i => F i.down)
        (e := fun i j => if h : i.down = j.down then eqToHom (congrArg F h) else 0) fun i l => by
          rw [Finset.sum_eq_single i (fun j _ hj => by
            rw [dif_neg fun h => hj (ULift.ext _ _ h.symm), zero_comp])
            (fun h => absurd (Finset.mem_univ i) h), dif_pos rfl, eqToHom_refl, Category.id_comp]
      let b : Bicone F := {
        pt := P
        π j := s ⟨j⟩
        ι j := r ⟨j⟩
        ι_π i j := by convert h ⟨i⟩ ⟨j⟩ }
      exact hasBiproduct_of_total b ((Equiv.ulift.symm.sum_comp fun i => s i ≫ r i).trans h')⟩⟩
    have h₂ : IsIdempotentComplete C := ⟨fun X p hp => by
      obtain ⟨P, s, r, h, h'⟩ := exists_splitting (k := k) (J := PUnit.{u + 1}) (X := fun _ => X)
        (e := fun _ _ => p) (by simpa using hp)
      exact ⟨P, s .unit, r .unit, by simpa using h', h .unit .unit⟩⟩
    exact { h₁, h₂ with }

end Supplements.CauchyAgreement
