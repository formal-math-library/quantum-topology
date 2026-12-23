/-
Adjoints of sectors in a dicategory object of conformal nets.
-/
import Canon.ConformalNet.Adjunction
import Canon.Lemmas.StatementNotions.ConformalNets.IntertwinerCells
import Canon.Lemmas.FieldTheoryResults.ConformalNets.ReadingSector
import Canon.Lemmas.VonNeumann.AdjunctionReverse
import Canon.Lemmas.VonNeumann.AdjunctionSeparable
import Canon.Lemmas.VonNeumann.AdjunctionStandard
import Canon.StatementNotions.Dicategory.HomBicategory
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Adjoints of sectors in a dicategory object of conformal nets

The morphisms between two nets in a dicategory object of conformal nets form a bicategory. A
dualisable sector has there one sector as adjoint on both sides: the adjunction of bimodules is
carried over by realised fusion.

## Main results

* `StatementNotions.ConformalNets.exists_adjoints`: the two adjunctions.
-/

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConformalNets FieldTheoryResults.Dicategory ConformalNet
  VonNeumannAlgebra StatementNotions.CellClasses

universe w v u

noncomputable section

namespace StatementNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- A reading of the sectors between two finite nets in a bicategory: defects become objects,
separable sectors 1-morphisms and maps of their bimodules 2-morphisms, the chosen Connes fusions
becoming composites and the chosen vacuum sectors identities. -/
structure SectorReading (O : FieldTheoryResults.ConformalNets.Operations) (A B : FiniteNet) (W : Type u)
    [Bicategory.{w, v} W] where
  /-- The object of a defect. -/
  obj : Defect A B → W
  /-- The 1-morphism of a sector. -/
  two : ∀ {D E : Defect A B}, DefectSector D E → (obj D ⟶ obj E)
  /-- The 2-morphism of an intertwiner. -/
  three : ∀ {D E : Defect A B} {H K : DefectSector D E},
    (H.sector.toBimodule ⟶ K.sector.toBimodule) → (two H ⟶ two K)
  /-- The identity intertwiner becomes the identity. -/
  three_id : ∀ {D E : Defect A B} (H : DefectSector D E),
    three (𝟙 H.sector.toBimodule) = 𝟙 (two H)
  /-- Composites of intertwiners become composites. -/
  three_comp : ∀ {D E : Defect A B} {H K L : DefectSector D E}
    (f : H.sector.toBimodule ⟶ K.sector.toBimodule)
    (g : K.sector.toBimodule ⟶ L.sector.toBimodule), three (f ≫ g) = three f ≫ three g
  /-- The chosen fusion is the composite. -/
  comp : ∀ {D E F : Defect A B} (H : DefectSector D E) (K : DefectSector E F),
    two H ≫ two K ≅ two (O.vertical H K)
  /-- The comparisons are natural. -/
  comp_natural : ∀ {D E F : Defect A B} {H H' : DefectSector D E} {K K' : DefectSector E F}
    (f : H.sector.toBimodule ⟶ H'.sector.toBimodule)
    (g : K.sector.toBimodule ⟶ K'.sector.toBimodule),
    (three f ▷ two K ≫ two H' ◁ three g) ≫ (comp H' K').hom =
      (comp H K).hom ≫ three ((verticalReal O H K).map (verticalReal O H' K') f g)
  /-- The chosen vacuum sector is the identity. -/
  unit : ∀ D : Defect A B, 𝟙 (obj D) ≅ two (O.vacuum D)
  /-- The associator is the associator of Connes fusion. -/
  comp_assoc : ∀ {D E F G : Defect A B} (H : DefectSector D E) (K : DefectSector E F)
    (L : DefectSector F G),
    (comp H K).hom ▷ two L ≫ (comp (O.vertical H K) L).hom ≫
        three (Realisation.assoc (verticalReal O H K) (verticalReal O (O.vertical H K) L)
          (verticalReal O K L) (verticalReal O H (O.vertical K L))).hom =
      (α_ (two H) (two K) (two L)).hom ≫ two H ◁ (comp K L).hom ≫ (comp H (O.vertical K L)).hom
  /-- The left unitor is the left unitor of Connes fusion. -/
  comp_left : ∀ {D E : Defect A B} (K : DefectSector D E),
    (λ_ (two K)).hom = (unit D).hom ▷ two K ≫ (comp (O.vacuum D) K).hom ≫
      three ((verticalReal O (O.vacuum D) K).leftUnit (vacuumReal O D)).hom
  /-- The right unitor is the right unitor of Connes fusion. -/
  comp_right : ∀ {D E : Defect A B} (H : DefectSector D E),
    (ρ_ (two H)).hom = two H ◁ (unit E).hom ≫ (comp H (O.vacuum E)).hom ≫
      three ((verticalReal O H (O.vacuum E)).rightUnit (vacuumReal O E)).hom

namespace SectorReading

variable {O : FieldTheoryResults.ConformalNets.Operations} {A B : FiniteNet} {W : Type u}
  [Bicategory.{w, v} W] (Φ : SectorReading O A B W)

/-- **An adjunction of bimodules becomes an adjunction in the bicategory.** -/
theorem nonempty_adjunction {D E : Defect A B} {H : DefectSector D E} {K : DefectSector E D}
    (a : Bimodule.Adjunction (O.standard D) (O.standard E) H.sector.toBimodule
      K.sector.toBimodule) : Nonempty (Bicategory.Adjunction (Φ.two K) (Φ.two H)) := by
  let L := O.vertical H K
  let L' := O.vertical K H
  let xy := verticalReal O H K
  let yx := verticalReal O K H
  let η : 𝟙 (Φ.obj E) ⟶ Φ.two K ≫ Φ.two H := (Φ.unit E).hom ≫
    Φ.three (Realisation.adjointUnit a (vacuumReal O E) yx) ≫ (Φ.comp K H).inv
  let ε : Φ.two H ≫ Φ.two K ⟶ 𝟙 (Φ.obj D) := (Φ.comp H K).hom ≫
    Φ.three (Realisation.adjointCounit a (vacuumReal O D) xy) ≫ (Φ.unit D).inv
  refine ⟨⟨η, ε, ?_, ?_⟩⟩
  · have n₁ := Φ.comp_natural (Realisation.adjointUnit a (vacuumReal O E) yx)
      (𝟙 K.sector.toBimodule)
    rw [Φ.three_id, whiskerLeft_id, Category.comp_id] at n₁
    have n₂ := Φ.comp_natural (𝟙 K.sector.toBimodule)
      (Realisation.adjointCounit a (vacuumReal O D) xy)
    rw [Φ.three_id, id_whiskerRight, Category.id_comp] at n₂
    have hA := Φ.comp_assoc K H K
    have hA' : (α_ (Φ.two K) (Φ.two H) (Φ.two K)).hom ≫ Φ.two K ◁ (Φ.comp H K).hom =
        (Φ.comp K H).hom ▷ Φ.two K ≫ (Φ.comp L' K).hom ≫
          Φ.three (Realisation.assoc yx (verticalReal O L' K) xy (verticalReal O K L)).hom ≫
            (Φ.comp K L).inv := by
      rw [reassoc_of% hA, Iso.hom_inv_id, Category.comp_id]
    rw [← cancel_mono (ρ_ (Φ.two K)).hom]
    calc leftZigzag η ε ≫ (ρ_ (Φ.two K)).hom
        = (Φ.unit E).hom ▷ Φ.two K ≫
            Φ.three (Realisation.adjointUnit a (vacuumReal O E) yx) ▷ Φ.two K ≫
            (Φ.comp K H).inv ▷ Φ.two K ≫
            ((α_ (Φ.two K) (Φ.two H) (Φ.two K)).hom ≫ Φ.two K ◁ (Φ.comp H K).hom) ≫
              Φ.two K ◁ Φ.three (Realisation.adjointCounit a (vacuumReal O D) xy) ≫
                Φ.two K ◁ (Φ.unit D).inv ≫ (ρ_ (Φ.two K)).hom := by
          simp [leftZigzag, η, ε, bicategoricalComp]
      _ = (Φ.unit E).hom ▷ Φ.two K ≫ (Φ.comp (O.vacuum E) K).hom ≫
            Φ.three ((verticalReal O (O.vacuum E) K).leftUnit (vacuumReal O E)).hom := by
          rw [hA', Φ.comp_right K, whiskerLeft_inv_hom_assoc]
          simp only [Category.assoc, inv_hom_whiskerRight_assoc]
          rw [reassoc_of% n₁, reassoc_of% n₂, Iso.inv_hom_id_assoc, ← Φ.three_comp,
            ← Φ.three_comp, ← Φ.three_comp,
            Realisation.zigzag_second a (vacuumReal O D) (vacuumReal O E) xy yx
              (verticalReal O (O.vacuum E) K) (verticalReal O L' K) (verticalReal O K L)
              (verticalReal O K (O.vacuum D))]
      _ = _ := by
          rw [← Φ.comp_left K, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · have n₁ := Φ.comp_natural (𝟙 H.sector.toBimodule)
      (Realisation.adjointUnit a (vacuumReal O E) yx)
    rw [Φ.three_id, id_whiskerRight, Category.id_comp] at n₁
    have n₂ := Φ.comp_natural (Realisation.adjointCounit a (vacuumReal O D) xy)
      (𝟙 H.sector.toBimodule)
    rw [Φ.three_id, whiskerLeft_id, Category.comp_id] at n₂
    have hA := Φ.comp_assoc H K H
    have hA' : Φ.two H ◁ (Φ.comp K H).inv ≫ (α_ (Φ.two H) (Φ.two K) (Φ.two H)).inv ≫
        (Φ.comp H K).hom ▷ Φ.two H = (Φ.comp H L').hom ≫
          Φ.three (Realisation.assoc xy (verticalReal O L H) yx (verticalReal O H L')).inv ≫
            (Φ.comp L H).inv := by
      have h₁ : Φ.three (Realisation.assoc xy (verticalReal O L H) yx (verticalReal O H L')).hom ≫
          Φ.three (Realisation.assoc xy (verticalReal O L H) yx (verticalReal O H L')).inv =
            𝟙 _ := by
        rw [← Φ.three_comp, Iso.hom_inv_id, Φ.three_id]
      have h₂ : (Φ.comp H K).hom ▷ Φ.two H = (α_ (Φ.two H) (Φ.two K) (Φ.two H)).hom ≫
          Φ.two H ◁ (Φ.comp K H).hom ≫ (Φ.comp H L').hom ≫
            Φ.three (Realisation.assoc xy (verticalReal O L H) yx (verticalReal O H L')).inv ≫
              (Φ.comp L H).inv := by
        rw [← reassoc_of% hA, reassoc_of% h₁, Iso.hom_inv_id, Category.comp_id]
      rw [h₂, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
    rw [← cancel_mono (λ_ (Φ.two H)).hom]
    calc rightZigzag η ε ≫ (λ_ (Φ.two H)).hom
        = Φ.two H ◁ (Φ.unit E).hom ≫
            Φ.two H ◁ Φ.three (Realisation.adjointUnit a (vacuumReal O E) yx) ≫
            (Φ.two H ◁ (Φ.comp K H).inv ≫ (α_ (Φ.two H) (Φ.two K) (Φ.two H)).inv ≫
              (Φ.comp H K).hom ▷ Φ.two H) ≫
              Φ.three (Realisation.adjointCounit a (vacuumReal O D) xy) ▷ Φ.two H ≫
                (Φ.unit D).inv ▷ Φ.two H ≫ (λ_ (Φ.two H)).hom := by
          simp [rightZigzag, η, ε, bicategoricalComp]
      _ = Φ.two H ◁ (Φ.unit E).hom ≫ (Φ.comp H (O.vacuum E)).hom ≫
            Φ.three ((verticalReal O H (O.vacuum E)).rightUnit (vacuumReal O E)).hom := by
          rw [hA', Φ.comp_left H, inv_hom_whiskerRight_assoc]
          simp only [Category.assoc]
          rw [reassoc_of% n₁, reassoc_of% n₂, Iso.inv_hom_id_assoc, ← Φ.three_comp,
            ← Φ.three_comp, ← Φ.three_comp,
            Realisation.zigzag_first a (vacuumReal O D) (vacuumReal O E) xy yx
              (verticalReal O H (O.vacuum E)) (verticalReal O H L') (verticalReal O L H)
              (verticalReal O (O.vacuum D) H)]
      _ = _ := by
          rw [← Φ.comp_right H, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **A dualisable sector has both adjoints**, given by one separable sector. -/
theorem exists_adjoints {D E : Defect A B} (H : DefectSector D E) (h : H.sector.IsDualizable) :
    ∃ K : DefectSector E D, Nonempty (Bicategory.Adjunction (Φ.two K) (Φ.two H)) ∧
      Nonempty (Bicategory.Adjunction (Φ.two H) (Φ.two K)) := by
  obtain ⟨K, S, T, ⟨a⟩⟩ := h
  obtain ⟨b⟩ := a.nonempty_symm
  have := D.separable BiInterval.standard
  have := E.separable BiInterval.standard
  have hK := a.separableSpace'
  obtain ⟨a'⟩ := a.nonempty_congrStandard (O.standard D) (O.standard E)
  obtain ⟨b'⟩ := b.nonempty_congrStandard (O.standard E) (O.standard D)
  exact ⟨⟨K, hK⟩, Φ.nonempty_adjunction a', Φ.nonempty_adjunction (K := H) (H := ⟨K, hK⟩) b'⟩

end SectorReading

section Reading

attribute [local instance] TwoCell.category

variable {A B : FiniteNet} {O : FieldTheoryResults.ConformalNets.Operations}
  {C : Dicategory ConcreteTwoCategory.smc.{1, 0}} (h : IsNetsDicategory O C.toTransformations)

/-- A defect as a 1-morphism. -/
def defectMor (D : Defect A B) : HomBicategory C ((netCell h.operations.cells).obj A)
    ((netCell h.operations.cells).obj B) :=
  ⟨defectOf h D, src_defectCell _ D, tgt_defectCell _ D⟩

/-- A sector as a 2-morphism. -/
def sectorMor {D E : Defect A B} (H : DefectSector D E) : defectMor h D ⟶ defectMor h E :=
  ⟨sectorOf h H, src_sectorCell _ H, tgt_sectorCell _ H⟩

/-- A map of bimodules as a 3-morphism. -/
def bimoduleMor {D E : Defect A B} {H L : DefectSector D E}
    (f : H.sector.toBimodule ⟶ L.sector.toBimodule) : sectorMor h H ⟶ sectorMor h L :=
  ⟨mapOf h f, (isEqUpTo_map (sectorCell_source _) _).isEqToHom
      (IsEqToHom.map (defectCell h.operations.cells) (h := IsEqToHom.refl _)),
    (isEqUpTo_map (sectorCell_target _) _).isEqToHom
      (IsEqToHom.map (defectCell h.operations.cells) (h := IsEqToHom.refl _))⟩

/-- The identity between equal 2-morphisms is one of 2-cells. -/
theorem isEqToHom_eqToHom_val {a b : C.C₀.carrier} {D E : HomBicategory C a b} {H L : D ⟶ E}
    (e : H = L) : IsEqToHom (eqToHom e).1 := by
  subst e
  exact IsEqToHom.refl _

/-- The identity between equal 2-morphisms above a 2-morphism is one. -/
theorem isEqToHom_whiskerRight {a b : C.C₀.carrier} {D E F : HomBicategory C a b} {H L : D ⟶ E}
    (e : H = L) (M : E ⟶ F) : IsEqToHom ((eqToIso e).hom ▷ M).1 := by
  subst e
  rw [eqToIso_refl, Iso.refl_hom, id_whiskerRight]
  exact IsEqToHom.refl _

/-- The identity between equal 2-morphisms below a 2-morphism is one. -/
theorem isEqToHom_whiskerLeft {a b : C.C₀.carrier} {D E F : HomBicategory C a b} {H L : E ⟶ F}
    (M : D ⟶ E) (e : H = L) : IsEqToHom (M ◁ (eqToIso e).hom).1 := by
  subst e
  rw [eqToIso_refl, Iso.refl_hom, whiskerLeft_id]
  exact IsEqToHom.refl _

/-- Composition with an identity of equal objects does not change a morphism. -/
theorem isEqUpTo_comp_right {X : Type*} [Category X] {x y z : X} (f : x ⟶ y) {g : y ⟶ z}
    (hg : IsEqToHom g) : IsEqUpTo (f ≫ g) f := by
  obtain ⟨rfl, rfl⟩ := hg
  exact ⟨rfl, rfl, by simp⟩

/-- Composition with an identity of equal objects does not change a morphism. -/
theorem isEqUpTo_comp_left {X : Type*} [Category X] {x y z : X} {f : x ⟶ y} (g : y ⟶ z)
    (hf : IsEqToHom f) : IsEqUpTo (f ≫ g) g := by
  obtain ⟨rfl, rfl⟩ := hf
  exact ⟨rfl, rfl, by simp⟩

/-- The composite of two sectors is their chosen fusion. -/
theorem sectorMor_comp {D E F : Defect A B} (H : DefectSector D E) (L : DefectSector E F) :
    sectorMor h H ≫ sectorMor h L = sectorMor h (O.vertical H L) :=
  Subtype.ext (compV_sectorCell h.operations H L _)

/-- The identity of a defect is its vacuum sector. -/
theorem id_defectMor (D : Defect A B) : 𝟙 (defectMor h D) = sectorMor h (O.vacuum D) :=
  Subtype.ext (idCell₂_defectCell h.operations D)

/-- **The sectors between two nets, read in the bicategory of morphisms.** -/
def sectorReading (A B : FiniteNet) : SectorReading O A B
    (HomBicategory C ((netCell h.operations.cells).obj A)
      ((netCell h.operations.cells).obj B)) where
  obj D := defectMor h D
  two H := sectorMor h H
  three f := bimoduleMor h f
  three_id H := Subtype.ext ((congrArg (sectorCell h.operations.cells).map
    (eq_bimoduleHom (𝟙 _) (𝟙 _) rfl rfl rfl).symm).trans
      ((sectorCell h.operations.cells).map_id _))
  three_comp f g := Subtype.ext ((congrArg (sectorCell h.operations.cells).map
    (eq_bimoduleHom (f ≫ g) (bimoduleHom f ≫ bimoduleHom g) rfl rfl rfl).symm).trans
      ((sectorCell h.operations.cells).map_comp _ _))
  comp H L := eqToIso (sectorMor_comp h H L)
  comp_natural {D E F H H' L L'} f g := by
    have hc : bimoduleMor h f ▷ sectorMor h L ≫ sectorMor h H' ◁ bimoduleMor h g =
        TwoCell.vcompMap (bimoduleMor h f) (bimoduleMor h g) :=
      (TwoCell.vcompMap_comp _ _ _ _).symm.trans (by rw [Category.id_comp, Category.comp_id])
    rw [hc]
    exact TwoCell.hom_ext ((isEqUpTo_comp_right _
      (isEqToHom_eqToHom_val (sectorMor_comp h H' L'))).trans ((isEqUpTo_vcomp h f g _ _ _).trans
        (isEqUpTo_comp_left _ (isEqToHom_eqToHom_val (sectorMor_comp h H L))).symm))
  unit D := eqToIso (id_defectMor h D)
  comp_assoc H L M := TwoCell.hom_ext
    ((isEqUpTo_comp_left _ (isEqToHom_whiskerRight (sectorMor_comp h H L) (sectorMor h M))).trans
      ((isEqUpTo_comp_left _ (isEqToHom_eqToHom_val (sectorMor_comp h (O.vertical H L) M))).trans
        ((isEqUpTo_vassoc h H L M (by simp) (by simp)).symm.trans
          ((TwoCell.isEqUpTo_vassoc rfl rfl rfl).symm.trans (isEqUpTo_comp_right _
            (isEqToHom_comp (isEqToHom_whiskerLeft (sectorMor h H) (sectorMor_comp h L M))
              (isEqToHom_eqToHom_val (sectorMor_comp h H (O.vertical L M))))).symm))))
  comp_left {D E} L := TwoCell.hom_ext ((TwoCell.isEqUpTo_topId _).trans
    ((isEqUpTo_topId h L).trans ((isEqUpTo_comp_left _
      (isEqToHom_whiskerRight (id_defectMor h D) (sectorMor h L))).trans (isEqUpTo_comp_left _
        (isEqToHom_eqToHom_val (sectorMor_comp h (O.vacuum D) L)))).symm))
  comp_right {D E} H := TwoCell.hom_ext ((TwoCell.isEqUpTo_bottomId _).trans
    ((isEqUpTo_bottomId h H).trans ((isEqUpTo_comp_left _
      (isEqToHom_whiskerLeft (sectorMor h H) (id_defectMor h E))).trans (isEqUpTo_comp_left _
        (isEqToHom_eqToHom_val (sectorMor_comp h H (O.vacuum E))))).symm))

end Reading

end StatementNotions.ConformalNets
