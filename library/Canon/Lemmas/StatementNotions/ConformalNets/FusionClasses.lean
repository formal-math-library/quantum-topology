/-
Fusion of defects as composition in a dicategory object of conformal nets.
-/
import Canon.Lemmas.StatementNotions.ConformalNets.SectorClasses
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalHalves

/-!
# Fusion of defects as composition in a dicategory object of conformal nets

The comparison of a chosen fusion of two defects with any other is an isomorphism of 1-cells. Its
companions are natural for horizontal fusion of sectors, carry the associator to the associator of
fusion and the identity cells to the identity sectors.

## Main results

* `StatementNotions.ConformalNets.sameClass_horizontal`: naturality.
* `StatementNotions.ConformalNets.sameClass_associator`: the associator.
* `StatementNotions.ConformalNets.sameClass_leftUnit`,
  `StatementNotions.ConformalNets.sameClass_rightUnit`: the identity cells.
-/

open CategoryTheory FieldTheoryResults FieldTheoryResults.ConformalNets FieldTheoryResults.Dicategory ConformalNet
  VonNeumannAlgebra StatementNotions.CellClasses

noncomputable section

namespace StatementNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

/-- Equal morphisms with equal ends are equal up to equalities of their ends. -/
theorem isEqUpTo_of_heq {X : Type*} [Category X] {x y x' y' : X} {f : x ⟶ y} {g : x' ⟶ y'}
    (hx : x = x') (hy : y = y') (h : HEq f g) : IsEqUpTo f g := by
  subst hx hy
  obtain rfl := eq_of_heq h
  exact isEqUpTo_refl f

variable {A B B' N : FiniteNet} {O : FieldTheoryResults.ConformalNets.Operations}
  {C : Transformations ConcreteTwoCategory.smc.{1, 0}} (h : IsNetsDicategory O C)

/-- The 1-cell of a defect. -/
abbrev defectOf (D : Defect A B) : C.C₁.carrier := (defectCell h.operations.cells).obj ⟨A, B, D⟩

/-- The 2-cell of a sector. -/
abbrev sectorOf {D E : Defect A B} (H : DefectSector D E) : C.C₂.carrier :=
  (sectorCell h.operations.cells).obj ⟨A, B, D, E, H⟩

/-- The isomorphism of 1-cells of an isomorphism of defects. -/
abbrev isoOf {D E : Defect A B} (α : DefectIso D.net E.net) :
    defectOf h D ≅ defectOf h E :=
  (defectCell h.operations.cells).mapIso (defectIso α)

/-- The first half of the switch joins two whiskers composed vertically to every horizontal fusion
of the two sectors. -/
theorem joins_whiskers {D₁ E₁ : Defect A B} {D₂ E₂ : Defect B B'} {F₁ F₂ : Defect A B'}
    {φ : BicolouredNet.Fusion D₁.net D₂.net F₁.net} {ψ : BicolouredNet.Fusion E₁.net E₂.net F₂.net}
    {H : DefectSector D₁ E₁} {L : DefectSector D₂ E₂} {P : DefectSector F₁ F₂}
    (w : Sector.IsHorizontalFusion φ ψ H.sector L.sector P.sector)
    (e : C.tgt₀ (C.src₁ (sectorOf h H)) = C.src₀ (C.src₁ (sectorOf h L))) :
    Joins C.toCells (isoOf h (fusionIso O φ)).hom (isoOf h (fusionIso O ψ)).hom
      (sectorOf h (O.vertical (O.whiskerRight H D₂) (O.whiskerLeft E₁ L))) (sectorOf h P) := by
  obtain ⟨Ω, -, -, -, hs, -⟩ := h.interchange.vacuumFusion
  obtain ⟨-, -, Y, c, σ, -, ⟨-, ⟨hu, hl⟩, -⟩, -⟩ := hs H L _ _ e
    (functorOfEq_obj_heq _ _) (functorOfEq_obj_heq _ _)
  have j := (joins_sectorCell h.operations.cells σ).trans ((isUnitaryOver_horizontal O
    c.isHorizontalFusionUnitary.isHorizontalFusion w).joins h.operations.cells)
  have k {D E : Defect A B'} (δ : DefectIso D.net E.net)
      (u : (⟨A, B', D⟩ : DefectObj) ⟶ ⟨A, B', D⟩) (hu : u = 𝟙 _) :
      (defectCell h.operations.cells).map u ≫ (isoOf h δ).hom = (isoOf h δ).hom := by
    rw [hu, CategoryTheory.Functor.map_id, Category.id_comp]
  exact k _ _ hu ▸ k _ _ hl ▸ j

/-- **Companions of comparisons are natural for horizontal fusion.** -/
theorem sameClass_horizontal {D₁ E₁ : Defect A B} {D₂ E₂ : Defect B B'} {F₁ F₂ : Defect A B'}
    (φ : BicolouredNet.Fusion D₁.net D₂.net F₁.net) (ψ : BicolouredNet.Fusion E₁.net E₂.net F₂.net)
    (H : DefectSector D₁ E₁) (L : DefectSector D₂ E₂) (P : DefectSector F₁ F₂)
    (w : Sector.IsHorizontalFusion φ ψ H.sector L.sector P.sector) {c d : C.C₂.carrier}
    (hc : IsCompanion C.toOperations (isoOf h (fusionIso O φ)).hom c)
    (hd : IsCompanion C.toOperations (isoOf h (fusionIso O ψ)).hom d)
    (e : C.tgt₀ (C.src₁ (sectorOf h H)) = C.src₀ (defectOf h D₂))
    (e' : C.tgt₀ (defectOf h E₁) = C.src₀ (C.src₁ (sectorOf h L)))
    (e₁ : C.tgt₁ (C.whR (sectorOf h H) (defectOf h D₂) e) =
      C.src₁ (C.whL (defectOf h E₁) (sectorOf h L) e'))
    (e₂ : C.tgt₁ (C.compV _ _ e₁) = C.src₁ d) (e₃ : C.tgt₁ c = C.src₁ (sectorOf h P)) :
    SameClass C.toCells (C.compV (C.compV (C.whR (sectorOf h H) (defectOf h D₂) e)
      (C.whL (defectOf h E₁) (sectorOf h L) e') e₁) d e₂) (C.compV c (sectorOf h P) e₃) := by
  have hR := whR_sectorCell h.operations H D₂ e
  have hL := whL_sectorCell h.operations E₁ L e'
  have key := compV_sectorCell h.operations (O.whiskerRight H D₂) (O.whiskerLeft E₁ L)
    (by rw [← hR, ← hL]; exact e₁)
  have w' := joins_whiskers h w
    (e.trans (congrArg C.src₀ (src_sectorCell h.operations.cells L).symm))
  have hV : C.compV _ _ e₁ = (sectorCell h.operations.cells).obj
      ⟨A, B', _, _, O.vertical (O.whiskerRight H D₂) (O.whiskerLeft E₁ L)⟩ := by
    rw [← key]
    congr 1
  refine Joins.sameClass_square (φ := isoOf h (fusionIso O φ)) (ψ := isoOf h (fusionIso O ψ)) ?_
    hc hd e₂ e₃
  rw [hV]
  exact w'

/-- The left identity cell of a defect is any left identity sector. -/
theorem sameClass_leftUnit {D F : Defect A B}
    (φ : BicolouredNet.Fusion (Defect.identity A).net D.net F.net) (L : DefectSector F D)
    (w : L.sector.IsLeftIdentity φ) {c : C.C₂.carrier}
    (hc : IsCompanion C.toOperations (isoOf h (fusionIso O φ)).hom c)
    (e : C.tgt₁ c = C.src₁ (sectorOf h L)) :
    SameClass C.toCells (C.leftIdCell (defectOf h D)) (C.compV c (sectorOf h L) e) := by
  have j := (isUnitaryOver_leftUnit O w).joins h.operations.cells
  rw [← leftIdCell_defectCell h.operations] at j
  have ht : C.tgt₁ (C.leftIdCell (defectOf h D)) = defectOf h D := j.elim fun _ w => w.2.left
  have hi : IsEqUpTo (isoOf h (DefectIso.refl D.net)).hom (𝟙 (defectOf h D)) :=
    (IsEqToHom.map (defectCell h.operations.cells) (h := IsEqToHom.refl _)).isEqUpTo rfl
  have e₁ : C.tgt₁ (C.leftIdCell (defectOf h D)) = C.src₁ (C.idCell₂ (defectOf h D)) :=
    ht.trans (C.src₁_idCell₂ _).symm
  exact (sameClass_bottomId _ e₁).symm.trans (Joins.sameClass_square
    (φ := isoOf h (fusionIso O φ)) (ψ := Iso.refl (defectOf h D)) (j.congr (isEqUpTo_refl _) hi) hc
    (isCompanion_id _) e₁ e)

/-- The right identity cell of a defect is any right identity sector. -/
theorem sameClass_rightUnit {D F : Defect A B}
    (φ : BicolouredNet.Fusion D.net (Defect.identity B).net F.net) (L : DefectSector F D)
    (w : L.sector.IsRightIdentity φ) {c : C.C₂.carrier}
    (hc : IsCompanion C.toOperations (isoOf h (fusionIso O φ)).hom c)
    (e : C.tgt₁ c = C.src₁ (sectorOf h L)) :
    SameClass C.toCells (C.rightIdCell (defectOf h D)) (C.compV c (sectorOf h L) e) := by
  have j := (isUnitaryOver_rightUnit O w).joins h.operations.cells
  rw [← rightIdCell_defectCell h.operations] at j
  have ht : C.tgt₁ (C.rightIdCell (defectOf h D)) = defectOf h D := j.elim fun _ w => w.2.left
  have hi : IsEqUpTo (isoOf h (DefectIso.refl D.net)).hom (𝟙 (defectOf h D)) :=
    (IsEqToHom.map (defectCell h.operations.cells) (h := IsEqToHom.refl _)).isEqUpTo rfl
  have e₁ : C.tgt₁ (C.rightIdCell (defectOf h D)) = C.src₁ (C.idCell₂ (defectOf h D)) :=
    ht.trans (C.src₁_idCell₂ _).symm
  exact (sameClass_bottomId _ e₁).symm.trans (Joins.sameClass_square
    (φ := isoOf h (fusionIso O φ)) (ψ := Iso.refl (defectOf h D)) (j.congr (isEqUpTo_refl _) hi) hc
    (isCompanion_id _) e₁ e)

/-- The isomorphism of 1-cells of an isomorphism of defects lies over the identity of the source. -/
theorem isEqToHom_source {D E : Defect A B} (α : DefectIso D.net E.net) :
    IsEqToHom (C.s₀.toFunctor.map (isoOf h α).hom) :=
  (isEqUpTo_map (defectCell_source h.operations.cells) (defectIso α).hom).isEqToHom
    (IsEqToHom.map (netCell h.operations.cells) (h := IsEqToHom.refl _))

/-- It lies over the identity of the target. -/
theorem isEqToHom_target {D E : Defect A B} (α : DefectIso D.net E.net) :
    IsEqToHom (C.t₀.toFunctor.map (isoOf h α).hom) :=
  (isEqUpTo_map (defectCell_target h.operations.cells) (defectIso α).hom).isEqToHom
    (IsEqToHom.map (netCell h.operations.cells) (h := IsEqToHom.refl _))

/-- A companion of an isomorphism is one of any equal isomorphism. -/
theorem isCompanion_congr {D D' E E' : C.C₁.carrier} {φ : D ⟶ D'} {ψ : E ⟶ E'} {c : C.C₂.carrier}
    (hc : IsCompanion C.toOperations φ c) (w : IsEqUpTo φ ψ) : IsCompanion C.toOperations ψ c := by
  obtain ⟨rfl, rfl, w⟩ := w
  obtain rfl : φ = ψ := by simpa using w
  exact hc

/-- The isomorphisms of 1-cells of composable isomorphisms of defects compose. -/
theorem isoOf_trans {D E F : Defect A B} (α : DefectIso D.net E.net)
    (β : DefectIso E.net F.net) :
    (isoOf h (α.trans β)).hom = (isoOf h α).hom ≫ (isoOf h β).hom :=
  ((defectCell h.operations.cells).map_comp (defectIso α).hom (defectIso β).hom).symm ▸
    congrArg (defectCell h.operations.cells).map (DefectHom.ext rfl rfl fun _ _ => rfl)

/-- The associator of three defects is that of fusion. -/
theorem exists_isEqUpTo_hassoc (D : Defect A B) (E : Defect B B') (G : Defect B' N)
    (e : C.tgt₀ (defectOf h D) = C.src₀ (defectOf h E))
    (e' : C.tgt₀ (defectOf h E) = C.src₀ (defectOf h G)) :
    ∃ α : DefectIso (O.comp (O.comp D E) G).net (O.comp D (O.comp E G)).net,
      BicolouredNet.IsAssociator (O.fusion D E) (O.fusion (O.comp D E) G) (O.fusion E G)
        (O.fusion D (O.comp E G)) α ∧
          IsEqUpTo (C.hassoc (defectOf h D) (defectOf h E) (defectOf h G) e e').hom
            (isoOf h α).hom := by
  obtain ⟨f, α, hf, ⟨hs, ht⟩, hα, hA⟩ := h.hassoc D E G (defectOf h D) (defectOf h E)
    (defectOf h G) e e' (functorOfEq_obj_heq _ _) (functorOfEq_obj_heq _ _)
    (functorOfEq_obj_heq _ _)
  refine ⟨α, hA, isEqUpTo_of_heq ?_ ?_ (hf.trans ?_)⟩
  · simp only [defectOf, compH_defectCell h.operations]
  · simp only [defectOf, compH_defectCell h.operations]
  · rw [show f = (defectIso α).hom from DefectHom.ext hs ht fun I y => hα I y]
    exact (functorOfEq_map_heq _ _).symm

/-- The comparison of a fusion whose first defect is compared. -/
theorem exists_isEqUpTo_left {D D' : Defect A B} (δ : DefectIso D.net D'.net)
    (E : Defect B B') (w : IsEqUpTo (C.t₀.toFunctor.map (isoOf h δ).hom)
      (C.s₀.toFunctor.map (𝟙 (defectOf h E)))) :
    ∃ κ : DefectIso (O.comp D E).net (O.comp D' E).net,
      (∀ I, (∀ x, κ.hom I ((O.fusion D E).left I x) = (O.fusion D' E).left I (δ.hom _ x)) ∧
        ∀ y, κ.hom I ((O.fusion D E).right I y) = (O.fusion D' E).right I y) ∧
      IsEqUpTo (mapH (isoOf h δ).hom (𝟙 (defectOf h E)) w) (isoOf h κ).hom := by
  obtain ⟨κ, hκ, -⟩ := exists_fusedHom B.isConformal (O.fusion D E) (O.fusion D' E) δ
    (DefectIso.refl _)
  have hi : IsEqUpTo (𝟙 (defectOf h E)) (isoOf h (DefectIso.refl E.net)).hom :=
    ((IsEqToHom.map (defectCell h.operations.cells) (h := IsEqToHom.refl _)).isEqUpTo rfl).symm
  have w' := w.trans (hi.map C.s₀.toFunctor)
  exact ⟨κ, hκ, (isEqUpTo_mapH (isEqUpTo_refl _) hi w w').trans
    (isEqUpTo_mapH_defectIso h.operations δ (DefectIso.refl _) κ (fun I => (hκ I).1)
      (fun I => (hκ I).2) w')⟩

/-- The comparison of a fusion whose second defect is compared. -/
theorem exists_isEqUpTo_right (D : Defect A B) {E E' : Defect B B'}
    (ε : DefectIso E.net E'.net) (w : IsEqUpTo (C.t₀.toFunctor.map (𝟙 (defectOf h D)))
      (C.s₀.toFunctor.map (isoOf h ε).hom)) :
    ∃ κ : DefectIso (O.comp D E).net (O.comp D E').net,
      (∀ I, (∀ x, κ.hom I ((O.fusion D E).left I x) = (O.fusion D E').left I x) ∧
        ∀ y, κ.hom I ((O.fusion D E).right I y) = (O.fusion D E').right I (ε.hom _ y)) ∧
      IsEqUpTo (mapH (𝟙 (defectOf h D)) (isoOf h ε).hom w) (isoOf h κ).hom := by
  obtain ⟨κ, hκ, -⟩ := exists_fusedHom B.isConformal (O.fusion D E) (O.fusion D E')
    (DefectIso.refl _) ε
  have hi : IsEqUpTo (𝟙 (defectOf h D)) (isoOf h (DefectIso.refl D.net)).hom :=
    ((IsEqToHom.map (defectCell h.operations.cells) (h := IsEqToHom.refl _)).isEqUpTo rfl).symm
  have w' := (hi.map C.t₀.toFunctor).symm.trans w
  exact ⟨κ, hκ, (isEqUpTo_mapH hi (isEqUpTo_refl _) w w').trans
    (isEqUpTo_mapH_defectIso h.operations (DefectIso.refl _) ε κ (fun I => (hκ I).1)
      (fun I => (hκ I).2) w')⟩

/-- **The associator of defects is the associator of any fusions.** -/
theorem sameClass_associator {D : Defect A B} {E : Defect B B'} {G : Defect B' N}
    {F : Defect A B'} {F' : Defect B N} {P Q : Defect A N}
    (φ : BicolouredNet.Fusion D.net E.net F.net) (a : BicolouredNet.Fusion F.net G.net P.net)
    (ψ : BicolouredNet.Fusion E.net G.net F'.net) (b : BicolouredNet.Fusion D.net F'.net Q.net)
    (α : DefectIso P.net Q.net) (V : DefectSector Q Q)
    (hα : BicolouredNet.IsAssociator φ a ψ b α) (hV : V.sector.IsVacuum)
    {c₁ c₂ c₃ c₄ s : C.C₂.carrier}
    (h₁ : IsCompanion C.toOperations (isoOf h (fusionIso O φ)).hom c₁)
    (h₂ : IsCompanion C.toOperations (isoOf h (fusionIso O a)).hom c₂)
    (h₃ : IsCompanion C.toOperations (isoOf h (fusionIso O ψ)).hom c₃)
    (h₄ : IsCompanion C.toOperations (isoOf h (fusionIso O b)).hom c₄)
    (e : C.tgt₀ (defectOf h D) = C.src₀ (defectOf h E))
    (e' : C.tgt₀ (defectOf h E) = C.src₀ (defectOf h G))
    (hs : IsCompanion C.toOperations
      (C.hassoc (defectOf h D) (defectOf h E) (defectOf h G) e e').hom s)
    (e₁ : C.tgt₀ (C.src₁ c₁) = C.src₀ (defectOf h G))
    (e₂ : C.tgt₁ c₂ = C.src₁ (sectorOf h (V.congrUpper α)))
    (e₃ : C.tgt₁ (C.whR c₁ (defectOf h G) e₁) = C.src₁ (C.compV _ _ e₂))
    (e₄ : C.tgt₀ (defectOf h D) = C.src₀ (C.src₁ c₃))
    (e₅ : C.tgt₁ (C.whL (defectOf h D) c₃ e₄) = C.src₁ c₄)
    (e₆ : C.tgt₁ s = C.src₁ (C.compV _ _ e₅)) :
    SameClass C.toCells
      (C.compV (C.whR c₁ (defectOf h G) e₁) (C.compV c₂ (sectorOf h (V.congrUpper α)) e₂) e₃)
      (C.compV s (C.compV (C.whL (defectOf h D) c₃ e₄) c₄ e₅) e₆) := by
  obtain ⟨α₀, hα₀, hs'⟩ := exists_isEqUpTo_hassoc h D E G e e'
  have w₁ : IsEqUpTo (C.t₀.toFunctor.map (isoOf h (fusionIso O φ)).hom)
      (C.s₀.toFunctor.map (𝟙 (defectOf h G))) :=
    isEqUpTo_of_isEqToHom (isEqToHom_target h _) (IsEqToHom.map _ (h := IsEqToHom.refl _))
      (by simp)
  have w₃ : IsEqUpTo (C.t₀.toFunctor.map (𝟙 (defectOf h D)))
      (C.s₀.toFunctor.map (isoOf h (fusionIso O ψ)).hom) :=
    isEqUpTo_of_isEqToHom (IsEqToHom.map _ (h := IsEqToHom.refl _)) (isEqToHom_source h _)
      (by simp)
  obtain ⟨κ, hκ, k₁⟩ := exists_isEqUpTo_left h (fusionIso O φ) G w₁
  obtain ⟨κ', hκ', k₃⟩ := exists_isEqUpTo_right h D (fusionIso O ψ) w₃
  have l := (isCompanion_congr (h₁.whR w₁ e₁) k₁).compV
    (h₂.compV (isCompanion_congrUpper h.operations α hV) e₂) e₃
  have r := (isCompanion_congr hs hs').compV
    ((isCompanion_congr (h₃.whL w₃ e₄) k₃).compV h₄ e₅) e₆
  refine l.sameClass r ?_
  have key : κ.trans ((fusionIso O a).trans α) = α₀.trans (κ'.trans (fusionIso O b)) := by
    refine defectIso_ext fun I => hom_ext_tripleFusion (O.fusion D E) (O.fusion (O.comp D E) G)
      (fun x => ?_) (fun y => ?_) fun z => ?_
    · exact (congrArg (fun t => α.hom I ((fusionIso O a).hom I t)) ((hκ I).1 _)).trans
        ((congrArg (α.hom I) (fusionIso_left O a I _)).trans
          ((congrArg (fun t => α.hom I (a.left I t)) (fusionIso_left O φ I.leftPart x)).trans
            (((hα I).1 x).trans (Eq.symm ((congrArg (fun t => (fusionIso O b).hom I (κ'.hom I t))
              ((hα₀ I).1 x)).trans ((congrArg ((fusionIso O b).hom I) ((hκ' I).1 x)).trans
                (fusionIso_left O b I x)))))))
    · exact (congrArg (fun t => α.hom I ((fusionIso O a).hom I t)) ((hκ I).1 _)).trans
        ((congrArg (α.hom I) (fusionIso_left O a I _)).trans
          ((congrArg (fun t => α.hom I (a.left I t)) (fusionIso_right O φ I.leftPart y)).trans
            (((hα I).2.1 y).trans (Eq.symm ((congrArg (fun t => (fusionIso O b).hom I (κ'.hom I t))
              ((hα₀ I).2.1 y)).trans ((congrArg ((fusionIso O b).hom I) ((hκ' I).2 _)).trans
                ((fusionIso_right O b I _).trans
                  (congrArg (b.right I) (fusionIso_left O ψ I.rightPart y)))))))))
    · exact (congrArg (fun t => α.hom I ((fusionIso O a).hom I t)) ((hκ I).2 z)).trans
        ((congrArg (α.hom I) (fusionIso_right O a I z)).trans
          (((hα I).2.2 z).trans (Eq.symm ((congrArg (fun t => (fusionIso O b).hom I (κ'.hom I t))
            ((hα₀ I).2.2 z)).trans ((congrArg ((fusionIso O b).hom I) ((hκ' I).2 _)).trans
              ((fusionIso_right O b I _).trans
                (congrArg (b.right I) (fusionIso_right O ψ I.rightPart z))))))))
  have key' := congrArg (fun t => (isoOf h t).hom) key
  simp only [isoOf_trans] at key'
  exact key' ▸ isEqUpTo_refl _

end StatementNotions.ConformalNets
