/-
Classes of sectors in a dicategory object of conformal nets.
-/
import Canon.Lemmas.StatementNotions.ConformalNets.CellFunctors
import Canon.Lemmas.StatementNotions.Dicategory.CellClasses
import Canon.Lemmas.ConformalNet.Dual.SectorRelabel
import Canon.Lemmas.ConformalNet.VerticalUnique
import Canon.Lemmas.ConformalNet.IdentitySectorUnique
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusedHom
import Canon.Lemmas.FieldTheoryResults.ConformalNets.ReadingDefect
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Halves

/-!
# Classes of sectors in a dicategory object of conformal nets

A unitary between two sectors that respects the actions of their halves along isomorphisms of
their defects is an isomorphism of 2-cells over these. So sectors that are unitarily equivalent are
in one class, vacuum sectors are identities, vertical fusions are composites and a vacuum sector
pulled back along an isomorphism of defects is a companion of it.
-/

open CategoryTheory FieldTheoryResults FieldTheoryResults.ConformalNets FieldTheoryResults.Dicategory ConformalNet
  VonNeumannAlgebra StatementNotions.CellClasses

noncomputable section

namespace StatementNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard isUpper_standard isLower_standard_reverse)

variable {A B B' : FiniteNet} {D E D' E' F : Defect A B}

/-- An isomorphism of defects over the identities of their nets, as one of objects. -/
def defectIso (α : DefectIso D.net E.net) : (⟨A, B, D⟩ : DefectObj) ≅ ⟨A, B, E⟩ :=
  have (f : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A, B, E⟩) : IsIso f := IsGroupoid.all_isIso f
  asIso (⟨NetIso.id A.net, NetIso.id B.net,
    ⟨α.hom, α.bijective, α.natural, α.natural_white, α.natural_black⟩⟩ :
      (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A, B, E⟩)

/-- Two sectors with a unitary that respects the actions of the halves along isomorphisms of their
defects. -/
def IsUnitaryOver (α : DefectIso D.net D'.net) (β : DefectIso E.net E'.net)
    (H : DefectSector D E) (L : DefectSector D' E') : Prop :=
  ∃ W : H.sector.space ≃ₗᵢ[ℂ] L.sector.space,
    (∀ x v, W (H.sector.toBimodule.left x v) =
      L.sector.toBimodule.left (α.hom standard x) (W v)) ∧
    ∀ y v, W ((H.sector.toBimodule.right y).unop v) =
      (L.sector.toBimodule.right (β.hom standard y)).unop (W v)

/-- Such a unitary is an isomorphism of sectors. -/
theorem IsUnitaryOver.exists_iso {α : DefectIso D.net D'.net}
    {β : DefectIso E.net E'.net} {H : DefectSector D E} {L : DefectSector D' E'}
    (h : IsUnitaryOver α β H L) : ∃ e : (⟨A, B, D, E, H⟩ : SectorObj) ≅ ⟨A, B, D', E', L⟩,
      SectorObj.upperFunctor.map e.hom = (defectIso α).hom ∧
        SectorObj.lowerFunctor.map e.hom = (defectIso β).hom := by
  obtain ⟨W, hl, hr⟩ := h
  obtain ⟨e, he, he', -⟩ := exists_sectorIso_of_halves
    (⟨α.hom, α.bijective, α.natural, α.natural_white, α.natural_black⟩ :
      DefectIsoOver (NetIso.id A.net) (NetIso.id B.net) D.net D'.net)
    (⟨β.hom, β.bijective, β.natural, β.natural_white, β.natural_black⟩ :
      DefectIsoOver (NetIso.id A.net) (NetIso.id B.net) E.net E'.net) W hl fun x v => by
        let back : BiInterval.Emb standard.reverse standard :=
          ⟨Interval.Emb.id _, 1, one_pos, fun _ _ => rfl⟩
        have hx : E.net.map standard.flip (E.net.map back x) = x :=
          (E.net.map_comp _ _ x).symm.trans (E.net.map_id _ x)
        rw [← hx]
        refine (hr (E.net.map back x) v).trans (congrArg
          (fun T : L.sector.space →L[ℂ] L.sector.space => T (W v)) ?_)
        show L.sector.lower _ _ (E'.net.map standard.flip (β.hom _ _)) =
          L.sector.lower _ _ (β.hom _ _)
        exact congrArg _ (β.natural _ _).symm
  exact ⟨e, he, he'⟩

variable {K : ConcreteTwoCategory.{1, 0}} {C : Cells K} (h : HasNetCells C.forget)

/-- Isomorphic sectors are joined over the isomorphisms of their defects. -/
theorem joins_sectorCell {X Y : SectorObj} (e : X ≅ Y) :
    Joins C ((defectCell h).map (SectorObj.upperFunctor.map e.hom))
      ((defectCell h).map (SectorObj.lowerFunctor.map e.hom)) ((sectorCell h).obj X)
      ((sectorCell h).obj Y) :=
  ⟨(sectorCell h).mapIso e, isEqUpTo_map (sectorCell_source h) e.hom,
    isEqUpTo_map (sectorCell_target h) e.hom⟩

/-- A unitary that respects the halves joins two sectors. -/
theorem IsUnitaryOver.joins {α : DefectIso D.net D'.net}
    {β : DefectIso E.net E'.net} {H : DefectSector D E} {L : DefectSector D' E'}
    (w : IsUnitaryOver α β H L) :
    Joins C ((defectCell h).map (defectIso α).hom) ((defectCell h).map (defectIso β).hom)
      ((sectorCell h).obj ⟨A, B, D, E, H⟩) ((sectorCell h).obj ⟨A, B, D', E', L⟩) := by
  obtain ⟨e, he, he'⟩ := w.exists_iso
  rw [← he, ← he']
  exact joins_sectorCell h e

/-- Unitarily equivalent sectors are in one class. -/
theorem sameClass_sectorCell {H L : DefectSector D E}
    (w : H.sector.toBimodule.IsUnitarilyEquivalent L.sector.toBimodule) :
    SameClass C ((sectorCell h).obj ⟨A, B, D, E, H⟩) ((sectorCell h).obj ⟨A, B, D, E, L⟩) := by
  obtain ⟨W, hl, hr⟩ := w
  have j := IsUnitaryOver.joins h (α := DefectIso.refl D.net)
    (β := DefectIso.refl E.net) (H := H) (L := L) ⟨W, hl, hr⟩
  refine j.sameClass ?_ ?_
  · exact IsEqToHom.map (defectCell h) (h := IsEqToHom.refl _)
  · exact IsEqToHom.map (defectCell h) (h := IsEqToHom.refl _)

section Operations

variable {O : FieldTheoryResults.ConformalNets.Operations} {C : Dicategory.Operations K}
  (h : HasNetOperations O C)

/-- The chosen vacuum sectors are vacuum sectors. -/
theorem isVacuum_vacuum (O : FieldTheoryResults.ConformalNets.Operations) (D : Defect A B) :
    (O.vacuum D).sector.IsVacuum :=
  ⟨O.standard D, O.vacuumIso D, (O.isBimoduleUnitary_vacuumIso D).1,
    (O.isBimoduleUnitary_vacuumIso D).2⟩

/-- Vacuum sectors are unitarily equivalent. -/
theorem isUnitarilyEquivalent_of_isVacuum {H L : Sector D.net D.net} (hH : H.IsVacuum)
    (hL : L.IsVacuum) : H.toBimodule.IsUnitarilyEquivalent L.toBimodule := by
  obtain ⟨U, hu, hl⟩ := hH.exists_unitary_halves hL
  exact ⟨U, hu, fun y v => hl (D.net.map standard.flip y) v⟩

/-- A vacuum sector is in the class of the identity. -/
theorem sameClass_idCell₂ {V : DefectSector D D} (hV : V.sector.IsVacuum) :
    SameClass C.toCells ((sectorCell h.cells).obj ⟨A, B, D, D, V⟩)
      (C.idCell₂ ((defectCell h.cells).obj ⟨A, B, D⟩)) := by
  rw [idCell₂_defectCell h]
  exact sameClass_sectorCell h.cells (isUnitarilyEquivalent_of_isVacuum hV (isVacuum_vacuum O D))

/-- A unitary intertwiner is a unitary equivalence. -/
theorem isUnitarilyEquivalent_of_hom {H L : Sector D.net E.net} (U : H.space ≃ₗᵢ[ℂ] L.space)
    (f : Sector.Hom H L) (hf : ∀ v, f.toCLM v = U v) :
    H.toBimodule.IsUnitarilyEquivalent L.toBimodule := by
  have key (T : H.space →L[ℂ] H.space) (S : L.space →L[ℂ] L.space)
      (w : f.toCLM ∘L T = S ∘L f.toCLM) (v : H.space) : U (T v) = S (U v) :=
    (hf _).symm.trans ((DFunLike.congr_fun w v).trans (congrArg S (hf v)))
  exact ⟨U, fun x => key _ _ (f.comm_upper _ isUpper_standard x),
    fun y => key _ _ (f.comm_lower _ isLower_standard_reverse (E.net.map standard.flip y))⟩

/-- A vertical fusion is in the class of the composite. -/
theorem sameClass_compV {H : DefectSector D E} {L : DefectSector E F} {P : DefectSector D F}
    (w : Sector.IsVerticalFusion H.sector L.sector P.sector)
    (e : C.tgt₁ ((sectorCell h.cells).obj ⟨A, B, D, E, H⟩) =
      C.src₁ ((sectorCell h.cells).obj ⟨A, B, E, F, L⟩)) :
    SameClass C.toCells (C.compV _ _ e) ((sectorCell h.cells).obj ⟨A, B, D, F, P⟩) := by
  rw [compV_sectorCell h]
  refine sameClass_sectorCell h.cells ?_
  have w' : Sector.IsVerticalFusion H.sector L.sector (O.vertical H L).sector :=
    ⟨O.standard E, (O.verticalFusion H L).product, (O.verticalFusion H L).iso,
      (O.verticalFusion H L).isBimoduleUnitary.1, (O.verticalFusion H L).isBimoduleUnitary.2⟩
  obtain ⟨U, f, -, hf, -⟩ := w'.exists_iso A.isConformal B.isConformal D.isDefect F.isDefect w
  exact isUnitarilyEquivalent_of_hom U f hf

/-- A vacuum sector pulled back along an isomorphism of defects is a companion of it. -/
theorem isCompanion_congrUpper (α : DefectIso D.net E.net) {V : DefectSector E E}
    (hV : V.sector.IsVacuum) :
    IsCompanion C ((defectCell h.cells).map (defectIso α).hom)
      ((sectorCell h.cells).obj ⟨A, B, D, E, V.congrUpper α⟩) := by
  obtain ⟨W, hl, hr⟩ := isUnitarilyEquivalent_of_isVacuum (isVacuum_vacuum O D) (hV.congr α)
  have j := IsUnitaryOver.joins h.cells (α := DefectIso.refl D.net) (β := α)
    (H := O.vacuum D) (L := V.congrUpper α) ⟨W, hl, fun y v => (hr y v).trans ?_⟩
  · rw [← idCell₂_defectCell h] at j
    exact j.congr (isEqUpTo_of_isEqToHom (IsEqToHom.map (defectCell h.cells)
      (h := IsEqToHom.refl _)) (IsEqToHom.refl _) rfl) (isEqUpTo_refl _)
  · refine congrArg (fun T : V.sector.space →L[ℂ] V.sector.space => T (W v)) ?_
    show V.sector.lower _ _ (α.hom _ (D.net.map _ y)) = V.sector.lower _ _ (E.net.map _ (α.hom _ y))
    rw [α.natural]

end Operations

section Fusions

variable (O : FieldTheoryResults.ConformalNets.Operations) {D : Defect A B} {E : Defect B B'}
  {F : Defect A B'}

/-- The comparison of the chosen fusion of two defects with any other. -/
def fusionIso (φ : BicolouredNet.Fusion D.net E.net F.net) :
    DefectIso (O.comp D E).net F.net :=
  (exists_fusedHom B.isConformal (O.fusion D E) φ (DefectIso.refl _)
    (DefectIso.refl _)).choose

/-- It matches the maps of the first defect. -/
theorem fusionIso_left (φ : BicolouredNet.Fusion D.net E.net F.net) (I : BiInterval) (x) :
    (fusionIso O φ).hom I ((O.fusion D E).left I x) = φ.left I x :=
  ((exists_fusedHom B.isConformal (O.fusion D E) φ (DefectIso.refl _)
    (DefectIso.refl _)).choose_spec.1 I).1 x

/-- It matches the maps of the second defect. -/
theorem fusionIso_right (φ : BicolouredNet.Fusion D.net E.net F.net) (I : BiInterval) (y) :
    (fusionIso O φ).hom I ((O.fusion D E).right I y) = φ.right I y :=
  ((exists_fusedHom B.isConformal (O.fusion D E) φ (DefectIso.refl _)
    (DefectIso.refl _)).choose_spec.1 I).2 y

/-- **Horizontal fusion is natural**: a horizontal fusion over any fusions of defects is the chosen
one along the comparisons. -/
theorem isUnitaryOver_horizontal {D₁ E₁ : Defect A B} {D₂ E₂ : Defect B B'} {F₁ F₂ : Defect A B'}
    {φ : BicolouredNet.Fusion D₁.net D₂.net F₁.net} {ψ : BicolouredNet.Fusion E₁.net E₂.net F₂.net}
    {H : DefectSector D₁ E₁} {L : DefectSector D₂ E₂}
    {P : DefectSector (O.comp D₁ D₂) (O.comp E₁ E₂)} {P' : DefectSector F₁ F₂}
    (w : Sector.IsHorizontalFusion (O.fusion D₁ D₂) (O.fusion E₁ E₂) H.sector L.sector P.sector)
    (w' : Sector.IsHorizontalFusion φ ψ H.sector L.sector P'.sector) :
    IsUnitaryOver (fusionIso O φ) (fusionIso O ψ) P P' :=
  w.exists_unitary_relabel B.isConformal w' (fusionIso O φ) (fusionIso_left O φ _)
    (fusionIso_right O φ _) (fusionIso O ψ) (fusionIso_left O ψ _) (fusionIso_right O ψ _)
    (LinearIsometryEquiv.refl ℂ _) (fun _ _ => rfl) (fun _ _ => rfl)
    (LinearIsometryEquiv.refl ℂ _) (fun _ _ => rfl) (fun _ _ => rfl)

/-- A left identity sector over any fusion is the chosen one along the comparison. -/
theorem isUnitaryOver_leftUnit {D F : Defect A B}
    {φ : BicolouredNet.Fusion (Defect.identity A).net D.net F.net} {L : DefectSector F D}
    (w : L.sector.IsLeftIdentity φ) :
    IsUnitaryOver (fusionIso O φ) (DefectIso.refl D.net) (O.leftUnit D) L := by
  have w' : (L.sector.congrUpper (fusionIso O φ)).IsLeftIdentity
      (O.fusion (Defect.identity A) D) := by
    obtain ⟨Φ, hΦ, H, U, l, r, hH, hl, hr, h₁, h₂, h₃⟩ := w
    refine ⟨Φ, hΦ, H, U, l, r, hH, hl, hr, fun x v => (h₁ x v).trans ?_,
      fun y v => (h₂ y v).trans ?_, h₃⟩
    · exact congrArg (fun z => L.sector.upper _ isUpper_standard z (U v))
        (fusionIso_left O φ _ x).symm
    · exact congrArg (fun z => L.sector.upper _ isUpper_standard z (U v))
        (fusionIso_right O φ _ y).symm
  exact (O.isLeftIdentity_leftUnit D).isUnitarilyEquivalent A.isConformal.1 D.isDefect w'

/-- A right identity sector over any fusion is the chosen one along the comparison. -/
theorem isUnitaryOver_rightUnit {D F : Defect A B}
    {φ : BicolouredNet.Fusion D.net (Defect.identity B).net F.net} {L : DefectSector F D}
    (w : L.sector.IsRightIdentity φ) :
    IsUnitaryOver (fusionIso O φ) (DefectIso.refl D.net) (O.rightUnit D) L := by
  have w' : (L.sector.congrUpper (fusionIso O φ)).IsRightIdentity
      (O.fusion D (Defect.identity B)) := by
    obtain ⟨Φ, hΦ, H, U, l, r, hH, hl, hr, h₁, h₂, h₃⟩ := w
    refine ⟨Φ, hΦ, H, U, l, r, hH, hl, hr, fun x v => (h₁ x v).trans ?_,
      fun y v => (h₂ y v).trans ?_, h₃⟩
    · exact congrArg (fun z => L.sector.upper _ isUpper_standard z (U v))
        (fusionIso_left O φ _ x).symm
    · exact congrArg (fun z => L.sector.upper _ isUpper_standard z (U v))
        (fusionIso_right O φ _ y).symm
  exact (O.isRightIdentity_rightUnit D).isUnitarilyEquivalent B.isConformal.1 D.isDefect w'

end Fusions

section Composites

variable {O : FieldTheoryResults.ConformalNets.Operations} {C : Dicategory.Operations K}
  (h : HasNetOperations O C)

/-- The composite of two isomorphisms of defects is their fusion. -/
theorem isEqUpTo_mapH_defectIso {D D' : Defect A B} {E E' : Defect B B'}
    (δ : DefectIso D.net D'.net) (ε : DefectIso E.net E'.net)
    (κ : DefectIso (O.comp D E).net (O.comp D' E').net)
    (hl : ∀ I x, κ.hom I ((O.fusion D E).left I x) = (O.fusion D' E').left I (δ.hom _ x))
    (hr : ∀ I y, κ.hom I ((O.fusion D E).right I y) = (O.fusion D' E').right I (ε.hom _ y))
    (w : IsEqUpTo (C.t₀.toFunctor.map ((defectCell h.cells).map (defectIso δ).hom))
      (C.s₀.toFunctor.map ((defectCell h.cells).map (defectIso ε).hom))) :
    IsEqUpTo (mapH _ _ w) ((defectCell h.cells).map (defectIso κ).hom) := by
  obtain ⟨F, hF, hO⟩ := h.hcomp
  obtain ⟨κ', hX, hY, hκ, hm⟩ := hO.map_eq (defectIso δ).hom (NetIso.id B'.net)
    (⟨ε.hom, ε.bijective, ε.natural, ε.natural_white, ε.natural_black⟩ :
      DefectIsoOver (NetIso.id B.net) (NetIso.id B'.net) E.net E'.net)
  have e : (⟨NetIso.id A.net, NetIso.id B'.net, κ'⟩ : (⟨A, B', O.comp D E⟩ : DefectObj) ⟶
      ⟨A, B', O.comp D' E'⟩) = (defectIso κ).hom := by
    refine DefectHom.ext rfl rfl fun I x => ?_
    exact congr_elements x ((O.fusion D E).hom_ext (g := κ'.hom I)
      (g' := κ.hom I) (fun x => ((hκ I).1 x).trans (hl I x).symm)
      fun y => ((hκ I).2 y).trans (hr I y).symm)
  refine (functorOfEq_pair_map h.cells.eq.1.2.1 h.cells.eq.1.1 h.cells.eq.1.2.1 h.cells.eq.1.2.1
    h.cells.eq.2.2.1 h.cells.eq.2.1 hF (p := ⟨⟨A, B, D⟩, ⟨B, B', E⟩, rfl⟩)
    (q := ⟨⟨A, B, D'⟩, ⟨B, B', E'⟩, rfl⟩)
    { fst := (defectIso δ).hom
      snd := (defectIso ε).hom
      w := (Category.comp_id _).trans (Category.id_comp _).symm } _ _ _).trans ?_
  refine IsEqUpTo.map ?_ (defectCell h.cells)
  refine ⟨hX, hY.symm, ?_⟩
  rw [← e]
  have hm' := congrArg (· ≫ eqToHom hY.symm) hm
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hm'
  exact hm'

end Composites

end StatementNotions.ConformalNets
