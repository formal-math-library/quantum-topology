import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.MirrorThirdMoveRetract
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MirrorThirdMove
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MovieComparison

/-!
# Every map of a third move comes from a formal one

Chain maps of disoriented complexes that agree on rows which come from formal rows spanning the
inclusion of a retract are homotopic, and likewise for columns and projections. So a map of a
third move is, up to homotopy, a unit times the lift of a formal one as soon as its rows, or
columns, are the formal ones, those after the slide up to one unit.

## Main results

* `Canon.ClarkMorrisonWalker.FormalComparison.nonempty_homotopy_of_rows`,
  `Canon.ClarkMorrisonWalker.FormalComparison.nonempty_homotopy_of_columns`;
* `Canon.ClarkMorrisonWalker.FormalComparison.exists_isLiftUpToUnit_three`,
  `Canon.ClarkMorrisonWalker.FormalComparison.exists_isLiftUpToUnit_mirrorThree`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {R : Type} [CommRing R] {ω : Rˣ}
  {G : BarNatan.UndottedCob R 0 ⥤ UndottedDisorientedCob R ω} [G.Additive]
  {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'}

namespace FormalComparison

variable (κ : FormalComparison G hD) {Z : Mat_ (BarNatan.UndottedCob R 0)} {dZ : Z ⟶ Z}
  (Q : DeformationRetraction (edgeMatrix R hD) dZ)

/-- The composite of a retraction is a chain map homotopic to the identity. -/
private theorem exists_projector (hQ : IsDegreeZero R hD hD (Q.f ≫ Q.g)) :
    ∃ P : (ofLinkDiagram D).bracket R hD ⟶ (ofLinkDiagram D).bracket R hD,
      (∀ r, P.f r = Mat_.block (ofLinkDiagram D).stateDegree (ofLinkDiagram D).stateDegree
        (Q.f ≫ Q.g) r r) ∧ Nonempty (Homotopy P (𝟙 _)) := by
  classical
  obtain ⟨P, hP⟩ := exists_hom_of_matrix hQ
    (by rw [← Category.assoc, Q.comm_f, Category.assoc, Q.comm_g, Category.assoc])
  have hP' : ∀ r, P.f r = Mat_.block (ofLinkDiagram D).stateDegree (ofLinkDiagram D).stateDegree
      (Q.f ≫ Q.g) r r := fun r => Mat_.hom_ext _ _ (hP r)
  refine ⟨P, hP', nonempty_homotopy_of_matrix (G := 𝟙 (allStates R hD)) (H := -Q.h) hP'
    (fun r => (Mat_.block_id (M := allStates R hD) _ r).symm) ?_⟩
  conv_rhs => rw [← Q.homotopy]
  rw [Preadditive.comp_neg, Preadditive.neg_comp]
  abel

open scoped Classical in
/-- Chain maps that agree on rows from formal ones that span the inclusion of a retract are
homotopic. -/
theorem nonempty_homotopy_of_rows (hQ : IsDegreeZero R hD hD (Q.f ≫ Q.g))
    (S : Finset (Fin D.numCrossings) → Prop) (L : ∀ B A, LinkHomology.StateHom R hD hD B A)
    (hg : ∀ z, ∃ c : ∀ B, Z.X z ⟶ (⟨stateSmoothing hD B⟩ : BarNatan.UndottedCob R 0),
      ∀ A, Q.g z A = ∑ B with S B, c B ≫ L B A)
    {φ φ' : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (hrows : ∀ B, S B → ∀ B', ∑ A, κ.entry κ (L B A) ≫ mapEntry φ A B' =
      ∑ A, κ.entry κ (L B A) ≫ mapEntry φ' A B') : Nonempty (Homotopy φ φ') := by
  obtain ⟨P, hP, ⟨H⟩⟩ := exists_projector Q hQ
  choose c hc using hg
  obtain ⟨w, hw⟩ : ∃ w : ∀ A B, LinkHomology.StateHom R hD hD A B, ∀ A C,
      (Q.f ≫ Q.g) A C = ∑ B with S B, w A B ≫ L B C := by
    refine ⟨fun A B => ∑ z, Q.f A z ≫ c z B, fun A C => ?_⟩
    refine (Mat_.comp_apply Q.f Q.g A C).trans ?_
    simp only [Preadditive.sum_comp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hc z C, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun B _ => (Category.assoc _ _ _).symm
  have key : ∀ χ : disorientedComplex D h ⟶ disorientedComplex D' h', ∀ A B',
      mapEntry (κ.lift κ (h := h) (h' := h) P ≫ χ) A B' = ∑ B with S B,
        κ.entry κ (w A B) ≫ ∑ C, κ.entry κ (L B C) ≫ mapEntry χ C B' :=
    fun χ A B' => by
      rw [mapEntry_comp]
      have e : ∀ C, mapEntry (κ.lift κ (h := h) (h' := h) P) A C =
          ∑ J with S J, κ.entry κ (w A J) ≫ κ.entry κ (L J C) := fun C =>
        (κ.mapEntry_lift κ hQ hP A C).trans ((congrArg (κ.entry κ) (hw A C)).trans
          ((κ.entry_sum κ _ _).trans (Finset.sum_congr rfl fun J _ => κ.entry_comp κ κ _ _)))
      simp only [e, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      rw [Finset.sum_comm]
  have he : κ.lift κ (h := h) (h' := h) P ≫ φ = κ.lift κ P ≫ φ' := hom_ext_mapEntry fun A B' => by
    rw [key, key]
    exact Finset.sum_congr rfl fun B hB => by rw [hrows B (Finset.mem_filter.1 hB).2]
  have K : Homotopy (κ.lift κ (h := h) (h' := h) P) (𝟙 _) :=
    (κ.liftHomotopy κ H).trans (Homotopy.ofEq κ.lift_id)
  exact ⟨((Homotopy.ofEq (Category.id_comp φ).symm).trans (K.compRight φ).symm).trans
    ((Homotopy.ofEq he).trans ((K.compRight φ').trans (Homotopy.ofEq (Category.id_comp φ'))))⟩

open scoped Classical in
/-- Chain maps that agree on columns from formal ones that span the projection onto a retract of
their target are homotopic. -/
theorem nonempty_homotopy_of_columns {E : LinkDiagram} {hE : (ofLinkDiagram E).IsPlanar}
    (κE : FormalComparison G hE) {hsE : IsSquareZero R ω E}
    (hQ : IsDegreeZero R hD hD (Q.f ≫ Q.g))
    (S : Finset (Fin E.numCrossings) → Prop) (L : ∀ A J, LinkHomology.StateHom R hD hE A J)
    (hf : ∀ z, ∃ c : ∀ J, (⟨stateSmoothing hE J⟩ : BarNatan.UndottedCob R 0) ⟶ Z.X z,
      ∀ A, Q.f A z = ∑ J with S J, L A J ≫ c J)
    {φ φ' : disorientedComplex E hsE ⟶ disorientedComplex D h}
    (hcols : ∀ J, S J → ∀ B, ∑ A, mapEntry φ B A ≫ κ.entry κE (L A J) =
      ∑ A, mapEntry φ' B A ≫ κ.entry κE (L A J)) : Nonempty (Homotopy φ φ') := by
  obtain ⟨P, hP, ⟨H⟩⟩ := exists_projector Q hQ
  choose c hc using hf
  obtain ⟨w, hw⟩ : ∃ w : ∀ J C, LinkHomology.StateHom R hE hD J C, ∀ A C,
      (Q.f ≫ Q.g) A C = ∑ J with S J, L A J ≫ w J C := by
    refine ⟨fun J C => ∑ z, c z J ≫ Q.g z C, fun A C => ?_⟩
    refine (Mat_.comp_apply Q.f Q.g A C).trans ?_
    simp only [Preadditive.comp_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hc z A, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun J _ => Category.assoc _ _ _
  have key : ∀ χ : disorientedComplex E hsE ⟶ disorientedComplex D h, ∀ B C,
      mapEntry (χ ≫ κ.lift κ (h := h) (h' := h) P) B C = ∑ J with S J,
        (∑ A, mapEntry χ B A ≫ κ.entry κE (L A J)) ≫ κE.entry κ (w J C) :=
    fun χ B C => by
      rw [mapEntry_comp]
      have e : ∀ A, mapEntry (κ.lift κ (h := h) (h' := h) P) A C =
          ∑ J with S J, κ.entry κE (L A J) ≫ κE.entry κ (w J C) := fun A =>
        (κ.mapEntry_lift κ hQ hP A C).trans ((congrArg (κ.entry κ) (hw A C)).trans
          ((κ.entry_sum κ _ _).trans (Finset.sum_congr rfl fun J _ => κ.entry_comp κE κ _ _)))
      simp only [e, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      rw [Finset.sum_comm]
  have he : φ ≫ κ.lift κ (h' := h) P = φ' ≫ κ.lift κ P := hom_ext_mapEntry fun B C => by
    rw [key, key]
    exact Finset.sum_congr rfl fun J hJ => by rw [hcols J (Finset.mem_filter.1 hJ).2]
  have K : Homotopy (κ.lift κ (h := h) (h' := h) P) (𝟙 _) :=
    (κ.liftHomotopy κ H).trans (Homotopy.ofEq κ.lift_id)
  exact ⟨((Homotopy.ofEq (Category.comp_id φ).symm).trans (K.compLeft φ).symm).trans
    ((Homotopy.ofEq he).trans ((K.compLeft φ').trans (Homotopy.ofEq (Category.comp_id φ'))))⟩

open scoped Classical in
/-- A map of a third move in the first configuration is a lift up to a unit of a formal one, if
every allowed inclusion that is a chain map is the formal one and every allowed inclusion after
the slide that is a chain map is the formal one up to one unit. -/
theorem exists_isLiftUpToUnit_three (κ' : FormalComparison G hD')
    (M : ReidemeisterThreeData D D')
    (hleft : ∀ g : ∀ B A, StateHom (D := D) (D' := D) R ω B A,
      (∀ B A, (Triangle.ofThree M).InSummand B →
        Triangle.IsEntryOf R ω ((Triangle.ofThree M).IsRetractEntry R B A) (g B A)) →
      (∀ B C, (Triangle.ofThree M).InSummand B → ∑ A, g B A ≫ edgeMap ω D A C =
        ∑ B₁ ∈ Finset.univ.filter (Triangle.ofThree M).InSummand,
          (∑ A, g B A ≫ edgeMap ω D A B₁) ≫ g B₁ C) →
      ∀ B A, (Triangle.ofThree M).InSummand B →
        g B A = κ.entry κ (linkEntry R hD hD B A (M.leftLink B A)))
    (hright : ∀ g' : ∀ B B', StateHom (D := D) (D' := D') R ω B B',
      (∀ B B', (Triangle.ofThree M).InSummand B →
        Triangle.IsEntryOf R ω ((Triangle.ofThree M).IsSlideEntry R B B') (g' B B')) →
      (∀ B C, (Triangle.ofThree M).InSummand B → ∑ B', g' B B' ≫ edgeMap ω D' B' C =
        ∑ B₁ ∈ Finset.univ.filter (Triangle.ofThree M).InSummand,
          (∑ A, κ.entry κ (linkEntry R hD hD B A (M.leftLink B A)) ≫ edgeMap ω D A B₁) ≫
            g' B₁ C) →
      ∃ u : Rˣ, ∀ B B', (Triangle.ofThree M).InSummand B →
        g' B B' = (u : R) • κ.entry κ' (linkEntry R hD hD' B B' (M.rightLink B B')))
    {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (hφ : (ReidemeisterMove.three M).IsDisorientedMoveMap φ) :
    ∃ φ₀, (ReidemeisterMove.three M).IsFormalMoveMap R hD hD' φ₀ ∧
      κ.IsLiftUpToUnit κ' φ₀ φ := by
  obtain ⟨-, φ', ⟨Hφ⟩, g, g', hg, hg', hgd, hrow⟩ := hφ
  suffices ∃ φ₀, (ReidemeisterMove.three M).IsFormalMoveMap R hD hD' φ₀ ∧
      κ.IsLiftUpToUnit κ' φ₀ φ' from
    let ⟨φ₀, hform, v, ⟨H₀⟩⟩ := this
    ⟨φ₀, hform, v, ⟨Hφ.trans H₀⟩⟩
  clear Hφ φ
  rename' φ' => φ
  have hl := hleft g hg hgd
  obtain ⟨u, hu⟩ := hright g' hg' fun B C hB => by
    let x : ∀ A₁, StateHom (D := D) (D' := D) R ω B A₁ := fun A₁ =>
      ∑ A, g B A ≫ edgeMap ω D A A₁
    calc ∑ B', g' B B' ≫ edgeMap ω D' B' C
        = ∑ B', ∑ A, g B A ≫ mapEntry φ A B' ≫ edgeMap ω D' B' C :=
          Finset.sum_congr rfl fun B' _ => by
            rw [← hrow B B' hB, Preadditive.sum_comp]
            exact Finset.sum_congr rfl fun A _ => Category.assoc _ _ _
      _ = ∑ A, g B A ≫ ∑ A₁, edgeMap ω D A A₁ ≫ mapEntry φ A₁ C := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun A _ => by
            rw [← Preadditive.comp_sum, sum_mapEntry_comp_edgeMap]
      _ = ∑ A₁, x A₁ ≫ mapEntry φ A₁ C := by
          simp only [Preadditive.comp_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun A₁ _ => by
            simp only [x, Preadditive.sum_comp, Category.assoc]
      _ = ∑ B₁ ∈ Finset.univ.filter (Triangle.ofThree M).InSummand,
            ∑ A₁, x B₁ ≫ g B₁ A₁ ≫ mapEntry φ A₁ C := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun A₁ _ => ?_
          rw [show x A₁ = _ from hgd B A₁ hB, Preadditive.sum_comp]
          exact Finset.sum_congr rfl fun B₁ _ => Category.assoc _ _ _
      _ = _ := Finset.sum_congr rfl fun B₁ hB₁ => by
          rw [← Preadditive.comp_sum, hrow B₁ C (Finset.mem_filter.1 hB₁).2]
          simp only [x, fun A => hl B A hB]
  obtain ⟨Z, dZ, Q, Q', ⟨hF, -⟩, ⟨hG, -⟩, -, span⟩ := M.exists_retraction_pair R hD hD'
  obtain ⟨e, F, hFd, hφ₀, -, -, hform, hrow₀⟩ := M.exists_homotopyEquiv_carrying_inclusions R hD hD'
  have hQ : IsDegreeZero R hD hD (Q.f ≫ Q.g) := by
    have := hF.comp hG
    rwa [Category.assoc, ← Category.assoc Q'.g, Q'.g_f, Category.id_comp] at this
  refine ⟨e.hom, hform, u, nonempty_homotopy_of_rows κ Q hQ M.InSummand
    (fun B A => linkEntry R hD hD B A (M.leftLink B A)) (fun z => (span z).imp fun _ hc => hc.1)
    fun B hB B' => ?_⟩
  have hB' := (three_inSummand_iff M).2 hB
  refine (Finset.sum_congr rfl fun A _ => congrArg (· ≫ _) (hl B A hB').symm).trans
    ((hrow B B' hB').trans ((hu B B' hB').trans ?_))
  have e₀ : κ.entry κ' (linkEntry R hD hD' B B' (M.rightLink B B')) =
      ∑ A, κ.entry κ (linkEntry R hD hD B A (M.leftLink B A)) ≫ κ.entry κ' (F A B') :=
    (congrArg (κ.entry κ') (hrow₀ B hB B').symm).trans ((κ.entry_sum κ' _ _).trans
      (Finset.sum_congr rfl fun A _ => κ.entry_comp κ κ' _ _))
  rw [e₀, Finset.smul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [mapEntry_comp_scalarMap, κ.mapEntry_lift κ' hFd hφ₀]
  exact (Linear.comp_smul _ _ _ _ (u : R) _).symm

open scoped Classical in
/-- A map of a third move in the second configuration is a lift up to a unit of a formal one, if
every allowed projection that is a chain map is the formal one and every allowed projection after
the slide that is a chain map is the formal one up to one unit. -/
theorem exists_isLiftUpToUnit_mirrorThree (κ' : FormalComparison G hD')
    (M : ReidemeisterThreeData D.mirror D'.mirror)
    (hleft : ∀ g : ∀ A J, StateHom (D := D) (D' := D) R ω A J,
      (∀ A J, (Triangle.ofMirrorThree M).InSummand J →
        Triangle.IsReverseEntryOf R ω ((Triangle.ofMirrorThree M).IsRetractEntry R J A) (g A J)) →
      (∀ A J, (Triangle.ofMirrorThree M).InSummand J → ∑ C, edgeMap ω D A C ≫ g C J =
        ∑ J₁ ∈ Finset.univ.filter (Triangle.ofMirrorThree M).InSummand,
          g A J₁ ≫ ∑ C, edgeMap ω D J₁ C ≫ g C J) →
      ∀ A J, (Triangle.ofMirrorThree M).InSummand J →
        g A J = κ.entry κ (mirrorEntry R hD hD A J (M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
          (Aᶜ : Finset (Fin D.numCrossings)))))
    (hright : ∀ g' : ∀ A J, StateHom (D := D') (D' := D) R ω A J,
      (∀ A J, (Triangle.ofMirrorThree M).InSummand J →
        Triangle.IsReverseEntryOf R ω ((Triangle.ofMirrorThree M).IsSlideEntry R J A) (g' A J)) →
      (∀ A J, (Triangle.ofMirrorThree M).InSummand J → ∑ C, edgeMap ω D' A C ≫ g' C J =
        ∑ J₁ ∈ Finset.univ.filter (Triangle.ofMirrorThree M).InSummand, g' A J₁ ≫
          ∑ C, edgeMap ω D J₁ C ≫ κ.entry κ (mirrorEntry R hD hD C J
            (M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
              (Cᶜ : Finset (Fin D.numCrossings))))) →
      ∃ u : Rˣ, ∀ A J, (Triangle.ofMirrorThree M).InSummand J →
        g' A J = (u : R) • κ'.entry κ (mirrorEntry R hD' hD A J
          (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
            (Aᶜ : Finset (Fin D'.numCrossings)))))
    {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (hφ : (ReidemeisterMove.mirrorThree M).IsDisorientedMoveMap φ) :
    ∃ φ₀, (ReidemeisterMove.mirrorThree M).IsFormalMoveMap R hD hD' φ₀ ∧
      κ.IsLiftUpToUnit κ' φ₀ φ := by
  obtain ⟨-, φ', ⟨Hφ⟩, g, g', hg, hg', hgd, hg'd, hcol⟩ := hφ
  suffices ∃ φ₀, (ReidemeisterMove.mirrorThree M).IsFormalMoveMap R hD hD' φ₀ ∧
      κ.IsLiftUpToUnit κ' φ₀ φ' from
    let ⟨φ₀, hform, v, ⟨H₀⟩⟩ := this
    ⟨φ₀, hform, v, ⟨Hφ.trans H₀⟩⟩
  clear Hφ φ
  rename' φ' => φ
  have hl := hleft g hg hgd
  obtain ⟨e, F, hFd, hφ₀, -, -, hform, hcol₀⟩ :=
    M.exists_homotopyEquiv_carrying_projections R hD hD'
  obtain ⟨Z, dZ, Q, Q', ⟨hF, -⟩, ⟨hG, -⟩, -, span⟩ := M.exists_mirror_retraction_pair R hD hD'
  have hQ : IsDegreeZero R hD' hD' (Q'.f ≫ Q'.g) := by
    have := hG.comp hF
    rwa [Category.assoc, ← Category.assoc Q.g, Q.g_f, Category.id_comp] at this
  obtain ⟨u, hu⟩ := hright g' hg' fun A J hJ => (hg'd A J hJ).trans
    (Finset.sum_congr rfl fun J₁ _ => congrArg (g' A J₁ ≫ ·)
      (Finset.sum_congr rfl fun C _ => congrArg (_ ≫ ·) (hl C J hJ)))
  refine ⟨e.hom, hform, u⁻¹, nonempty_homotopy_of_columns κ' Q' κ hQ (fun J => M.InSummand Jᶜ)
    (fun A J => mirrorEntry R hD' hD A J (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
      (Aᶜ : Finset (Fin D'.numCrossings)))) (fun z => (span z).imp fun _ hc => hc.2)
    fun J hJ B => ?_⟩
  have hJ' := (mirrorThree_inSummand_iff M).2 hJ
  have hinv : ∀ A, κ'.entry κ (mirrorEntry R hD' hD A J
      (M.rightLink (Jᶜ : Finset (Fin D.numCrossings)) (Aᶜ : Finset (Fin D'.numCrossings)))) =
        ((u⁻¹ : Rˣ) : R) • g' A J := fun A => by
    rw [hu A J hJ', smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  have e₀ : κ.entry κ (mirrorEntry R hD hD B J
      (M.leftLink (Jᶜ : Finset (Fin D.numCrossings)) (Bᶜ : Finset (Fin D.numCrossings)))) =
      ∑ A, κ.entry κ' (F B A) ≫ κ'.entry κ (mirrorEntry R hD' hD A J
        (M.rightLink (Jᶜ : Finset (Fin D.numCrossings)) (Aᶜ : Finset (Fin D'.numCrossings)))) :=
    (congrArg (κ.entry κ) (hcol₀ B J hJ).symm).trans ((κ.entry_sum κ _ _).trans
      (Finset.sum_congr rfl fun A _ => κ.entry_comp κ' κ _ _))
  calc _ = ((u⁻¹ : Rˣ) : R) • ∑ A, mapEntry φ B A ≫ g' A J := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun A _ =>
          (congrArg (_ ≫ ·) (hinv A)).trans (Linear.comp_smul _ _ _ _ _ _)
    _ = ((u⁻¹ : Rˣ) : R) • κ.entry κ (mirrorEntry R hD hD B J
          (M.leftLink (Jᶜ : Finset (Fin D.numCrossings)) (Bᶜ : Finset (Fin D.numCrossings)))) := by
        rw [hcol B J hJ', hl B J hJ']
    _ = _ := by
        rw [e₀, Finset.smul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        refine Eq.trans ?_ (congrArg (· ≫ _)
            ((mapEntry_comp_scalarMap (κ.lift κ' (h := h) (h' := h') e.hom)
          ((u⁻¹ : Rˣ) : R) B A).trans
            (congrArg (_ • ·) (κ.mapEntry_lift κ' hFd hφ₀ B A))).symm)
        exact (Linear.smul_comp _ _ _ _ _ _).symm

end FormalComparison

end Canon.ClarkMorrisonWalker
