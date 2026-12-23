import Canon.Other.Proofs.Lemmas.Category.Mat.Diagonal
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Basic
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Retraction
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.SpannedSurfaces
import Canon.Other.Proofs.LinkHomology.BarNatan.CobordismMaps
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Homology
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.MoveMaps

/-!
# Comparing the disoriented complex with the formal bracket

A linear functor from Bar-Natan's cobordisms to disoriented ones, with isomorphisms that carry its
values at the smoothings of a diagram to the disoriented smoothings and the edges of the formal
bracket to those of the disoriented complex, makes the two complexes isomorphic. Chain maps,
homotopy equivalences and degrees of the formal complexes pass over.

## Main definitions

* `Canon.ClarkMorrisonWalker.FormalComparison`: such isomorphisms for one diagram;
* `FormalComparison.entry`, `FormalComparison.lift`: what they make of entries and chain maps.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- Euler characteristics add under composition. -/
theorem comp_mem_ofEulerChar {X Y Z : UndottedDisorientedCob R ω} {m n : ℤ} {x : X ⟶ Y}
    {y : Y ⟶ Z} (hx : x ∈ UndottedDisorientedCob.ofEulerChar R ω m X Y)
    (hy : y ∈ UndottedDisorientedCob.ofEulerChar R ω n Y Z) :
    x ≫ y ∈ UndottedDisorientedCob.ofEulerChar R ω (m + n) X Z := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [Preadditive.add_comp]; exact add_mem ha hb
  | smul c a _ ha => rw [Linear.smul_comp]; exact Submodule.smul_mem _ c ha
  | mem a ha =>
    obtain ⟨f, hf, rfl, rfl⟩ := ha
    induction hy using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [Preadditive.comp_add]; exact add_mem ha hb
    | smul c a _ ha => rw [Linear.comp_smul]; exact Submodule.smul_mem _ c ha
    | mem b hb =>
      obtain ⟨g, hg, rfl, rfl⟩ := hb
      exact Submodule.subset_span ⟨f.stack g, hf.stack hg, DisorientedSurface.eulerChar_stack f g,
        Subtype.ext (DisorientedLocalCob.ofSurface_comp f g)⟩

variable (G : BarNatan.UndottedCob R 0 ⥤ UndottedDisorientedCob R ω)
variable {D D' D'' : LinkDiagram}

/-- An additive functor of cobordisms on formal sums, entry by entry. (`Functor.mapMat_` asks for
one universe of morphisms, which the two categories do not share.) -/
def mapMatrices [G.Additive] :
    Mat_ (BarNatan.UndottedCob R 0) ⥤ Mat_ (UndottedDisorientedCob R ω) where
  obj M := ⟨M.ι, fun i => G.obj (M.X i)⟩
  map φ i j := G.map (φ i j)
  map_id M := Mat_.hom_ext _ _ fun i j => by
    classical
    by_cases h : i = j
    · subst h
      exact (congrArg G.map (Mat_.id_apply_self M i)).trans
        ((G.map_id _).trans (Mat_.id_apply_self ⟨M.ι, _⟩ i).symm)
    · exact (congrArg G.map (Mat_.id_apply_of_ne M _ _ h)).trans
        ((G.map_zero _ _).trans (Mat_.id_apply_of_ne ⟨M.ι, _⟩ _ _ h).symm)
  map_comp φ ψ := Mat_.hom_ext _ _ fun i j => by
    refine (congrArg G.map (Mat_.comp_apply φ ψ i j)).trans
      ((G.map_sum _ _).trans (Eq.trans ?_ (Mat_.comp_apply _ _ i j).symm))
    exact Finset.sum_congr rfl fun _ _ => G.map_comp _ _

instance [G.Additive] : (mapMatrices G).Additive where
  map_add {_ _ φ ψ} := Mat_.hom_ext _ _ fun i j => by
    show G.map ((φ + ψ) i j) = _
    exact G.map_add

/-- Isomorphisms from the values of `G` at the smoothings of a diagram to its disoriented
smoothings, of Euler characteristic zero, that carry the edges of the formal bracket to those of
the disoriented complex. -/
structure FormalComparison (hD : (ofLinkDiagram D).IsPlanar) where
  /-- The isomorphism at a state. -/
  iso (B : Finset (Fin D.numCrossings)) :
    G.obj ⟨stateSmoothing hD B⟩ ≅
      (⟨disorientedSmoothing D B, stateShift D B⟩ : UndottedDisorientedCob R ω)
  map_edge (B B' : Finset (Fin D.numCrossings)) :
    G.map (edgeMatrix R hD B B') ≫ (iso B').hom = (iso B).hom ≫ edgeMap ω D B B'
  hom_mem (B : Finset (Fin D.numCrossings)) :
    (iso B).hom ∈ UndottedDisorientedCob.ofEulerChar R ω 0 _ _
  inv_mem (B : Finset (Fin D.numCrossings)) :
    (iso B).inv ∈ UndottedDisorientedCob.ofEulerChar R ω 0 _ _

namespace FormalComparison

variable {G} {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {hD'' : (ofLinkDiagram D'').IsPlanar} (κ : FormalComparison G hD) (κ' : FormalComparison G hD')
  (κ'' : FormalComparison G hD'')

/-- The disoriented morphism of a formal one between two states. -/
def entry {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    (x : LinkHomology.StateHom R hD hD' B B') : StateHom R ω B B' :=
  (κ.iso B).inv ≫ G.map x ≫ (κ'.iso B').hom

variable {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
  {B'' : Finset (Fin D''.numCrossings)}

theorem entry_comp (x : LinkHomology.StateHom R hD hD' B B')
    (y : LinkHomology.StateHom R hD' hD'' B' B'') :
    κ.entry κ'' (x ≫ y) = κ.entry κ' x ≫ κ'.entry κ'' y := by
  simp only [entry, Category.assoc, Functor.map_comp, Iso.hom_inv_id_assoc]

theorem entry_id : κ.entry κ (𝟙 _ : LinkHomology.StateHom R hD hD B B) = 𝟙 _ := by
  simp [entry]

theorem entry_edgeMatrix (B B₁ : Finset (Fin D.numCrossings)) :
    κ.entry κ (edgeMatrix R hD B B₁) = edgeMap ω D B B₁ := by
  rw [entry, κ.map_edge, Iso.inv_hom_id_assoc]

section

variable [G.Additive]

theorem entry_zero : κ.entry κ' (0 : LinkHomology.StateHom R hD hD' B B') = 0 := by
  simp [entry]

theorem entry_sum {ι : Type*} (s : Finset ι) (x : ι → LinkHomology.StateHom R hD hD' B B') :
    κ.entry κ' (∑ i ∈ s, x i) = ∑ i ∈ s, κ.entry κ' (x i) := by
  simp [entry, Functor.map_sum, Preadditive.comp_sum, Preadditive.sum_comp]

omit [G.Additive] in
theorem entry_smul [G.Linear R] (c : R) (x : LinkHomology.StateHom R hD hD' B B') :
    κ.entry κ' (c • x) = c • κ.entry κ' x := by
  simp [entry, Functor.map_smul, Linear.comp_smul, Linear.smul_comp]

/-- The formal bracket, sent along `G`, is the disoriented complex. -/
def complexIso (h : IsSquareZero R ω D) :
    ((mapMatrices G).mapHomologicalComplex _).obj ((ofLinkDiagram D).bracket R hD) ≅
      disorientedComplex D h :=
  HomologicalComplex.Hom.isoOfComponents
    (fun r => Mat_.diagonalIso fun B : StateLayer D r => κ.iso B.1)
    fun r r' (hr : r + 1 = r') => by
      subst hr
      refine Mat_.hom_ext _ _ fun i j => ?_
      refine (Mat_.diagonal_comp (fun B : StateLayer D r => (κ.iso B.1).hom) _ i j).trans ?_
      refine Eq.trans ?_
        (Mat_.comp_diagonal (fun B : StateLayer D (r + 1) => (κ.iso B.1).hom) _ i j).symm
      refine (congrArg (fun z => (κ.iso i.1).hom ≫ z i j)
        (CochainComplex.of_d (bracketObj R ω D) (bracketHom R ω D) r)).trans ?_
      refine (κ.map_edge i.1 j.1).symm.trans
        (congrArg (fun z => G.map z ≫ (κ.iso j.1).hom) ?_)
      exact (bracket_d R hD r i j).symm

variable {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'}

/-- The disoriented chain map of a formal one. -/
def lift (φ : (ofLinkDiagram D).bracket R hD ⟶ (ofLinkDiagram D').bracket R hD') :
    disorientedComplex D h ⟶ disorientedComplex D' h' :=
  (κ.complexIso h).inv ≫ ((mapMatrices G).mapHomologicalComplex _).map φ ≫ (κ'.complexIso h').hom

/-- Its entries are those of the formal map. -/
theorem lift_f_apply (φ : (ofLinkDiagram D).bracket R hD ⟶ (ofLinkDiagram D').bracket R hD')
    (r : ℤ) (B : StateLayer D r) (B' : StateLayer D' r) :
    (κ.lift κ' (h := h) (h' := h') φ).f r B B' = κ.entry κ' (φ.f r B B') := by
  refine (Mat_.diagonal_comp (N := bracketObj R ω D' r)
    (fun B : StateLayer D r => (κ.iso B.1).inv) _ B B').trans ?_
  refine congrArg ((κ.iso B.1).inv ≫ ·) ?_
  exact Mat_.comp_diagonal (M := (mapMatrices G).obj (((ofLinkDiagram D).bracket R hD).X r))
    (fun B : StateLayer D' r => (κ'.iso B.1).hom) _ B B'

/-- A formal homotopy equivalence gives one of the disoriented complexes, by the same entries. -/
theorem exists_homotopy_inverse
    (e : HomotopyEquiv ((ofLinkDiagram D).bracket R hD) ((ofLinkDiagram D').bracket R hD')) :
    ∃ ψ : disorientedComplex D' h' ⟶ disorientedComplex D h,
      ψ = κ'.lift κ e.inv ∧ Nonempty (Homotopy (κ.lift κ' e.hom ≫ ψ) (𝟙 _)) ∧
        Nonempty (Homotopy (ψ ≫ κ.lift κ' e.hom) (𝟙 _)) :=
  let E : HomotopyEquiv (disorientedComplex D h) (disorientedComplex D' h') :=
    ((HomotopyEquiv.ofIso (κ.complexIso h).symm).trans ((mapMatrices G).mapHomotopyEquiv e)).trans
      (HomotopyEquiv.ofIso (κ'.complexIso h'))
  have h₁ : E.hom = κ.lift κ' e.hom := Category.assoc _ _ _
  have h₂ : E.inv = κ'.lift κ e.inv := rfl
  ⟨E.inv, h₂, ⟨h₁ ▸ E.homotopyHomInvId⟩, ⟨h₁ ▸ E.homotopyInvHomId⟩⟩

/-- Formal maps of degree zero between diagrams whose shifts agree height by height give
homogeneous maps of degree zero. -/
theorem isHomogeneous_lift
    (hG : ∀ (X Y : BarNatan.UndottedCob R 0) (x : X ⟶ Y),
      x ∈ BarNatan.UndottedCob.homDegree R 0 X Y →
        G.map x ∈ UndottedDisorientedCob.ofEulerChar R ω 0 _ _)
    {φ : (ofLinkDiagram D).bracket R hD ⟶ (ofLinkDiagram D').bracket R hD'}
    (hφ : BarNatan.IsHomogeneousMap 0 φ)
    (hshift : ∀ B B', stateHeight D' B' = stateHeight D B → stateShift D' B' = stateShift D B) :
    IsHomogeneous (κ.lift κ' (h := h) (h' := h') φ) 0 := by
  intro r B B'
  show _ ∈ UndottedDisorientedCob.ofEulerChar R ω (0 + stateShift D B.1 - stateShift D' B'.1) _ _
  rw [lift_f_apply, hshift B.1 B'.1 (B'.2.trans B.2.symm), zero_add, sub_self]
  have := comp_mem_ofEulerChar (κ.inv_mem B.1)
    (comp_mem_ofEulerChar (hG _ _ _ (hφ r B B')) (κ'.hom_mem B'.1))
  rw [zero_add, zero_add] at this
  exact this

end

end FormalComparison

end Canon.ClarkMorrisonWalker
