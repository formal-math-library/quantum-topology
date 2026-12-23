import Canon.Lemmas.LanglandsTheory.Spherical.Shapes
import Canon.Lemmas.SatakeTheory.Existence.Framed.StartFrames
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.Charts
import Canon.Lemmas.SatakeTheory.OpenWindow.MovingChains
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.PositionMaps
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.CanonicalRoots

/-!
# Chains on discs in one position with sections of their first bundles

For a torus consider the chains with one Hecke step at one point of a curve whose second bundle is
in a given position to the first one.  With a section of the first bundle they have exactly one map
over every map of their points on the curve.

## Main definitions and results

* `SatakeTheory.Tori.discFrames`: the sections of the first bundle.
* `SatakeTheory.Tori.IsAtPosition`: chains in a given position.
* `SatakeTheory.Tori.existsUnique_frameMap`: their maps with sections.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsTheory LanglandsTheory.Hecke LanglandsTheory.ChainMoves DerivedGeometry InfinityCat
  MonoidalCategory CartesianMonoidalCategory
open LanglandsStatement.FactorisationOperation (identity colour labelMap Label)
open SatakeTheory.OneLabel (chainsOver)
open scoped MonObj

namespace SatakeTheory.Tori

theorem keepsStart_of_eqToHom {ρ ρ' : FactorisationOperation.{u + 1}} {f : ρ ⟶ ρ'} (e : ρ = ρ')
    (hf : f = eqToHom e) (h : (colour ρ).isHecke = true) : KeepsStart f := by
  subst e hf
  exact keepsStart_id h

section Frames

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {ρ : FactorisationOperation.{u + 1}}

/-- Maps of chains over an operation keep the start. -/
theorem keepsStart_hom {b b' : (chainsOver k H X ρ).obj} (m : b ⟶ b') (s : StartFrame b.1) :
    KeepsStart (ChainPoint.Hom.operation m.1) :=
  keepsStart_of_eqToHom _ (chainFibre_hom_operation m) s.isConnected.isHecke

variable [Algebra.FiniteType k H]

variable (k H X ρ) in
/-- **The sections of the first bundle** of chains over an operation. -/
def discFrames : (chainsOver k H X ρ).obj ⥤ Type u where
  obj b := StartFrame b.1
  map m := ↾fun s => s.push m.1 (keepsStart_hom m s)
  map_id b := ConcreteCategory.hom_ext _ _ fun s => s.push_id (keepsStart_hom (𝟙 b) s)
  map_comp m m' := ConcreteCategory.hom_ext _ _ fun s =>
    (s.push_push m.1 m'.1 (keepsStart_hom m s)
      (keepsStart_hom m' (s.push m.1 (keepsStart_hom m s)))
      (keepsStart_hom (m ≫ m') s)).symm

end Frames

section Shape

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {l : Λ →+ ℤ}

/-- **The shape of a position does not depend on the trivialisation.** -/
theorem hasPositionShape_of_frame {A : RootedGrassmannianPoint k H X 0} (h : HasPositionShape A P l)
    {r : testScheme (PuncturedDiscData.functionsFunctor.obj (A.point.chain.discOn Set.univ)) ⟶
      (A.point.chain.torsor ((ChainPoint.startNode A.isHecke).around Set.univ)).tot} (hr : r ≫
      (A.point.chain.torsor ((ChainPoint.startNode A.isHecke).around Set.univ)).proj = 𝟙 _) :
    HasPositionShape ⟨A.point, A.operation_eq, r, hr⟩ P l := by
  obtain ⟨e, he, a, ϖ, v, hϖ, hv, hm⟩ := h
  have hg' := exists_act_eq
    (A.point.chain.torsor ((ChainPoint.startNode A.isHecke).around Set.univ)) A.frame_proj hr
  obtain ⟨g, hg⟩ := hg'
  have hm' := hm.act_left g
  have e1 : (discMap A.startNode_le_offNode ≫ g)⁻¹ * (functionsTestHom X A.offHom ≫ a *
      GrassmannianPoint.cocharacterPoint P l v) = (functionsTestHom X A.offHom ≫ (g⁻¹ * a)) *
        GrassmannianPoint.cocharacterPoint P l v := by
    rw [discMap_start, MonObj.comp_mul, GrpObj.comp_inv, mul_assoc]
  exact ⟨e, he, g⁻¹ * a, ϖ, v, hϖ, hv, isMove_of_eq hg (e1 ▸ hm') hr⟩

end Shape

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Coalgebra.IsCocomm k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)
  {ρ : FactorisationOperation.{u + 1}} (hρ : ρ = identity (FactorisationColour.whole 0 true))
  {b b' : (chainsOver k H X ρ).obj}

/-- A chain with a section of its first bundle, as a point of the Grassmannian with unit roots. -/
def framePoint (b : (chainsOver k H X ρ).obj) (s : StartFrame b.1) :
    RootedGrassmannianPoint k H X 0 where
  point := withUnitRoots hH b.1
  operation_eq := b.2.trans hρ
  frame := s.hom
  frame_proj := s.hom_proj

/-- Its maps. -/
def framePointMap (m : b ⟶ b') (s : StartFrame b.1) :
    framePoint hH hρ b s ⟶ framePoint hH hρ b' (s.push m.1 (keepsStart_hom m s)) where
  hom := unitRootsMap hH m.1
  operation_eq := chainFibre_hom_operation m
  frame_eq := s.push_hom m.1 (keepsStart_hom m s)

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : BorelTorus k H Λ) (l : Λ →+ ℤ)

/-- Its first bundle has a section with the second one in a given position. -/
def IsAtPosition (b : (chainsOver k H X ρ).obj) : Prop :=
  ∃ s : StartFrame b.1, HasPositionShape (framePoint hH hρ b s) P l

variable {P l hH hρ}

/-- Positions pass along maps. -/
theorem IsAtPosition.map (h : IsAtPosition hH hρ P l b) (m : b ⟶ b') :
    IsAtPosition hH hρ P l b' :=
  h.imp' (fun s => s.push m.1 (keepsStart_hom m s)) fun s hs =>
    hasPositionShape_of_hom (framePointMap hH hρ m s) hs

/-- **Every section of the first bundle has that position.** -/
theorem IsAtPosition.hasPositionShape (h : IsAtPosition hH hρ P l b) (s : StartFrame b.1) :
    HasPositionShape (framePoint hH hρ b s) P l :=
  h.elim fun _ ht => hasPositionShape_of_frame ht s.hom_proj

/-- **Chains in one position with sections of their first bundles** have exactly one map over every
map of their points on the curve. -/
theorem existsUnique_frameMap [IsCommMonObj (hopfGroup k H)] (hb : IsAtPosition hH hρ P l b)
    (hb' : IsAtPosition hH hρ P l b') (s : StartFrame b.1) (s' : StartFrame b'.1)
    (g : b.1.algebra ⟶ b'.1.algebra) (hp : b'.1.points 0 = testHom g ≫ b.1.points 0) :
    ∃! m : b ⟶ b', ChainPoint.Hom.map m.1 = g ∧ s.push m.1 (keepsStart_hom m s) = s' := by
  have hA := hb.hasPositionShape s
  have hB := hb'.hasPositionShape s'
  have e : b.1.operation = b'.1.operation := b.2.trans b'.2.symm
  have : Subsingleton (Label b'.1.operation) := by
    rw [show b'.1.operation = ρ from b'.2, hρ]
    exact inferInstanceAs (Subsingleton (Fin 1))
  have : Subsingleton (Label b.1.operation) := by
    rw [show b.1.operation = ρ from b.2, hρ]
    exact inferInstanceAs (Subsingleton (Fin 1))
  have hp' : ∀ i, b'.1.points i = testHom g ≫ b.1.points (labelMap (eqToHom e) i) := fun i => by
    rw [Subsingleton.elim i 0, Subsingleton.elim (labelMap (eqToHom e) 0) 0]
    exact hp
  obtain ⟨f, ho, hg⟩ := exists_chainHom_of_hasPositionShape P l (A := framePoint hH hρ b s)
    (B := framePoint hH hρ b' s') g hp' hA hB
  obtain ⟨t, ht, -⟩ := hA
  obtain ⟨φ, hφo, hφ, hframe⟩ := exists_framed_chainHom f ho ht
  let m : b ⟶ b' := ⟨φ, IsHomLift.of_fac' _ _ _ b.2 b'.2 (hφo.trans (by simp; rfl))⟩
  refine ⟨m, ⟨hφ.trans hg, (StartFrame.eq_push hframe).symm⟩, fun m' hm' => Subtype.ext ?_⟩
  refine OpenWindow.IsFramed.eq_of_map (A := framePoint hH hρ b s) (B := framePoint hH hρ b' s')
    ⟨chainFibre_hom_operation m', fun _ => ?_⟩ ⟨hφo, fun _ => hframe⟩
    (hm'.1.trans (hφ.trans hg).symm)
  exact (congrArg (fun t => StartFrame.hom t ≫ _) hm'.2.symm).trans
    (s.push_hom m'.1 (keepsStart_hom m' s))

end SatakeTheory.Tori
