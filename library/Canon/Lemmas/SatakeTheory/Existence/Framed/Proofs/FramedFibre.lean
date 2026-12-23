import Canon.Lemmas.LanglandsTheory.Grassmannian.BaseChange
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.ElementFibre

/-!
# The framed chains over an operation

The chains over an operation with an optional frame of the first bundle have signs of their roots.
Over the identity of a colour of Hecke kind with one cluster those with a frame are the points of
the Grassmannian.

## Main definitions and results

* `SatakeTheory.framedFibre`, with `SatakeTheory.framedCentre`: the framed chains and their signs.
* `SatakeTheory.grassmannianToFramed`: the points of the Grassmannian, with
  `SatakeTheory.bijective_map_grassmannianToFramed` and `SatakeTheory.exists_grassmannianToFramed`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  LanglandsStatement.FactorisationOperation

namespace SatakeTheory

/-- Equalities keep the start. -/
theorem keepsStart_eqToHom {ρ σ : FactorisationOperation.{u + 1}} (e : ρ = σ)
    (h : (colour ρ).isHecke = true) : KeepsStart (eqToHom e) := by
  subst e
  exact keepsStart_id h

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- **The chains over an operation with an optional frame.** -/
@[reducible] def framedFibre (ρ : FactorisationOperation.{u + 1}) : ClassicalPrestack k :=
  elementFibre hL (startFrames k H X) ρ

/-- The signs of the roots keep the frames. -/
theorem startFrames_map_markNeg (A : RootedChainPoint.{u, u + 1} k H X) (m : ℕ) :
    (startFrames k H X).map (markNeg A m) = 𝟙 _ :=
  (startFrames k H X).map_id A

/-- **The change of the signs of the roots of framed chains** at an input. -/
@[reducible] def framedCentre {ρ : FactorisationOperation.{u + 1}} {a : Fin ρ.src.index.card}
    (ha : (ρ.src.colour a).isHecke = true) : (framedFibre hL ρ).baseCenter :=
  elementCentre hL (startFrames k H X) ha startFrames_map_markNeg

omit [Algebra.FiniteType k H] in
/-- A map of chains that keeps the start takes a frame to the one with the same image. -/
theorem pushFrame_some_iff {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    (f : ChainPoint.Hom A B) (h : KeepsStart f.operation) {s : StartFrame A} {t : StartFrame B} :
    pushFrame f (some s) = some t ↔
      t.hom ≫ (ChainPoint.pushTorsor f (h.start_le_lift s.isConnected.isHecke)).hom =
        functionsTestHom X (ChainPoint.pushDiscHom f (Set.subset_univ _)) ≫ s.hom := by
  rw [pushFrame, Option.bind_some, dif_pos h, Option.some_inj]
  exact ⟨fun e => e ▸ s.push_hom f h, fun e => (StartFrame.eq_push e).symm⟩

variable {m : ℕ}

/-- The frame of a point of the Grassmannian. -/
def grassmannianFrame (A : RootedGrassmannianPoint k H X m) : StartFrame A.point.chain where
  isConnected := A.operation_eq ▸ ⟨rfl, fun _ _ => trivial⟩
  hom := A.frame
  hom_proj := A.frame_proj

/-- Maps over the identity of the colour keep the start. -/
theorem keepsStart_of_eq_eqToHom {A B : RootedGrassmannianPoint k H X m} {f : A.point ⟶ B.point}
    (h : f.chain.operation = eqToHom (A.operation_eq.trans B.operation_eq.symm)) :
    KeepsStart f.chain.operation :=
  h ▸ keepsStart_eqToHom _ A.isHecke

/-- **The points of the Grassmannian** as framed chains over the identity of their colour. -/
def grassmannianToFramed : (grassmannianGerbe k H X m).toBasedCategory ⥤ᵇ
    (framedFibre hL (identity (FactorisationColour.whole m true))).toBasedCategory where
  obj A := ⟨⟨A.obj.point, ⟨some (grassmannianFrame A.obj)⟩⟩, A.obj.operation_eq⟩
  map {A B} f := ⟨CategoryOfElements.homMk _ _ f.hom.hom
      (congrArg ULift.up ((pushFrame_some_iff _ (keepsStart_of_eq_eqToHom f.hom.operation_eq)).2
        f.hom.frame_eq)),
    IsHomLift.of_fac' (elementBase (startFrames k H X) ⋙ CategoryTheory.Prod.fst _ _) _ _
      A.obj.operation_eq B.obj.operation_eq (f.hom.operation_eq.trans (by
        simp
        exact (eqToHom_trans _ _).symm))⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl
  w := rfl

/-- **Maps of points of the Grassmannian are maps of framed chains.** -/
theorem bijective_map_grassmannianToFramed (A B : (grassmannianGerbe k H X m).obj) :
    Function.Bijective ((grassmannianToFramed hL).map : (A ⟶ B) → _) := by
  refine ⟨fun f g h => ObjectProperty.hom_ext _ (RootedGrassmannianPoint.Hom.ext
    (congrArg (fun φ => φ.1.1) h)), fun φ => ?_⟩
  have h₁ : φ.1.1.chain.operation = eqToHom (A.obj.operation_eq.trans B.obj.operation_eq.symm) :=
    fiber_map_fst (elementBase (startFrames k H X)) φ
  exact ⟨ObjectProperty.homMk ⟨φ.1.1, h₁, (pushFrame_some_iff _ (keepsStart_of_eq_eqToHom h₁)).1
    (congrArg ULift.down φ.1.2)⟩, Subtype.ext (CategoryOfElements.ext _ _ _ rfl)⟩

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) {Y : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve Y.hom]
  (hY : leftFibrations (nerveMap (RootedChainPoint.toBase k H Y)))

include hH in
/-- **Chains with a frame are points of the Grassmannian**, for a connected reductive group on a
smooth projective curve. -/
theorem exists_grassmannianToFramed {A : RootedChainPoint.{u, u + 1} k H Y}
    (e : A.chain.operation = identity (FactorisationColour.whole m true))
    (s : StartFrame A.chain) : ∃ P, (grassmannianToFramed hY).obj P = ⟨⟨A, ⟨some s⟩⟩, e⟩ :=
  ⟨⟨⟨A, e, s.hom, s.hom_proj⟩, Grassmannian.hasBaseChanges_point hH _⟩, rfl⟩

end SatakeTheory

end
