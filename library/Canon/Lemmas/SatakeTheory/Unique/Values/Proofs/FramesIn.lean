import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.FramedChains
import Canon.Lemmas.SatakeTheory.OpenWindow.LoopPoints
import Canon.Lemmas.SatakeTheory.Unique.Values.ArcAlgebra
import Canon.Lemmas.SatakeTheory.Unique.Values.MovedFrames

/-!
# Arcs act on the frames of chains over an open of the curve

The chains of one step whose point lies in an affine open of the curve with a coordinate have discs
of power series in the coordinate, so their frames are a torsor under the arcs of the group, and
these are the points of one connected algebra.

## Main definitions

* `SatakeTheory.LocalHecke.chainsIn`: the chains over an open of the curve.
* `SatakeTheory.LocalHecke.framesIn`: their frames.

## Main results

* `SatakeTheory.LocalHecke.exists_framesAction`: the action of arcs.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat DerivedGeometry SSet
  LanglandsStatement LanglandsTheory LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (restrictPoints)
open LanglandsStatement.FactorisationOperation (identity Label)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.OpenWindow
open scoped PowerSeries

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) (V : X.left.Opens)

/-- The point of the curve lies in the open. -/
def liesIn : ObjectProperty (localFibre hL (identity (heckeColour.{u} 0))).obj :=
  fun a => ∀ i, ⊤ ≤ (a.1.chain.points i).left ⁻¹ᵁ V

theorem liesIn_of_hom {a b : (localFibre hL (identity (heckeColour.{u} 0))).obj} (f : a ⟶ b)
    (h : liesIn hL V a) : liesIn hL V b := fun i => by
  rw [(RootedChainPoint.Hom.chain f.1).points_eq i]
  exact le_preimage_comp _ (h _)

/-- The chains of one step over an open of the curve. -/
@[reducible] def chainsIn : ClassicalPrestack k :=
  restrictPoints (localFibre hL (identity (heckeColour.{u} 0))) (liesIn hL V) (liesIn_of_hom hL V)

/-- Their frames. -/
@[reducible] def framesIn : (chainsIn hL V).obj ⥤ Type u :=
  ObjectProperty.ι _ ⋙ chainFrames hL (identity (heckeColour.{u} 0))

variable {hL V}

/-- The disc of a chain over the open. -/
theorem isDiscIn (a : (chainsIn hL V).obj) : IsDiscIn V (a.obj.1.chain.discOn Set.univ) where
  punctured := discOn_punctured _
  card_points := by
    obtain ⟨i, hi⟩ : ∃ i : Label a.obj.1.chain.operation, ∀ j, j = i := by
      rw [show a.obj.1.chain.operation = identity (heckeColour 0) from a.obj.2]
      exact ⟨(0 : Fin 1), fun j => Subsingleton.elim (α := Fin 1) j 0⟩
    refine Finset.card_eq_one.2 ⟨a.obj.1.chain.points i, Finset.ext fun q => ?_⟩
    rw [ChainNode.mem_pointsAt, Finset.mem_singleton]
    exact ⟨fun ⟨j, _, h⟩ => h ▸ congrArg _ (hi j), fun h => ⟨i, trivial, h.symm⟩⟩
  le_preimage q hq := by
    obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact a.property i

variable [IsAlgClosed k] {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)

/-- The point of the group on the disc of an arc. -/
def arcPoint (a : (chainsIn hL V).obj) (ψ : H →ₐ[k] (a.obj.1.chain.algebra : Type u)⟦X⟧) :
    testScheme (functionsFunctor.obj (a.obj.1.chain.discOn Set.univ)) ⟶ hopfGroup k H :=
  algHomEquivSpec ((openSeries (isDiscIn a) hV hs).symm.toAlgHom.comp ψ)

theorem bijective_arcPoint (a : (chainsIn hL V).obj) :
    Function.Bijective (arcPoint (H := H) hV hs a) := by
  refine algHomEquivSpec.bijective.comp ⟨fun ψ ψ' h => ?_, fun ψ => ?_⟩
  · exact AlgHom.ext fun x => (openSeries (isDiscIn a) hV hs).symm.injective (AlgHom.congr_fun h x)
  · exact ⟨(openSeries (isDiscIn a) hV hs).toAlgHom.comp ψ,
      AlgHom.ext fun x => (openSeries (isDiscIn a) hV hs).symm_apply_apply (ψ x)⟩

/-- The points of arcs are natural in the parameters. -/
theorem functionsTestHom_comp_arcPoint {a b : (chainsIn hL V).obj}
    (f : a.obj.1.chain.discOn Set.univ ⟶ b.obj.1.chain.discOn Set.univ)
    (ψ : H →ₐ[k] (a.obj.1.chain.algebra : Type u)⟦X⟧) :
    functionsTestHom X f ≫ arcPoint hV hs a ψ =
      arcPoint hV hs b ((PowerSeries.mapAlgHom f.map.hom).comp ψ) := by
  refine (algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec (AlgHom.ext fun x => ?_))
  refine (openSeries (isDiscIn b) hV hs).injective (Eq.trans ?_
    ((openSeries (isDiscIn b) hV hs).apply_symm_apply _).symm)
  exact (AlgHom.congr_fun (openSeries_comp (isDiscIn a) (isDiscIn b) hV hs f)
    ((openSeries (isDiscIn a) hV hs).symm (ψ x))).trans
      (congrArg (PowerSeries.mapAlgHom f.map.hom) ((openSeries (isDiscIn a) hV hs).apply_symm_apply _))

include hV hs in
/-- **Arcs act simply transitively on the frames** of the chains over an affine open with a
coordinate, and these arcs are the points of one connected algebra. -/
theorem exists_framesAction [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] :
    ∃ B : CommAlgCat.{u} k, ContractsToSmooth k B ∧ ConnectedSpace (PrimeSpectrum B) ∧
      ∃ act : ∀ b, (framesIn hL V).obj b → (B ⟶ (chainsIn hL V).p.obj b) → (framesIn hL V).obj b,
        (∀ b s, Function.Bijective (act b s)) ∧ ∀ {b c} (m : b ⟶ c) s γ,
          (framesIn hL V).map m (act b s γ) =
            act c ((framesIn hL V).map m s) (γ ≫ (chainsIn hL V).p.map m) := by
  obtain ⟨B, _, _, hB, hc, e, he⟩ := exists_arcAlgebra k H
  refine ⟨.of k B, hB, hc, fun b s γ => StartFrame.move s (arcPoint hV hs b (e _ γ.hom)),
    fun b s => ?_, fun {b c} m s γ => ?_⟩
  · refine (StartFrame.bijective_move s).comp ((bijective_arcPoint hV hs b).comp
      ((e _).bijective.comp ?_))
    exact ⟨fun _ _ h => CommAlgCat.hom_ext h, fun f => ⟨CommAlgCat.ofHom f, rfl⟩⟩
  · refine (StartFrame.push_move s _ (RootedChainPoint.Hom.chain m.hom.1)
      (keepsStart_of_fiber hL m.hom s.isConnected.isHecke)).trans ?_
    refine congrArg (StartFrame.move ((framesIn hL V).map m s)) ?_
    exact (functionsTestHom_comp_arcPoint hV hs _ _).trans
      (congrArg (arcPoint hV hs c) (he _ _).symm)

end SatakeTheory.LocalHecke

end
