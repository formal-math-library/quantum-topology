import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.AssemblySteps
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FiniteFibreDetect
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.LinePieces
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# Crystals on proper schemes, piece by piece

A property of crystals on a proper scheme that passes to extensions holds for all crystals once it
holds for those that live on one piece of a closed subscheme of a product of projective lines.

## Main results

* `LanglandsTheory.forall_of_linePieces`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated Simplicial SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack SatakeTheory

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] {T : Over (Spec (CommRingCat.of k))} [IsProper T.hom]
  (C : ∀ ⦃Q : Scheme.{u}⦄, (Q ⟶ Spec (.of k)) → Prop) (hline : C (projectiveLine k).hom)
  (hprod : ∀ ⦃Q R : Scheme.{u}⦄ (q : Q ⟶ Spec (.of k)) (r : R ⟶ Spec (.of k)),
    C q → C r → C (pullback.fst q r ≫ q))

include hline hprod in
/-- **Crystals on a proper scheme are built from crystals on pieces**: let a property of crystals
pass to extensions and hold for those without values at the field points off a piece inside a closed
subset.  It holds for all crystals without values off this subset. -/
theorem forall_of_linePieces
    (P : StableHomotopy (isStableCategory_qcoh ((schemeDeRham k).obj T)) → Prop)
    (hzero : ∀ K, IsZero K → P K)
    (hext : ∀ D ∈ distTriang (StableHomotopy (isStableCategory_qcoh ((schemeDeRham k).obj T))),
      P D.obj₁ → P D.obj₃ → P D.obj₂)
    {S : Set T.left} (hS : IsClosed S)
    (hP : ∀ p : LinePiece C T, Set.range p.incl ⊆ S → ∀ K, vanishesOff T (Set.range p.incl) K → P K)
    {K : StableHomotopy (isStableCategory_qcoh ((schemeDeRham k).obj T))}
    (hK : vanishesOff T S K) : P K := by
  let h := isStableCategory_qcoh ((schemeDeRham k).obj T)
  have := h.quasicategory
  let _ : HasShift (hoFunctor.obj (QCoh ((schemeDeRham k).obj T) : SSet.{u + 1})) ℤ :=
    inferInstanceAs (HasShift (StableHomotopy h) ℤ)
  let _ : Preadditive (hoFunctor.obj (QCoh ((schemeDeRham k).obj T) : SSet.{u + 1})) :=
    inferInstanceAs (Preadditive (StableHomotopy h))
  have : HasZeroObject (hoFunctor.obj (QCoh ((schemeDeRham k).obj T) : SSet.{u + 1})) :=
    inferInstanceAs (HasZeroObject (StableHomotopy h))
  have (n : ℤ) : (shiftFunctor (hoFunctor.obj (QCoh ((schemeDeRham k).obj T) : SSet.{u + 1}))
      n).Additive := inferInstanceAs (shiftFunctor (StableHomotopy h) n).Additive
  let _ : Pretriangulated (hoFunctor.obj (QCoh ((schemeDeRham k).obj T) : SSet.{u + 1})) :=
    inferInstanceAs (Pretriangulated (StableHomotopy h))
  refine forall_of_strata (U := (schemeDeRham k).obj T) (BasedFunctor.id _) (𝟙 _)
    (suspensionShiftIso h) (fun _ => Iff.rfl) P hzero hext
    (fun M h => isZero_of_forall_fieldBound M fun l R p hp hR d _ =>
      h R p hp hR (fun x _ => Set.mem_univ x) d) (Q := fun _ => True) (fun _ _ _ _ => trivial)
    hS (fun Z hZS hZ hne => ?_) K trivial hK
  obtain ⟨V, p, hV, hne', hr⟩ := exists_linePiece C hline hprod hZ hne
  exact ⟨V, hV, hne', fun N _ hN => hP p (hr ▸ Set.inter_subset_left.trans hZS) N (hr ▸ hN)⟩

end LanglandsTheory

end
