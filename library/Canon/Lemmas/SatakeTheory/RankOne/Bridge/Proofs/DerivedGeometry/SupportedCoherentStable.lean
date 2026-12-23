import Canon.Bridge.Proofs.DerivedGeometry.ModuleStable
import Canon.DerivedGeometry.SmoothPoints
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentClosure
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.Stable.FullSubcategoryClosure
import Canon.Lemmas.InfinityCat.Stable.StablePushouts

/-!
# Coherent sheaves with prescribed support form a stable infinity-category

Evaluation of quasi-coherent sheaves at a point carries null pushout squares to null pushout
squares once colimits of sheaves are detected by the evaluations.  Coherence with support in `N`
passes to cofibres and fibres of modules, and the zero module has it, so the coherent sheaves
with support in `N` form a stable full subcategory of the quasi-coherent sheaves.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

attribute [local instance 2000] Preorder.smallCategory

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

section

variable {v : (DGAlgebra k) _⦋0⦌}

/-- The modules over the algebra of a vertex form a stable infinity-category. -/
theorem isStableCategory_underlying_modProj :
    IsStableCategory (underlying (modProj v) : SSet.{u + 1}) := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  exact isStableCategory_moduleCategory R

end

namespace Prestack

open _root_.DerivedGeometry.Prestack

variable {Y : Prestack k}

section

variable (hS : IsStableCategory (QCoh Y : SSet.{u + 1}))
  (hdet : ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n))
    (d : K ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1})) (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌),
    ι₁ ≫ d = const x → (InfinityCat.IsColimitCocone d x ↔
      ∀ y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
        InfinityCat.IsColimitCocone (d ≫ underlyingEvaluation Y y)
          ((underlyingEvaluation Y y).app _ x)))

include hS hdet

/-- Evaluation preserves zero objects when it detects colimits. -/
theorem isZeroVertex_underlyingEvaluation {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hx : IsZeroVertex _ x) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    IsZeroVertex _ ((underlyingEvaluation Y y).app _ x) := by
  have := hS.quasicategory
  have : Quasicategory (underlying (modProj ((dgPoints.algebra Y).app _ y)) : SSet.{u + 1}) :=
    (isStableCategory_underlying_modProj (k := k)).quasicategory
  let K : SSet.{u + 1} := ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1})
  have hK : ∀ n, IsEmpty (K.obj n) := fun n => ⟨fun s => s.2⟩
  have : IsEmpty (K _⦋0⦌) := hK _
  have : IsEmpty ((K ⊗ Δ[1]) _⦋0⦌) :=
    inferInstanceAs (IsEmpty (K _⦋0⦌ × (Δ[1] : SSet.{u + 1}) _⦋0⦌))
  obtain ⟨d⟩ := nonempty_hom_of_isEmpty (X := K ⊗ Δ[1]) (QCoh Y : SSet.{u + 1})
  exact isZeroVertex_of_isStronglyInitial isStableCategory_underlying_modProj.exists_zero
    ((isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).1
      ((hdet K (fun _ => inferInstance) d x (hom_ext_of_isEmpty_vertex _ _)).1
        ((isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).2
          (isStronglyInitial_of_isHomInitial hx.1)) y))

end

end Prestack

end SatakeTheory.RankOne.DerivedGeometry
