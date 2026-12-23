/-
The value of a ribbon functor on a framed link, for a representation of a simple Lie algebra.
-/
import Canon.Lemmas.QuantumInvariant.FramedClosureTangle
import Canon.Lemmas.QuantumInvariant.KillingRibbonTrace

/-!
# Ribbon functors from the framed tangles to the modules of a quantum group

A ribbon functor from the framed tangles to the modules of finite rank over a ribbon Hopf algebra
sends a closed framed tangle to a power series, an endomorphism of the unit object. When the functor
sends the strand to the module `V⟦h⟧` of a representation of a Lie algebra and the framed link of
the tangle is the closure of a braid word, this series is the trace of the matrices of the word,
read backwards.

## Main results

* `QuantumInvariant.IsKillingWordValue.ofPowerSeries_scalar_map`.
-/

open CategoryTheory MonoidalCategory PowerSeries Functor.LaxMonoidal Functor.OplaxMonoidal
open Kontsevich TangleB
open scoped Manifold

/-- There is a ribbon functor from the framed tangles to the modules of finite rank over a ribbon
Hopf algebra that sends the strand to a given module. -/
theorem QuantumInvariant.RibbonModule.exists_isRibbonFunctor_obj_eq {k : Type*} [CommRing k]
    {A : Type*} [Ring A] [Algebra k⟦X⟧ A] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    {Δ : A →ₐ[k⟦X⟧] Hadic.completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}
    {R : Hadic.completedTensor k A A} {v : A} {hS : Hadic.IsAntipode k Δ ε S}
    {hv : Hadic.IsRibbonElement k Δ ε S R v} (M : RibbonModule hS hv) :
    ∃ (F : FT ⥤ RibbonModule hS hv) (_ : F.Braided),
      TensorCat.IsRibbonFunctor F FT.twist (twist hS hv) ∧ F.obj ([true] : List Bool) = M :=
  letI := BraidedCategory.rigidCategoryOfRightRigidCategory (C := RibbonModule hS hv)
  FT.exists_isRibbonFunctor (twist hS hv) (isRibbon_twist hS hv) M

namespace QuantumInvariant.IsKillingWordValue

open QuantumGroup Hadic RibbonModule

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {r : ℕ} {C : CartanDatum (Fin r)} {t : ℂ⟦X⟧}
  (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
  (ψ : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra ℂ g))
  {Δ : UhB ℂ C t →ₐ[ℂ⟦X⟧] completedTensor ℂ (UhB ℂ C t) (UhB ℂ C t)}
  {ε' : UhB ℂ C t →ₐ[ℂ⟦X⟧] ℂ⟦X⟧} {S : UhB ℂ C t →ₗ[ℂ⟦X⟧] UhB ℂ C t}
  {R : completedTensor ℂ (UhB ℂ C t) (UhB ℂ C t)} {v : UhB ℂ C t}
  (hS : IsAntipode ℂ Δ ε' S) (hv : IsRibbonElement ℂ Δ ε' S R v)

/-- **The value of a ribbon functor on a framed link.** Let a ribbon functor from the framed tangles
to the modules of a ribbon Hopf algebra send the strand to the module of a representation. When the
closed framed tangle `T` forms the framed link `L` and `L` is the closure of a braid word, the value
of the functor on `T` is the trace of the matrices of the word, read backwards. -/
theorem ofPowerSeries_scalar_map {a : UhB ℂ C t} (ha : Δ a = tmul ℂ a a) (hε : ε' a = 1)
    (hav : drinfeldElement ℂ S R * Ring.inverse v = a) (F : FT ⥤ RibbonModule hS hv) [F.Braided]
    (rF : TensorCat.PreservesTwist F FT.twist (twist hS hv))
    (i : F.obj ([true] : List Bool) ≅ wordModule ρ ψ hS hv)
    {m : ℕ} {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {T : FramedTangleB 0 m} {f : 𝟙_ FT ⟶ 𝟙_ FT} (hf : FT.IsMember f T)
    (hs : ∀ j, T.selfLinking j = L.framing j)
    (hL : L.toLink.IsotopicB (circleLink3 T.toTangleB).toSphere)
    {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : Fin m → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w L e) :
    HahnSeries.ofPowerSeries ℤ ℂ (scalar hS hv (ε F ≫ F.map f ≫ η F)) =
      (IsLinkValue.powOp (actionMatrix ρ ψ a) *
        IsLinkValue.wordOp (braidingMatrix ρ ψ R) w.reverse :
        Matrix (Fin n → Fin (Module.finrank ℂ V)) (Fin n → Fin (Module.finrank ℂ V))
          (LaurentSeries ℂ)).trace := by
  have := ε_comp_map_of_isFramedClosure (isRibbon_twist hS hv) F rF i hw hL hs hf
  rw [← ofPowerSeries_scalar_ribbonTrace_rep ρ ψ hS hv ha hε hav, List.reverse_reverse,
    ← Category.assoc, this, Category.assoc, Functor.Monoidal.ε_η, Category.comp_id]

end QuantumInvariant.IsKillingWordValue
