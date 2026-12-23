/-
Braided functors from the framed tangles to the modules of a quantum group, with their values.
-/
import Canon.Lemmas.Kontsevich.ClosedBraid.ReverseWord
import Canon.Lemmas.QuantumInvariant.KillingFunctorValue
import Canon.Lemmas.QuantumInvariant.RibbonModuleFunctor

/-!
# The functor of a representation of a simple Lie algebra

For every representation `ρ` of a simple Lie algebra on a space `V` of finite dimension there is a
braided functor from the framed tangles to the topologically free modules over the quantum group
that preserves the twist and sends the strand `+` to `V⟦h⟧`. On a closed framed tangle every such
functor is the multiplication by the trace of a braid word that closes to the framed link of the
tangle.

* `QuantumInvariant.IsKillingWordValue.of_functor`: the values of these functors.
* `QuantumInvariant.IsKillingWordValue.exists_functor`: there is such a functor.
-/

open CategoryTheory Hadic Kontsevich PowerSeries QuantumGroup TangleB
open scoped Manifold

namespace QuantumInvariant.IsKillingWordValue

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsSimple ℂ g] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V} {r : ℕ} {𝔥 : LieSubalgebra ℂ g} {b : LieAlgebra.Basis (Fin r) 𝔥}
  {C : CartanDatum (Fin r)} {hb : ∀ i j, b.A i j = C.cartan j i} {hC : C.IsFiniteType}
  {hC' : C.IsIndecomposable} {w₀ : List (Fin r)} {hw₀ : C.IsLongestWord w₀} {i : Fin r}

/-- The value of a functor of the representation on a closed framed tangle is the trace of a braid
word that closes to the framed link of the tangle. -/
theorem of_functor
    {M : MonoidalCategory (TopologicallyFreeModule ℂ (UhB ℂ C (UhB.killingParameter b C i)))}
    {B : BraidedCategory (TopologicallyFreeModule ℂ (UhB ℂ C (UhB.killingParameter b C i)))}
    {F : FT ⥤ TopologicallyFreeModule ℂ (UhB ℂ C (UhB.killingParameter b C i))} [F.Braided]
    {ψ : UhB ℂ C (UhB.killingParameter b C i) ≃ₐ[ℂ⟦X⟧]
      FormalSeries (UniversalEnvelopingAlgebra ℂ g)}
    (hMB : Published3.IsRMatrixBraiding
      (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).2.1.isBialgebra
      (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).1.1 M B)
    (hv : ∀ w, FiniteDimensional ℂ (F.obj w).V ∧ (F.map (FT.twist.hom.app w)).1 =
      FormalHom.ofSeries (FormalSeries.toPowerSeries ((F.obj w).ρ
        (Ring.inverse (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).1.2))))
    (hψ : IsKillingLinkValue.IsLift b ψ)
    (hX : F.obj ([true] : List Bool) =
      ⟨V, (FormalSeries.map (UniversalEnvelopingAlgebra.lift ℂ ρ)).comp ψ.toAlgHom⟩)
    {m : ℕ} {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {f : FT.of [] ⟶ FT.of []} {T : FramedTangleB 0 m} (hf : FT.IsMember f T)
    (hs : ∀ j, T.selfLinking j = L.framing j)
    (hL : L.toLink.IsotopicB (circleLink3 T.toTangleB).toSphere) {x : ℂ⟦X⟧}
    (hx : ∀ n, (F.map f).1 n = coeff n x • LinearMap.id) : IsKillingWordValue ρ L x := by
  obtain ⟨n, w, e, hw⟩ := L.exists_isFramedClosure
  obtain ⟨ha, hε, hav⟩ := rootK_neg_twoRho_laws b hb hC hC' w₀ hw₀ i
  obtain ⟨G, hG, rG, hGF, hGx⟩ := RibbonModule.exists_isRibbonFunctor
    (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).2.1
    (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).2.2.1 hMB F hv
  have hX' : G.obj ([true] : List Bool) = wordModule ρ ψ _ _ :=
    ObjectProperty.FullSubcategory.ext ((hGF _).trans hX)
  refine of_reverse ρ b C hb hC hC' w₀ hw₀ i ψ hψ hw (hGx f x hx ▸ ?_)
  exact ofPowerSeries_scalar_map ρ ψ (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).2.1
    (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).2.2.1 ha hε hav G rG.2.2 (eqToIso hX') hf hs
    hL hw

variable (ρ b C hb hC hC' w₀ hw₀ i) in
/-- **The functor of a representation**, with its values on closed framed tangles. -/
theorem exists_functor :
    ∃ (M : MonoidalCategory (TopologicallyFreeModule ℂ (UhB ℂ C (UhB.killingParameter b C i))))
      (B : BraidedCategory (TopologicallyFreeModule ℂ (UhB ℂ C (UhB.killingParameter b C i))))
      (F : FT ⥤ TopologicallyFreeModule ℂ (UhB ℂ C (UhB.killingParameter b C i))) (_ : F.Braided)
      (ψ : UhB ℂ C (UhB.killingParameter b C i) ≃ₐ[ℂ⟦X⟧]
        FormalSeries (UniversalEnvelopingAlgebra ℂ g)),
      Published3.IsRMatrixBraiding
          (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).2.1.isBialgebra
          (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).1.1 M B ∧
        (∀ w, FiniteDimensional ℂ (F.obj w).V ∧ (F.map (FT.twist.hom.app w)).1 =
          FormalHom.ofSeries (FormalSeries.toPowerSeries ((F.obj w).ρ
            (Ring.inverse (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).1.2)))) ∧
        IsKillingLinkValue.IsLift b ψ ∧
        F.obj ([true] : List Bool) =
          ⟨V, (FormalSeries.map (UniversalEnvelopingAlgebra.lift ℂ ρ)).comp ψ.toAlgHom⟩ ∧
        ∀ {m : ℕ} (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
          {f : FT.of [] ⟶ FT.of []} {T : FramedTangleB 0 m}, FT.IsMember f T →
          (∀ j, T.selfLinking j = L.framing j) →
          L.toLink.IsotopicB (circleLink3 T.toTangleB).toSphere →
            ∃ x, IsKillingWordValue ρ L x ∧ ∀ n, (F.map f).1 n = coeff n x • LinearMap.id := by
  obtain ⟨ψ, -, -, hψ⟩ := (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).2.2.2
  obtain ⟨G, hG, rG, hX⟩ := RibbonModule.exists_isRibbonFunctor_obj_eq
    (wordModule ρ ψ (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).2.1
      (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).2.2.1)
  obtain ⟨M, B, F, hF, hMB, hv, hFG, hx⟩ := RibbonModule.exists_braided _ _ G rG.2.2
  have hX' := (hFG ([true] : List Bool)).trans (congrArg (fun M => M.obj) hX)
  exact ⟨M, B, F, hF, ψ, hMB, hv, hψ, hX',
    fun L f T hf hs hL => ⟨_, of_functor hMB hv hψ hX' hf hs hL (hx f), hx f⟩⟩

end QuantumInvariant.IsKillingWordValue
