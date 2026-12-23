import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.TorusReductive
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Representation
import Canon.Lemmas.SatakeTheory.VacuumChart.SplitFamily
import Canon.Lemmas.SatakeTheory.VacuumChart.ZeroWeight

/-!
# Lifts of derivations of the parameters of torsors of a torus

Derivations of the parameters of a family of torsors lift to the charts, for a smooth reductive
group. If the family is induced from torsors of a torus, the lifts may be chosen so that they
differ by an adjoint row of weight zero.

## Main results

* `SatakeTheory.CoarseFunctor.exists_extendChartLifts`
* `SatakeTheory.CoarseFunctor.exists_torusLifts`
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode IsReductive BorelTorus)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong)

universe u

namespace SatakeTheory.CoarseFunctor

section Lifts

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H] [CommRing R]
  [Algebra k R] {C : TwoChartCurve k}

/-- Derivations of the parameters lift to the charts. -/
theorem exists_extendChartLifts {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (T : TwoChartTorsor H C R) (D : Derivation k R R) : ∃ e₀ e₁, ExtendChartLifts T D e₀ e₁ := by
  obtain ⟨d₀, hd₀⟩ := IsTorsorDerivation.exists_lift hμ (i := (TwoChartTorsor.Hom.id T).hom₀)
    (fun _ ↦ rfl) (paramDerivation D C.A₀)
  obtain ⟨d₁, hd₁⟩ := IsTorsorDerivation.exists_lift hμ (i := (TwoChartTorsor.Hom.id T).hom₁)
    (fun _ ↦ rfl) (paramDerivation D C.A₁)
  obtain ⟨e₀, he₀, ht₀⟩ := hd₀.exists_extend (i' := (TwoChartTorsor.Hom.id T).homOverlap)
    (fun _ ↦ rfl) (fun _ ↦ rfl) T.ι₀ (d' := paramDerivation D C.A) (paramDerivation_map D C.i₀)
  obtain ⟨e₁, he₁, ht₁⟩ := hd₁.exists_extend (i' := (TwoChartTorsor.Hom.id T).homOverlap)
    (fun _ ↦ rfl) (fun _ ↦ rfl) T.ι₁ (d' := paramDerivation D C.A) (paramDerivation_map D C.i₁)
  exact ⟨e₀, e₁, he₀, he₁, ⟨d₀, hd₀, ht₀⟩, ⟨d₁, hd₁, ht₁⟩⟩

end Lifts

variable {k H Λ B : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [CommRing B] [Algebra k B] (hG : IsReductive k H)
  {P : BorelTorus k H Λ} {C : TwoChartCurve k}
  {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

include hG in
/-- **Derivations of the parameters of torsors of a torus** have lifts that differ by an adjoint row
of weight zero. -/
theorem exists_torusLifts (hdc : FDComod.IsComatrix (k := k) fun i j ↦ antipode k (d j i))
    {T : TwoChartTorsor H C B}
    {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C B} (r : FamilyAlong P.torus T U)
    (D : Derivation k B B) : ∃ e₀ e₁, ExtendChartLifts T D e₀ e₁ ∧
      ∃ w ∈ weightRows r.hom (fun i j ↦ antipode k (d j i)) 0,
        e₀ - e₁ = (adjointDerivation T.P hd w).1 := by
  obtain ⟨⟨N, c, σ, hc, hσ, -, htop⟩, -, ⟨μ, hμ⟩, -⟩ := hG.exists_representation
  have := HopfAlgebra.finiteType_addMonoidAlgebra k Λ
  have := HopfAlgebra.connectedSpace_addMonoidAlgebra k Λ
  obtain ⟨-, -, ⟨μ', hμ'⟩, hT⟩ :=
    (HopfAlgebra.isReductive_addMonoidAlgebra k Λ).exists_representation
  obtain ⟨f₀, f₁, hf⟩ := exists_extendChartLifts hμ' U D
  obtain ⟨e₀, e₁, he, h₀, h₁⟩ := hf.exists_along hσ hc hμ htop r
  obtain ⟨w, hw⟩ := (adjointDerivation T.P hd).surjective ⟨_, he.sub_mem⟩
  refine ⟨e₀, e₁, he, w, mem_weightRows_zero r.hom hd hdc (ε := f₀ - f₁)
    hf.sub_mem.isEquivariant fun a ↦ ?_, (congrArg Subtype.val hw).symm⟩
  rw [hw]
  exact (map_sub r.hom.toAlgHom _ _).trans (congrArg₂ (· - ·) (h₀ a) (h₁ a))

end SatakeTheory.CoarseFunctor

end
