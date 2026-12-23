/-
The intertwiner of a monodromy with a given holonomy representation.
-/
import Canon.Lemmas.QuantumTeichmuller.PuncturedBridge.FibreCore

/-!
# The intertwiner of a monodromy

Let a monodromy have a holonomy representation `r`.  Its shear-bend parameters give, at a root
of unity of odd order `N`, irreducible representations of the polynomial core with trivial
puncture scalars, all isomorphic and of dimension `N ^ (3 g + p - 3)`; each is carried to its
image under the monodromy by an intertwiner, and any two intertwiners of any two of them are
conjugate up to a scalar.  The parameters are the same for every conjugate of `r`
(Bonahon–Liu, Theorem 40, for a given holonomy representation).

## Main results

* `FareySet.IdealTriangulation.exists_intertwiner_of_fibreHolonomy`.
-/

open CentralFractionEval Hyperbolic MulOpposite Skein Skein.QuantumTorus
open Surface (IsOfType)
open scoped Classical Manifold MatrixGroups

universe u v w

namespace FareySet

namespace IdealTriangulation

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
  {G : Type*} {C : Type*} [Group G] [CircularOrder C] [MulAction G C] {E : Type*}
  [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {g₀ p₀ : ℕ}
  {κ : ℂˣ} {N : ℕ}
  {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
    T'.InnerFractionAlgebra ℂ κ ≃ₐ[ℂ] T.InnerFractionAlgebra ℂ κ}

/-- **The intertwiner of a monodromy with a given holonomy representation.** -/
theorem exists_intertwiner_of_fibreHolonomy (T₀ : IdealTriangulation G p cusp ι)
    (hS : IsOfType S g₀ 0 p₀) (hgp : 2 < 2 * g₀ + p₀) (hΘ : IsCoordinateChange κ Θ)
    (hN : Odd N) (hκ : IsPrimitiveRoot (κ : ℂ) N)
    {o : Manifold.Orientation 𝓘(ℝ, ℂ) S} {f : S ≃ₜ S} {x₀ : S}
    {r : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hr : IsFibreHolonomy o f r) (e₀ : p ⁻¹' {x₀})
    {ρG : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hρG : ∀ c, ρG (unop (T₀.isQuotientCoveringMap.fundamentalGroupToMulOpposite e₀ c))⁻¹ = r c)
    {Φ : E ≃ₜ E} (hΦ : ∀ a, p (Φ a) = f (p a)) (φ : orderNormalizer G C)
    (hφ : ∀ c, Filter.map Φ (cusp c) = cusp ((φ : Equiv.Perm C) c)) :
    ∃ (z : C → OnePoint ℂ) (X : IdealTriangulation G p cusp ι → ι → ℂ),
      (∀ g c, z (g • c) = pslBoundary (ρG g) (z c)) ∧
      (∀ (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (z' : C → OnePoint ℂ),
        (∀ g c, z' (g • c) = pslBoundary (M * ρG g * M⁻¹) (z' c)) →
        ∀ (T : IdealTriangulation G p cusp ι) (h : ι) (v₁ v₂ v₃ v₄ : C),
          T.IsLiftedSquare v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some h →
            X T h = shearBendRatio (z' v₂) (z' v₄) (z' v₁) (z' v₃)) ∧
      (∀ T h, X T h ≠ 0) ∧
      (∃ (d : ℕ) (ρ : ∀ T : IdealTriangulation G p cusp ι,
          T.InnerChekhovFock ℂ κ →ₐ[ℂ] Module.End ℂ (Fin d → ℂ)),
        Nontrivial (Fin d → ℂ) ∧
        (∀ T : IdealTriangulation G p cusp ι,
          (∀ W : Submodule ℂ (Fin d → ℂ), (∀ a, ∀ v ∈ W, ρ T a v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
          (∀ (h : ι) (hh : T.IsInnerEdge h),
            ρ T (InnerChekhovFock.gen κ T h hh) ^ N = X T h • 1) ∧
          ρ T (e κ T.edgeFormInner 1) = 1 ∧
          ∀ (c : C) (K : ι → ℤ), (∀ (a b : C) (i : ι), T.label s(a, b) = some i →
              K i = (if ∃ g : G, g • c = a then 1 else 0) +
                (if ∃ g : G, g • c = b then 1 else 0)) →
            ρ T (e κ T.edgeFormInner fun j => K j.1) = 1) ∧
        ∀ (T T' : IdealTriangulation G p cusp ι) a,
          TakesValue (K := T.InnerFractionAlgebra ℂ κ) (toFractionField κ T.edgeFormInner) (ρ T)
            (Θ T T' (toFractionField κ T'.edgeFormInner a)) (ρ T' a)) ∧
      ∀ (V : Type v) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
        (ρ : ∀ T : IdealTriangulation G p cusp ι,
          T.InnerChekhovFock ℂ κ →ₐ[ℂ] Module.End ℂ V),
        (∀ T : IdealTriangulation G p cusp ι,
          (∀ W : Submodule ℂ V, (∀ a, ∀ u ∈ W, ρ T a u ∈ W) → W = ⊥ ∨ W = ⊤) ∧
          (∀ (h : ι) (hh : T.IsInnerEdge h),
            ρ T (InnerChekhovFock.gen κ T h hh) ^ N = X T h • 1) ∧
          ρ T (e κ T.edgeFormInner 1) = 1 ∧
          ∀ (c : C) (K : ι → ℤ), (∀ (a b : C) (i : ι), T.label s(a, b) = some i →
              K i = (if ∃ g : G, g • c = a then 1 else 0) +
                (if ∃ g : G, g • c = b then 1 else 0)) →
            ρ T (e κ T.edgeFormInner fun j => K j.1) = 1) →
        (∀ (T T' : IdealTriangulation G p cusp ι) a,
          TakesValue (K := T.InnerFractionAlgebra ℂ κ) (toFractionField κ T.edgeFormInner) (ρ T)
            (Θ T T' (toFractionField κ T'.edgeFormInner a)) (ρ T' a)) →
        Module.finrank ℂ V = N ^ (3 * g₀ + p₀ - 3) ∧
        (∃ L : V ≃ₗ[ℂ] V, ∀ (T : IdealTriangulation G p cusp ι) (i : ι) (hi : T.IsInnerEdge i)
          (hi' : (φ • T).IsInnerEdge i),
          ρ (φ • T) (InnerChekhovFock.gen κ (φ • T) i hi') =
            L.conjAlgEquiv ℂ (ρ T (InnerChekhovFock.gen κ T i hi))) ∧
        ∀ (V' : Type w) [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V'] [Nontrivial V']
          (ρ' : ∀ T : IdealTriangulation G p cusp ι,
            T.InnerChekhovFock ℂ κ →ₐ[ℂ] Module.End ℂ V'),
          (∀ T : IdealTriangulation G p cusp ι,
            (∀ W : Submodule ℂ V', (∀ a, ∀ u ∈ W, ρ' T a u ∈ W) → W = ⊥ ∨ W = ⊤) ∧
            (∀ (h : ι) (hh : T.IsInnerEdge h),
              ρ' T (InnerChekhovFock.gen κ T h hh) ^ N = X T h • 1) ∧
            ρ' T (e κ T.edgeFormInner 1) = 1 ∧
            ∀ (c : C) (K : ι → ℤ), (∀ (a b : C) (i : ι), T.label s(a, b) = some i →
                K i = (if ∃ g : G, g • c = a then 1 else 0) +
                  (if ∃ g : G, g • c = b then 1 else 0)) →
              ρ' T (e κ T.edgeFormInner fun j => K j.1) = 1) →
          (∀ (T T' : IdealTriangulation G p cusp ι) a,
            TakesValue (K := T.InnerFractionAlgebra ℂ κ) (toFractionField κ T.edgeFormInner)
              (ρ' T) (Θ T T' (toFractionField κ T'.edgeFormInner a)) (ρ' T' a)) →
          ∃ A : V ≃ₗ[ℂ] V', (∀ T a, ρ' T a = A.conjAlgEquiv ℂ (ρ T a)) ∧
            ∀ (L : V ≃ₗ[ℂ] V) (L' : V' ≃ₗ[ℂ] V'),
              (∀ (T : IdealTriangulation G p cusp ι) (i : ι) (hi : T.IsInnerEdge i)
                (hi' : (φ • T).IsInnerEdge i),
                ρ (φ • T) (InnerChekhovFock.gen κ (φ • T) i hi') =
                  L.conjAlgEquiv ℂ (ρ T (InnerChekhovFock.gen κ T i hi))) →
              (∀ (T : IdealTriangulation G p cusp ι) (i : ι) (hi : T.IsInnerEdge i)
                (hi' : (φ • T).IsInnerEdge i),
                ρ' (φ • T) (InnerChekhovFock.gen κ (φ • T) i hi') =
                  L'.conjAlgEquiv ℂ (ρ' T (InnerChekhovFock.gen κ T i hi))) →
              ∃ c : ℂ, c ≠ 0 ∧ ∀ x, L' x = c • A (L (A.symm x)) := by
  have hκN : (κ : ℂ) ^ N = 1 := hκ.pow_eq_one
  have hκ2 : IsPrimitiveRoot ((κ : ℂ) ^ 2) N :=
    hκ.pow_of_coprime 2 ((Nat.prime_two.coprime_iff_not_dvd).2 hN.not_two_dvd_nat)
  obtain ⟨-, hpar, z, X, hze, hzi, huniq, ⟨α, A₀, -, -, hA₀⟩, hX, hX0, hprod⟩ :=
    exists_parameters_of_fibreHolonomy (φ := (φ : Equiv.Perm C)) T₀ hS hr e₀ hρG hΦ hφ
  refine ⟨z, X, hze, fun M z' hz' T h v₁ v₂ v₃ v₄ hq hl => ?_, hX0, ?_, ?_⟩
  · have h1 := huniq (fun c => pslBoundary M⁻¹ (z' c)) fun g c => by
      rw [hz', ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← map_mul, ← map_mul, mul_assoc M,
        inv_mul_cancel_left]
    have h2 : ∀ c, z' c = pslBoundary M (z c) := fun c => by
      rw [← h1, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        Equiv.Perm.one_apply]
    rw [hX T h _ _ _ _ hq hl, h2, h2, h2, h2, shearBendRatio_pslBoundary]
  · obtain ⟨d, ρ, hnt, -, hρ, hcomp⟩ :=
      exists_core_of_cuspMap hΘ hS hgp hκ2 hκN hN hze hzi hpar hX T₀ (hprod T₀)
    exact ⟨d, ρ, hnt, hρ, hcomp⟩
  intro V _ _ _ _ ρ hρ hcomp
  refine ⟨finrank_eq_of_irreducible T₀ hS hgp hκ2 hκN hN (ρ T₀) (hρ T₀).1, ?_, ?_⟩
  · obtain ⟨L, hL⟩ := exists_symm_intertwiner hΘ hS hκ2 hκN hN hX φ hA₀ hcomp
      (fun T => (hρ T).1) (fun T => (hρ T).2.1) (fun T => (hρ T).2.2.1) (fun T => (hρ T).2.2.2) T₀
    refine ⟨L, fun T i hi hi' => ?_⟩
    rw [← symmAlgEquiv_gen φ T i hi hi']
    exact hL T _
  intro V' _ _ _ _ ρ' hρ' hcomp'
  obtain ⟨A, hA⟩ := exists_core_linearEquiv hS hκ2 hκN hN hcomp hcomp' (X T₀) T₀ (hρ T₀).1
    (hρ' T₀).1 (hρ T₀).2.1 (hρ' T₀).2.1 (hρ T₀).2.2.1 (hρ' T₀).2.2.1 (hρ T₀).2.2.2
    (hρ' T₀).2.2.2
  exact ⟨A, hA, fun L L' hL hL' =>
    exists_conj_of_intertwiners φ T₀ (hρ T₀).1 A hA L L' (hL T₀) (hL' T₀)⟩

end IdealTriangulation

end FareySet
