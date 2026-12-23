/-
The grading element of a deep torsor on a curve.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.SectionCount
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.AdjointRoots
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.AdjointTrace
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.Grading
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.TorsorForms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.WeightsExact

/-!
# The grading element of a deep torsor

Let a high twist of the bundle of a faithful representation of determinant one of a reductive group
have first cohomology, for a torsor on a curve.  Then the torsor has an infinitesimal automorphism
with integral roots: not negative on the infinitesimal automorphisms, not positive on the first
cohomology of the adjoint bundle, and on the representation small compared with its trace on the
cohomology.

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.exists_atiyah_grading`
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra Module SatakeTheory.CoarseFunctor.Point TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor.Lambda

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {n r : ℕ}
  {c : Fin n → Fin n → H}

/-- The adjoint matrix is the matrix of coefficients of the adjoint comodule. -/
theorem coeff_adjointComodule_eq (b : Basis (Fin r) k (PointDerivation k H)) {d : Fin r → Fin r → H}
    (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) :
    FDComod.coeff (adjointComodule k H) b = d := by
  have key {M : Type u} [AddCommGroup M] [Module k M] (b : Basis (Fin r) k M) {x y : Fin r → H}
      (h : ∑ i, b i ⊗ₜ[k] x i = ∑ i, b i ⊗ₜ y i) : x = y := funext fun i ↦ by
    simpa [Finsupp.single_apply] using
      congrArg ((TensorProduct.lid k H).toLinearMap ∘ₗ (b.coord i).rTensor H) h
  exact funext₂ fun i j ↦ congrFun (key b ((adjointCoact_basis b j).symm.trans (hd j))) i

/-- **Deep torsors have a grading element**, an infinitesimal automorphism `h` with integral roots
`l` on the rows of the faithful comatrix `c`, `l₀` on the infinitesimal automorphisms and `l₁` on
the first cohomology of the adjoint bundle.  The constant `c₀` does not depend on `A`. -/
theorem exists_atiyah_grading [IsAlgClosed k] [CharZero k] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) (C : TwoChartCurve k)
    (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    (hdet : (Matrix.of c).det = 1) (b : Basis (Fin r) k (PointDerivation k H))
    {d : Fin r → Fin r → H} (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    (hdetd : (Matrix.of d).det = 1) :
    ∃ c₀ : ℕ, ∀ A : ℕ, ∃ m : ℤ, ∀ T : TwoChartTorsor H C k,
      ¬ Function.Surjective (T.cech c (m - 1)) →
      ∃ (h : Atiyah T) (w τ ρ : ℤ) (l l₀ l₁ : List ℤ),
        (0 < w ∧ A * w ≤ τ ∧ |ρ| ≤ c₀ * τ) ∧
        ((∀ a ∈ l, |a| ≤ w) ∧ ∀ v, applyRoots (h.mapRows (c := c)).toAddMonoidHom l v = 0) ∧
        ((∀ a ∈ l₀, 0 ≤ a) ∧ ∀ x, applyRoots (lieHom (Atiyah T) h) l₀ x = 0) ∧
        ((∀ a ∈ l₁, a ≤ 0) ∧
          ∀ v, applyRoots (h.onH1 (fun i j ↦ antipode k (d j i)) 0).toAddMonoidHom l₁ v = 0) ∧
        (∀ m', h.eulerTrace c m' = τ) ∧ h.eulerTrace (fun i j ↦ antipode k (d j i)) 0 = 2 * ρ := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  have := C.isDomain (K := k)
  have h1 : ∃ (F : Type u) (_ : Field F) (_ : Algebra k F) (ψ : k ⊗[k] C.A →ₐ[k] F),
      TwoChartCurve.IsFunctionField ψ := ⟨_, _, _, _, C.isFunctionField_fractionRing⟩
  obtain ⟨F, _, _, ψ, hψ⟩ := h1
  have := hψ.isCurveField
  obtain rfl := coeff_adjointComodule_eq b hd
  have h1 := exists_invariantForms hc hμ htop
  obtain ⟨q, p, β, hβ, hL⟩ := h1
  have h1 := exists_grading.{u, u, u, 0} (k := k) (K := F) p n
  obtain ⟨c₀, h1⟩ := h1
  refine ⟨c₀, fun A ↦ ?_⟩
  have h1 := h1 A
  obtain ⟨M, h1⟩ := h1
  have hP := poleDivisor_spec (k := k) hψ.transcendental
  refine ⟨max M 0 + 1, fun T hT ↦ ?_⟩
  have := T.finiteDimensional_fibre ψ hc
  have h2 := exists_stabiliserForms T hψ hμ hc hβ
  obtain ⟨S, hS⟩ := h2
  have hS' l (v : Fin (p l) → T.Fibre ψ c) : S.form l v = (T.generic ψ).rowForm (hβ l) v := by
    rw [hS]
    rfl
  rw [add_sub_cancel_right, T.surjective_cech_iff hψ hc hP.1 hP.2.1] at hT
  have h1 := h1 S (T.isLatticeFamily_lattice hψ hc) (T.finrank_fibre ψ hc)
    (bundleDegree_lattice hψ hc hdet) (bundleDegree_restrict_stabiliser hψ hc hdetd htop hβ hL hS')
    (by rw [degree_zsmul]; nlinarith [le_max_left M 0, le_max_right M 0, hP.2.2]) hT
  obtain ⟨X, w, τ, hXS, hw, hA, ⟨l, hl, hlX⟩, ⟨l₀, hl₀, hX₀⟩, ⟨l₁, hl₁, hX₁⟩, hτ, hρ⟩ := h1
  have h2 := exists_atiyah_toFibre hψ hc htop hβ hL S hS X.2 hXS
  obtain ⟨h, -, hX⟩ := h2
  have h3 := exists_eulerTrace_adjointCoeff_eq b hψ hc htop hβ hL hS' hXS hX
  obtain ⟨X', hX', hh⟩ := h3
  have hρ := hρ X' hX'
  obtain ⟨ρ, hρ, hρτ⟩ := hρ
  have c1 := applyRoots_mapRows hψ hc hX hlX
  have c2 := applyRoots_lieHom hψ hc htop hX hX₀
  have c3 := applyRoots_onH1 hψ hc htop hX b hβ hL S hS' hX₁
  have c4 (m' : ℤ) : h.eulerTrace c m' = τ := by
    have h4 := eulerTrace_eq hψ hc hP.1 hP.2.1 (m := m')
      (X := ⟨X.1, endomorphisms_le_endomorphisms_twist _ X.2⟩) hX
    have h5 := hτ (m' • poleDivisor (ψ (C.coord k)))
    have h6 := h5 ⟨X.1, endomorphisms_le_endomorphisms_twist _ X.2⟩
    exact h4.trans (h6 (Eq.refl X.1))
  have c5 := hh.trans hρ
  exact ⟨h, w, τ, ρ, l, l₀, l₁, ⟨by omega, hA, hρτ⟩, ⟨hl, c1⟩, ⟨hl₀, c2⟩, ⟨hl₁, c3⟩, c4, c5⟩

end SatakeTheory.CoarseFunctor.Lambda
