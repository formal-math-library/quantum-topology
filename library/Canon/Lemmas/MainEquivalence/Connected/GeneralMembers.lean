/-
The general members of a versal family of torsors have no infinitesimal automorphisms.
-/
import Canon.Lemmas.MainEquivalence.Connected.LiftClass
import Canon.Lemmas.MainEquivalence.Connected.RegularGenerators
import Canon.Lemmas.MainEquivalence.Connected.TorsorDerivation
import Canon.Lemmas.MainEquivalence.Connected.VersalClasses
import Canon.Lemmas.MainEquivalence.Connected.VeryGood
import Canon.Lemmas.MainEquivalence.Frame.IsotropicPoints
import Canon.Lemmas.RingTheory.RegularLocal.UniqueFactorization

/-!
# Members of a versal family of torsors

The classes of derivations of the field of a member of a versal family over a smooth base have
codimension at most the height of the member in the first cohomology of its adjoint bundle: they
contain the classes of all derivations of the parameters that kill the ideal of the member. So, for
a semisimple group and a curve of genus at least two, a member with infinitesimal automorphisms has
a height larger than their number.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.IsVersalFamily.finrank_le`
* `ClassicalLanglands.BunG.TwoChartTorsor.IsVersalFamily.H0_eq_bot`
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [Algebra k R] [Field K] [Algebra k K] {f : R →ₐ[k] K} {T₀ : TwoChartTorsor H C R}
  {T : TwoChartTorsor H C K} [Field F] [Algebra K F] [Algebra k F] [IsScalarTower k K F]
  {ψ : K ⊗[k] C.A →ₐ[K] F} [IsAlgClosed k] [IsAlgClosed K] [IsCurveField K F]
  [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)]

/-- Every class of the first cohomology of an associated bundle comes from the overlap. -/
theorem exists_poleClass_toFibre_eq (hψ : TwoChartCurve.IsFunctionField ψ) {n : ℕ}
    {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) (z : H1 (T.lattice ψ c)) :
    ∃ u, poleClass (T.lattice ψ c) (ψ (C.coord K)) (T.toFibre ψ c u) = z := by
  obtain ⟨v, hv, rfl⟩ := exists_poleClass_eq (T.isLatticeFamily_lattice hψ hc) hψ.transcendental z
  obtain ⟨u, rfl⟩ := (T.mem_range_toFibre_iff hψ hc v).2 hv
  exact ⟨u, rfl⟩

variable [CharZero k] [Algebra.FiniteType k H] {d : ℕ} {e : Basis (Fin d) k (adjointComodule k H)}
  [Algebra.Smooth k R]

/-- **The classes of derivations have small codimension** in a versal family: at most the height of
the member. -/
theorem IsVersalFamily.finrank_le (hT₀ : T₀.IsVersalFamily) (h : Hom f T₀ T)
    (hψ : TwoChartCurve.IsFunctionField ψ) :
    (finrank K (H1 (T.lattice ψ (adjointCoeff e)) ⧸
      derivationClasses (T.lattice ψ (adjointCoeff e))) : ℕ∞) ≤ (RingHom.ker f).height := by
  have := RingHom.ker_isPrime f
  have := Algebra.Smooth.isRegularRing k R
  have hc := (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  have := (T.isLatticeFamily_lattice hψ hc).isFiniteFamily.2
  obtain ⟨n, t, hn, ht, hgen⟩ := IsRegularRing.exists_generators (RingHom.ker f)
  let κ (u : T.P.rows (adjointCoeff e)) := AffineTorsor.rowsEquivVertical e T.P u
  let cl (u : T.P.rows (adjointCoeff e)) :=
    poleClass (T.lattice ψ (adjointCoeff e)) (ψ (C.coord K)) (T.toFibre ψ _ u)
  -- the classes of derivations of the parameters with the values at the generators
  let G : Submodule K (H1 (T.lattice ψ (adjointCoeff e)) × (Fin n → K)) :=
    { carrier := {p | ∃ u δ, IsLiftDifference h δ (κ u) ∧ p = (cl u, fun i ↦ δ (t i))}
      add_mem' := by
        rintro _ _ ⟨u, δ, hδ, rfl⟩ ⟨u', δ', hδ', rfl⟩
        refine ⟨u + u', δ + δ', ?_, ?_⟩
        · simp only [κ, map_add]
          exact hδ.add hδ'
        · simp only [cl, map_add]
          rfl
      zero_mem' := ⟨0, 0, by simpa [κ] using IsLiftDifference.zero h, by simp [cl]; rfl⟩
      smul_mem' := by
        rintro c _ ⟨u, δ, hδ, rfl⟩
        refine ⟨(c ⊗ₜ[k] (1 : C.A)) • u, c • δ, ?_, Prod.ext ?_ rfl⟩
        · simp only [κ, map_smul]
          exact hδ.smul c
        · have h₁ : cl ((c ⊗ₜ[k] (1 : C.A)) • u) = c • cl u := by
            simp only [cl]
            rw [← map_smul, toFibre_smul, ← algebraMap_smul F c, ← ψ.commutes]
            rfl
          exact h₁.symm }
  rw [← hn]
  refine Nat.cast_le.2 (Submodule.finrank_quotient_le_of_prod G (fun z ↦ ?_) fun z hz ↦ ?_)
  · obtain ⟨u, rfl⟩ := exists_poleClass_toFibre_eq hψ hc z
    obtain ⟨δ, hδ⟩ := hT₀.exists_isLiftDifference h (κ u)
    exact ⟨_, u, δ, hδ, rfl⟩
  · obtain ⟨u, δ, hδ, hz⟩ := hz
    obtain ⟨rfl, hδt⟩ := Prod.mk.inj hz
    obtain ⟨D, hD⟩ := f.exists_derivation_extend δ hδ.leibniz fun a ha ↦ by
      obtain ⟨s, hs, hsa⟩ := hgen a ha
      have h0 (b) (hb : b ∈ Ideal.span (Set.range t)) : f b = 0 ∧ δ b = 0 := by
        induction hb using Submodule.span_induction with
        | mem x hx => obtain ⟨j, rfl⟩ := hx; exact ⟨ht j, (congrFun hδt j).symm⟩
        | zero => exact ⟨map_zero _, map_zero _⟩
        | add x y _ _ hx hy => simp only [map_add, hx, hy, add_zero, and_self]
        | smul b x _ hx => simp only [smul_eq_mul, map_mul, hδ.leibniz, hx, mul_zero, zero_mul,
            add_zero, and_self]
      have h1 := (h0 _ hsa).2
      rw [hδ.leibniz, ha, zero_mul, add_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_left hs
    exact IsLiftDifference.poleClass_mem hψ (hδ.extend D hD)

/-- **Members of small height have no infinitesimal automorphisms**, in a versal family of torsors
under a semisimple group on a curve of genus at least two. -/
theorem IsVersalFamily.H0_eq_bot [LieAlgebra.IsKilling k (PointDerivation k H)]
    (hT₀ : T₀.IsVersalFamily) (h : Hom f T₀ T) (hψ : TwoChartCurve.IsFunctionField ψ)
    (hdet : (Matrix.of (FDComod.coeff (adjointComodule k H) e)).det = 1) (hg : 2 ≤ genus K F)
    (hf : (RingHom.ker f).height ≤ finrank K (H0 (T.lattice ψ (adjointCoeff e)))) :
    H0 (T.lattice ψ (adjointCoeff e)) = ⊥ :=
  TwoChartTorsor.H0_eq_bot hψ hdet hg (Nat.cast_le.1 ((hT₀.finrank_le h hψ).trans hf))

end ClassicalLanglands.BunG.TwoChartTorsor
