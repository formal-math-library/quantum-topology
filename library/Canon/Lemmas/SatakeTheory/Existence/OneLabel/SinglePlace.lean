import Canon.Lemmas.LanglandsSatake.Pinning.LowestWeight
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SelfDual

/-!
# Self-dual realisations by one representation

An affine group of finite type has a faithful matrix realisation by one self-dual representation.
For a realisation by one representation its determinant class does not kill the lowest weight.

## Main results

* `SatakeTheory.exists_isSelfDual_place`: such realisations exist.
* `SatakeTheory.cohomologyCupMap_ne_zero_of_place`: the determinant class.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra
  LanglandsStatement LanglandsStatement.MatrixRealisation
open scoped TensorProduct

namespace SatakeTheory

/-- **Self-dual realisations by one representation exist.** -/
theorem exists_isSelfDual_place {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] :
    ∃ (ρ : MatrixRealisation k H) (j : Fin ρ.count), IsSelfDual ρ ∧ ∀ i, i = j := by
  obtain ⟨n, c, hc, hadj⟩ := exists_comatrix_adjoin_eq_top k H
  let D : Fin n ⊕ Fin n → Fin n ⊕ Fin n → H :=
    Sum.elim (fun i => Sum.elim (c i) 0) fun i => Sum.elim 0 fun j => antipode k (c j i)
  let e : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv
  let C : Fin (n + n) → Fin (n + n) → H := fun i j => D (e.symm i) (e.symm j)
  have hD : (∀ i j, Coalgebra.comul (R := k) (D i j) = ∑ l, D i l ⊗ₜ[k] D l j) ∧
      ∀ i j, Coalgebra.counit (R := k) (D i j) = if i = j then 1 else 0 := by
    have hc' := hc.transpose_antipode
    refine ⟨?_, ?_⟩
    · rintro (i | i) (j | j)
      · simpa [D] using hc.1 i j
      · simp [D]
      · simp [D]
      · simpa [D] using hc'.1 i j
    · rintro (i | i) (j | j)
      · simpa [D] using hc.2 i j
      · simp [D]
      · simp [D]
      · simpa [D] using hc'.2 i j
  have hC : FDComod.IsComatrix (k := k) C :=
    ⟨fun i j => (hD.1 _ _).trans
        (e.symm.sum_comp fun l => D (e.symm i) l ⊗ₜ[k] D l (e.symm j)).symm,
      fun i j => (hD.2 _ _).trans (by simp)⟩
  refine ⟨⟨1, fun _ => n + n, fun _ => C, fun _ => hC, eq_top_iff.2 ?_⟩, (0 : Fin 1), fun j =>
    ⟨e.symm.trans ((Equiv.sumComm _ _).trans e), fun a b => ?_⟩, fun _ =>
      Subsingleton.elim (α := Fin 1) _ _⟩
  · rw [← hadj]
    refine Algebra.adjoin_mono ?_
    rintro _ ⟨p, rfl⟩
    refine Set.mem_iUnion.2 ⟨0, Set.mem_iUnion.2 ⟨e (.inl p.1),
      Set.mem_iUnion.2 ⟨e (.inl p.2), Or.inl ?_⟩⟩⟩
    simp [C, D]
  · obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rcases a with a | a <;> rcases b with b | b <;>
      simp [C, D, Hopf.antipode_antipode_of_comm]

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  SheafOfModules.hasExt

/-- **The determinant class of the only representation** does not kill the lowest weight. -/
theorem cohomologyCupMap_ne_zero_of_place {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
    (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
    [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
    [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
    {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
      (d n)} (hγ : ∀ n, IsFundamentalClass (γ n)) {j : Fin ρ.count} (hj : ∀ i, i = j)
    (μ y : X →+ ℤ) (A : ρ.SatakeCategory P) (hμ : P.IsDominant μ) (hy : P.IsDominant (-y))
    (hyμ : P.grassmannianPoint y ∈ P.arcOrbit μ) (hne : ∃ β ∈ P.simpleRoots, y β < 0)
    (hA : ρ.IsIntersectionCohomologySystem P μ A) :
    ∃ x ∈ ρ.closureWeightPart P γ A y,
      ((ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass j γ)).app A).hom x ≠ 0 := by
  obtain ⟨i, hi⟩ := LanglandsSatake.exists_place_cohomologyCupMap_ne_zero hG P ρ hγ μ y A hμ hy hyμ
    hne hA
  exact hj i ▸ hi

end SatakeTheory

end
