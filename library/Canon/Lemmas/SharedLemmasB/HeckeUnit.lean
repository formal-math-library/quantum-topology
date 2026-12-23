import Canon.Lemmas.BMW.HeckeQuotient
import Canon.Lemmas.Coxeter.HeckeBraid
import Canon.Lemmas.Coxeter.SymmetricGroup
import Canon.Lemmas.Hecke.Rank
import Canon.RepresentationTheory.Hecke.IwahoriStandardBasis

/-!
# The generators of the Hecke algebra of type `A` as units

The Hecke algebra of a Coxeter system over `ℤ[v, v⁻¹]` has the units `CoxeterSystem.heckeUnit`, with
`h² = (v⁻¹ - v) h + 1`.  The quotient of the Birman–Murakami–Wenzl algebra has the units
`BMWAlgebraB.heckeUnit`, with `T² = z T - 1`.  Over a ring with a square root `c` of `-1` and
`z = c (v⁻¹ - v)` the two algebras are isomorphic, and `T = c h`.

## Main result

* `SharedLemmasB.exists_algEquiv_heckeUnit`
-/

open LaurentPolynomial TensorProduct CoxeterSystem

namespace SharedLemmasB

/-- The Hecke algebra of a Coxeter system has a basis indexed by the group. -/
theorem nonempty_basis_heckeAlgebra {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : Nonempty (Module.Basis W ℤ[T;T⁻¹] cs.heckeAlgebra) := by
  let p : M.HeckeParameters ℤ[T;T⁻¹] := ⟨fun _ ↦ T (-1) - T 1, fun _ ↦ 1, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩
  have h : cs.heckeAlgebra = cs.iwahoriHeckeAlgebra p := by
    rw [heckeAlgebra, iwahoriHeckeAlgebra,
      funext fun i => HeckeBraid.heckeOperator_eq_iwahoriHeckeOperator cs i]
  rw [h]
  exact ⟨cs.standardBasis p⟩

/-- A homomorphism of `R`-algebras to `R ⊗ A` is surjective if its range contains the generators of
`A`. -/
theorem surjective_of_forall_mem_range {L R A X : Type*} [CommRing L] [CommRing R] [Algebra L R]
    [Semiring A] [Algebra L A] [Semiring X] [Algebra R X] {s : Set A}
    (hs : Algebra.adjoin L s = ⊤) (φ : X →ₐ[R] R ⊗[L] A)
    (h : ∀ a ∈ s, (1 : R) ⊗ₜ[L] a ∈ φ.range) : Function.Surjective φ := by
  have key (a : A) : (1 : R) ⊗ₜ[L] a ∈ φ.range :=
    Algebra.adjoin_le (S := (φ.range.restrictScalars L).comap Algebra.TensorProduct.includeRight) h
      (hs ▸ Algebra.mem_top)
  refine fun x => φ.mem_range.1 (TensorProduct.induction_on x (zero_mem _) (fun r a => ?_)
    fun _ _ => add_mem)
  simpa [smul_tmul'] using φ.range.smul_mem (key a) r

/-- Over a ring with a square root `c` of `-1` the Hecke algebra with `T² = z T - 1`, where
`z = c (v⁻¹ - v)`, is the Hecke algebra of the symmetric group, and its generators are the products
of `c` with the standard generators. -/
theorem exists_algEquiv_heckeUnit {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R] (m : ℕ) {c : R}
    (hc : c * c = -1) (z : Rˣ) (hz : (z : R) = c * algebraMap ℤ[T;T⁻¹] R (T (-1) - T 1)) :
    let cs := Equiv.Perm.coxeterSystem m
    ∃ e : HeckeAlgebraB R (z : R) (-1) (m + 1) ≃ₐ[R] R ⊗[ℤ[T;T⁻¹]] cs.heckeAlgebra, ∀ i : Fin m,
      e (BMWAlgebraB.heckeUnit (n := m + 1) z i).1 = c ⊗ₜ (cs.heckeUnit i).1 := by
  intro cs
  let g (i : Fin m) : R ⊗[ℤ[T;T⁻¹]] cs.heckeAlgebra := c ⊗ₜ (cs.heckeUnit i).1
  have h₃ (i j : Fin m) (h : j.val = i.val + 1) : CoxeterMatrix.A m i j = 3 :=
    (if_neg fun e => by rw [e] at h; omega).trans (if_pos (Or.inr h.symm))
  have h₂ (i j : Fin m) (h : i.val + 2 ≤ j.val) : CoxeterMatrix.A m i j = 2 :=
    (if_neg fun e => by rw [e] at h; omega).trans (if_neg (by omega))
  have hq (i : Fin m) : g i * g i = (z : R) • g i + algebraMap R _ (-1) := by
    have hzc : (z : R) * c = -algebraMap ℤ[T;T⁻¹] R (T (-1) - T 1) := by
      rw [hz]
      linear_combination algebraMap ℤ[T;T⁻¹] R (T (-1) - T 1) * hc
    rw [Algebra.TensorProduct.tmul_mul_tmul, hc, cs.heckeUnit_mul_self, tmul_add,
      ← Algebra.smul_def, tmul_smul, smul_tmul', smul_tmul', smul_eq_mul, hzc, Algebra.smul_def,
      mul_neg_one]
    exact add_comm _ _
  have hb (i j : Fin m) (h : j.val = i.val + 1) : g i * g j * g i = g j * g i * g j := by
    have h' : cs.heckeUnit i * cs.heckeUnit j * cs.heckeUnit i =
        cs.heckeUnit j * cs.heckeUnit i * cs.heckeUnit j := by
      simpa [braidWord, h₃ i j h, ((CoxeterMatrix.A m).symmetric j i).trans (h₃ i j h),
        alternatingWord, mul_assoc] using cs.braidRelationsHold_heckeUnit j i
    simp only [g, Algebra.TensorProduct.tmul_mul_tmul, ← Units.val_mul, h']
  have hg (i j : Fin m) (h : i.val + 2 ≤ j.val) : g i * g j = g j * g i := by
    have h' : cs.heckeUnit i * cs.heckeUnit j = cs.heckeUnit j * cs.heckeUnit i := by
      simpa [braidWord, h₂ i j h, ((CoxeterMatrix.A m).symmetric j i).trans (h₂ i j h),
        alternatingWord] using cs.braidRelationsHold_heckeUnit i j
    simp only [g, Algebra.TensorProduct.tmul_mul_tmul, ← Units.val_mul, h']
  let φ : HeckeAlgebraB R (z : R) (-1) (m + 1) →ₐ[R] R ⊗[ℤ[T;T⁻¹]] cs.heckeAlgebra :=
    HeckeAlgebraB.lift _ _ g hq hb hg
  have hφ (i : Fin m) : φ (HeckeAlgebraB.T (n := m + 1) _ _ i) = g i :=
    HeckeAlgebraB.lift_T (n := m + 1) _ _ g hq hb hg i
  have hsurj : Function.Surjective φ := by
    have hs : Algebra.adjoin ℤ[T;T⁻¹] (((↑) : cs.heckeAlgebra → Module.End ℤ[T;T⁻¹] _) ⁻¹'
        Set.range cs.heckeOperator) = ⊤ := Algebra.adjoin_adjoin_coe_preimage
    refine surjective_of_forall_mem_range hs φ fun x ⟨i, hi⟩ => ?_
    obtain rfl : (cs.heckeUnit i).1 = x := Subtype.ext hi
    refine ⟨-c • HeckeAlgebraB.T (n := m + 1) _ _ i,
      (map_smul φ _ _).trans ((congrArg _ (hφ i)).trans ?_)⟩
    rw [smul_tmul', smul_eq_mul, neg_mul, hc, neg_neg]
  have hinj : Function.Injective φ := by
    cases subsingleton_or_nontrivial R
    · have := Module.subsingleton R (HeckeAlgebraB R (z : R) (-1) (m + 1))
      exact Function.injective_of_subsingleton φ
    · have := HeckeAlgebraB.free R (z : R) (-1) (m + 1)
      have := HeckeAlgebraB.finite R (z : R) (-1) (m + 1)
      obtain ⟨b⟩ := nonempty_basis_heckeAlgebra cs
      have := Module.Free.of_basis (b.baseChange R)
      have := Module.Finite.of_basis (b.baseChange R)
      let e : R ⊗[ℤ[T;T⁻¹]] cs.heckeAlgebra ≃ₗ[R] HeckeAlgebraB R (z : R) (-1) (m + 1) :=
        .ofFinrankEq _ _ (by
          rw [HeckeAlgebraB.finrank_eq_factorial, Module.finrank_eq_card_basis (b.baseChange R),
            Fintype.card_perm, Fintype.card_fin])
      exact fun x y h => OrzechProperty.injective_of_surjective_endomorphism
        (e.toLinearMap ∘ₗ φ.toLinearMap) (e.surjective.comp hsurj) (congrArg e h)
  exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩, hφ⟩

end SharedLemmasB
