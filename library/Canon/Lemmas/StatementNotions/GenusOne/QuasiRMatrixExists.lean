/-
The quasi-R-matrix of a reductive group with one leg in the quantum group at a root of unity exists.
-/
import Canon.Lemmas.QuantumGroup.QuasiRFamily.HalfAct
import Canon.Lemmas.QuantumGroup.QuasiRFamily.HalfExpansion
import Canon.Lemmas.QuantumGroup.QuasiRFamily.HalfTensor
import Canon.Lemmas.StatementNotions.GenusOne.HalfQuasiRMatrix
import Canon.Lemmas.StatementNotions.GenusOne.RootMonomialBases

/-!
# The quasi-R-matrix with one leg in the De Concini–Kac form exists

The monomials in the root vectors are dual bases whose sums are the specialisations of the
components of the quasi-R-matrix, and therefore have its laws.

* `exists_isQuasi_components`: there are dual bases with the laws of the quasi-R-matrix, and the
  components of their sums depend on the Cartan datum alone;
* `exists_isQuasi`: there are dual bases with the laws of the quasi-R-matrix.
-/

open CategoryTheory MonoidalCategory TensorProduct
open QuantumGroup ChainFactorization ClassicalCharacterVariety
open ShortProofs.CharacterVariety.Model FurtherTheory.CharacterVariety

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The specialisations of the components of the quasi-R-matrix have **its laws**. -/
theorem HalfRMatrix.isQuasi_of_isHalf [DecidableEq I] {P : HalfRMatrix G q}
    (hq : Uq.IsGoodValue G.cartan q) (hl : Uq.IsLowerHalf P.lowerPart)
    (hu : Uq.IsUpperHalf P.upperPart) : P.IsQuasi where
  lower_zero := hl.zero G.isFiniteType hq
  upper_zero := hu.zero G.isFiniteType hq
  lower_E := hl.E G.isFiniteType hq
  lower_F := hl.F G.isFiniteType hq
  upper_E := hu.E G.isFiniteType hq
  upper_F := hu.F G.isFiniteType hq
  lower_tensor V W m := by
    have h := hl.tensor G.isFiniteType (rootRep V.obj) (rootRep W.obj) hq m
    rw [← rootRep_tensorObj, map_sum] at h
    exact h
  upper_tensor V W m := by
    have h := hu.tensor G.isFiniteType (rootRep V.obj) (rootRep W.obj) hq m
    rw [← rootRep_tensorObj, map_sum] at h
    exact h
  lower_comul hΔ m := hl.comul G.isFiniteType hq hΔ.map_E m
  upper_comul hΔ m := hu.comul G.isFiniteType hq hΔ.map_F m
  lower_act V π h s := hl.act G.isFiniteType isQuasiRMatrix_quasiFamily (rootRep V.obj) π
    (fun i => (h i).trans (congrArg V.obj.ρ (RestrictedUq.ofRootLattice_E ..).symm)) s
  upper_act V π h s := hu.act G.isFiniteType isQuasiRMatrix_quasiFamily (rootRep V.obj) π
    (fun i => (h i).trans (congrArg V.obj.ρ (RestrictedUq.ofRootLattice_F ..).symm)) s

section Bases

variable [DecidableEq I] {w : List I} (hw : G.cartan.IsLongestWord w)
include hw

/-- The monomials of the degree of a multiset. -/
theorem toMultiset_monomialDegree_eq_iff {s : Multiset I} {n : Fin w.length → ℕ} :
    (monomialDegree G w n).toMultiset = s ↔
      n ∈ Uq.pbwFiber G.cartan w (Uq.multisetRoot G.cartan s) := by
  have h := Set.ext_iff.1 (setOf_monomialDegree_eq (G := G) hw.1 (Multiset.toFinsupp s)) n
  have hs : (Multiset.toFinsupp s).mapRange ((↑) : ℕ → ℤ) Nat.cast_zero =
      Uq.multisetRoot G.cartan s := by
    ext i
    simp [Uq.multisetRoot_apply]
  rw [hs] at h
  rw [Uq.mem_pbwFiber hw.1, ← Multiset.toFinsupp_eq_iff.trans eq_comm, eq_comm]
  exact h

/-- A sum over the monomials of the degree of a multiset. -/
theorem finsum_monomialDegree {M : Type*} [AddCommMonoid M] (f : (Fin w.length → ℕ) → M)
    (s : Multiset I) : ∑ᶠ n : {n // (monomialDegree G w n).toMultiset = s}, f n =
      ∑ n ∈ Uq.pbwFiber G.cartan w (Uq.multisetRoot G.cartan s), f n := by
  rw [finsum_subtype_eq_finsum_cond]
  exact finsum_cond_eq_sum_of_cond_iff f fun _ => toMultiset_monomialDegree_eq_iff hw

end Bases

/-- **There are dual bases with the laws of the quasi-R-matrix**, and the components of their sums
depend on the Cartan datum alone. -/
theorem exists_isQuasi_components (q : ℂˣ) : ∃ Θ Θ' : ∀ C : CartanDatum I, Multiset I →
      RestrictedUq (RootDatum.rootLattice C) ℂ q ⊗[ℂ] Uq.deConciniKacSpecialization ℂ C q,
    ∀ {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ),
      G.IsFrobeniusOrder q → ∃ P : HalfRMatrix G q, P.IsQuasi ∧
        (∀ s, P.lowerPart s = Algebra.TensorProduct.map (AlgHom.id ℂ _)
          (Uq.latticeSpecialization.ofRootLattice G.weightDatum) (Θ G.cartan s)) ∧
        ∀ s, P.upperPart s = Algebra.TensorProduct.map (AlgHom.id ℂ _)
          (Uq.latticeSpecialization.ofRootLattice G.weightDatum) (Θ' G.cartan s) := by
  classical
  have h (C : CartanDatum I) (hC : C.IsFiniteType ∧ Uq.IsGoodValue C q) :
      ∃ (w : List I) (hw : C.IsLongestWord w) (c : (Fin w.length → ℕ) → ℂˣ),
        ∀ {Λ : Type} [AddCommGroup Λ] (R : LatticeDatum C Λ),
          Uq.IsLowerHalf (fun s => ∑ n ∈ Uq.pbwFiber C w (Uq.multisetRoot C s),
            ((c n : ℂ) • RestrictedUq.dividedF hC.1 hw q n) ⊗ₜ[ℂ]
              Uq.latticeSpecialization.ofRootLattice R (Uq.specE C q w n)) ∧
          Uq.IsUpperHalf (fun s => ∑ n ∈ Uq.pbwFiber C w (Uq.multisetRoot C s),
            ((c n : ℂ) • RestrictedUq.dividedE hC.1 hw q n) ⊗ₜ[ℂ]
              Uq.latticeSpecialization.ofRootLattice R (Uq.specF C q w n)) := by
    obtain ⟨w, hw⟩ := hC.1.exists_isLongestWord
    exact ⟨w, hw, Uq.exists_isLowerHalf_isUpperHalf hC.1 hC.2 hw⟩
  choose w hw c hc using h
  refine ⟨fun C s => if h : C.IsFiniteType ∧ Uq.IsGoodValue C q then
      ∑ n ∈ Uq.pbwFiber C (w C h) (Uq.multisetRoot C s),
        ((c C h n : ℂ) • RestrictedUq.dividedF h.1 (hw C h) q n) ⊗ₜ[ℂ] Uq.specE C q (w C h) n
      else 0, fun C s => if h : C.IsFiniteType ∧ Uq.IsGoodValue C q then
      ∑ n ∈ Uq.pbwFiber C (w C h) (Uq.multisetRoot C s),
        ((c C h n : ℂ) • RestrictedUq.dividedE h.1 (hw C h) q n) ⊗ₜ[ℂ] Uq.specF C q (w C h) n
      else 0, fun {Λ} _ _ _ G hq => ?_⟩
  have h : G.cartan.IsFiniteType ∧ Uq.IsGoodValue G.cartan q := ⟨G.isFiniteType,
    Uq.isGoodValue_of_isPrimitiveRoot G.isFiniteType hq.one_lt hq.odd hq.coprime
      (IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q))⟩
  let P := monomialBases hq (hw G.cartan h) (c G.cartan h)
  have hl : P.lowerPart = _ := funext fun s => finsum_monomialDegree (hw G.cartan h)
    (fun n => P.lower n ⊗ₜ[ℂ] P.e n) s
  have hu : P.upperPart = _ := funext fun s => finsum_monomialDegree (hw G.cartan h)
    (fun n => P.raise n ⊗ₜ[ℂ] P.f n) s
  refine ⟨P, HalfRMatrix.isQuasi_of_isHalf h.2 ?_ ?_, fun s => ?_, fun s => ?_⟩
  · rw [hl]
    exact (hc G.cartan h G.weightDatum).1
  · rw [hu]
    exact (hc G.cartan h G.weightDatum).2
  · rw [hl]
    simp only [dif_pos h, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    rfl
  · rw [hu]
    simp only [dif_pos h, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    rfl

/-- **There are dual bases with the laws of the quasi-R-matrix.** -/
theorem exists_isQuasi (hq : G.IsFrobeniusOrder q) : ∃ P : HalfRMatrix G q, P.IsQuasi :=
  let ⟨_, _, h⟩ := exists_isQuasi_components q
  (h G hq).imp fun _ => And.left

end StatementNotions.GenusOne

end
