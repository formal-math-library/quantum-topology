import Canon.Lemmas.MainEquivalence.Centre.PointCharacters
import Canon.Lemmas.MainEquivalence.Groups.PointMatrix
import Canon.MainEquivalence.GluingAutomorphism
import Canon.MainEquivalence.TypeA

/-!
# The centre of a group of type `A`

The points of the centre of a pinned group that is isomorphic to a special linear group, with the
diagonal matrices as torus, are the scalar matrices of determinant one.

## Main results

* `MainEquivalence.exists_centreScalar`: the scalars of the points of the centre.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  LanglandsStatement Matrix
open HopfAlgebra.SpecialLinearFunctions (entry pointMatrix det_pointMatrix)
open Multiplicative (ofAdd)
open SatakeTheory.MainEquivalence (pointCharacter pointCharacter_add exists_pointCharacter_eq)

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : Pinning k H Λ} {m : ℕ} {α : Fin m → Λ} (e : SpecialLinearFunctions k (m + 1) ≃ₐc[k] H)
  {χ : Fin (m + 1) → Λ} (he : ∀ i j, P.torus (e (entry k (m + 1) i j)) =
    diagonal (fun i => AddMonoidAlgebra.single (χ i) (1 : k)) i j)
  (hα : IsTypeA P α) (hχ : ∀ i : Fin m, χ i.castSucc - χ i.succ = α i)

include he hα hχ

/-- **The points of the centre** are the scalar matrices of determinant one. -/
theorem exists_centreScalar (hf : ∀ f : Fin (m + 1) → kˣ, ∏ i, f i = 1 →
      ∃! s : Multiplicative Λ →* kˣ, ∀ i, s (ofAdd (χ i)) = f i) :
    ∃ ζ : (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
        hopfGroup k (AddMonoidAlgebra k (Λ ⧸ AddSubgroup.closure P.simpleRoots))) → k,
      Function.Injective ζ ∧ (∀ c, c ^ (m + 1) = 1 ↔ c ∈ Set.range ζ) ∧
      ∀ z (R : Type u) [CommRing R] [Algebra k R],
        pointMatrix e (constantPoint (z ≫ algHomEquivSpec P.centreHom) R) =
          diagonal fun _ => algebraMap k R (ζ z) := by
  have hcl (i : Fin (m + 1)) : (χ i : Λ ⧸ AddSubgroup.closure P.simpleRoots) = χ 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [← ih, eq_comm, ← sub_eq_zero, ← QuotientAddGroup.mk_sub, hχ,
        QuotientAddGroup.eq_zero_iff]
      exact AddSubgroup.subset_closure (hα.range_eq ▸ ⟨i, rfl⟩)
  let χ₀ : Λ ⧸ AddSubgroup.closure P.simpleRoots := χ 0
  have hc (i j) : P.centreHom (e (entry k (m + 1) i j)) =
      diagonal (fun _ => AddMonoidAlgebra.single χ₀ (1 : k)) i j := by
    change AddMonoidAlgebra.mapDomainBialgHom k (QuotientAddGroup.mk' _) (P.torus _) = _
    rw [he]
    rcases eq_or_ne i j with rfl | hij
    · rw [diagonal_apply_eq, diagonal_apply_eq]
      exact AddMonoidAlgebra.mapDomain_single.trans (congrArg (AddMonoidAlgebra.single · 1) (hcl i))
    · rw [diagonal_apply_ne _ hij, diagonal_apply_ne _ hij, map_zero]
  have hM (z) (R : Type u) [CommRing R] [Algebra k R] :
      pointMatrix e (constantPoint (z ≫ algHomEquivSpec P.centreHom) R) =
        diagonal fun _ => algebraMap k R (pointCharacter χ₀ z : k) := by
    have h : algHomEquivSpec.symm (toUnit ((Spec (.of k)).asOver (Spec (.of k))) ≫ z ≫
        algHomEquivSpec (P.centreHom : H →ₐ[k] _)) =
          (algHomEquivSpec.symm (toUnit ((Spec (.of k)).asOver (Spec (.of k))) ≫ z)).comp
            (P.centreHom : H →ₐ[k] _) := by
      rw [Equiv.symm_apply_eq, algHomEquivSpec_comp, Equiv.apply_symm_apply, Category.assoc]
    ext i j
    have h' := (DFunLike.congr_fun h (e (entry k (m + 1) i j))).trans
      (congrArg (algHomEquivSpec.symm (toUnit ((Spec (.of k)).asOver (Spec (.of k))) ≫ z)) (hc i j))
    refine (congrArg (algebraMap k R) h').trans ?_
    rcases eq_or_ne i j with rfl | hij
    · rw [diagonal_apply_eq, diagonal_apply_eq]
      rfl
    · rw [diagonal_apply_ne _ hij, diagonal_apply_ne _ hij, map_zero, map_zero]
  have hpow (z) : (pointCharacter (k := k) χ₀ z : k) ^ (m + 1) = 1 := by
    have h := det_pointMatrix e (constantPoint (z ≫ algHomEquivSpec (P.centreHom : H →ₐ[k] _)) k)
    rw [hM, det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hpow' (z) : ∏ _i : Fin (m + 1), pointCharacter (k := k) χ₀ z = 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact Units.ext (hpow z)
  refine ⟨fun z => (pointCharacter χ₀ z : kˣ), fun z w h => ?_, fun c =>
    ⟨fun hc => ?_, by rintro ⟨z, rfl⟩; exact hpow z⟩, hM⟩
  · let s (z) : Multiplicative Λ →* kˣ := MonoidHom.mk'
      (fun l => pointCharacter (k := k) (l.toAdd : Λ ⧸ AddSubgroup.closure P.simpleRoots) z)
      fun l l' => by
        rw [toAdd_mul, QuotientAddGroup.mk_add, pointCharacter_add]
        rfl
    have hs : s z = s w := (hf _ (hpow' z)).unique
      (fun i => congrArg (pointCharacter · z) (hcl i))
      fun i => (congrArg (pointCharacter · w) (hcl i)).trans (Units.ext h.symm)
    rw [← cancel_epi (toUnit ((Spec (.of k)).asOver (Spec (CommRingCat.of k))))]
    refine algHomEquivSpec.symm.injective (AddMonoidAlgebra.algHom_ext (fun a => ?_)
      (Subsingleton.elim _ _))
    obtain ⟨l, rfl⟩ := QuotientAddGroup.mk_surjective a
    exact congrArg Units.val (DFunLike.congr_fun hs (ofAdd l))
  · have hc0 : c ≠ 0 := fun h => by simp [h] at hc
    obtain ⟨s, hs, -⟩ := hf (fun _ => Units.mk0 c hc0) (Units.ext (by simpa using hc))
    let s' : Λ →+ Additive kˣ := AddMonoidHom.toMultiplicativeLeft.symm s
    have hs' : AddSubgroup.closure P.simpleRoots ≤ s'.ker :=
      (AddSubgroup.closure_le _).2 fun a ha => by
        rw [← hα.range_eq] at ha
        obtain ⟨i, rfl⟩ := ha
        rw [SetLike.mem_coe, AddMonoidHom.mem_ker, ← hχ, map_sub, sub_eq_zero]
        exact (hs _).trans (hs _).symm
    obtain ⟨z, hz⟩ := exists_pointCharacter_eq
      (AddMonoidHom.toMultiplicativeLeft (QuotientAddGroup.lift _ s' hs'))
    exact ⟨z, congrArg Units.val ((hz χ₀).trans (hs 0))⟩

end MainEquivalence

end
