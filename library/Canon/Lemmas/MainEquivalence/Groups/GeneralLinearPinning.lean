import Canon.Lemmas.MainEquivalence.Groups.DoubledLevi
import Canon.Lemmas.MainEquivalence.Groups.GeneralLinear
import Canon.Lemmas.MainEquivalence.Groups.IsogenyLie
import Canon.Lemmas.MainEquivalence.Parabolic.ReductiveLevi

/-!
# The pinned general linear groups

The general linear group is a Levi subgroup of a special linear group.  So both have a pinning with
the torus of diagonal matrices and the matrices with one entry, just above the diagonal.

## Main results

* `MainEquivalence.exists_pinning_specialLinear`: the special linear groups.
* `MainEquivalence.exists_pinning_isGeneralLinear`: the general linear groups.
-/

noncomputable section

universe u

open HopfAlgebra HopfAlgebra.SpecialLinearFunctions Module SatakeTheory.Parabolic

namespace MainEquivalence

/-- Diagonal matrices with determinant one are determined by all entries but the last. -/
theorem exists_basis_coordinate (n : ℕ) :
    ∃ e : Basis (Fin n) ℤ (Dual ℤ (sumZero (ULift.{u} (Fin (n + 1))))),
      ∀ i, e i = coordinate ⟨i.castSucc⟩ := by
  let F : Dual ℤ (sumZero (ULift.{u} (Fin (n + 1)))) →ₗ[ℤ] Fin n → ℤ :=
    LinearMap.pi fun i => LinearMap.applyₗ (coordinateDifference ⟨i.castSucc⟩ ⟨Fin.last n⟩)
  have hF : F ∘ (fun i => coordinate ⟨Fin.castSucc i⟩) = fun i => Pi.single i 1 :=
    funext fun i => funext fun j => by
      simp [F, coordinate, coordinateDifference, Pi.single_apply, ULift.ext_iff, eq_comm,
        Fin.castSucc_ne_last]
  refine ⟨.mk (.of_comp F (hF ▸ Pi.linearIndependent_single_one (Fin n) ℤ)) fun l _ => ?_,
    Basis.mk_apply _ _⟩
  rw [eq_sum_coordinate ⟨Fin.last n⟩ l]
  refine sum_mem fun ⟨i⟩ _ => ?_
  induction i using Fin.lastCases with
  | last =>
    rw [show coordinateDifference (ULift.up.{u} (Fin.last n)) ⟨Fin.last n⟩ = 0 from
      Subtype.ext (sub_self _), map_zero, zero_smul]
    exact zero_mem _
  | cast i => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The values of the coordinates on the simple coroots. -/
theorem coordinate_coroot {m : ℕ} (j : Fin (m + 1)) (i : Fin m) :
    coordinate (ULift.up.{u} j) ((specialLinear _).coroot (simplePair i)) =
      (Pi.single i.castSucc 1 - Pi.single i.succ 1 : Fin (m + 1) → ℤ) j := by
  rw [specialLinear_coroot]
  simp [coordinate, coordinateDifference, simplePair, Pi.single_apply, ULift.ext_iff]

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- **The pinned special linear groups.** The torus consists of the diagonal matrices, and the
vectors of the simple roots are the matrices with one entry, just above the diagonal. -/
theorem exists_pinning_specialLinear (n : ℕ) :
    ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module.Free ℤ Y) (_ : Module.Finite ℤ Y)
      (P : Pinning k (SpecialLinearFunctions k (n + 1)) Y) (c : Fin (n + 1) → Y),
      IsTypeA P (fun i : Fin n => c i.castSucc - c i.succ) ∧
      AddSubgroup.closure P.positiveCoroots = ⊤ ∧
      (∀ i j, P.torus (entry k (n + 1) i j) =
        Matrix.diagonal (fun i => AddMonoidAlgebra.single (c i) (1 : k)) i j) ∧
      (∀ (i : Fin n) a b, PointDerivation.toForm k _ (P.rootVector (c i.castSucc - c i.succ))
        (entry k (n + 1) a b) = Matrix.single i.castSucc i.succ (1 : k) a b) ∧
      ∀ (i : Fin n) d, P.IsCoroot (c i.castSucc - c i.succ) d →
        ∀ j, d (c j) = (Pi.single i.castSucc 1 - Pi.single i.succ 1 : Fin (n + 1) → ℤ) j := by
  obtain ⟨P, hP, hb, hv⟩ := exists_pinning_diagonalTorus k n
  refine ⟨_, inferInstance, inferInstance, inferInstance, P, fun i => coordinate ⟨i⟩,
    (isTypeA_specialLinear hb).1, (isTypeA_specialLinear hb).2,
    fun i j => hP ▸ diagonalTorus_entry k n i j, hv, fun i d hd j => ?_⟩
  rw [hd.unique P.toBorelTorus (hb.isCoroot (simplePair i))]
  exact coordinate_coroot j i

/-- **The pinned general linear groups.** The torus consists of the diagonal matrices, and the
vectors of the simple roots are the matrices with one entry, just above the diagonal. -/
theorem exists_pinning_isGeneralLinear (n : ℕ) :
    ∃ (C : Type u) (_ : CommRing C) (_ : HopfAlgebra k C) (_ : Algebra.FiniteType k C)
      (_ : ConnectedSpace (PrimeSpectrum C)) (u : Fin (n + 1) → Fin (n + 1) → C) (X : Type u)
      (_ : AddCommGroup X) (_ : Module.Free ℤ X) (_ : Module.Finite ℤ X) (P : Pinning k C X)
      (e : Basis (Fin (n + 1)) ℤ X),
      IsGeneralLinear (k := k) u ∧ IsReductive k C ∧
      IsTypeA P (fun i : Fin n => e i.castSucc - e i.succ) ∧
      (∀ i j, P.torus (u i j) =
        Matrix.diagonal (fun i => AddMonoidAlgebra.single (e i) (1 : k)) i j) ∧
      (∀ (i : Fin n) a b, PointDerivation.toForm k C (P.rootVector (e i.castSucc - e i.succ))
        (u a b) = Matrix.single i.castSucc i.succ (1 : k) a b) ∧
      ∀ i : Fin n, P.IsCoroot (e i.castSucc - e i.succ)
        (e.coord i.castSucc - e.coord i.succ).toAddMonoidHom := by
  have := isDomain_specialLinearFunctions k (n + 1)
  obtain ⟨l, hl⟩ := exists_coordinate_last.{u} (n + 1)
  obtain ⟨P, hP, hb, hv⟩ := exists_pinning_diagonalTorus k (n + 1)
  obtain ⟨e, he⟩ := exists_basis_coordinate.{u} (n + 1)
  have hS := (specialLinearRootDecomposition k (n + 1)).isReductive (specialLinearBase.{u} (n + 1))
  have hs := (isTypeA_specialLinear hb).1.range_eq
  have hlα (i : Fin (n + 1)) : l ((specialLinear _).root (simplePair i)) =
      if i = Fin.last n then (n + 2 : ℤ) else 0 := by
    rw [specialLinear_root, map_sub]
    refine (congrArg₂ _ (hl i.castSucc) (hl i.succ)).trans ?_
    rw [if_neg (Fin.castSucc_ne_last i)]
    split_ifs <;> simp_all
    omega
  have hld : P.IsDominant l := positiveRoots_subset_of_add hS P (S := {β | 0 ≤ l β}) (by
      rw [← hs]
      rintro _ ⟨i, rfl⟩
      rw [Set.mem_ofPred_eq, hlα]
      split_ifs <;> omega) fun β hβ γ hγ _ => by
    obtain ⟨i, rfl⟩ := hs.ge hγ
    rw [Set.mem_ofPred_eq, map_add, hlα]
    exact add_nonneg hβ (by split_ifs <;> omega)
  have hα (i : Fin n) :
      e i.castSucc - e i.succ = (specialLinear _).root (simplePair i.castSucc) := by
    rw [he, he]
    rfl
  have hα₀ (i : Fin n) : l (e i.castSucc - e i.succ) = 0 := by
    rw [hα, hlα, if_neg (Fin.castSucc_ne_last i)]
  have hc (i : Fin n) : (leviPinning hS P hld).IsCoroot (e i.castSucc - e i.succ)
      (e.coord i.castSucc - e.coord i.succ).toAddMonoidHom := by
    convert isCoroot_leviPinning hS hld (hα₀ i) (hα i ▸ hb.isCoroot (simplePair i.castSucc)) using 1
    refine congrArg LinearMap.toAddMonoidHom (e.ext fun j => ?_)
    refine Eq.trans ?_ ((congrArg (fun x : Dual ℤ _ => x _) (he j)).trans
      (coordinate_coroot j.castSucc i.castSucc)).symm
    simp [Finsupp.single_apply, Pi.single_apply, Fin.succ_castSucc, -Fin.castSucc_succ]
  refine ⟨_ ⧸ fixedIdeal (innerAction P.torus) l, inferInstance, inferInstance,
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _), inferInstance, _,
    _, inferInstance, inferInstance, inferInstance, leviPinning hS P hld, e,
    isGeneralLinear_fixedIdeal hP fun i j => ?_, isReductive_levi hS P.toBorelTorus l,
    ⟨fun i j h => ?_, ?_, fun i j c h => ?_⟩, fun i j => ?_, fun i a b => ?_, hc⟩
  · refine (congrArg₂ Eq (hl i) (hl j)).to_iff.trans ?_
    split_ifs <;> simp_all <;> omega
  · exact Fin.castSucc_injective _ (simplePair_injective
      ((specialLinear _).root.injective ((hα i).symm.trans (h.trans (hα j)))))
  · refine (Set.Subset.antisymm ?_ ?_).trans (simpleRoots_leviBorelTorus hS P.toBorelTorus hld).symm
    · rintro _ ⟨i, rfl⟩
      exact ⟨hs ▸ ⟨i.castSucc, (hα i).symm⟩, hα₀ i⟩
    · rw [← hs]
      rintro _ ⟨⟨i, rfl⟩, hi⟩
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 fun h => by
        rw [hlα, if_pos h] at hi
        omega
      exact ⟨j, hα j⟩
  · rw [h.unique (leviPinning hS P hld).toBorelTorus (hc j)]
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.sub_apply, map_sub, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
      CartanMatrix.A, Matrix.of_apply]
    split_ifs <;> omega
  · refine (DFunLike.congr_fun hP (entry k (n + 2) i.castSucc j.castSucc)).trans
      ((diagonalTorus_entry k (n + 1) _ _).trans ?_)
    simp [Matrix.diagonal_apply, he]
  · have h := congrArg (PointDerivation.toForm k _ · (entry k (n + 2) a.castSucc b.castSucc))
      (map_rootVector_leviPinning hS P hld (hα₀ i))
    rw [PointDerivation.toForm_map] at h
    refine h.trans ?_
    rw [hα, hv]
    simp [Matrix.single_apply, Fin.succ_castSucc, -Fin.castSucc_succ]

end MainEquivalence

end
