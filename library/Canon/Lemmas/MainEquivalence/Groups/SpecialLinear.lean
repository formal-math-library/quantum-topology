import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Pinning
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Reductive
import Canon.Lemmas.MainEquivalence.Groups.SpecialLinearLie
import Canon.MainEquivalence.SpecialLinearDatum
import Canon.MainEquivalence.TypeA
import Mathlib.LinearAlgebra.Matrix.MvPolynomial

/-!
# The special linear groups are reductive of type `A`

The Lie algebra of the special linear group is the sum of the diagonal matrices and of the lines of
the matrices with one entry off the diagonal. So the diagonal matrices are a maximal torus with the
expected root datum.

## Main results

* `MainEquivalence.isDomain_specialLinearFunctions`: the functions form a domain.
* `MainEquivalence.specialLinearRootDecomposition`: the root decomposition.
* `MainEquivalence.exists_isTypeA_specialLinear`: the pinned group.
-/

noncomputable section

open HopfAlgebra HopfAlgebra.SpecialLinearFunctions Matrix Module

universe u

namespace MainEquivalence

/-- Functions on the special linear group over a domain form a domain: they are functions on the
general linear group, by division of the first row by the determinant. -/
theorem isDomain_specialLinearFunctions (k : Type u) [CommRing k] [IsDomain k] (m : ℕ) :
    IsDomain (SpecialLinearFunctions k (m + 1)) := by
  let X : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin (m + 1) × Fin (m + 1)) k) :=
    mvPolynomialX (Fin (m + 1)) (Fin (m + 1)) k
  let L := Localization.Away X.det
  have : IsDomain L := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (det_mvPolynomialX_ne_zero _ k))
  let ι := IsScalarTower.toAlgHom k (MvPolynomial (Fin (m + 1) × Fin (m + 1)) k) L
  let N : Matrix (Fin (m + 1)) (Fin (m + 1)) L :=
    (ι.mapMatrix X).updateRow 0 ((IsLocalization.Away.invSelf X.det : L) • ι.mapMatrix X 0)
  have hN : N.det = 1 := by
    rw [det_updateRow_smul, updateRow_eq_self, ← AlgHom.map_det, mul_comm]
    exact IsLocalization.Away.mul_invSelf X.det
  let e : MvPolynomial (Fin (m + 1) × Fin (m + 1)) k →ₐ[k] SpecialLinearFunctions k (m + 1) :=
    mk k (m + 1)
  have he : e X.det = 1 := by
    rw [AlgHom.map_det, ← det_generic k (m + 1)]
    rfl
  let r : L →ₐ[k] SpecialLinearFunctions k (m + 1) :=
    IsLocalization.liftAlgHom (M := Submonoid.powers X.det) (f := e) (by
      rintro ⟨_, n, rfl⟩
      simp [he])
  have hr (x) : r (ι x) = e x := IsLocalization.lift_eq _ x
  have hi : r (IsLocalization.Away.invSelf X.det) = 1 := by
    have h := congrArg r (IsLocalization.Away.mul_invSelf (S := L) X.det)
    rwa [map_mul, map_one, show r (algebraMap _ L X.det) = 1 from (hr _).trans he, one_mul] at h
  have key : r.comp (lift N hN) = AlgHom.id k _ := algHom_ext fun i j => by
    rw [AlgHom.comp_apply, lift_entry]
    rcases eq_or_ne i 0 with rfl | h
    · simp [N, hi, hr, e, X, entry]
    · simp [N, h, hr, e, X, entry]
  exact Function.Injective.isDomain (lift N hN).toRingHom
    (Function.LeftInverse.injective (g := r) fun a => DFunLike.congr_fun key a)

/-- The coordinates have sum zero. -/
theorem sum_coordinate (I : Type*) [Fintype I] : ∑ a : I, coordinate a = 0 := by
  ext z
  have h : ∑ a : I, z.1 a = 0 := by simpa [sumZero] using z.2
  simpa [coordinate] using h

/-- A character is determined by its values on the differences with one coordinate vector. -/
theorem eq_sum_coordinate {I : Type*} [Fintype I] [DecidableEq I] (a : I)
    (l : Dual ℤ (sumZero I)) : l = ∑ b, l (coordinateDifference b a) • coordinate b := by
  ext z
  have h : ∑ a : I, z.1 a = 0 := by simpa [sumZero] using z.2
  have h1 : z = ∑ b, z.1 b • coordinateDifference b a := Subtype.ext (funext fun c => by
    simp only [coordinateDifference, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul,
      Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, h, Pi.single_apply]
    simp)
  conv_lhs => rw [h1]
  simp [coordinate, mul_comm]

/-- The Cartan matrix of the special linear group. -/
theorem simplePair_apply {m : ℕ} (i j : Fin m) :
    (coordinate (simplePair.{u} i).1.1 - coordinate (simplePair.{u} i).1.2)
      (coordinateDifference (simplePair.{u} j).1.1 (simplePair.{u} j).1.2) =
        CartanMatrix.A m i j := by
  have h (a b : Fin (m + 1)) : (ULift.up.{u} a = ULift.up.{u} b) = (a.1 = b.1) := by
    rw [ULift.up_inj, Fin.ext_iff]
  simp only [coordinate, coordinateDifference, simplePair, LinearMap.sub_apply,
    LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply, Pi.sub_apply,
    Pi.single_apply, h, Fin.val_castSucc, Fin.val_succ, CartanMatrix.A, of_apply, Fin.ext_iff]
  grind

variable (k : Type u) [Field k] (m : ℕ)

/-- The generic diagonal matrix has determinant one. -/
theorem det_diagonal_coordinate : (diagonal fun i : Fin (m + 1) => AddMonoidAlgebra.single
    (coordinate (ULift.up.{u} i)) (1 : k)).det = 1 := by
  rw [det_diagonal]
  have h (s : Finset (Fin (m + 1))) :
      ∏ i ∈ s, AddMonoidAlgebra.single (coordinate (ULift.up.{u} i)) (1 : k) =
        AddMonoidAlgebra.single (∑ i ∈ s, coordinate (ULift.up.{u} i)) 1 := by
    induction s using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.one_def]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddMonoidAlgebra.single_mul_single,
        one_mul]
  rw [h, ← Equiv.sum_comp Equiv.ulift (fun i : Fin (m + 1) => coordinate (ULift.up.{u} i))]
  exact (congrArg (AddMonoidAlgebra.single · (1 : k)) (sum_coordinate _)).trans
    AddMonoidAlgebra.one_def.symm

/-- The diagonal matrices of determinant one. -/
def diagonalTorus : SpecialLinearFunctions k (m + 1) →ₐc[k]
    AddMonoidAlgebra k (Dual ℤ (sumZero (ULift.{u} (Fin (m + 1))))) :=
  .ofAlgHom (lift _ (det_diagonal_coordinate k m))
    (algHom_ext fun i j => by
      refine Eq.trans ?_ (counitAlg_entry k _ i j).symm
      rw [AlgHom.comp_apply, lift_entry]
      rcases eq_or_ne i j with rfl | h <;> simp [*])
    (algHom_ext fun i j => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, lift_entry]
      refine Eq.trans (congrArg _ (comulAlg_entry k _ i j)) ?_
      rcases eq_or_ne i j with rfl | h
      · rw [map_sum, Finset.sum_eq_single i]
        · simp
        · intro l _ hl
          simp [hl]
        · simp
      · rw [map_sum, Finset.sum_eq_zero]
        · simp [h]
        · intro l _
          rcases eq_or_ne i l with rfl | h1 <;> simp [*])

/-- The entries of diagonal matrices. -/
theorem diagonalTorus_entry (i j : Fin (m + 1)) : diagonalTorus k m (entry k (m + 1) i j) =
    diagonal (fun i => AddMonoidAlgebra.single (coordinate (ULift.up.{u} i)) (1 : k)) i j :=
  lift_entry _ (det_diagonal_coordinate k m) i j

/-- The diagonal matrices are a closed subgroup. -/
theorem surjective_diagonalTorus : Function.Surjective (diagonalTorus k m) := by
  classical
  let R := (AlgHomClass.toAlgHom (R := k) (diagonalTorus k m)).range
  let S : AddSubmonoid (Dual ℤ (sumZero (ULift.{u} (Fin (m + 1))))) :=
    { carrier := {x | AddMonoidAlgebra.single x (1 : k) ∈ R}
      zero_mem' := one_mem R
      add_mem' := fun {x y} hx hy => by
        have h := R.mul_mem hx hy
        rwa [AddMonoidAlgebra.single_mul_single, one_mul] at h }
  have h1 (i : ULift.{u} (Fin (m + 1))) : coordinate i ∈ S :=
    ⟨entry k (m + 1) i.down i.down, (diagonalTorus_entry k m _ _).trans (diagonal_apply_eq _ _)⟩
  have h2 (i : ULift.{u} (Fin (m + 1))) : -coordinate i ∈ S := by
    rw [neg_eq_of_add_eq_zero_right ((Finset.add_sum_erase _ _ (Finset.mem_univ i)).trans
      (sum_coordinate _))]
    exact sum_mem fun j _ => h1 j
  have h3 (x) : x ∈ S := by
    rw [eq_sum_coordinate ⟨0⟩ x]
    refine sum_mem fun i _ => ?_
    rcases le_total 0 (x (coordinateDifference i ⟨0⟩)) with h | h
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
      rw [hn, natCast_zsmul]
      exact nsmul_mem (h1 i) n
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
      rw [← neg_smul_neg, hn, natCast_zsmul]
      exact nsmul_mem (h2 i) n
  intro f
  change f ∈ R
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact zero_mem _
  | add f g hf hg => exact add_mem hf hg
  | single x a =>
    rw [← mul_one a, ← smul_eq_mul, ← AddMonoidAlgebra.smul_single]
    exact Subalgebra.smul_mem _ (h3 x) a

/-- The tangent vectors of the torus are the diagonal matrices. -/
theorem tangentMatrix_torusLie (l) : tangentMatrix (torusLie (diagonalTorus k m) l) =
    diagonal fun i => l (coordinate ⟨i⟩) := by
  ext i j
  rw [tangentMatrix_apply, toForm_torusLie, diagonalTorus_entry]
  rcases eq_or_ne i j with rfl | h
  · simp [characterForm_single]
  · simp [h]

/-- The tangent vector whose matrix has one entry, off the diagonal. -/
def offDiagonal (a : DistinctPair (ULift.{u} (Fin (m + 1)))) :
    PointDerivation k (SpecialLinearFunctions k (m + 1)) :=
  (exists_tangentMatrix_eq (M := single a.1.1.down a.1.2.down (1 : k))
    (trace_single_eq_of_ne _ _ _ fun h => a.2 (ULift.down_injective h))).choose

/-- The matrix of a root vector. -/
theorem tangentMatrix_offDiagonal (a : DistinctPair (ULift.{u} (Fin (m + 1)))) :
    tangentMatrix (offDiagonal k m a) = single a.1.1.down a.1.2.down 1 :=
  (exists_tangentMatrix_eq
    (trace_single_eq_of_ne _ _ _ fun h => a.2 (ULift.down_injective h))).choose_spec

/-- **The root decomposition of the special linear group.** -/
def specialLinearRootDecomposition : RootDecomposition (diagonalTorus k m)
    (specialLinear (ULift.{u} (Fin (m + 1)))) where
  rootVec := offDiagonal k m
  surjective := surjective_diagonalTorus k m
  rootVec_ne_zero a h := by
    have h1 := tangentMatrix_offDiagonal k m a
    rw [h, map_zero] at h1
    simpa using congrFun (congrFun h1 a.1.1.down) a.1.2.down
  lie_torus l a := tangentMatrix_injective <| by
    rw [tangentMatrix_lie, tangentMatrix_torusLie, map_smul, tangentMatrix_offDiagonal,
      specialLinear_root, map_sub]
    ext i j
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    by_cases h : a.1.1.down = i ∧ a.1.2.down = j
    · rw [single_apply, if_pos h, ← h.1, ← h.2, mul_one, one_mul, mul_one]
    · rw [single_apply, if_neg h, mul_zero, zero_mul, mul_zero, sub_zero]
  lie_neg a := tangentMatrix_injective <| by
    have h : ((specialLinear (ULift.{u} (Fin (m + 1)))).reflectionPerm a a).1 = a.1.swap :=
      Prod.ext (Equiv.swap_apply_left _ _) (Equiv.swap_apply_right _ _)
    have h1 (c : Fin (m + 1)) : corootMap k (specialLinear (ULift.{u} (Fin (m + 1)))) a
        (coordinate ⟨c⟩) = (if a.1.1.down = c then 1 else 0) - if a.1.2.down = c then 1 else 0 := by
      change ((coordinate ⟨c⟩ ((specialLinear _).coroot a) : ℤ) : k) = _
      rw [specialLinear_coroot]
      change (((coordinateDifference a.1.1 a.1.2).1 ⟨c⟩ : ℤ) : k) = _
      simp [coordinateDifference, Pi.single_apply, eq_comm, ULift.ext_iff]
    rw [tangentMatrix_lie, tangentMatrix_torusLie, tangentMatrix_offDiagonal,
      tangentMatrix_offDiagonal, h, Prod.fst_swap, Prod.snd_swap, single_mul_single_same,
      single_mul_single_same]
    ext i j
    rw [Matrix.sub_apply, diagonal_apply, h1]
    rcases eq_or_ne i j with rfl | h2
    · simp [single_apply]
    · rw [if_neg h2, single_apply, single_apply, if_neg fun h => h2 (h.1.symm.trans h.2),
        if_neg fun h => h2 (h.1.symm.trans h.2), sub_zero]
  span_eq_top := Submodule.eq_top_iff'.2 fun ξ => by
    let M := tangentMatrix ξ
    let l : Dual ℤ (sumZero (ULift.{u} (Fin (m + 1)))) →+ k :=
      ∑ c : Fin (m + 1), (AddMonoidHom.mulLeft (M c c)).comp ((Int.castAddHom k).comp
        (LinearMap.applyₗ (coordinateDifference ⟨c⟩ ⟨0⟩)).toAddMonoidHom)
    have hM : ∑ c, M c c = 0 := trace_tangentMatrix ξ
    have hl (i) : l (coordinate ⟨i⟩) = M i i := by
      have h (c : Fin (m + 1)) : (AddMonoidHom.mulLeft (M c c)).comp ((Int.castAddHom k).comp
          (LinearMap.applyₗ (coordinateDifference (ULift.up.{u} c) ⟨0⟩)).toAddMonoidHom)
          (coordinate ⟨i⟩) = M c c * ((if i = c then 1 else 0) - if i = 0 then 1 else 0) := by
        change M c c * (((coordinateDifference (ULift.up.{u} c) ⟨0⟩).1 ⟨i⟩ : ℤ) : k) = _
        simp [coordinateDifference, Pi.single_apply, ULift.ext_iff]
      simp only [l, AddMonoidHom.finsetSum_apply, h, mul_sub, Finset.sum_sub_distrib]
      simp [hM]
    have h : ξ = torusLieHom (diagonalTorus k m) l + ∑ a : DistinctPair (ULift.{u} (Fin (m + 1))),
        M a.1.1.down a.1.2.down • offDiagonal k m a := tangentMatrix_injective <| by
      simp only [map_add, map_sum, map_smul, tangentMatrix_offDiagonal, torusLieHom_apply,
        tangentMatrix_torusLie, hl]
      ext i j
      have h0 (a : DistinctPair (ULift.{u} (Fin (m + 1)))) (ha : a.1 ≠ (⟨i⟩, ⟨j⟩)) :
          (M a.1.1.down a.1.2.down • single a.1.1.down a.1.2.down (1 : k)) i j = 0 := by
        rw [Matrix.smul_apply, single_apply_of_ne _ _ _ _ _ fun h => ha
          (Prod.ext (ULift.ext _ _ h.1) (ULift.ext _ _ h.2)), smul_zero]
      rw [Matrix.add_apply, Matrix.sum_apply]
      rcases eq_or_ne i j with rfl | h
      · rw [Finset.sum_eq_zero fun a _ => h0 a fun h => a.2 (by rw [h])]
        simp [M]
      · rw [Finset.sum_eq_single ⟨(⟨i⟩, ⟨j⟩), fun h' => h (ULift.up_injective h')⟩
          (fun a _ ha => h0 a fun h => ha (Subtype.ext h)) (by simp)]
        simp [h, M]
    rw [h]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ l) (Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))

variable [IsAlgClosed k] [CharZero k]

/-- **The pinned special linear groups.** The torus consists of the diagonal matrices, and the
vectors of the simple roots are the matrices with one entry, just above the diagonal. -/
theorem exists_pinning_diagonalTorus :
    ∃ P : Pinning k (SpecialLinearFunctions k (m + 1)) (Dual ℤ (sumZero (ULift.{u} (Fin (m + 1))))),
      P.torus = diagonalTorus k m ∧
      P.HasBasedRootDatum (specialLinear _) (specialLinearBase.{u} m) ∧
      ∀ i j l, PointDerivation.toForm k _ (P.rootVector ((specialLinear _).root (simplePair i)))
        (entry k (m + 1) j l) = Matrix.single i.castSucc i.succ (1 : k) j l := by
  let R := specialLinear (ULift.{u} (Fin (m + 1)))
  let b := specialLinearBase.{u} m
  let F := specialLinearRootDecomposition k m
  let P := F.toPinning F.minimal_isTorus_ker b
  refine ⟨P, rfl, F.hasBasedRootDatum_toPinning _ b, fun i j l => ?_⟩
  have h : ∃ a ∈ b.support, R.root a = R.root (simplePair i) := ⟨_, by simp [b, specialLinearBase],
    rfl⟩
  rw [show P.rootVector (R.root (simplePair i)) = F.rootVec h.choose from dif_pos h,
    R.root.injective h.choose_spec.2, ← tangentMatrix_apply]
  exact congrFun (congrFun (tangentMatrix_offDiagonal k m (simplePair i)) j) l

variable {k m} in
/-- The special linear groups are of type `A`, and the coroots generate the cocharacters. -/
theorem isTypeA_specialLinear
    {P : Pinning k (SpecialLinearFunctions k (m + 1)) (Dual ℤ (sumZero (ULift.{u} (Fin (m + 1)))))}
    (hP : P.HasBasedRootDatum (specialLinear _) (specialLinearBase.{u} m)) :
    IsTypeA P (fun i => (specialLinear _).root (simplePair i)) ∧
      AddSubgroup.closure P.positiveCoroots = ⊤ := by
  let R := specialLinear (ULift.{u} (Fin (m + 1)))
  let b := specialLinearBase.{u} m
  have hs : (b.support : Set (DistinctPair (ULift.{u} (Fin (m + 1))))) = Set.range simplePair := by
    simp [b, specialLinearBase]
  refine ⟨⟨R.root.injective.comp simplePair_injective, ?_, fun i j c hc => ?_⟩, ?_⟩
  · rw [← hP.image_support, hs, ← Set.range_comp]
    rfl
  · rw [hc.unique P.toBorelTorus (hP.isCoroot (simplePair j))]
    change R.root (simplePair i) (R.coroot (simplePair j)) = _
    rw [specialLinear_root, specialLinear_coroot]
    exact simplePair_apply i j
  let e : sumZero (ULift.{u} (Fin (m + 1))) →+ Dual ℤ (sumZero (ULift.{u} (Fin (m + 1)))) →+ ℤ :=
    .mk' (fun y => (R.toLinearMap.flip y).toAddMonoidHom) fun _ _ =>
      AddMonoidHom.ext fun x => map_add x _ _
  let S := (AddSubgroup.closure P.positiveCoroots).comap e
  have h1 : AddSubmonoid.closure (R.coroot '' b.support) ≤ S.toAddSubmonoid := by
    refine AddSubmonoid.closure_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    exact AddSubgroup.subset_closure ⟨R.root i, P.simpleRoots_subset
      (hP.image_support ▸ Set.mem_image_of_mem _ hi), hP.isCoroot i⟩
  have h2 (i) : R.coroot i ∈ S := (b.coroot_mem_or_neg_mem i).elim (fun h => h1 h)
    fun h => neg_mem_iff.1 (h1 h)
  refine eq_top_iff.2 fun c _ => ?_
  have h3 : c = ∑ i, c (coordinate i) • e (coordinateDifference i ⟨0⟩) :=
    AddMonoidHom.ext fun x => by
      rw [AddMonoidHom.finsetSum_apply]
      refine (congrArg c (eq_sum_coordinate ⟨0⟩ x)).trans ((map_sum c _ _).trans
        (Finset.sum_congr rfl fun i _ => (map_zsmul c _ _).trans (mul_comm _ _)))
  rw [h3]
  refine sum_mem fun i _ => zsmul_mem ?_ _
  rcases eq_or_ne i ⟨0⟩ with rfl | h
  · rw [show coordinateDifference (ULift.up.{u} (0 : Fin (m + 1))) ⟨0⟩ = 0 from
      Subtype.ext (sub_self _), map_zero]
    exact zero_mem _
  · rw [← specialLinear_coroot ⟨(i, ⟨0⟩), h⟩]
    exact h2 _

/-- **The special linear groups** are connected reductive groups of type `A`, and the coroots
generate their cocharacters. The torus consists of diagonal matrices, and the vectors of the simple
roots are the matrices with one entry, just above the diagonal. -/
theorem exists_isTypeA_specialLinear :
    IsReductive k (SpecialLinearFunctions k (m + 1)) ∧
      ConnectedSpace (PrimeSpectrum (SpecialLinearFunctions k (m + 1))) ∧
        ∃ (X : Type u) (_ : AddCommGroup X) (_ : Module.Free ℤ X) (_ : Module.Finite ℤ X)
          (P : Pinning k (SpecialLinearFunctions k (m + 1)) X) (α : Fin m → X), IsTypeA P α ∧
            AddSubgroup.closure P.positiveCoroots = ⊤ ∧
              (∀ i j, i ≠ j → P.torus (SpecialLinearFunctions.entry k (m + 1) i j) = 0) ∧
                ∀ i j l, PointDerivation.toForm k _ (P.rootVector (α i))
                  (SpecialLinearFunctions.entry k (m + 1) j l) =
                    Matrix.single i.castSucc i.succ (1 : k) j l := by
  have := isDomain_specialLinearFunctions k m
  obtain ⟨P, hP, hb, hv⟩ := exists_pinning_diagonalTorus k m
  exact ⟨(specialLinearRootDecomposition k m).isReductive (specialLinearBase.{u} m), inferInstance,
    _, inferInstance, inferInstance, inferInstance, P, _, (isTypeA_specialLinear hb).1,
    (isTypeA_specialLinear hb).2, fun i j h => hP ▸ (diagonalTorus_entry k m i j).trans
      (diagonal_apply_ne _ h), hv⟩

end MainEquivalence
end
