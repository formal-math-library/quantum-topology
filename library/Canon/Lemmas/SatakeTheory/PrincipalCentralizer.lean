import Canon.ClassicalLanglands.Pinning.Principal
import Canon.Lemmas.RootDatum.HighestWeight.PositiveRoots
import Canon.Lemmas.SatakeTheory.PrincipalNilpotent
import Canon.Lemmas.SatakeTheory.Sl2EvenKernel
import Canon.Lemmas.SatakeCategory.DualGroup.DualIso

/-!
# The centraliser of the principal nilpotent of a pinning

In a pinned connected reductive group the sum `e` of the pinning vectors is completed by the sum
`2ρ^∨` of the positive coroots to an `sl₂`-triple, whose semisimple member has the eigenvalue
`2 ht α` on the root vector of `α` and zero on the torus.  So the centraliser of `e` in the Lie
algebra lies in the non-negative degrees and has the dimension of the torus (Kostant).

## Main results

* `SatakeTheory.exists_principal_triple`: the triple.
* `SatakeTheory.finrank_centralizer_principalNilpotent`: the dimension.
* `SatakeTheory.centralizer_principalNilpotent_le`: the degrees.
-/

noncomputable section

open HopfAlgebra RootPairing Set Module

universe u w

namespace SatakeTheory

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] LieAlgebra.toModule

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X]

/-- The degree of the Lie algebra in which twice the half sum of the positive coroots acts by
`c`. -/
def rhoEigenspace (φ : H →ₐc[k] AddMonoidAlgebra k X) (l : X →+ k) (c : k) :
    Submodule k (PointDerivation k H) :=
  (LieModule.toEnd k (PointDerivation k H) (PointDerivation k H)
    (torusLie φ l)).eigenspace c

variable {ι : Type w} [Fintype ι] {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y}

/-- The sum `2ρ^∨` of the positive coroots as an additive map to the field. -/
def twoRhoCheckMap (k : Type*) [Field k] (b : R.Base) : X →+ k :=
  (Int.castAddHom k).comp (R.toLinearMap.flip b.flip.twoRho).toAddMonoidHom

variable [R.IsReduced] {b : R.Base}

omit [CharZero k] [IsAlgClosed k] in
/-- It takes the value `2 ht α` on a root `α`. -/
theorem twoRhoCheckMap_root (i : ι) :
    twoRhoCheckMap k b (R.root i) = ((2 * b.height i : ℤ) : k) := by
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int i
  show ((R.toLinearMap (R.root i) b.flip.twoRho : ℤ) : k) = _
  rw [Base.height_eq_sum hf, hf, map_sum, LinearMap.sum_apply, Finset.mul_sum]
  refine congrArg Int.cast (Finset.sum_congr rfl fun j hj => ?_)
  rw [map_zsmul, LinearMap.smul_apply, b.toLinearMap_root_twoRho_flip hj, smul_eq_mul, mul_comm]

omit [CharZero k] [IsAlgClosed k] [R.IsReduced] in
/-- It is a combination of the simple coroots. -/
theorem exists_twoRhoCheckMap_eq_sum :
    ∃ c : b.support → ℤ, twoRhoCheckMap k b = ∑ i : b.support, (c i : k) • corootMap k R i := by
  classical
  choose f hf₀ hf₁ hf using fun i => b.flip.exists_root_eq_sum_int i
  refine ⟨fun i => ∑ j ∈ Finset.univ.filter b.flip.IsPos, f j i, AddMonoidHom.ext fun x => ?_⟩
  have htwo : b.flip.twoRho = ∑ i ∈ b.support,
      (∑ j ∈ Finset.univ.filter b.flip.IsPos, f j i) • R.coroot i := by
    simp only [Base.twoRho, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => hf j
  show ((R.toLinearMap x b.flip.twoRho : ℤ) : k) = _
  rw [htwo, AddMonoidHom.finsetSum_apply, map_sum, Int.cast_sum, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, AddMonoidHom.smul_apply, corootMap_apply, smul_eq_mul, smul_eq_mul, Int.cast_mul]
  rfl

variable [Module.Free ℤ X] [Module.Finite ℤ X] [ConnectedSpace (PrimeSpectrum H)]
  [Algebra.FiniteType k H] {P : Pinning k H X}

omit [R.IsReduced] in
/-- The sum of the pinning vectors, `2ρ^∨` and a vector of degree `-2` form an `sl₂`-triple,
when there are roots. -/
theorem exists_principal_triple [Nonempty ι] (hH : IsReductive k H)
    (hR : P.HasBasedRootDatum R b) :
    ∃ f, IsSl2Triple (torusLie P.torus (twoRhoCheckMap k b)) P.principalNilpotent f := by
  classical
  obtain ⟨_, ι₀, _, R₀, _, ⟨F₀⟩⟩ := SatakeCategory.exists_rootDecomposition_pinning hH hR
  obtain ⟨T, hT, -⟩ := P.exists_triangularFrame_borel F₀ hR
  obtain ⟨c, hc⟩ := exists_twoRhoCheckMap_eq_sum (k := k) (b := b)
  have hsimple : ∀ i : b.support, twoRhoCheckMap k b (R.root i) = 2 := fun i => by
    rw [twoRhoCheckMap_root, b.height_one_of_mem_support i.2]; norm_num
  have he : P.principalNilpotent = ∑ i, T.e i := by
    rw [principalNilpotent_eq_sum P hR, hT]
  refine ⟨∑ i, (c i : k) • T.f i, ⟨fun h0 => ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨i, hi⟩ := b.support_nonempty
    have h2 := hsimple ⟨i, hi⟩
    rw [torusLieHom_injective P.torus T.surjective (a₁ := twoRhoCheckMap k b) (a₂ := 0)
      (by rw [map_zero]; exact h0), AddMonoidHom.zero_apply] at h2
    exact two_ne_zero h2.symm
  · rw [he, hc, ← torusLieHom_apply, map_sum, sum_lie]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lie_sum, Finset.sum_eq_single i (fun j _ hj => by
      rw [lie_smul, T.lie_e_f, if_neg (Ne.symm hj), smul_zero]) (by simp), lie_smul, T.lie_e_f,
      if_pos rfl, map_smul, torusLieHom_apply]
  · rw [he, lie_sum, ← Nat.cast_smul_eq_nsmul k, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [T.lie_torus_e, hsimple]; norm_num
  · rw [lie_sum, ← Nat.cast_smul_eq_nsmul k, Finset.smul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [lie_smul, T.lie_torus_f, hsimple, ← neg_smul, smul_comm]; norm_num

omit [R.IsReduced] in
/-- The torus is the part of degree zero and the degrees are twice the heights. -/
theorem rhoEigenspace_zero_and_iSup (hH : IsReductive k H) (hR : P.HasBasedRootDatum R b) :
    rhoEigenspace P.torus (twoRhoCheckMap k b) 0 = LinearMap.range (torusLieHom P.torus) ∧
      ⨆ m : ℤ, rhoEigenspace P.torus (twoRhoCheckMap k b) ((2 * m : ℤ) : k) = ⊤ := by
  obtain ⟨_, ι₀, _, R₀, _, ⟨F₀⟩⟩ := SatakeCategory.exists_rootDecomposition_pinning hH hR
  obtain ⟨F⟩ := RootDecomposition.exists_ofHasBasedRootDatum F₀ hR
  set h := twoRhoCheckMap k b
  have hmem : ∀ c ξ, ξ ∈ rhoEigenspace P.torus h c ↔ ⁅torusLie P.torus h, ξ⁆ = c • ξ :=
    fun _ _ => Module.End.mem_eigenspace_iff
  have ht : LinearMap.range (torusLieHom P.torus) ≤ rhoEigenspace P.torus h 0 := by
    rintro _ ⟨l, rfl⟩
    rw [hmem, zero_smul, torusLieHom_apply, lie_torusLie_torusLie]
  refine ⟨le_antisymm (fun ξ hξ => ?_) ht, top_le_iff.1 ?_⟩
  · obtain ⟨l, c, rfl⟩ := F.exists_eq_add_sum ξ
    rw [hmem, zero_smul, lie_add, lie_torusLie_torusLie, zero_add, lie_sum] at hξ
    obtain ⟨-, h0⟩ := F.eq_zero_of_torusLie_add_sum_eq_zero (l := (0 : X →+ k))
      (c := fun i => c i * h (R.root i)) (by
        rw [← hξ, ← torusLieHom_apply, map_zero, zero_add]
        exact Finset.sum_congr rfl fun i _ => by rw [lie_smul, F.lie_torus, smul_smul])
    refine ⟨l, ?_⟩
    rw [Finset.sum_eq_zero fun i _ => ?_, add_zero, torusLieHom_apply]
    have hne : h (R.root i) ≠ 0 := by
      rw [twoRhoCheckMap_root]
      exact Int.cast_ne_zero.2 (mul_ne_zero two_ne_zero (b.height_ne_zero i))
    rw [(mul_eq_zero.1 (congrFun h0 i)).resolve_right hne, zero_smul]
  · rw [← F.span_eq_top]
    refine sup_le (ht.trans (le_of_eq_of_le (by simp) (le_iSup _ 0))) (Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    refine Submodule.mem_iSup_of_mem (b.height i) ((hmem _ _).2 ?_)
    rw [F.lie_torus, twoRhoCheckMap_root]

/-- The centraliser of the principal nilpotent as the kernel of its bracket. -/
def principalCentralizer (P : Pinning k H X) : Submodule k (PointDerivation k H) :=
  LinearMap.ker (LieModule.toEnd k (PointDerivation k H) (PointDerivation k H)
    P.principalNilpotent)

omit [R.IsReduced] in
/-- **The centraliser of the principal nilpotent lies in non-negative degrees.** -/
theorem centralizer_principalNilpotent_le (hH : IsReductive k H)
    (hR : P.HasBasedRootDatum R b) :
    principalCentralizer P ≤
      ⨆ m : ℕ, rhoEigenspace P.torus (twoRhoCheckMap k b) ((2 * m : ℕ) : k) := by
  obtain ⟨hzero, htop⟩ := rhoEigenspace_zero_and_iSup hH hR
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hall : rhoEigenspace P.torus (twoRhoCheckMap k b) 0 = ⊤ := ?_
    · refine fun ξ _ => Submodule.mem_iSup_of_mem 0 ?_
      rw [Nat.mul_zero, Nat.cast_zero, hall]
      exact Submodule.mem_top
    refine top_le_iff.1 (htop.ge.trans (iSup_le fun m ξ hξ => ?_))
    have h0 : twoRhoCheckMap k b = 0 := by
      ext x
      simp [twoRhoCheckMap, Base.twoRho, Finset.univ_eq_empty]
    simp [rhoEigenspace, h0, ← torusLieHom_apply]
  · obtain ⟨f, t⟩ := exists_principal_triple hH hR
    exact Sl2.ker_toEnd_e_le t htop

omit [R.IsReduced] in
/-- **The centraliser of the principal nilpotent has the dimension of the torus** (Kostant). -/
theorem finrank_centralizer_principalNilpotent (hH : IsReductive k H)
    (hR : P.HasBasedRootDatum R b) :
    finrank k (principalCentralizer P) = finrank ℤ X := by
  classical
  obtain ⟨hzero, htop⟩ := rhoEigenspace_zero_and_iSup hH hR
  have hT : finrank k (LinearMap.range (torusLieHom P.torus)) = finrank ℤ X := by
    rw [← (LinearEquiv.ofInjective _
      (torusLieHom_injective P.torus P.torus_surjective)).finrank_eq,
      ← ((addMonoidHomLequivInt k : (X →+ k) ≃ₗ[k] X →ₗ[ℤ] k).symm).finrank_eq,
      ← ((Module.Free.chooseBasis ℤ X).constr k).finrank_eq, Module.finrank_fintype_fun_eq_card,
      finrank_eq_card_basis (Module.Free.chooseBasis ℤ X)]
  rcases isEmpty_or_nonempty ι with hι | hι
  · have he : P.principalNilpotent = 0 := by
      rw [principalNilpotent_eq_sum P hR]
      exact Finset.sum_eq_zero fun i _ => isEmptyElim (i : ι)
    have hall : rhoEigenspace P.torus (twoRhoCheckMap k b) 0 = ⊤ := by
      refine top_le_iff.1 fun ξ _ => ?_
      have h0 : twoRhoCheckMap k b = 0 := by
        ext x
        simp [twoRhoCheckMap, Base.twoRho, Finset.univ_eq_empty]
      simp [rhoEigenspace, h0, ← torusLieHom_apply]
    rw [principalCentralizer, he, map_zero, LinearMap.ker_zero, ← hall, hzero, hT]
  · obtain ⟨f, t⟩ := exists_principal_triple hH hR
    refine (Sl2.finrank_ker_toEnd_e t htop).trans ?_
    rw [← hT, ← hzero]
    rfl

end SatakeTheory
