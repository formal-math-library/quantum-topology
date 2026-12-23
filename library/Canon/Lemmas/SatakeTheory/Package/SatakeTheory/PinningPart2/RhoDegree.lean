import Canon.Lemmas.SatakeTheory.Package.SatakeCategory.DualGroup.DualPinnedEquivalence
import Canon.Lemmas.SatakeTheory.PrincipalCentralizer

/-!
# The degrees of the dual Lie algebra for the sum of the positive roots

In the dual pinned group the value at `2ρ` grades the Lie algebra by the eigenvalues of a vector
of the torus. The sum `e` of the pinning vectors has degree two and the centraliser of `e` is the
sum of its parts of non-negative degree.

## Main results

* `SatakeTheory.principalNilpotent_mem_rhoEigenspace`
* `SatakeTheory.eq_zero_of_sum_rhoEigenspace`: parts of distinct degrees are independent.
* `SatakeTheory.exists_sum_mem_principalCentralizer`: the decomposition of the centraliser.
-/

noncomputable section

open HopfAlgebra RootPairing Set Module

universe u

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance 50] LieAlgebra.toModule

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

omit [CharZero k] [IsAlgClosed k] in
/-- The value of a cocharacter at a character, in the field. -/
abbrev evalDegree (k : Type u) [Field k] (x : X) : Module.Dual ℤ X →+ k :=
  (Int.castAddHom k).comp (Module.Dual.eval ℤ X x).toAddMonoidHom

omit [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- Parts of distinct natural degrees are independent. -/
theorem eq_zero_of_sum_rhoEigenspace (φ : H →ₐc[k] AddMonoidAlgebra k X) (l : X →+ k)
    (s : Finset ℕ) (ξ : ℕ → PointDerivation k H) (hξ : ∀ a ∈ s, ξ a ∈ rhoEigenspace φ l (a : k))
    (h0 : ∑ a ∈ s, ξ a = 0) : ∀ a ∈ s, ξ a = 0 :=
  (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1
    ((Module.End.eigenspaces_iSupIndep _).comp Nat.cast_injective) s ξ hξ h0

variable [ConnectedSpace (PrimeSpectrum H)] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] (hG : IsReductive k H) (hGd : IsReductive k Hd)
  {P : Pinning k H X} {Pd : Pinning k Hd (Module.Dual ℤ X)} (hdual : P.IsDual Pd)

omit [ConnectedSpace (PrimeSpectrum Hd)] in
include hG hGd hdual in
/-- **The principal nilpotent has degree two.** -/
theorem principalNilpotent_mem_rhoEigenspace :
    Pd.principalNilpotent ∈ rhoEigenspace Pd.torus (evalDegree k P.twoRho) 2 := by
  obtain ⟨ι, _, R, b, hev, hR, hRd⟩ := hdual
  obtain ⟨hco, -, -⟩ := P.toBorelTorus.cocharacter_data hG hev hR
  have := hGd.1
  have : Algebra.FiniteType k Hd := inferInstance
  refine finsum_induction (· ∈ rhoEigenspace Pd.torus (evalDegree k P.twoRho) 2) (zero_mem _)
    (fun _ _ => add_mem) fun α => ?_
  by_cases h0 : Pd.rootVector α = 0
  · rw [h0]
    exact zero_mem _
  obtain ⟨i, hi, rfl⟩ := hRd.image_support.ge ((Pd.rootVector_ne_zero_iff α).1 h0)
  refine Module.End.mem_eigenspace_iff.2 ?_
  have h := Pd.toBorelTorus.mem_weightSpace_iff_forall_lie.1 (Pd.rootVector_mem (R.flip.root i))
    (evalDegree k P.twoRho)
  rw [show evalDegree k P.twoRho (R.flip.root i) = 2 from
    (congrArg (Int.castAddHom k) (hco ⟨i, hi⟩).2).trans (by norm_num)] at h
  exact h

include hG hGd hdual in
/-- The centraliser lies in the sum of the parts of non-negative degree. -/
theorem principalCentralizer_le_iSup_rhoEigenspace :
    principalCentralizer Pd ≤
      ⨆ a : ℕ, rhoEigenspace Pd.torus (evalDegree k P.twoRho) (a : k) := by
  classical
  obtain ⟨ι, _, R, b, hev, hR, hRd⟩ := hdual
  have := hGd.1
  have : Algebra.FiniteType k Hd := inferInstance
  have := Fintype.ofFinite ι
  obtain ⟨_, ι₀, _, R₀, _, ⟨F₀⟩⟩ := SatakeCategory.exists_rootDecomposition_pinning hGd
    (show Pd.HasBasedRootDatum R.flip b.flip from hRd)
  obtain ⟨F⟩ := RootDecomposition.exists_ofHasBasedRootDatum F₀
    (show Pd.HasBasedRootDatum R.flip b.flip from hRd)
  obtain ⟨hco, -, -⟩ := P.toBorelTorus.cocharacter_data hG hev hR
  have hroot : ∀ i, evalDegree k P.twoRho (R.flip.root i) =
      twoRhoCheckMap k b.flip (R.flip.root i) := fun i => by
    rw [twoRhoCheckMap_root]
    obtain ⟨f, -, -, hf⟩ := b.flip.exists_root_eq_sum_int i
    rw [b.flip.height_eq_sum hf, hf, map_sum, Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_zsmul, show evalDegree k P.twoRho (R.flip.root j) = 2 from
      (congrArg (Int.castAddHom k) (hco ⟨j, hj⟩).2).trans (by norm_num)]
    push_cast
    rw [zsmul_eq_mul, mul_comm]
  have hlie : ∀ ξ : PointDerivation k Hd, ⁅torusLie Pd.torus (evalDegree k P.twoRho), ξ⁆ =
      ⁅torusLie Pd.torus (twoRhoCheckMap k b.flip), ξ⁆ := fun ξ => by
    obtain ⟨l, c, rfl⟩ := F.exists_eq_add_sum ξ
    rw [lie_add, lie_add, lie_torusLie_torusLie, lie_torusLie_torusLie, lie_sum, lie_sum]
    refine congrArg (0 + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [lie_smul, lie_smul, F.lie_torus, F.lie_torus, hroot]
  refine (centralizer_principalNilpotent_le hGd
    (show Pd.HasBasedRootDatum R.flip b.flip from hRd)).trans (iSup_le fun m ξ hξ => ?_)
  exact Submodule.mem_iSup_of_mem (2 * m)
    (Module.End.mem_eigenspace_iff.2 ((hlie ξ).trans (Module.End.mem_eigenspace_iff.1 hξ)))

include hG hGd hdual in
/-- **The centraliser is the sum of its parts of the natural degrees.** -/
theorem exists_sum_mem_principalCentralizer {ζ : PointDerivation k Hd}
    (hζ : ζ ∈ principalCentralizer Pd) :
    ∃ (s : Finset ℕ) (ξ : ℕ → PointDerivation k Hd), (∀ a ∈ s, ξ a ∈ principalCentralizer Pd ∧
      ξ a ∈ rhoEigenspace Pd.torus (evalDegree k P.twoRho) (a : k)) ∧ ζ = ∑ a ∈ s, ξ a := by
  classical
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1
    (principalCentralizer_le_iSup_rhoEigenspace hG hGd hdual hζ)
  refine ⟨f.support, f, fun a ha => ⟨?_, hf a⟩, hsum.symm⟩
  have he := principalNilpotent_mem_rhoEigenspace hG hGd hdual
  have hshift : ∀ a, ⁅Pd.principalNilpotent, f a⁆ ∈
      rhoEigenspace Pd.torus (evalDegree k P.twoRho) ((a + 2 : ℕ) : k) := fun a => by
    refine Module.End.mem_eigenspace_iff.2 ?_
    change ⁅torusLie Pd.torus (evalDegree k P.twoRho), ⁅Pd.principalNilpotent, f a⁆⁆ = _
    rw [leibniz_lie, show ⁅torusLie Pd.torus (evalDegree k P.twoRho), Pd.principalNilpotent⁆ = _
        from Module.End.mem_eigenspace_iff.1 he,
      show ⁅torusLie Pd.torus (evalDegree k P.twoRho), f a⁆ = _
        from Module.End.mem_eigenspace_iff.1 (hf a), smul_lie, lie_smul, ← add_smul,
      Nat.cast_add, Nat.cast_ofNat, add_comm]
  have h0 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1
    ((Module.End.eigenspaces_iSupIndep _).comp (Nat.cast_injective.comp
      (show Function.Injective fun a : ℕ => a + 2 from add_left_injective 2)))
    f.support (fun a => ⁅Pd.principalNilpotent, f a⁆) (fun a _ => hshift a) (by
      rw [← lie_sum]
      exact (congrArg _ hsum).trans (LinearMap.mem_ker.1 hζ)) a ha
  exact LinearMap.mem_ker.2 h0

end SatakePackage.SatakeTheory

end
