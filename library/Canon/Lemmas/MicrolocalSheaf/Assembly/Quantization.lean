import Canon.Lemmas.MicrolocalSheaf.Assembly.KernelExhaustion
import Canon.Lemmas.MicrolocalSheaf.Assembly.KernelBounds

/-!
# Existence and uniqueness of the kernel of an isotopy

The kernel of the identity lies in the classes of the conormal of the diagonal on an exhaustion,
and every kernel of an isotopy lies in the classes of the isotopy. The equivalence of these
classes by the slice at time zero thus gives a kernel and exactly one isomorphism between any two.

## Main statements

* `MicrolocalSheaf.exists_and_existsUnique_kernel`.
-/

universe w w' u

open CategoryTheory TopologicalSpace Set TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  (k : Type u) [Field k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} k)]
  {E₀ : Type u} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {J : Opens ℝ} (h0 : (0 : ℝ) ∈ J)
  {Φ : ℝ → Manifold.CotangentBundle (𝓡 n) M → Manifold.CotangentBundle (𝓡 n) M}

/-- A kernel of an isotopy exists and two of them are isomorphic by exactly one isomorphism over
their identifications at time zero. -/
theorem exists_and_existsUnique_kernel (inp : SliceInput (n := n) (M := M) k E₀)
    (L : E₀ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (hJ : (J : Set ℝ).OrdConnected)
    (hΦ : IsHomogeneousHamiltonianIsotopy (𝓡 n) (J : Set ℝ) Φ) :
    (∃ K : SheafDerived k (TopCat.of (M × M × J)),
      IsLocallyBounded K ∧
        microSupport ((𝓡 n).prod ((𝓡 n).prod 𝓘(ℝ, ℝ))) K ⊆
          isotopyLagrangian (𝓡 n) J Φ ∪ {P | P.2 = 0} ∧
        Nonempty ((derivedInverseImage k (timeZeroSlice M J h0)).obj K ≅
          diagonalConstantSheaf k M)) ∧
      ∀ (K K' : SheafDerived k (TopCat.of (M × M × J)))
        (α : (derivedInverseImage k (timeZeroSlice M J h0)).obj K ≅ diagonalConstantSheaf k M)
        (α' : (derivedInverseImage k (timeZeroSlice M J h0)).obj K' ≅ diagonalConstantSheaf k M),
        IsLocallyBounded K → IsLocallyBounded K' →
        microSupport ((𝓡 n).prod ((𝓡 n).prod 𝓘(ℝ, ℝ))) K ⊆
          isotopyLagrangian (𝓡 n) J Φ ∪ {P | P.2 = 0} →
        microSupport ((𝓡 n).prod ((𝓡 n).prod 𝓘(ℝ, ℝ))) K' ⊆
          isotopyLagrangian (𝓡 n) J Φ ∪ {P | P.2 = 0} →
        ∃! e : K ≅ K',
          (derivedInverseImage k (timeZeroSlice M J h0)).map e.hom ≫ α'.hom = α.hom := by
  obtain ⟨W, C, hW, hWcov, hC, hboxes⟩ := exists_boxExhaustion (n := n) M
  obtain ⟨a, b, ha, hb, hab, hcov⟩ := exists_intervalExhaustion hJ h0
  let T : ℕ → Opens ℝ := fun i ↦ ⟨Ioo (a i) (b i), isOpen_Ioo⟩
  have hTJ : ∀ i, T i ≤ J := fun i t ht ↦ (hab i).2.2 (Ioo_subset_Icc_self ht)
  have hTm : Monotone T := fun i j hij t ht ↦
    ⟨(ha hij).trans_lt ht.1, ht.2.trans_le (hb hij)⟩
  have hcov' : ∀ z : M × M × J, ∃ i, z.2.1 ∈ W i ∧ (z.2.2 : ℝ) ∈ T i := fun z ↦ by
    obtain ⟨i, hi⟩ := hWcov z.2.1
    obtain ⟨j, hj⟩ := hcov z.2.2 z.2.2.2
    exact ⟨max i j, hW (le_max_left i j) hi, hTm (le_max_right i j) hj⟩
  have hF : (derivedPullback k (timeZeroSlice M J h0)).IsEquivalenceOn
      (kernelClass (Φ := Φ) k W T hTJ) (diagonalClass (n := n) k W) :=
    isEquivalenceOn_timeZeroSlice k hΦ inp L h0 hW hWcov hC hboxes (fun i ↦ rfl) hab hTJ hTm hcov
  refine ⟨?_, fun K K' α α' hK hK' hs hs' ↦ ?_⟩
  · obtain ⟨K, hK, hα⟩ := hF.exists_obj (diagonalConstantSheaf k M) fun i ↦
      microClass_parameterInclusion_diagonalConstantSheaf (W i)
    exact ⟨K, (isLocallyBounded_and_subset_of_kernelClass k hcov' hK).1,
      (isLocallyBounded_and_subset_of_kernelClass k hcov' hK).2, hα⟩
  · exact existsUnique_iso_of_isEquivalenceOn hF
      (fun i ↦ microClass_kernelInclusion_of_isLocallyBounded hΦ h0 (hC i).1 (hC i).2 (hTJ i)
        ordConnected_Ioo ⟨(hab i).1, (hab i).2.1⟩ isCompact_Icc Ioo_subset_Icc_self (hab i).2.2
        hK hs α)
      (fun i ↦ microClass_kernelInclusion_of_isLocallyBounded hΦ h0 (hC i).1 (hC i).2 (hTJ i)
        ordConnected_Ioo ⟨(hab i).1, (hab i).2.1⟩ isCompact_Icc Ioo_subset_Icc_self (hab i).2.2
        hK' hs' α') α α'

end MicrolocalSheaf
