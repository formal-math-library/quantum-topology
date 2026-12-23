import Canon.Lemmas.MicrolocalSheaf.Assembly.InstanceTransfer
import Canon.Lemmas.MicrolocalSheaf.Assembly.PropagationTimeGraph
import Canon.Lemmas.MicrolocalSheaf.Assembly.Quantization
import Canon.Lemmas.MicrolocalSheaf.Transform.ModelEquivalence
import Canon.MicrolocalSheaf.SheafQuantization.Statements

/-!
# Proof of the sheaf quantisation theorem

The slice at time zero is an equivalence of classes of kernels, by fragmentation of the isotopy,
the equivalence of a model fragment and propagation; the derived categories may be chosen
arbitrarily.

## Main statements

* `MicrolocalSheaf.existsUnique_sheafQuantization_proved`.
-/

universe w w' u

open CategoryTheory TopologicalSpace Set TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

-- the instance that the statement picks, so that the two types agree term by term
attribute [local instance high] ContMDiffAdd.toIsManifold in
/-- Sheaf quantisation: a kernel of a homogeneous Hamiltonian isotopy exists and two kernels with
identifications at time zero are isomorphic by exactly one compatible isomorphism.

Route: Guillermou, Kashiwara and Schapira quantise small times by the sheaf of a domain bounded by
a hypersurface composed with the inverse of such a kernel, extend to all times by composition,
treat non-compactly supported isotopies by gluing, and get uniqueness from the inverse kernel and
propagation. Of the results they cite, non-characteristic deformation is
`TopCat.SheafComplex.resInjective_and_resSurjective_of_deformation`; propagation along the time is
`MicrolocalSheaf.exists_derivedInverseImage_projMap_iso`; the estimates of micro-supports of the
operations are `MicrolocalSheaf.microSupport_inverseImage_fst_subset`,
`MicrolocalSheaf.microSupport_cutClosed_inverseImage_fst_subset` and
`MicrolocalSheaf.exists_mem_microSupport_of_directImage_snd`; proper base change is
`TopCat.Sheaf.Microlocal.isIso_baseChange_app`; the micro-support of the constant sheaf on the
diagonal is `MicrolocalSheaf.microSupport_diagonalConstantSheaf_subset_conormalBundle`.

Departures: no composition or dual of general kernels is used, and of the estimates only the
cases that occur are proved: a projection, its cut-offs at a hypersurface, a proper projection and
changes of coordinates. The isotopy is written on each compact as a product of fragments supported
in charts (`MicrolocalSheaf.IsHomogeneousHamiltonianIsotopy.exists_composeFragments`). A fragment
acts by the transforms of its family of hypersurfaces, which are inverse to one another up to shift
(`MicrolocalSheaf.Transform.nonempty_unitCompositeIso`) and so give equivalences of classes cut
out by micro-supports (`MicrolocalSheaf.Transform.isEquivalenceOn_timeGraph_fragment`); these
glue with the complement of the chart (`MicrolocalSheaf.ChartFragment.isEquivalenceOn_timeGraph`)
and compose (`MicrolocalSheaf.isEquivalenceOn_composeFragments`). The slice at time zero is then an
equivalence of classes of kernels on each piece of an exhaustion
(`MicrolocalSheaf.SliceInput.isEquivalenceOn_kernelSlice`) and on the whole
(`MicrolocalSheaf.isEquivalenceOn_timeZeroSlice`, by
`TopCat.Sheaf.Microlocal.isEquivalenceOn_of_exhaustion`). Existence is its essential surjectivity,
and uniqueness its full faithfulness, once a locally bounded kernel is known to lie in these
classes (`MicrolocalSheaf.microClass_kernelInclusion_of_isLocallyBounded`), in place of composition
with the inverse kernel. The choice of derived categories is immaterial
(`MicrolocalSheaf.existsUnique_kernel_transfer`). -/
theorem existsUnique_sheafQuantization_proved {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (k : Type u) [Field k] (J : Opens ℝ) (hJ : (J : Set ℝ).OrdConnected)
    (h0 : (0 : ℝ) ∈ J)
    (Φ : ℝ → Manifold.CotangentBundle (𝓡 n) M → Manifold.CotangentBundle (𝓡 n) M)
    (hΦ : IsHomogeneousHamiltonianIsotopy (𝓡 n) (J : Set ℝ) Φ)
    [d : HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (M × M × J)))]
    [e : HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (M × M)))] :
    (∃ K : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (M × M × J))),
      IsLocallyBounded K ∧
        microSupport ((𝓡 n).prod ((𝓡 n).prod 𝓘(ℝ, ℝ))) K ⊆
          isotopyLagrangian (𝓡 n) J Φ ∪ {P | P.2 = 0} ∧
        Nonempty ((derivedInverseImage k (timeZeroSlice M J h0)).obj K ≅
          diagonalConstantSheaf k M)) ∧
      ∀ (K K' : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (M × M × J))))
        (α : (derivedInverseImage k (timeZeroSlice M J h0)).obj K ≅ diagonalConstantSheaf k M)
        (α' : (derivedInverseImage k (timeZeroSlice M J h0)).obj K' ≅ diagonalConstantSheaf k M),
        IsLocallyBounded K → IsLocallyBounded K' →
        microSupport ((𝓡 n).prod ((𝓡 n).prod 𝓘(ℝ, ℝ))) K ⊆
          isotopyLagrangian (𝓡 n) J Φ ∪ {P | P.2 = 0} →
        microSupport ((𝓡 n).prod ((𝓡 n).prod 𝓘(ℝ, ℝ))) K' ⊆
          isotopyLagrangian (𝓡 n) J Φ ∪ {P | P.2 = 0} →
        ∃! e : K ≅ K',
          (derivedInverseImage k (timeZeroSlice M J h0)).map e.hom ≫ α'.hom = α.hom := by
  let std : ∀ X : TopCat.{u}, HasDerivedCategory.{u + 1} (TopCat.Sheaf (ModuleCat.{u} k) X) :=
    fun _ ↦ HasDerivedCategory.standard _
  let stdMod : HasDerivedCategory.{u + 1} (ModuleCat.{u} k) := HasDerivedCategory.standard _
  refine existsUnique_kernel_transfer _ _ _ (std _) (std _) d e ?_
  let := std
  let := stdMod
  let L : EuclideanSpace ℝ (ULift.{u} (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Equiv.ulift
  exact exists_and_existsUnique_kernel k h0
    { model := fun _ ha ha0 σ _ hB ↦ Transform.isEquivalenceOn_timeGraph_fragment
        (R := k) (E := EuclideanSpace ℝ (ULift.{u} (Fin n)))
        (P := EuclideanSpace ℝ (ULift.{u} (Fin n)) × ℝ) ha ha0 σ hB
      propagation := fun U W σ _ B ↦ isEquivalenceOn_timeGraph_snd k σ B
      propagation_base := fun W ↦ isEquivalenceOn_timeGraph_snd k 0 (conormalDiagonal W) }
    L hJ hΦ

end MicrolocalSheaf
