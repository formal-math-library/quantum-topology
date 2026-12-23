/-
The components of an element of degree two in the Lie algebra of the Tannakian group.
-/
import Canon.Lemmas.Comodule.Tannaka.NaturalEndomorphism
import Canon.Lemmas.SatakeCategory.DualGroup.RootData

/-!
# Elements of degree two

Let `G = Spec H` have a root decomposition for the torus `φ`, with highest weights in the cone cut
out by independent forms `c` and lower weights in it minus the monoid of independent vectors `α`
of degree two. An element `ξ ∈ Lie G` that raises the degree of weights by two is the sum of its
components at the `α i`. For the Satake category `ξ` is the cup product with the Chern class of
the determinant line and the components are the vectors of the pinning.

## Main results

* `SatakeCategory.exists_torus_components`: the components of an element of degree two.
* `SatakeCategory.exists_simple_components`: only the `α i` occur.
-/

noncomputable section

open CategoryTheory HopfAlgebra RootPairing Set

universe u

namespace SatakeCategory

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [DecidableEq X] (φ : H →ₐc[k] AddMonoidAlgebra k X)

omit [IsAlgClosed k] in
/-- An element of the Lie algebra that raises a degree on weights by two is the sum of its
components, whose weights have degree two. -/
theorem exists_torus_components (ξ : PointDerivation k H) (deg : X →+ ℤ)
    (hξ : ∀ (M : FDComod k H) (χ : X), ∀ v ∈ FDComod.weightSpace φ M χ,
      M.lieAction ξ v ∈ ⨆ (ψ : X) (_ : deg ψ = deg χ + 2), FDComod.weightSpace φ M ψ) :
    ∃ f : X →₀ PointDerivation k H, (∀ γ, ∀ l : X →+ k, ⁅torusLie φ l, f γ⁆ = l γ • f γ) ∧
      (f.sum fun _ m => m) = ξ ∧ (∀ γ, deg γ ≠ 2 → f γ = 0) ∧
      ∀ (M : FDComod k H) (χ ψ : X), ∀ v ∈ FDComod.weightSpace φ M χ,
        FDComod.act (FDComod.weightFunctional φ ψ) M (M.lieAction ξ v) =
          M.lieAction (f (ψ - χ)) v := by
  obtain ⟨f, hf, hsum⟩ := exists_finsupp_torusWeight φ ξ
  have hmem : ∀ γ (M : FDComod k H) (χ : X), ∀ v ∈ FDComod.weightSpace φ M χ,
      M.lieAction (f γ) v ∈ FDComod.weightSpace φ M (χ + γ) := fun γ M χ v hv =>
    M.mem_weightSpace_of_forall_torusLie fun l => by
      rw [TriangularFrame.lieAction_torusLie_apply M l (hf γ l) hv, map_add]
  have hproj : ∀ (M : FDComod k H) (χ ψ : X), ∀ v ∈ FDComod.weightSpace φ M χ,
      FDComod.act (FDComod.weightFunctional φ ψ) M (M.lieAction ξ v) =
        M.lieAction (f (ψ - χ)) v := by
    intro M χ ψ v hv
    rw [← hsum, Finsupp.sum, map_sum, LinearMap.sum_apply, map_sum]
    simp only [FDComod.act_weightFunctional_eq φ M (hmem _ M χ v hv),
      ← eq_sub_iff_add_eq', Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [Finsupp.notMem_support_iff.1 h, map_zero, LinearMap.zero_apply]
  refine ⟨f, hf, hsum, fun γ hγ => PointDerivation.ext fun a =>
    LinearMap.congr_fun (FDComod.act_injective fun M => ?_) a, hproj⟩
  have hle : (⊤ : Submodule k M) ≤ LinearMap.ker (M.lieAction (f γ)) := by
    rw [← FDComod.iSup_weightSpace φ M]
    refine iSup_le fun χ v hv => ?_
    have hker : (⨆ (ψ : X) (_ : deg ψ = deg χ + 2), FDComod.weightSpace φ M ψ) ≤
        LinearMap.ker (FDComod.act (FDComod.weightFunctional φ (χ + γ)) M) :=
      iSup₂_le fun ψ hψ w hw => by
        rw [LinearMap.mem_ker, FDComod.act_weightFunctional_eq φ M hw, if_neg fun h => hγ ?_]
        rw [h, map_add] at hψ
        omega
    have h := hproj M χ (χ + γ) v hv
    rw [add_sub_cancel_left] at h
    exact h.symm.trans (hker (hξ M χ v hv))
  rw [← FDComod.lieAction_apply, ← FDComod.lieAction_apply, map_zero]
  exact LinearMap.ext fun v => hle Submodule.mem_top

variable {ι Y : Type u} [Finite ι] [AddCommGroup Y] {R : RootDatum ι X Y}
  {I : Type*} [Fintype I] {α : I → X} {c : I → Module.Dual ℤ X} {L : X → FDComod k H}

omit [IsAlgClosed k] in
/-- An element of degree two is the sum of components at the vectors `α i`, none of which is zero
if each is seen on some representation. -/
theorem exists_simple_components (F : RootDecomposition φ R) (hα : LinearIndependent ℤ α)
    (hc : LinearIndependent ℤ c)
    (htop : ∀ μ, (∀ i, 0 ≤ c i μ) → FDComod.weightSpace φ (L μ) μ ≠ ⊥)
    (hle : ∀ μ, (∀ i, 0 ≤ c i μ) → ∀ χ, FDComod.weightSpace φ (L μ) χ ≠ ⊥ →
      μ - χ ∈ AddSubmonoid.closure (range α))
    (ξ : PointDerivation k H) (deg : X →+ ℤ) (hdeg : ∀ i, deg (α i) = 2)
    (hξ : ∀ (M : FDComod k H) (χ : X), ∀ v ∈ FDComod.weightSpace φ M χ,
      M.lieAction ξ v ∈ ⨆ (ψ : X) (_ : deg ψ = deg χ + 2), FDComod.weightSpace φ M ψ)
    (hne : ∀ i, ∃ (M : FDComod k H) (χ : X) (v : M), v ∈ FDComod.weightSpace φ M χ ∧
      FDComod.act (FDComod.weightFunctional φ (χ + α i)) M (M.lieAction ξ v) ≠ 0) :
    ∃ e : I → PointDerivation k H, (∀ i, e i ≠ 0) ∧
      (∀ i l, ⁅torusLie φ l, e i⁆ = l (α i) • e i) ∧ ξ = ∑ i, e i := by
  classical
  obtain ⟨f, hf, hsum, hf0, hproj⟩ := exists_torus_components φ ξ deg hξ
  refine ⟨fun i => f (α i), fun i h0 => ?_, fun i => hf (α i), ?_⟩
  · obtain ⟨M, χ, v, hv, hne⟩ := hne i
    rw [hproj M χ _ v hv, add_sub_cancel_left, show f (α i) = 0 from h0, map_zero] at hne
    exact hne rfl
  have hsupp : ∀ γ, f γ ≠ 0 → ∃ i, α i = γ := by
    intro γ hγ
    have hdegγ : deg γ = 2 := of_not_not fun h => hγ (hf0 γ h)
    have hγ0 : γ ≠ 0 := fun h => by simp [h] at hdegγ
    rcases F.eigen_cases hγ (hf γ) with ⟨h, -⟩ | ⟨j, rfl, -⟩
    · exact absurd h hγ0
    have hmem : R.root j ∈ AddSubmonoid.closure (range α) := by
      refine (root_mem_or_neg_mem (D := {x | ∀ i, 0 ≤ c i x}) F htop hle
        (closure_dominant_eq_top hc) j).resolve_right fun h => ?_
      obtain ⟨n, hn⟩ := RootDatum.exists_nat_combination h
      have h2 := congrArg deg hn
      simp only [map_neg, hdegγ, map_sum, map_zsmul, hdeg, smul_eq_mul] at h2
      have : 0 ≤ ∑ i, (n i : ℤ) * 2 := Finset.sum_nonneg fun i _ => by positivity
      omega
    obtain ⟨n, hn⟩ := RootDatum.exists_nat_combination hmem
    have h2 := congrArg deg hn
    simp only [hdegγ, map_sum, map_zsmul, hdeg, smul_eq_mul, ← Finset.sum_mul] at h2
    have h1 : ∑ i, (n i : ℤ) = 1 := by omega
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i, (n i : ℤ) ≠ 0)
    have hz : ∀ l ≠ i, n l = 0 := fun l hl => by
      have h3 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {l, i})
        fun x _ _ => Int.natCast_nonneg (n x)
      rw [Finset.sum_pair hl, h1] at h3
      omega
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [hz l hl]) (by simp)] at h1 hn
    exact ⟨i, by rw [hn, h1, one_smul]⟩
  rw [← hsum, Finsupp.sum, ← Finset.sum_image (g := α) (f := fun γ => f γ)
    fun _ _ _ _ h => hα.injective h]
  refine Finset.sum_subset (fun γ hγ => ?_) fun γ _ hγ => Finsupp.notMem_support_iff.1 hγ
  obtain ⟨i, rfl⟩ := hsupp γ (Finsupp.mem_support_iff.1 hγ)
  exact Finset.mem_image_of_mem α (Finset.mem_univ i)

end SatakeCategory
