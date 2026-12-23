/-
The Tannakian group with its element of degree two is the pinned dual group.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Isomorphism.Pinning
import Canon.Lemmas.Comodule.Tannaka.NaturalEndomorphism
import Canon.Lemmas.SatakeCategory.DualGroup.RootData

/-!
# The comparison with the pinned dual group

Let `G = Spec H` be connected reductive with a torus `φ`, with irreducible representations indexed
by highest weights in the dominant cone of a pinned group `(Spec Hd, Pd)` on the same lattice, and
`ξ ∈ Lie G` an element that raises a degree on weights by two, the simple roots of `Pd` having
degree two. If every simple root of `Pd` occurs among the components of `ξ`, then exactly the
simple roots occur, and `G` is isomorphic to the pinned group by an isomorphism that is the
identity on the tori and takes the sum of the pinning vectors to `ξ`. For the Satake category `ξ`
is the cup product with the Chern class of the determinant line.

## Main results

* `SatakeCategory.exists_torus_components`: the components of an element of degree two.
* `SatakeCategory.exists_bialgEquiv_pinned`: the isomorphism.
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

variable [Module.Finite ℤ X] [ConnectedSpace (PrimeSpectrum H)] {ι Y : Type u} [Finite ι]
  [AddCommGroup Y] {R : RootDatum ι X Y} [R.IsReduced]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] (Pd : Pinning k Hd X) {ι' Y' : Type u} [Fintype ι']
  [AddCommGroup Y'] {Rd : RootDatum ι' X Y'} [Rd.IsReduced] {b : Rd.Base}
  {ι₀ Y₀ : Type u} [Finite ι₀] [AddCommGroup Y₀] {R₀ : RootDatum ι₀ X Y₀} [R₀.IsReduced]

/-- **Recognition of the pinned dual group.** A connected reductive group whose irreducible
representations have the weights of those of a pinned group, with an element of the Lie algebra
of degree two all of whose simple components occur, is that pinned group. -/
theorem exists_bialgEquiv_pinned (hH : IsReductive k H) (hHd : IsReductive k Hd)
    (F : RootDecomposition φ R) (Fd : RootDecomposition Pd.torus R₀)
    (hPd : Pd.HasBasedRootDatum Rd b) (L : X → FDComod k H)
    (htop : ∀ μ, (∀ i : b.support, 0 ≤ Rd.coroot' i μ) → FDComod.weightSpace φ (L μ) μ ≠ ⊥)
    (hle : ∀ μ, (∀ i : b.support, 0 ≤ Rd.coroot' i μ) → ∀ χ,
      FDComod.weightSpace φ (L μ) χ ≠ ⊥ →
        μ - χ ∈ AddSubmonoid.closure (range fun i : b.support => Rd.root i))
    (hsimple : ∀ μ, (∀ i : b.support, 0 ≤ Rd.coroot' i μ) → Simple (L μ))
    (hall : ∀ Z : FDComod k H, Simple Z →
      ∃ μ, (∀ i : b.support, 0 ≤ Rd.coroot' i μ) ∧ Nonempty (Z ≅ L μ))
    (ξ : PointDerivation k H) (deg : X →+ ℤ) (hdeg : ∀ i : b.support, deg (Rd.root i) = 2)
    (hξ : ∀ (M : FDComod k H) (χ : X), ∀ v ∈ FDComod.weightSpace φ M χ,
      M.lieAction ξ v ∈ ⨆ (ψ : X) (_ : deg ψ = deg χ + 2), FDComod.weightSpace φ M ψ)
    (hne : ∀ i : b.support, ∃ (M : FDComod k H) (χ : X) (v : M),
      v ∈ FDComod.weightSpace φ M χ ∧
        FDComod.act (FDComod.weightFunctional φ (χ + Rd.root i)) M (M.lieAction ξ v) ≠ 0) :
    ∃ Φ : Hd ≃ₐc[k] H, (∀ a, φ (Φ a) = Pd.torus a) ∧
      ∀ a, PointDerivation.toForm k H ξ (Φ a) =
        ∑ i : b.support, PointDerivation.toForm k Hd (Pd.rootVector (Rd.root i)) a := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨f, hf, hsum, hf0, hproj⟩ := exists_torus_components φ ξ deg hξ
  let α : b.support → X := fun i => Rd.root i
  let c : b.support → Module.Dual ℤ X := fun i => Rd.coroot' i
  have hα : LinearIndependent ℤ α := b.linearIndepOn_root
  have hc : LinearIndependent ℤ c :=
    b.linearIndepOn_coroot.linearIndependent.map' Rd.flip.toLinearMap
      (LinearMap.ker_eq_bot.2 Rd.flip.toPerfPair.injective)
  have hfne : ∀ i, f (α i) ≠ 0 := fun i h0 => by
    obtain ⟨M, χ, v, hv, hne⟩ := hne i
    rw [hproj M χ _ v hv, add_sub_cancel_left, h0, map_zero] at hne
    exact hne rfl
  have hC : ∀ x ∈ AddSubmonoid.closure (range α), -x ∈ AddSubmonoid.closure (range α) → x = 0 :=
    fun x hx hx' => eq_zero_of_mem_closure_of_neg_mem hα hx hx'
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
    simp only [hdegγ, map_sum, map_zsmul, α, hdeg, smul_eq_mul, ← Finset.sum_mul] at h2
    have h1 : ∑ i, (n i : ℤ) = 1 := by omega
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i, (n i : ℤ) ≠ 0)
    have hz : ∀ l ≠ i, n l = 0 := fun l hl => by
      have h3 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {l, i})
        fun x _ _ => Int.natCast_nonneg (n x)
      rw [Finset.sum_pair hl, h1] at h3
      omega
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [hz l hl]) (by simp)] at h1 hn
    exact ⟨i, by rw [hn, h1, one_smul]⟩
  obtain ⟨bH, -, e, he, he'⟩ := exists_base_equiv F (α := α) (c := c) hα hc
    (fun i => (Rd.root_coroot'_eq_pairing _ _).trans (Rd.pairing_same i))
    (fun i j hij => (Rd.root_coroot'_eq_pairing _ _).trans_le <| by
      have h := b.pairingIn_le_zero_of_ne (i := (j : ι')) (j := (i : ι'))
        (fun h => hij (Subtype.ext h.symm)) j.2 i.2
      rwa [← Rd.algebraMap_pairingIn ℤ, Algebra.algebraMap_self, RingHom.id_apply])
    htop hle hsimple hall (fun i => ⟨f (α i), hfne i, hf (α i)⟩)
  obtain ⟨T, hT, -⟩ := F.exists_triangularFrame bH (fun j => f (R.root j))
    (fun j l => hf _ l) fun j => by
      obtain ⟨i, rfl⟩ := e.surjective j
      rw [he]
      exact hfne i
  obtain ⟨T', hT', -⟩ := Pd.exists_triangularFrame_borel Fd hPd
  obtain ⟨Φ, ⟨ht, hΦe, -⟩, -⟩ := T.existsUnique_bialgEquiv T' (AddEquiv.refl X) e
    (fun i => (he i).symm) (fun i x => LinearMap.congr_fun (he' i) x) hH hHd
  refine ⟨Φ, fun a => ?_, fun a => ?_⟩
  · refine DFunLike.congr_fun (eq_of_forall_characterForm_eq (φ := φ.comp (Φ : Hd →ₐc[k] H))
      (ψ := Pd.torus) fun l a => ?_) a
    exact ht l a
  · have hξsum : ξ = ∑ i, f (α i) := by
      rw [← hsum, Finsupp.sum, ← Finset.sum_image (g := α) (f := fun γ => f γ)
        fun _ _ _ _ h => hα.injective h]
      refine Finset.sum_subset (fun γ hγ => ?_) fun γ _ hγ => Finsupp.notMem_support_iff.1 hγ
      obtain ⟨i, rfl⟩ := hsupp γ (Finsupp.mem_support_iff.1 hγ)
      exact Finset.mem_image_of_mem α (Finset.mem_univ i)
    rw [hξsum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := hΦe i a
    rw [hT, hT'] at h
    simp only [he] at h
    exact h

end SatakeCategory
