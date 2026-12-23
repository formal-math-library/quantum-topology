/-
Lowest vectors in the representations of a reductive group.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.FrameDecomposition
import Canon.Lemmas.StatementNotions.AzumayaFibre.Central
import Canon.Lemmas.StatementNotions.CommutingPairs.Frame
import Canon.Lemmas.QuantumGroup.DCK.LatticeForm
import Canon.Lemmas.QuantumGroup.DCK.StraightenPos
import Canon.Lemmas.RootDatum.HighestWeight.RootVectors
import Canon.Lemmas.RootSystem.LongestLength

/-!
# Lowest vectors of a reductive group

A connected reductive group has for every dominant weight `x` a representation with a lowest vector
of weight `-x`.  If `x` is regular, then the tangent vectors of the positive roots do not kill it:
the tangent vector of the opposite root leads back to it.

## Main results

* `StatementNotions.GenusOne.exists_lowest_weight`: the representations.
* `StatementNotions.GenusOne.exists_lowest_classical`: the tangent vectors.
-/

open ChainFactorization QuantumGroup ReductiveDatum envelopingAlgebra
open FurtherNotions.QuantumGroup.CartanDatum FurtherNotions.QuantumGroup.ReductiveDatum
open ShortProofs.GoodLocus StatementNotions.CommutingPairs
open HopfAlgebra (PointDerivation torusLie RootDecomposition)
open RootPairing.Base (WeightRep)

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ}

/-- Brackets of tangent vectors act on representations by commutators. -/
theorem toForm_lie_coeff {ξ η : PointDerivation ℂ (ClassicalFunctions G)} {V : ClassicalRep G ℂ}
    [Module.Finite ℂ V.V] {a b : Module.End ℂ V.V}
    (ha : ∀ v χ, PointDerivation.toForm ℂ _ ξ (ClassicalFunctions.coeff V v χ) = χ (a v))
    (hb : ∀ v χ, PointDerivation.toForm ℂ _ η (ClassicalFunctions.coeff V v χ) = χ (b v))
    (v : V.V) (χ : Module.Dual ℂ V.V) : PointDerivation.toForm ℂ _ ⁅ξ, η⁆
      (ClassicalFunctions.coeff V v χ) = χ (a (b v)) - χ (b (a v)) :=
  (PointDerivation.toForm_lie ..).trans (congrArg₂ _
    (AzumayaFibre.convMul_apply_coeff ha hb v χ) (AzumayaFibre.convMul_apply_coeff hb ha v χ))

variable [DecidableEq I]

/-- **Lowest vectors**: for every dominant weight `x` some representation has a lowest vector of
weight `-x`. -/
theorem exists_lowest_weight {x : Λ} (hx : ∀ i, 0 ≤ G.coroot i x) :
    ∃ (V : ClassicalRep G ℂ) (_ : Module.Finite ℂ V.V) (v : V.V) (ψ : Module.Dual ℂ V.V),
      v ∈ weightSpace G ℂ V.ρ (-x) ∧ (∀ i, V.ρ (ι G ℂ (lieAlgebra.f G ℂ i)) v = 0) ∧
      (∀ i, ψ ∘ₗ V.ρ (ι G ℂ (lieAlgebra.e G ℂ i)) = 0) ∧
      (∀ y ≠ -x, ∀ u ∈ weightSpace G ℂ V.ρ y, ψ u = 0) ∧ ψ v = 1 ∧
      ∀ β, (base G).IsPos β → weightSpace G ℂ V.ρ (-x - (rootDatum G).root β) = ⊥ := by
  classical
  have : Fintype G.cartan.roots := G.isFiniteType.finite_roots.fintype
  have hl : ∀ i ∈ (base G).support, 0 ≤ (rootDatum G).coroot' i x := fun i hi ↦ by
    obtain ⟨j, hj⟩ := (simpleEquiv G).surjective ⟨i, hi⟩
    have h : (rootDatum G).coroot i = (G.coroot j).toIntLinearMap := by
      rw [← coroot_simpleEquiv, hj]
    exact (hx j).trans_eq (LinearMap.congr_fun h x).symm
  have := (base G).finiteDimensional_highestSubmodule ℂ hl
  set σ := WeightRep.restrict (RootPairing.Base.isStable_highestSubmodule ℂ (base G) x)
  have hσ : σ.IsSimple := (base G).isSimple_highestSubmodule hl
  have hv := (base G).isSingular_highestSubmodule (k := ℂ) x
  have hv0 : (⟨Finsupp.single [] 1, Submodule.subset_span ⟨[], rfl⟩⟩ :
      (base G).highestSubmodule ℂ x) ≠ 0 := fun h => by
    simpa using DFunLike.congr_fun (congrArg Subtype.val h) []
  obtain ⟨c, hcv, hc, hcf⟩ := WeightRep.exists_topForm hσ hv hv0
  obtain ⟨ρ, hρ⟩ := exists_comp_presentation_eq σ.opposite.isWeighted_toModule
  have hw (y : Λ) : weightSpace G ℂ ρ y = σ.wt (-y) := by
    ext v
    rw [← mem_weightVectors_iff hρ, WeightRep.weightVectors_toModule]
    rfl
  have hE (i : I) : ρ (ι G ℂ (lieAlgebra.e G ℂ i)) = σ.f (simpleEquiv G i) := by
    have h := presentation_genE G (simpleEquiv G i)
    rw [Equiv.symm_apply_apply] at h
    exact (congrArg ρ h).symm.trans ((AlgHom.congr_fun hρ _).trans (WeightRep.toModule_genE ..))
  have hF (i : I) : ρ (ι G ℂ (lieAlgebra.f G ℂ i)) = σ.e (simpleEquiv G i) := by
    have h := presentation_genF G (simpleEquiv G i)
    rw [Equiv.symm_apply_apply] at h
    exact (congrArg ρ h).symm.trans ((AlgHom.congr_fun hρ _).trans (WeightRep.toModule_genF ..))
  have hG : ⨆ y : Λ, weightSpace G ℂ ρ y = ⊤ := (iSup_congr hw).trans σ.opposite.iSup_wt
  refine ⟨toClassicalRep G { V := σ.opposite.toModule.V, ρ := ρ } hG, this, _, c,
    (hw _).ge ?_, fun i => ?_, fun i => ?_, fun y hy u hu => ?_, hcv, fun β hβ => (hw _).trans ?_⟩
  · rw [neg_neg]
    exact hv.mem
  · exact (LinearMap.congr_fun (hF i) _).trans (hv.e_eq_zero _)
  · exact LinearMap.ext fun u => (congrArg c (LinearMap.congr_fun (hE i) u)).trans (hcf _ u)
  · exact hc (-y) (fun h => hy (neg_eq_iff_eq_neg.1 h)) u ((hw y).le hu)
  · obtain ⟨i, w, hiw⟩ := (base G).exists_rootSum_eq_root hβ
    have h1 := (base G).rootSum_height (i :: w)
    rw [hiw, List.length_cons] at h1
    rw [neg_sub, sub_neg_eq_add]
    by_contra h
    have h2 := hσ.height_lt hv hv0 h (mt add_eq_right.1 ((rootDatum G).ne_zero β))
    simp only [WeightRep.height, map_add, LinearMap.add_apply] at h2
    omega

variable {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}
  (hφ₀ : ∀ M (hM : isGroupRep G M) (ψ : Module.Dual ℂ M.V) (x : Λ), ∀ v ∈ weightSpace G ℂ M.ρ x,
    φ₀ (coeffAt hM ψ v) = AddMonoidAlgebra.single x (ψ v))
include hφ₀

omit [DecidableEq I] in
/-- The Lie algebra of the torus acts on a weight space by the weight. -/
theorem toForm_torusLie_coeff (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (l : Λ →+ ℂ) {y : Λ}
    {v : V.V} (hv : v ∈ weightSpace G ℂ V.ρ y) (χ : Module.Dual ℂ V.V) :
    PointDerivation.toForm ℂ _ (torusLie φ₀ l) (ClassicalFunctions.coeff V v χ) = χ (l y • v) := by
  let M : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ) := { V := V.V, ρ := V.ρ }
  have hM : isGroupRep G M := isGroupRep_of_classicalRep G V
  have h : φ₀ (ClassicalFunctions.coeff V v χ) = AddMonoidAlgebra.single y (χ v) :=
    hφ₀ M hM χ y v hv
  rw [HopfAlgebra.toForm_torusLie, h, HopfAlgebra.characterForm_single, map_smul, smul_eq_mul,
    mul_comm]

/-- The tangent vector of a root moves the weight spaces by the root. -/
theorem exists_rootVec_apply (F : RootDecomposition φ₀ (rootDatum G)) (V : ClassicalRep G ℂ)
    [Module.Finite ℂ V.V] (β : G.cartan.roots) : ∃ a : Module.End ℂ V.V,
      (∀ v χ, PointDerivation.toForm ℂ _ (F.rootVec β) (ClassicalFunctions.coeff V v χ) =
        χ (a v)) ∧
      ∀ y, ∀ v ∈ weightSpace G ℂ V.ρ y, a v ∈ weightSpace G ℂ V.ρ (y + (rootDatum G).root β) := by
  obtain ⟨u, hu⟩ := AzumayaFibre.exists_apply_coeff_eq
    (PointDerivation.toForm ℂ _ (F.rootVec β)) V
  refine ⟨V.ρ u, hu, fun y v hv => mem_weightSpace.2 fun μ => ?_⟩
  let l : Λ →+ ℂ := (Int.castAddHom ℂ).comp μ
  have ht (v : V.V) (χ : Module.Dual ℂ V.V) : PointDerivation.toForm ℂ _ (torusLie φ₀ l)
      (ClassicalFunctions.coeff V v χ) = χ (V.ρ (ι G ℂ (lieAlgebra.h G ℂ μ)) v) := by
    have h : ⨆ x, weightSpace G ℂ V.ρ x ≤ LinearMap.eqLocus
        (PointDerivation.toForm ℂ _ (torusLie φ₀ l) ∘ₗ
          coeffAt (M := { V := V.V, ρ := V.ρ }) (isGroupRep_of_classicalRep G V) χ)
        (χ ∘ₗ V.ρ (ι G ℂ (lieAlgebra.h G ℂ μ))) := iSup_le fun x v hv =>
      (toForm_torusLie_coeff hφ₀ V l hv χ).trans (congrArg χ (mem_weightSpace.1 hv μ).symm)
    exact h (V.iSup_weightSpace.ge Submodule.mem_top)
  refine Module.eval_apply_injective ℂ (LinearMap.ext fun χ => ?_)
  have h := toForm_lie_coeff ht hu v χ
  rw [F.lie_torus, map_smul, LinearMap.smul_apply, hu, mem_weightSpace.1 hv, map_smul, map_smul,
    eq_sub_iff_add_eq'] at h
  rw [Module.Dual.eval_apply, Module.Dual.eval_apply, ← h, map_add, Int.cast_add, map_smul,
    add_smul]
  rfl

/-- The tangent vectors of a root and of its negative do not kill a lowest vector. -/
theorem exists_tangent_ne_zero (F : RootDecomposition φ₀ (rootDatum G)) (V : ClassicalRep G ℂ)
    [Module.Finite ℂ V.V] {x : Λ} {v : V.V} (hv : v ∈ weightSpace G ℂ V.ρ (-x))
    {ψ : Module.Dual ℂ V.V} (hψ : ψ v = 1) {β : G.cartan.roots}
    (hβ : weightSpace G ℂ V.ρ (-x - (rootDatum G).root β) = ⊥)
    (hx : (rootDatum G).coroot' β x ≠ 0) : ∃ D D' : ClassicalFunctions G →ₗ[ℂ] ℂ,
      (∀ a b, D (a * b) = Coalgebra.counit (R := ℂ) a * D b + Coalgebra.counit (R := ℂ) b * D a) ∧
      (∀ a b, D' (a * b) =
        Coalgebra.counit (R := ℂ) a * D' b + Coalgebra.counit (R := ℂ) b * D' a) ∧
      ∃ u ∈ weightSpace G ℂ V.ρ ((rootDatum G).root β - x),
        (∀ χ, D (ClassicalFunctions.coeff V v χ) = χ u) ∧
          D' (ClassicalFunctions.coeff V u ψ) ≠ 0 := by
  obtain ⟨a, ha, haw⟩ := exists_rootVec_apply hφ₀ F V β
  obtain ⟨a', ha', haw'⟩ := exists_rootVec_apply hφ₀ F V ((rootDatum G).reflectionPerm β β)
  refine ⟨PointDerivation.toForm ℂ _ (F.rootVec β),
    PointDerivation.toForm ℂ _ (F.rootVec ((rootDatum G).reflectionPerm β β)),
    fun f g => by rw [PointDerivation.toForm_mul, mul_comm (PointDerivation.toForm _ _ _ f)],
    fun f g => by rw [PointDerivation.toForm_mul, mul_comm (PointDerivation.toForm _ _ _ f)],
    a v, ?_, ha v, ?_⟩
  · rw [← neg_add_eq_sub]
    exact haw _ v hv
  · have h0 := haw' _ v hv
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, ← sub_eq_add_neg, hβ,
      Submodule.mem_bot] at h0
    have h := toForm_lie_coeff ha ha' v ψ
    rw [F.lie_neg, toForm_torusLie_coeff hφ₀ V _ hv, h0, map_zero, map_zero, zero_sub, map_smul,
      hψ, HopfAlgebra.corootMap_apply, map_neg] at h
    rw [ha']
    intro h'
    rw [h', neg_zero, smul_eq_mul, mul_one, Int.cast_eq_zero, neg_eq_zero] at h
    exact hx h

omit hφ₀

/-- The root of a position of a longest word is positive. -/
theorem exists_isPos_root_eq {w : List I} (hw : G.cartan.IsLongestWord w) (r : Fin w.length) :
    ∃ β, (base G).IsPos β ∧ (rootDatum G).root β =
      Uq.rootSum G.weightDatum (G.cartan.wordWeight w (Pi.single r 1)) := by
  have h := CartanDatum.IsReducedWord.coe_wordRoot_mem_positiveRoots G.cartan hw.1 r
  refine ⟨⟨_, h.1⟩, (IsFiniteType.isPos_baseOf_iff ..).2 h, ?_⟩
  rw [CartanDatum.wordWeight_apply, Finset.sum_eq_single r (fun s _ hs => by
    rw [Pi.single_eq_of_ne hs, zero_smul]) fun h => absurd (Finset.mem_univ r) h,
    Pi.single_eq_same, one_smul]
  exact (Finsupp.sum_fintype (G.cartan.wordRoot w r) (fun i n => n • G.root i)
    fun i => zero_smul ℤ _).symm

/-- The coroot of a positive root is positive on regular dominant weights. -/
theorem coroot_pos {β : G.cartan.roots} (hβ : (base G).IsPos β) {x : Λ}
    (hx : ∀ i, 0 < G.coroot i x) : 0 < (rootDatum G).coroot' β x := by
  have h := IsFiniteType.rootPairingOf_coroot (Module.Dual.eval ℤ Λ) (α := G.root)
    (γ := fun i => (G.coroot i).toIntLinearMap) G.coroot_root G.isFiniteType β
  have h1 : (rootDatum G).coroot' β x =
      ∑ i, G.cartan.corootPairing β (Pi.single i 1) * G.coroot i x :=
    (LinearMap.congr_fun h x).trans (LinearMap.sum_apply ..)
  have h2 (i : I) (_ : i ∈ Finset.univ) := mul_nonneg
    (corootPairing_single_nonneg β.2 ((IsFiniteType.isPos_baseOf_iff ..).1 hβ).2 i) (hx i).le
  rw [h1]
  refine (Finset.sum_nonneg h2).lt_of_ne' fun h3 => (rootDatum G).ne_zero' β (h.trans ?_)
  rw [Finset.sum_eq_zero_iff_of_nonneg h2] at h3
  exact Finset.sum_eq_zero fun i hi => by
    rw [(mul_eq_zero.1 (h3 i hi)).resolve_right (hx i).ne', zero_smul]

/-- **Root vectors at a lowest vector**: for every dominant weight `x` some representation has a
lowest vector `v` of weight `-x`.  If `x` is regular, then for every positive root `β` the tangent
vectors `D` of `β` and `D'` of `-β` lead from `v` to a vector `u` of weight `β - x` and back. -/
theorem exists_lowest_classical {w : List I} (hw : G.cartan.IsLongestWord w) {x : Λ}
    (hx : ∀ i, 0 ≤ G.coroot i x) :
    ∃ (V : ClassicalRep G ℂ) (_ : Module.Finite ℂ V.V) (v : V.V) (ψ : Module.Dual ℂ V.V),
      v ∈ weightSpace G ℂ V.ρ (-x) ∧ (∀ i, V.ρ (ι G ℂ (lieAlgebra.f G ℂ i)) v = 0) ∧
      (∀ i, ψ ∘ₗ V.ρ (ι G ℂ (lieAlgebra.e G ℂ i)) = 0) ∧
      (∀ y ≠ -x, ∀ u ∈ weightSpace G ℂ V.ρ y, ψ u = 0) ∧ ψ v = 1 ∧
      ((∀ i, 0 < G.coroot i x) → ∀ r : Fin w.length, ∃ D D' : ClassicalFunctions G →ₗ[ℂ] ℂ,
        (∀ a b, D (a * b) = Coalgebra.counit (R := ℂ) a * D b + Coalgebra.counit (R := ℂ) b * D a) ∧
        (∀ a b, D' (a * b) =
          Coalgebra.counit (R := ℂ) a * D' b + Coalgebra.counit (R := ℂ) b * D' a) ∧
        ∃ u ∈ weightSpace G ℂ V.ρ
            (Uq.rootSum G.weightDatum (G.cartan.wordWeight w (Pi.single r 1)) - x),
          (∀ χ, D (ClassicalFunctions.coeff V v χ) = χ u) ∧
            D' (ClassicalFunctions.coeff V u ψ) ≠ 0) := by
  obtain ⟨φ₀, hφ₀, ⟨T⟩⟩ := exists_triangularFrame G
  have := finiteType_classicalFunctions G
  have := isDomain_classicalFunctions G
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  obtain ⟨F⟩ := T.nonempty_rootDecomposition
  obtain ⟨V, hV, v, ψ, hv, hf, he, hψ, hψv, hV'⟩ := exists_lowest_weight hx
  refine ⟨V, hV, v, ψ, hv, hf, he, hψ, hψv, fun hx r => ?_⟩
  obtain ⟨β, hβ, h⟩ := exists_isPos_root_eq hw r
  rw [← h]
  exact exists_tangent_ne_zero hφ₀ F V hv hψv (hV' β hβ) (coroot_pos hβ hx).ne'

end StatementNotions.GenusOne
