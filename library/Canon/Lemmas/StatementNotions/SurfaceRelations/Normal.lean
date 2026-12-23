/-
Fractions of functions on the representations of a surface group.
-/
import Canon.Lemmas.StatementNotions.SurfaceRelations.FixedElement
import Canon.Lemmas.StatementNotions.SurfaceRelations.Fractions
import Canon.Lemmas.StatementNotions.SurfaceRelations.Submersive

/-!
# Fractions on the representations of a surface group

Let `G` be a connected affine group over `ℂ` whose characters have a common kernel with a Killing
Lie algebra, for example a connected reductive group. The functions on the representations in `G` of
the fundamental group of a closed surface of genus at least two contain all fractions that are
integral over them: the representations that fix an element of the Lie algebra have codimension at
least two, and at the others the relation of the surface group is submersive.

## Main results

* `StatementNotions.SurfaceRelations.exists_sub_mul_mem_relationIdeal`
-/

open AffineGroup ChainFactorization.ClassicalCharacterVariety Module Polynomial

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace StatementNotions.SurfaceRelations

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H]

/-- A basis of the Lie algebra of the kernel of the characters and functions dual to it. -/
private theorem exists_dual_functions :
    ∃ (δ : Fin (finrank ℂ (characterKernel ℂ H)) → characterKernel ℂ H)
      (f : Fin (finrank ℂ (characterKernel ℂ H)) → H),
      ∀ i j, (δ i).1.ofConv (f j) = if i = j then 1 else 0 := by
  obtain ⟨δ, hδ⟩ :=
    exists_linearIndependent_of_le_finrank (le_refl (finrank ℂ (characterKernel ℂ H)))
  let L : characterKernel ℂ H →ₗ[ℂ] H →ₗ[ℂ] ℂ :=
    (WithConv.linearEquiv ℂ _).toLinearMap ∘ₗ (characterKernel ℂ H).toSubmodule.subtype
  have hL : Function.Injective L := (WithConv.linearEquiv ℂ _).injective.comp Subtype.val_injective
  have h := LinearMap.flip_surjective_iff₁.2
    (hδ.map' L (LinearMap.ker_eq_bot.2 hL)).fintypeLinearCombination_injective
  choose f hf using fun j => h (LinearMap.proj j)
  refine ⟨δ, f, fun i j => ?_⟩
  have h1 := LinearMap.congr_fun (hf j) (Pi.single i 1)
  rw [LinearMap.flip_apply, Fintype.linearCombination_apply_single, one_smul, LinearMap.proj_apply,
    Pi.single_apply] at h1
  exact h1.trans (if_congr eq_comm rfl rfl)

/-- **The functions on the representations of a surface group** of genus at least two contain the
fractions that are integral over them. -/
theorem exists_sub_mul_mem_relationIdeal [IsDomain H] [Algebra.FiniteType ℂ H]
    (hH : LieAlgebra.IsKilling ℂ (characterKernel ℂ H)) {g : ℕ} (hg : 2 ≤ g) {f s : FramedRing H g}
    (hf : ∀ a, a * f ∈ relationIdeal H g → a ∈ relationIdeal H g)
    {p : (FramedRing H g ⧸ relationIdeal H g)[X]} (hp : p.Monic)
    (hs : (p.scaleRoots (Ideal.Quotient.mk _ f)).eval (Ideal.Quotient.mk _ s) = 0) :
    ∃ c, s - f * c ∈ relationIdeal H g := by
  have := isDomain_framedRing (H := H) g
  have := smooth_framedRing (H := H) g
  refine exists_sub_mul_mem (k := ℂ) (ringKrullDim_framedRing g)
    (fun q _ hq => exists_generators g q hq) (fun q _ hq => ?_) hf hp hs
  let K := FractionRing (FramedRing H g ⧸ q)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let φ : FramedRing H g →ₐ[ℂ] K :=
    (IsScalarTower.toAlgHom ℂ (FramedRing H g ⧸ q) K).comp (Ideal.Quotient.mkₐ ℂ q)
  have hφ : ∀ a, a ∈ q → φ a = 0 := fun a ha => by
    change algebraMap (FramedRing H g ⧸ q) K (Ideal.Quotient.mk q a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
  obtain ⟨N, c, hc, hgen⟩ := HopfAlgebra.exists_comatrix_adjoin_eq_top ℂ H
  obtain ⟨hL, hL', 𝔤, hp, h𝔤, hx⟩ := exists_isTangentPair hc hgen hH K
  let x : Loops g → Points ℂ H K := fun i => Points.map φ (universalPoint H g i)
  let X : Loops g → GL (Fin N) K := fun i => pointMatrix hc K (x i)
  have hcomm := map_commutator_pointMatrix hc
    (commutatorProduct_map_universalPoint fun a ha => hφ a (hq ha))
  have hinj := derivation_eq_zero_of_pointMatrix hc hgen q
  let n : Fin g := ⟨0, by omega⟩
  let m : Fin g := ⟨1, by omega⟩
  have hmn : m ≠ n := by simp [m, n]
  have hne : Function.Injective ![(Sum.inl n : Loops g), .inr n, .inl m, .inr m] := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [hmn, hmn.symm]
  have h1 := finrank_derivation_add_le hp X (fun i => (hx (x i) (X i) rfl).1)
    (fun i => (hx (x i) (X i) rfl).2) hinj hne (hcomm n) (hcomm m)
  have h2 {z : kernelMatrices hc K} := finrank_derivation_add_two_le hp X
    (fun i => (hx (x i) (X i) rfl).1) (fun i => (hx (x i) (X i) rfl).2) hinj hne (hcomm n) (hcomm m)
    (z := z)
  rw [hL', h𝔤, Fintype.card_sum, Fintype.card_fin, ← two_mul] at h1 h2
  refine ⟨finrank K (Derivation ℂ K K), ?_, h1.1, fun hle => ?_⟩
  · rw [Algebra.FiniteType.natCast_finrank_kaehlerDifferential ℂ,
      ← (KaehlerDifferential.linearMapEquivDerivation ℂ K).finrank_eq, Subspace.dual_finrank_eq]
  -- no element of the Lie algebra is fixed, so the relations are submersive
  obtain ⟨δ, f, hδf⟩ := exists_dual_functions (H := H)
  have h3 (i) := exists_derivation_momentMap hc hgen hH φ (fun j hj => hφ j (hq hj))
    (fun z hz hzX => by
      by_contra hz0
      have h4 := h2 (z := ⟨z, hz⟩) (fun h => hz0 (congrArg Subtype.val h)) hzX
      omega) (δ i).2
  choose D hD hDf using h3
  refine ⟨fun i => momentMap H g (f i) - algebraMap ℂ _ (Coalgebra.counit (R := ℂ) (f i)),
    fun i => Derivation.mk' (D i) fun a b => ?_, fun i => Ideal.subset_span ⟨f i, rfl⟩,
    fun i j => ?_⟩
  · rw [hD, mul_comm (D i a), Algebra.smul_def, Algebra.smul_def]
    rfl
  · have h4 : D i 1 = 0 := by simpa using hD i 1 1
    have h5 (r : ℂ) : D i (algebraMap ℂ _ r) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h4, smul_zero]
    change D i (_ - _) = _
    rw [map_sub, h5, hDf, hδf, sub_zero, apply_ite (algebraMap ℂ K), map_one, map_zero]

end StatementNotions.SurfaceRelations

end
