/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.TorusAlcove
import Canon.Lemmas.KTheory.FHT.TorusCoordinates
import Canon.Lemmas.KTheory.FHT.ThomTorusPush

/-!
# One minus a unit translation on the classes of the coordinates

For a twisting over the coordinates of the maximal torus that maps to the twisting of the group
and has translations by the unit vectors, one minus a translation is injective modulo the others,
when the monodromies are independent.  So the map from the classes of the coordinates to those of
the torus has the values of extension by zero.

## Main results

* `LowDimensionalTopology.FHT.unitShift_relations_injective_of_coordinates`: the injectivity.
-/

open Function Set Topology LieAlgebra QuantumGroup LieStrata Verlinde.AlcoveComplex KTheory
  KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 80000
-- the linter of section variables takes minutes on the terms of these groups
set_option linter.unusedSectionVars false

noncomputable section

namespace LowDimensionalTopology.FHT

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (h : IsFactorFrame (matrixSubmonoid G) φ C B θ) [CompactSpace G]
  {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P}
  {Λ : ((Σ j, I j) → ℝ) → τ.SplittingClass h.toIsCompactFrame.torusElement}
  (hΛ : IsSplittingField (fun y => Conjugation.mk (h.toIsCompactFrame.torusElement y))
    Set.univ Λ)
  (hΛ₀ : ∀ (g : G) (A : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ))
    (hg : ∀ y, h.toIsCompactFrame.torusElement (A y) =
      g * h.toIsCompactFrame.torusElement y * g⁻¹)
    (hA : ∀ m : (Σ j, I j) → ℤ, ∃ m' : (Σ j, I j) → ℤ,
      A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)),
    (∀ y, toMatrix G g * torusDir B φ y * (toMatrix G g).adjugate = torusDir B φ (A y)) →
      (Λ 0).map g A hg hA = Λ 0)
  {ℓ : (Σ j, I j) → (Σ j, I j) → ℤ}
  (hℓ : ∀ y, τ.HasLoopMonodromy h.toIsCompactFrame.torusElement
    (fun s => Conjugation.mk (h.toIsCompactFrame.torusElement (Pi.single y s)))
    fun y' => (ℓ y y' : ℝ))
  {k : J → ℤ} (hk : ∀ j, ∑ y, wallCoroot C ⟨j, none⟩ y • ℓ y =
    Function.extend (Sigma.mk j) (k j • (C j).toWeight (C j).highestRoot) 0)
  (hind : LinearIndependent ℤ ℓ)

include hΛ hΛ₀ hℓ hk hind

/-- **One minus a unit translation is injective modulo the others**, for any twisting over the
coordinates of the torus. -/
theorem unitShift_relations_injective_of_coordinates {Δ Q : Type*} [Group Δ] [TopologicalSpace Δ]
    [IsTopologicalGroup Δ] [CompactSpace Δ] [T2Space Δ] [TopologicalSpace Q] [MulAction Δ Q]
    {σ : CompactOperatorBundle Δ (WithTrivialAction Δ ((Σ j, I j) → ℝ)) K Q} {inc : Δ →* G}
    {Fσ : Q → P} (hb : IsBundleMapAlong inc σ τ
      (fun x => Conjugation.mk (h.toIsCompactFrame.torusElement x.out)) Fσ)
    (hinc : Continuous inc) (hinj : Injective inc)
    (hrange : range inc = range h.toIsCompactFrame.torusElement) (hσ : σ.HalfBoxesVanish)
    {T : (Σ j, I j) → WithTrivialAction Δ ((Σ j, I j) → ℝ) →
      WithTrivialAction Δ ((Σ j, I j) → ℝ)}
    {Ft : (Σ j, I j) → Q → Q} (hT : ∀ c, IsBundleMap σ σ (T c) (Ft c))
    (hTc : ∀ c x i, (T c x).out i = x.out i + (Pi.single c (1 : ℝ) : (Σ j, I j) → ℝ) i)
    (hTF : ∀ c, Fσ ∘ Ft c = Fσ) (S : Finset (Σ j, I j)) (i : Σ j, I j) (j : ℕ) (hi : i ∉ S)
    (x : σ.PartK (coordBox (axisBox (∅ : Finset (Σ j, I j)) univ)) j)
    (hx : x - unitShift hT hTc ∅ j i x ∈ shiftRelations (unitShift hT hTc ∅ j) S) :
    x ∈ shiftRelations (unitShift hT hTc ∅ j) S := by
  have hF := h.toIsCompactFrame
  have hper : ∀ z (m : (Σ j, I j) → ℤ), Conjugation.mk
      (hF.torusElement (z + fun i => (m i : ℝ))) = Conjugation.mk (hF.torusElement z) :=
    fun z m => by rw [hF.torusElement_add, hF.torusElement_intCast, mul_one]
  have hℓ' : ∀ x, Λ (0 + Pi.single x 1) = (Λ 0).shift (-ℓ x) := fun x => by
    have h1 := hΛ.apply_add_intCast hper hℓ 0 (Pi.single x 1)
    rw [show (fun i => (((Pi.single x 1 : (Σ j, I j) → ℤ) i : ℤ) : ℝ)) = Pi.single x (1 : ℝ) from
      funext fun i => by rcases eq_or_ne i x with rfl | hi <;> simp [*]] at h1
    rw [h1]
    refine congrArg (fun z => SplittingClass.shift (-z) (Λ 0)) ?_
    rw [Fintype.sum_eq_single x fun i hi => by rw [Pi.single_eq_of_ne hi, zero_smul],
      Pi.single_eq_same, one_smul]
  have hker : ∀ z z', hF.torusElement z = hF.torusElement z' →
      ∃ m : (Σ j, I j) → ℤ, z' = z + fun i => (m i : ℝ) := fun z z' he => by
    choose m hm using hF.torusElement_eq_iff.1 he.symm
    exact ⟨m, funext fun i => by rw [Pi.add_apply, ← hm i, add_sub_cancel]⟩
  obtain ⟨q₁, hq₁⟩ := σ.surjective_proj (WithTrivialAction.mk (0 : (Σ j, I j) → ℝ))
  let q₀ : σ.frames (coordBox (pointBox (0 : (Σ j, I j) → ℝ) Finset.univ)) :=
    ⟨q₁, (coe_coordBox_pointBox (Δ := Δ) (0 : (Σ j, I j) → ℝ)).ge hq₁⟩
  exact unitShift_relations_injective hb hF.continuous_torusElement hF.torusElement_add
    hF.torusElement_intCast hker hinc hinj hrange hΛ hσ q₀ hT hTc hTF hℓ'
    (fun z m m' hm x q => h.exists_coordinateWeights hΛ hb hinc hinj hrange z hm x q) hind
    (fun m m' hj => h.exists_bijective_coordinateWeights hΛ hΛ₀ hℓ hk hb hinc hinj hrange q₀ hj)
    S i j hi x hx

end LowDimensionalTopology.FHT

end
