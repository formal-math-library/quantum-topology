/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.PairSliceFacts
import Canon.Lemmas.LanglandsSatake.Fibre.TorsorFibres
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FamilyPart

/-!
# The fibres of the closed subset of the family of pairs

At the origin the fibre of the closed subset of the family is the product of loops and lattices of
the level. Where the roots are apart it is the image of the lattices and jets of the level.

## Main results

* `SatakeTheory.LoopCoproduct.preimage_familyPart_zero`
* `SatakeTheory.LoopCoproduct.preimage_familyPart_root`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace LanglandsStatement LanglandsSatake
  HopfAlgebra
open scoped Polynomial
open Polynomial (X C)

noncomputable section

namespace SatakeTheory.LoopCoproduct

attribute [local instance] MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {L N : ℕ}

/-- The inclusions of the ambients keep the lattice of a loop. -/
theorem windowLevelHom_loopClosedPoint {g : LoopGroup k H k} (hg : ρ.IsBounded N g) : ∀ c,
    (windowLevelHom ρ N c).left (ρ.loopClosedPoint N g) = ρ.loopClosedPoint (N + c) g
  | 0 => rfl
  | c + 1 => (congrArg (ρ.ambientInclusion (N + c) k).left
      (windowLevelHom_loopClosedPoint hg c)).trans
        (ρ.ambientInclusion_loopClosedPoint (N + c) (hg.mono (Nat.le_add_right N c)))

/-- The closed subset of a level grows with the level. -/
theorem levelLocus_mono {L M : ℕ} (h : L ≤ M) (b : ℕ) : levelLocus ρ L b ≤ levelLocus ρ M b :=
  closure_mono (Set.image_mono fun _ hg => hg.mono h)

/-- The part of a level in a larger ambient is the image of that in a smaller one. -/
theorem image_windowLevelHom_levelLocus (hL : L ≤ N) (c : ℕ) :
    (windowLevelHom ρ N c).left '' levelLocus ρ L N = levelLocus ρ L (N + c) := by
  have := isClosedImmersion_windowLevelHom ρ N c
  refine ((windowLevelHom ρ N c).left.isClosedEmbedding.closure_image_eq _).symm.trans
    (congrArg closure ?_)
  rw [Set.image_image]
  exact Set.image_congr fun g hg => windowLevelHom_loopClosedPoint ρ (hg.mono hL) c

variable (a : ℕ) {φ : k[X] →ₐ[k] k}

/-- The lattices of a level in the fibre at the origin. -/
theorem preimage_familyLevel_zero (h0 : φ X = 0) (hL : L ≤ N) :
    (rationalSlice φ (ρ.latticeAmbient (N + a) k)).left ⁻¹' familyLevel ρ L N a =
      levelLocus ρ L (N + a) := by
  refine (Scheme.image_preimage_eq_of_isPullback (isPullback_rationalSlice φ _
    (familyActHom_snd ρ _ _) _ (rationalSlice_familyInclusion_X_pow ρ φ
      (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) (monic_rootPolynomial _ _)
        (natDegree_rootPolynomial _ _) (by simp) (by simp [rootPolynomial, h0]))) _).symm.trans ?_
  refine Eq.trans (congrArg _ (Set.ext fun x => ?_)) (image_windowLevelHom_levelLocus ρ hL a)
  have h : rationalSlice φ (ρ.latticeAmbient N k) ≫ prod.fst = 𝟙 _ := prod.lift_fst _ _
  exact iff_of_eq (congrArg (fun f => f.left x ∈ levelLocus ρ L N) h)

/-- The slice of the pairs lies over the slice of the lattices. -/
theorem pairSlice_fst : pairSlice ρ a (N + a) φ ≫ prod.fst = prod.fst ≫ rationalSlice φ _ :=
  prod.map_fst _ _

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)

include hG P in
/-- **The fibre at the origin.** -/
theorem preimage_familyPart_zero (h0 : φ X = 0) (hL : L ≤ N) :
    (pairSlice ρ a (N + a) φ).left ⁻¹' familyPart ρ L N a = windowPart ρ L N a := by
  refine Set.ext fun o => ?_
  let g : (graphAmbient ρ a (N + a)).left := (prod.fst :
    graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a ⟶ _).left o
  let m : graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a ⟶ torsorProduct ρ a (N + a) :=
    prod.map (𝟙 _) (graphLattice ρ 0 a)
  have h₁ : (prod.fst : (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a ⟶ _).left
      ((pairSlice ρ a (N + a) φ).left o) = (rationalSlice φ _).left g :=
    congrArg (fun f => f.left o) (pairSlice_fst ρ a)
  have h₂ := congrArg (fun f => f.left g) (rationalSlice_familyLattice_X_pow (B := N + a) ρ φ
    (monic_rootPolynomial (X : k[X]) a) (natDegree_rootPolynomial _ _)
      (by simp [rootPolynomial, h0]))
  have h₃ := congrArg (fun f => f.left o) (show pairSlice ρ a (N + a) φ ≫ prod.snd ≫
    graphLattice ρ 0 a = m ≫ prod.snd by
      rw [prod.map_snd, prod.map_snd_assoc, Category.id_comp])
  have h₄ := congrArg (fun f => f.left o) (show m ≫ prod.fst = prod.fst by
    rw [prod.map_fst, Category.comp_id])
  have h₅ := Set.ext_iff.1 (preimage_familyLevel_zero ρ a h0 hL)
  have hA : (prod.fst : (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a ⟶ _).left
      ((pairSlice ρ a (N + a) φ).left o) ∈ familyTorsor ρ a (N + a) N (X : k[X]) ↔
        (prod.fst : torsorProduct ρ a (N + a) ⟶ _).left (m.left o) ∈ graphLocus ρ a (N + a) := by
    rw [h₁]
    exact (mem_graphLocus_iff_rationalSlice_mem_familyTorsor ρ hG P rfl h0
      (lineTorsor_inter_closedPoints hG P ρ) g).symm.trans
        (iff_of_eq (congrArg (· ∈ graphLocus ρ a (N + a)) h₄.symm))
  have hB : (familyLattice ρ (N + a) (rootPolynomial (X : k[X]) a) (monic_rootPolynomial _ _)
        (natDegree_rootPolynomial _ _)).left
      ((prod.fst : (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a ⟶ _).left
        ((pairSlice ρ a (N + a) φ).left o)) ∈ familyLevel ρ L N a ↔
          (prod.fst ≫ graphLattice ρ a (N + a) : torsorProduct ρ a (N + a) ⟶ _).left (m.left o) ∈
            levelLocus ρ L (N + a) := by
    rw [h₁]
    exact (iff_of_eq (congrArg (· ∈ familyLevel ρ L N a) h₂)).trans ((h₅ _).trans (iff_of_eq
      (congrArg (fun z => (graphLattice ρ a (N + a)).left z ∈ levelLocus ρ L (N + a)) h₄.symm)))
  exact (and_congr (and_congr hA hB) (iff_of_eq (congrArg (· ∈ levelLocus ρ L a) h₃))).trans
    and_assoc

section Root

variable {R : Type u} [CommRing R] [Algebra k R] {s : R} {r q : R[X]} (hs : IsUnit s)
  (hq : IsRootMultiplier N a s r q) (ψ : R →ₐ[k] k)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The lattice of a lattice and a jet, in the fibre where the roots are apart. -/
theorem rootSlice_familyLattice (hφ : φ X = ψ s) :
    rootSlice ρ hs hq ψ ≫ rationalSlice φ _ ≫ familyLattice ρ (N + a) (rootPolynomial (X : k[X]) a)
      (monic_rootPolynomial _ _) (natDegree_rootPolynomial _ _) =
    prod.fst ≫ rationalSlice φ _ ≫ familyInclusion ρ (rfl : N + a = N + a) (X ^ N : (k[X])[X])
      (rootPolynomial (X : k[X]) a) (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N)
      (monic_rootPolynomial _ _) (natDegree_rootPolynomial _ _) := by
  refine Limits.prod.hom_ext ?_ ?_
  · simpa only [Category.assoc] using rootSlice_lattice ρ hs hq ψ (Polynomial.monic_X_pow N)
      (Polynomial.natDegree_X_pow N) (monic_rootPolynomial _ _) (natDegree_rootPolynomial _ _) φ
        (by simp) (by simp [rootPolynomial, hφ])
  · simp only [Category.assoc, familyLattice, familyInclusion, familyActHom_snd, prod.lift_snd,
      rationalSlice]
    rw [← Category.assoc, comp_toBaseOver, ← Category.assoc, comp_toBaseOver]

include hG P in
/-- The loops of a level in the fibre where the roots are apart. -/
theorem mem_familyTorsor_root_iff (hφ : φ X = ψ s) (hL : L ≤ N)
    (g : (graphAmbient ρ a (N + a)).left) :
    ((rationalSlice φ _).left g ∈ familyTorsor ρ a (N + a) N (X : k[X]) ∧
      (familyLattice ρ (N + a) (rootPolynomial (X : k[X]) a) (monic_rootPolynomial _ _)
        (natDegree_rootPolynomial _ _)).left ((rationalSlice φ _).left g) ∈ familyLevel ρ L N a) ↔
      g ∈ (rootSlice ρ hs hq ψ).left '' ((levelLocus ρ L N).preimage
        (prod.fst : ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a) ⟶ _).left.continuous) := by
  have hT := Set.ext_iff.1 (preimage_familyTorsor_root ρ hs hq ψ φ hφ hG P
    (lineTorsor_inter_closedPoints hG P ρ)) g
  have hr (x : (ρ.latticeAmbient N k).left) : (prod.fst : ρ.latticeAmbient N k ⨯ baseOver k k[X] ⟶
      _).left ((rationalSlice φ _).left x) = x :=
    congrArg (fun f => f.left x) (prod.lift_fst (𝟙 (ρ.latticeAmbient N k)) _)
  have he (z : (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)).left) :=
    congrArg (fun f => f.left z) (rootSlice_familyLattice ρ a hs hq ψ hφ)
  constructor
  · rintro ⟨h, b, hb, hb'⟩
    obtain ⟨z, -, rfl⟩ := hT.1 h
    refine ⟨z, ?_, rfl⟩
    have : IsClosedImmersion (familyInclusion ρ (rfl : N + a = N + a) (X ^ N : (k[X])[X])
      (rootPolynomial (X : k[X]) a) (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N)
      (monic_rootPolynomial _ _) (natDegree_rootPolynomial _ _)).left :=
        isClosedImmersion_familyInclusion ρ rfl _ _ _ _ _ _
    obtain rfl := (Scheme.Hom.isClosedEmbedding _).injective (hb'.trans (he z))
    exact (iff_of_eq (congrArg (· ∈ levelLocus ρ L N) (hr _))).1 hb
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hT.2 ⟨z, levelLocus_mono ρ hL N hz, rfl⟩, _,
      (iff_of_eq (congrArg (· ∈ levelLocus ρ L N) (hr _))).2 hz, (he z).symm⟩

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The pairs where the roots are apart, among all pairs of windows. -/
theorem image_splitPart : (prod.map (rootSlice ρ hs hq ψ) (𝟙 (graphAmbient ρ 0 a))).left ''
      splitPart ρ L N a =
    (prod.fst : graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a ⟶ _).left ⁻¹'
      ((rootSlice ρ hs hq ψ).left '' ((levelLocus ρ L N).preimage (prod.fst : ρ.latticeAmbient N k ⨯
        affineJetScheme k H (2 * a) ⟶ _).left.continuous)) ∩
    (prod.snd ≫ graphLattice ρ 0 a : graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a ⟶ _).left ⁻¹'
      levelLocus ρ L a := by
  let i := rootSlice ρ hs hq ψ
  let E : Set (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)).left :=
    (levelLocus ρ L N).preimage (prod.fst : ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a) ⟶
      _).left.continuous
  have hI : (prod.map i (𝟙 (graphAmbient ρ 0 a))).left '' ((prod.fst : (ρ.latticeAmbient N k ⨯
      affineJetScheme k H (2 * a)) ⨯ graphAmbient ρ 0 a ⟶ _).left ⁻¹' E) = (prod.fst :
        graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a ⟶ _).left ⁻¹' (i.left '' E) :=
    Scheme.image_preimage_eq_of_isPullback
      ((isPullback_prod_map_left i (graphAmbient ρ 0 a)).map (Over.forget _)) E
  have h₃ (w : ((ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯ graphAmbient ρ 0 a).left) :=
    congrArg (fun f => f.left w) (show prod.map i (𝟙 (graphAmbient ρ 0 a)) ≫ prod.snd ≫
      graphLattice ρ 0 a = prod.snd ≫ graphLattice ρ 0 a by
        rw [prod.map_snd_assoc, Category.id_comp])
  rw [← hI, ← Set.image_inter_preimage]
  refine congrArg _ (Set.ext fun w => and_congr Iff.rfl ?_)
  exact (iff_of_eq (congrArg (· ∈ levelLocus ρ L a) (h₃ w))).symm

include hG P in
/-- **The fibre where the roots are apart.** -/
theorem preimage_familyPart_root (hφ : φ X = ψ s) (hL : L ≤ N) :
    (pairSlice ρ a (N + a) φ).left ⁻¹' familyPart ρ L N a =
      (prod.map (rootSlice ρ hs hq ψ) (𝟙 (graphAmbient ρ 0 a))).left '' splitPart ρ L N a := by
  have h₁ (o : (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a).left) :=
    congrArg (fun f => f.left o) (pairSlice_fst (N := N) (φ := φ) ρ a)
  have h₂ (o : (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a).left) :=
    congrArg (fun f => f.left o) (show pairSlice ρ a (N + a) φ ≫ prod.snd ≫
      graphLattice ρ 0 a = prod.snd ≫ graphLattice ρ 0 a by
        rw [prod.map_snd_assoc, Category.id_comp])
  rw [image_splitPart]
  refine Set.ext fun o => and_congr ?_ (iff_of_eq (congrArg (· ∈ levelLocus ρ L a) (h₂ o)))
  refine Iff.trans ?_ (mem_familyTorsor_root_iff ρ a hG P hs hq ψ hφ hL _)
  exact iff_of_eq (congrArg (fun z => z ∈ familyTorsor ρ a (N + a) N (X : k[X]) ∧
    (familyLattice ρ (N + a) (rootPolynomial (X : k[X]) a) (monic_rootPolynomial _ _)
      (natDegree_rootPolynomial _ _)).left z ∈ familyLevel ρ L N a) (h₁ o))

end Root

end SatakeTheory.LoopCoproduct

end
