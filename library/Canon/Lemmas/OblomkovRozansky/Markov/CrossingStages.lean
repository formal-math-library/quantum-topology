/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CarriedStages
import Canon.Lemmas.OblomkovRozansky.Markov.CrossingPresentations
import Canon.Lemmas.OblomkovRozansky.StabilisationTimesCrossing

/-!
# The stages of a crossing on three copies

The crossing carried to three frames, or to a middle frame of rank `n`, leaves beside the other
factors their restriction to its graph, with the weights moved by the character of its last
bottom at the pair of copies.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `OblomkovRozansky.isCarriedAlong_pullbackObj`, `OblomkovRozansky.isCarriedAlong_inflate`.
* `OblomkovRozansky.Markov.exists_nonempty_homology_threeGraph`,
  `OblomkovRozansky.Markov.exists_nonempty_homology_midGraph`.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace
open EquivariantFactorization (tensorObj)

namespace MatrixFactorization.Forms

variable {I J : Type*} [LinearOrder I] [LinearOrder J] (e : I → J)

/-- The empty monomial goes to the empty monomial. -/
theorem reindexCoeff_empty_empty : reindexCoeff e (∅ : Finset I) (∅ : Finset J) = 1 := by
  simp [reindexCoeff, monomialImage_empty, single_apply_self]

variable [Fintype I] {Z Z' V : Type*} [AddCommGroup V] [Module ℂ V] (π : Z' → Z)

/-- The part without forms of a form carried along. -/
theorem reindex_apply_empty (m : Finset I → Z → V) (z : Z') :
    reindex e π m ∅ z = m ∅ (π z) := by
  rw [reindex_apply, Finset.sum_eq_single ∅ (fun A _ hA => ?_)
    (fun h => absurd (Finset.mem_univ _) h), reindexCoeff_empty_empty, one_smul]
  rw [reindexCoeff_eq_zero e (Or.inr fun h => hA (Finset.card_eq_zero.1 (by simpa using h.symm))),
    zero_smul]

/-- What vanishes on all parts of one degree vanishes on the part carried along. -/
theorem map_reindex_apply_eq_zero {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    (f : V →ₗ[ℂ] V') (m : Finset I → Z → V) (T : Finset J) (z : Z')
    (h : ∀ A : Finset I, A.card = T.card → f (m A (π z)) = 0) : f (reindex e π m T z) = 0 := by
  rw [reindex_apply, map_sum]
  refine Finset.sum_eq_zero fun A _ => ?_
  rw [map_smul]
  by_cases hA : reindexCoeff e A T = 0
  · rw [hA, zero_smul]
  · rw [h A (eq_image_of_reindexCoeff_ne_zero e hA).2.symm, smul_zero]

end MatrixFactorization.Forms

namespace OblomkovRozansky

variable {n ℓ ℓ' : ℕ} {G' : Type} [Group G'] {R' : Subalgebra ℂ (G' → ℂ)}
  {F : (configurationSpace n ℓ).Point → ℂ}

/-- A factorisation pulled back is carried along. -/
theorem isCarriedAlong_pullbackObj {S' : BorelSpace G' R' n ℓ'}
    (φ : CopyMap S' (configurationSpace n ℓ)) (X : MixedFactorization (configurationSpace n ℓ) F)
    (hlift : ∀ w, ∃ f ∈ regularMaps (configurationSpace n ℓ).ring X.carrier,
      (∀ (r : Root n ℓ') t, (configurationSpace n ℓ).mapRep X.rep (φ.rootPart r t) f = f) ∧
        ∀ z, f (φ.toFun z) = w) :
    IsCarriedAlong (φ.pullbackObj X hlift) X (LinearEquiv.refl ℂ X.carrier) φ.toFun
      φ.groupHom where
  left _ := Prod.ext (funext fun _ => rfl) rfl
  rep _ _ := rfl
  sign _ := rfl
  diff_empty z w :=
    LinearMap.congr_fun (Forms.reindex_apply_empty φ.rootMap φ.toFun X.diff z) w
  diff_card T z f w h :=
    Forms.map_reindex_apply_eq_zero φ.rootMap φ.toFun (f ∘ₗ LinearMap.applyₗ w) X.diff T z h

/-- A factorisation pulled back from one rank more is carried along. -/
theorem isCarriedAlong_inflate {S' : BorelSpace G' R' (n + 1) ℓ'}
    (φ : CopyMap S' (configurationSpace n ℓ).inflate)
    (X : MixedFactorization (configurationSpace n ℓ) F)
    (hlift : ∀ w, ∃ f ∈ regularMaps (configurationSpace n ℓ).inflate.ring (inflateObj X).carrier,
      (∀ (r : Root (n + 1) ℓ') t,
        (configurationSpace n ℓ).inflate.mapRep (inflateObj X).rep (φ.rootPart r t) f = f) ∧
          ∀ z, f (φ.toFun z) = w) :
    IsCarriedAlong (φ.pullbackObj (inflateObj X) hlift) X (LinearEquiv.refl ℂ X.carrier)
      (fun z => (show (configurationSpace n ℓ).Point from φ.toFun z))
      ((dropHom (GL (Fin n) ℂ) n ℓ).comp φ.groupHom) where
  left _ := Prod.ext (funext fun _ => map_one borelDropFirst) rfl
  rep _ _ := rfl
  sign _ := rfl
  diff_empty z w := LinearMap.congr_fun
    ((Forms.reindex_apply_empty φ.rootMap φ.toFun (inflateForms X.diff) z).trans
      (Forms.reindex_apply_empty Root.succ id X.diff (φ.toFun z))) w
  diff_card T z f w h :=
    Forms.map_reindex_apply_eq_zero φ.rootMap φ.toFun (f ∘ₗ LinearMap.applyₗ w)
      (inflateForms X.diff) T z fun A hA =>
        Forms.map_reindex_apply_eq_zero Root.succ id (f ∘ₗ LinearMap.applyₗ w) X.diff A _
          fun A' hA' => h A' (hA'.trans hA)

theorem crossingRowWeight_left (i : Fin (n - 1)) (a : Root n 2) (g : GL (Fin n) ℂ) :
    crossingRowWeight i a (g, 1, 1) = 1 := by
  by_cases h : a = crossingRoot i <;> simp [crossingRowWeight, unitRowWeight, h]

/-- On the torus the character of the product of the generators involving `X` is the last
bottom. -/
theorem coe_character_eq_crossingTop {i : Fin (n - 1)}
    {X : MixedFactorization (configurationSpace n 2) (potential n)}
    {χ₀ : StrongGroup (GL (Fin n) ℂ) n 2 → ℂˣ} {p₀ : ℕ}
    {e : Module.Basis (Finset (Root n 2)) ℂ X.carrier}
    (hS : IsSplitBasis (crossingRow i) (crossingRowWeight i) χ₀ p₀ (crossingRoots i) (X := X) e)
    (hχ₀ : ∀ g t, χ₀ (g, t) = χ₀ (1, t)) {h : EquivGroup (GL (Fin n) ℂ) n 2}
    {s : StrongGroup (GL (Fin n) ℂ) n 2} (hh : h = strongIncl (GL (Fin n) ℂ) n 2 s) {c : ℂˣ}
    (hc : X.rep h (e (crossingRoots i)) = ((c⁻¹ : ℂˣ) : ℂ) • e (crossingRoots i)) :
    c = (crossingTop i χ₀ s.2)⁻¹ := by
  rw [hh, hS.rep] at hc
  have h' := congrArg (fun v => e.repr v (crossingRoots i)) hc
  simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] at h'
  have h'' : χ₀ s * ∏ a ∈ crossingRoots i, crossingRowWeight i a s = crossingTop i χ₀ s.2 := by
    rw [crossingTop, ← hχ₀ s.1]
    rfl
  rw [← h'', Units.ext h', inv_inv]

namespace Markov

variable (n) in
/-- The identity of the pairs. -/
def pairIdentity : BorelSpace.Morphism (configurationSpace n 2) (configurationSpace n 2) where
  toFun z := z
  copies := (OrderIso.refl (Fin 2)).toOrderEmbedding
  regular _ ha := ha
  map_smul _ z := (congrArg (· • z) (Prod.ext rfl (Prod.ext (funext fun _ => rfl) rfl))).symm

theorem isPairProjection_pairIdentity : IsPairProjection (pairIdentity n) 0 1 :=
  ⟨by decide, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

variable (i : Fin (n - 1))

/-- The equations of `u` of a crossing present its parabolic. -/
theorem isRelativePresentation_crossingRows :
    IsRelativePresentation (configurationSpace n 2) ⊤ (parabolicLocus i)
      fun a : {a // a ∉ crossingRoots i} =>
        (⟨crossingRow i a.1, crossingRow_mem i a.1⟩ : (configurationSpace n 2).leftInvariants) :=
  isRelativePresentation_transitionRows isPairProjection_pairIdentity
    (framedRoots_subset_crossingRoots i) (fun _ => mem_parabolicLocus_iff)
    (fun _ ha => funext fun _ => congrFun (crossingRow_of_ne i fun e =>
      ha (mem_crossingRoots.2 (Or.inr e))) _) (crossingRow_mem i)

/-- The functions paired with the others present the graph there. -/
theorem isRelativePresentation_crossingDuals :
    IsRelativePresentation (configurationSpace n 2) (parabolicLocus i) (parabolicGraph i)
      fun a : {a // a ∈ crossingRoots i} =>
        (⟨stageDual i a.1, stageDual_mem a.1⟩ : (configurationSpace n 2).leftInvariants) :=
  isRelativePresentation_stageDual isPairProjection_pairIdentity

theorem isFreeOfX_parabolicLocus : IsFreeOfX (· ∈ parabolicLocus i) := fun w w' hg _ => by
  simp only [mem_parabolicLocus, transition, hg]

theorem isFreeOfX_parabolicGraph : IsFreeOfX (· ∈ parabolicGraph i) := fun _ _ hg hY =>
  propext ⟨parabolicGraph_free hg hY, parabolicGraph_free hg.symm hY.symm⟩

theorem isFreeOfX_crossingRow (a : {a // a ∉ crossingRoots i}) :
    IsFreeOfX (crossingRow i a.1) := fun w w' hg _ => by
  have ha := a.2
  rw [mem_crossingRoots, not_or] at ha
  simp only [crossingRow, if_neg ha.2, unitRow, if_neg ha.1, transition, hg]

theorem isFreeOfX_stageDual (a : Root n 2) : IsFreeOfX (stageDual i a) := fun w w' hg hY => by
  simp [stageDual, crossingDual, unitDual, framedDifference, transition, transitionInv, hg, hY]

theorem isFreeOfX_top : IsFreeOfX (· ∈ (⊤ : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2)
    (configurationSpace n 2).Point)) := fun _ _ _ _ => rfl

variable {κ : Type} [Fintype κ] [LinearOrder κ]

/-- **A crossing of rank `n + 1` leaves the other factors on its graph.** -/
theorem exists_nonempty_homology_threeGraph (j : Fin n)
    {G' : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))}
    {χ₀ : StrongGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2 → ℂˣ}
    {e : Module.Basis (Finset (Root (n + 1) 2)) ℂ G'.carrier}
    (hS : IsSplitBasis (crossingRow (n := n + 1) j) (crossingRowWeight (n := n + 1) j) χ₀
      (lowerCount (n + 1) + 1) (crossingRoots (n := n + 1) j) (X := G') e)
    (hχ₀ : ∀ g, χ₀ (g, 1, 1) = 1) {FA : (threeStrands n).Point → ℂ}
    (A : MixedFactorization (threeStrands n) FA)
    (hF : ∀ z, ((fun z => potential (n + 1) ((threePair n ![1, 0]).toFun z)) + FA) z =
      (0 : (threeStrands n).Point → ℂ) z)
    (hA : ∀ z : threeGraph j, FA z.1 =
      (0 : ((threeStrands n).restrictSpace (threeGraph j)).Point → ℂ) z)
    (φ : (threeStrands n).CoverFamily κ)
    (d : ScaledTorus (n + 1) 3 × ℤˣ →* ℂˣ) :
    ∃ c : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 3 →* ℂˣ,
      (∀ h, G'.rep ((threePair n ![1, 0]).groupHom h) (e (crossingRoots (n := n + 1) j)) =
        (((c h)⁻¹ : ℂˣ) : ℂ) • e (crossingRoots (n := n + 1) j)) ∧
      Nonempty ((((EquivariantFactorization.ofPotentialEqObj hF
          (tensorObj (threeFactor G') A)).cechModule φ).Homology Finset.univ d) ≃ₗ[ℂ]
        ((EquivariantFactorization.ofPotentialEqObj hA (A.restrict (threeGraph j))).cechModule
            (φ.along (fun z : threeGraph j => z.1) (fun _ _ => rfl)
              fun a ha => ⟨a, ha, rfl⟩)).Homology Finset.univ
                (d * twistCharacter (c.comp (torusIncl _ (n + 1) 3)) 0)) := by
  have hP₁ := isRelativePresentation_threePair (isRelativePresentation_crossingRows (n := n + 1) j)
    isFreeOfX_top (isFreeOfX_parabolicLocus (n := n + 1) j) (isFreeOfX_crossingRow (n := n + 1) j)
  have hP₂ := isRelativePresentation_threePair (isRelativePresentation_crossingDuals (n := n + 1) j)
    (isFreeOfX_parabolicLocus (n := n + 1) j) (isFreeOfX_parabolicGraph (n := n + 1) j) fun a => isFreeOfX_stageDual (n := n + 1) j a.1
  have htop : (threePair n ![1, 0]).preimageLocus ⊤ = ⊤ := SetLike.ext fun _ => Iff.rfl
  rw [htop] at hP₁
  have hB := isCarriedAlong_pullbackObj (threePair n ![1, 0]) G' (exists_constantLift rfl _)
  have hlie : ∀ r a, a ∈ crossingRoots (n := n + 1) j → _ := fun r a _ =>
    exists_lie_crossingRow_self (n := n + 1) (i := j) r a
  have hq : ∀ z ∈ threeParabolic j, HasDualAt (potential (n + 1)) (crossingRow (n := n + 1) j)
      (crossingRoots (n := n + 1) j) (fun a => stageDual (n := n + 1) j a.1)
        ((threePair n ![1, 0]).toFun z) := fun z hz => hasDualAt_crossing hz
  exact hS.exists_nonempty_homology_carried (B := threeFactor G') (S := threeStrands n)
    (Z₁ := threeParabolic j) (Z₂ := threeGraph j)
    (rowB := fun a => pullThree ⟨crossingRow (n := n + 1) j a.1,
      crossingRow_mem (n := n + 1) j a.1⟩)
    (q := fun a => stageDual (n := n + 1) j a.1)
    (qB := fun a => pullThree ⟨stageDual (n := n + 1) j a.1, stageDual_mem a.1⟩)
    (A := A)
    hB (crossingRowWeight_left (n := n + 1) j) hχ₀ hlie
    (fun a => (crossingRow_mem (n := n + 1) j a).1) even_crossing (fun _ _ => rfl) (fun _ _ => rfl)
    hq ((framedSection 0).restrict (threeLocus n)) hP₁ hP₂ hF hA φ d

/-- **A crossing of rank `n` leaves the other factors on its graph.** -/
theorem exists_nonempty_homology_midGraph
    {G : MixedFactorization (configurationSpace n 2) (potential n)}
    {χ₀ : StrongGroup (GL (Fin n) ℂ) n 2 → ℂˣ}
    {e : Module.Basis (Finset (Root n 2)) ℂ G.carrier}
    (hS : IsSplitBasis (crossingRow i) (crossingRowWeight i) χ₀
      (lowerCount n + 1) (crossingRoots i) (X := G) e)
    (hχ₀ : ∀ g, χ₀ (g, 1, 1) = 1) {FA : (midStrands n).Point → ℂ}
    (A : MixedFactorization (midStrands n) FA)
    (hF : ∀ p, ((fun p => potential n ((midPair n).toFun p)) + FA) p =
      (0 : (midStrands n).Point → ℂ) p)
    (hA : ∀ p : midGraph i, FA p.1 =
      (0 : ((midStrands n).restrictSpace (midGraph i)).Point → ℂ) p)
    (φ : (midStrands n).CoverFamily κ)
    (d : ScaledTorus (n + 1) 3 × ℤˣ →* ℂˣ) :
    ∃ c : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 3 →* ℂˣ,
      (∀ h, G.rep ((dropHom _ n 2).comp (midPair n).groupHom h) (e (crossingRoots i)) =
        (((c h)⁻¹ : ℂˣ) : ℂ) • e (crossingRoots i)) ∧
      Nonempty ((((EquivariantFactorization.ofPotentialEqObj hF
          (tensorObj (midFactor G (hS.leftTrivial (crossingRowWeight_left i) hχ₀)) A)).cechModule
            φ).Homology Finset.univ d) ≃ₗ[ℂ]
        ((EquivariantFactorization.ofPotentialEqObj hA (A.restrict (midGraph i))).cechModule
            (φ.along (fun p : midGraph i => p.1) (fun _ _ => rfl)
              fun a ha => ⟨a, ha, rfl⟩)).Homology Finset.univ
                (d * twistCharacter (c.comp (torusIncl _ (n + 1) 3)) 0)) := by
  have hP₁ := isRelativePresentation_midPair (isRelativePresentation_crossingRows i)
    isFreeOfX_top (isFreeOfX_parabolicLocus i) (isFreeOfX_crossingRow i)
  have hP₂ := isRelativePresentation_midPair (isRelativePresentation_crossingDuals i)
    (isFreeOfX_parabolicLocus i) (isFreeOfX_parabolicGraph i) fun a => isFreeOfX_stageDual i a.1
  have htop : (midPair n).preimageLocus (inflateLocus ⊤) = ⊤ := SetLike.ext fun _ => Iff.rfl
  rw [htop] at hP₁
  have hB := isCarriedAlong_inflate (midPair n) G
    (exists_trivialLift (midPair n) (hS.leftTrivial (crossingRowWeight_left i) hχ₀))
  have hlie : ∀ r a, a ∈ crossingRoots i → _ := fun r a _ =>
    exists_lie_crossingRow_self (i := i) r a
  have hq : ∀ p ∈ midParabolic i, HasDualAt (potential n) (crossingRow i) (crossingRoots i)
      (fun a => stageDual i a.1) ((midPair n).toFun p) := fun p hp => hasDualAt_crossing hp
  exact hS.exists_nonempty_homology_carried
    (B := midFactor G (hS.leftTrivial (crossingRowWeight_left i) hχ₀)) (S := midStrands n)
    (Z₁ := midParabolic i) (Z₂ := midGraph i)
    (rowB := fun a => pullMid ⟨crossingRow i a.1, crossingRow_mem i a.1⟩)
    (q := fun a => stageDual i a.1)
    (qB := fun a => pullMid ⟨stageDual i a.1, stageDual_mem a.1⟩)
    (A := A)
    hB (crossingRowWeight_left i) hχ₀ hlie (fun a => (crossingRow_mem i a).1) even_crossing
    (fun _ _ => rfl) (fun _ _ => rfl) hq (midSection n) hP₁ hP₂ hF hA φ d

end Markov

end OblomkovRozansky
