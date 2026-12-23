/-
The weighted signatures over a cap piece at almost all characters.
-/
import Canon.Lemmas.CassonGordon.Twisted.Specialisation
import Canon.Lemmas.TopologicalTheories.CG.CapPiece.Gram
import Canon.Lemmas.TopologicalTheories.CG.CapPiece.Span
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.CharacterValues
import Canon.Lemmas.TopologicalTheories.CG.Piece.TrivialPart

/-!
# The cap piece

Let an infinite cyclic covering `E` of an open piece carry cocycles with compact support whose
Gram matrix of translates is nonsingular at `1`, as many as the rank of `H₂` of the piece, and
let the degree detect its first homology.  There is one nonzero Laurent polynomial such that in
every closed manifold containing a finite cyclic quotient of `E` invariantly, the weight at a
character off its zeros sees on the classes of the quotient the signature of the value of the
Gram matrix, and the weight at the trivial character the signature of its value at `1`.

## Main results

* `FarTopology.CG.exists_capPiece`: the statement.
-/

open Function Set CategoryTheory AlgebraicTopology Polynomial LaurentPolynomial CassonGordon
    CyclicCovering
open Knot.CassonGordon (evalUnit)
open Knot.IsCassonGordonSignature (hermitianSignature)
open scoped Polynomial LaurentPolynomial ComplexConjugate

noncomputable section

namespace FarTopology.CG

open Anchor (deckGram deckPairing)

variable {E P : Type} [TopologicalSpace E] [TopologicalSpace P] [AddAction ℤ E] {p : E → P}
  (hp : IsAddQuotientCoveringMap p ℤ)

/-- The value of the pairing of translates at a unit. -/
theorem evalUnit_deckPairing (O : singularChain E 4 → E → Prop) (φ ψ : singularCochain E ℚ 2)
    (hfin : (support fun m : ℤ =>
      Oriented.cupPairing O univ (singularCochainMap ℚ ℚ 2 (deck hp m) φ) ψ).Finite) (u : ℂˣ) :
    evalUnit u (deckPairing hp O φ ψ) = ∑ᶠ m : ℤ, ((u ^ (-m) : ℂˣ) : ℂ) *
      (Oriented.cupPairing O univ (singularCochainMap ℚ ℚ 2 (deck hp m) φ) ψ : ℂ) := by
  rw [deckPairing, map_finsum _ (hfin.subset fun m hm h0 => hm (by simp only [h0, Rat.cast_zero,
    map_zero, zero_mul]))]
  refine finsum_congr fun m => ?_
  rw [map_mul, evalUnit, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, RingHom.id_apply,
    mul_comm]

/-- **The cap piece.**  One nonzero Laurent polynomial serves all cyclic quotients: off its zeros
the weight at a character sees the value of the Gram matrix of the translates, and the weight at
the trivial character always sees its value at `1`. -/
theorem exists_capPiece {b : ℕ} {φ : Fin b → singularCochain E ℚ 2}
    (hφ : ∀ i, φ i ∈ compactSupportCocycles (univ : Set E) 2)
    {OE : singularChain E 4 → E → Prop}
    (hdet : ((deckGram hp OE φ).map (evalUnit 1)).det ≠ 0)
    (hfg : ∀ k, (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))).IsShiftFG (shiftHom (deck hp 1) k))
    (h₁ : ∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of E), ∃ m : ℤ, m ≠ 0 ∧ m • (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (proj hp))).hom x = 0)
    (h₂ : ∀ y : Fin (b + 1) → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of P),
      ∃ c : Fin (b + 1) → ℤ, c ≠ 0 ∧ ∑ i, c i • y i = 0) :
    ∃ F : ℂ[T;T⁻¹], F ≠ 0 ∧ ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      {OY : singularChain Y 4 → Y → Prop} (hOY : IsOrientation OY) {G : Type} [CommGroup G]
      [Fintype G] [MulAction G Y] [ContinuousConstSMul G Y],
      (∀ g : G, MapsOrientation ((Homeomorph.smul g : Y ≃ₜ Y) : C(Y, Y)) OY OY) →
      ∀ {t : G}, (∀ g : G, g ∈ Subgroup.zpowers t) → ∀ {ψ : C(E, Y)}, IsLocalHomeomorph ψ →
      pullbackOrientation ψ OY = OE → (∀ e, ψ ((1 : ℤ) +ᵥ e) = t • ψ e) →
      (∀ e e', ψ e = ψ e' ↔ ∃ k : ℤ, t ^ k = 1 ∧ k +ᵥ e = e') →
      ∀ (χ : G →* Circle) {q₀ q₁ : MonoidAlgebra ℚ G}, q₀.mapDomain (·⁻¹) = q₀ →
      q₁.mapDomain (·⁻¹) = q₁ →
      (∀ (W : Type) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
        (C : LinearMap.BilinForm ℝ W) (τ : Representation ℝ G W), C.IsSymm →
        (∀ g x y, C (τ g x) (τ g y) = C x y) →
          LinearMap.BilinForm.signatureOn (C.compl₂ (τ.asAlgebraHom
              (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) q₀))) ⊤ =
            C.signatureOn ⊤ - 2 * C.signatureOn (LinearMap.BilinForm.eigenPart χ τ 0)) →
      (∀ (W : Type) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
        (C : LinearMap.BilinForm ℝ W) (τ : Representation ℝ G W), C.IsSymm →
        (∀ g x y, C (τ g x) (τ g y) = C x y) →
          LinearMap.BilinForm.signatureOn (C.compl₂ (τ.asAlgebraHom
              (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) q₁))) ⊤ =
            C.signatureOn ⊤ - 2 * C.signatureOn (LinearMap.BilinForm.eigenPart χ τ 1)) →
      let B := Oriented.selfPairing hOY (k := 2) rfl
      let ρ := cohomologyRep G Y 2
      (B.weighted ρ q₀).signatureOn (classesIn (range ψ) 2) =
          B.signatureOn (classesIn (range ψ) 2) -
            2 * hermitianSignature ((deckGram hp OE φ).map (evalUnit 1)) ∧
        (evalUnit (Circle.toUnits (χ t)) F ≠ 0 →
          (B.weighted ρ q₁).signatureOn (classesIn (range ψ) 2) =
            B.signatureOn (classesIn (range ψ) 2) -
              4 * hermitianSignature ((deckGram hp OE φ).map
                (evalUnit (Circle.toUnits (χ t))))) := by
  classical
  obtain ⟨F₀, hF₀, k, hk, d, hz₁, hz₂⟩ := exists_spanPolynomial hp hfg h₁ h₂
  choose z hz using fun i => classHom_surjective (X := E) 1 (d i)
  have hP : ∀ u : ℂˣ, evalUnit u (toLaurent (F₀.map (Int.castRingHom ℂ))) =
      aeval (u : ℂ) F₀ := fun u => by
    rw [evalUnit, eval₂_toLaurent, Polynomial.eval₂_map, aeval_def]
    congr 1
  refine ⟨toLaurent (F₀.map (Int.castRingHom ℂ)) * (deckGram hp OE φ).det * (T 2 - 1),
    mul_ne_zero (mul_ne_zero (fun h => hF₀ ?_) fun h => hdet ?_) fun h => ?_, ?_⟩
  · have h1 := hP 1
    rw [h, map_zero, Units.val_one, ← map_one (algebraMap ℤ ℂ),
      aeval_algebraMap_apply_eq_algebraMap_eval] at h1
    exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective ℤ ℂ)).1 h1.symm
  · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]
  · have h2 := congrArg (evalUnit (Units.mk0 2 two_ne_zero)) h
    rw [map_sub, map_one, map_zero, evalUnit, eval₂_T] at h2
    norm_num at h2
  intro Y _ _ _ OY hOY G _ _ _ _ hg t ht ψ hψ hOE hψt hψf χ q₀ q₁ he₀ he₁ hq₀ hq₁ B ρ
  subst hOE
  have hσ := isAddQuotientCoveringMap_rangeFactorization hp hψ hψf
  have hU : IsOpen (range ψ) := hψ.isOpenMap.isOpen_range
  have hinv : ∀ g : G, ∀ y ∈ range ψ, g • y ∈ range ψ := fun g y hy =>
    smul_mem_range hψt ht g hy
  let c : Fin k → singularChain Y 2 := fun l => singularChainPush 2 ψ (finiteChain E 2 (z l).1)
  have hc : ∀ l, singularChainBoundary Y 2 (c l) = 0 := fun l => by
    rw [singularChainBoundary_singularChainPush, singularChainBoundary_finiteChain,
      AddMonoidHom.mem_ker.1 (z l).2, map_zero, map_zero]
  have hgen : ∀ χ' : G →* Circle, aeval (χ' t : ℂ) F₀ ≠ 0 → ∀ a : singularCochain Y ℝ 2,
      IsVanishingOn (singularCoboundary ℝ Y ℝ 2 a) (range ψ) →
      (∀ l g, Finsupp.linearCombination ℤ a (translate (G := G) g 2 (c l)) = 0) →
      ∀ w ∈ singularChainsIn Y (range ψ) 2, singularChainBoundary Y 2 w = 0 →
        ∑ g, (χ' g : ℂ).re * Finsupp.linearCombination ℤ a (translate g 2 w) = 0 := by
    intro χ' hχ' a ha hvan w hw hwb
    have hm : ∀ (j : ℤ) x, ψ (j +ᵥ x) = t ^ j • ψ x := apply_vadd_zpow hψt
    refine @sum_character_eq_zero_of_span E _ (periodAction E (orderOf t)) Y _ G _ _ _ _
      (range ψ) (rangeFactorization ψ) hσ hinv (deck hp 1) (fun x => ?_) t (fun x => hψt x)
      (Fin k) (Fin k × ℤ) z (fun j => deck hp j.2) (fun j => j.1) (fun j => t ^ j.2)
      (fun j x => hm j.2 x) F₀ hz₁ (fun x => ?_) χ' hχ' a ha hvan w hw hwb
    · show (1 : ℤ) +ᵥ (((1 : ℤ) * orderOf t) +ᵥ x) = ((1 : ℤ) * orderOf t) +ᵥ ((1 : ℤ) +ᵥ x)
      exact vadd_comm _ _ _
    · refine AddSubgroup.closure_mono ?_ (hz₂ x)
      rintro _ ⟨v, rfl⟩
      refine ⟨v, ?_⟩
      show _ = shiftHom (deck hp v.2) 2 (d v.1)
      rw [← hz]
      exact (classHom_chainPush (deck hp v.2) 1 (z v.1) _).symm
  obtain ⟨Φ, hΦ, hsum⟩ := exists_transfers_gram hp hψt hψ hψf hOY hg ht hφ
  -- the matrix at the trivial character
  let A₀ : Matrix (Fin b) (Fin b) ℚ := Matrix.of fun i j =>
    ∑ g, B (cocycleClass (hΦ i).2) (ρ g (cocycleClass (hΦ j).2))
  have hA₀ : A₀.map (Rat.cast : ℚ → ℂ) = (deckGram hp (pullbackOrientation ψ OY) φ).map
      (evalUnit 1) := by
    ext i j
    have h := (hsum i j).2 (Rat.castHom ℂ) 1
    simp only [Pi.one_apply, one_mul, ← map_sum] at h
    show ((A₀ i j : ℚ) : ℂ) = evalUnit 1 (deckPairing hp _ _ _)
    rw [evalUnit_deckPairing hp _ _ _ (hsum i j).1]
    simpa [A₀, B, ρ] using h
  refine ⟨?_, fun hF => ?_⟩
  · rw [← hA₀]
    refine signatureOn_weighted_classesIn_eq_gram_zero hOY hg hU hinv χ c hc
      (fun a ha hvan w hw hwb => ?_) (by rwa [Fintype.card_fin]) hΦ (A := A₀) (fun i j => rfl)
      (fun h0 => hdet ?_) he₀ hq₀
    · simpa using hgen 1 (by
        rw [MonoidHom.one_apply, Circle.coe_one, ← map_one (algebraMap ℤ ℂ),
          aeval_algebraMap_apply_eq_algebraMap_eval, ne_eq,
          map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective ℤ ℂ)]
        exact hF₀) a ha hvan w hw hwb
    · rw [← hA₀, show A₀.map (Rat.cast : ℚ → ℂ) = (Rat.castHom ℂ).mapMatrix A₀ from rfl,
        ← RingHom.map_det, h0, map_zero]
  · rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff, hP, Circle.toUnits_apply,
      Units.val_mk0, map_sub, map_one] at hF
    obtain ⟨⟨hF1, hF2⟩, hF3⟩ := hF
    refine signatureOn_weighted_classesIn_eq_gram hOY hg hU hinv (χ := χ) (g₀ := t)
      (fun h2 => hF3 ?_) c hc (hgen χ hF1) (by rwa [Fintype.card_fin]) hΦ (fun i j => ?_) ?_ he₁
      hq₁
    · rw [evalUnit, eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0, sub_eq_zero]
      exact_mod_cast h2
    · have h := (hsum i j).2 (Rat.castHom ℂ) fun g => conj (χ g : ℂ)
      show evalUnit _ (deckPairing hp _ _ _) = _
      rw [evalUnit_deckPairing hp _ _ _ (hsum i j).1]
      refine Eq.trans ?_ h.symm
      refine finsum_congr fun m => congrArg₂ (· * ·) ?_ rfl
      rw [← Circle.coe_inv_eq_conj, map_zpow, ← zpow_neg, ← map_zpow]
      rfl
    · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact hF2

end FarTopology.CG

end
