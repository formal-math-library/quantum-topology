/-
The leading coefficients of the coloured HOMFLY-PT invariants of the unknot and of the Hopf link.
-/
import Canon.Lemmas.LMOV.Assembly.ColouredUnique
import Canon.Lemmas.LMOV.Cable.TorusInsertion
import Canon.Lemmas.LMOV.Congruence.UnknotValue
import Canon.Lemmas.QuantumInvariant.HopfValue
import Canon.Lemmas.QuiverSeries.Specialization
import Canon.Lemmas.FurtherProofs.SkeinCount.UnknotHooks
import Canon.Lemmas.TopologicalVertex.HopfInvariant.BundleExchange
import Canon.Lemmas.TopologicalVertex.HopfInvariant.TwistedProduct
import Canon.SymmetricFunction.TopologicalVertex
import Mathlib.RingTheory.Localization.Integral

/-!
# The leading coefficients of the coloured invariants of the unknot and of the Hopf link

The coloured HOMFLY-PT invariant of the Hopf link with linking number `1` is the trace of the
idempotents of `λ` and `μ` on two bundles of strands that are exchanged.  By the twisted product of
Schur functions it is `a ^ (|λ| + |μ|) P_(∅λ)(a⁻²) P_(λμ)(a⁻²)` with polynomials over `ℚ(q)` whose
constant coefficients are the Schur functions of `λ` and `μ` at `q^ρ` and `q^(λ+ρ)`.  So `W_(λμ)` is
the coefficient of the highest power of `a`.

## Main results

* `TopologicalVertex.markovFamily_lrIdem_mul_exchange`: the value of the Hopf link.
* `TopologicalVertex.eq_unknotW_iff`: `W_λ` as a leading coefficient.
* `TopologicalVertex.eq_hopfLinkW_iff`: `W_(λμ)` as a leading coefficient.
-/

noncomputable section

namespace TopologicalVertex

open Braid HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram SymmetricFunction LMOV.Cable
  LMOV.Configuration
open LMOV.Congruence (Hk crossHom shapeIdem circlePowerSum skeinZ skeinE)
open Homfly (AQField circleValue heckeParam)
open Homfly.TorusKnot (bracket)
open scoped Manifold

/-- The Schur function at the quotients of the brackets of `L` and `u` as a polynomial in
`L ^ (-2)`. -/
theorem specializePowerSum_bracket_div {F : Type*} [Field F] [Algebra ℚ F] (u L : Fˣ)
    (μ : YoungDiagram) :
    specializePowerSum (fun k : ℕ => bracket L k / bracket u k) (schur ℚ μ) =
      (L : F) ^ μ.card * (shiftedPoly u ⊥ μ).eval (((L⁻¹ : Fˣ) : F) ^ 2) := by
  rw [Polynomial.eval, map_shiftedPoly, ← specializePowerSum_schur_scale]
  refine congrArg (specializePowerSum · (schur ℚ μ)) (funext fun k => ?_)
  have h : (L : F) ^ k * ((L⁻¹ : Fˣ) : F) ^ k = 1 := by rw [← mul_pow, L.mul_inv, one_pow]
  rw [colLen_bot, Finset.sum_range_zero, map_zero, add_zero, RingHom.id_apply, div_eq_inv_mul,
    mul_left_comm]
  congr 1
  rw [bracket, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val]
  linear_combination ((L⁻¹ : Fˣ) : F) ^ k * h

section Field

variable {K : Type*} [Field K] [CharZero K] {s v : Kˣ} (ht : ContentRep.Admissible (s ^ 2))
  (hs : ∀ m : ℤ, m ≠ 0 → s ^ m ≠ 1) {δ p : K} (hδ : δ * skeinZ s = ((v⁻¹ : Kˣ) : K) - v)
  (hp : δ * p = (s : K) * ((v⁻¹ : Kˣ) : K))

include hs hδ hp

/-- **The value of the unknot** coloured by a diagram. -/
theorem markovFamily_shapeIdem {n : ℕ} {ν : YoungDiagram} (hν : ν.card = n) :
    markovFamily (s ^ 2) δ p n (shapeIdem ht n ν) =
      ((v⁻¹ : Kˣ) : K) ^ n * (shiftedPoly s ⊥ ν).eval ((v : K) ^ 2) := by
  have hz : skeinZ s ≠ 0 := by
    have h := Homfly.TorusKnot.bracket_ne_zero hs one_ne_zero
    rwa [bracket, zpow_one, zpow_neg_one] at h
  have hc : circlePowerSum s v = fun k : ℕ => bracket v⁻¹ k / bracket s k := funext fun k => by
    rw [circlePowerSum, skeinE, bracket, bracket, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
      inv_pow, inv_inv]
  subst hν
  obtain ⟨U, hU, e⟩ := LMOV.Congruence.exists_shapeIdem_eq ht (A := ν) rfl
  rw [e, (isTraceFamily_markovFamily δ p).apply_matUnit_eq_jtDet ht _ U
    (congrArg (colLen · 0) hU).le, hU, LMOV.Congruence.rowValue_markovFamily_eq v ht hz hδ hp,
    jtDet_completeOfPowerSum, hc, specializePowerSum_bracket_div, inv_inv]

/-- **The value of the Hopf link** coloured by the shapes of two tableaux. -/
theorem markovFamily_lrIdem_mul_exchange {k l : ℕ} (S : Std k) (S' : Std l) :
    markovFamily (s ^ 2) δ p (k + l) (lrIdem ht S S' * (crossHom s (k + l)
        (ArtinFamily.blockProd (BraidGroup.σNat (k + l)) l k *
          ArtinFamily.blockProd (BraidGroup.σNat (k + l)) k l) : Hk s (k + l))) =
      ((v⁻¹ : Kˣ) : K) ^ (k + l) *
        (shiftedPoly s ⊥ S.shape * shiftedPoly s S.shape S'.shape).eval ((v : K) ^ 2) := by
  classical
  rw [LMOV.Congruence.trace_eq_sum_blockTrace ht _
    ((isTraceFamily_markovFamily δ p).map_mul_comm (k + l)), ← sum_lrNumber_mul_shiftedPoly hs,
    Polynomial.eval_finsetSum, Finset.mul_sum, show S.shape.card = k from S.card_shape,
    show S'.shape.card = l from S'.card_shape]
  refine Finset.sum_congr rfl fun ν hν => ?_
  have hν' := LMOV.mem_diagramsOfSize.1 hν
  rw [blockTrace_lrIdem_mul_exchange ht S S' hν', markovFamily_shapeIdem ht hs hδ hp hν',
    Polynomial.eval_mul, Polynomial.eval_C, smul_eq_mul, zp]
  ring

end Field

/-- The value of the word `σ₀ σ₀` coloured by two diagrams. -/
theorem colouredValue_sq (lam μ : YoungDiagram) :
    colouredValue 2 (natWord ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)))
        (natLab (id : Fin 2 → Fin 2)) ![lam, μ] =
      markovFamily (AQField.q ^ 2) (circleValue AQField.a⁻¹ AQField.q)
        (heckeParam AQField.a⁻¹ AQField.q) (lam.card + μ.card)
        (slot _ _ _ 0 (shapeIdem admissible_q_sq lam.card lam) *
          slot _ _ _ lam.card (shapeIdem admissible_q_sq μ.card μ) *
            (crossHom AQField.q (lam.card + μ.card)
              (ArtinFamily.blockProd (BraidGroup.σNat (lam.card + μ.card)) μ.card lam.card *
                ArtinFamily.blockProd (BraidGroup.σNat (lam.card + μ.card)) lam.card μ.card) :
              Hk AQField.q (lam.card + μ.card))) := by
  set B := colouredBundled 2 (natWord ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)))
    (natLab (id : Fin 2 → Fin 2)) ![lam, μ] with hB
  have hk : B.k = 2 := rfl
  have hcl0 : 0 ∈ B.classes := Finset.mem_image.2 ⟨0, Finset.mem_range.2 two_pos, rfl⟩
  have hcl1 : 1 ∈ B.classes := Finset.mem_image.2 ⟨1, Finset.mem_range.2 one_lt_two, rfl⟩
  have hs0 : B.sizes B.classes 0 = lam.card := if_pos ⟨two_pos, hcl0⟩
  have hs1 : B.sizes B.classes 1 = μ.card := if_pos ⟨one_lt_two, hcl1⟩
  have hN : B.strands B.classes = lam.card + μ.card := by
    rw [Bundled.strands, hk, Finset.sum_range_succ, Finset.sum_range_one, hs0, hs1]
  have hoff : offset (B.sizes B.classes) 1 = lam.card := by
    rw [offset, Finset.sum_range_one, hs0]
  have hdeco : ∀ N, B.decoProd AQField.q N B.classes
      (fun c => shapeIdem admissible_q_sq (B.size c) (colourAt ![lam, μ] c)) =
        slot _ _ N 0 (shapeIdem admissible_q_sq lam.card lam) *
          slot _ _ N lam.card (shapeIdem admissible_q_sq μ.card μ) := fun N => by
    rw [Bundled.decoProd, hk]
    show List.prod [_, _] = _
    rw [List.prod_cons, List.prod_singleton]
    refine congrArg₂ (· * ·) (if_pos ⟨hcl0, fun q hq => absurd hq q.not_lt_zero⟩) ((if_pos ⟨hcl1,
      fun q hq h => zero_ne_one ((congrArg B.lab (Nat.lt_one_iff.1 hq)).symm.trans h)⟩).trans ?_)
    show slot _ _ N (offset (B.sizes B.classes) 1) _ = _
    rw [hoff]
    rfl
  have hword : ∀ N, wordBraid N B.word (B.sizes B.classes) =
      ArtinFamily.blockProd (BraidGroup.σNat N) μ.card lam.card *
        ArtinFamily.blockProd (BraidGroup.σNat N) lam.card μ.card := fun N => by
    have e0 : swapPos 0 0 = 1 := Equiv.swap_apply_left 0 1
    have e1 : swapPos 0 1 = 0 := Equiv.swap_apply_right 0 1
    show letterBraid N _ (0, true) *
      (letterBraid N (B.sizes B.classes ∘ swapPos 0) (0, true) * 1) = _
    rw [mul_one, letterBraid, letterBraid, cond_true, cond_true, offset, offset,
      Finset.sum_range_zero, Finset.sum_range_zero, ArtinFamily.shift_zero, zero_add,
      Function.comp_apply, Function.comp_apply, e0, e1, hs0, hs1]
  rw [colouredValue]
  show B.value _ _ _ (B.strands B.classes) _ _ = _
  rw [Bundled.value, hN, markovFamily_apply, hdeco, hword]

/-- The power `a ^ (-2)` is transcendental over `ℚ(q)`. -/
theorem injective_eval₂_ofQ : Function.Injective fun g : Polynomial (RatFunc ℚ) =>
    g.eval₂ AQField.ofQ (((AQField.a⁻¹ : (AQField)ˣ) : AQField) ^ 2) := by
  let ψ : Polynomial (Polynomial ℚ) →+* MvPolynomial (Fin 2) ℚ :=
    Polynomial.eval₂RingHom (Polynomial.aeval (MvPolynomial.X 1)).toRingHom (MvPolynomial.X 0)
  let θ : MvPolynomial (Fin 2) ℚ →+* Polynomial (Polynomial ℚ) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
      ![Polynomial.X, Polynomial.C Polynomial.X]
  have hψ : Function.Injective ψ := Function.LeftInverse.injective (g := θ) fun p =>
    RingHom.congr_fun (show θ.comp ψ = RingHom.id _ from
      Polynomial.ringHom_ext' (Polynomial.ringHom_ext (by simp [θ, ψ]) (by simp [θ, ψ]))
        (by simp [θ, ψ])) p
  let _ := AQField.ofQ.toAlgebra
  let _ := (AQField.ofQ.comp (algebraMap (Polynomial ℚ) (RatFunc ℚ))).toAlgebra
  have : IsScalarTower (Polynomial ℚ) (RatFunc ℚ) AQField := IsScalarTower.of_algebraMap_eq' rfl
  have hg : ∀ g : Polynomial (RatFunc ℚ),
      g.eval₂ AQField.ofQ (((AQField.a⁻¹ : (AQField)ˣ) : AQField) ^ 2) = 0 → g = 0 := by
    intro g h
    by_contra hne
    have h1 : IsAlgebraic (RatFunc ℚ) (((AQField.a⁻¹ : (AQField)ˣ) : AQField) ^ 2) :=
      ⟨g, hne, h⟩
    have h2 := h1.of_pow two_pos
    rw [Units.val_inv_eq_inv_val, IsAlgebraic.inv_iff,
      ← IsFractionRing.isAlgebraic_iff (Polynomial ℚ)] at h2
    obtain ⟨p, hp, hp0⟩ := h2
    refine hp (hψ ?_)
    rw [map_zero]
    refine IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField ?_
    rw [map_zero, ← hp0]
    refine RingHom.congr_fun (show (algebraMap (MvPolynomial (Fin 2) ℚ) AQField).comp ψ =
      (Polynomial.aeval (AQField.a : AQField)).toRingHom from
        Polynomial.ringHom_ext' (Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_) ?_) p
    · simp [ψ, RingHom.algebraMap_toAlgebra, AQField.ofQ, AQField.q, AQField.var]
    · simp [ψ, AQField.a, AQField.var]
  exact (injective_iff_map_eq_zero (Polynomial.eval₂RingHom AQField.ofQ
    (((AQField.a⁻¹ : (AQField)ˣ) : AQField) ^ 2))).2 hg

/-- The polynomials over a larger field. -/
theorem eval_shiftedPoly_map {F F' : Type*} [Field F] [Algebra ℚ F] [Field F'] [Algebra ℚ F']
    (f : F →+* F') {u : Fˣ} {u' : F'ˣ} (hu : f u = u') (ρ μ : YoungDiagram) (y : F') :
    (shiftedPoly u' ρ μ).eval y = (shiftedPoly u ρ μ).eval₂ f y := by
  have hz : ∀ m : ℤ, f ((u ^ m : Fˣ) : F) = ((u' ^ m : F'ˣ) : F') := fun m => by
    rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀, hu]
  rw [Polynomial.eval, map_shiftedPoly, map_shiftedPoly]
  simp only [bracket, map_inv₀, map_sub, map_sum, hz, RingHom.id_apply]

/-- The constant coefficient of the polynomial is the value at `q^(ρ+ν)`. -/
theorem coeff_zero_shiftedPoly (ρ μ : YoungDiagram) :
    (shiftedPoly rankParam ρ μ).coeff 0 = shiftedEval ρ (schur ℚ μ) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval, map_shiftedPoly]
  refine DFunLike.congr_fun (congrArg MvPolynomial.aeval (funext fun m =>
    completeOfPowerSum_congr (fun k hk => ?_) (m + 1))) (schur ℚ μ)
  have hX : ∀ m : ℤ, ((rankParam ^ m : (RatFunc ℚ)ˣ) : RatFunc ℚ) = RatFunc.X ^ m := fun m =>
    Units.val_zpow_eq_zpow_val rankParam m
  rw [shiftedPowerSum, zero_pow hk.ne', sub_zero, mul_one, bracket]
  simp only [hX, RingHom.id_apply]
  congr 1
  have h := pow_ne_zero k (RatFunc.X_ne_zero (K := ℚ))
  rw [zpow_neg, zpow_natCast, inv_eq_one_div, ← mul_div_mul_left 1 _ h, mul_one, mul_sub,
    mul_inv_cancel₀ h, ← pow_add, ← two_mul]

/-- The variable `q` has infinite order. -/
theorem q_zpow_ne_one (m : ℤ) (hm : m ≠ 0) : AQField.q ^ m ≠ 1 := fun h => by
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · exact KnotsQuivers.aq_q_pow_ne_one n (by omega) (by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, h, Units.val_one])
  · exact KnotsQuivers.aq_q_pow_ne_one n (by omega) (by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← inv_inv (AQField.q ^ (n : ℤ)),
        ← zpow_neg, h, inv_one, Units.val_one])

/-- The value of the word `σ₀ σ₀` in the twisted Schur functions. -/
theorem colouredValue_sq_eq (lam μ : YoungDiagram) :
    colouredValue 2 (natWord ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)))
        (natLab (id : Fin 2 → Fin 2)) ![lam, μ] =
      (AQField.a : AQField) ^ (lam.card + μ.card) *
        (shiftedPoly rankParam ⊥ lam * shiftedPoly rankParam lam μ).eval₂ AQField.ofQ
          (((AQField.a⁻¹ : (AQField)ˣ) : AQField) ^ 2) := by
  obtain ⟨S, hS, e⟩ := LMOV.Congruence.exists_shapeIdem_eq admissible_q_sq (A := lam) rfl
  obtain ⟨S', hS', e'⟩ := LMOV.Congruence.exists_shapeIdem_eq admissible_q_sq (A := μ) rfl
  have hs := @q_zpow_ne_one
  have hz : skeinZ AQField.q ≠ 0 := by
    have h := Homfly.TorusKnot.bracket_ne_zero hs one_ne_zero
    rwa [bracket, zpow_one, zpow_neg_one] at h
  have hv : 1 - ((AQField.a⁻¹ : (AQField)ˣ) : AQField) ^ 2 ≠ 0 :=
    sub_ne_zero.2 Homfly.SymColour.inv_a_sq_ne_one.symm
  have hδ : circleValue AQField.a⁻¹ AQField.q * skeinZ AQField.q =
      (((AQField.a⁻¹)⁻¹ : (AQField)ˣ) : AQField) - ((AQField.a⁻¹ : (AQField)ˣ) : AQField) := by
    rw [skeinZ, Units.val_inv_eq_inv_val AQField.q] at hz ⊢
    rw [circleValue, div_mul_cancel₀ _ hz, Units.val_inv_eq_inv_val AQField.a⁻¹]
  have hp : circleValue AQField.a⁻¹ AQField.q * heckeParam AQField.a⁻¹ AQField.q =
      (AQField.q : AQField) * (((AQField.a⁻¹)⁻¹ : (AQField)ˣ) : AQField) := by
    refine mul_right_cancel₀ hv ?_
    rw [mul_assoc, heckeParam, div_mul_cancel₀ _ hv]
    have h := hδ
    rw [skeinZ, Units.val_inv_eq_inv_val AQField.q] at h
    have h1 := (AQField.a⁻¹).inv_mul
    linear_combination (AQField.q : AQField) * h + (AQField.q : AQField) *
      ((AQField.a⁻¹ : (AQField)ˣ) : AQField) * h1
  rw [colouredValue_sq, e, e', ← lrIdem_eq_slot_mul_slot, markovFamily_lrIdem_mul_exchange _ hs
    hδ hp, hS, hS', inv_inv, Polynomial.eval_mul, Polynomial.eval₂_mul,
    eval_shiftedPoly_map AQField.ofQ (u := rankParam) KnotsQuivers.ofQ_X,
    eval_shiftedPoly_map AQField.ofQ (u := rankParam) KnotsQuivers.ofQ_X]

/-- A power of `a` times a polynomial in `a ^ (-2)` over `ℚ(q)` determines the polynomial. -/
theorem eq_coeff_zero_iff {x : AQField} {n : ℕ} {g : Polynomial (RatFunc ℚ)}
    (hx : x = (AQField.a : AQField) ^ n *
      g.eval₂ AQField.ofQ (((AQField.a⁻¹ : (AQField)ˣ) : AQField) ^ 2)) {c : RatFunc ℚ} :
    c = g.coeff 0 ↔ ∃ f : Polynomial (RatFunc ℚ), f.coeff 0 = c ∧
      x = (AQField.a : AQField) ^ n *
        f.eval₂ AQField.ofQ (((AQField.a⁻¹ : (AQField)ˣ) : AQField) ^ 2) := by
  refine ⟨fun h => ⟨g, h.symm, hx⟩, ?_⟩
  rintro ⟨f, rfl, hf⟩
  exact congrArg (Polynomial.coeff · 0) (injective_eval₂_ofQ
    (mul_left_cancel₀ (pow_ne_zero n AQField.a.ne_zero) (hf.symm.trans hx)))

/-- **The invariant of the unknot.** `W_λ` is the coefficient of the highest power `a ^ |λ|` in the
coloured HOMFLY-PT invariant of the unknot.  The variable `q^(1/2)` of `W_λ` is the `q` of
`ℚ(a, q)`. -/
theorem eq_unknotW_iff {W : (Fin 1 → YoungDiagram) → AQField}
    (hW : Homfly.IsColouredHomfly Knot.unknot W) (lam : YoungDiagram) {c : RatFunc ℚ} :
    c = unknotW lam ↔ ∃ f : Polynomial (RatFunc ℚ), f.coeff 0 = c ∧
      W ![lam] = (AQField.a : AQField) ^ lam.card *
        f.eval₂ AQField.ofQ (((AQField.a⁻¹ : (AQField)ˣ) : AQField) ^ 2) := by
  rw [unknotW, ← coeff_zero_shiftedPoly]
  refine eq_coeff_zero_iff ?_
  rw [LMOV.Assembly.isColouredHomfly_eq hW SkeinCount.isColouredHomfly_unknot,
    ← eval_shiftedPoly_map AQField.ofQ (u := rankParam) KnotsQuivers.ofQ_X,
    ← specializePowerSum_bracket_div]
  exact (Homfly.TorusKnot.specializePowerSum_schur_hookContent q_zpow_ne_one lam AQField.a).symm

/-- **The invariant of the Hopf link.** `W_(λμ)` is the coefficient of the highest power
`a ^ (|λ| + |μ|)` in the coloured HOMFLY-PT invariant of the Hopf link with linking number `1`, the
closure of `σ₀ σ₀`.  The variable `q^(1/2)` of `W_(λμ)` is the `q` of `ℚ(a, q)`. -/
theorem eq_hopfLinkW_iff {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}
    (hL : IsFramedClosure ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))
      ⟨L.toSphere, fun _ => 0⟩ (ReshetikhinTuraev.Component.mk _))
    {W : (Fin 2 → YoungDiagram) → AQField} (hW : Homfly.IsColouredHomfly L W)
    (lam μ : YoungDiagram) {c : RatFunc ℚ} :
    c = hopfLinkW lam μ ↔ ∃ f : Polynomial (RatFunc ℚ), f.coeff 0 = c ∧
      W ![lam, μ] = (AQField.a : AQField) ^ (lam.card + μ.card) *
        f.eval₂ AQField.ofQ (((AQField.a⁻¹ : (AQField)ˣ) : AQField) ^ 2) := by
  rw [hopfLinkW, ← coeff_zero_shiftedPoly, ← coeff_zero_shiftedPoly, ← Polynomial.mul_coeff_zero]
  refine eq_coeff_zero_iff ?_
  rw [LMOV.Assembly.isColouredHomfly_eq hW (isColouredHomfly_colouredValue (lab := id) hL
    (fun x => by rw [strandPerm_sq]; rfl) (fun _ => rfl) (fun c => ⟨c, rfl⟩)
    fun x y h => (show x = y from h) ▸ Equiv.Perm.SameCycle.refl _ _)]
  exact colouredValue_sq_eq lam μ

end TopologicalVertex
