/-
The amplitude of markings on one leg from the connected correlators.
-/
import Canon.Lemmas.Combinatorics.GraphSum.Cumulant
import Canon.Lemmas.Homfly.TorusKnot.FramingPairing
import Canon.Lemmas.TopologicalVertex.Continuation.Insertion
import Canon.Lemmas.TopologicalVertex.FramedLeg

/-!
# Markings on one leg

With every marking on the first leg, of framing `F - 1`, the amplitude of the vertex is up to the
sign of the total of the parts the evaluated framed product, so it is the sum over the gatherings
of the markings of products of the connected correlators of the framed vertex with one leg.

## Main results

* `TopologicalVertex.OneLeg.amplitude_one_leg`: the amplitude as a framed product.
* `TopologicalVertex.OneLeg.setPartitionSum_eq_markingAmplitude`: gatherings of connected
  correlators give the amplitude.
-/

noncomputable section

open Finset MvPolynomial SymmetricFunction Homfly.TorusKnot TopologicalVertex.Continuation
  GraphSum

namespace TopologicalVertex.OneLeg

/-- The vertex form with two empty legs is the value at `-1/ς(k)` after the unit framing and the
sign of the degree. -/
theorem vertexForm_one_one (G : MvPolynomial ℕ (LaurentSeries ℂ)) :
    vertexForm G 1 1 = evalScaled 1 0 (framing 1 (scaleMap (-1) G)) := by
  refine LinearMap.congr_fun (Continuation.schurPowerBasis.ext
    (f₁ := ((vertexForm (K := ℂ)).flip 1).flip 1)
    (f₂ := { toFun := fun H => evalScaled 1 0 (framing 1 (scaleMap (-1) H))
             map_add' := fun H H' => by simp only [map_add]
             map_smul' := fun c H => by
              rw [map_smul, map_smul, MvPolynomial.smul_eq_C_mul, map_mul, RingHom.id_apply,
                smul_eq_mul]
              simp [evalScaled] }) fun V => ?_) G
  have h1 : Continuation.schurPower (L := LaurentSeries ℂ) ⊥ = 1 := by
    rw [Continuation.schurPower, schur_empty, map_one]
  have hs : scaleMap (-1) (Continuation.schurPower (L := LaurentSeries ℂ) V) =
      ((-1) ^ V.card : LaurentSeries ℂ) • Continuation.schurPower V := by
    have h := specializePowerSum_schur_scale (-1 : MvPolynomial ℕ (LaurentSeries ℂ))
      (fun k => X (k - 1)) V
    rw [MvPolynomial.smul_eq_C_mul, map_pow, map_neg, map_one, Continuation.schurPower, ← h,
      ← AlgHom.coe_toRingHom, ringHom_specializePowerSum]
    refine DFunLike.congr_fun (congrArg aeval (funext fun m =>
      completeOfPowerSum_congr (fun k hk => ?_) (m + 1))) (schur ℚ V)
    simp [scaleMap, Nat.sub_add_cancel hk]
  have hq : qPow ((V.kappa : ℂ) / 2) = halfPow (V.kappa : ℂ) := by
    rw [halfPow, expPow_eq_qPow, Rat.smul_def]
    congr 1
    push_cast
    ring
  have hv := framedLeg_eq 1 V
  rw [framedLeg, sub_self, zero_mul, zero_div, ← expPow_eq_qPow, expPow_zero, mul_one, one_mul,
    hq] at hv
  simp only [LinearMap.flip_apply, LinearMap.coe_mk, AddHom.coe_mk, schurPowerBasis_apply]
  show vertexForm (Continuation.schurPower V) 1 1 =
    evalScaled 1 0 (framing 1 (scaleMap (-1) (Continuation.schurPower V)))
  have hvf := vertexForm_schurPower (K := ℂ) V ⊥ ⊥
  rw [h1] at hvf
  rw [hvf, hs, map_smul, Continuation.framing_schurPower, mul_one, MvPolynomial.smul_eq_C_mul,
    MvPolynomial.smul_eq_C_mul, map_mul, map_mul]
  simp only [evalScaled, MvPolynomial.eval_C] at hv ⊢
  rw [Continuation.schurPower, ← hv, ← mul_assoc, ← pow_add]
  have hsign : ((-1 : LaurentSeries ℂ)) ^ (V.card + V.card) = 1 := by
    rw [← two_mul, pow_mul]
    exact (congrArg (· ^ V.card) (by ring)).trans (one_pow _)
  exact ((congrArg (· * _) hsign).trans (one_mul _)).symm

/-- **The amplitude with one leg is the evaluated framed product** with the sign of the total of
the parts. -/
theorem amplitude_one_leg {F : ℂ} (hF : F ≠ 0) (f : Fin 3 → ℂ) (hf : f 0 = F - 1) (L : List ℕ+) :
    amplitude f ↑(L.map fun w : ℕ+ => (w : ℕ)) 0 0 =
      (L.map fun w : ℕ+ => ((-1) ^ (w : ℕ) : LaurentSeries ℂ)).prod *
        evalScaled 1 0 (framedProduct F (L.map fun w : ℕ+ => ((w : ℕ) : ℤ))) := by
  have hone : ∀ g : ℂ, framing g (powerProduct (L := LaurentSeries ℂ) 0) = 1 := fun g => by
    simp [powerProduct, framing_one]
  have hX : powerProduct (L := LaurentSeries ℂ) ↑(L.map fun w : ℕ+ => (w : ℕ)) =
      specializePowerSum (fun k => (X (k - 1) : MvPolynomial ℕ (LaurentSeries ℂ)))
        (L.map fun w : ℕ+ => powerSum ℚ (w : ℕ)).prod := by
    rw [powerProduct, Multiset.map_coe, Multiset.prod_coe, map_list_prod, List.map_map,
      List.map_map]
    refine congrArg List.prod (List.map_congr_left fun w _ => ?_)
    have h := specializePowerSum_apply_powerSum
      (fun k => (X (k - 1) : MvPolynomial ℕ (LaurentSeries ℂ))) ((w : ℕ) - 1)
    rw [Nat.sub_add_cancel (show 1 ≤ (w : ℕ) from w.pos)] at h
    exact h.symm
  have hs : ∀ L : List ℕ+, scaleMap (-1 : LaurentSeries ℂ)
      (powerProduct ↑(L.map fun w : ℕ+ => (w : ℕ))) =
      C ((L.map fun w : ℕ+ => ((-1) ^ (w : ℕ) : LaurentSeries ℂ)).prod) *
        powerProduct ↑(L.map fun w : ℕ+ => (w : ℕ)) := by
    intro L
    induction L with
    | nil => simp [powerProduct]
    | cons w L ih =>
      rw [List.map_cons, ← Multiset.cons_coe, powerProduct_cons, map_mul, ih,
        List.map_cons, List.prod_cons, map_mul]
      simp [scaleMap, Nat.sub_add_cancel (show 1 ≤ (w : ℕ) from w.pos)]
      ring
  rw [amplitude, hone, hone, vertexForm_one_one, scaleMap_framing, Continuation.framing_framing,
    hs L, ← MvPolynomial.smul_eq_C_mul, map_smul, MvPolynomial.smul_eq_C_mul, map_mul, hf,
    show (1 : ℂ) + (F - 1) = F by ring, hX, framing_prod_powerSum hF]
  simp [evalScaled]

/-- Changing the values of the flags inside the weight. -/
theorem setPartitionSum_comp {R A B H : Type*} [CommRing R] [Algebra ℚ R] [Fintype H]
    (φ : Multiset B → R) (g : A → B) (w : H → A) :
    setPartitionSum φ (g ∘ w) = setPartitionSum (fun M => φ (M.map g)) w := by
  simp only [setPartitionSum, labelledSum, weight, valuesAt, Multiset.map_map]

/-- **Gatherings of connected correlators give the amplitude of the markings on the first leg.** -/
theorem setPartitionSum_eq_markingAmplitude {F : ℂ} (hF : F ≠ 0) (f : Fin 3 → ℂ) (hf : f 0 = F - 1)
    (φ : Multiset (Fin 3 × ℕ) → LaurentSeries ℂ) (hφ0 : φ 0 = 0)
    (hφ : ∀ {h : ℕ} (w : Fin (h + 1) → ℕ+), φ ↑(List.ofFn fun i => ((0 : Fin 3), (w i : ℕ))) =
      (∏ i, (-1) ^ (w i : ℕ)) * connectedCorrelator (framedLeg F) w)
    {H : Type*} [Fintype H] (v : H → Fin 3 × ℕ) (hleg : ∀ x, (v x).1 = 0)
    (hpos : ∀ x, 0 < (v x).2) :
    setPartitionSum φ v = markingAmplitude f (univ.val.map v) := by
  set u : H → ℕ+ := fun x => ⟨(v x).2, hpos x⟩
  set p : ℕ+ → Fin 3 × ℕ := fun k => (0, (k : ℕ))
  have hv : v = p ∘ u := funext fun x => Prod.ext (hleg x) rfl
  set G : List ℕ+ → LaurentSeries ℂ := fun L =>
    (L.map fun w : ℕ+ => ((-1) ^ (w : ℕ) : LaurentSeries ℂ)).prod *
      evalScaled 1 0 (framedProduct F (L.map fun w : ℕ+ => ((w : ℕ) : ℤ)))
  have hG : G [] = 1 := by simp [G, framedProduct]
  obtain ⟨L, hL⟩ : ∃ L : List ℕ+, univ.val.map u = ↑L := ⟨_, (Multiset.coe_toList _).symm⟩
  rw [hv, setPartitionSum_comp, setPartitionSum_eq_of_cumulant (φ := fun M => φ (M.map p))
    (by rw [Multiset.map_zero, hφ0]) hG (fun K K' hK => ?_) (fun m K => ?_) u hL]
  · have h0 : legParts (univ.val.map (p ∘ u)) 0 = ↑(L.map fun w : ℕ+ => (w : ℕ)) := by
      rw [legParts, Multiset.filter_eq_self.2 fun x hx => ?_, Multiset.map_map,
        show Prod.snd ∘ p ∘ u = (fun w : ℕ+ => (w : ℕ)) ∘ u from rfl,
        ← Multiset.map_map (fun w : ℕ+ => (w : ℕ)) u, hL, Multiset.map_coe]
      · obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
        rfl
    have hne : ∀ i : Fin 3, i ≠ 0 → legParts (univ.val.map (p ∘ u)) i = 0 := fun i hi => by
      rw [legParts, Multiset.filter_eq_nil.2 fun x hx => ?_, Multiset.map_zero]
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
      exact fun e => hi e.symm
    rw [markingAmplitude, h0, hne 1 (by decide), hne 2 (by decide), amplitude_one_leg hF f hf]
  · simp only [G]
    rw [framedProduct_perm hF hK, (hK.map _).prod_eq]
  · obtain ⟨h, w, rfl⟩ : ∃ (h : ℕ) (w : Fin h → ℕ+), K = List.ofFn w :=
      ⟨K.length, K.get, (List.ofFn_get K).symm⟩
    have hparts : (∏ i, (((Fin.cons m w : Fin (h + 1) → ℕ+) i : ℕ) : LaurentSeries ℂ)) *
        HahnSeries.C (∏ i, (((Fin.cons m w : Fin (h + 1) → ℕ+) i : ℕ) : ℂ)⁻¹) = 1 := by
      have : CharZero (LaurentSeries ℂ) :=
        charZero_of_injective_ringHom (algebraMap ℚ (LaurentSeries ℂ)).injective
      simp only [map_prod, map_inv₀, map_natCast]
      rw [← Finset.prod_mul_distrib, Finset.prod_eq_one]
      exact fun i _ => mul_inv_cancel₀ (Nat.cast_ne_zero.2 (PNat.ne_zero _))
    have hmap : cumulant (fun S => evalScaled 1 0
        (framedProduct F (S.map fun w : ℕ+ => ((w : ℕ) : ℤ)))) m (List.ofFn w) =
        evalScaled 1 0 (cumulant (framedProduct F) ((m : ℕ) : ℤ)
          (List.ofFn fun i => ((w i : ℕ) : ℤ))) := by
      rw [show (List.ofFn fun i => ((w i : ℕ) : ℤ)) =
          (List.ofFn w).map (fun w : ℕ+ => ((w : ℕ) : ℤ)) by rw [List.map_ofFn]; rfl,
        cumulant_map (fun w : ℕ+ => ((w : ℕ) : ℤ)) (framedProduct F) rfl]
      exact (map_connectedPart (evalScaled 1 0)
        (fun S => framedProduct F ((m :: S).map fun w : ℕ+ => ((w : ℕ) : ℤ)))
        (fun S => framedProduct F (S.map fun w : ℕ+ => ((w : ℕ) : ℤ))) rfl _).symm
    rw [Multiset.map_coe, List.map_cons, List.map_ofFn,
      show p m :: List.ofFn (p ∘ w) =
        List.ofFn fun i => ((0 : Fin 3), (((Fin.cons m w : Fin (h + 1) → ℕ+) i : ℕ+) : ℕ)) by
        rw [List.ofFn_succ]; rfl,
      hφ, cumulant_mul_prod _ _ (by simp [framedProduct]), connectedCorrelator_eq_smul,
      orderedCorrelator_framedLeg hF, nsmul_eq_mul, Nat.cast_prod, hmap,
      ← mul_assoc ((∏ i, (((Fin.cons m w : Fin (h + 1) → ℕ+) i : ℕ) : LaurentSeries ℂ))), hparts,
      one_mul, List.map_cons, List.prod_cons, List.map_ofFn, List.prod_ofFn, Fin.prod_univ_succ]
    simp

end TopologicalVertex.OneLeg
