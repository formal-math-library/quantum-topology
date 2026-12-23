import Canon.Lemmas.Soergel.Singular.Base.Evaluation
import Canon.Lemmas.Soergel.Singular.GeneratedPieces
import Canon.Lemmas.Soergel.Singular.Restriction

/-!
# The crossing of colours `c + 1` and one as a retract of two smaller crossings

The complex of a crossing of colours `c + 1` and one, over the strands at the end cut, is a strict
retract of the composite of the crossings of colours `c` and one and of one and one, restricted on
the left to the variables of the crossing of colours `c + 1` and one.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.Base.exists_retraction`.
-/

open Polynomial TensorProduct

noncomputable section

namespace Soergel.Singular.Base

open GradedBimoduleComplex

variable (k : Type) [CommRing k] (c : ℕ) (e : Bool)

/-- The composite with the variables of the crossing of colours `c + 1` and one on the left. -/
def split : GradedBimoduleComplex k (pairWeight (c + 1) 1) (endWeight c) :=
  (composite k c e).restrictLeft (startVar k c) (startVar_family k c)

/-- A term of the composite in the restricted complex. -/
def splitMap (i : Fin (min c 1 + 1)) (j : Fin (min 1 1 + 1)) :
    Plane k c →ₗ[k] (split k c e).carrier :=
  planeMap k c e i j

/-- The component of the restricted complex in a term. -/
def splitProj (i : Fin (min c 1 + 1)) (j : Fin (min 1 1 + 1)) :
    (split k c e).carrier →ₗ[k] Vertex k c i j :=
  vertexProj k c e i j

/-- An element of a term in the restricted complex. -/
def splitIncl (i : Fin (min c 1 + 1)) (j : Fin (min 1 1 + 1)) :
    Vertex k c i j →ₗ[k] (split k c e).carrier :=
  vertexIncl k c e i j

variable {k c e} {i : Fin (min c 1 + 1)} {j : Fin (min 1 1 + 1)}

theorem splitMap_apply (t : Plane k c) :
    splitMap k c e i j t = splitIncl k c e i j (planeEval k c i j t) := rfl

theorem splitMap_outerValue_mul (y : Fin (c + 1) ⊕ Fin 1) (t : Plane k c) :
    splitMap k c e i j (C (outerValue k c y) * t) =
      (split k c e).xl y (splitMap k c e i j t) :=
  (leftAct_startVar y t).symm

theorem splitMap_C_X_mul (t : Plane k c) :
    splitMap k c e i j (C X * t) = -(split k c e).xl (.inr 0) (splitMap k c e i j t) := by
  rw [← splitMap_outerValue_mul, ← map_neg (splitMap k c e i j)]
  congr 1
  show C X * t = -(C (-X) * t)
  rw [map_neg C]
  ring

theorem splitMap_C_C_X_mul (y : EndVar c) (t : Plane k c) :
    splitMap k c e i j (C (C (MvPolynomial.X y)) * t) =
      (split k c e).xr y (splitMap k c e i j t) :=
  planeMap_C_C_X_mul y t

theorem vertexProj_vertexIncl (z : Vertex k c i j) :
    vertexProj k c e i j (vertexIncl k c e i j z) = z := by
  induction z using Balanced.induction with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | mul x y =>
    rw [vertexIncl_mul]
    refine (Balanced.fromTensor_tmul _ _ _ _ _ _ _ _).trans ?_
    exact congrArg₂ (· * ·) (congrArg _ (extProj_extSingle i x))
        (congrArg _ (extProj_extSingle j y))

theorem vertexProj_vertexIncl_of_ne {i' : Fin (min c 1 + 1)} {j' : Fin (min 1 1 + 1)}
    (h : i ≠ i' ∨ j ≠ j') (z : Vertex k c i' j') :
    vertexProj k c e i j (vertexIncl k c e i' j' z) = 0 := by
  induction z using Balanced.induction with
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | mul x y =>
    rw [vertexIncl_mul]
    refine (Balanced.fromTensor_tmul _ _ _ _ _ _ _ _).trans ?_
    rcases h with h | h
    · refine (congrArg (· * _) ((congrArg _ (extProj_extSingle_of_ne h x)).trans
        (map_zero _))).trans (zero_mul _)
    · refine (congrArg (_ * ·) ((congrArg _ (extProj_extSingle_of_ne h y)).trans
        (map_zero _))).trans (mul_zero _)

theorem splitProj_splitMap (t : Plane k c) :
    splitProj k c e i j (splitMap k c e i j t) = planeEval k c i j t :=
  vertexProj_vertexIncl _

theorem splitProj_splitMap_of_ne {i' : Fin (min c 1 + 1)} {j' : Fin (min 1 1 + 1)}
    (h : i ≠ i' ∨ j ≠ j') (t : Plane k c) :
    splitProj k c e i j (splitMap k c e i' j' t) = 0 :=
  vertexProj_vertexIncl_of_ne h _

/-- The four terms fill the restricted complex. -/
theorem split_induction (hc : 1 ≤ c) {motive : (split k c e).carrier → Prop}
    (h₀₀ : ∀ t, motive (splitMap k c e (termZero c) (termZero 1) t))
    (h₀₁ : ∀ t, motive (splitMap k c e (termZero c) (termOne le_rfl) t))
    (h₁₀ : ∀ t, motive (splitMap k c e (termOne hc) (termZero 1) t))
    (h₁₁ : ∀ t, motive (splitMap k c e (termOne hc) (termOne le_rfl) t))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (m : (split k c e).carrier) :
    motive m := by
  suffices h : ∀ x : (composite k c e).carrier, motive x from h m
  intro x
  have hx : x ∈ ⨆ i, ⨆ j, LinearMap.range (planeMap k c e i j) :=
    (composite_eq_top k c e).symm ▸ Submodule.mem_top
  have h0 : motive (0 : (composite k c e).carrier) := by
    have h := h₀₀ 0
    rw [show splitMap k c e (termZero c) (termZero 1) 0 = 0 from map_zero _] at h
    exact h
  induction hx using Submodule.iSup_induction' with
  | mem i x hx =>
    induction hx using Submodule.iSup_induction' with
    | mem j x hx =>
      obtain ⟨t, rfl⟩ := hx
      rcases eq_termZero_or_termOne hc i with rfl | rfl <;>
        rcases eq_termZero_or_termOne le_rfl j with rfl | rfl
      exacts [h₀₀ t, h₀₁ t, h₁₀ t, h₁₁ t]
    | zero => exact h0
    | add x y _ _ hx hy => exact add x y hx hy
  | zero => exact h0
  | add x y _ _ hx hy => exact add x y hx hy

/-- The two terms fill the crossing. -/
theorem merged_induction {motive : (merged k c e).carrier → Prop}
    (h₀ : ∀ P, motive (mergedMap k c e (termZero (c + 1)) P))
    (h₁ : ∀ P, motive (mergedMap k c e (mergedOne c) P))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (m : (merged k c e).carrier) :
    motive m := by
  have hm : m ∈ ⨆ i, LinearMap.range (mergedMap k c e i) :=
    (merged_eq_top k c e).symm ▸ Submodule.mem_top
  induction hm using Submodule.iSup_induction' with
  | mem i x hx =>
    obtain ⟨P, rfl⟩ := hx
    rcases eq_termZero_or_termOne (Nat.le_add_left 1 c) i with rfl | rfl
    exacts [h₀ P, h₁ P]
  | zero => simpa using h₀ 0
  | add x y _ _ hx hy => exact add x y hx hy

/-! ### The two maps -/

variable (k c e) in
/-- The inclusion of the crossing: `1 ↦ 1` in the larger term, the sum of both ones in the
smaller. -/
def intoSplitHigh (hc : 1 ≤ c) : High (secondRoot k c) (restPoly k c) →ₗ[k] (split k c e).carrier :=
  descend _ ((splitMap k c e (termZero c) (termOne le_rfl) +
      splitMap k c e (termOne hc) (termZero 1)) ∘ₗ (CAlgHom (R := k)).toLinearMap) fun P => by
    show splitMap k c e (termZero c) (termOne le_rfl) (C (P * _)) +
      splitMap k c e (termOne hc) (termZero 1) (C (P * _)) = 0
    rw [C_mul, splitMap_apply, splitMap_apply, map_mul (planeEval k c (termZero c)
        (termOne le_rfl)),
      map_mul (planeEval k c (termOne hc) (termZero 1)),
      planeEval_highTarget (.inr rfl), planeEval_highTarget (.inl rfl), mul_zero, mul_zero,
      map_zero, map_zero, add_zero]

variable (k c e) in
/-- The inclusion of the larger term. -/
def intoSplitLow :
    Low (firstRoot k c) (secondRoot k c) (restPoly k c) →ₗ[k] (split k c e).carrier :=
  descend _ (splitMap k c e (termZero c) (termZero 1) ∘ₗ (CAlgHom (R := k)).toLinearMap) fun P => by
    show splitMap k c e (termZero c) (termZero 1) (C (P * _)) = 0
    rw [C_mul, splitMap_apply, map_mul (planeEval k c (termZero c) (termZero 1)),
        planeEval_lowTarget, mul_zero, map_zero]

variable (k c e) in
/-- The composite onto the crossing. -/
def ontoMerged (hc : 1 ≤ c) : (split k c e).carrier →ₗ[k] (merged k c e).carrier :=
  ofLowMerged k c e ∘ₗ (toLow _ _ _).restrictScalars k ∘ₗ
      (exists_vertexLift_neither k c).choose.toLinearMap ∘ₗ
      splitProj k c e (termZero c) (termZero 1) +
    ofHighMerged k c e ∘ₗ
      ((exists_vertexLift_fst k c).choose.toLinearMap ∘ₗ
          splitProj k c e (termZero c) (termOne le_rfl) +
        (toHighSnd _ _ _).restrictScalars k ∘ₗ
          (exists_vertexLift_snd k c hc).choose.toLinearMap ∘ₗ
          splitProj k c e (termOne hc) (termZero 1))

variable (k c e) in
/-- The crossing into the composite. -/
def intoSplit (hc : 1 ≤ c) : (merged k c e).carrier →ₗ[k] (split k c e).carrier :=
  intoSplitLow k c e ∘ₗ (exists_mergedLift_low k c).choose.toLinearMap ∘ₗ
      mergedProj k c e (termZero (c + 1)) +
    intoSplitHigh k c e hc ∘ₗ (exists_mergedLift_high k c).choose.toLinearMap ∘ₗ
      mergedProj k c e (mergedOne c)

theorem termZero_ne_termOne {n : ℕ} (hn : 1 ≤ n) : termZero n ≠ termOne hn :=
  fun h => absurd (congrArg Fin.val h) (by simp [termZero, termOne])

theorem mergedProj_mergedMap {i : Fin (min (c + 1) 1 + 1)} (P : (EndRing k c)[X]) :
    mergedProj k c e i (mergedMap k c e i P) = mergedEval k c i P := by
  rw [mergedMap_apply]
  induction mergedEval k c i P using Balanced.induction with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | mul x y =>
    rw [mergedIncl_mul]
    refine (Balanced.fromTensor_tmul _ _ _ _ _ _ _ _).trans ?_
    exact congrArg₂ (· * ·) (congrArg _ (crossingProj_crossingSingle i x))
      (congrArg _ ((ofPoly k (endWeight c)).symm_apply_apply y))

theorem mergedProj_mergedMap_of_ne {i i' : Fin (min (c + 1) 1 + 1)} (h : i ≠ i')
    (P : (EndRing k c)[X]) : mergedProj k c e i (mergedMap k c e i' P) = 0 := by
  rw [mergedMap_apply]
  induction mergedEval k c i' P using Balanced.induction with
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | mul x y =>
    rw [mergedIncl_mul]
    refine (Balanced.fromTensor_tmul _ _ _ _ _ _ _ _).trans ?_
    exact (congrArg (· * _) ((congrArg _ (crossingProj_crossingSingle_of_ne h x)).trans
      (map_zero _))).trans (zero_mul _)

variable (hc : 1 ≤ c)

theorem ontoMerged_zero_zero (t : Plane k c) :
    ontoMerged k c e hc (splitMap k c e (termZero c) (termZero 1) t) =
      ofLowMerged k c e (toLow _ _ _ (neitherHom k c t)) := by
  simp only [ontoMerged, LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.restrictScalars_apply]
  rw [splitProj_splitMap, (exists_vertexLift_neither k c).choose_spec,
    splitProj_splitMap_of_ne (.inr (termZero_ne_termOne le_rfl).symm),
    splitProj_splitMap_of_ne (.inl (termZero_ne_termOne hc).symm)]
  simp

theorem ontoMerged_zero_one (t : Plane k c) :
    ontoMerged k c e hc (splitMap k c e (termZero c) (termOne le_rfl) t) =
      ofHighMerged k c e (fstHom k c t) := by
  simp only [ontoMerged, LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.restrictScalars_apply]
  rw [splitProj_splitMap, (exists_vertexLift_fst k c).choose_spec,
    splitProj_splitMap_of_ne (.inr (termZero_ne_termOne le_rfl)),
    splitProj_splitMap_of_ne (.inl (termZero_ne_termOne hc).symm)]
  simp

theorem ontoMerged_one_zero (t : Plane k c) :
    ontoMerged k c e hc (splitMap k c e (termOne hc) (termZero 1) t) =
      ofHighMerged k c e (toHighSnd _ _ _ (sndHom k c t)) := by
  simp only [ontoMerged, LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.restrictScalars_apply]
  rw [splitProj_splitMap, (exists_vertexLift_snd k c hc).choose_spec,
    splitProj_splitMap_of_ne (.inl (termZero_ne_termOne hc)),
    splitProj_splitMap_of_ne (.inl (termZero_ne_termOne hc))]
  simp

theorem ontoMerged_one_one (t : Plane k c) :
    ontoMerged k c e hc (splitMap k c e (termOne hc) (termOne le_rfl) t) = 0 := by
  simp only [ontoMerged, LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.restrictScalars_apply]
  rw [splitProj_splitMap_of_ne (.inl (termZero_ne_termOne hc)),
    splitProj_splitMap_of_ne (.inl (termZero_ne_termOne hc)),
    splitProj_splitMap_of_ne (.inr (termZero_ne_termOne le_rfl))]
  simp

theorem intoSplit_zero (P : (EndRing k c)[X]) :
    intoSplit k c e hc (mergedMap k c e (termZero (c + 1)) P) =
      splitMap k c e (termZero c) (termZero 1) (C P) := by
  simp only [intoSplit, LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [mergedProj_mergedMap, (exists_mergedLift_low k c).choose_spec,
    mergedProj_mergedMap_of_ne (termZero_ne_termOne _).symm, map_zero, map_zero, add_zero]
  rfl

theorem intoSplit_one (P : (EndRing k c)[X]) :
    intoSplit k c e hc (mergedMap k c e (mergedOne c) P) =
      splitMap k c e (termZero c) (termOne le_rfl) (C P) +
        splitMap k c e (termOne hc) (termZero 1) (C P) := by
  simp only [intoSplit, LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [mergedProj_mergedMap, (exists_mergedLift_high k c).choose_spec,
    mergedProj_mergedMap_of_ne (termZero_ne_termOne _), map_zero, map_zero, zero_add]
  rfl

/-! ### The identities -/

/-- A scalar acts on a quotient as the class of its image. -/
theorem mk_algebraMap_mul {S W : Type*} [CommRing S] [CommRing W] [Algebra S W] (I : Ideal W)
    (P : S) (x : W ⧸ I) : Ideal.Quotient.mk I (algebraMap S W P) * x = P • x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, ← Algebra.smul_def]
  rfl

theorem neitherHom_C_mul (P : (EndRing k c)[X]) (t : Plane k c) :
    neitherHom k c (C P * t) = P • neitherHom k c t := by
  rw [map_mul]
  exact mk_algebraMap_mul (W := TwoValued (firstRoot k c) (secondRoot k c)) _ P _

theorem sndHom_C_mul (P : (EndRing k c)[X]) (t : Plane k c) :
    sndHom k c (C P * t) = P • sndHom k c t := by
  rw [map_mul]
  exact mk_algebraMap_mul (W := TwoValued (firstRoot k c) (secondRoot k c)) _ P _

theorem fstHom_C_mul (P : (EndRing k c)[X]) (t : Plane k c) :
    fstHom k c (C P * t) = P • fstHom k c t := by
  rw [map_mul, show fstHom k c (C P) = Ideal.Quotient.mk _ (algebraMap _ _ P) by
    rw [fstHom_apply, aeval_C]]
  exact mk_algebraMap_mul _ _ _

theorem ofLowMerged_smul (P : (EndRing k c)[X]) {φ : (merged k c e).carrier →ₗ[k]
    (merged k c e).carrier}
    (hφ : ∀ i Q, mergedMap k c e i (P * Q) = φ (mergedMap k c e i Q))
    (x : Low (firstRoot k c) (secondRoot k c) (restPoly k c)) :
    ofLowMerged k c e (P • x) = φ (ofLowMerged k c e x) := by
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact hφ _ Q

theorem ofHighMerged_smul (P : (EndRing k c)[X]) {φ : (merged k c e).carrier →ₗ[k]
    (merged k c e).carrier}
    (hφ : ∀ i Q, mergedMap k c e i (P * Q) = φ (mergedMap k c e i Q))
    (x : High (secondRoot k c) (restPoly k c)) :
    ofHighMerged k c e (P • x) = φ (ofHighMerged k c e x) := by
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact hφ _ Q

/-- The projection is linear over `Q[β]`. -/
theorem ontoMerged_of_mul (P : (EndRing k c)[X])
    {ψ : (split k c e).carrier →ₗ[k] (split k c e).carrier}
    {φ : (merged k c e).carrier →ₗ[k] (merged k c e).carrier}
    (hψ : ∀ i j t, splitMap k c e i j (C P * t) = ψ (splitMap k c e i j t))
    (hφ : ∀ i Q, mergedMap k c e i (P * Q) = φ (mergedMap k c e i Q))
    (m : (split k c e).carrier) : ontoMerged k c e hc (ψ m) = φ (ontoMerged k c e hc m) := by
  induction m using split_induction hc with
  | h₀₀ t =>
    rw [← hψ, ontoMerged_zero_zero, ontoMerged_zero_zero, neitherHom_C_mul, map_smul,
      ofLowMerged_smul P hφ]
  | h₀₁ t =>
    rw [← hψ, ontoMerged_zero_one, ontoMerged_zero_one, fstHom_C_mul, ofHighMerged_smul P hφ]
  | h₁₀ t =>
    rw [← hψ, ontoMerged_one_zero, ontoMerged_one_zero, sndHom_C_mul, map_smul,
      ofHighMerged_smul P hφ]
  | h₁₁ t => rw [← hψ, ontoMerged_one_one, ontoMerged_one_one, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The inclusion is linear over `Q[β]`. -/
theorem intoSplit_of_mul (P : (EndRing k c)[X])
    {ψ : (split k c e).carrier →ₗ[k] (split k c e).carrier}
    {φ : (merged k c e).carrier →ₗ[k] (merged k c e).carrier}
    (hψ : ∀ i j t, splitMap k c e i j (C P * t) = ψ (splitMap k c e i j t))
    (hφ : ∀ i Q, mergedMap k c e i (P * Q) = φ (mergedMap k c e i Q))
    (m : (merged k c e).carrier) : intoSplit k c e hc (φ m) = ψ (intoSplit k c e hc m) := by
  induction m using merged_induction with
  | h₀ Q => rw [← hφ, intoSplit_zero, intoSplit_zero, C_mul, hψ]
  | h₁ Q => rw [← hφ, intoSplit_one, intoSplit_one, C_mul, hψ, hψ, map_add]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem toLow_neither_X_sub_secondRoot_mul (t : Plane k c) :
    toLow _ _ _ (neitherHom k c ((X - C (C (secondRoot k c))) * t)) =
      diffHighLow (firstRoot k c) (secondRoot k c) (restPoly k c) (fstHom k c t) := by
  rw [← LinearMap.congr_fun (toLow_comp_diffFstLow _ _ _) (fstHom k c t), LinearMap.comp_apply,
    fstHom_apply, diffFstLow_mk, neitherHom_apply, map_mul (AdjoinRoot.mk _),
    map_sub (AdjoinRoot.mk _), AdjoinRoot.mk_X, AdjoinRoot.mk_C, ← evalMiddle_mk,
    Algebra.smul_def]
  exact congrArg (fun x => toLow _ _ _ (neitherMk _ _ _ x)) (mul_middle_sub_eq _ _ _)

theorem toLow_neither_betweenRoot_sub_mul (t : Plane k c) :
    toLow _ _ _ (neitherHom k c ((betweenRoot k c - C X) * t)) =
      diffHighLow (firstRoot k c) (secondRoot k c) (restPoly k c)
        (toHighSnd _ _ _ (sndHom k c t)) := by
  refine Eq.trans ?_ (LinearMap.congr_fun (toLow_comp_diffSndLow _ _ _) (sndHom k c t))
  rw [LinearMap.comp_apply, sndHom_apply, diffSndLow_mk, neitherHom_apply,
    map_mul (AdjoinRoot.mk _), map_sub (AdjoinRoot.mk _), mk_betweenRoot, AdjoinRoot.mk_C]
  rfl

theorem aeval_betweenRoot :
    aeval (R := (EndRing k c)[X]) (C (firstRoot k c)) (betweenRoot k c) = C (secondRoot k c) := by
  rw [betweenRoot, map_sub (aeval (R := (EndRing k c)[X]) (C (firstRoot k c))), aeval_C, aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply, C_add, add_sub_cancel_left]

theorem fstHom_betweenRoot_sub_mul (t : Plane k c) :
    fstHom k c ((betweenRoot k c - C X) * t) =
      Ideal.Quotient.mk _ ((C (secondRoot k c) - X) * aeval (C (firstRoot k c)) t) := by
  rw [fstHom_apply, map_mul (aeval (R := (EndRing k c)[X]) (C (firstRoot k c))),
    map_sub (aeval (R := (EndRing k c)[X]) (C (firstRoot k c))), aeval_betweenRoot, aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply]

theorem sndHom_X_sub_secondRoot_mul (t : Plane k c) :
    sndHom k c ((X - C (C (secondRoot k c))) * t) =
      sndMk _ _ _ (aeval (C (firstRoot k c)) t •
        (middle (firstRoot k c) (secondRoot k c) -
          algebraMap (EndRing k c)[X] _ (C (secondRoot k c)))) := by
  rw [sndHom_apply, map_mul (AdjoinRoot.mk _), map_sub (AdjoinRoot.mk _), AdjoinRoot.mk_X,
    AdjoinRoot.mk_C, ← evalMiddle_mk]
  exact congrArg _ ((mul_middle_sub_eq _ _ _).trans (Algebra.smul_def _ _).symm)

theorem fst_sub_toHighSnd_eq_zero (t : Plane k c) :
    fstHom k c ((betweenRoot k c - C X) * t) -
      toHighSnd _ _ _ (sndHom k c ((X - C (C (secondRoot k c))) * t)) = 0 := by
  have h := LinearMap.congr_fun (toHigh_comp_diffBoth (firstRoot k c) (secondRoot k c)
    (restPoly k c)) (Ideal.Quotient.mk _ (aeval (C (firstRoot k c)) t))
  rw [LinearMap.add_apply, LinearMap.comp_apply, diffBothFst_mk, diffBothSnd_mk, map_neg,
    LinearMap.zero_apply, ← sub_eq_add_neg] at h
  rw [fstHom_betweenRoot_sub_mul, sndHom_X_sub_secondRoot_mul]
  exact h

theorem d_ofLowMerged (x : Low (firstRoot k c) (secondRoot k c) (restPoly k c)) :
    (merged k c e).d (ofLowMerged k c e x) =
      bif e then 0 else ofHighMerged k c e (quotLowHigh _ _ _ x) := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  cases e <;> exact d_mergedMap_zero k c P

theorem d_ofHighMerged (x : High (secondRoot k c) (restPoly k c)) :
    (merged k c e).d (ofHighMerged k c e x) =
      bif e then ofLowMerged k c e (diffHighLow _ _ _ x) else 0 := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  cases e <;> exact d_mergedMap_one k c P

/-- The projection commutes with the differentials. -/
theorem ontoMerged_d (m : (split k c e).carrier) :
    ontoMerged k c e hc ((split k c e).d m) = (merged k c e).d (ontoMerged k c e hc m) := by
  induction m using split_induction hc with
  | h₀₀ t =>
    rw [ontoMerged_zero_zero, d_ofLowMerged]
    refine (congrArg (ontoMerged k c e hc) (d_planeMap_zero_zero k c hc t)).trans ?_
    cases e
    · show ontoMerged k c false hc (splitMap k c false (termOne hc) (termZero 1) t +
        splitMap k c false (termZero c) (termOne le_rfl) t) = _
      rw [map_add, ontoMerged_one_zero, ontoMerged_zero_one, cond_false, ← map_add]
      refine congrArg _ ?_
      rw [← LinearMap.comp_apply, quotLowHigh_comp_toLow, LinearMap.add_apply,
        LinearMap.comp_apply, neitherHom_apply, evalFst_mk, quotSnd_mk, evalMiddle_mk,
        fstHom_apply, sndHom_apply, add_comm]
    · exact map_zero _
  | h₀₁ t =>
    rw [ontoMerged_zero_one, d_ofHighMerged]
    refine (congrArg (ontoMerged k c e hc) (d_planeMap_zero_one k c hc t)).trans ?_
    cases e
    · exact ontoMerged_one_one hc t
    · exact (ontoMerged_zero_zero hc _).trans (congrArg _ (toLow_neither_X_sub_secondRoot_mul t))
  | h₁₀ t =>
    rw [ontoMerged_one_zero, d_ofHighMerged]
    refine (congrArg (ontoMerged k c e hc) (d_planeMap_one_zero k c hc t)).trans ?_
    cases e
    · exact (map_neg _ _).trans (by
        rw [show ontoMerged k c false hc (planeMap k c false (termOne hc) (termOne le_rfl) t) = 0
          from ontoMerged_one_one hc t, neg_zero]; rfl)
    · exact (ontoMerged_zero_zero hc _).trans (congrArg _ (toLow_neither_betweenRoot_sub_mul t))
  | h₁₁ t =>
    rw [ontoMerged_one_one, map_zero]
    refine (congrArg (ontoMerged k c e hc) (d_planeMap_one_one k c hc t)).trans ?_
    cases e
    · exact map_zero _
    · show ontoMerged k c true hc
        (splitMap k c true (termZero c) (termOne le_rfl) ((betweenRoot k c - C X) * t) -
          splitMap k c true (termOne hc) (termZero 1) ((X - C (C (secondRoot k c))) * t)) = 0
      rw [map_sub, ontoMerged_zero_one, ontoMerged_one_zero, ← map_sub, fst_sub_toHighSnd_eq_zero,
        map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The inclusion commutes with the differentials. -/
theorem intoSplit_d (m : (merged k c e).carrier) :
    intoSplit k c e hc ((merged k c e).d m) = (split k c e).d (intoSplit k c e hc m) := by
  induction m using merged_induction with
  | h₀ P =>
    rw [d_mergedMap_zero, intoSplit_zero]
    refine Eq.trans ?_ (d_planeMap_zero_zero k c hc (C P)).symm
    cases e
    · exact (intoSplit_one hc P).trans (add_comm _ _)
    · exact map_zero _
  | h₁ P =>
    rw [d_mergedMap_one, intoSplit_one]
    refine Eq.trans ?_ ((map_add (split k c e).d _ _).trans (congrArg₂ (· + ·)
      (d_planeMap_zero_one k c hc (C P)) (d_planeMap_one_zero k c hc (C P)))).symm
    cases e
    · exact ((map_zero _).trans (add_neg_cancel _).symm)
    · show intoSplit k c true hc _ =
        splitMap k c true (termZero c) (termZero 1) ((X - C (C (secondRoot k c))) * C P) +
          splitMap k c true (termZero c) (termZero 1) ((betweenRoot k c - C X) * C P)
      rw [cond_true, intoSplit_zero, ← map_add]
      congr 1
      rw [C_mul, C_sub, betweenRoot, C_add, C_add]
      ring
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The projection after the inclusion is the identity. -/
theorem ontoMerged_intoSplit (m : (merged k c e).carrier) :
    ontoMerged k c e hc (intoSplit k c e hc m) = m := by
  induction m using merged_induction with
  | h₀ P =>
    rw [intoSplit_zero, ontoMerged_zero_zero, ← ofLowMerged_mk]
    exact congrArg _ (LinearMap.congr_fun (toLow_comp_ofLow _ _ _) (Ideal.Quotient.mk _ P))
  | h₁ P =>
    rw [intoSplit_one, map_add, ontoMerged_zero_one, ontoMerged_one_zero, ← map_add,
      ← ofHighMerged_mk]
    refine congrArg _ (Eq.trans ?_ (LinearMap.congr_fun (toHigh_comp_ofHigh (firstRoot k c)
      (secondRoot k c) (restPoly k c)) (Ideal.Quotient.mk _ P)))
    refine congrArg₂ (· + ·) ?_ rfl
    rw [fstHom_apply, aeval_C]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-! ### The bidegrees -/

theorem mem_span_of_forall {N : GradedBimoduleComplex k (pairWeight (c + 1) 1) (endWeight c)}
    {V : Type} (gen : V → N.carrier) (v : V) (F : (EndRing k c)[X] →ₗ[k] N.carrier)
    (hX : ∀ P, F (X * P) = -N.xl (.inr 0) (F P))
    (hC : ∀ y P, F (C (MvPolynomial.X y) * P) = N.xr y (F P)) (h1 : F 1 = gen v)
    (P : (EndRing k c)[X]) :
    F P ∈ Submodule.span k (Set.range fun x : V × MvPolynomial (Fin (c + 1) ⊕ Fin 1) k ×
      MvPolynomial (EndVar c) k => N.leftAct x.2.1 (N.rightAct x.2.2 (gen x.1))) := by
  have hq : ∀ (q : EndRing k c) (P : (EndRing k c)[X]), F (C q * P) = N.rightAct q (F P) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r =>
      intro P
      rw [show (C (MvPolynomial.C r) : (EndRing k c)[X]) = algebraMap k _ r from rfl,
        ← Algebra.smul_def, map_smul]
      exact (varAct_C _ N.xr_comm r _).symm
    | add p q hp hq => intro P; rw [map_add, add_mul, map_add, hp, hq, map_add]; rfl
    | mul_X p y hp =>
      intro P
      rw [C_mul, mul_assoc, hp, hC, map_mul, rightAct_X]
      rfl
  have hn : ∀ n : ℕ, F (X ^ n) = N.leftAct ((-MvPolynomial.X (.inr 0)) ^ n) (F 1) := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, map_one N.leftAct]; rfl
    | succ n ih =>
      rw [pow_succ', hX, ih, pow_succ', map_mul, Module.End.mul_apply, map_neg, leftAct_X]
      rfl
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | monomial n q =>
    rw [← C_mul_X_pow_eq_monomial, hq, hn, h1, ← leftAct_rightAct]
    exact Submodule.subset_span ⟨(v, _, q), rfl⟩

theorem exists_planeEval_eq (t : Plane k c) :
    ∃ p q : (EndRing k c)[X], ∀ i j,
      planeEval k c i j t = planeEval k c i j (C p + C q * X) := by
  obtain ⟨p, q, h⟩ := exists_eq_algebraMap_add_mul_middle (firstRoot k c) (secondRoot k c)
    (AdjoinRoot.mk _ t)
  refine ⟨p, q, fun i j => ?_⟩
  have hd : middlePoly (firstRoot k c) (secondRoot k c) ∣ t - (C p + C q * X) := by
    rw [← AdjoinRoot.mk_eq_mk, h, map_add (AdjoinRoot.mk _), map_mul (AdjoinRoot.mk _),
      AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rfl
  obtain ⟨s, hs⟩ := hd
  rw [← sub_eq_zero, ← map_sub (planeEval k c i j), hs, map_mul, planeEval_middlePoly, zero_mul]

variable (k c e) in
/-- The generators of the restricted composite: `1` and `α` in each term. -/
def splitGen : Fin (min c 1 + 1) × Fin (min 1 1 + 1) × Bool → (split k c e).carrier :=
  fun v => splitMap k c e v.1 v.2.1 (bif v.2.2 then X else 1)

theorem mem_span_splitGen (m : (split k c e).carrier) (hc : 1 ≤ c) :
    m ∈ Submodule.span k (Set.range fun x : (Fin (min c 1 + 1) × Fin (min 1 1 + 1) × Bool) ×
      MvPolynomial (Fin (c + 1) ⊕ Fin 1) k × MvPolynomial (EndVar c) k =>
        (split k c e).leftAct x.2.1 ((split k c e).rightAct x.2.2 (splitGen k c e x.1))) := by
  have h : ∀ i j t, splitMap k c e i j t ∈ Submodule.span k (Set.range fun x :
      (Fin (min c 1 + 1) × Fin (min 1 1 + 1) × Bool) ×
      MvPolynomial (Fin (c + 1) ⊕ Fin 1) k × MvPolynomial (EndVar c) k =>
        (split k c e).leftAct x.2.1 ((split k c e).rightAct x.2.2 (splitGen k c e x.1))) := by
    intro i j t
    obtain ⟨p, q, ht⟩ := exists_planeEval_eq t
    have heq : splitMap k c e i j t = splitMap k c e i j (C p + C q * X) :=
      congrArg (vertexIncl k c e i j) (ht i j)
    have hb : ∀ (b : Bool) (P : (EndRing k c)[X]),
        splitMap k c e i j (C P * bif b then X else 1) ∈ Submodule.span k (Set.range fun x :
          (Fin (min c 1 + 1) × Fin (min 1 1 + 1) × Bool) ×
          MvPolynomial (Fin (c + 1) ⊕ Fin 1) k × MvPolynomial (EndVar c) k =>
            (split k c e).leftAct x.2.1 ((split k c e).rightAct x.2.2 (splitGen k c e x.1))) :=
      fun b P => mem_span_of_forall (splitGen k c e) (i, j, b)
        (splitMap k c e i j ∘ₗ LinearMap.mulRight k (bif b then X else 1) ∘ₗ
          (CAlgHom (R := k)).toLinearMap)
        (fun P => (congrArg (splitMap k c e i j)
          ((congrArg (· * _) (map_mul C X P)).trans (mul_assoc _ _ _))).trans (splitMap_C_X_mul _))
        (fun y P => (congrArg (splitMap k c e i j)
          ((congrArg (· * _) (map_mul C _ P)).trans (mul_assoc _ _ _))).trans
          (splitMap_C_C_X_mul y _))
        (congrArg (splitMap k c e i j) ((congrArg (· * _) (map_one C)).trans (one_mul _))) P
    rw [heq, map_add]
    exact add_mem (by simpa using hb false p) (hb true q)
  induction m using split_induction hc with
  | h₀₀ t => exact h _ _ t
  | h₀₁ t => exact h _ _ t
  | h₁₀ t => exact h _ _ t
  | h₁₁ t => exact h _ _ t
  | add x y hx hy => exact add_mem hx hy

theorem planeMap_one_mem :
    planeMap k c e i j 1 ∈ (composite k c e).piece
      (-(termShift c 1 e i) - termShift 1 1 e j) (termDegree e i + termDegree e j) := by
  rw [planeMap_one]
  have hA : extSingle (restWeight 1) e i (1 : FirstRing k c i) ∈
      ((signedCrossing k c 1 e).extendScalars (restWeight 1)).piece
        (0 - termShift c 1 e i + 0) (termDegree e i) :=
    extTmul_mem_piece _ _ (single_mem_signedCrossing i (SetLike.GradedOne.one_mem))
      (MvPolynomial.isWeightedHomogeneous_one k _)
  have hB : extSingle (restWeight c) e j (1 : SecondRing k c j) ∈
      ((signedCrossing k 1 1 e).extendScalars (restWeight c)).piece
        (0 - termShift 1 1 e j + 0) (termDegree e j) :=
    extTmul_mem_piece _ _ (single_mem_signedCrossing j (SetLike.GradedOne.one_mem))
      (MvPolynomial.isWeightedHomogeneous_one k _)
  have h := tmul_mem_piece (firstCrossing k c e) (secondCrossing k c e) hA hB
  rwa [show 0 - termShift c 1 e i + 0 + (0 - termShift 1 1 e j + 0) =
    -(termShift c 1 e i) - termShift 1 1 e j by ring] at h

theorem mergedMap_one_mem (i : Fin (min (c + 1) 1 + 1)) :
    mergedMap k c e i 1 ∈ (merged k c e).piece (-(termShift (c + 1) 1 e i)) (termDegree e i) := by
  rw [mergedMap_one]
  have h := tmul_mem_piece (signedCrossing k (c + 1) 1 e) (endRegular k c)
    (single_mem_signedCrossing (e := e) i (SetLike.GradedOne.one_mem (A := squarePiece k (c + 1)
        1 i)))
    (show ofPoly k (endWeight c) 1 ∈ (endRegular k c).piece 0 0 from ofPoly_one_mem)
  rwa [add_zero, add_zero, zero_sub] at h

theorem mergedMap_X_mem (i : Fin (min (c + 1) 1 + 1)) :
    mergedMap k c e i X ∈
      (merged k c e).piece (-(termShift (c + 1) 1 e i) + 2) (termDegree e i) := by
  rw [← mul_one X, mergedMap_X_mul]
  exact neg_mem ((merged k c e).xl_mem (.inr 0) _ _ _ (mergedMap_one_mem i))

theorem mergedMap_C_root_mem (i : Fin (min (c + 1) 1 + 1)) (y : Fin 1 ⊕ Fin 1) :
    mergedMap k c e i (C (-MvPolynomial.X (.inl y))) ∈
      (merged k c e).piece (-(termShift (c + 1) 1 e i) + 2) (termDegree e i) := by
  rw [C_neg, map_neg, ← mul_one (C (MvPolynomial.X (Sum.inl y) : EndRing k c)),
    mergedMap_C_X_mul]
  have h := (merged k c e).xr_mem (.inl y) _ _ _ (mergedMap_one_mem (k := k) (e := e) i)
  rw [show endWeight c (.inl y) = 2 by rcases y with r | r <;> simp [pairWeight]] at h
  exact neg_mem h

theorem mem_piece_of_eq {ι κ : Type} {wl : ι → ℤ} {wr : κ → ℤ}
    {M : GradedBimoduleComplex k wl wr} {a a' b b' : ℤ} {x y : M.carrier} (h : x ∈ M.piece a b)
    (ha : a = a') (hb : b = b') (hxy : x = y) : y ∈ M.piece a' b' :=
  ha ▸ hb ▸ hxy ▸ h

/-- The generators of the composite go to homogeneous elements of the right bidegrees. -/
theorem ontoMerged_splitGen_mem (hc : 1 ≤ c) (v : Fin (min c 1 + 1) × Fin (min 1 1 + 1) × Bool) :
    ontoMerged k c e hc (splitGen k c e v) ∈ (merged k c e).piece
      (-(termShift c 1 e v.1) - termShift 1 1 e v.2.1 + bif v.2.2 then 2 else 0)
      (termDegree e v.1 + termDegree e v.2.1) := by
  obtain ⟨i, j, b⟩ := v
  show ontoMerged k c e hc (splitMap k c e i j (bif b then X else 1)) ∈ _
  rcases eq_termZero_or_termOne hc i with rfl | rfl <;>
    rcases eq_termZero_or_termOne le_rfl j with rfl | rfl
  · rw [ontoMerged_zero_zero]
    cases b
    · simp only [cond_false]
      rw [map_one (neitherHom k c), show (1 : NeitherTerm k c) = ofLow _ _ _
          (Ideal.Quotient.mk _ 1) by rw [ofLow_mk, map_one]; rfl,
        ← LinearMap.comp_apply, toLow_comp_ofLow, LinearMap.id_apply, ofLowMerged_mk]
      refine mem_piece_of_eq (mergedMap_one_mem (k := k) (c := c) (e := e) (termZero (c + 1)))
          ?_ ?_ ?_
      · cases e <;> simp [termShift, termZero] <;> ring
      · cases e <;> simp [termDegree, termZero]
      · rfl
    · simp only [cond_true]
      rw [neitherHom_apply, AdjoinRoot.mk_X, toLow_mk,
        show AdjoinRoot.root (middlePoly (firstRoot k c) (secondRoot k c)) =
          middle (firstRoot k c) (secondRoot k c) from rfl,
        fstCoeff_middle_sub_outer_mul_eq, evalMiddle_middle, fstCoeff_middle, mul_one,
        ofLowMerged_mk, map_add, map_sub]
      refine mem_piece_of_eq (add_mem (mergedMap_C_root_mem (k := k) (c := c) (e := e)
          (termZero (c + 1)) (.inl 0))
        (sub_mem (mergedMap_C_root_mem (k := k) (c := c) (e := e) (termZero (c + 1)) (.inr 0))
          (mergedMap_X_mem (k := k) (c := c) (e := e) (termZero (c + 1))))) ?_ ?_ ?_
      · cases e <;> simp [termShift, termZero] <;> ring
      · cases e <;> simp [termDegree, termZero]
      · rfl
  · rw [ontoMerged_zero_one]
    cases b
    · simp only [cond_false]
      rw [fstHom_apply, map_one (aeval (R := (EndRing k c)[X]) (C (firstRoot k c))),
          ofHighMerged_mk]
      refine mem_piece_of_eq (mergedMap_one_mem (k := k) (c := c) (e := e) (mergedOne c)) ?_ ?_ ?_
      · cases e <;> simp [termShift, termZero, termOne] <;> ring
      · cases e <;> simp [termDegree, termZero, termOne]
      · rfl
    · simp only [cond_true]
      rw [fstHom_apply, aeval_X, ofHighMerged_mk]
      refine mem_piece_of_eq (mergedMap_C_root_mem (k := k) (c := c) (e := e) (mergedOne c)
          (.inl 0)) ?_ ?_ ?_
      · cases e <;> simp [termShift, termZero, termOne] <;> ring
      · cases e <;> simp [termDegree, termZero, termOne]
      · rfl
  · rw [ontoMerged_one_zero]
    cases b
    · simp only [cond_false]
      rw [sndHom_apply, toHighSnd_mk, map_one (AdjoinRoot.mk _),
        show fstCoeff (firstRoot k c) (secondRoot k c) 1 = 0 by
          simpa using fstCoeff_algebraMap (firstRoot k c) (secondRoot k c) 1,
        mul_zero, map_zero, map_zero]
      exact zero_mem _
    · simp only [cond_true]
      rw [sndHom_apply, AdjoinRoot.mk_X, toHighSnd_mk,
        show AdjoinRoot.root (middlePoly (firstRoot k c) (secondRoot k c)) =
          middle (firstRoot k c) (secondRoot k c) from rfl,
        fstCoeff_middle, mul_one, ofHighMerged_mk, map_sub]
      refine mem_piece_of_eq (sub_mem (mergedMap_C_root_mem (k := k) (c := c) (e := e) (mergedOne c)
          (.inr 0))
        (mergedMap_X_mem (k := k) (c := c) (e := e) (mergedOne c))) ?_ ?_ ?_
      · cases e <;> simp [termShift, termZero, termOne]
        ring
      · cases e <;> simp [termDegree, termZero, termOne]
      · rfl
  · rw [ontoMerged_one_one]
    exact zero_mem _

theorem isBimodHom_ontoMerged :
    IsBimodHom (split k c e) (merged k c e) 0 0 (ontoMerged k c e hc) := by
  refine IsBimodHom.of_generators
    (fun y m => ontoMerged_of_mul hc (outerValue k c y)
      (fun _ _ t => splitMap_outerValue_mul y t) (fun _ Q => mergedMap_outerValue_mul y Q) m)
    (fun y m => ontoMerged_of_mul hc (C (MvPolynomial.X y))
      (fun _ _ t => splitMap_C_C_X_mul y t) (fun _ Q => mergedMap_C_X_mul y Q) m)
    (splitGen k c e)
    (fun v => -(termShift c 1 e v.1) - termShift 1 1 e v.2.1 + bif v.2.2 then 2 else 0)
    (fun v => termDegree e v.1 + termDegree e v.2.1) (fun v => ?_)
    (fun v => ontoMerged_splitGen_mem hc v) (fun m => mem_span_splitGen m hc)
  obtain ⟨i, j, b⟩ := v
  show planeMap k c e i j (bif b then X else 1) ∈ (composite k c e).piece _ _
  cases b
  · rw [cond_false, cond_false, add_zero]
    exact planeMap_one_mem
  · rw [cond_true, cond_true, ← mul_one X, planeMap_X_mul]
    exact neg_mem ((composite k c e).xl_mem (.inr 0) _ _ _ planeMap_one_mem)

theorem isBimodHom_intoSplit :
    IsBimodHom (merged k c e) (split k c e) 0 0 (intoSplit k c e hc) := by
  refine IsBimodHom.of_generators
    (fun y m => intoSplit_of_mul hc (outerValue k c y)
      (fun _ _ t => splitMap_outerValue_mul y t) (fun _ Q => mergedMap_outerValue_mul y Q) m)
    (fun y m => intoSplit_of_mul hc (C (MvPolynomial.X y))
      (fun _ _ t => splitMap_C_C_X_mul y t) (fun _ Q => mergedMap_C_X_mul y Q) m)
    (fun i => mergedMap k c e i 1) (fun i => -(termShift (c + 1) 1 e i))
    (fun i => termDegree e i) (fun i => mergedMap_one_mem i) (fun i => ?_) (fun m => ?_)
  · rcases eq_termZero_or_termOne (Nat.le_add_left 1 c) i with rfl | rfl
    · rw [intoSplit_zero, map_one C]
      refine mem_piece_of_eq (planeMap_one_mem (k := k) (c := c) (e := e) (i := termZero c) (j :=
          termZero 1)) ?_ ?_ ?_
      · cases e <;> simp [termShift, termZero] <;> ring
      · cases e <;> simp [termDegree, termZero]
      · rfl
    · rw [intoSplit_one, map_one C]
      refine add_mem ?_ ?_
      · refine mem_piece_of_eq (planeMap_one_mem (k := k) (c := c) (e := e) (i := termZero c)
          (j := termOne le_rfl)) ?_ ?_ ?_
        · cases e <;> simp [termShift, termZero, termOne] <;> ring
        · cases e <;> simp [termDegree, termZero, termOne]
        · rfl
      · refine mem_piece_of_eq (planeMap_one_mem (k := k) (c := c) (e := e) (i := termOne hc)
          (j := termZero 1)) ?_ ?_ ?_
        · cases e <;> simp [termShift, termZero, termOne]
          ring
        · cases e <;> simp [termDegree, termZero, termOne]
        · rfl
  · induction m using merged_induction with
    | h₀ P =>
      exact mem_span_of_forall (fun i => mergedMap k c e i 1) (termZero (c + 1))
        (mergedMap k c e (termZero (c + 1))) mergedMap_X_mul mergedMap_C_X_mul rfl P
    | h₁ P =>
      exact mem_span_of_forall (fun i => mergedMap k c e i 1) (mergedOne c)
        (mergedMap k c e (mergedOne c)) mergedMap_X_mul mergedMap_C_X_mul rfl P
    | add x y hx hy => exact add_mem hx hy

variable (k c e) in
/-- **The crossing of colours `c + 1` and one is a strict retract of the two smaller
crossings.** -/
theorem exists_retraction (hc : 1 ≤ c) :
    ∃ (f : (split k c e).carrier →ₗ[k] (merged k c e).carrier)
      (g : (merged k c e).carrier →ₗ[k] (split k c e).carrier),
      IsBimodHom (split k c e) (merged k c e) 0 0 f ∧
      IsBimodHom (merged k c e) (split k c e) 0 0 g ∧
      (∀ m, f ((split k c e).d m) = (merged k c e).d (f m)) ∧
      (∀ m, g ((merged k c e).d m) = (split k c e).d (g m)) ∧ ∀ m, f (g m) = m :=
  ⟨ontoMerged k c e hc, intoSplit k c e hc, isBimodHom_ontoMerged hc, isBimodHom_intoSplit hc,
    ontoMerged_d hc, intoSplit_d hc, ontoMerged_intoSplit hc⟩

end Soergel.Singular.Base
