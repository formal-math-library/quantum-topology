/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CrossingCharts
import Canon.Lemmas.OblomkovRozansky.CrossingDual
import Canon.Lemmas.OblomkovRozansky.FixedAugmentation
import Canon.Lemmas.OblomkovRozansky.FreeLocus
import Canon.Lemmas.OblomkovRozansky.LocusComap

/-!
# Erasing the middle matrix on the fibre product with a crossing

Let `Z` be a stable subset of `𝒳_2` that does not depend on the `Y_k` and carries `X` to upper
triangular matrices in both frames. The points of `𝒳_3` with `(g₁, g₂)` in `Z`, `u' = g₂⁻¹ g₃` in
the parabolic and `Ad g₂ Y₂ = Ad g₃ Y₃` are, by erasing `Y₂`, the points of the fibre
`W₀ = {Y₂ = 0}` on which the dual factor `p` of the crossing vanishes: there `u' Y₃ u'⁻¹` is
strictly upper triangular, so it can be the missing `Y₂`. So forms on the two loci agree, linearly
over the forms pulled back by `π₁₃`.

## Main definitions

* `OblomkovRozansky.eraseMiddle`: the endomorphism `Y₂ := 0` of `𝒳_3`.
* `OblomkovRozansky.fibreLocus`, `OblomkovRozansky.fibreProduct`, `OblomkovRozansky.dualLocus`,
  `OblomkovRozansky.equationLocus`.
* `OblomkovRozansky.locusFlip`, `OblomkovRozansky.fixedFlip`.

## Main results

* `OblomkovRozansky.isModuleHom_fixedFlip`, `OblomkovRozansky.isTotallyAcyclicFrom_fixedFlip`.
-/

noncomputable section

open Matrix MatrixFactorization TensorProduct
open BorelSpace (Morphism)

namespace OblomkovRozansky

variable {n : ℕ}

/-! ### Erasing the middle matrix -/

/-- A point of `𝒳_3` with `Y₂` replaced by a given strictly upper triangular matrix. -/
def withMiddle (z : ConfigPoint n 3) (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ k l, l ≤ k → M k l = 0) : ConfigPoint n 3 where
  X := z.X
  g := z.g
  Y := Function.update z.Y 1 M
  Y_strict m k l h := by
    rcases eq_or_ne m 1 with rfl | hm
    · rw [Function.update_self]
      exact hM k l h
    · rw [Function.update_of_ne hm]
      exact z.Y_strict m k l h

/-- Pulling back along a replacement of `Y₂` by regular entries keeps regularity. -/
theorem comp_withMiddle_mem {M : ConfigPoint n 3 → Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ z k l, l ≤ k → M z k l = 0) (hreg : ∀ k l, (fun z => M z k l) ∈ configRing n 3)
    {a : ConfigPoint n 3 → ℂ} (ha : a ∈ configRing n 3) :
    (fun z => a (withMiddle z (M z) (hM z))) ∈ configRing n 3 := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨⟨k, l⟩, rfl⟩ | ⟨⟨m, k, l⟩, rfl⟩) | ⟨m, rfl⟩) | ⟨⟨m, k, l⟩, rfl⟩
    · exact X_mem_configRing k l
    · exact g_mem_configRing m k l
    · exact detInv_mem_configRing m
    · rcases eq_or_ne m 1 with rfl | hm
      · simpa [withMiddle] using hreg k l
      · simpa [withMiddle, Function.update_of_ne hm] using Y_mem_configRing m k l
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The group commutes with the replacement of `Y₂`. -/
theorem withMiddle_smul (s : EquivGroup (GL (Fin n) ℂ) n 3) (z : ConfigPoint n 3)
    {M M' : Matrix (Fin n) (Fin n) ℂ} (hM : ∀ k l, l ≤ k → M k l = 0)
    (hM' : ∀ k l, l ≤ k → M' k l = 0)
    (h : M' = ((s.2.2.1 ^ 2 * s.2.2.2 ^ 2 : ℂˣ) : ℂ) •
      ((s.2.1 1 : GL (Fin n) ℂ).val * M * ((s.2.1 1 : GL (Fin n) ℂ)⁻¹).val)) :
    withMiddle (s • z) M' hM' = s • withMiddle z M hM := by
  refine ConfigPoint.ext ?_ (funext fun m => ?_) (funext fun m => ?_)
  · rw [smul_X]; rfl
  · rw [smul_g]; rfl
  · rw [smul_Y]
    rcases eq_or_ne m 1 with rfl | hm
    · simp [withMiddle, h]
    · simp [withMiddle, Function.update_of_ne hm, smul_Y]

/-- The endomorphism `Y₂ := 0` of `𝒳_3`. -/
def eraseMiddle (n : ℕ) : Morphism (configurationSpace n 3) (configurationSpace n 3) where
  toFun := fun z : ConfigPoint n 3 => withMiddle z 0 fun _ _ _ => rfl
  copies := RelEmbedding.refl _
  regular _ ha := comp_withMiddle_mem (M := fun _ => 0) (fun _ _ _ _ => rfl)
    (fun _ _ => Subalgebra.zero_mem _) ha
  map_smul s z := withMiddle_smul s (z : ConfigPoint n 3) _ _ (by simp)

/-- Erasing `Y₂` is invisible to `π₁₃`. -/
theorem proj13_eraseMiddle (z : (configurationSpace n 3).Point) :
    (proj13 n).toMorphism.toFun ((eraseMiddle n).toFun z) = (proj13 n).toMorphism.toFun z := by
  refine ConfigPoint.ext rfl rfl (funext fun m => ?_)
  exact Function.update_of_ne (Fin.succAbove_ne 1 m) _ _

theorem mapCopy_eraseMiddle (r : Root n 3) :
    Root.mapCopy (eraseMiddle n).copies r = r :=
  rfl

/-- Forms pulled back by `π₁₃` are unchanged by erasing `Y₂`. -/
theorem invariantComap_eraseMiddle (ω : (configurationSpace n 2).InvariantForms) :
    (eraseMiddle n).invariantComap ((proj13 n).toMorphism.invariantComap ω) =
      (proj13 n).toMorphism.invariantComap ω := by
  refine ScalarForms.ext (funext fun T => funext fun z => ?_)
  obtain ⟨U, rfl⟩ : ∃ U : Finset (Root n 3), U.map (Root.mapCopy (eraseMiddle n).copies) = T :=
    ⟨T, by ext r; simp [mapCopy_eraseMiddle]⟩
  rw [Morphism.coeff_invariantComap, Morphism.comap, Forms.comap_apply_map,
    show U.map (Root.mapCopy (eraseMiddle n).copies) = U by ext r; simp [mapCopy_eraseMiddle],
    Morphism.coeff_invariantComap]
  by_cases hU : ∃ A : Finset (Root n 2), U = A.map (Root.mapCopy (proj13 n).toMorphism.copies)
  · obtain ⟨A, rfl⟩ := hU
    simp only [Morphism.comap, Forms.comap_apply_map, proj13_eraseMiddle]
  · push Not at hU
    simp [Morphism.comap, Forms.comap_apply_of_forall_ne _ _ hU]

/-! ### The loci -/

variable (Z : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point)
  (j : Fin (n - 1))

/-- The fibre `W₀`: `(g₁, g₂)` in `Z`, `u'` in the parabolic and `Y₂ = 0`. -/
def fibreLocus : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3) (configurationSpace n 3).Point :=
  (proj12 n).preimageLocus Z ⊓ fibreAmbient j

/-- The fibre product: `(g₁, g₂)` in `Z` and `(g₂, g₃)` in the graph of the crossing. -/
def fibreProduct : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3) (configurationSpace n 3).Point :=
  (proj12 n).preimageLocus Z ⊓ (proj23 n).preimageLocus (parabolicGraph j)

/-- The part of the fibre where the dual factor vanishes. -/
def dualLocus : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3) (configurationSpace n 3).Point where
  carrier := {z | z ∈ fibreLocus Z j ∧ crossingDual j ((proj23 n).toFun z) = 0}
  smul_mem' s z hz := ⟨(fibreLocus Z j).smul_mem s hz.1, by
    rw [(proj23 n).map_smul, crossingDual_smul hz.1.2.1, hz.2, mul_zero]⟩

/-- The part of the fibre on the graph closure of the crossing. -/
def equationLocus : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3) (configurationSpace n 3).Point :=
  fibreLocus Z j ⊓ (proj23 n).preimageLocus (crossingLocus j)

variable {Z j}

instance [Fact ((configurationSpace n 2).IsClosedLocus Z)] :
    Fact ((configurationSpace n 3).IsClosedLocus (equationLocus Z j)) :=
  inferInstanceAs (Fact (BorelSpace.IsClosedLocus _ (((proj12 n).preimageLocus Z ⊓ fibreAmbient j) ⊓
    (proj23 n).preimageLocus (crossingLocus j))))

theorem fibreLocus_le_fibreAmbient : fibreLocus Z j ≤ fibreAmbient j :=
  inf_le_right

/-- On the fibre the graph closure of the crossing is cut out by its equation. -/
theorem mem_equationLocus
    (hX₁ : ∀ w ∈ Z, ∀ k l : Fin n, l < k → (((w.g 1)⁻¹).val * w.X * (w.g 1).val) k l = 0)
    {z : (configurationSpace n 3).Point} :
    z ∈ equationLocus Z j ↔
      z ∈ fibreLocus Z j ∧ crossingRow j (crossingRoot j) ((proj23 n).toFun z) = 0 := by
  refine and_congr_right fun hz => ?_
  refine ⟨fun h => h (crossingRoot j), fun h => ?_⟩
  refine forall_crossingRow_eq_zero_iff.2 ⟨fun k l hlk => hX₁ _ hz.1 k l hlk, hz.2.1, ?_⟩
  simpa [crossingRow] using h

variable
  (hZY : ∀ ⦃w w' : (configurationSpace n 2).Point⦄, w.X = w'.X → w.g = w'.g → w ∈ Z → w' ∈ Z)

include hZY in
/-- Erasing `Y₂` maps the fibre product into the fibre with vanishing dual factor. -/
theorem eraseMiddle_mem_dualLocus {z : (configurationSpace n 3).Point}
    (hz : z ∈ fibreProduct Z j) : (eraseMiddle n).toFun z ∈ dualLocus Z j := by
  obtain ⟨h₁, h₂, hY⟩ := hz
  refine ⟨⟨hZY (w := (proj12 n).toFun z) rfl rfl h₁, h₂, ?_⟩, ?_⟩
  · show Function.update (ConfigPoint.Y z) 1 0 1 = 0
    rw [Function.update_self]
  rw [crossingDual_eq_zero_iff (show (proj23 n).toFun ((eraseMiddle n).toFun z) ∈ parabolicLocus j
    from h₂)]
  intro k l hlk
  have e : ConfigPoint.Y z 1 = rightTransition z * ConfigPoint.Y z 2 *
      (((ConfigPoint.g z 1)⁻¹ * ConfigPoint.g z 2)⁻¹).val := by
    have hY' : (ConfigPoint.g z 1).val * ConfigPoint.Y z 1 * ((ConfigPoint.g z 1)⁻¹).val =
        (ConfigPoint.g z 2).val * ConfigPoint.Y z 2 * ((ConfigPoint.g z 2)⁻¹).val := hY
    calc ConfigPoint.Y z 1 = ((ConfigPoint.g z 1)⁻¹).val *
          ((ConfigPoint.g z 1).val * ConfigPoint.Y z 1 * ((ConfigPoint.g z 1)⁻¹).val) *
          (ConfigPoint.g z 1).val := by simp [Matrix.mul_assoc]
      _ = _ := by
        rw [hY']
        simp [rightTransition, Matrix.mul_assoc]
  exact (congrFun (congrFun e k) l).symm.trans (ConfigPoint.Y_strict z 1 k l hlk)

/-- `u' Y₃ u'⁻¹` above the diagonal. -/
def middleFill (z : ConfigPoint n 3) : Matrix (Fin n) (Fin n) ℂ := fun k l =>
  if k < l then
    (((z.g 1)⁻¹ * z.g 2).val * z.Y 2 * (((z.g 1)⁻¹ * z.g 2)⁻¹).val) k l
  else 0

theorem middleFill_strict (z : ConfigPoint n 3) (k l : Fin n) (h : l ≤ k) :
    middleFill z k l = 0 :=
  if_neg (not_lt.2 h)

/-- The section of the erasing over the points with vanishing dual factor. -/
def fillMiddle (z : (configurationSpace n 3).Point) : (configurationSpace n 3).Point :=
  withMiddle (z : ConfigPoint n 3) (middleFill z) (middleFill_strict z)

/-- Invariant functions stay invariant along the section. -/
theorem comp_fillMiddle_mem {a : (configurationSpace n 3).Point → ℂ}
    (ha : a ∈ (configurationSpace n 3).leftInvariants) :
    (fun z => a (fillMiddle z)) ∈ (configurationSpace n 3).leftInvariants := by
  obtain ⟨hreg, hinv⟩ := BorelSpace.mem_leftInvariants.1 ha
  refine BorelSpace.mem_leftInvariants.2 ⟨?_, fun g z => ?_⟩
  · refine comp_withMiddle_mem (M := middleFill) middleFill_strict (fun k l => ?_) hreg
    by_cases h : k < l
    · simp only [middleFill, if_pos h]
      refine matrixMul_mem (matrixMul_mem (fun p q => ?_) (Y_mem_configRing 2)) (fun p q => ?_) k l
      · simp only [Units.val_mul, Matrix.coe_units_inv]
        exact matrixMul_mem
          (fun p q => matrixInv_mem (g_mem_configRing 1) (detInv_mem_configRing 1) p q)
          (g_mem_configRing 2) p q
      · simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, Matrix.coe_units_inv]
        exact matrixMul_mem
          (fun p q => matrixInv_mem (g_mem_configRing 2) (detInv_mem_configRing 2) p q)
          (g_mem_configRing 1) p q
    · simp only [middleFill, if_neg h]
      exact Subalgebra.zero_mem _
  · show a (fillMiddle _) = a (fillMiddle z)
    rw [← hinv g (fillMiddle z)]
    refine congrArg a ?_
    have key : ∀ w : ConfigPoint n 3,
        middleFill (((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 3) • w) = middleFill w := fun w => by
      ext k l
      simp [middleFill, smul_g, smul_Y, mul_assoc]
    exact withMiddle_smul _ (z : ConfigPoint n 3) _ _ ((key _).trans (by simp))

include hZY in
theorem fillMiddle_mem_fibreProduct {z : (configurationSpace n 3).Point}
    (hz : z ∈ dualLocus Z j) : fillMiddle z ∈ fibreProduct Z j := by
  obtain ⟨⟨h₁, h₂, -⟩, hp⟩ := hz
  refine ⟨hZY (w := (proj12 n).toFun z) rfl rfl h₁, h₂, ?_⟩
  have hM := (crossingDual_eq_zero_iff h₂).1 hp
  have e : middleFill z = ((ConfigPoint.g z 1)⁻¹ * ConfigPoint.g z 2).val * ConfigPoint.Y z 2 *
      (((ConfigPoint.g z 1)⁻¹ * ConfigPoint.g z 2)⁻¹).val := by
    ext k l
    unfold middleFill
    split_ifs with h
    · rfl
    · exact (hM k l (not_lt.1 h)).symm
  show (ConfigPoint.g z 1).val * Function.update (ConfigPoint.Y z) 1 (middleFill z) 1 *
      ((ConfigPoint.g z 1)⁻¹).val =
    (ConfigPoint.g z 2).val * Function.update (ConfigPoint.Y z) 1 (middleFill z) 2 *
      ((ConfigPoint.g z 2)⁻¹).val
  rw [Function.update_self, Function.update_of_ne (by decide), e]
  simp [Matrix.mul_assoc]

theorem eraseMiddle_fillMiddle {z : (configurationSpace n 3).Point}
    (hz : z ∈ fibreLocus Z j) : (eraseMiddle n).toFun (fillMiddle z) = z := by
  refine ConfigPoint.ext rfl rfl (funext fun m => ?_)
  show Function.update (Function.update (ConfigPoint.Y z) 1 (middleFill z)) 1 0 m = _
  rcases eq_or_ne m 1 with rfl | hm
  · rw [Function.update_self]
    exact hz.2.2.symm
  · rw [Function.update_of_ne hm, Function.update_of_ne hm]

theorem fillMiddle_eraseMiddle {z : (configurationSpace n 3).Point}
    (hz : z ∈ fibreProduct Z j) : fillMiddle ((eraseMiddle n).toFun z) = z := by
  obtain ⟨-, -, hY⟩ := hz
  refine ConfigPoint.ext rfl rfl (funext fun m => ?_)
  show Function.update (Function.update (ConfigPoint.Y z) 1 0) 1
    (middleFill (withMiddle z 0 fun _ _ _ => rfl)) m = _
  rcases eq_or_ne m 1 with rfl | hm
  · rw [Function.update_self]
    have hY' : (ConfigPoint.g z 1).val * ConfigPoint.Y z 1 * ((ConfigPoint.g z 1)⁻¹).val =
        (ConfigPoint.g z 2).val * ConfigPoint.Y z 2 * ((ConfigPoint.g z 2)⁻¹).val := hY
    have e : ((ConfigPoint.g z 1)⁻¹ * ConfigPoint.g z 2).val * ConfigPoint.Y z 2 *
        (((ConfigPoint.g z 1)⁻¹ * ConfigPoint.g z 2)⁻¹).val = ConfigPoint.Y z 1 := by
      calc _ = ((ConfigPoint.g z 1)⁻¹).val *
            ((ConfigPoint.g z 2).val * ConfigPoint.Y z 2 * ((ConfigPoint.g z 2)⁻¹).val) *
            (ConfigPoint.g z 1).val := by simp [Matrix.mul_assoc]
        _ = _ := by
          rw [← hY']
          simp [Matrix.mul_assoc]
    ext k l
    simp only [middleFill, withMiddle, Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide)]
    rw [e]
    split_ifs with h
    · rfl
    · exact (ConfigPoint.Y_strict z 1 k l (not_lt.1 h)).symm
  · rw [Function.update_of_ne hm, Function.update_of_ne hm]

/-! ### The flip of forms -/

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

variable (V) in
/-- Forms on the fibre with vanishing dual factor are the forms on the fibre product. -/
def locusFlip :
    (configurationSpace n 3).LocusForms (dualLocus Z j) V ≃ₗ[ℂ]
      (configurationSpace n 3).LocusForms (fibreProduct Z j) V :=
  LinearEquiv.ofBijective
    ((eraseMiddle n).locusComap V fun _ => eraseMiddle_mem_dualLocus hZY)
    ⟨Morphism.locusComap_injective _ _ fun w hw =>
      ⟨fillMiddle w, fillMiddle_mem_fibreProduct hZY hw, eraseMiddle_fillMiddle hw.1⟩,
    Morphism.locusComap_surjective _ _ (fun k => ⟨k, rfl⟩) fun a ha =>
      ⟨_, comp_fillMiddle_mem ha, fun _ hz => congrArg a (fillMiddle_eraseMiddle hz)⟩⟩

theorem locusFlip_apply (y : (configurationSpace n 3).LocusForms (dualLocus Z j) V) :
    locusFlip hZY V y =
      (eraseMiddle n).locusComap V (fun _ => eraseMiddle_mem_dualLocus hZY) y :=
  rfl

/-- The flip is linear over the forms pulled back by `π₁₃`. -/
theorem locusFlip_smul (ω : (configurationSpace n 2).InvariantForms)
    (y : (configurationSpace n 3).LocusForms (dualLocus Z j) V) :
    locusFlip hZY V ((proj13 n).toMorphism.invariantComap ω • y) =
      (proj13 n).toMorphism.invariantComap ω • locusFlip hZY V y := by
  rw [locusFlip_apply, Morphism.locusComap_smul, invariantComap_eraseMiddle, ← locusFlip_apply hZY]

/-- The flip intertwines the torus and the parity. -/
theorem intertwinesUpTo_locusFlip (ρ : ScaledTorus n 3 × ℤˣ →* Module.End ℂ V) :
    IntertwinesUpTo ((configurationSpace n 3).locusAction (dualLocus Z j) ρ)
      ((configurationSpace n 3).locusAction (fibreProduct Z j) ρ) 1
      (locusFlip hZY V).toLinearMap := fun s y => by
  rw [MonoidHom.one_apply, Units.val_one, one_smul, LinearEquiv.coe_coe, locusFlip_apply,
    locusFlip_apply, Morphism.locusAction_locusComap (ρ := ρ) _ _ fun _ _ => rfl]
  rfl

variable {D : Module.End ℂ ((configurationSpace n 3).LocusForms (dualLocus Z j) V)}
  {D' : Module.End ℂ ((configurationSpace n 3).LocusForms (fibreProduct Z j) V)}
  (hD : ∀ (ω : (configurationSpace n 3).InvariantForms) y,
    D (ω • y) = (configurationSpace n 3).invariantCe ω • y + ScalarForms.parity ω • D y)
  (hD' : ∀ (ω : (configurationSpace n 3).InvariantForms) y,
    D' (ω • y) = (configurationSpace n 3).invariantCe ω • y + ScalarForms.parity ω • D' y)
  (hDD' : ∀ v, locusFlip hZY V
      (D ((configurationSpace n 3).toLocus (dualLocus Z j) V (1 ⊗ₜ v))) =
    D' ((configurationSpace n 3).toLocus (fibreProduct Z j) V (1 ⊗ₜ v)))

include hD hD' hDD' in
/-- The flip commutes with semilinear operators that agree on constants. -/
theorem locusFlip_operator (y : (configurationSpace n 3).LocusForms (dualLocus Z j) V) :
    locusFlip hZY V (D y) = D' (locusFlip hZY V y) :=
  (eraseMiddle n).locusComap_operator (fun _ => eraseMiddle_mem_dualLocus hZY) hD hD' hDD' y

variable (ρ : ScaledTorus n 3 × ℤˣ →* Module.End ℂ V)

/-- The flip of the forms fixed by the torus of the middle copy. -/
def fixedFlip : (proj13 n).locusInvariants (dualLocus Z j) ρ →ₗ[ℂ]
    (proj13 n).locusInvariants (fibreProduct Z j) ρ :=
  ((proj13 n).isFixedPart_locusInvariants (fibreProduct Z j) ρ).restrictModuleHom
    ((proj13 n).isFixedPart_locusInvariants (dualLocus Z j) ρ) (intertwinesUpTo_locusFlip hZY ρ)

/-- The fixed flip is the flip. -/
theorem coe_fixedFlip (x : (proj13 n).locusInvariants (dualLocus Z j) ρ) :
    (fixedFlip hZY ρ x : (configurationSpace n 3).LocusForms (fibreProduct Z j) V) =
      locusFlip hZY V x :=
  ((proj13 n).isFixedPart_locusInvariants (fibreProduct Z j) ρ).map_restrictModuleHom
    ((proj13 n).isFixedPart_locusInvariants (dualLocus Z j) ρ) (intertwinesUpTo_locusFlip hZY ρ) x

/-- The fixed flip is bijective. -/
theorem bijective_fixedFlip : Function.Bijective (fixedFlip (j := j) hZY ρ) := by
  refine ⟨fun x y h => Subtype.ext ((locusFlip hZY V).injective ?_), fun x => ?_⟩
  · rw [← coe_fixedFlip hZY ρ, ← coe_fixedFlip hZY ρ, h]
  · refine ⟨⟨(locusFlip (j := j) hZY V).symm x.1, fun c => (locusFlip hZY V).injective ?_⟩,
      Subtype.ext ((coe_fixedFlip hZY ρ _).trans ((locusFlip hZY V).apply_symm_apply _))⟩
    have hc := x.2 c
    simp only [MonoidHom.comp_apply, MonoidHom.one_apply, one_smul] at hc ⊢
    have h := intertwinesUpTo_locusFlip hZY ρ
      (MonoidHom.inl (ScaledTorus n 3) ℤˣ (copyTorusHom n (proj13 n).copy c))
      ((locusFlip hZY V).symm x.1)
    simp only [MonoidHom.one_apply, Units.val_one, one_smul, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] at h
    rw [← h, LinearEquiv.apply_symm_apply, hc]

variable (hDw : IntertwinesUpTo ((configurationSpace n 3).locusAction (dualLocus Z j) ρ)
    ((configurationSpace n 3).locusAction (dualLocus Z j) ρ) (degreeCharacter n 3 1) D)
  (hDw' : IntertwinesUpTo ((configurationSpace n 3).locusAction (fibreProduct Z j) ρ)
    ((configurationSpace n 3).locusAction (fibreProduct Z j) ρ) (degreeCharacter n 3 1) D')

include hD hD' hDD' in
/-- **The flip on fixed forms is a map of modules over the forms of `𝒳_2`.** -/
theorem isModuleHom_fixedFlip :
    IsModuleHom (Ω := (configurationSpace n 2).InvariantForms)
      ((proj13 n).locusInvariantsAction (dualLocus Z j) ρ)
      ((proj13 n).locusInvariantsAction (fibreProduct Z j) ρ)
      ((proj13 n).fixedEnd hDw) ((proj13 n).fixedEnd hDw') (fixedFlip hZY ρ) where
  map_smul' ω x := Subtype.ext <| by
    rw [coe_fixedFlip, BorelSpace.Projection.coe_smul_locusInvariants,
      BorelSpace.Projection.coe_smul_locusInvariants, coe_fixedFlip, locusFlip_smul]
  comm x := Subtype.ext <| by
    rw [coe_fixedFlip, BorelSpace.Projection.coe_fixedEnd, BorelSpace.Projection.coe_fixedEnd,
      coe_fixedFlip, locusFlip_operator hZY hD hD' hDD']
  intertwines s x := Subtype.ext <| by
    simp only [MonoidHom.one_apply, Units.val_one, one_smul]
    have hF := ((proj13 n).isFixedPart_locusInvariants (fibreProduct Z j) ρ).map_action s
      (fixedFlip hZY ρ x)
    have hM := ((proj13 n).isFixedPart_locusInvariants (dualLocus Z j) ρ).map_action s x
    simp only [Submodule.subtype_apply] at hF hM
    rw [hF, coe_fixedFlip, coe_fixedFlip, hM]
    simpa using intertwinesUpTo_locusFlip hZY ρ
      (((extendTorus n (proj13 n).copy).prodMap (MonoidHom.id ℤˣ)) s) x.1

include hD hD' hDD' in
/-- The cone of the fixed flip is acyclic in every degree. -/
theorem isTotallyAcyclicFrom_fixedFlip {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    {ρQ : ScaledTorus n 2 × ℤˣ →* Module.End ℂ Q}
    {DQ : Module.End ℂ ((configurationSpace n 2).InvariantForms ⊗[ℂ] Q)} :
    IsTotallyAcyclicFrom ScalarForms.parity (degreeCharacter n 2 1) ρQ DQ
      (moduleConeAction
        (ScalarForms.parity (I := Root n 2) (R := (configurationSpace n 2).leftInvariants))
        (degreeCharacter n 2 1) ((proj13 n).locusInvariantsAction (fibreProduct Z j) ρ)
        ((proj13 n).locusInvariantsAction (dualLocus Z j) ρ))
      (moduleConeOperator ScalarForms.parity ((proj13 n).fixedEnd hDw')
        ((proj13 n).fixedEnd hDw) (fixedFlip hZY ρ)) :=
  isTotallyAcyclicFrom_of_bijective ScalarForms.parity_parity
    (isModuleHom_fixedFlip hZY hD hD' hDD' ρ hDw hDw') (bijective_fixedFlip hZY ρ)

end OblomkovRozansky
