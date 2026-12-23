/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CrossingSections
import Canon.Lemmas.OblomkovRozansky.InverseEquation

/-!
# The fibre product of two crossings of the same strands along the line

The functions vanishing on the fibre product are combinations of the entries of `X̃` below the
diagonal, those of `u u'` outside the root, the two relations that define the section `σ`, and
`σ (u u')_ji`. Each is linear in the coordinate of the first chart, and the sections of degree `-1`
that they give are multiples, by functions on `𝒳_2`, of `σ` times the minor of the block of `u u'`.

## Main definitions

* `OblomkovRozansky.productGenerator`, `OblomkovRozansky.generatorConstant`,
  `OblomkovRozansky.generatorSlope`: the functions and their coefficients.
* `OblomkovRozansky.minorSection`: `σ` times the minor.

## Main results

* `OblomkovRozansky.exists_eq_sum_productGenerator`: they generate the functions vanishing on the
  fibre product.
* `OblomkovRozansky.exists_generator_eq_minorSection`: the sections are multiples of
  `minorSection`.
-/

noncomputable section

open Matrix MatrixFactorization MvPolynomial

namespace OblomkovRozansky

variable {n : ℕ} (i : Fin (n - 1))

/-- **The functions that cut out the fibre product** in the points with `u'` in the parabolic. -/
def productGenerator : Root n 2 ⊕ Fin 3 → (configurationSpace n 3).leftInvariants
  | .inl a => if a = crossingRoot i then 0 else pullInvariant (proj13 n).toMorphism (unitRow_mem a)
  | .inr k => ![pullInvariant (proj12 n) (sub_mem (framedX_mem (leftStrand i) (leftStrand i))
        (framedX_mem (rightStrand i) (rightStrand i))) +
          firstSection i * pullInvariant (proj12 n) (transition_mem (rightStrand i) (leftStrand i)),
      pullInvariant (proj12 n) (framedX_mem (leftStrand i) (rightStrand i)) -
          firstSection i * pullInvariant (proj12 n) (transition_mem (leftStrand i) (leftStrand i)),
      firstSection i *
        pullInvariant (proj13 n).toMorphism (transition_mem (rightStrand i) (leftStrand i))] k

/-- Their constant terms in the coordinate of the first chart. -/
def generatorConstant : Root n 2 ⊕ Fin 3 → (configurationSpace n 2).leftInvariants
  | .inl a => if a = crossingRoot i then 0 else ⟨unitRow a, unitRow_mem a⟩
  | .inr k => ![⟨_, sub_mem (framedX_mem (leftStrand i) (leftStrand i))
        (framedX_mem (rightStrand i) (rightStrand i))⟩ +
          ⟨_, crossingSection_mem i⟩ * ⟨_, transition_mem (rightStrand i) (leftStrand i)⟩,
      ⟨_, framedX_mem (leftStrand i) (rightStrand i)⟩ -
          ⟨_, crossingSection_mem i⟩ * ⟨_, transition_mem (leftStrand i) (leftStrand i)⟩,
      ⟨_, crossingSection_mem i⟩ * ⟨_, transition_mem (rightStrand i) (leftStrand i)⟩] k

/-- Their slopes in the coordinate of the first chart. -/
def generatorSlope : Root n 2 ⊕ Fin 3 → (configurationSpace n 2).leftInvariants
  | .inl _ => 0
  | .inr k => ![-(⟨_, crossingSection_mem i⟩ * ⟨_, transition_mem (rightStrand i) (rightStrand i)⟩),
      ⟨_, crossingSection_mem i⟩ * ⟨_, transition_mem (leftStrand i) (rightStrand i)⟩, 0] k

theorem blockMinor_transition_mem :
    (fun w => blockMinor i (transition w)) ∈ (configurationSpace n 2).leftInvariants :=
  sub_mem (mul_mem (transition_mem _ _) (transition_mem _ _))
    (mul_mem (transition_mem _ _) (transition_mem _ _))

/-- `σ` times the minor of the block of `u u'`. -/
def minorSection : (configurationSpace n 3).leftInvariants :=
  pullInvariant (proj13 n).toMorphism (blockMinor_transition_mem i) * firstSection i

variable {i}

theorem minorSection_apply (z : (configurationSpace n 3).Point) :
    (minorSection i).1 z = blockMinor i (transition ((proj13 n).toMorphism.toFun z)) *
      crossingSection i ((proj12 n).toFun z) :=
  rfl

theorem crossingRoot_ne_iff {a : Root n 2} :
    a ≠ crossingRoot i ↔ a.copy = 0 ∨ (a.col, a.row) ≠ (rightStrand i, leftStrand i) := by
  refine ⟨fun h => or_iff_not_imp_left.2 fun h0 e => h ?_, fun h e => ?_⟩
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Root.ext (Fin.eq_one_of_ne_zero _ h0) e₂ e₁
  · subst e
    simp [crossingRoot] at h

/-! ### Generation -/

/-- The functions vanishing on the points with `u'` in the parabolic and `Y₂ = 0`. -/
def ambientIdeal (i : Fin (n - 1)) : Ideal (configurationSpace n 3).leftInvariants where
  carrier := {a | ∀ z ∈ fibreAmbient i, a.1 z = 0}
  add_mem' ha hb z hz := by
    show _ + _ = (0 : ℂ)
    rw [ha z hz, hb z hz, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r a ha z hz := by
    show r.1 z * a.1 z = 0
    rw [ha z hz, mul_zero]

theorem frameHom_firstVar (k l : Fin n) :
    frameHom n 0 (X (firstVar k l)) = pullInvariant (proj12 n) (transition_mem k l) :=
  Subtype.ext (_root_.funext fun z => by
    rw [frameHom_apply, eval_X]; exact frameValues_firstVar z k l)

theorem frameHom_outerVar (k l : Fin n) :
    frameHom n 0 (X (outerVar k l)) = pullInvariant (proj13 n).toMorphism (transition_mem k l) :=
  Subtype.ext (_root_.funext fun z => by
    rw [frameHom_apply, eval_X]; exact frameValues_outerVar z k l)

theorem frameHom_frameXVar_eq (k l : Fin n) :
    frameHom n (0 : Fin 3) (X (frameXVar 0 k l)) = pullInvariant (proj12 n) (framedX_mem k l) :=
  Subtype.ext (_root_.funext fun z => by
    rw [frameHom_apply, eval_X]; exact frameValues_frameXVar z k l)

/-- The functions of the coordinates that vanish on the fibre are combinations. -/
theorem frameHom_mem_of_killed {v : FrameVar n (0 : Fin 3)} (hv : IsKilledVar i v) :
    frameHom n 0 (X v) ∈ Ideal.span (Set.range (productGenerator i)) ⊔ ambientIdeal i := by
  have hgen : ∀ a, productGenerator i a ∈
      Ideal.span (Set.range (productGenerator i)) ⊔ ambientIdeal i := fun a =>
    Submodule.mem_sup_left (Ideal.subset_span ⟨a, rfl⟩)
  have houter : ∀ k l : Fin n, l < k → (k, l) ≠ (rightStrand i, leftStrand i) →
      pullInvariant (proj13 n).toMorphism (transition_mem k l) ∈
        Ideal.span (Set.range (productGenerator i)) ⊔ ambientIdeal i := fun k l hlk hne => by
    convert hgen (.inl ⟨1, l, k, hlk⟩) using 1
    rw [productGenerator, if_neg (crossingRoot_ne_iff.2 (.inr hne))]
    exact Subtype.ext (_root_.funext fun z => by simp [unitRow])
  rcases v with ⟨k, l⟩ | ⟨⟨c, hc⟩, k, l⟩ | a
  · convert hgen (.inl ⟨0, l, k, hv⟩) using 1
    rw [productGenerator, if_neg (crossingRoot_ne_iff.2 (.inl rfl)), frameHom_frameXVar_eq]
    exact Subtype.ext (_root_.funext fun z => by simp [unitRow]; rfl)
  · obtain rfl | rfl : c = 1 ∨ c = 2 := by omega
    · have he : frameHom n 0 (X (firstVar k l)) =
          ∑ p, pullInvariant (proj13 n).toMorphism (transition_mem k p) *
            pullInvariant (proj23 n) (transitionInv_mem p l) := by
        rw [frameHom_firstVar]
        refine Subtype.ext (_root_.funext fun z => ?_)
        simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, MulMemClass.coe_mul,
          Pi.mul_apply]
        rw [← Matrix.mul_apply, (transition_proj13 z).1, Matrix.mul_assoc,
          mul_eq_one_comm.1 (transitionInv_mul_transition ((proj23 n).toFun z)), Matrix.mul_one]
      show frameHom n 0 (X (firstVar k l)) ∈ _
      rw [he]
      refine Ideal.sum_mem _ fun p _ => ?_
      by_cases hp : p < k ∧ (k, p) ≠ (rightStrand i, leftStrand i)
      · exact Ideal.mul_mem_right _ _ (houter k p hp.1 hp.2)
      refine Ideal.mul_mem_left _ _ (Submodule.mem_sup_right fun z hz => ?_)
      have hlow : l < p ∧ (p, l) ≠ (rightStrand i, leftStrand i) := by
        obtain ⟨hlk, hne⟩ : l < k ∧ (k, l) ≠ (rightStrand i, leftStrand i) := hv
        rw [not_and_or, not_lt, not_ne_iff] at hp
        simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff, Fin.lt_def, Fin.le_def, leftStrand,
          rightStrand] at hlk hne hp ⊢
        omega
      exact isParabolic_two_iff.1 (isParabolic_transitionInv hz.1) p l hlow.1 hlow.2
    · exact frameHom_outerVar (n := n) k l ▸ houter k l hv.1 hv.2
  · refine Submodule.mem_sup_right fun z hz => ?_
    rw [frameHom_frameYVar, show a.copy = 1 from hv, hz.2]
    rfl

/-- **Modulo the functions and those vanishing on the ambient set, the parameters give back the
coordinates.** -/
theorem frameHom_sub_productLift_mem (p : MvPolynomial (FrameVar n (0 : Fin 3)) ℂ) :
    frameHom n 0 p - productLift i (productSubst i p) ∈
      Ideal.span (Set.range (productGenerator i)) ⊔ ambientIdeal i := by
  set J := Ideal.span (Set.range (productGenerator i)) ⊔ ambientIdeal i
  have hgen : ∀ k : Fin 3, productGenerator i (.inr k) ∈ J := fun k =>
    Submodule.mem_sup_left (Ideal.subset_span ⟨.inr k, rfl⟩)
  rw [← Ideal.Quotient.eq]
  suffices h : (Ideal.Quotient.mkₐ ℂ J).comp (frameHom n 0) =
      (Ideal.Quotient.mkₐ ℂ J).comp ((productLift i).comp (productSubst i)) from
    DFunLike.congr_fun h p
  refine MvPolynomial.algHom_ext fun v => ?_
  refine Ideal.Quotient.eq.2 ?_
  show frameHom n 0 (X v) - productLift i (productSubst i (X v)) ∈ J
  have hlift : ∀ u, u ≠ frameXVar 0 (leftStrand i) (rightStrand i) →
      productLift i (X u) = frameHom n 0 (X u) := fun u hu => by
    rw [productLift, aeval_X, if_neg hu]
  have hσ : productLift i (X (frameXVar 0 (leftStrand i) (rightStrand i))) = firstSection i := by
    rw [productLift, aeval_X, if_pos rfl]
  have hne := (leftStrand_lt_rightStrand i).ne
  by_cases hv : IsKilledVar i v
  · rw [productSubst_X_of_killed hv, map_zero, sub_zero]
    exact frameHom_mem_of_killed hv
  by_cases e₁ : v = frameXVar 0 (leftStrand i) (leftStrand i)
  · subst e₁
    rw [productSubst_X_leftLeft, map_sub, map_mul, hσ, hlift _ (by simp [hne.symm]),
      hlift _ (by simp)]
    convert hgen 0 using 1
    rw [frameHom_frameXVar_eq, frameHom_frameXVar_eq, frameHom_firstVar]
    refine Subtype.ext (_root_.funext fun z => ?_)
    simp [productGenerator, firstSection]
    ring
  by_cases e₂ : v = frameXVar 0 (leftStrand i) (rightStrand i)
  · subst e₂
    rw [productSubst_X_leftRight, map_mul, hσ, hlift _ (by simp)]
    convert hgen 1 using 1
    rw [frameHom_frameXVar_eq, frameHom_firstVar]
    rfl
  rw [productSubst_X_of_ne hv e₁ e₂, hlift _ e₂, sub_self]
  exact zero_mem _

/-- Functions vanishing on the fibre are combinations. -/
theorem mem_of_vanishes_fibreLocus {a : (configurationSpace n 3).leftInvariants}
    (ha : ∀ z ∈ fibreLocus (crossingLocus i) i, a.1 z = 0) :
    a ∈ Ideal.span (Set.range (productGenerator i)) ⊔ ambientIdeal i := by
  obtain ⟨k, p, hp⟩ := exists_mul_frameDet_pow a
  have h := frameHom_sub_productLift_mem (i := i) p
  rw [productSubst_eq_zero ha hp, map_zero, sub_zero, ← hp] at h
  exact (Ideal.mul_unit_mem_iff_mem _ ((isUnit_frameHom_frameDet n (0 : Fin 3)).pow k)).1 h

/-- **Functions vanishing on the fibre product are combinations of the generators.** -/
theorem exists_eq_sum_productGenerator {G : (configurationSpace n 3).Point → ℂ}
    (hG : G ∈ (configurationSpace n 3).leftInvariants)
    (hzero : ∀ z ∈ equationLocus (crossingLocus i) i, G z = 0) :
    ∃ co : Root n 2 ⊕ Fin 3 → (configurationSpace n 3).leftInvariants,
      ∀ z ∈ fibreAmbient i, G z = ∑ a, (co a).1 z * (productGenerator i a).1 z := by
  obtain ⟨y, hy⟩ := exists_eq_fibreEquation_mul (a := ⟨G, hG⟩) hzero
  have hJ : (⟨G, hG⟩ : (configurationSpace n 3).leftInvariants) ∈
      Ideal.span (Set.range (productGenerator i)) ⊔ ambientIdeal i := by
    have h := mem_of_vanishes_fibreLocus (i := i)
      (a := ⟨G, hG⟩ - productGenerator i (.inr 2) * y) fun z hz => by
        show G z - (crossingSection i ((proj12 n).toFun z) *
          transition ((proj13 n).toMorphism.toFun z) (rightStrand i) (leftStrand i)) * y.1 z = 0
        rw [← fibreEquation_eq_mul hz, ← hy z hz, sub_self]
    exact (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right _ _
      (Submodule.mem_sup_left (Ideal.subset_span (Set.mem_range_self (Sum.inr 2)))))).1 h
  obtain ⟨b, hb, r, hr, hbr⟩ := Submodule.mem_sup.1 hJ
  obtain ⟨co, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hb
  refine ⟨co, fun z hz => ?_⟩
  have h := congrFun (congrArg Subtype.val hbr) z
  simp only [AddMemClass.coe_add, Pi.add_apply, hr z hz, add_zero,
    AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, MulMemClass.coe_mul, Pi.mul_apply] at h
  exact h.symm

/-! ### The charts -/

theorem proj13_toFun_chartPoint (e : Fin 2) (w : (configurationSpace n 2).Point) (x : ℂ) :
    (proj13 n).toMorphism.toFun (chartPoint i e w x) = w :=
  proj13_chartPoint e w x

theorem framedX_proj12_chartPoint (e : Fin 2) (w : (configurationSpace n 2).Point) (x : ℂ) :
    framedX ((proj12 n).toFun (chartPoint i e w x)) = framedX w :=
  rfl

theorem transition_proj12_chartPoint (e : Fin 2) (w : (configurationSpace n 2).Point) (x : ℂ) :
    transition ((proj12 n).toFun (chartPoint i e w x)) =
      transition w * ((chartMatrix i e x)⁻¹).val := by
  show ((w.g 0)⁻¹ * (w.g 1 * (chartMatrix i e x)⁻¹)).val = ((w.g 0)⁻¹ * w.g 1).val * _
  simp [mul_assoc]

theorem transitionInv_proj12_chartPoint (e : Fin 2) (w : (configurationSpace n 2).Point) (x : ℂ) :
    transitionInv ((proj12 n).toFun (chartPoint i e w x)) =
      (chartMatrix i e x).val * transitionInv w := by
  show (((w.g 0)⁻¹ * (w.g 1 * (chartMatrix i e x)⁻¹))⁻¹).val = _ * (((w.g 0)⁻¹ * w.g 1)⁻¹).val
  simp [mul_assoc]

/-- The section does not depend on the coordinate of the first chart. -/
theorem crossingSection_proj12_chartPoint_zero (w : (configurationSpace n 2).Point) (x : ℂ) :
    crossingSection i ((proj12 n).toFun (chartPoint i 0 w x)) = crossingSection i w := by
  have hne := (leftStrand_lt_rightStrand i).ne
  have hc : (chartMatrix i 0 x).val = transvection (rightStrand i) (leftStrand i) x := by
    rw [chartMatrix, if_pos rfl]
    rfl
  simp [crossingSection_eq, framedX_proj12_chartPoint, transitionInv_proj12_chartPoint, hc,
    transvection_mul_apply_of_ne, hne]

/-- **The generators are linear in the coordinate of the first chart.** -/
theorem productGenerator_chartPoint_zero (a : Root n 2 ⊕ Fin 3)
    (w : (configurationSpace n 2).Point) (x : ℂ) :
    (productGenerator i a).1 (chartPoint i 0 w x) =
      (generatorConstant i a).1 w + x * (generatorSlope i a).1 w := by
  have hne := (leftStrand_lt_rightStrand i).ne
  rcases a with a | k
  · by_cases h : a = crossingRoot i
    · simp [productGenerator, generatorConstant, generatorSlope, h]
    · simp only [productGenerator, generatorConstant, generatorSlope, if_neg h,
        ZeroMemClass.coe_zero, Pi.zero_apply, mul_zero, add_zero]
      rw [proj13_toFun_chartPoint]
  · fin_cases k <;>
      simp [productGenerator, generatorConstant, generatorSlope, firstSection,
        crossingSection_proj12_chartPoint_zero, transition_proj12_chartPoint,
        mul_chartMatrix_inv_apply, framedX_proj12_chartPoint, proj13_toFun_chartPoint, hne,
        -Matrix.coe_units_inv] <;>
      ring

theorem equationLocus_le_fibreAmbient (Z : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2)
    (configurationSpace n 2).Point) : equationLocus Z i ≤ fibreAmbient i :=
  fun _ hz => fibreLocus_le_fibreAmbient hz.1

/-- The two sides of a point of the fibre product, from its equation. -/
theorem crossingSection_mul_eq_zero {z : (configurationSpace n 3).Point}
    (hz : z ∈ equationLocus (crossingLocus i) i) :
    crossingSection i ((proj12 n).toFun z) *
      transition ((proj13 n).toMorphism.toFun z) (rightStrand i) (leftStrand i) = 0 :=
  (fibreEquation_eq_mul hz.1).symm.trans (hz.2 (crossingRoot i))

/-- **The generators vanish on the fibre product.** -/
theorem productGenerator_eq_zero (a : Root n 2 ⊕ Fin 3) {z : (configurationSpace n 3).Point}
    (hz : z ∈ equationLocus (crossingLocus i) i) : (productGenerator i a).1 z = 0 := by
  obtain ⟨h₁, h₂⟩ := framedX_eq_crossingSection_mul hz.1.1
  rcases a with a | k
  · by_cases h : a = crossingRoot i
    · simp [productGenerator, h]
    · simp only [productGenerator, if_neg h]
      show unitRow a ((proj13 n).toMorphism.toFun z) = 0
      rw [unitRow]
      split_ifs with hc
      · exact (forall_crossingRow_eq_zero_iff.1 hz.1.1).1 _ _ a.row_lt_col
      · exact mem_parabolicLocus.1 (isParabolic_proj13 hz.1) _ _ a.row_lt_col
          ((crossingRoot_ne_iff.1 h).resolve_left hc)
  · fin_cases k
    · simp [productGenerator, firstSection, h₂]
    · simp [productGenerator, firstSection, h₁]
    · simpa [productGenerator, firstSection] using crossingSection_mul_eq_zero hz

/-- The relations of the blocks of `u u'` and its inverse. -/
theorem blockMinor_mul_transitionInv {w : (configurationSpace n 2).Point}
    (hw : w ∈ parabolicLocus i) :
    blockMinor i (transition w) * transitionInv w (leftStrand i) (leftStrand i) =
        transition w (rightStrand i) (rightStrand i) ∧
      blockMinor i (transition w) * transitionInv w (leftStrand i) (rightStrand i) =
        -transition w (leftStrand i) (rightStrand i) := by
  have h₁ := congrFun (congrFun (strandBlock_transitionInv_mul hw) 0) 0
  have h₂ := congrFun (congrFun (strandBlock_transitionInv_mul hw) 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, strandBlock_apply] at h₁ h₂
  constructor <;> rw [blockMinor]
  · linear_combination transition w (rightStrand i) (rightStrand i) * h₁ -
      transition w (rightStrand i) (leftStrand i) * h₂
  · linear_combination transition w (leftStrand i) (leftStrand i) * h₂ -
      transition w (leftStrand i) (rightStrand i) * h₁

/-- The minor is that of `u` on the slices. -/
theorem blockMinor_transition_proj12_chartPoint (e : Fin 2) (w : (configurationSpace n 2).Point)
    (x : ℂ) :
    blockMinor i (transition ((proj12 n).toFun (chartPoint i e w x))) =
      blockMinor i (transition w) := by
  have hne := (leftStrand_lt_rightStrand i).ne
  fin_cases e <;>
    simp [blockMinor, transition_proj12_chartPoint, mul_chartMatrix_inv_apply, hne,
      -Matrix.coe_units_inv] <;> ring

/-- The section of the fibre product on the two slices. -/
theorem minorSection_chartPoint {w : (configurationSpace n 2).Point} {x : ℂ} {e : Fin 2}
    (hz : chartPoint i e w x ∈ equationLocus (crossingLocus i) i) :
    (minorSection i).1 (chartPoint i e w x) =
      ![transition w (rightStrand i) (rightStrand i) * framedX w (leftStrand i) (rightStrand i) +
          transition w (leftStrand i) (rightStrand i) *
            (framedX w (leftStrand i) (leftStrand i) - framedX w (rightStrand i) (rightStrand i)),
        transition w (rightStrand i) (leftStrand i) * framedX w (leftStrand i) (rightStrand i) +
          transition w (leftStrand i) (leftStrand i) *
            (framedX w (leftStrand i) (leftStrand i) -
              framedX w (rightStrand i) (rightStrand i))] e := by
  rw [minorSection_apply, proj13_toFun_chartPoint,
    ← blockMinor_transition_proj12_chartPoint (i := i) e w x,
    blockMinor_mul_crossingSection (crossingLocus_le_parabolicLocus hz.1.1),
    framedX_proj12_chartPoint]
  have hne := (leftStrand_lt_rightStrand i).ne
  fin_cases e <;> simp [transition_proj12_chartPoint, mul_chartMatrix_inv_apply,
    -Matrix.coe_units_inv]

/-- What holds over a point of the second slice in the fibre product. -/
theorem chartPoint_one_cases {w : (configurationSpace n 2).Point} {y : ℂ}
    (hz : chartPoint i 1 w y ∈ equationLocus (crossingLocus i) i) :
    crossingSection i w = 0 ∧ framedX w (leftStrand i) (rightStrand i) = 0 ∧
        framedX w (leftStrand i) (leftStrand i) = framedX w (rightStrand i) (rightStrand i) ∨
      transition w (rightStrand i) (leftStrand i) = 0 := by
  rcases mul_eq_zero.1 (crossingSection_mul_eq_zero hz) with h | h
  · obtain ⟨h₁, h₂⟩ := framedX_eq_crossingSection_mul hz.1.1
    rw [h, zero_mul, framedX_proj12_chartPoint] at h₁ h₂
    rw [neg_zero] at h₂
    refine .inl ⟨?_, h₁, sub_eq_zero.1 h₂⟩
    rw [crossingSection_eq, h₁, h₂]
    ring
  · rw [proj13_toFun_chartPoint] at h
    exact .inr h

/-- What holds over a point of the second slice where `(u u')_ji` vanishes. -/
theorem chartPoint_one_relations {w : (configurationSpace n 2).Point} {y : ℂ}
    (hz : chartPoint i 1 w y ∈ equationLocus (crossingLocus i) i)
    (h : transition w (rightStrand i) (leftStrand i) = 0) :
    transitionInv w (leftStrand i) (leftStrand i) * transition w (leftStrand i) (leftStrand i) = 1 ∧
      transitionInv w (leftStrand i) (leftStrand i) * transition w (leftStrand i) (rightStrand i) +
        transitionInv w (leftStrand i) (rightStrand i) *
          transition w (rightStrand i) (rightStrand i) = 0 ∧
      (y * transition w (leftStrand i) (leftStrand i) -
          transition w (leftStrand i) (rightStrand i)) *
          (framedX w (leftStrand i) (leftStrand i) - framedX w (rightStrand i) (rightStrand i)) -
        transition w (rightStrand i) (rightStrand i) *
          framedX w (leftStrand i) (rightStrand i) = 0 := by
  have hw : w ∈ parabolicLocus i := by
    simpa only [proj13_toFun_chartPoint] using isParabolic_proj13 hz.1
  have h₁ := congrFun (congrFun (strandBlock_transitionInv_mul hw) 0) 0
  have h₂ := congrFun (congrFun (strandBlock_transitionInv_mul hw) 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, strandBlock_apply, h] at h₁ h₂
  refine ⟨h₁, h₂, ?_⟩
  have hne := (leftStrand_lt_rightStrand i).ne
  have he := (forall_crossingRow_eq_zero_iff.1 hz.1.1).2.2
  simp [transition_proj12_chartPoint, mul_chartMatrix_inv_apply, framedX_proj12_chartPoint, hne,
    h, -Matrix.coe_units_inv] at he
  linear_combination he

/-- **The generators on the second chart.** -/
theorem generator_chartPoint_one (a : Root n 2 ⊕ Fin 3) (w : (configurationSpace n 2).Point)
    (y : ℂ) (hz : chartPoint i 1 w y ∈ equationLocus (crossingLocus i) i) :
    (generatorSlope i a).1 w + y * (generatorConstant i a).1 w = 0 := by
  rcases a with a | k
  · by_cases h : a = crossingRoot i
    · simp [generatorConstant, generatorSlope, h]
    · have h0 := productGenerator_eq_zero (.inl a) hz
      simp only [productGenerator, if_neg h] at h0
      rw [proj13_toFun_chartPoint] at h0
      simp [generatorConstant, generatorSlope, h, h0]
  rcases chartPoint_one_cases hz with ⟨hσ, hB, hd⟩ | h
  · fin_cases k <;> simp [generatorConstant, generatorSlope, hσ, hB, hd]
  obtain ⟨h₁, h₂, h₃⟩ := chartPoint_one_relations hz h
  fin_cases k <;> simp [generatorConstant, generatorSlope, h, crossingSection_eq]
  · linear_combination transitionInv w (leftStrand i) (leftStrand i) * h₃ -
      y * (framedX w (leftStrand i) (leftStrand i) - framedX w (rightStrand i) (rightStrand i)) *
        h₁ +
      (framedX w (leftStrand i) (leftStrand i) - framedX w (rightStrand i) (rightStrand i)) * h₂
  · linear_combination transitionInv w (leftStrand i) (rightStrand i) * h₃ -
      y * framedX w (leftStrand i) (rightStrand i) * h₁ +
      framedX w (leftStrand i) (rightStrand i) * h₂

variable (i) in
/-- The multiples: the sections of the generators over `minorSection`. -/
def generatorRatio : Root n 2 ⊕ Fin 3 → (configurationSpace n 2).leftInvariants
  | .inl _ => 0
  | .inr k => ![-⟨_, transitionInv_mem (leftStrand i) (leftStrand i)⟩,
      -⟨_, transitionInv_mem (leftStrand i) (rightStrand i)⟩, 0] k

/-- **The sections of degree `-1` of the generators are multiples of `minorSection`.** -/
theorem exists_generator_eq_minorSection (a : Root n 2 ⊕ Fin 3) (e : Fin 2)
    (w : (configurationSpace n 2).Point) (x : ℂ)
    (hz : chartPoint i e w x ∈ equationLocus (crossingLocus i) i) :
    ![(generatorSlope i a).1 w, -(generatorConstant i a).1 w] e =
      (generatorRatio i a).1 w * (minorSection i).1 (chartPoint i e w x) := by
  rcases Fin.exists_fin_two.1 ⟨e, rfl⟩ with rfl | rfl
  · have hw : w ∈ parabolicLocus i := by
      simpa only [proj13_toFun_chartPoint] using isParabolic_proj13 hz.1
    obtain ⟨hA, hQ⟩ := blockMinor_mul_transitionInv hw
    rcases a with a | k
    · simp [generatorSlope, generatorRatio]
    rw [minorSection_apply, proj13_toFun_chartPoint, crossingSection_proj12_chartPoint_zero]
    fin_cases k <;> simp [generatorSlope, generatorRatio]
    · linear_combination -crossingSection i w * hA
    · linear_combination crossingSection i w * hQ
  rcases a with a | k
  · by_cases h : a = crossingRoot i
    · simp [generatorConstant, generatorRatio, h]
    · have h0 := productGenerator_eq_zero (.inl a) hz
      simp only [productGenerator, if_neg h] at h0
      rw [proj13_toFun_chartPoint] at h0
      simp [generatorConstant, generatorRatio, h, h0]
  rw [minorSection_chartPoint hz]
  rcases chartPoint_one_cases hz with ⟨hσ, hB, hd⟩ | h
  · fin_cases k <;> simp [generatorConstant, generatorRatio, hσ, hB, hd]
  obtain ⟨h₁, -, -⟩ := chartPoint_one_relations hz h
  fin_cases k <;> simp [generatorConstant, generatorRatio, h, crossingSection_eq]
  · linear_combination
      (framedX w (leftStrand i) (leftStrand i) - framedX w (rightStrand i) (rightStrand i)) * h₁
  · linear_combination framedX w (leftStrand i) (rightStrand i) * h₁

end OblomkovRozansky
