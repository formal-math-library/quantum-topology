/-
The loop of a closed braid turned about a fixed point of the half-plane.
-/
import Canon.Lemmas.Braid.Cable.Slots
import Canon.Lemmas.Braid.ConfLoop.TorusHolonomy
import Canon.Lemmas.Braid.GarsideDivisors
import Canon.Lemmas.Homfly.FramedSkein.LoopBands
import Canon.Lemmas.SkeinStructure.AnnulusClosure.Loops
import Canon.Lemmas.SkeinStructure.Spanning.Helix

/-!
# Turned closed braids

Turn the configurations of a closed braid about a point of the half-plane, `j` times in a turn
around the axis.  The loop so obtained has the holonomy of the braid followed by `-j` full twists.

## Main definitions

* `SkeinStructure.Meridian.turnedPos C φ x`: the point `x` turned by the angle `φ` about `(C, 0)`.

## Main results

* `SkeinStructure.Meridian.loopClass_eq_wordClass_of_holonomy`: a loop has the class of the closed
  braid of its holonomy.
* `SkeinStructure.Meridian.exists_confHomotopic_turned`: the holonomy of a turned closed braid.
* `SkeinStructure.Meridian.exists_wordClass_eq_turned`: the class of a turned closed braid.
-/

noncomputable section

namespace SkeinStructure.Meridian

open Homfly Homfly.LoopBands Braid Braid.ClosedBraid Set
open scoped ContDiff Real

variable {m : ℕ}

/-- The positive lift of the reversal is the Garside element. -/
theorem positivePermBraid_revPerm :
    Hecke.positivePermBraid (Fin.revPerm : Equiv.Perm (Fin (m + 1))) = garside (m + 1) := by
  rw [← fundamental_posGen]
  simp only [Hecke.positivePermBraid, Garside.Perm.fundamental, Garside.Perm.permBraid,
    Submonoid.coe_list_prod, List.map_map]
  rfl

/-! ### Rigid turns of points of a line -/

/-- Half a turn of points of a line through the centre is a negative half twist. -/
theorem holonomy_halfTurn (C : ℝ) {p : Fin (m + 1) → ℝ} {e : Fin (m + 1) ≃ Fin (m + 1)}
    (he : ∀ a b, e a < e b → p b < p a) :
    Holonomy (fun a θ => C + p a * Real.cos θ) (fun a θ => p a * Real.sin θ) 0 π
      (garside (m + 1))⁻¹ := by
  set r : Fin (m + 1) → ℝ → ℝ := fun a θ => C + p a * Real.cos θ with hr
  set z : Fin (m + 1) → ℝ → ℝ := fun a θ => p a * Real.sin θ with hz
  have hπ := Real.pi_pos
  have hp : ∀ a b, a ≠ b → 0 < (p a - p b) * (p a - p b) := fun a b hab => by
    refine mul_self_pos.2 (sub_ne_zero.2 fun h => ?_)
    rcases lt_or_gt_of_ne (e.injective.ne hab) with h' | h'
    · exact absurd h (he a b h').ne'
    · exact absurd h (he b a h').ne
  have hrad : ∀ α β, (∀ θ ∈ Icc α β, ∀ θ' ∈ Icc α β, 0 < Real.cos θ * Real.cos θ') →
      PatternOn r z α β := fun α β h θ hθ θ' hθ' a b hab => Or.inl <| by
    have := mul_pos (hp a b hab) (h θ hθ θ' hθ')
    simp only [hr]
    linarith
  have hhgt : ∀ α β, (∀ θ ∈ Icc α β, ∀ θ' ∈ Icc α β, 0 < Real.sin θ * Real.sin θ') →
      PatternOn r z α β := fun α β h θ hθ θ' hθ' a b hab => Or.inr <| by
    have := mul_pos (hp a b hab) (h θ hθ θ' hθ')
    simp only [hz]
    linarith
  have hc : ∀ θ ∈ Icc 0 (π / 4), 0 < Real.cos θ := fun θ hθ =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hc' : ∀ θ ∈ Icc (3 * π / 4) π, Real.cos θ < 0 := fun θ hθ =>
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hθ.1]) (by linarith [hθ.2])
  have hs : ∀ θ ∈ Icc (π / 4) (3 * π / 4), 0 < Real.sin θ := fun θ hθ =>
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  have h1 : Holonomy r z 0 (π / 4) 1 := by
    have h := Holonomy.piece (by linarith)
      (hrad _ _ fun θ hθ θ' hθ' => mul_pos (hc θ hθ) (hc θ' hθ'))
    rwa [show transportAt r z 0 (π / 4) = 1 from transport_eq_one_of_idle (e := e)
      (fun a b hab => by
        simp only [hr]
        nlinarith [he a b hab, hc 0 ⟨le_rfl, by linarith⟩])
      (fun a b hab => by
        simp only [hr]
        nlinarith [he a b hab, hc (π / 4) ⟨by linarith, le_rfl⟩])] at h
  have h3 : Holonomy r z (3 * π / 4) π 1 := by
    have h := Holonomy.piece (by linarith)
      (hrad _ _ fun θ hθ θ' hθ' => mul_pos_of_neg_of_neg (hc' θ hθ) (hc' θ' hθ'))
    rwa [show transportAt r z (3 * π / 4) π = 1 from
      transport_eq_one_of_idle (e := e.trans Fin.revPerm)
      (fun a b hab => by
        simp only [hr]
        nlinarith [he b a (by simpa using hab), hc' (3 * π / 4) ⟨le_rfl, by linarith⟩])
      (fun a b hab => by
        simp only [hr]
        nlinarith [he b a (by simpa using hab), hc' π ⟨by linarith, le_rfl⟩])] at h
  have h2 : Holonomy r z (π / 4) (3 * π / 4) (garside (m + 1))⁻¹ := by
    have h := Holonomy.piece (by linarith)
      (hhgt _ _ fun θ hθ θ' hθ' => mul_pos (hs θ hθ) (hs θ' hθ'))
    rwa [show transportAt r z (π / 4) (3 * π / 4) = (garside (m + 1))⁻¹ from
      (transport_eq_positivePermBraid_inv (e := e) (e' := e.trans Fin.revPerm)
        (fun a b hab => by
          nlinarith [he a b hab, hc (π / 4) ⟨by linarith, le_rfl⟩])
        (fun a b hab => by
          nlinarith [he b a (by simpa using hab), hc' (3 * π / 4) ⟨le_rfl, by linarith⟩])
        fun a b hab _ => by
          nlinarith [he a b hab, hs (π / 4) ⟨le_rfl, by linarith⟩]).trans (by
          rw [← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans,
            positivePermBraid_revPerm])] at h
  simpa using (h1.trans h2).trans h3

/-- A full turn of points of a line through the centre is a negative full twist. -/
theorem holonomy_fullTurn (C : ℝ) {p : Fin (m + 1) → ℝ} {e : Fin (m + 1) ≃ Fin (m + 1)}
    (he : ∀ a b, e a < e b → p b < p a) :
    Holonomy (fun a θ => C + p a * Real.cos θ) (fun a θ => p a * Real.sin θ) 0 (2 * π)
      (garside (m + 1) ^ 2)⁻¹ := by
  have h := ((holonomy_halfTurn C (p := fun a => -p a) (e := e.trans Fin.revPerm)
    fun a b hab => neg_lt_neg (he b a (by simpa using hab))).comp_monotone
    (φ := fun θ => θ - π) (by fun_prop) (monotone_id.add_const (-π))
    (α' := π) (β' := 2 * π) (by linarith [Real.pi_pos]) (sub_self π) (by ring)).congr
    (r' := fun a θ => C + p a * Real.cos θ) (z' := fun a θ => p a * Real.sin θ)
    (fun a θ _ => by simp [Real.cos_sub_pi]) (fun a θ _ => by simp [Real.sin_sub_pi])
  rw [pow_two, mul_inv_rev]
  exact (holonomy_halfTurn C he).trans h

/-- Full turns of points of a line through the centre, in either sense, are full twists. -/
theorem holonomy_turns (C : ℝ) {p : Fin (m + 1) → ℝ} {e : Fin (m + 1) ≃ Fin (m + 1)}
    (he : ∀ a b, e a < e b → p b < p a) (N : ℕ) :
    Holonomy (fun a θ => C + p a * Real.cos θ) (fun a θ => p a * Real.sin θ) 0 (N * (2 * π))
        ((garside (m + 1) ^ 2) ^ N)⁻¹ ∧
      Holonomy (fun a θ => C + p a * Real.cos (-θ)) (fun a θ => p a * Real.sin (-θ)) 0
        (N * (2 * π)) ((garside (m + 1) ^ 2) ^ N) := by
  have hN : ∀ N : ℕ, Holonomy (fun a θ => C + p a * Real.cos θ) (fun a θ => p a * Real.sin θ) 0
      (N * (2 * π)) ((garside (m + 1) ^ 2) ^ N)⁻¹ := by
    intro N
    induction N with
    | zero =>
      have hp : PatternOn (fun a θ => C + p a * Real.cos θ) (fun a θ => p a * Real.sin θ) 0 0 :=
        fun θ hθ θ' hθ' a b hab => Or.inl <| by
          obtain rfl : θ = 0 := le_antisymm hθ.2 hθ.1
          obtain rfl : θ' = 0 := le_antisymm hθ'.2 hθ'.1
          refine mul_self_pos.2 (sub_ne_zero.2 fun h => ?_)
          simp only [Real.cos_zero, mul_one, add_right_inj] at h
          rcases lt_or_gt_of_ne (e.injective.ne hab) with h' | h'
          · exact absurd h (he a b h').ne'
          · exact absurd h (he b a h').ne
      have h := Holonomy.piece le_rfl hp
      rw [show transportAt (fun a θ => C + p a * Real.cos θ) (fun a θ => p a * Real.sin θ) 0 0 = 1
        from transport_self _ _] at h
      simpa using h
    | succ k ih =>
      have h := ((holonomy_fullTurn C he).comp_monotone (φ := fun θ => θ - k * (2 * π))
        (by fun_prop) (monotone_id.add_const (-(k * (2 * π)))) (α' := k * (2 * π))
        (β' := (k + 1) * (2 * π)) (by linarith [Real.pi_pos]) (sub_self _) (by ring)).congr
        (r' := fun a θ => C + p a * Real.cos θ) (z' := fun a θ => p a * Real.sin θ)
        (fun a θ _ => by simp [Real.cos_sub_nat_mul_two_pi])
        (fun a θ _ => by simp [Real.sin_sub_nat_mul_two_pi])
      rw [pow_succ', mul_inv_rev]
      exact_mod_cast ih.trans h
  refine ⟨hN N, ?_⟩
  have h := (hN N).comp_const_sub (N * (2 * π))
  rw [sub_self, sub_zero, inv_inv] at h
  exact h.congr (fun a θ _ => by simp [Real.cos_nat_mul_two_pi_sub])
    fun a θ _ => by simp [Real.sin_nat_mul_two_pi_sub]

/-! ### The class of a loop from its holonomy -/

/-- **A loop of configurations has the class of the closed braid of its holonomy.** -/
theorem loopClass_eq_wordClass_of_holonomy {π₀ : Equiv.Perm (Fin (m + 1))}
    {r z : Fin (m + 1) → ℝ → ℝ} (h : IsConfLoop π₀ r z) {g : BraidGroup (m + 1)}
    (hg : Holonomy r z 0 (2 * π) g) {w : List (Fin (m + 1 - 1) × Bool)}
    (hw : BraidGroup.mk (m + 1) (FreeGroup.mk w) = g) : loopClass h = wordClass w := by
  obtain ⟨e, v, r', z', hh, hread⟩ := h.exists_confHomotopic_readsOn (Equiv.refl (Fin (m + 1)))
  have hclass : loopClass h = wordClass v :=
    (loopClass_eq_of_confHomotopic hh h hh.isConfLoop_right).trans
      (AnnulusClosure.loopClass_eq_of_readsOn hh.isConfLoop_right hread)
  refine hclass.trans (Spanning.wordClass_eq_of_isConj ?_)
  rw [hw]
  obtain ⟨R, Z, hR, hZ, hRZ, rfl, rfl, rfl, rfl⟩ := hh
  refine (@Holonomy.isConj_of_family m R Z π₀ (fun a => (hR a).continuous)
    (fun a => (hZ a).continuous) (fun u hu θ _ a b hab => (hRZ u hu).ne_or_ne θ hab)
    (fun u hu a => ?_) (fun u hu a => ?_) _ _ hg hread.holonomy).symm
  · simpa using (hRZ u hu).shift_r a 0
  · simpa using (hRZ u hu).shift_z a 0

/-! ### Turned closed braids -/

variable {n : ℕ}

/-- The point `x` turned by the angle `φ` about the point `(C, 0)`. -/
def turnedPos (C φ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (C + (x.1 - C) * Real.cos φ - x.2 * Real.sin φ, (x.1 - C) * Real.sin φ + x.2 * Real.cos φ)

/-- A centre is far enough if turning a strand about it keeps the radius positive. -/
def IsFarCentre (w : List (Fin (n - 1) × Bool)) (C : ℝ) : Prop :=
  0 < C ∧ ∀ k θ, (strandPos w k θ).2 ^ 2 + (strandPos w k θ).1 ^ 2 < 2 * C * (strandPos w k θ).1

/-- A centre far away is far enough. -/
theorem exists_isFarCentre (w : List (Fin (n - 1) × Bool)) : ∃ C, IsFarCentre w C := by
  have h := isConfLoop_strandPos w
  have hb : ∀ k, BddAbove ((fun θ => (strandPos w k θ).2 ^ 2 + (strandPos w k θ).1 ^ 2) ''
      Icc 0 (2 * π)) := fun k =>
    (isCompact_Icc.image (((h.continuous_z k).pow 2).add ((h.continuous_r k).pow 2))).bddAbove
  choose B hB using hb
  refine ⟨∑ k, |B k| + 1, by positivity, fun k θ => ?_⟩
  obtain ⟨q, θ₀, hθ₀, rfl⟩ := exists_int_mul_add_mem_Ico θ
  set k' := (strandPerm w ^ q) k
  have hr := h.shift_r_int q k θ₀
  have hz := h.shift_z_int q k θ₀
  rw [hr, hz]
  have h1 := hB k' ⟨θ₀, Ico_subset_Icc_self hθ₀, rfl⟩
  have h2 : |B k'| ≤ ∑ c, |B c| :=
    Finset.single_le_sum (fun c _ => abs_nonneg (B c)) (Finset.mem_univ k')
  have h3 := one_le_strandPos_fst w k' θ₀
  nlinarith [le_abs_self (B k')]

/-- Turned closed braids are loops of configurations. -/
theorem isConfLoop_turnedPos {w : List (Fin (n - 1) × Bool)} {C : ℝ} (hC : IsFarCentre w C)
    {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) {k : ℤ}
    (hφs : ∀ θ, φ (θ + 2 * π) = φ θ + k * (2 * π))
    (hψs : ∀ θ, ψ (θ + 2 * π) = ψ θ + 2 * π) :
    IsConfLoop (strandPerm w) (fun a θ => (turnedPos C (φ θ) (strandPos w a (ψ θ))).1)
      (fun a θ => (turnedPos C (φ θ) (strandPos w a (ψ θ))).2) where
  contDiff_r a := ((contDiff_const.add (((contDiff_fst.comp ((contDiff_strandPos w a).comp hψ)).sub
    contDiff_const).mul (Real.contDiff_cos.comp hφ))).sub
    ((contDiff_snd.comp ((contDiff_strandPos w a).comp hψ)).mul (Real.contDiff_sin.comp hφ)))
  contDiff_z a := (((contDiff_fst.comp ((contDiff_strandPos w a).comp hψ)).sub
    contDiff_const).mul (Real.contDiff_sin.comp hφ)).add
    ((contDiff_snd.comp ((contDiff_strandPos w a).comp hψ)).mul (Real.contDiff_cos.comp hφ))
  pos a θ := by
    have h := hC.2 a (ψ θ)
    set x := strandPos w a (ψ θ)
    simp only [turnedPos]
    by_contra! hle
    set X := (x.1 - C) * Real.cos (φ θ) - x.2 * Real.sin (φ θ) with hX
    set Y := (x.1 - C) * Real.sin (φ θ) + x.2 * Real.cos (φ θ) with hY
    have hXY : X ^ 2 + Y ^ 2 = (x.1 - C) ^ 2 + x.2 ^ 2 := by
      linear_combination ((x.1 - C) ^ 2 + x.2 ^ 2) * Real.sin_sq_add_cos_sq (φ θ)
    nlinarith [hC.1, sq_nonneg Y]
  inj θ a b hr hz := by
    simp only [turnedPos] at hr hz
    refine strandPos_injective w (ψ θ) (Prod.ext ?_ ?_)
    · linear_combination Real.cos (φ θ) * hr + Real.sin (φ θ) * hz +
        ((strandPos w b (ψ θ)).1 - (strandPos w a (ψ θ)).1) * Real.sin_sq_add_cos_sq (φ θ)
    · linear_combination -Real.sin (φ θ) * hr + Real.cos (φ θ) * hz +
        ((strandPos w b (ψ θ)).2 - (strandPos w a (ψ θ)).2) * Real.sin_sq_add_cos_sq (φ θ)
  shift_r a θ := by
    simp only [turnedPos, hφs, hψs, strandPos_add_two_pi, Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi]
  shift_z a θ := by
    simp only [turnedPos, hφs, hψs, strandPos_add_two_pi, Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi]

/-- The turn of `j` full turns in a turn of the angle, as a loop. -/
theorem isConfLoop_turned {w : List (Fin (n - 1) × Bool)} {C : ℝ} (hC : IsFarCentre w C) (j : ℤ) :
    IsConfLoop (strandPerm w) (fun a θ => (turnedPos C (j * θ) (strandPos w a θ)).1)
      (fun a θ => (turnedPos C (j * θ) (strandPos w a θ)).2) :=
  isConfLoop_turnedPos hC (φ := fun θ => j * θ) (ψ := id) (contDiff_const.mul contDiff_id)
    contDiff_id (k := j) (fun θ => by ring) fun θ => rfl

/-- A turned closed braid is homotopic to a loop whose holonomy is the braid followed by `-j`
full twists. -/
theorem exists_confHomotopic_turned (w : List (Fin (m + 1 - 1) × Bool)) {C : ℝ}
    (hC : IsFarCentre w C) (j : ℤ) :
    ∃ r' z', ConfHomotopic (strandPerm w) (fun a θ => (turnedPos C (j * θ) (strandPos w a θ)).1)
        (fun a θ => (turnedPos C (j * θ) (strandPos w a θ)).2) r' z' ∧
      Holonomy r' z' 0 (2 * π)
        (BraidGroup.mk (m + 1) (FreeGroup.mk w) * (garside (m + 1) ^ 2) ^ (-j)) := by
  have hπ := Real.pi_pos
  set f : ℝ → ℝ := fun θ => 2 * π * Real.smoothTransition (θ / π) with hf
  set g : ℝ → ℝ := fun θ => 2 * π * Real.smoothTransition ((θ - π) / π) with hg
  have hfd : ContDiff ℝ ∞ f := contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.div_const π))
  have hgd : ContDiff ℝ ∞ g := contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const π))
  have hfm : Monotone f := fun x y hxy => mul_le_mul_of_nonneg_left
    (Real.smoothTransition.monotone (div_le_div_of_nonneg_right hxy hπ.le)) (by positivity)
  have hgm : Monotone g := fun x y hxy => mul_le_mul_of_nonneg_left
    (Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hπ.le))
    (by positivity)
  have hf1 : ∀ θ, π ≤ θ → f θ = 2 * π := fun θ hθ => by
    simp [hf, Real.smoothTransition.one_of_one_le ((one_le_div hπ).2 hθ)]
  have hg0 : ∀ θ, θ ≤ π → g θ = 0 := fun θ hθ => by
    simp [hg, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hθ) hπ.le)]
  have hg1 : g (2 * π) = 2 * π := by
    simp [hg, show (2 * π - π) / π = 1 by field_simp; ring]
  obtain ⟨ψ, hψ, hψs, hψf⟩ := exists_reparam_extension hfd
    (fun θ hθ => by simp [hf, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg hθ hπ.le)]) (fun θ hθ => hf1 θ (by linarith))
  obtain ⟨φ, hφ, hφs, hφg⟩ := exists_reparam_extension hgd
    (fun θ hθ => hg0 θ (by linarith)) fun θ (hθ : 2 * π ≤ θ) => by
      simp [hg, Real.smoothTransition.one_of_one_le
        (show 1 ≤ (θ - π) / π from (one_le_div hπ).2 (by linarith))]
  have hψI : ∀ θ ∈ Icc 0 (2 * π), ψ θ = f θ := fun θ hθ => by
    rcases hθ.2.lt_or_eq with h | rfl
    · exact hψf θ ⟨hθ.1, h⟩
    · have h0 := hψs 0
      rw [zero_add] at h0
      rw [h0, hψf 0 ⟨le_rfl, by positivity⟩, hf1 (2 * π) (by linarith)]
      simp [hf]
  have hφI : ∀ θ ∈ Icc 0 (2 * π), φ θ = g θ := fun θ hθ => by
    rcases hθ.2.lt_or_eq with h | rfl
    · exact hφg θ ⟨hθ.1, h⟩
    · have h0 := hφs 0
      rw [zero_add] at h0
      rw [h0, hφg 0 ⟨le_rfl, by positivity⟩, hg1, hg0 _ hπ.le, zero_add]
  -- the homotopy
  set A : ℝ → ℝ → ℝ := fun u θ => j * ((1 - u) * θ + u * φ θ) with hA
  set B : ℝ → ℝ → ℝ := fun u θ => (1 - u) * θ + u * ψ θ with hB
  have hloop : ∀ u, IsConfLoop (strandPerm w)
      (fun a θ => (turnedPos C (A u θ) (strandPos w a (B u θ))).1)
      (fun a θ => (turnedPos C (A u θ) (strandPos w a (B u θ))).2) := fun u =>
    isConfLoop_turnedPos hC
      (contDiff_const.mul ((contDiff_const.mul contDiff_id).add (contDiff_const.mul hφ)))
      ((contDiff_const.mul contDiff_id).add (contDiff_const.mul hψ)) (k := j)
      (fun θ => by simp only [hA, hφs]; ring) fun θ => by simp only [hB, hψs]; ring
  have hA2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => A q.1 q.2 := contDiff_const.mul
    (((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul (hφ.comp contDiff_snd)))
  have hB2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => B q.1 q.2 :=
    ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul (hψ.comp contDiff_snd))
  have hsp : ∀ a, ContDiff ℝ ∞ fun q : ℝ × ℝ => strandPos w a (B q.1 q.2) := fun a =>
    (contDiff_strandPos w a).comp hB2
  have hhom : ConfHomotopic (strandPerm w)
      (fun a θ => (turnedPos C (j * θ) (strandPos w a θ)).1)
      (fun a θ => (turnedPos C (j * θ) (strandPos w a θ)).2)
      (fun a θ => (turnedPos C (j * φ θ) (strandPos w a (ψ θ))).1)
      (fun a θ => (turnedPos C (j * φ θ) (strandPos w a (ψ θ))).2) := by
    refine ⟨fun u a θ => (turnedPos C (A u θ) (strandPos w a (B u θ))).1,
      fun u a θ => (turnedPos C (A u θ) (strandPos w a (B u θ))).2, fun a => ?_, fun a => ?_,
      fun u _ => hloop u, ?_, ?_, ?_, ?_⟩
    · exact (contDiff_const.add (((contDiff_fst.comp (hsp a)).sub contDiff_const).mul
        (Real.contDiff_cos.comp hA2))).sub
        ((contDiff_snd.comp (hsp a)).mul (Real.contDiff_sin.comp hA2))
    · exact (((contDiff_fst.comp (hsp a)).sub contDiff_const).mul
        (Real.contDiff_sin.comp hA2)).add
        ((contDiff_snd.comp (hsp a)).mul (Real.contDiff_cos.comp hA2))
    all_goals funext a θ; simp [hA, hB]
  -- the holonomy of the end
  set r' := fun a θ => (turnedPos C (j * φ θ) (strandPos w a (ψ θ))).1 with hr'
  set z' := fun a θ => (turnedPos C (j * φ θ) (strandPos w a (ψ θ))).2 with hz'
  have hfst : Holonomy r' z' 0 π (BraidGroup.mk (m + 1) (FreeGroup.mk w)) := by
    have hI : ∀ θ ∈ Icc 0 π, φ θ = 0 ∧ ψ θ = f θ := fun θ hθ =>
      ⟨by rw [hφI θ ⟨hθ.1, by linarith [hθ.2]⟩, hg0 θ hθ.2], hψI θ ⟨hθ.1, by linarith [hθ.2]⟩⟩
    exact ((readsOn_strandPos w).holonomy.comp_monotone hfd.continuous hfm hπ.le
      (by simp [hf]) (hf1 π le_rfl)).congr
      (fun a θ hθ => by simp [hr', turnedPos, hI θ hθ])
      fun a θ hθ => by simp [hz', turnedPos, hI θ hθ]
  set p : Fin (m + 1) → ℝ := fun a => ((m + 1 : ℕ) : ℝ) - ((strandPerm w a : Fin _) : ℕ) - C
  have he : ∀ a b, strandPerm w a < strandPerm w b → p b < p a := fun a b hab => by
    have : ((strandPerm w a : Fin _) : ℕ) < ((strandPerm w b : Fin _) : ℕ) := hab
    have h' : (((strandPerm w a : Fin _) : ℕ) : ℝ) < (((strandPerm w b : Fin _) : ℕ) : ℝ) := by
      exact_mod_cast this
    simp only [p]
    linarith
  have hI : ∀ θ ∈ Icc π (2 * π), φ θ = g θ ∧ ∀ a, strandPos w a (ψ θ) = (p a + C, 0) :=
    fun θ hθ => ⟨hφI θ ⟨by linarith [hθ.1], hθ.2⟩, fun a => by
      rw [hψI θ ⟨by linarith [hθ.1], hθ.2⟩, hf1 θ hθ.1,
        show 2 * π = 0 + 2 * π by ring, strandPos_add_two_pi, strandPos_zero]
      simp [p]⟩
  have hsnd : Holonomy r' z' π (2 * π) ((garside (m + 1) ^ 2) ^ (-j)) := by
    obtain ⟨N, hN⟩ := Int.eq_nat_or_neg j
    obtain ⟨hpos, hneg⟩ := holonomy_turns C he N
    have hN0 : (fun θ => (N : ℝ) * g θ) π = 0 := by simp [hg0 π le_rfl]
    have hN1 : (fun θ => (N : ℝ) * g θ) (2 * π) = N * (2 * π) := by simp [hg1]
    rcases hN with rfl | rfl
    · rw [zpow_neg, zpow_natCast]
      refine (hpos.comp_monotone (φ := fun θ => (N : ℝ) * g θ)
        (continuous_const.mul hgd.continuous) (hgm.const_mul (Nat.cast_nonneg _))
        (by linarith) hN0 hN1).congr (fun a θ hθ => ?_) fun a θ hθ => ?_ <;>
        simp [hr', hz', turnedPos, hI θ hθ]
    · rw [neg_neg, zpow_natCast]
      refine (hneg.comp_monotone (φ := fun θ => (N : ℝ) * g θ)
        (continuous_const.mul hgd.continuous) (hgm.const_mul (Nat.cast_nonneg _))
        (by linarith) hN0 hN1).congr (fun a θ hθ => ?_) fun a θ hθ => ?_ <;>
        simp [hr', hz', turnedPos, hI θ hθ]
  exact ⟨r', z', hhom, hfst.trans hsnd⟩

/-- **The class of a turned closed braid.**  It is the class of the closed braid of the braid
followed by `-j` full twists. -/
theorem exists_wordClass_eq_turned (w : List (Fin (m + 1 - 1) × Bool)) {C : ℝ}
    (hC : IsFarCentre w C) (j : ℤ) :
    ∃ w' : List (Fin (m + 1 - 1) × Bool),
      BraidGroup.mk (m + 1) (FreeGroup.mk w') =
        BraidGroup.mk (m + 1) (FreeGroup.mk w) * (garside (m + 1) ^ 2) ^ (-j) ∧
      loopClass (isConfLoop_turned hC j) = wordClass w' := by
  obtain ⟨r', z', hhom, hhol⟩ := exists_confHomotopic_turned w hC j
  obtain ⟨w', hw'⟩ := LoopBands.exists_word
    (BraidGroup.mk (m + 1) (FreeGroup.mk w) * (garside (m + 1) ^ 2) ^ (-j))
  exact ⟨w', hw', (loopClass_eq_of_confHomotopic hhom (isConfLoop_turned hC j)
    hhom.isConfLoop_right).trans
      (loopClass_eq_wordClass_of_holonomy hhom.isConfLoop_right hhol hw')⟩

end SkeinStructure.Meridian
