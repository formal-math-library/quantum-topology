import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Annulus
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Homotopy.Lifting

/-!
# Windings in the cable space

The circle coordinate and the bent angle of the orbit coordinate count the windings of paths in
the cable space. So both of its boundary tori and the cabling annulus are injective on
fundamental groups, and an arc across the annulus cannot be pushed, relative to its ends, into
the torus about the pattern.
-/

noncomputable section

open Set Real Topology unitInterval

namespace Canon.CableSurface

/-- Homotopic paths wind equally. -/
theorem winding_eq_of_homotopic {Y : Type*} [TopologicalSpace Y] (φ : C(Y, Circle)) {x y : Y}
    {γ γ' : Path x y} (h : γ.Homotopic γ') {L L' : C(I, ℝ)}
    (hL : ∀ s, Circle.exp (L s) = φ (γ s)) (hL' : ∀ s, Circle.exp (L' s) = φ (γ' s)) :
    L 1 - L 0 = L' 1 - L' 0 := by
  obtain ⟨F⟩ := h
  let G : C(I × I, Circle) := φ.comp F.toContinuousMap
  have h0 : ∀ s, G (0, s) = Circle.exp (L s) := fun s => by simp [G, hL]
  let K := Circle.isCoveringMap_exp.liftHomotopy G L h0
  have hK : ∀ z, Circle.exp (K z) = G z := fun z =>
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts G L h0) z
  have hK₀ : ∀ s, K (0, s) = L s := Circle.isCoveringMap_exp.liftHomotopy_zero G L h0
  have hend : ∀ e : I, e = 0 ∨ e = 1 → ∀ t, K (t, e) = L e := fun e he => by
    refine congr_fun (Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) continuous_const
      (funext fun t => ?_) 0 (hK₀ e))
    simp only [Function.comp_apply, hK, hL]
    rcases he with rfl | rfl <;> simp [G]
  have h1 : (fun s => K (1, s)) = fun s => L' s + (L 0 - L' 0) := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop)
      (funext fun s => ?_) 0 (by rw [hend 0 (Or.inl rfl)]; ring)
    have e0 : Circle.exp (L 0 - L' 0) = 1 := by simp [Circle.exp_sub, hL, hL']
    simp [hK, G, Circle.exp_add, hL', e0]
  have := congr_fun h1 1
  simp only [hend 1 (Or.inr rfl)] at this
  linarith

/-- A path in the circle has a lift. -/
theorem exists_lift_path {x y : Circle} (γ : Path x y) :
    ∃ L : C(I, ℝ), ∀ s, Circle.exp (L s) = γ s := by
  obtain ⟨e, he⟩ := Circle.exp_surjective x
  exact ⟨Circle.isCoveringMap_exp.liftPath γ e (by simp [he]),
    congr_fun (Circle.isCoveringMap_exp.liftPath_lifts γ.toContinuousMap e (by simp [he]))⟩

/-- A loop with a closed lift to a simply connected space is trivial. -/
theorem homotopic_refl_of_lift {A E : Type*} [TopologicalSpace A] [TopologicalSpace E]
    [SimplyConnectedSpace E] (e : C(E, A)) {a : A} (γ : Path a a) (Γ : C(I, E))
    (hΓ : ∀ s, e (Γ s) = γ s) (hclosed : Γ 1 = Γ 0) : γ.Homotopic (Path.refl a) := by
  obtain rfl : e (Γ 0) = a := by rw [hΓ, γ.source]
  let Γ' : Path (Γ 0) (Γ 0) := ⟨Γ, rfl, hclosed⟩
  have := (SimplyConnectedSpace.paths_homotopic Γ' (Path.refl _)).map e
  convert this using 1
  · exact Path.ext (funext fun s => (hΓ s).symm)
  · exact Path.ext (funext fun _ => rfl)

/-- A map of the torus with windings of non-zero determinant is injective on fundamental
groups. -/
theorem injective_map_torus {Y : Type*} [TopologicalSpace Y] (f : C(Torus, Y))
    (φ ψ : C(Y, Circle)) {a b c d : ℤ} (hφ : ∀ x, φ (f x) = x.1 ^ a * x.2 ^ b)
    (hψ : ∀ x, ψ (f x) = x.1 ^ c * x.2 ^ d) (hdet : a * d - b * c ≠ 0) (x : Torus) :
    Function.Injective (FundamentalGroup.map f x) := by
  rw [injective_iff_map_eq_one]
  intro g
  induction g using Quotient.inductionOn with | h γ =>
  intro hg
  have hγ : (γ.map f.continuous).Homotopic (Path.refl (f x)) :=
    Path.Homotopic.Quotient.exact hg
  obtain ⟨A, hA⟩ := exists_lift_path (γ.map (continuous_fst : Continuous (Prod.fst : Torus → _)))
  obtain ⟨B, hB⟩ := exists_lift_path (γ.map (continuous_snd : Continuous (Prod.snd : Torus → _)))
  have hw : ∀ (χ : C(Y, Circle)) (i j : ℤ), (∀ x, χ (f x) = x.1 ^ i * x.2 ^ j) →
      (i : ℝ) * (A 1 - A 0) + j * (B 1 - B 0) = 0 := fun χ i j hχ => by
    obtain ⟨e, he⟩ := Circle.exp_surjective (χ (f x))
    have := winding_eq_of_homotopic χ hγ (L := ⟨fun s => i * A s + j * B s, by fun_prop⟩)
      (L' := .const I e) (fun s => by
        simp [Circle.exp_add, Circle.exp_intCast_mul, hA, hB, hχ]) (fun s => by simp [he])
    simp only [ContinuousMap.coe_mk, ContinuousMap.const_apply, sub_self] at this
    linarith
  have h1 := hw φ a b hφ
  have h2 := hw ψ c d hψ
  have hd : ((a * d - b * c : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hdet
  push_cast at hd
  have eA : A 1 - A 0 = 0 := (mul_eq_zero.1 (show ((a : ℝ) * d - b * c) * (A 1 - A 0) = 0 by
    linear_combination (d : ℝ) * h1 - (b : ℝ) * h2)).resolve_left hd
  have eB : B 1 - B 0 = 0 := (mul_eq_zero.1 (show ((a : ℝ) * d - b * c) * (B 1 - B 0) = 0 by
    linear_combination (a : ℝ) * h2 - (c : ℝ) * h1)).resolve_left hd
  refine Path.Homotopic.Quotient.eq.2 (homotopic_refl_of_lift
    (E := ℝ × ℝ) ⟨fun z => (Circle.exp z.1, Circle.exp z.2), by fun_prop⟩ γ
    ⟨fun s => (A s, B s), by fun_prop⟩ (fun s => by simp [hA, hB]) ?_)
  exact Prod.ext (sub_eq_zero.1 eA) (sub_eq_zero.1 eB)

variable {p : ℤ} {q : ℕ}

/-- The torus about the pattern in the cable space. -/
def innerTorus (hq : 1 ≤ q) : C(Torus, space p q) :=
  ⟨fun x => ⟨collarPoint (x, ⟨0, by simp⟩), (collarPoint_mem hq _).1⟩, by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_tubeMap p q).comp ((shear _).continuous.comp (by fun_prop))⟩

/-- The outer torus of the cable space. -/
def outerTorus (p : ℤ) (hq : 1 ≤ q) : C(Torus, space p q) :=
  ⟨fun x => ⟨(x.1, (x.2 : ℂ)), (Circle.norm_coe _).le, by
    have h := norm_orbitCoord p q (x.1, (x.2 : ℂ))
    rw [Circle.norm_coe, mul_one] at h
    have h2 : (2 : ℝ) ≤ 2 ^ q := le_self_pow₀ one_le_two (by omega)
    linarith [norm_sub_norm_le (orbitCoord p q (x.1, (x.2 : ℂ))) 1, norm_one (α := ℂ)]⟩, by
    fun_prop⟩

/-- The level functions on the torus about the pattern. -/
theorem levelMap_innerTorus (hq : 1 ≤ q) (k m : ℤ) (x : Torus) :
    levelMap p q k m (innerTorus hq x) =
      x.1 ^ ((q : ℤ) * k - p * q * m) * x.2 ^ m := by
  have hR : collarRadius ⟨0, by simp⟩ = 1 / 2 := by
    rw [collarRadius]
    norm_num [show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]]
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = lineAngle (p * q) x := ⟨_, rfl⟩
  have horb : orbitCoord p q (innerTorus (p := p) hq x).1 = 1 + θ / 2 := by
    show orbitCoord p q (collarPoint (p := p) (q := q) (x, _)) = _
    rw [orbitCoord_collarPoint hq, hR, hθ]; push_cast; ring
  have hb : ‖(θ : ℂ) / 2‖ = 1 / 2 := by rw [norm_div, Circle.norm_coe, Complex.norm_ofNat]
  have h1 := norm_sub_norm_le (1 : ℂ) (-((θ : ℂ) / 2))
  have h2 := norm_add_le (1 : ℂ) ((θ : ℂ) / 2)
  rw [sub_neg_eq_add, norm_neg, norm_one, hb] at h1
  rw [norm_one, hb] at h2
  have hg : gapAngle p q (innerTorus hq x) = θ := by
    refine Circle.ext ?_
    show gap (orbitCoord p q (innerTorus (p := p) hq x).1) /
      (‖gap (orbitCoord p q (innerTorus (p := p) hq x).1)‖ : ℂ) = _
    rw [horb, gap_of_middle (by linarith) (by linarith), add_sub_cancel_left, hb]
    push_cast; ring
  have hu : (innerTorus (p := p) hq x).1.1 = x.1 ^ (q : ℤ) := rfl
  show (innerTorus (p := p) hq x).1.1 ^ k * gapAngle p q (innerTorus hq x) ^ m = _
  rw [hg, hu, hθ, lineAngle, ContinuousMap.coe_mk, mul_zpow, ← zpow_mul, ← zpow_mul, ← mul_assoc,
    ← zpow_add]
  ring_nf

/-- The torus about the pattern is injective on fundamental groups in the cable space. -/
theorem injective_map_innerTorus (hq : 1 ≤ q) (x : Torus) :
    Function.Injective (FundamentalGroup.map (innerTorus (p := p) hq) x) :=
  injective_map_torus _ (levelMap p q 1 0) (levelMap p q 0 1) (a := q) (b := 0)
    (c := -(p * q)) (d := 1) (fun y => by rw [levelMap_innerTorus hq]; simp)
    (fun y => by rw [levelMap_innerTorus hq]; simp) (by simp; omega) x

/-- The outer torus is injective on fundamental groups in the cable space. -/
theorem injective_map_outerTorus (hq : 1 ≤ q) (x : Torus) :
    Function.Injective (FundamentalGroup.map (outerTorus p hq) x) :=
  injective_map_torus _ (levelMap p q 1 0) (levelMap p q 0 1) (a := 1) (b := 0)
    (c := -p) (d := q)
    (fun y => by
      rw [levelMap_outer p q hq 1 0 (outerTorus p hq y) (Circle.norm_coe _) y.2 rfl]
      simp [outerTorus])
    (fun y => by
      rw [levelMap_outer p q hq 0 1 (outerTorus p hq y) (Circle.norm_coe _) y.2 rfl]
      simp [outerTorus])
    (by simp; omega) x

/-- The cabling annulus in the cable space. -/
def spaceAnnulus (hq : 2 ≤ q) : C(Circle × Icc (-1 : ℝ) 1, space p q) :=
  ⟨fun z => ⟨annulusPoint p q (z, ⟨0, by simp⟩), (annulusPoint_mem hq _).2⟩, by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_annulusPoint p q).comp
      (f := fun z : Circle × Icc (-1 : ℝ) 1 => (z, (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)))
      (continuous_id.prodMk continuous_const)⟩

/-- The winding along the core on the annulus. -/
theorem levelMap_spaceAnnulus (hq : 2 ≤ q) (z : Circle × Icc (-1 : ℝ) 1) :
    levelMap p q 1 0 (spaceAnnulus hq z) = z.1 ^ (q : ℤ) := by
  simp [levelMap, spaceAnnulus, annulusPoint, fibrePoint]

/-- The annulus is injective on fundamental groups in the cable space. -/
theorem injective_map_spaceAnnulus (hq : 2 ≤ q) (z : Circle × Icc (-1 : ℝ) 1) :
    Function.Injective (FundamentalGroup.map (spaceAnnulus (p := p) hq) z) := by
  rw [injective_iff_map_eq_one]
  intro g
  induction g using Quotient.inductionOn with | h γ =>
  intro hg
  have hγ : (γ.map (spaceAnnulus hq).continuous).Homotopic (Path.refl _) :=
    Path.Homotopic.Quotient.exact hg
  obtain ⟨A, hA⟩ := exists_lift_path
    (γ.map (continuous_fst : Continuous (Prod.fst : Circle × Icc (-1 : ℝ) 1 → _)))
  obtain ⟨e, he⟩ := Circle.exp_surjective (z.1 ^ (q : ℤ))
  have := winding_eq_of_homotopic (levelMap p q 1 0) hγ (L := ⟨fun s => (q : ℤ) * A s, by fun_prop⟩)
    (L' := .const I e) (fun s => by
      show Circle.exp (((q : ℤ) : ℝ) * A s) = _
      rw [Circle.exp_intCast_mul, hA]
      exact (levelMap_spaceAnnulus hq _).symm) (fun s => by simp [he, levelMap_spaceAnnulus])
  have hA1 : A 1 = A 0 := by
    simp only [ContinuousMap.coe_mk, ContinuousMap.const_apply, sub_self, ← mul_sub,
      mul_eq_zero] at this
    exact sub_eq_zero.1 (this.resolve_left (by push_cast; positivity))
  have : ContractibleSpace (Icc (-1 : ℝ) 1) :=
    (convex_Icc (-1 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  exact Path.Homotopic.Quotient.eq.2 (homotopic_refl_of_lift (E := ℝ × Icc (-1 : ℝ) 1)
    ⟨fun w => (Circle.exp w.1, w.2), by fun_prop⟩ γ ⟨fun s => (A s, (γ s).2), by fun_prop⟩
    (fun s => by simp [hA]) (Prod.ext hA1 (by simp)))

/-- An arc across the annulus is not homotopic, relative to its ends, into the torus about the
pattern. -/
theorem not_homotopic_innerTorus (hq : 2 ≤ q) {s s' : Circle}
    (α : Path (s, (⟨1, by norm_num⟩ : Icc (-1 : ℝ) 1)) (s', ⟨-1, by norm_num⟩))
    {x y : Torus} (β : Path x y)
    (hx : innerTorus (one_le_two.trans hq) x = spaceAnnulus (p := p) hq (s, ⟨1, by norm_num⟩))
    (hy : innerTorus (one_le_two.trans hq) y = spaceAnnulus (p := p) hq (s', ⟨-1, by norm_num⟩)) :
    ¬ (α.map (spaceAnnulus hq).continuous).Homotopic
      ((β.map (innerTorus (one_le_two.trans hq)).continuous).cast hx.symm hy.symm) := by
  intro hom
  have hq0 : 1 ≤ q := one_le_two.trans hq
  obtain ⟨A, hA⟩ := exists_lift_path
    (α.map (continuous_fst : Continuous (Prod.fst : Circle × Icc (-1 : ℝ) 1 → _)))
  obtain ⟨B, hB⟩ := exists_lift_path (β.map (continuous_fst : Continuous (Prod.fst : Torus → _)))
  have hw := winding_eq_of_homotopic (levelMap p q 1 0) hom
    (L := ⟨fun u => (q : ℤ) * A u, by fun_prop⟩) (L' := ⟨fun u => (q : ℤ) * B u, by fun_prop⟩)
    (fun u => by
      show Circle.exp (((q : ℤ) : ℝ) * A u) = _
      rw [Circle.exp_intCast_mul, hA]
      exact (levelMap_spaceAnnulus hq _).symm)
    (fun u => by
      show Circle.exp (((q : ℤ) : ℝ) * B u) = levelMap p q 1 0 (innerTorus hq0 (β u))
      rw [Circle.exp_intCast_mul, hB, levelMap_innerTorus hq0]
      simp)
  simp only [ContinuousMap.coe_mk, ← mul_sub] at hw
  have hBA : B 1 - B 0 = A 1 - A 0 := (mul_left_cancel₀ (by push_cast; positivity) hw).symm
  -- the fibre parameters of the two ends
  have hroot : ∀ {a : Icc (-1 : ℝ) 1} {s : Circle} {x : Torus},
      innerTorus hq0 x = spaceAnnulus (p := p) hq (s, a) →
      ((x.1 ^ p : Circle) : ℂ) * root q (bandPoint a 0) =
        ((s ^ p : Circle) : ℂ) * branchRoot q (bandPoint a 0) := fun {a s x} he => by
    have e : collarPoint (p := p) (q := q) (x, ⟨0, by simp⟩) =
        annulusPoint p q ((s, a), ⟨0, by simp⟩) := congrArg Subtype.val he
    have horb : orbitCoord p q (collarPoint (p := p) (q := q) (x, ⟨0, by simp⟩)) =
        bandPoint a 0 := by
      rw [e, annulusPoint, orbitCoord_fibrePoint p q hq0]
    rw [collarPoint_eq x _ hq0, horb, annulusPoint, fibrePoint] at e
    exact (div_left_inj' (two_ne_zero' ℂ)).1 (congrArg Prod.snd e)
  have hR : ∀ a : ℝ, |a| = 1 → bandR a 0 = 1 / 2 := fun a h => by
    rw [bandR, arcRadius_of_ge (by rw [h]; norm_num), h,
      show (1 / 2 : ℝ) + 2 * (1 - 1) = 1 / 2 by norm_num, bandRadius_of_le _ (by norm_num)]
  have him : ∀ a : ℝ, |a| = 1 → (bandPoint a 0).im = arcAngle a * (1 / 2) := fun a h => by
    have ha : arcAngle a = 1 ∨ arcAngle a = -1 := by
      rcases (abs_eq zero_le_one).1 h with rfl | rfl
      · exact Or.inl (arcAngle_of_ge (by norm_num))
      · exact Or.inr (arcAngle_of_le_neg (by norm_num))
    rw [bandPoint, hR a h, bandTime_zero]
    rcases ha with e | e <;> rw [e] <;> simp [Circle.coe_exp]
  have h1 := hroot hx
  have h2 := hroot hy
  have i1 := him 1 (by norm_num)
  have i2 := him (-1) (by norm_num)
  rw [arcAngle_of_ge (by norm_num)] at i1
  rw [arcAngle_of_le_neg (by norm_num)] at i2
  simp only at h1 h2
  rw [branchRoot_of_im_pos (by rw [i1]; norm_num)] at h1
  rw [branchRoot_of_im_neg (by rw [i2]; norm_num), ← mul_assoc, ← Circle.coe_mul] at h2
  have hne : ∀ {ζ : ℂ}, ζ.im ≠ 0 → root q ζ ≠ 0 := fun {ζ} h e => h (by
    rw [← root_pow q hq0 ζ, e, zero_pow (by omega), Complex.zero_im])
  have e1 := Circle.coe_injective (mul_right_cancel₀ (hne (by rw [i1]; norm_num)) h1)
  have e2 := Circle.coe_injective (mul_right_cancel₀ (hne (by rw [i2]; norm_num)) h2)
  have hq' : y.1 * x.1⁻¹ = s' * s⁻¹ := by
    have := congrArg Circle.exp hBA
    rw [Circle.exp_sub, Circle.exp_sub, hA, hA, hB, hB] at this
    simpa [div_eq_mul_inv] using this
  have e3 := congrArg (· ^ p) hq'
  simp only [mul_zpow, inv_zpow, e1, e2] at e3
  have e4 : Circle.exp (2 * π / q) = 1 := by
    rw [mul_assoc, mul_comm (Circle.exp (2 * π / q)), ← mul_assoc] at e3
    simpa using e3
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 e4
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hnq : (n : ℝ) * q = 1 := by
    have hp := pi_pos
    field_simp at hn
    nlinarith [hn]
  have hn0 : (0 : ℝ) < n := by nlinarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by exact_mod_cast hn0)
  nlinarith

end Canon.CableSurface
