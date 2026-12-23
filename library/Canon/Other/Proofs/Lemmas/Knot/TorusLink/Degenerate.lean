import Canon.Other.Proofs.Knot.Families.TorusKnot
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Words
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.SlabLink

/-!
# Meridian circles and the closed trivial braid

Meridian circles of one torus lie in different half planes, so they may be lifted to different
heights, and the concentric circles of a closed trivial braid may be tilted; either gives the
standard unlink.

## Main results

* `Canon.BraidWord.isIsotopic_closedLink_nil_unlink`: the closed trivial braid is the unlink.
* `Canon.Link.isIsotopic_torusLink_zero_left`: so is the torus link of type `(0, n)`.
* `Canon.Link.isIsotopic_closedLink_nil_torusLink`: the two are isotopic.
-/

noncomputable section

open Set Function
open scoped Real ContDiff

namespace Canon

namespace BraidWord

open StrandSystem

/-- The closed trivial braid on `n` strands is the unlink of `n` components. -/
theorem isIsotopic_closedLink_nil_unlink (n : ℕ) :
    (closedLink ([] : BraidWord n)).IsIsotopic (Link.unlink n) := by
  let C := closedSystem ([] : BraidWord n)
  have hC : ∀ p t, C.point p t = ((p : ℝ) + 1, 0) := fun p t => by
    simp [C, closedSystem, Track.close, repeatPoint, track, strandX, strandY]
  have hperm : C.perm = 1 := by simp [C, closedSystem, Track.close, track]
  let T : StrandSystem n :=
    { perm := 1
      point := fun p t => ((p : ℝ) + 1, 3 * (p : ℕ) + Real.cos (2 * π * t))
      contDiff := fun p => by fun_prop
      point_add_one := fun p t => by simp [mul_add, Real.cos_add_two_pi]
      injective := fun t p q h => Fin.ext (by simpa using congrArg Prod.fst h) }
  have h₁ : C.toLink.IsIsotopic T.toLink :=
    StrandSystem.isIsotopic_of_family
      (H := fun u p t => ((p : ℝ) + 1, u * (3 * (p : ℕ) + Real.cos (2 * π * t))))
      (fun p => by fun_prop)
      (fun u _ p t => by simp [hperm, mul_add, Real.cos_add_two_pi])
      (fun u _ t p q h => Fin.ext (by simpa using congrArg Prod.fst h))
      (fun p t => by simp [hC]) (fun p t => by simp [T]) hperm.symm
  have hinj : ∀ c d : T.Component, c.out = d.out → c = d := fun c d h => Quotient.out_injective h
  have hsurj : ∀ p : Fin n, ∃ c : T.Component, c.out = p := fun p =>
    ⟨Quotient.mk _ p, by
      obtain ⟨k, hk⟩ := Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid T.perm) p
      simpa [T] using hk⟩
  let e : T.Component ≃ Fin n := Equiv.ofBijective _ ⟨fun c d h => hinj c d h, hsurj⟩
  have hcard : n = T.toLink.numComponents :=
    ((Nat.card_congr e).trans (Nat.card_fin n)).symm
  have h₂ := SlabLink.isIsotopic_unlink T.toLink
    ((T.componentEquiv.symm.trans e).trans (finCongr hcard)) fun i t => by
      have ht : T.turnCount (T.componentEquiv.symm i) = 1 := by
        simp only [turnCount, T, Equiv.Perm.coe_one]
        exact minimalPeriod_id
      show T.sweptCurve (T.componentEquiv.symm i) t 2 = _
      rw [sweptCurve, ht]
      simp [T, sweep, SlabLink.turnCos, e]
      rfl
  rw [← hcard] at h₂
  exact h₁.trans h₂

end BraidWord

namespace Link

/-- The longitude angle of the `i`-th of `n` meridian circles. -/
def meridianAngle (n i : ℕ) : ℝ := -(2 * π * ((i : ℝ) / n))

/-- The `i`-th of `n` meridian circles, started at its top and lifted by `3 u i`. -/
def liftedMeridian (n i : ℕ) (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  torusPoint (0 * t + meridianAngle n i) (2 * π * t + -(π / 2)) +
    (u * (3 * (i : ℝ))) • EuclideanSpace.single (2 : Fin 3) 1

lemma contDiff_liftedMeridian (n i : ℕ) : ContDiff ℝ ∞ (uncurry (liftedMeridian n i)) :=
  ((contDiff_torusPoint_line 0 (meridianAngle n i) (2 * π) (-(π / 2))).comp contDiff_snd).add
    ((contDiff_fst.mul contDiff_const).smul contDiff_const)

lemma meridianAngle_injective {n : ℕ} {i j : Fin n}
    (h : (meridianAngle n i : Real.Angle) = meridianAngle n j) : i = j := by
  obtain ⟨z, hz⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have hn : (n : ℝ) ≠ 0 := by
    have := i.isLt
    exact_mod_cast (show n ≠ 0 by omega)
  have e : (((j : ℕ) : ℤ) : ℝ) = (((i : ℕ) : ℤ) + (n : ℤ) * z : ℤ) := by
    push_cast
    simp only [meridianAngle] at hz
    field_simp at hz
    have := Real.pi_pos
    nlinarith
  have e' : ((j : ℕ) : ℤ) = (i : ℕ) + (n : ℤ) * z := by exact_mod_cast e
  refine Fin.ext ?_
  have := congrArg (· % (n : ℤ)) e'
  simp only [Int.add_mul_emod_self_left] at this
  rw [← Int.natCast_mod, ← Int.natCast_mod, Nat.mod_eq_of_lt i.isLt,
    Nat.mod_eq_of_lt j.isLt] at this
  exact_mod_cast this.symm

lemma liftedMeridian_fst (n i : ℕ) (u t : ℝ) :
    liftedMeridian n i u t 0 =
        (2 + Real.cos (2 * π * t + -(π / 2))) * Real.cos (meridianAngle n i) ∧
      liftedMeridian n i u t 1 =
        (2 + Real.cos (2 * π * t + -(π / 2))) * Real.sin (meridianAngle n i) := by
  simp [liftedMeridian, torusPoint]

lemma liftedMeridian_eq_imp {n : ℕ} {i j : Fin n} {u s t : ℝ}
    (h : liftedMeridian n i u s = liftedMeridian n j u t) : i = j ∧ ∃ k : ℤ, t = s + k := by
  obtain ⟨hx, hy⟩ := liftedMeridian_fst n i u s
  obtain ⟨hx', hy'⟩ := liftedMeridian_fst n j u t
  rw [h] at hx hy
  have h0 := hx.symm.trans hx'
  have h1 := hy.symm.trans hy'
  have hs : 0 < 2 + Real.cos (2 * π * s + -(π / 2)) := by
    linarith [Real.neg_one_le_cos (2 * π * s + -(π / 2))]
  have ht : 0 < 2 + Real.cos (2 * π * t + -(π / 2)) := by
    linarith [Real.neg_one_le_cos (2 * π * t + -(π / 2))]
  set a := 2 + Real.cos (2 * π * s + -(π / 2))
  set b := 2 + Real.cos (2 * π * t + -(π / 2))
  set α := meridianAngle n i
  set β := meridianAngle n j
  have hab : a = b := by
    refine (pow_left_inj₀ hs.le ht.le two_ne_zero).1 ?_
    linear_combination (a * Real.cos α + b * Real.cos β) * h0 +
      (a * Real.sin α + b * Real.sin β) * h1 -
      a ^ 2 * Real.sin_sq_add_cos_sq α + b ^ 2 * Real.sin_sq_add_cos_sq β
  rw [← hab] at h0 h1
  obtain rfl := meridianAngle_injective
    (Real.Angle.cos_sin_inj (mul_left_cancel₀ hs.ne' h0) (mul_left_cancel₀ hs.ne' h1))
  refine ⟨rfl, ?_⟩
  obtain ⟨-, h'⟩ := torusPoint_eq_iff.1 (add_right_cancel h)
  obtain ⟨z, hz⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h'
  refine ⟨-z, mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) ?_⟩
  push_cast
  linear_combination -hz

/-- The meridian circles, lifted, form a link. -/
def liftedMeridians (n : ℕ) (u : ℝ) : Link where
  numComponents := n
  curve i := liftedMeridian n i u
  smooth i := by
    have h := (contDiff_liftedMeridian n i).comp
      (contDiff_prodMk_right (𝕜 := ℝ) (n := ∞) (F := ℝ) u)
    exact h
  periodic i t := by
    simp only [liftedMeridian]
    congr 1
    exact torusPoint_eq_iff.2 ⟨by simp,
      Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨1, by push_cast; ring⟩⟩
  deriv_ne_zero i t := by
    show deriv (fun t => _ + _) t ≠ 0
    rw [deriv_add_const]
    exact deriv_torusPoint_line_ne_zero (Or.inr (by positivity)) _ _ t
  eq_imp i j s t h := liftedMeridian_eq_imp h

/-- The torus link of type `(0, n)`, `n` meridian circles, is the unlink of `n` components. -/
theorem isIsotopic_torusLink_zero_left (n : ℕ) :
    (torusLink 0 n).IsIsotopic (unlink n) := by
  have hnum : (torusLink 0 n).numComponents = n := by simp [torusLink]
  have h₁ : (torusLink 0 n).IsIsotopic (liftedMeridians n 0) := by
    refine ⟨finCongr hnum, .refl, fun _ =>
      ⟨fun t => t + 1 / 4, by fun_prop, fun t => by simp, fun t => by ring⟩, fun i t => ?_⟩
    show torusCurve 0 n i t = liftedMeridian n i 0 (t + 1 / 4)
    have hn : (n : ℝ) ≠ 0 := by
      have := lt_of_lt_of_eq i.isLt hnum
      exact_mod_cast (show n ≠ 0 by omega)
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn
    simp [liftedMeridian, meridianAngle, torusCurve, Int.ediv_self hn']
    congr 1
    field_simp
    ring
  have h₂ : (liftedMeridians n 0).IsIsotopic (liftedMeridians n 1) :=
    Link.isIsotopic_of_family (n := n) (H := fun i : Fin n => liftedMeridian n i)
      (fun i => contDiff_liftedMeridian n i) (a := 0) (b := 1)
      (fun u _ => ⟨liftedMeridians n u, Equiv.refl _, fun _ => rfl⟩) (Equiv.refl _) (fun _ => rfl)
      (Equiv.refl _) (fun _ => rfl)
  have h₃ := SlabLink.isIsotopic_unlink (liftedMeridians n 1) (Equiv.refl _) fun i t => by
    show liftedMeridian n i 1 t 2 = _
    simp [liftedMeridian, torusPoint, SlabLink.turnCos]
    rw [← Real.sin_neg, ← Real.cos_pi_div_two_sub]
    ring_nf
  exact h₁.trans (h₂.trans h₃)

/-- The closed trivial braid on `n` strands is the torus link of type `(0, n)`. -/
theorem isIsotopic_closedLink_nil_torusLink (n : ℕ) :
    (torusLink 0 n).IsIsotopic (BraidWord.closedLink ([] : BraidWord n)) :=
  (isIsotopic_torusLink_zero_left n).trans (BraidWord.isIsotopic_closedLink_nil_unlink n).symm

end Link

end Canon
