import Canon.Lemmas.Links3.Proofs.Manifold3.ChargeTwist.Vectors
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ScaledTubes

/-!
# The zeros of the twisted transverse field as a link

The twisted transverse field of the `j`-th new solid torus vanishes on `2 |m j|` parallels of the
`j`-th component of the link. They form an oriented link, whose linking numbers with the components
add up to twice a combination of the rows of the linking matrix.

## Main definitions and results

* `Published3.Links.ChargeTwist.parallels`: the link of the zeros.
* `Published3.Links.ChargeTwist.exists_zeroAngle`: the angles of all zeros.
* `Published3.Links.ChargeTwist.sum_linkingNumber_parallels`: its linking numbers.
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped Manifold ContDiff Real

namespace Published3.Links.ChargeTwist

/-! ### The angles -/

/-- Angles of one point of the circle differ by an integer. -/
theorem exists_int_of_unitPoint_eq {a b : ℝ} (h : unitPoint a = unitPoint b) :
    ∃ n : ℤ, b = a + n := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.coe_injective h)
  refine ⟨-n, mul_left_cancel₀ (show 2 * π ≠ 0 by positivity) ?_⟩
  push_cast
  linear_combination -hn

/-- The angles at which the transverse field vanishes. -/
def zeroAngle (m : ℤ) (k : ℕ) : ℝ := (2 * k + 1) / (4 * m)

variable {m : ℤ}

/-- The factor of the transverse field at the angles of the zeros. -/
theorem unitPoint_zeroAngle (hm : m ≠ 0) (k : ℕ) :
    unitPoint (2 * (m * zeroAngle m k)) = -1 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [zeroAngle, show 2 * ((m : ℝ) * ((2 * k + 1) / (4 * m))) = 1 / 2 + (k : ℤ) by
    push_cast
    field_simp
    ring]
  have := unitPoint_periodic.int_mul k (1 / 2)
  rw [mul_one] at this
  rw [this, unitPoint_half]

/-- The first `2 |m|` angles are different. -/
theorem zeroAngle_injOn (hm : m ≠ 0) {k k' : ℕ} (hk : k < 2 * m.natAbs) (hk' : k' < 2 * m.natAbs)
    (h : unitPoint (zeroAngle m k) = unitPoint (zeroAngle m k')) : k = k' := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  obtain ⟨n, hn⟩ := exists_int_of_unitPoint_eq h
  have h1 : (k' : ℤ) = k + 2 * m * n := by
    have h2 : (k' : ℝ) = k + 2 * m * n := by
      simp only [zeroAngle] at hn
      field_simp at hn
      linarith
    exact_mod_cast h2
  have h3 : n = 0 := by
    by_contra h0
    have h4 : (2 * m.natAbs : ℤ) ≤ |2 * m * n| := by
      rw [abs_mul, abs_mul, Int.natCast_natAbs, abs_two]
      exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs h0)
    rcases abs_cases (2 * m * n) with ⟨h5, -⟩ | ⟨h5, -⟩ <;> omega
  rw [h3] at h1
  simp at h1
  exact h1.symm

/-- Every zero lies at one of the first `2 |m|` angles. -/
theorem exists_zeroAngle (hm : m ≠ 0) {a : ℝ} (h : unitPoint (2 * (m * a)) = -1) :
    ∃ k < 2 * m.natAbs, unitPoint a = unitPoint (zeroAngle m k) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [← unitPoint_half] at h
  obtain ⟨n, hn⟩ := exists_int_of_unitPoint_eq h.symm
  have hpos : (0 : ℤ) < 2 * m.natAbs := by omega
  refine ⟨(n % (2 * m.natAbs)).toNat, ?_, ?_⟩
  · have := Int.emod_lt_of_pos n hpos
    have := Int.emod_nonneg n hpos.ne'
    omega
  · have h1 : (((n % (2 * m.natAbs)).toNat : ℕ) : ℤ) = n % (2 * m.natAbs) :=
      Int.toNat_of_nonneg (Int.emod_nonneg n hpos.ne')
    have h2 : (n : ℤ) = n % (2 * m.natAbs) + 2 * m * (m.sign * (n / (2 * m.natAbs))) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv n (2 * m.natAbs)]
      rw [Int.natCast_natAbs, ← Int.sign_mul_self_eq_abs]
      ring
    rw [← h1] at h2
    have h3 : (n : ℝ) = ((n % (2 * m.natAbs)).toNat : ℝ) +
        2 * m * ((m.sign * (n / (2 * m.natAbs)) : ℤ) : ℝ) := by exact_mod_cast h2
    have h4 : a = zeroAngle m (n % (2 * m.natAbs)).toNat +
        ((m.sign * (n / (2 * m.natAbs)) : ℤ) : ℝ) * 1 := by
      rw [zeroAngle]
      field_simp
      linarith
    rw [h4, unitPoint_periodic.int_mul]

/-- The sense in which the parallels of the core are run. -/
def sense (m : ℤ) : ℤˣ := if 0 ≤ m then 1 else -1

/-- The sense makes the number of turns positive. -/
theorem sense_mul (m : ℤ) : (sense m : ℤ) * m = |m| := by
  unfold sense
  split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (not_le.1 h)]

/-- Two changes of the sense cancel. -/
theorem sense_mul_self (m : ℤ) (t : ℝ) :
    ((sense m : ℤ) : ℝ) * (((sense m : ℤ) : ℝ) * t) = t := by
  rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]

/-! ### The parallels -/

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- A parallel of a component, run in the sense `κ`, has period one. -/
theorem periodic_parallel (hτ : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) (z : ℂ) (κ : ℤˣ) :
    Function.Periodic (fun t => τ i (((κ : ℤ) : ℝ) * t, z)) 1 := fun t => by
  have hP : Function.Periodic (fun s => τ i (s, z)) 1 := fun s => hτ.periodic i s z
  show τ i (((κ : ℤ) : ℝ) * (t + 1), z) = _
  rw [mul_add]
  exact hP.int_mul κ (((κ : ℤ) : ℝ) * t)

/-- A parallel of a component off the core does not meet the link. -/
theorem areDisjointLoops_parallel (hτ : L.IsOpenTubeFamily τ) (i j : Fin L.numComponents) {z : ℂ}
    (hz : z ≠ 0) (κ : ℤˣ) :
    AreDisjointLoops (fun t => τ i (((κ : ℤ) : ℝ) * t, z)) (L.curve j) where
  contDiff_left := ((hτ.smooth i).comp
    ((contDiff_const.mul contDiff_id).prodMk contDiff_const)).of_le (by simp)
  contDiff_right := (L.smooth j).of_le (by simp)
  periodic_left := periodic_parallel hτ i z κ
  periodic_right := L.periodic j
  apply_ne s t e := hz (hτ.eq_imp i j _ _ (e.trans (hτ.core j t).symm)).2.1

/-- The parallel of a component on which the transverse field vanishes at the `i`-th angle. -/
def parallel (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (m : Fin L.numComponents → ℤ) (i : Σ j, Fin (2 * (m j).natAbs)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  τ i.1 (((sense (m i.1) : ℤ) : ℝ) * t, ((9 / 8 : ℝ) : ℂ) * unitPoint (zeroAngle (m i.1) i.2))

/-- There are zeros only where the discs are turned. -/
theorem ne_zero_of_fin (k : Fin (2 * m.natAbs)) : m ≠ 0 := by
  rintro rfl
  exact absurd k.2 (by simp)

/-- The velocity of a parallel. -/
theorem hasDerivAt_parallel (hτ : L.IsOpenTubeFamily τ) (m : Fin L.numComponents → ℤ)
    (i : Σ j, Fin (2 * (m j).natAbs)) (t : ℝ) :
    HasDerivAt (parallel τ m i) (((sense (m i.1) : ℤ) : ℝ) • fderiv ℝ (τ i.1)
      (((sense (m i.1) : ℤ) : ℝ) * t, ((9 / 8 : ℝ) : ℂ) * unitPoint (zeroAngle (m i.1) i.2))
      (1, 0)) t := by
  set κ : ℝ := ((sense (m i.1) : ℤ) : ℝ)
  set z := ((9 / 8 : ℝ) : ℂ) * unitPoint (zeroAngle (m i.1) i.2)
  have h1 : HasDerivAt (fun t : ℝ => (κ * t, z)) (κ * 1, 0) t :=
    ((hasDerivAt_id t).const_mul κ).prodMk (hasDerivAt_const t z)
  have h2 : HasFDerivAt (τ i.1) (fderiv ℝ (τ i.1) (κ * t, z)) (κ * t, z) :=
    ((hτ.smooth i.1).differentiable (by simp) _).hasFDerivAt
  refine (h2.comp_hasDerivAt t h1).congr_deriv ?_
  rw [← map_smul]
  simp

/-- The zeros of the transverse field as an oriented link. -/
def parallels (hτ : L.IsOpenTubeFamily τ) (m : Fin L.numComponents → ℤ) : Link where
  numComponents := Fintype.card (Σ j, Fin (2 * (m j).natAbs))
  curve i := parallel τ m ((Fintype.equivFin _).symm i)
  smooth i := (hτ.smooth _).comp (by fun_prop)
  periodic i := periodic_parallel hτ _ _ _
  deriv_ne_zero i t := by
    rw [(hasDerivAt_parallel hτ m _ t).deriv]
    refine smul_ne_zero (by simp) fun h => ?_
    have := (hτ.deriv_bijective _ _).1 (h.trans (map_zero _).symm)
    simp at this
  eq_imp i j s t e := by
    set a := (Fintype.equivFin _).symm i with ha
    set b := (Fintype.equivFin _).symm j with hb
    obtain ⟨h1, h2, k, hk⟩ := hτ.eq_imp _ _ _ _ e
    have hab : a = b := by
      obtain ⟨a, k⟩ := a
      obtain ⟨b, l⟩ := b
      obtain rfl : a = b := h1
      refine Sigma.ext rfl (heq_of_eq (Fin.ext (zeroAngle_injOn (ne_zero_of_fin k) k.2 l.2 ?_)))
      exact mul_left_cancel₀ (by norm_num) h2
    refine ⟨(Fintype.equivFin _).symm.injective hab, sense (m b.1) * k, ?_⟩
    rw [hab] at hk
    push_cast
    rw [← sense_mul_self (m b.1) t, ← sense_mul_self (m b.1) s, ← mul_add]
    exact congrArg _ hk

/-! ### Linking numbers -/

variable {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- A parallel of a component links the components as the linking matrix says. -/
theorem linkingNumber_parallel (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (i j : Fin F.numComponents) {r : ℝ} (hr : 0 < r) (b : ℝ) (κ : ℤˣ)
    (h : AreDisjointLoops (fun t => τ i (((κ : ℤ) : ℝ) * t, (r : ℂ) * unitPoint b))
      (F.toLink.curve j)) : Canon.linkingNumber h = κ * F.linkingMatrix i j := by
  have hne : ∀ a, (r : ℂ) * unitPoint a ≠ 0 := fun a =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
  have h0 := areDisjointLoops_parallel hτ.1 i j (Complex.ofReal_ne_zero.2 hr.ne') 1
  have h1 := areDisjointLoops_parallel hτ.1 i j (hne b) 1
  simp only [Units.val_one, Int.cast_one, one_mul] at h0 h1
  have key : Canon.linkingNumber h1 = F.linkingMatrix i j := by
    rw [← linkingNumber_comm h1, ← GridPolygon.linkingNumber_eq_of_deformation h0.symm h1.symm
      (H := fun u t => τ i (t, (r : ℂ) * unitPoint (u * b)))
      ((hτ.1.smooth i).continuous.comp (continuous_snd.prodMk (continuous_const.mul
        ((show Continuous unitPoint by unfold unitPoint; fun_prop).comp
          (continuous_fst.mul continuous_const)))))
      (fun u => by simpa using hτ.1.periodic i 0 _) (fun t => by simp [unitPoint])
      (fun t => by simp)
      fun u t s e => hne _ (hτ.1.eq_imp i j _ _ (e.symm.trans (hτ.1.core j s).symm)).2.1]
    exact F.linkingNumber_longitude_of_pos hτ i j hr h0.symm
  rcases Int.units_eq_one_or κ with rfl | rfl
  · simpa using key
  · rw [← linkingNumber_comm h]
    have h2 : Canon.linkingNumber h.symm = Canon.linkingNumber h1.symm.comp_neg_right := by
      unfold Canon.linkingNumber
      congr 2
      funext t
      simp
    rw [h2, linkingNumber_comp_neg_right h1.symm, linkingNumber_comm h1, key]
    simp

/-- The linking numbers of the zeros with a component add up to twice a combination of the entries
of the linking matrix. -/
theorem sum_linkingNumber_parallels (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (m : Fin F.numComponents → ℤ) (i : Fin F.numComponents)
    (h : ∀ j, AreDisjointLoops ((parallels hτ.1 m).curve j) (F.toLink.curve i)) :
    ∑ j, Canon.linkingNumber (h j) = 2 * ∑ j, F.linkingMatrix j i * m j := by
  let f : (Σ j, Fin (2 * (m j).natAbs)) → ℤ := fun a =>
    (sense (m a.1) : ℤ) * F.linkingMatrix a.1 i
  have h1 : ∑ j, Canon.linkingNumber (h j) = ∑ j, f ((Fintype.equivFin _).symm j) :=
    Finset.sum_congr rfl fun j _ => linkingNumber_parallel hτ _ i (by norm_num) _ _ (h j)
  rw [h1, (Fintype.equivFin _).symm.sum_comp f, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [f]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [← sense_mul]
  linear_combination 2 * m j * F.linkingMatrix j i * Int.units_coe_mul_self (sense (m j))

end Published3.Links.ChargeTwist
