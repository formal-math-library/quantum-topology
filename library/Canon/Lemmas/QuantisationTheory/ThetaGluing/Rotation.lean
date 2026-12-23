/-
Gluing by a torus loop at a point that a generator rotates about.
-/
import Canon.QuantumRep.SUn.ThetaIdentification

/-!
# Gluing and the direction of rotation

For a marking whose generators all turn the upper half-plane about `i` by one angle, the torus
loop `diag (s, s, s⁻²)` glues the trivial bundle to the representation whose value at a generator
is that rotation to the same weights. For the conjugate marking, whose generators turn the other
way, the same loop does not glue to that representation.

## Main results

* `QuantisationTheory.ThetaGluing.isGluingOf_rotation`
* `QuantisationTheory.ThetaGluing.not_isGluingOf_mirror_rotation`
* `QuantisationTheory.ThetaGluing.exists_isGluingOf_not_isGluingOf_mirror`
-/

noncomputable section

open scoped MatrixGroups Topology
open QuantumRep.SUn FlatConnection UpperHalfPlane Filter

namespace QuantisationTheory.ThetaGluing

variable {g : ℕ}

/-- A rotation about `i`, whose square root of the multiplier is `(3 + 4i) / 5`. -/
def rotation : SL(2, ℝ) :=
  ⟨!![3 / 5, 4 / 5; -(4 / 5), 3 / 5], by rw [Matrix.det_fin_two_of]; norm_num⟩

/-- The factor by which the rotation multiplies `(z + i) / (z - i)`. -/
def multiplier : ℂ :=
  (3 - 4 * Complex.I) / (3 + 4 * Complex.I)

/-- The torus element `diag (t, t, t⁻²)`. -/
def torus (t : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![t, t, (t ^ 2)⁻¹]

/-- Six factors whose product is `t` and `t⁻¹` in the places `i`, `j` of the diagonal. -/
def torusFactors (p q : {p : Fin 3 × Fin 3 // p.1 ≠ p.2}) : List (RootFactor 3) :=
  [(p, 1, 1), (q, -1, -1), (p, 1, 1), (p, 0, -1), (q, 0, 1), (p, 0, -1)]

/-- The loop `diag (s, s, s⁻²)` as a product of root factors. -/
def torusLoop : List (RootFactor 3) :=
  torusFactors ⟨(0, 2), by decide⟩ ⟨(2, 0), by decide⟩ ++
    torusFactors ⟨(1, 2), by decide⟩ ⟨(2, 1), by decide⟩

/-- The loop of a concatenation is the product of the loops. -/
theorem loopMatrix_append {N : ℕ} (u v : List (RootFactor N)) (s : ℂ) :
    loopMatrix (u ++ v) s = loopMatrix u s * loopMatrix v s := by
  induction u with
  | nil => simp [loopMatrix]
  | cons x u ih =>
    obtain ⟨p, m, a⟩ := x
    simp only [List.cons_append, loopMatrix, ih, mul_assoc]

/-- The factors of the first place. -/
theorem loopMatrix_torusFactors_zero {s : ℂ} (hs : s ≠ 0) :
    loopMatrix (torusFactors ⟨(0, 2), by decide⟩ ⟨(2, 0), by decide⟩) s =
      Matrix.diagonal ![s, 1, s⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [torusFactors, loopMatrix, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply, hs]

/-- The factors of the second place. -/
theorem loopMatrix_torusFactors_one {s : ℂ} (hs : s ≠ 0) :
    loopMatrix (torusFactors ⟨(1, 2), by decide⟩ ⟨(2, 1), by decide⟩) s =
      Matrix.diagonal ![1, s, s⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [torusFactors, loopMatrix, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply, hs]

/-- The loop of `torusLoop` is the torus element. -/
theorem loopMatrix_torusLoop {s : ℂ} (hs : s ≠ 0) : loopMatrix torusLoop s = torus s := by
  rw [torusLoop, loopMatrix_append, loopMatrix_torusFactors_zero hs,
    loopMatrix_torusFactors_one hs, Matrix.diagonal_mul_diagonal, torus]
  congr 1
  ext i
  fin_cases i <;> simp [pow_two]

/-- The torus elements multiply. -/
theorem torus_mul (s t : ℂ) : torus (s * t) = torus s * torus t := by
  rw [torus, torus, torus, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp [mul_pow, mul_comm]

/-- A torus element has determinant one. -/
theorem det_torus {t : ℂ} (ht : t ≠ 0) : (torus t).det = 1 := by
  rw [torus, Matrix.det_diagonal, Fin.prod_univ_three]
  simp
  field_simp

/-- There is a marking whose generators are all the rotation. -/
theorem exists_rotationMarking (g : ℕ) :
    ∃ h : SurfaceGroupExtension g →* SL(2, ℝ),
      (∀ x, markedGenerator h x = rotation) ∧ h (PresentedGroup.of none) = 1 := by
  let f : Option (Fin g × Fin 2) → SL(2, ℝ) := fun o => o.elim 1 fun _ => rotation
  have hf : ∀ r ∈ surfaceExtensionRels g, FreeGroup.lift f r = 1 := by
    rintro r (rfl | ⟨x, rfl⟩)
    · rw [map_mul, map_inv, FreeGroup.lift_apply_of, FreeGroup.map.mk, FreeGroup.lift_mk,
        surfaceWord]
      simp only [f, Option.elim, inv_one, mul_one]
      induction List.finRange g with
      | nil => simp
      | cons a l ih =>
        simp only [List.flatMap_cons, List.map_append, List.prod_append, ih]
        simp
    · simp [f]
  exact ⟨PresentedGroup.toGroup hf, fun x => PresentedGroup.toGroup.of hf,
    PresentedGroup.toGroup.of hf⟩

/-- If all the generators fix `i`, the orbit of `i` is a point. -/
theorem markedOrbit_eq_of_generators_fix {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : h (PresentedGroup.of none) • UpperHalfPlane.I = UpperHalfPlane.I)
    (hx : ∀ x, markedGenerator h x • UpperHalfPlane.I = UpperHalfPlane.I) :
    markedOrbit h = {Complex.I} := by
  have hall : ∀ y, h y • UpperHalfPlane.I = UpperHalfPlane.I := by
    intro y
    have hy : y ∈ Subgroup.closure (Set.range (PresentedGroup.of
        (rels := surfaceExtensionRels g))) := by
      rw [PresentedGroup.closure_range_of]
      trivial
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨o, rfl⟩ := hy
      cases o with
      | none => exact hc
      | some x => exact hx x
    | one => rw [map_one, one_smul]
    | mul a b _ _ ha hb => rw [map_mul, mul_smul, hb, ha]
    | inv a _ ha => rw [map_inv, inv_smul_eq_iff, ha]
  ext z
  simp only [markedOrbit, hall, Set.mem_range, Set.mem_singleton_iff, exists_const]
  exact ⟨fun e => e.symm, fun e => e.symm⟩

/-- The numerator and the denominator of the multiplier are not zero. -/
theorem three_sub_four_I_ne_zero : (3 - 4 * Complex.I : ℂ) ≠ 0 ∧ (3 + 4 * Complex.I : ℂ) ≠ 0 :=
  ⟨fun h => by simpa using congrArg Complex.re h, fun h => by simpa using congrArg Complex.re h⟩

/-- In the coordinate `(z + i) / (z - i)` the rotation is multiplication by the multiplier. -/
theorem rotation_smul (z : ℍ) (hz : (z : ℂ) ≠ Complex.I) :
    (((rotation • z : ℍ) : ℂ) + Complex.I) / (((rotation • z : ℍ) : ℂ) - Complex.I) =
      multiplier * (((z : ℂ) + Complex.I) / ((z : ℂ) - Complex.I)) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [rotation, multiplier, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Algebra.algebraMap_self_apply, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_ofNat]
  have hd : (-(4 / 5) * (z : ℂ) + 3 / 5) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact z.im_ne_zero (by linarith)
  have h1 : (z : ℂ) - Complex.I ≠ 0 := sub_ne_zero.2 hz
  have h2 := three_sub_four_I_ne_zero.2
  have hd5 : 5 * (-(4 / 5) * (z : ℂ) + 3 / 5) ≠ 0 := mul_ne_zero (by norm_num) hd
  have h3 : (3 / 5 * (z : ℂ) + 4 / 5) / (-(4 / 5) * (z : ℂ) + 3 / 5) - Complex.I =
      (3 + 4 * Complex.I) * ((z : ℂ) - Complex.I) / (5 * (-(4 / 5) * (z : ℂ) + 3 / 5)) := by
    rw [div_sub' hd, div_eq_div_iff hd hd5]
    linear_combination (4 * (-(4 / 5) * (z : ℂ) + 3 / 5)) * Complex.I_sq
  have h4 : (3 / 5 * (z : ℂ) + 4 / 5) / (-(4 / 5) * (z : ℂ) + 3 / 5) + Complex.I =
      (3 - 4 * Complex.I) * ((z : ℂ) + Complex.I) / (5 * (-(4 / 5) * (z : ℂ) + 3 / 5)) := by
    rw [div_add' _ _ _ hd, div_eq_div_iff hd hd5]
    linear_combination (4 * (-(4 / 5) * (z : ℂ) + 3 / 5)) * Complex.I_sq
  rw [h3, h4, div_div_div_cancel_right₀ hd5, mul_div_mul_comm]

/-- **The torus loop glues to the rotation read in the weights of the loop.** -/
theorem isGluingOf_rotation {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hx : ∀ x, markedGenerator h x = rotation) :
    IsGluingOf h (fun _ : Fin g × Fin 2 => torus multiplier) torusLoop := by
  have hi : Complex.I ∈ markedOrbit h := ⟨1, by simp⟩
  have hne : ∀ z : ℂ, z ∉ markedOrbit h → z - Complex.I ≠ 0 :=
    fun z hz e => hz (by rwa [sub_eq_zero.1 e])
  refine ⟨fun z => torus ((z + Complex.I) / (z - Complex.I)),
    fun s => torus (2 * Complex.I + s), fun i j => ?_, fun z hz => ?_, fun x z hz => ?_,
    fun i j => ?_, ?_, ?_⟩
  · intro z hz
    have h1 := hne z hz.2
    have h2 : z + Complex.I ≠ 0 := fun e => by
      have := congrArg Complex.im e
      simp at this
      linarith [hz.1.out]
    refine DifferentiableAt.differentiableWithinAt ?_
    have hu : DifferentiableAt ℂ (fun z => (z + Complex.I) / (z - Complex.I)) z :=
      (differentiableAt_id.add_const _).div (differentiableAt_id.sub_const _) h1
    by_cases hij : i = j
    · subst hij
      fin_cases i <;> simp [torus]
      · exact hu
      · exact hu
      · exact (hu.pow 2).inv (pow_ne_zero 2 (div_ne_zero h2 h1))
    · simp [torus, Matrix.diagonal_apply_ne _ hij]
  · exact det_torus (div_ne_zero (fun e => by
      have := congrArg Complex.im e
      simp at this
      linarith [z.im_pos]) (hne z hz))
  · show torus _ = torus multiplier * torus _
    rw [← torus_mul, hx, rotation_smul z fun e => hz (by rwa [e])]
  · by_cases hij : i = j
    · subst hij
      have h0 : (2 * Complex.I + (0 : ℂ)) ≠ 0 := by simp
      fin_cases i <;> simp [torus]
      · exact analyticAt_const.add analyticAt_id
      · exact analyticAt_const.add analyticAt_id
      · exact ((analyticAt_const.add analyticAt_id).pow 2).inv (pow_ne_zero 2 h0)
    · simp [torus, Matrix.diagonal_apply_ne _ hij, analyticAt_const]
  · exact det_torus (by simp)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [loopMatrix_torusLoop hs, ← torus_mul]
    congr 1
    have h0 : Complex.I + s - Complex.I = s := by ring
    rw [h0, div_mul_cancel₀ _ hs]
    ring

/-- The conjugate marking turns by the inverse rotation. -/
theorem markedGenerator_mirror {h : SurfaceGroupExtension g →* SL(2, ℝ)} {x : Fin g × Fin 2}
    (hx : markedGenerator h x = rotation) :
    (markedGenerator (mirrorMarking h) x).1 = !![3 / 5, -(4 / 5); 4 / 5, 3 / 5] := by
  change reflection * (markedGenerator h x).1 * reflection = _
  rw [hx]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflection, rotation, Matrix.mul_apply, Fin.sum_univ_two]

/-- The traces of the two torus elements differ. -/
theorem trace_torus_ne : (torus multiplier).trace ≠ (torus multiplier⁻¹).trace := by
  intro h
  have := congrArg Complex.im h
  simp [torus, multiplier, Matrix.trace, Fin.sum_univ_three, pow_two, Complex.div_im,
    Complex.div_re, Complex.normSq] at this
  norm_num at this

/-- **The conjugate marking does not glue so**: the same loop and the same representation, with
the generators turning the other way. -/
theorem not_isGluingOf_mirror_rotation [NeZero g] {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hx : ∀ x, markedGenerator h x = rotation)
    (hc : h (PresentedGroup.of none) = 1) :
    ¬ IsGluingOf (mirrorMarking h) (fun _ : Fin g × Fin 2 => torus multiplier) torusLoop := by
  rintro ⟨A, B, -, -, hequiv, hB, hB0, hev⟩
  have hfix : ∀ x, markedGenerator (mirrorMarking h) x • UpperHalfPlane.I = UpperHalfPlane.I := by
    intro x
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, markedGenerator_mirror (hx x)]
    simp
    rw [div_eq_iff (fun e => by simpa using congrArg Complex.re e)]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hc' : mirrorMarking h (PresentedGroup.of none) • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [mirrorMarking, MonoidHom.comp_apply, hc, map_one, one_smul]
  have horb := markedOrbit_eq_of_generators_fix hc' hfix
  let φ : ℂ → ℂ := fun s => (3 - 4 * Complex.I) * s / (4 * s + (3 + 4 * Complex.I))
  let τ : ℂ → ℂ := fun s => (4 * s + (3 + 4 * Complex.I)) / (3 - 4 * Complex.I)
  obtain ⟨hm, hp⟩ := three_sub_four_I_ne_zero
  have hφc : ContinuousAt φ 0 := ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hp)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hden : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 4 * s + (3 + 4 * Complex.I) ≠ 0 :=
    nhdsWithin_le_nhds ((Continuous.tendsto (by fun_prop) 0).eventually_ne (by simpa using hp))
  have hne : ∀ᶠ s in 𝓝[≠] (0 : ℂ), φ s ≠ 0 := by
    filter_upwards [hden, self_mem_nhdsWithin] with s hs hs0
    exact div_ne_zero (mul_ne_zero hm hs0) hs
  have hφ : Tendsto φ (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa [hφ0] using hφc.tendsto.mono_left nhdsWithin_le_nhds, hne⟩
  have him : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < (Complex.I + s).im :=
    nhdsWithin_le_nhds ((Continuous.tendsto (by fun_prop) (0 : ℂ)).eventually_const_lt (by simp))
  obtain ⟨x⟩ : Nonempty (Fin g × Fin 2) := ⟨(0, 0)⟩
  have key : ∀ᶠ s in 𝓝[≠] (0 : ℂ), B (φ s) * torus (τ s) = torus multiplier * B s := by
    filter_upwards [hev, hφ.eventually hev, him, hden, hne, self_mem_nhdsWithin] with s e₁ e₂ hz hd
      hn hs
    let z : ℍ := ⟨Complex.I + s, hz⟩
    have hzorb : (z : ℂ) ∉ markedOrbit (mirrorMarking h) := by
      rw [horb, Set.mem_singleton_iff]
      simpa [z] using hs
    have he : ((markedGenerator (mirrorMarking h) x • z : ℍ) : ℂ) = Complex.I + φ s := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply, markedGenerator_mirror (hx x)]
      simp only [z, φ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Algebra.algebraMap_self_apply, Complex.ofReal_div,
        Complex.ofReal_neg, Complex.ofReal_ofNat]
      have h5 : (5 : ℂ) ≠ 0 := by norm_num
      rw [show (3 / 5 * (Complex.I + s) + -(4 / 5) : ℂ) =
          ((3 - 4 * Complex.I) * s + Complex.I * (4 * s + (3 + 4 * Complex.I))) / 5 by
            linear_combination (-4 / 5 : ℂ) * Complex.I_sq,
        show (4 / 5 * (Complex.I + s) + 3 / 5 : ℂ) = (4 * s + (3 + 4 * Complex.I)) / 5 by ring,
        div_div_div_cancel_right₀ h5, add_div, mul_div_assoc Complex.I, div_self hd, mul_one]
      ring
    have hA := hequiv x z hzorb
    rw [he] at hA
    have hmul : φ s * τ s = s := by
      simp only [φ, τ]
      field_simp
    rw [e₂, hA, loopMatrix_torusLoop hn, e₁, loopMatrix_torusLoop hs, mul_assoc, ← torus_mul, hmul,
      mul_assoc]
  have hBc : ∀ {f : ℂ → ℂ}, Tendsto f (𝓝[≠] 0) (𝓝 0) → ∀ i j,
      Tendsto (fun s => B (f s) i j) (𝓝[≠] 0) (𝓝 (B 0 i j)) :=
    fun hf i j => ((hB i j).continuousAt.tendsto.comp hf)
  have hτ : torus (τ 0) = torus multiplier⁻¹ := by simp [τ, multiplier, inv_div]
  have hlim : B 0 * torus multiplier⁻¹ = torus multiplier * B 0 := by
    rw [← hτ]
    ext i j
    have hl : Tendsto (fun s => (B (φ s) * torus (τ s)) i j) (𝓝[≠] 0)
        (𝓝 ((B 0 * torus (τ 0)) i j)) := by
      simp only [Matrix.mul_apply]
      refine tendsto_finsetSum _ fun l _ => (hBc (hφ.mono_right nhdsWithin_le_nhds) i l).mul ?_
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      by_cases hlj : l = j
      · subst hlj
        have hτc : ContinuousAt τ 0 := by fun_prop
        have hτ0 : τ 0 ≠ 0 := by simp [τ, hm, hp]
        fin_cases l <;> simp [torus]
        · exact hτc.tendsto
        · exact hτc.tendsto
        · exact ((hτc.pow 2).inv₀ (pow_ne_zero 2 hτ0)).tendsto
      · simp [torus, Matrix.diagonal_apply_ne _ hlj]
    have hr : Tendsto (fun s => (torus multiplier * B s) i j) (𝓝[≠] 0)
        (𝓝 ((torus multiplier * B 0) i j)) := by
      simp only [Matrix.mul_apply]
      exact tendsto_finsetSum _ fun l _ => (hBc nhdsWithin_le_nhds l j).const_mul _
    exact tendsto_nhds_unique hl (hr.congr' (key.mono fun s e => (congrFun (congrFun e i) j).symm))
  have hu : IsUnit (B 0).det := by simp [hB0]
  refine trace_torus_ne ?_
  calc (torus multiplier).trace = (torus multiplier * B 0 * (B 0)⁻¹).trace := by
        rw [Matrix.mul_nonsing_inv_cancel_right _ _ hu]
    _ = (B 0 * torus multiplier⁻¹ * (B 0)⁻¹).trace := by rw [hlim]
    _ = (torus multiplier⁻¹).trace := by
        rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hu, one_mul]

/-- **Gluing tells a curve from its conjugate**: a marking, a representation in three dimensions
and a loop that glues on the curve and not on the conjugate curve. -/
theorem exists_isGluingOf_not_isGluingOf_mirror [NeZero g] :
    ∃ (h : SurfaceGroupExtension g →* SL(2, ℝ)) (ρ : Fin g × Fin 2 → Matrix (Fin 3) (Fin 3) ℂ)
      (w : List (RootFactor 3)),
      IsGluingOf h ρ w ∧ ¬ IsGluingOf (mirrorMarking h) ρ w := by
  obtain ⟨h, hx, hc⟩ := exists_rotationMarking g
  exact ⟨h, _, _, isGluingOf_rotation hx, not_isGluingOf_mirror_rotation hx hc⟩

end QuantisationTheory.ThetaGluing

end
