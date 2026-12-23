import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.Volume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.Acute
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.WhiteheadOctahedron.Data

/-!
# The volume of the octahedral manifold of the Whitehead link

The four tetrahedra satisfy the conditions of Poincaré's theorem, so the space glued from them
without vertices has hyperbolic volume eight times the Lobachevsky function at an eighth of a
turn.

## Main results

* `Canon.UpperHalfSpace3.WhiteheadOctahedron.isMatched_gluing`
* `Canon.UpperHalfSpace3.WhiteheadOctahedron.isGauge_gluing`
* `Canon.UpperHalfSpace3.WhiteheadOctahedron.hasHyperbolicVolume_glued`
-/

noncomputable section

open Matrix Real
open scoped MatrixGroups ComplexConjugate

namespace Canon.UpperHalfSpace3.WhiteheadOctahedron

open IdealTetrahedron Gaussian
open GaussianInt (toComplex)

theorem star_toComplex (x : GaussianInt) : (toComplex (star x) : ℂ) = conj (toComplex x) := by
  apply Complex.ext <;> simp

theorem mulVec_vertex (k a b : Fin 4) :
    (gluing.pairing k a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ gluing.vertex k b =
      fun r => toComplex ((pairingEntries k a *ᵥ vertexInt k b) r) := by
  funext r
  show ((pairingEntries k a).map toComplex *ᵥ fun r => toComplex (vertexInt k b r)) r = _
  simp [mulVec, dotProduct, Fin.sum_univ_two]

theorem normSq_unit {u : GaussianInt} (hu : u ∈ units) : Complex.normSq (toComplex u) = 1 := by
  fin_cases hu <;> simp [Complex.normSq_apply]

theorem nullForm_pairing (k a b : Fin 4) (h : b ≠ a) :
    nullForm ((gluing.pairing k a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ gluing.vertex k b) =
      nullForm (gluing.vertex (neighbour k a) (perm k a b)) := by
  obtain ⟨u, hu, huv⟩ := mulVec_vertexInt k a b h
  have hu' : toComplex u * conj (toComplex u) = 1 := by
    rw [Complex.mul_conj, normSq_unit hu, Complex.ofReal_one]
  rw [mulVec_vertex, huv]
  ext r s
  simp only [nullForm_apply, gluing, Pi.smul_apply, smul_eq_mul, map_mul]
  linear_combination
    (toComplex (vertexInt (neighbour k a) (perm k a b) r) *
      conj (toComplex (vertexInt (neighbour k a) (perm k a b) s))) * hu'

theorem isIndependent_vertex (k : Fin 4) : IsIndependent (gluing.vertex k) := by
  refine isIndependent_of_crossRatio ?_ ?_ ?_ ?_ ?_ <;> fin_cases k <;>
    simp [gluing, vertexInt, square, vecDet, crossRatio, Complex.ext_iff, Complex.div_im,
      Complex.normSq_apply]

/-- The faces of the four tetrahedra are matched. -/
theorem isMatched_gluing : gluing.IsMatched where
  independent := isIndependent_vertex
  nullForm_pairing := nullForm_pairing
  opposite k a := by
    have key : nullForm ((gluing.pairing k a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ gluing.vertex k a) =
        nullSum (gluing.vertex (gluing.neighbour k a)) fun c => (oppositeCoeff k a c : ℝ) := ?_
    · rw [key, coord_nullSum (isIndependent_vertex _)]
      exact Int.cast_lt_zero.2 (oppositeCoeff_neg k a)
    rw [mulVec_vertex]
    ext r s
    have h := congrArg toComplex (opposite_expansion k a r s)
    simp only [map_mul, map_sum, map_intCast, star_toComplex] at h
    simpa [nullForm_apply, nullSum_apply, gluing, mul_assoc] using h
  neighbour_neighbour k a := (pairing_back_int k a).1
  perm_neighbour k a := (pairing_back_int k a).2.1
  ne_self k a := (pairing_back_int k a).2.2.2

theorem abs_arg_of_re_eq_zero {z : ℂ} (hr : z.re = 0) (hi : z.im ≠ 0) : |z.arg| = π / 2 := by
  rcases lt_or_gt_of_ne hi with h | h
  · rw [Complex.arg_eq_neg_pi_div_two_iff.2 ⟨hr, h⟩, abs_neg, abs_of_pos (by positivity)]
  · rw [Complex.arg_eq_pi_div_two_iff.2 ⟨hr, h⟩, abs_of_pos (by positivity)]

theorem abs_arg_of_im_eq_re {z : ℂ} (hr : 0 < z.re) (hi : z.im = z.re ∨ z.im = -z.re) :
    |z.arg| = π / 4 := by
  have key : ∀ s : ℝ, z.im = s * z.re → (s = 1 ∨ s = -1) → z.arg = s * (π / 4) := by
    intro s hs h1
    have hz : z = ((√2 * z.re : ℝ) : ℂ) * (Complex.cos ((s * (π / 4) : ℝ) : ℂ) +
        Complex.sin ((s * (π / 4) : ℝ) : ℂ) * Complex.I) := by
      have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rcases h1 with rfl | rfl <;> apply Complex.ext <;>
        simp [cos_pi_div_four, sin_pi_div_four, hs] <;> linear_combination (-z.re / 2) * h2
    rw [hz, Complex.arg_mul_cos_add_sin_mul_I (by positivity)]
    rcases h1 with rfl | rfl <;> constructor <;> linarith [pi_pos]
  rcases hi with h | h
  · rw [key 1 (by simp [h]) (Or.inl rfl), one_mul, abs_of_pos (by positivity)]
  · rw [key (-1) (by simp [h]) (Or.inr rfl), neg_one_mul, abs_neg, abs_of_pos (by positivity)]

theorem angle_gluing (F : IdealGluing.Flag (Fin 4)) :
    gluing.angle F = (if isWide F then 2 else 1 : ℕ) * (π / 4) := by
  have hne : ∀ x y : Fin 4, x ≠ y →
      vecDet (gluing.vertex F.1 x) (gluing.vertex F.1 y) ≠ 0 :=
    fun x y h => vecDet_ne_zero (isIndependent_vertex F.1) h
  set d₂ := IdealGluing.direction (gluing.vertex F.1 (F.2 0)) (gluing.vertex F.1 (F.2 1))
    (gluing.vertex F.1 (F.2 2)) with hd₂
  set d₃ := IdealGluing.direction (gluing.vertex F.1 (F.2 0)) (gluing.vertex F.1 (F.2 1))
    (gluing.vertex F.1 (F.2 3)) with hd₃
  have h3 : d₃ ≠ 0 := mul_ne_zero (hne _ _ (F.2.injective.ne (by decide)))
    (by simpa using hne _ _ (F.2.injective.ne (show (1 : Fin 4) ≠ 3 by decide)))
  have hz : toComplex (directionProduct F) = d₂ * conj d₃ := by
    simp [directionProduct, hd₂, hd₃, IdealGluing.direction, vecDet, gluing]
  have harg : gluing.angle F = |(toComplex (directionProduct F)).arg| := by
    rw [IdealGluing.angle, IdealGluing.flagRatio, ← hd₂, ← hd₃, hz,
      show d₂ * conj d₃ = (Complex.normSq d₃ : ℂ) * (d₂ / d₃) by
        rw [Complex.normSq_eq_conj_mul_self]; field_simp,
      Complex.arg_real_mul _ (Complex.normSq_pos.2 h3)]
  have h := directionProduct_spec F
  rw [harg]
  cases hw : isWide F <;> simp only [hw, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;>
    obtain ⟨h₁, h₂⟩ := h
  · rw [abs_arg_of_im_eq_re (by rw [← GaussianInt.intCast_re]; exact_mod_cast h₁)
      (by rw [← GaussianInt.intCast_re, ← GaussianInt.intCast_im]; exact_mod_cast h₂)]
    simp
  · rw [abs_arg_of_re_eq_zero (by rw [← GaussianInt.intCast_re]; exact_mod_cast h₁)
      (by rw [← GaussianInt.intCast_im]; exact_mod_cast h₂)]
    push_cast
    ring

/-- The pairing isometries close up round every edge after one turn. -/
theorem isGauge_gluing : gluing.IsGauge gluing.pairingIsometry where
  smul_eq _ _ _ := rfl
  pairing_back k a := by
    show toIsometryEquiv (toSL _) = _
    rw [show gluing.neighbour k a = neighbour k a from rfl,
      show gluing.perm k a = perm k a from rfl, (pairing_back_int k a).2.2.1, map_inv, map_inv]
    rfl
  exists_cycle i k l hkl := by
    obtain ⟨c, hc, t, ht, hflag⟩ := cycles_cover i k l hkl
    obtain ⟨h₁, h₂, h₃⟩ := cycles_spec c hc
    refine ⟨c.1, c.2, t, ⟨h₁, ?_, fun s t hst ht => h₃ t ht s hst, ?_⟩, ht, hflag⟩
    · have := gluing.map_cycleElt pairingInt (toIsometryEquiv.comp toSL) c.1 c.2
      rw [h₂, map_one] at this
      exact this.symm
    · simp only [angle_gluing, ← Finset.sum_mul]
      rw [← Nat.cast_sum, cycles_weight c hc]
      push_cast
      ring
  connected i j := by
    have step : ∀ i : Fin 4, Relation.EqvGen
        (fun i j => ∃ a, gluing.neighbour i a = j ∧ gluing.pairingIsometry i a = 1) i (i + 1) := by
      intro i
      refine .rel _ _ ⟨2, ?_, ?_⟩
      · fin_cases i <;> decide
      · show toIsometryEquiv (toSL _) = 1
        rw [show pairingInt i 2 = 1 by fin_cases i <;> decide, map_one, map_one]
    have h0 : ∀ i : Fin 4, Relation.EqvGen
        (fun i j => ∃ a, gluing.neighbour i a = j ∧ gluing.pairingIsometry i a = 1) 0 i := by
      intro i
      fin_cases i
      exacts [.refl _, step 0, .trans _ _ _ (step 0) (step 1),
        .trans _ _ _ (.trans _ _ _ (step 0) (step 1)) (step 2)]
    exact .trans _ _ _ (.symm _ _ (h0 i)) (h0 j)

/-- Each of the four tetrahedra has measure `2 Λ(π/4)`. -/
theorem hyperbolicMeasure_cell_gluing (k : Fin 4) :
    hyperbolicMeasure (cell (gluing.vertex k)) = ENNReal.ofReal (2 * lobachevsky (π / 4)) := by
  set p : Fin 3 → ℂ := ![(1 + Complex.I) / 2, toComplex (square k), toComplex (square (k + 1))]
    with hp
  have he : Complex.exp (2 * ((π / 4 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [show 2 * ((π / 4 : ℝ) : ℂ) = (π : ℂ) / 2 by push_cast; ring, Complex.exp_mul_I]
    simp
  have h : hyperbolicMeasure (cell (finiteVertices p)) =
      ENNReal.ofReal (2 * lobachevsky (π / 4)) := by
    refine hyperbolicMeasure_cell ⟨by positivity, by linarith [pi_pos]⟩ ?_ ?_
    · fin_cases k <;> simp [hp, square, Complex.ext_iff]
    · rw [he]
      fin_cases k <;> simp [hp, square, Complex.ext_iff] <;> norm_num
  rw [← h]
  have hv := isIndependent_vertex k
  refine (hyperbolicMeasure_cell_smul_mulVec hv 1
    (c := ![1, (1 + Complex.I) / 2, 1, 1]) fun c => ?_).symm.trans ?_
  · fin_cases c <;> simp [Complex.ext_iff]
  · congr 2
    funext c r
    fin_cases c <;> fin_cases r <;>
      simp [gluing, vertexInt, finiteVertices, hp, Complex.ext_iff]
    all_goals norm_num

/-- The tetrahedra without vertices, glued along their faces, have hyperbolic volume `8 Λ(π/4)`. -/
theorem hasHyperbolicVolume_glued :
    HasHyperbolicVolume (Quot gluing.Glue) (8 * lobachevsky (π / 4)) := by
  have h0 : 0 ≤ 2 * lobachevsky (π / 4) :=
    mul_nonneg zero_le_two (lobachevsky_pos (by positivity) (by linarith [pi_pos])).le
  have h := IdealGluing.hasHyperbolicVolume isMatched_gluing isGauge_gluing
    (fun _ => h0) hyperbolicMeasure_cell_gluing
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h
  convert h using 1
  push_cast
  ring

end Canon.UpperHalfSpace3.WhiteheadOctahedron
