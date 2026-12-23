import Canon.Lemmas.SU2Rep.HomSpace

/-!
# Characters of representations in `SU(2)`, density of irreducibles, central extensions

* Two representations of a group in `SU(2)` with the same character are conjugate
  (`exists_conj_eq_of_forall_re_eq`).  Hence the map sending the class of a representation to
  its character is a closed embedding of the quotient of the space of representations by
  conjugation into a product of real lines (`exists_isClosedEmbedding_character`): the quotient
  topology is the coarsest one for which all trace functions are continuous.
* Pairs of non-commuting elements are dense in `SU(2) × SU(2)` (`dense_setOf_not_commute`), so
  the representations of the free group on two generators with non-abelian image are dense
  (`dense_setOf_not_commute_freeGroup_two`).  The same holds for the fundamental group of a
  closed orientable surface of genus at least two (`dense_setOf_not_commute_surfaceGroup`): a
  representation by diagonal matrices is moved by a phase on `a 0`, `a 1` and a rotation of the
  second handle.
* A representation with abelian image is conjugate to a diagonal one
  (`exists_conj_diagonal_of_commute`).
* A representation of `Γ` with non-abelian image has exactly two extensions to `Γ × ℤ`
  (`exists_extensions_prod_int`).
-/

open Matrix Topology

namespace SU2Rep

variable {Γ : Type*} [Group Γ]

/-! ### The character determines the class -/

/-- The upper left entry of the product of an element of `SU(2)` with a diagonal one. -/
theorem mul_su2Diag_apply_zero_zero (X : specialUnitaryGroup (Fin 2) ℂ) (μ : ℂ)
    (hμ : Complex.normSq μ = 1) : (X * su2Diag μ hμ).1 0 0 = X.1 0 0 * μ := by
  show (X.1 * (su2Diag μ hμ).1) 0 0 = _
  simp [su2Diag, su2Mk, Matrix.mul_apply, Fin.sum_univ_two]

/-- The upper eigenvalue of an element of `SU(2)` other than `1` and `-1` is not real. -/
theorem upperEigenvalue_im_pos {A : specialUnitaryGroup (Fin 2) ℂ} (h : (A.1 0 0).re ^ 2 < 1) :
    0 < (upperEigenvalue A).im :=
  Real.sqrt_pos.2 (by linarith)

/-- An element of `SU(2)` commuting with a diagonal element with non-real entries is
diagonal. -/
theorem apply_zero_one_eq_zero_of_commute_su2Diag {X : specialUnitaryGroup (Fin 2) ℂ} {μ : ℂ}
    {hμ : Complex.normSq μ = 1} (hne : μ.im ≠ 0) (h : X * su2Diag μ hμ = su2Diag μ hμ * X) :
    X.1 0 1 = 0 := by
  have h1 := congrArg (fun M : specialUnitaryGroup (Fin 2) ℂ => M.1 0 1) h
  have h2 : (X * su2Diag μ hμ).1 0 1 = X.1 0 1 * starRingEnd ℂ μ := by
    show (X.1 * (su2Diag μ hμ).1) 0 1 = _
    simp [su2Diag, su2Mk, Matrix.mul_apply, Fin.sum_univ_two]
  have h3 : (su2Diag μ hμ * X).1 0 1 = μ * X.1 0 1 := by
    show ((su2Diag μ hμ).1 * X.1) 0 1 = _
    simp [su2Diag, su2Mk, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [h2, h3] at h1
  have h4 : X.1 0 1 * (starRingEnd ℂ μ - μ) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact h5
  · exfalso
    have h6 := congrArg Complex.im h5
    simp at h6
    apply hne
    linarith

/-- Two elements `X`, `Y` of `SU(2)` commuting with an element `D` other than `1` and `-1` are
equal as soon as `X`, `Y` have the same trace and `XD`, `YD` have the same trace (stated for
half traces). -/
theorem su2_eq_of_re_eq_of_commute {D X Y : specialUnitaryGroup (Fin 2) ℂ}
    (hD : (D.1 0 0).re ^ 2 < 1) (hX : X * D = D * X) (hY : Y * D = D * Y)
    (h1 : (X.1 0 0).re = (Y.1 0 0).re) (h2 : ((X * D).1 0 0).re = ((Y * D).1 0 0).re) :
    X = Y := by
  obtain ⟨g, hg⟩ := exists_conj_eq_su2Diag D
  have hμ := upperEigenvalue_im_pos hD
  set μ := upperEigenvalue D with hμdef
  have key : ∀ Z : specialUnitaryGroup (Fin 2) ℂ, Z * D = D * Z →
      (g * Z * g⁻¹).1 0 1 = 0 ∧ ((g * Z * g⁻¹).1 0 0).re = (Z.1 0 0).re ∧
        ((g * Z * g⁻¹).1 0 0 * μ).re = ((Z * D).1 0 0).re := by
    intro Z hZ
    refine ⟨apply_zero_one_eq_zero_of_commute_su2Diag (hμ := normSq_upperEigenvalue D) hμ.ne' ?_,
      re_apply_zero_zero_conj g Z, ?_⟩
    · rw [← hg]
      calc g * Z * g⁻¹ * (g * D * g⁻¹) = g * (Z * D) * g⁻¹ := by group
        _ = g * (D * Z) * g⁻¹ := by rw [hZ]
        _ = g * D * g⁻¹ * (g * Z * g⁻¹) := by group
    · rw [← mul_su2Diag_apply_zero_zero _ μ (normSq_upperEigenvalue D), ← hg]
      have : g * Z * g⁻¹ * (g * D * g⁻¹) = g * (Z * D) * g⁻¹ := by group
      rw [this, re_apply_zero_zero_conj]
  obtain ⟨x1, x2, x3⟩ := key X hX
  obtain ⟨y1, y2, y3⟩ := key Y hY
  have e : g * X * g⁻¹ = g * Y * g⁻¹ := by
    apply su2_ext
    · rw [Complex.mul_re] at x3 y3
      apply Complex.ext
      · rw [x2, y2, h1]
      · have h3 : (((g * X * g⁻¹).1 0 0).im - ((g * Y * g⁻¹).1 0 0).im) * μ.im = 0 := by
          rw [x2, h1, h2] at x3
          rw [y2] at y3
          linarith
        rcases mul_eq_zero.1 h3 with h4 | h4
        · linarith
        · exact absurd h4 hμ.ne'
    · rw [x1, y1]
  exact mul_left_cancel (mul_right_cancel e)

/-- Two elements `X`, `Y` of `SU(2)` are equal as soon as `X`, `XA`, `XB`, `XAB` have the same
traces as `Y`, `YA`, `YB`, `YAB`, for two elements `A`, `B` which do not commute (stated for
half traces): the matrices `1`, `A`, `B`, `AB` span the quaternions. -/
theorem su2_eq_of_re_eq_of_not_commute {A B X Y : specialUnitaryGroup (Fin 2) ℂ}
    (h : A * B ≠ B * A) (h1 : (X.1 0 0).re = (Y.1 0 0).re)
    (hA : ((X * A).1 0 0).re = ((Y * A).1 0 0).re)
    (hB : ((X * B).1 0 0).re = ((Y * B).1 0 0).re)
    (hAB : ((X * (A * B)).1 0 0).re = ((Y * (A * B)).1 0 0).re) : X = Y := by
  obtain ⟨g, u, v, huv, hv, hgA, hgB⟩ := exists_conj_normalForm h
  have hμ := upperEigenvalue_im_pos (re_lt_of_not_commute h).1
  set μ := upperEigenvalue A with hμdef
  have key : ∀ Z : specialUnitaryGroup (Fin 2) ℂ,
      ((g * Z * g⁻¹).1 0 0).re = (Z.1 0 0).re ∧
      ((g * Z * g⁻¹).1 0 0 * μ).re = ((Z * A).1 0 0).re ∧
      ((g * Z * g⁻¹).1 0 0 * u - (g * Z * g⁻¹).1 0 1 * v).re = ((Z * B).1 0 0).re ∧
      ((g * Z * g⁻¹).1 0 0 * (μ * u) - (g * Z * g⁻¹).1 0 1 * (starRingEnd ℂ μ * v)).re =
        ((Z * (A * B)).1 0 0).re := by
    intro Z
    refine ⟨re_apply_zero_zero_conj g Z, ?_, ?_, ?_⟩
    · rw [← mul_su2Diag_apply_zero_zero _ μ (normSq_upperEigenvalue A), ← hgA]
      have : g * Z * g⁻¹ * (g * A * g⁻¹) = g * (Z * A) * g⁻¹ := by group
      rw [this, re_apply_zero_zero_conj]
    · have e1 : (g * Z * g⁻¹ * su2Mk u v huv).1 0 0 =
          (g * Z * g⁻¹).1 0 0 * u - (g * Z * g⁻¹).1 0 1 * v := by
        show ((g * Z * g⁻¹).1 * (su2Mk u v huv).1) 0 0 = _
        simp [su2Mk, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      rw [← e1, ← hgB]
      have : g * Z * g⁻¹ * (g * B * g⁻¹) = g * (Z * B) * g⁻¹ := by group
      rw [this, re_apply_zero_zero_conj]
    · have e1 : (g * Z * g⁻¹ * (su2Diag μ (normSq_upperEigenvalue A) * su2Mk u v huv)).1 0 0 =
          (g * Z * g⁻¹).1 0 0 * (μ * u) - (g * Z * g⁻¹).1 0 1 * (starRingEnd ℂ μ * v) := by
        show ((g * Z * g⁻¹).1 * ((su2Diag μ (normSq_upperEigenvalue A)).1 * (su2Mk u v huv).1))
          0 0 = _
        simp [su2Diag, su2Mk, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      rw [← e1, ← hgA, ← hgB]
      have : g * Z * g⁻¹ * (g * A * g⁻¹ * (g * B * g⁻¹)) = g * (Z * (A * B)) * g⁻¹ := by group
      rw [this, re_apply_zero_zero_conj]
  obtain ⟨x1, x2, x3, x4⟩ := key X
  obtain ⟨y1, y2, y3, y4⟩ := key Y
  rw [h1] at x1
  rw [hA] at x2
  rw [hB] at x3
  rw [hAB] at x4
  have e : g * X * g⁻¹ = g * Y * g⁻¹ := by
    set x := (g * X * g⁻¹).1 0 0
    set y := (g * X * g⁻¹).1 0 1
    set x' := (g * Y * g⁻¹).1 0 0
    set y' := (g * Y * g⁻¹).1 0 1
    have hx : x = x' := by
      apply Complex.ext
      · rw [x1, y1]
      · rw [Complex.mul_re] at x2 y2
        have h3 : (x.im - x'.im) * μ.im = 0 := by
          have : x.re = x'.re := by rw [x1, y1]
          rw [this] at x2
          linarith
        rcases mul_eq_zero.1 h3 with h4 | h4
        · linarith
        · exact absurd h4 hμ.ne'
    have hre : y.re = y'.re := by
      rw [hx] at x3
      have h3 : (y.re - y'.re) * v = 0 := by
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero] at x3 y3
        linarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · linarith
      · exact absurd h4 hv.ne'
    have him : y.im = y'.im := by
      rw [hx] at x4
      have h3 : (y.im - y'.im) * (μ.im * v) = 0 := by
        simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, Complex.conj_re, Complex.conj_im] at x4 y4
        rw [hre] at x4
        nlinarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · linarith
      · exact absurd h4 (mul_pos hμ hv).ne'
    exact su2_ext hx (Complex.ext hre him)
  exact mul_left_cancel (mul_right_cancel e)

/-- **The character determines the class.**  Two representations of a group in `SU(2)` whose
values have the same traces (stated for half traces) are conjugate by an element of `SU(2)`. -/
theorem exists_conj_eq_of_forall_re_eq (ρ σ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (h : ∀ γ : Γ, ((ρ γ).1 0 0).re = ((σ γ).1 0 0).re) :
    ∃ g : specialUnitaryGroup (Fin 2) ℂ, ∀ γ : Γ, g * ρ γ * g⁻¹ = σ γ := by
  have hmul : ∀ γ δ : Γ, ((ρ γ * ρ δ).1 0 0).re = ((σ γ * σ δ).1 0 0).re := fun γ δ => by
    rw [← map_mul, ← map_mul]
    exact h _
  have hcomm : ∀ γ δ : Γ, ρ γ * ρ δ = ρ δ * ρ γ ↔ σ γ * σ δ = σ δ * σ γ := fun γ δ => by
    rw [commute_iff_re_eq, commute_iff_re_eq, h γ, h δ, hmul γ δ]
  by_cases hirr : ∃ γ δ : Γ, ρ γ * ρ δ ≠ ρ δ * ρ γ
  · obtain ⟨γ₀, δ₀, hne⟩ := hirr
    obtain ⟨g, hgA, hgB⟩ := exists_conj_pair_of_re_eq hne (h γ₀) (h δ₀) (hmul γ₀ δ₀)
    have hne' : σ γ₀ * σ δ₀ ≠ σ δ₀ * σ γ₀ := fun hc => hne ((hcomm γ₀ δ₀).2 hc)
    refine ⟨g, fun η => su2_eq_of_re_eq_of_not_commute hne' ?_ ?_ ?_ ?_⟩
    · rw [re_apply_zero_zero_conj]
      exact h η
    · have e : g * ρ η * g⁻¹ * σ γ₀ = g * (ρ η * ρ γ₀) * g⁻¹ := by
        rw [← hgA]
        group
      rw [e, re_apply_zero_zero_conj]
      exact hmul η γ₀
    · have e : g * ρ η * g⁻¹ * σ δ₀ = g * (ρ η * ρ δ₀) * g⁻¹ := by
        rw [← hgB]
        group
      rw [e, re_apply_zero_zero_conj]
      exact hmul η δ₀
    · have e : g * ρ η * g⁻¹ * (σ γ₀ * σ δ₀) = g * ρ (η * (γ₀ * δ₀)) * g⁻¹ := by
        rw [← hgA, ← hgB, map_mul, map_mul]
        group
      have e' : σ η * (σ γ₀ * σ δ₀) = σ (η * (γ₀ * δ₀)) := by
        rw [map_mul, map_mul]
      rw [e, e', re_apply_zero_zero_conj]
      exact h _
  · have hall : ∀ γ δ : Γ, ρ γ * ρ δ = ρ δ * ρ γ := fun γ δ => by
      by_contra hc
      exact hirr ⟨γ, δ, hc⟩
    by_cases hc : ∃ γ₀ : Γ, ((ρ γ₀).1 0 0).re ^ 2 < 1
    · obtain ⟨γ₀, hγ₀⟩ := hc
      obtain ⟨g, hg⟩ := isConj_iff.1 ((isConj_iff_re_eq _ _).2 (h γ₀))
      refine ⟨g, fun η => su2_eq_of_re_eq_of_commute (D := σ γ₀) ?_ ?_ ?_ ?_ ?_⟩
      · rw [← h γ₀]
        exact hγ₀
      · rw [← hg]
        calc g * ρ η * g⁻¹ * (g * ρ γ₀ * g⁻¹) = g * (ρ η * ρ γ₀) * g⁻¹ := by group
          _ = g * (ρ γ₀ * ρ η) * g⁻¹ := by rw [hall η γ₀]
          _ = g * ρ γ₀ * g⁻¹ * (g * ρ η * g⁻¹) := by group
      · exact (hcomm η γ₀).1 (hall η γ₀)
      · rw [re_apply_zero_zero_conj]
        exact h η
      · have e : g * ρ η * g⁻¹ * σ γ₀ = g * (ρ η * ρ γ₀) * g⁻¹ := by
          rw [← hg]
          group
        rw [e, re_apply_zero_zero_conj]
        exact hmul η γ₀
    · refine ⟨1, fun η => ?_⟩
      have hcen : ∀ B : specialUnitaryGroup (Fin 2) ℂ, ρ η * B = B * ρ η := fun B => by
        by_contra hne
        exact hc ⟨η, (re_lt_of_not_commute hne).1⟩
      obtain ⟨k, hk⟩ := isConj_iff.1 ((isConj_iff_re_eq _ _).2 (h η))
      rw [one_mul, inv_one, mul_one, ← hk, ← hcen k, mul_inv_cancel_right]

/-- The character map: the class of a representation `ρ` goes to the function `γ ↦ tr ρ(γ)`.
It is well defined on the quotient of the representations by conjugation, and it is a closed
embedding into the product of copies of the real line indexed by the group: characters
separate classes, and the quotient topology is the coarsest one for which all trace functions
are continuous. -/
theorem exists_isClosedEmbedding_character
    [TopologicalSpace (Γ →* specialUnitaryGroup (Fin 2) ℂ)]
    (h : IsInducing fun (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Γ) => ρ γ)
    (s : Setoid (Γ →* specialUnitaryGroup (Fin 2) ℂ))
    (hs : ∀ ρ σ, s.r ρ σ ↔
      ∃ g : specialUnitaryGroup (Fin 2) ℂ, (MulAut.conj g).toMonoidHom.comp ρ = σ) :
    ∃ χ : Quotient s → Γ → ℝ, IsClosedEmbedding χ ∧
      ∀ (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Γ),
        χ (Quotient.mk s ρ) γ = (Matrix.trace (ρ γ).1).re := by
  have hw : ∀ ρ σ : Γ →* specialUnitaryGroup (Fin 2) ℂ, s.r ρ σ →
      (fun γ : Γ => (Matrix.trace (ρ γ).1).re) = fun γ : Γ => (Matrix.trace (σ γ).1).re := by
    intro ρ σ hρσ
    obtain ⟨g, rfl⟩ := (hs ρ σ).1 hρσ
    funext γ
    exact congrArg Complex.re (trace_conj g (ρ γ)).symm
  refine ⟨Quotient.lift (fun (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Γ) =>
    (Matrix.trace (ρ γ).1).re) hw, ?_, fun ρ γ => rfl⟩
  have := compactSpace_quotient h s
  refine Continuous.isClosedEmbedding ?_ ?_
  · refine Continuous.quotient_lift (continuous_pi fun γ => ?_) hw
    have h1 : Continuous fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => (ρ γ).1 :=
      continuous_subtype_val.comp (continuous_eval h γ)
    exact Complex.continuous_re.comp (h1.matrix_trace)
  · intro x y hxy
    obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨σ, rfl⟩ := Quotient.mk_surjective y
    have h1 : ∀ γ : Γ, ((ρ γ).1 0 0).re = ((σ γ).1 0 0).re := fun γ => by
      have := congrFun hxy γ
      simp only [Quotient.lift_mk, re_trace_su2] at this
      linarith
    obtain ⟨g, hg⟩ := exists_conj_eq_of_forall_re_eq ρ σ h1
    exact Quotient.sound ((hs ρ σ).2 ⟨g, MonoidHom.ext hg⟩)



/-! ### Density of non-commuting pairs -/

/-- The rotation of `ℂ²` with first row `((1 - t²)/(1 + t²), 2t/(1 + t²))`, an element of
`SU(2)` with real entries depending continuously on the real number `t`, equal to `1` at
`t = 0`. -/
noncomputable def su2Rot (t : ℝ) : specialUnitaryGroup (Fin 2) ℂ :=
  su2Mk (((1 - t ^ 2) / (1 + t ^ 2) : ℝ) : ℂ) ((2 * t / (1 + t ^ 2) : ℝ) : ℂ) (by
    have h : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    rw [Complex.normSq_ofReal, Complex.normSq_ofReal, ← Complex.ofReal_add]
    norm_cast
    field_simp
    ring)

/-- The diagonal element of `SU(2)` with upper left entry
`(1 - t²)/(1 + t²) + i 2t/(1 + t²)`, depending continuously on the real number `t`, equal to
`1` at `t = 0`. -/
noncomputable def su2Phase (t : ℝ) : specialUnitaryGroup (Fin 2) ℂ :=
  su2Diag ⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)⟩ (by
    have h : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    rw [Complex.normSq_mk]
    field_simp
    ring)

/-- The rotation of parameter `0` is the identity. -/
theorem su2Rot_zero : su2Rot 0 = 1 := by
  apply su2_ext <;> simp [su2Rot, su2Mk]

/-- The diagonal element of parameter `0` is the identity. -/
theorem su2Phase_zero : su2Phase 0 = 1 := by
  apply su2_ext
  · show (⟨(1 - (0:ℝ) ^ 2) / (1 + 0 ^ 2), 2 * 0 / (1 + 0 ^ 2)⟩ : ℂ) = 1
    apply Complex.ext <;> simp
  · simp [su2Phase, su2Diag, su2Mk]

/-- An element of `SU(2)` depends continuously on a parameter when its first row does. -/
theorem continuous_su2Mk {T : Type*} [TopologicalSpace T] {a b : T → ℂ} (ha : Continuous a)
    (hb : Continuous b) (h : ∀ t, (Complex.normSq (a t) : ℂ) + Complex.normSq (b t) = 1) :
    Continuous fun t => su2Mk (a t) (b t) (h t) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact (Complex.continuous_conj.comp hb).neg
  · exact Complex.continuous_conj.comp ha

/-- The rotation depends continuously on its parameter. -/
theorem continuous_su2Rot : Continuous su2Rot := by
  have h : ∀ t : ℝ, (1 + t ^ 2 : ℝ) ≠ 0 := fun t => by positivity
  refine continuous_su2Mk ?_ ?_ _
  · exact Complex.continuous_ofReal.comp (Continuous.div (by fun_prop) (by fun_prop) h)
  · exact Complex.continuous_ofReal.comp (Continuous.div (by fun_prop) (by fun_prop) h)

/-- The diagonal element depends continuously on its parameter. -/
theorem continuous_su2Phase : Continuous su2Phase := by
  have h : ∀ t : ℝ, (1 + t ^ 2 : ℝ) ≠ 0 := fun t => by positivity
  unfold su2Phase su2Diag
  refine continuous_su2Mk ?_ continuous_const _
  have h1 : Continuous fun t : ℝ => (1 - t ^ 2) / (1 + t ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) h
  have h2 : Continuous fun t : ℝ => 2 * t / (1 + t ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) h
  exact Complex.equivRealProdCLM.symm.continuous.comp (h1.prodMk h2)

/-- An element of `SU(2)` other than `1` and `-1` fails to commute with the rotation or with
the diagonal element of every non-zero parameter. -/
theorem not_commute_su2Rot_or_su2Phase {X : specialUnitaryGroup (Fin 2) ℂ}
    (hX : (X.1 0 0).re ^ 2 < 1) {t : ℝ} (ht : t ≠ 0) :
    X * su2Rot t ≠ su2Rot t * X ∨ X * su2Phase t ≠ su2Phase t * X := by
  by_contra hc
  push Not at hc
  obtain ⟨hR, hP⟩ := hc
  have h1 : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  have hs : 2 * t / (1 + t ^ 2) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero ht) h1
  have hy : X.1 0 1 = 0 := apply_zero_one_eq_zero_of_commute_su2Diag (μ := ⟨_, _⟩) hs hP
  obtain ⟨x11, x10, hn⟩ := (mem_specialUnitaryGroup_fin_two_iff X.1).1 X.2
  have h2 := congrArg (fun M : specialUnitaryGroup (Fin 2) ℂ => M.1 0 1) hR
  have h3 : (X * su2Rot t).1 0 1 = X.1 0 0 * ((2 * t / (1 + t ^ 2) : ℝ) : ℂ) +
      X.1 0 1 * (((1 - t ^ 2) / (1 + t ^ 2) : ℝ) : ℂ) := by
    show (X.1 * (su2Rot t).1) 0 1 = _
    simp [su2Rot, su2Mk, Matrix.mul_apply, Fin.sum_univ_two]
  have h4 : (su2Rot t * X).1 0 1 = (((1 - t ^ 2) / (1 + t ^ 2) : ℝ) : ℂ) * X.1 0 1 +
      ((2 * t / (1 + t ^ 2) : ℝ) : ℂ) * starRingEnd ℂ (X.1 0 0) := by
    show ((su2Rot t).1 * X.1) 0 1 = _
    simp [su2Rot, su2Mk, Matrix.mul_apply, Fin.sum_univ_two, x11]
  simp only [h3, h4, hy, zero_mul, mul_zero, add_zero, zero_add] at h2
  have h5 := congrArg Complex.im h2
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.conj_im, mul_neg] at h5
  have him : (X.1 0 0).im = 0 := by
    have : (X.1 0 0).im * (2 * t / (1 + t ^ 2)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h6 | h6
    · exact h6
    · exact absurd h6 hs
  have hn' : Complex.normSq (X.1 0 0) + Complex.normSq (X.1 0 1) = 1 := by exact_mod_cast hn
  rw [hy, Complex.normSq_zero, add_zero, Complex.normSq_apply, him] at hn'
  nlinarith

/-- Pairs of elements of `SU(2)` which do not commute are dense among all pairs. -/
theorem dense_setOf_not_commute :
    Dense {p : specialUnitaryGroup (Fin 2) ℂ × specialUnitaryGroup (Fin 2) ℂ |
      p.1 * p.2 ≠ p.2 * p.1} := by
  rintro ⟨A, B⟩
  -- a curve through `(A, B)` which meets the set for parameters arbitrarily near `0`
  have key : ∀ φ : ℝ → specialUnitaryGroup (Fin 2) ℂ × specialUnitaryGroup (Fin 2) ℂ,
      Continuous φ → φ 0 = (A, B) →
      (∃ᶠ t in 𝓝[≠] (0 : ℝ), (φ t).1 * (φ t).2 ≠ (φ t).2 * (φ t).1) →
      (A, B) ∈ closure {p : specialUnitaryGroup (Fin 2) ℂ × specialUnitaryGroup (Fin 2) ℂ |
        p.1 * p.2 ≠ p.2 * p.1} := by
    intro φ hφ h0 hfr
    rw [mem_closure_iff_frequently, ← h0]
    exact (hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).frequently hfr
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := eventually_mem_nhdsWithin
  have hcen : ∀ X : specialUnitaryGroup (Fin 2) ℂ, ¬ (X.1 0 0).re ^ 2 < 1 →
      ∀ Y : specialUnitaryGroup (Fin 2) ℂ, X * Y = Y * X := by
    intro X hX Y
    by_contra hc
    exact hX (re_lt_of_not_commute hc).1
  -- perturbing the second element by `g t`, for `g` one of the two families
  have second : ∀ g : ℝ → specialUnitaryGroup (Fin 2) ℂ, Continuous g → g 0 = 1 →
      (∃ᶠ t in 𝓝[≠] (0 : ℝ), A * (B * g t) ≠ B * g t * A) →
      (A, B) ∈ closure {p : specialUnitaryGroup (Fin 2) ℂ × specialUnitaryGroup (Fin 2) ℂ |
        p.1 * p.2 ≠ p.2 * p.1} := fun g hg h0 hfr =>
    key (fun t => (A, B * g t)) (continuous_const.prodMk (continuous_const.mul hg))
      (by simp [h0]) hfr
  have first : ∀ g : ℝ → specialUnitaryGroup (Fin 2) ℂ, Continuous g → g 0 = 1 →
      (∃ᶠ t in 𝓝[≠] (0 : ℝ), A * g t * B ≠ B * (A * g t)) →
      (A, B) ∈ closure {p : specialUnitaryGroup (Fin 2) ℂ × specialUnitaryGroup (Fin 2) ℂ |
        p.1 * p.2 ≠ p.2 * p.1} := fun g hg h0 hfr =>
    key (fun t => (A * g t, B)) ((continuous_const.mul hg).prodMk continuous_const)
      (by simp [h0]) hfr
  by_cases hAB : A * B = B * A
  swap
  · exact subset_closure hAB
  by_cases hA : (A.1 0 0).re ^ 2 < 1
  · -- `A` is not central: perturb `B`
    have h1 : ∃ᶠ t in 𝓝[≠] (0 : ℝ),
        A * su2Rot t ≠ su2Rot t * A ∨ A * su2Phase t ≠ su2Phase t * A :=
      (hne.mono fun t ht => not_commute_su2Rot_or_su2Phase hA ht).frequently
    have tr : ∀ g : specialUnitaryGroup (Fin 2) ℂ, A * g ≠ g * A → A * (B * g) ≠ B * g * A := by
      intro g hg hc
      apply hg
      have : B * (A * g) = B * (g * A) := by
        rw [← mul_assoc, ← hAB, mul_assoc, hc, mul_assoc]
      exact mul_left_cancel this
    rcases Filter.frequently_or_distrib.1 h1 with h2 | h2
    · exact second su2Rot continuous_su2Rot su2Rot_zero (h2.mono fun t ht => tr _ ht)
    · exact second su2Phase continuous_su2Phase su2Phase_zero (h2.mono fun t ht => tr _ ht)
  · have hAc := hcen A hA
    by_cases hB : (B.1 0 0).re ^ 2 < 1
    · -- `A` is central and `B` is not: perturb `A`
      have h1 : ∃ᶠ t in 𝓝[≠] (0 : ℝ),
          B * su2Rot t ≠ su2Rot t * B ∨ B * su2Phase t ≠ su2Phase t * B :=
        (hne.mono fun t ht => not_commute_su2Rot_or_su2Phase hB ht).frequently
      have tr : ∀ g : specialUnitaryGroup (Fin 2) ℂ, B * g ≠ g * B →
          A * g * B ≠ B * (A * g) := by
        intro g hg hc
        apply hg
        have : A * (g * B) = A * (B * g) := by
          rw [← mul_assoc, hc, ← mul_assoc, ← hAc B, mul_assoc]
        exact (mul_left_cancel this).symm
      rcases Filter.frequently_or_distrib.1 h1 with h2 | h2
      · exact first su2Rot continuous_su2Rot su2Rot_zero (h2.mono fun t ht => tr _ ht)
      · exact first su2Phase continuous_su2Phase su2Phase_zero (h2.mono fun t ht => tr _ ht)
    · -- both are central: perturb both
      have hBc := hcen B hB
      refine key (fun t => (A * su2Phase t, B * su2Rot t))
        ((continuous_const.mul continuous_su2Phase).prodMk
          (continuous_const.mul continuous_su2Rot))
        (by simp [su2Phase_zero, su2Rot_zero]) ?_
      refine (hne.mono fun t ht => ?_).frequently
      intro hc
      have h1 : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
      have hs : 2 * t / (1 + t ^ 2) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero ht) h1
      have h2 : su2Rot t * su2Phase t = su2Phase t * su2Rot t := by
        have e1 : A * su2Phase t * (B * su2Rot t) = A * B * (su2Phase t * su2Rot t) := by
          rw [mul_assoc, ← mul_assoc (su2Phase t), ← hBc (su2Phase t)]
          group
        have e2 : B * su2Rot t * (A * su2Phase t) = A * B * (su2Rot t * su2Phase t) := by
          rw [mul_assoc, ← mul_assoc (su2Rot t), ← hAc (su2Rot t), hAB]
          group
        simp only at hc
        rw [e1, e2] at hc
        exact (mul_left_cancel hc).symm
      have h3 : (su2Rot t).1 0 1 = 0 :=
        apply_zero_one_eq_zero_of_commute_su2Diag (μ := ⟨_, _⟩) hs h2
      have h4 : (su2Rot t).1 0 1 = ((2 * t / (1 + t ^ 2) : ℝ) : ℂ) := by
        simp [su2Rot, su2Mk]
      rw [h4] at h3
      exact hs (by exact_mod_cast h3)



/-- Under pointwise convergence, the representations of the free group on two generators whose
values on the generators do not commute are dense. -/
theorem dense_setOf_not_commute_freeGroup_two
    [TopologicalSpace (FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ)]
    (h : IsInducing fun (ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ)
      (γ : FreeGroup (Fin 2)) => ρ γ) :
    Dense {ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ |
      ρ (FreeGroup.of 0) * ρ (FreeGroup.of 1) ≠ ρ (FreeGroup.of 1) * ρ (FreeGroup.of 0)} := by
  have := compactSpace_hom h
  obtain ⟨e, he⟩ : ∃ e : (FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ) ≃
      specialUnitaryGroup (Fin 2) ℂ × specialUnitaryGroup (Fin 2) ℂ,
      (e : _ → _) = fun ρ => (ρ (FreeGroup.of 0), ρ (FreeGroup.of 1)) :=
    ⟨{ toFun := fun ρ => (ρ (FreeGroup.of 0), ρ (FreeGroup.of 1))
       invFun := fun p => FreeGroup.lift ![p.1, p.2]
       left_inv := fun ρ => by
         ext i
         fin_cases i <;> simp
       right_inv := fun p => by simp }, rfl⟩
  have hcont : Continuous e := by
    rw [he]
    exact (continuous_eval h _).prodMk (continuous_eval h _)
  have hopen : IsOpenMap e := hcont.homeoOfEquivCompactToT2.isOpenMap
  rw [he] at hopen
  exact (dense_setOf_not_commute.preimage hopen).mono fun ρ hρ => hρ

/-! ### Representations with abelian image, and extensions to a product with `ℤ` -/

/-- A representation in `SU(2)` all of whose values commute is conjugate to a representation by
diagonal matrices. -/
theorem exists_conj_diagonal_of_commute (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (h : ∀ γ δ : Γ, ρ γ * ρ δ = ρ δ * ρ γ) :
    ∃ g : specialUnitaryGroup (Fin 2) ℂ, ∀ γ : Γ, (g * ρ γ * g⁻¹).1 0 1 = 0 := by
  by_cases hc : ∃ γ₀ : Γ, ((ρ γ₀).1 0 0).re ^ 2 < 1
  · obtain ⟨γ₀, hγ₀⟩ := hc
    obtain ⟨g, hg⟩ := exists_conj_eq_su2Diag (ρ γ₀)
    refine ⟨g, fun γ => apply_zero_one_eq_zero_of_commute_su2Diag
      (hμ := normSq_upperEigenvalue (ρ γ₀)) (upperEigenvalue_im_pos hγ₀).ne' ?_⟩
    rw [← hg]
    calc g * ρ γ * g⁻¹ * (g * ρ γ₀ * g⁻¹) = g * (ρ γ * ρ γ₀) * g⁻¹ := by group
      _ = g * (ρ γ₀ * ρ γ) * g⁻¹ := by rw [h γ γ₀]
      _ = g * ρ γ₀ * g⁻¹ * (g * ρ γ * g⁻¹) := by group
  · refine ⟨1, fun γ => ?_⟩
    rw [one_mul, inv_one, mul_one]
    obtain ⟨-, -, hn⟩ := (mem_specialUnitaryGroup_fin_two_iff (ρ γ).1).1 (ρ γ).2
    have hn' : Complex.normSq ((ρ γ).1 0 0) + Complex.normSq ((ρ γ).1 0 1) = 1 := by
      exact_mod_cast hn
    have h1 : ¬ ((ρ γ).1 0 0).re ^ 2 < 1 := fun h2 => hc ⟨γ, h2⟩
    rw [Complex.normSq_apply] at hn'
    have h3 : Complex.normSq ((ρ γ).1 0 1) ≤ 0 := by
      nlinarith [mul_self_nonneg ((ρ γ).1 0 0).im]
    exact Complex.normSq_eq_zero.1 (le_antisymm h3 (Complex.normSq_nonneg _))

/-- A representation `ρ` of `Γ` in `SU(2)` with two non-commuting values has exactly two
extensions to the product of `Γ` with an infinite cyclic group: the generator of the cyclic
factor goes to `1` or to `-1`. -/
theorem exists_extensions_prod_int (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (hρ : ∃ γ δ : Γ, ρ γ * ρ δ ≠ ρ δ * ρ γ) :
    ∃ ρ₁ ρ₂ : Γ × Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ,
      ρ₁.comp (MonoidHom.inl Γ (Multiplicative ℤ)) = ρ ∧
      ρ₂.comp (MonoidHom.inl Γ (Multiplicative ℤ)) = ρ ∧
      ρ₁ (1, Multiplicative.ofAdd 1) = 1 ∧ (ρ₂ (1, Multiplicative.ofAdd 1)).1 = -1 ∧
      ∀ σ : Γ × Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ,
        σ.comp (MonoidHom.inl Γ (Multiplicative ℤ)) = ρ → σ = ρ₁ ∨ σ = ρ₂ := by
  set c : specialUnitaryGroup (Fin 2) ℂ := su2Mk (-1) 0 (by simp) with hcdef
  have hc : c.1 = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hcdef, su2Mk]
  have hcen : ∀ X : specialUnitaryGroup (Fin 2) ℂ, Commute X c := fun X => by
    apply Subtype.ext
    show X.1 * c.1 = c.1 * X.1
    rw [hc]
    simp
  have comm : ∀ (γ : Γ) (n : Multiplicative ℤ),
      Commute (ρ γ) (zpowersHom (specialUnitaryGroup (Fin 2) ℂ) c n) := fun γ n => by
    rw [zpowersHom_apply]
    exact (hcen (ρ γ)).zpow_right _
  refine ⟨ρ.comp (MonoidHom.fst Γ (Multiplicative ℤ)),
    ρ.noncommCoprod (zpowersHom (specialUnitaryGroup (Fin 2) ℂ) c) comm, ?_, ?_, ?_, ?_, ?_⟩
  · ext γ
    simp
  · exact MonoidHom.noncommCoprod_comp_inl _ _ _
  · simp
  · have : ρ.noncommCoprod (zpowersHom (specialUnitaryGroup (Fin 2) ℂ) c) comm
        (1, Multiplicative.ofAdd 1) = c := by
      simp [zpowersHom_apply]
    rw [this, hc]
  · intro σ hσ
    set T := σ (1, Multiplicative.ofAdd 1) with hT
    have hdec : ∀ z : Γ × Multiplicative ℤ,
        σ z = ρ z.1 * σ.comp (MonoidHom.inr Γ (Multiplicative ℤ)) z.2 := by
      intro z
      have hz : z = MonoidHom.inl Γ (Multiplicative ℤ) z.1 *
          MonoidHom.inr Γ (Multiplicative ℤ) z.2 := by
        ext <;> simp
      conv_lhs => rw [hz, map_mul]
      rw [← hσ]
      rfl
    have hfix : ∀ γ : Γ, T * ρ γ * T⁻¹ = ρ γ := by
      intro γ
      rw [mul_inv_eq_iff_eq_mul, ← hσ]
      have := (MonoidHom.commute_inl_inr γ (Multiplicative.ofAdd (1 : ℤ))).map σ
      exact this.eq.symm
    rcases (forall_conj_eq_iff_exists_not_commute ρ).2 hρ T hfix with h1 | h1
    · left
      have hinr : σ.comp (MonoidHom.inr Γ (Multiplicative ℤ)) = 1 := by
        apply MonoidHom.ext_mint
        show T = 1
        exact Subtype.ext h1
      ext z
      rw [hdec z, hinr]
      simp
    · right
      have hinr : σ.comp (MonoidHom.inr Γ (Multiplicative ℤ)) =
          zpowersHom (specialUnitaryGroup (Fin 2) ℂ) c := by
        apply MonoidHom.ext_mint
        show T = zpowersHom (specialUnitaryGroup (Fin 2) ℂ) c (Multiplicative.ofAdd 1)
        rw [zpowersHom_apply]
        simp only [toAdd_ofAdd, zpow_one]
        exact Subtype.ext (h1.trans hc.symm)
      ext z
      rw [hdec z, hinr]
      rfl

/-! ### Density of the representations of a surface group with non-commuting values -/

open scoped commutatorElement

/-- A diagonal element of `SU(2)` is determined by its upper left entry, of modulus one. -/
theorem eq_su2Diag_of_apply_zero_one_eq_zero {X : specialUnitaryGroup (Fin 2) ℂ}
    (h : X.1 0 1 = 0) : ∃ hz : Complex.normSq (X.1 0 0) = 1, X = su2Diag (X.1 0 0) hz := by
  obtain ⟨-, -, hn⟩ := (mem_specialUnitaryGroup_fin_two_iff X.1).1 X.2
  have hz : Complex.normSq (X.1 0 0) = 1 := by
    rw [h, Complex.normSq_zero] at hn
    exact_mod_cast (by simpa using hn : (Complex.normSq (X.1 0 0) : ℂ) = 1)
  refine ⟨hz, su2_ext ?_ ?_⟩
  · simp [su2Diag, su2Mk]
  · simp [su2Diag, su2Mk, h]

/-- Diagonal elements of `SU(2)` commute. -/
theorem mul_comm_of_apply_zero_one_eq_zero {X Y : specialUnitaryGroup (Fin 2) ℂ}
    (hX : X.1 0 1 = 0) (hY : Y.1 0 1 = 0) : X * Y = Y * X := by
  obtain ⟨x11, x10, -⟩ := (mem_specialUnitaryGroup_fin_two_iff X.1).1 X.2
  obtain ⟨y11, y10, -⟩ := (mem_specialUnitaryGroup_fin_two_iff Y.1).1 Y.2
  apply su2_ext
  · show (X.1 * Y.1) 0 0 = (Y.1 * X.1) 0 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hX, hY, x10, y10, mul_comm]
  · show (X.1 * Y.1) 0 1 = (Y.1 * X.1) 0 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, hX, hY]

/-- The product of two diagonal elements of `SU(2)` is diagonal. -/
theorem mul_apply_zero_one_eq_zero {X Y : specialUnitaryGroup (Fin 2) ℂ}
    (hX : X.1 0 1 = 0) (hY : Y.1 0 1 = 0) : (X * Y).1 0 1 = 0 := by
  show (X.1 * Y.1) 0 1 = 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, hX, hY]

/-- The diagonal element `su2Phase t` is diagonal. -/
theorem su2Phase_apply_zero_one (t : ℝ) : (su2Phase t).1 0 1 = 0 := by
  simp [su2Phase, su2Diag, su2Mk]

/-- The upper right entry of the conjugate of a diagonal element of `SU(2)` by a rotation. -/
theorem su2Rot_conj_apply_zero_one {E : specialUnitaryGroup (Fin 2) ℂ} (hE : E.1 0 1 = 0)
    (t : ℝ) : (su2Rot t * E * (su2Rot t)⁻¹).1 0 1 =
      (((1 - t ^ 2) / (1 + t ^ 2) : ℝ) : ℂ) * ((2 * t / (1 + t ^ 2) : ℝ) : ℂ) *
        (starRingEnd ℂ (E.1 0 0) - E.1 0 0) := by
  obtain ⟨e11, e10, -⟩ := (mem_specialUnitaryGroup_fin_two_iff E.1).1 E.2
  show ((su2Rot t).1 * E.1 * star (su2Rot t).1) 0 1 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two, star_apply, star_apply, e11, e10, hE]
  simp [su2Rot, su2Mk]
  ring

/-- For an element `μ` of modulus one, the product of `μ` with the upper left entry of
`su2Phase t` is not real for all `t ≠ 0` near `0`. -/
theorem eventually_im_mul_phase_ne_zero {μ : ℂ} (hμ : Complex.normSq μ = 1) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      (μ * (⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)⟩ : ℂ)).im ≠ 0 := by
  have hform : ∀ t : ℝ, (μ * (⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)⟩ : ℂ)).im =
      (2 * μ.re * t + μ.im * (1 - t ^ 2)) / (1 + t ^ 2) := by
    intro t
    have h : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    rw [Complex.mul_im]
    field_simp
  have hnum : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 2 * μ.re * t + μ.im * (1 - t ^ 2) ≠ 0 := by
    by_cases h0 : μ.im = 0
    · have hre : μ.re ≠ 0 := by
        intro hre
        rw [Complex.normSq_apply, h0, hre] at hμ
        norm_num at hμ
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      rw [h0, zero_mul, add_zero]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hre) ht
    · have hc : Continuous fun t : ℝ => 2 * μ.re * t + μ.im * (1 - t ^ 2) := by fun_prop
      exact (hc.continuousAt.eventually_ne (by simpa using h0)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hnum] with t ht
  rw [hform]
  exact div_ne_zero ht (by positivity)

/-- Two diagonal elements `X`, `Y` of `SU(2)`, after multiplication by the diagonal element
`su2Phase t` and conjugation of the second one by the rotation `su2Rot t`, do not commute, for
all `t ≠ 0` near `0`. -/
theorem eventually_not_commute_phase_rot {X Y : specialUnitaryGroup (Fin 2) ℂ}
    (hX : X.1 0 1 = 0) (hY : Y.1 0 1 = 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), X * su2Phase t * (su2Rot t * (Y * su2Phase t) * (su2Rot t)⁻¹) ≠
      su2Rot t * (Y * su2Phase t) * (su2Rot t)⁻¹ * (X * su2Phase t) := by
  obtain ⟨hx, -⟩ := eq_su2Diag_of_apply_zero_one_eq_zero hX
  obtain ⟨hy, -⟩ := eq_su2Diag_of_apply_zero_one_eq_zero hY
  have hc : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 1 - t ^ 2 ≠ 0 := by
    have hc : Continuous fun t : ℝ => 1 - t ^ 2 := by fun_prop
    exact (hc.continuousAt.eventually_ne (by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin, hc, eventually_im_mul_phase_ne_zero hx,
    eventually_im_mul_phase_ne_zero hy] with t ht hct h1 h2 hcomm
  have hden : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  -- the two diagonal elements
  have hXP : (X * su2Phase t).1 0 1 = 0 :=
    mul_apply_zero_one_eq_zero hX (su2Phase_apply_zero_one t)
  have hYP : (Y * su2Phase t).1 0 1 = 0 :=
    mul_apply_zero_one_eq_zero hY (su2Phase_apply_zero_one t)
  have hX0 : (X * su2Phase t).1 0 0 =
      X.1 0 0 * (⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)⟩ : ℂ) :=
    mul_su2Diag_apply_zero_zero X _ _
  have hY0 : (Y * su2Phase t).1 0 0 =
      Y.1 0 0 * (⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)⟩ : ℂ) :=
    mul_su2Diag_apply_zero_zero Y _ _
  obtain ⟨hz, hD⟩ := eq_su2Diag_of_apply_zero_one_eq_zero hXP
  rw [hD] at hcomm
  have h3 := apply_zero_one_eq_zero_of_commute_su2Diag (by rw [hX0]; exact h1) hcomm.symm
  rw [su2Rot_conj_apply_zero_one hYP, hY0] at h3
  have hcs : (((1 - t ^ 2) / (1 + t ^ 2) : ℝ) : ℂ) * ((2 * t / (1 + t ^ 2) : ℝ) : ℂ) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · exact_mod_cast div_ne_zero hct hden
    · exact_mod_cast div_ne_zero (mul_ne_zero two_ne_zero ht) hden
  have h4 := (mul_eq_zero.1 h3).resolve_left hcs
  have h5 := congrArg Complex.im h4
  simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at h5
  exact h2 (by linarith)

/-- Under pointwise convergence, the representations in `SU(2)` with two non-commuting values
are dense among all representations of the group with generators `a i`, `b i`, for `i < g`,
and the single relation `[a 0, b 0] ⋯ [a (g - 1), b (g - 1)] = 1`, the fundamental group of
the closed orientable surface of genus `g`, as soon as `g ≥ 2`. -/
theorem dense_setOf_not_commute_surfaceGroup {g : ℕ} (hg : 2 ≤ g)
    {rels : Set (FreeGroup (Fin g ⊕ Fin g))}
    (hrels : rels = {(List.ofFn fun i : Fin g =>
      ⁅FreeGroup.of (Sum.inl i : Fin g ⊕ Fin g), FreeGroup.of (Sum.inr i)⁆).prod})
    [TopologicalSpace (PresentedGroup rels →* specialUnitaryGroup (Fin 2) ℂ)]
    (h : IsInducing fun (ρ : PresentedGroup rels →* specialUnitaryGroup (Fin 2) ℂ)
      (γ : PresentedGroup rels) => ρ γ) :
    Dense {ρ : PresentedGroup rels →* specialUnitaryGroup (Fin 2) ℂ |
      ∃ γ δ, ρ γ * ρ δ ≠ ρ δ * ρ γ} := by
  -- representations by diagonal matrices: a curve of representations through `ρ`
  have key : ∀ ρ : PresentedGroup rels →* specialUnitaryGroup (Fin 2) ℂ,
      (∀ γ, (ρ γ).1 0 1 = 0) →
      ρ ∈ closure {ρ : PresentedGroup rels →* specialUnitaryGroup (Fin 2) ℂ |
        ∃ γ δ, ρ γ * ρ δ ≠ ρ δ * ρ γ} := by
    intro ρ hdiag
    set i₀ : Fin g := ⟨0, by omega⟩ with hi₀
    set i₁ : Fin g := ⟨1, by omega⟩ with hi₁
    have h01 : i₀ ≠ i₁ := by simp [hi₀, hi₁, Fin.ext_iff]
    let f : ℝ → Fin g ⊕ Fin g → specialUnitaryGroup (Fin 2) ℂ := fun t =>
      Sum.elim
        (fun i => if i = i₀ then ρ (PresentedGroup.of (Sum.inl i)) * su2Phase t
          else if i = i₁ then
            su2Rot t * (ρ (PresentedGroup.of (Sum.inl i)) * su2Phase t) * (su2Rot t)⁻¹
          else ρ (PresentedGroup.of (Sum.inl i)))
        (fun i => if i = i₁ then su2Rot t * ρ (PresentedGroup.of (Sum.inr i)) * (su2Rot t)⁻¹
          else ρ (PresentedGroup.of (Sum.inr i)))
    have hpair : ∀ t i, f t (Sum.inl i) * f t (Sum.inr i) = f t (Sum.inr i) * f t (Sum.inl i) := by
      intro t i
      have hP := su2Phase_apply_zero_one t
      have ha := hdiag (PresentedGroup.of (Sum.inl i))
      have hb := hdiag (PresentedGroup.of (Sum.inr i))
      simp only [f, Sum.elim_inl, Sum.elim_inr]
      by_cases h0 : i = i₀
      · have h1 : i ≠ i₁ := by rw [h0]; exact h01
        rw [if_pos h0, if_neg h1]
        exact mul_comm_of_apply_zero_one_eq_zero (mul_apply_zero_one_eq_zero ha hP) hb
      · rw [if_neg h0]
        by_cases h1 : i = i₁
        · rw [if_pos h1, if_pos h1]
          have h2 := mul_comm_of_apply_zero_one_eq_zero (mul_apply_zero_one_eq_zero ha hP) hb
          calc su2Rot t * (ρ (PresentedGroup.of (Sum.inl i)) * su2Phase t) * (su2Rot t)⁻¹ *
                (su2Rot t * ρ (PresentedGroup.of (Sum.inr i)) * (su2Rot t)⁻¹)
              = su2Rot t * (ρ (PresentedGroup.of (Sum.inl i)) * su2Phase t *
                  ρ (PresentedGroup.of (Sum.inr i))) * (su2Rot t)⁻¹ := by group
            _ = su2Rot t * (ρ (PresentedGroup.of (Sum.inr i)) *
                  (ρ (PresentedGroup.of (Sum.inl i)) * su2Phase t)) * (su2Rot t)⁻¹ := by rw [h2]
            _ = _ := by group
        · rw [if_neg h1, if_neg h1]
          exact mul_comm_of_apply_zero_one_eq_zero ha hb
    have hrel : ∀ t, ∀ r ∈ rels, FreeGroup.lift (f t) r = 1 := by
      intro t r hr
      rw [hrels, Set.mem_singleton_iff] at hr
      rw [hr, map_list_prod, List.map_ofFn]
      refine List.prod_eq_one fun x hx => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      simp only [Function.comp_apply, map_commutatorElement, FreeGroup.lift_apply_of]
      exact commutatorElement_eq_one_iff_mul_comm.2 (hpair t i)
    let σ : ℝ → PresentedGroup rels →* specialUnitaryGroup (Fin 2) ℂ := fun t =>
      PresentedGroup.toGroup (hrel t)
    have hσ0 : σ 0 = ρ := by
      refine PresentedGroup.ext fun x => ?_
      show PresentedGroup.toGroup (hrel 0) (PresentedGroup.of x) = _
      rw [PresentedGroup.toGroup.of]
      rcases x with i | i
      · simp only [f, Sum.elim_inl, su2Phase_zero, su2Rot_zero, mul_one, one_mul, inv_one,
          ite_self]
      · simp only [f, Sum.elim_inr, su2Rot_zero, mul_one, one_mul, inv_one, ite_self]
    have hσc : Continuous σ := by
      rw [h.continuous_iff]
      refine continuous_pi fun γ => ?_
      obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective rels γ
      show Continuous fun t => FreeGroup.lift (f t) w
      induction w using FreeGroup.induction_on with
      | C1 =>
        simp only [map_one]
        exact continuous_const
      | of x =>
        simp only [FreeGroup.lift_apply_of]
        rcases x with i | i
        · simp only [f, Sum.elim_inl]
          split_ifs
          · exact continuous_const.mul continuous_su2Phase
          · exact (continuous_su2Rot.mul (continuous_const.mul continuous_su2Phase)).mul
              (continuous_inv_su2.comp continuous_su2Rot)
          · exact continuous_const
        · simp only [f, Sum.elim_inr]
          split_ifs
          · exact (continuous_su2Rot.mul continuous_const).mul
              (continuous_inv_su2.comp continuous_su2Rot)
          · exact continuous_const
      | inv_of x ih =>
        simp only [map_inv]
        exact continuous_inv_su2.comp ih
      | mul x y hx hy =>
        simp only [map_mul]
        exact hx.mul hy
    have hfr : ∃ᶠ t in 𝓝[≠] (0 : ℝ), σ t ∈ {ρ : PresentedGroup rels →*
        specialUnitaryGroup (Fin 2) ℂ | ∃ γ δ, ρ γ * ρ δ ≠ ρ δ * ρ γ} := by
      refine (Filter.Eventually.mono (eventually_not_commute_phase_rot
        (hdiag (PresentedGroup.of (Sum.inl i₀))) (hdiag (PresentedGroup.of (Sum.inl i₁))))
        fun t ht => ?_).frequently
      refine ⟨PresentedGroup.of (Sum.inl i₀), PresentedGroup.of (Sum.inl i₁), ?_⟩
      show PresentedGroup.toGroup (hrel t) _ * PresentedGroup.toGroup (hrel t) _ ≠
        PresentedGroup.toGroup (hrel t) _ * PresentedGroup.toGroup (hrel t) _
      rw [PresentedGroup.toGroup.of, PresentedGroup.toGroup.of]
      simp only [f, Sum.elim_inl, if_true, if_neg h01.symm]
      exact ht
    rw [mem_closure_iff_frequently, ← hσ0]
    exact (hσc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).frequently hfr
  -- the general case: a representation with commuting values is conjugate to a diagonal one
  intro ρ₀
  by_cases hirr : ∃ γ δ, ρ₀ γ * ρ₀ δ ≠ ρ₀ δ * ρ₀ γ
  · exact subset_closure hirr
  push Not at hirr
  obtain ⟨k, hk⟩ := exists_conj_diagonal_of_commute ρ₀ hirr
  have h1 := key ((MulAut.conj k).toMonoidHom.comp ρ₀) hk
  have h2 := map_mem_closure (continuous_conj_left h k⁻¹) h1
    (t := {ρ : PresentedGroup rels →* specialUnitaryGroup (Fin 2) ℂ |
      ∃ γ δ, ρ γ * ρ δ ≠ ρ δ * ρ γ}) (by
    rintro τ ⟨γ, δ, hne⟩
    refine ⟨γ, δ, fun hc => hne ?_⟩
    have hc' : MulAut.conj k⁻¹ (τ γ * τ δ) = MulAut.conj k⁻¹ (τ δ * τ γ) := by
      rw [map_mul, map_mul]
      exact hc
    exact (MulAut.conj k⁻¹).injective hc')
  have h3 : (MulAut.conj k⁻¹).toMonoidHom.comp ((MulAut.conj k).toMonoidHom.comp ρ₀) = ρ₀ := by
    ext1 γ
    simp [mul_assoc]
  rwa [h3] at h2

end SU2Rep
