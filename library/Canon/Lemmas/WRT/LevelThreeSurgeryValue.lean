/-
The invariant at level three of a manifold presented by the closure of a braid word.
-/
import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.WRT.ColouredSum
import Canon.Lemmas.WRT.LinkValue
import Canon.Lemmas.Diagram.MarkingLinking
import Canon.ReshetikhinTuraev.Invariant
import Canon.WRT.Pair

/-!
# The invariant of pairs at level three

At `p = 3` the only colour is `e_0 = 1`, so the coloured bracket of every diagram is `1`, and at a
primitive sixth root of unity with `A² - A⁻² = -i√3` both constants `η` and `κ` are `-1`.  So the
value on the pair of a manifold with the empty link is a sign: for surgery along a closed braid
word with `m` components and signature `σ` it is `(-1) ^ (σ + m + 1)`.

## Main results

* `WRT.eta_three` and `WRT.kappa_three`: the constants at the root `exp (-π i / 3)`.
* `WRT.isPairValue_three_of_isClosureSurgery`: the sign of a surgery presentation.
-/

open scoped Manifold ContDiff
open Set Function Metric

noncomputable section

namespace WRT

/-- The root of unity `exp (-π i / 3)` of order `6`. -/
def signRoot : ℂˣ :=
  Units.mk0 (Complex.exp (-(Real.pi * Complex.I / 3))) (Complex.exp_ne_zero _)

/-- `exp (-π i / 3)` is a primitive sixth root of unity. -/
theorem isPrimitiveRoot_signRoot : IsPrimitiveRoot (signRoot : ℂ) (2 * 3) := by
  have h : Complex.exp (2 * Real.pi * Complex.I / (6 : ℕ)) =
      Complex.exp (Real.pi * Complex.I / 3) :=
    congrArg Complex.exp (by push_cast; ring)
  have := h ▸ Complex.isPrimitiveRoot_exp 6 (by norm_num)
  simpa [signRoot, Complex.exp_neg] using this.inv

/-- `exp (-π i / 3)` has order `6`. -/
theorem orderOf_signRoot : orderOf signRoot = 2 * 3 :=
  ((IsPrimitiveRoot.coe_units_iff).1 isPrimitiveRoot_signRoot).eq_orderOf.symm

/-- The only colour of level three is `0`. -/
theorem levelColours_three : levelColours 3 = Finset.range 1 := by
  decide

/-- At the root `exp (-π i / 3)` the constant `η` of level three is `-1`. -/
theorem eta_three : eta 3 signRoot = -1 := by
  have hsq : (signRoot : ℂ) ^ 2 = Complex.exp (-(2 * Real.pi / 3 : ℝ) * Complex.I) := by
    rw [signRoot, Units.val_mk0, sq, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hinv : ((signRoot⁻¹ : ℂˣ) : ℂ) ^ 2 = Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I) := by
    rw [Units.val_inv_eq_inv_val, inv_pow, hsq, ← Complex.exp_neg]
    congr 1
    ring
  have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [eta, hsq, hinv, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_sin, hs]
  have h3' : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h3.ne'
  push_cast
  field_simp
  ring

/-- At the root `exp (-π i / 3)` the constant `κ` of level three is `-1`. -/
theorem kappa_three : kappa 3 signRoot = -1 := by
  rw [kappa, eta_three, levelColours_three]
  simp [colouredStabilizer, twistedColor, twistFactor]

/-- At level three the number of a diagram without link components is a sign. -/
theorem pairDiagramValue_three (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ) :
    pairDiagramValue 3 signRoot D o f (fun _ => true) =
      (-1) ^ (((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).signature +
        (Fintype.card D.Component : ℤ) + 1) := by
  have h1 : (fun a => twistedColor signRoot (Finset.range 1) (f a - D.linking o a a)) =
      fun _ => 1 := by
    funext a
    simp [twistedColor, twistFactor]
  have hσ : (((framedLinkingMatrix D o f).submatrix
      (Subtype.val : {a : D.Component // true = true} → _) Subtype.val).map
        (Int.cast : ℤ → ℝ)).signature =
      ((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).signature := by
    let e : {a : D.Component // true = true} ≃ D.Component :=
      Equiv.subtypeUnivEquiv fun _ => rfl
    unfold Matrix.signature
    rw [Matrix.posInertia_map_intCast_eq_of_equiv e
        ((framedLinkingMatrix D o f).submatrix Subtype.val Subtype.val) (framedLinkingMatrix D o f)
        fun a b => rfl,
      Matrix.negInertia_map_intCast_eq_of_equiv e
        ((framedLinkingMatrix D o f).submatrix Subtype.val Subtype.val) (framedLinkingMatrix D o f)
        fun a b => rfl]
  rw [pairDiagramValue, eta_three, kappa_three, levelColours_three, hσ,
    Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ : D.Component => (rfl : true = true))]
  simp only [↓reduceIte, h1]
  rw [show LinkPoly.multiBracketAt signRoot D (fun _ => (1 : Polynomial ℂ)) = 1 from
    LinkPoly.sum_piFinset_prod_coeff_mul_bracketAt_cable_one signRoot D, mul_one,
    ← zpow_natCast, zpow_neg, ← inv_zpow, inv_neg, inv_one,
    ← zpow_add₀ (neg_ne_zero.2 (one_ne_zero' ℂ))]
  congr 1
  push_cast
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- **The sign of a surgery presentation.**  A manifold obtained by surgery along the closure of a
word with `m` components and signature `σ` has, with the empty link, the value
`(-1) ^ (σ + m + 1)` at level three. -/
theorem isPairValue_three_of_isClosureSurgery {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (h : Braid.IsClosureSurgery w M o) {Λ : Skein.FramedLink I M}
    (hΛ : (Λ : Set M) = ∅) :
    IsPairValue 3 signRoot M o Λ
      ((-1) ^ (ReshetikhinTuraev.braidClosureValue.signature w +
        (Fintype.card (ReshetikhinTuraev.Component w) : ℤ) + 1)) := by
  classical
  obtain ⟨m, L, e, hcl, -, T, hlk, hh, g, hg, hgs, hgo⟩ := h
  obtain ⟨D, oD, f, hdia⟩ := exists_isFramedDiagramOfSphere L
  obtain ⟨K, P, comp, par, j, hiso, hP, hM, hj, hf⟩ := hdia
  have hT : (fun i : Fin m => T (Fin.castAdd 0 i)) = fun i => T i := rfl
  refine ⟨D, oD, f, fun _ => true, ⟨m, 0, L, T, j, g, hlk,
    ⟨j.bijective, K, P, comp, par, hiso, hP, hM, hj, hf⟩,
    fun a => iff_of_true rfl ⟨j a, Fin.ext rfl⟩,
    ⟨hh, fun x hx => hg x hx, hgs, hgo⟩, ?_⟩, ?_⟩
  · rw [hΛ, eq_comm, image_eq_empty, eq_empty_iff_forall_notMem]
    rintro x ⟨i, -⟩
    exact Fin.elim0 i
  have hmat : ∀ a b, framedLinkingMatrix D oD f a b =
      L.toLink.linkingMatrix L.framing (j a) (j b) := fun a b => by
    simp only [framedLinkingMatrix, Knot.Link.linkingMatrix, Matrix.of_apply]
    by_cases hab : a = b
    · rw [if_pos hab, if_pos (congrArg j hab), hf]
    · rw [if_neg hab, if_neg (j.injective.ne hab), hM.linking_eq hP j hj hab,
        Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso]
  have hcard : Fintype.card D.Component = Fintype.card (ReshetikhinTuraev.Component w) :=
    Fintype.card_congr (j.trans (Equiv.ofBijective e hcl.bijective))
  rw [pairDiagramValue_three, hcard, ReshetikhinTuraev.braidClosureValue.signature,
    Matrix.signature, Matrix.signature, hcl.posInertia_linkingMatrix,
    hcl.negInertia_linkingMatrix, Matrix.posInertia_map_intCast_eq_of_equiv j _ _ hmat,
    Matrix.negInertia_map_intCast_eq_of_equiv j _ _ hmat]

end WRT

end
