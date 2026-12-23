/-
The root of the projection ratio which orients Morse coordinates.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Kappa.ChartKappa
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Charts.ChartMorse

/-!
# Orienting roots

An orienting form on a set of clean points assigns to each point a `k`-form on the ambient space
whose square on a frame of the common tangents is the intrinsic quotient
`vol₀(v, u) vol₁(v, w) / det form(u, w)`.  With it every surjection `Y` whose Gram matrix is half
the Hessian at a critical point of a chart determines a square root of the projection ratio,
`orientingRoot`; a linear change of `Y` multiplies it by the determinant, and it is continuous.

## Main results

* `FarTopology.SkeinFloer.IsOrientingForm`.
* `FarTopology.SkeinFloer.ChartFamily.orientingRoot`: the root.
* `FarTopology.SkeinFloer.ChartFamily.orientingRoot_sq`,
  `FarTopology.SkeinFloer.ChartFamily.orientingRoot_mul`.
-/

open Matrix Set Filter Topology

noncomputable section

namespace FarTopology.SkeinFloer

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : PairData V} {k m : ℕ}

/-- A continuous square root of the intrinsic quotient of volumes and form on the common
tangents of dimension `k` at the points of `X`. -/
structure IsOrientingForm (L : PairData V) (e : Fin L.halfDim ≃ Fin m ⊕ Fin k) (X : Set V)
    (ν : V → V [⋀^Fin k]→ₗ[ℂ] ℂ) : Prop where
  /-- It is continuous in the point and the vectors. -/
  continuousOn : ContinuousOn (fun p : V × (Fin k → V) => ν p.1 p.2) (X ×ˢ univ)
  /-- Its square is the quotient, cleared of the denominator. -/
  sq_mul_det : ∀ x ∈ X, ∀ (v : Fin k → V) (u w : Fin m → V),
    (∀ i, v i ∈ tangentConeAt ℂ L.fst x ∧ v i ∈ tangentConeAt ℂ L.snd x) →
    (∀ i, u i ∈ tangentConeAt ℂ L.fst x) → (∀ i, w i ∈ tangentConeAt ℂ L.snd x) →
    ν x v ^ 2 * (Matrix.of fun i j => L.form x (u i) (w j)).det =
      L.fstVolume x (fun i => Sum.elim u v (e i)) * L.sndVolume x (fun i => Sum.elim w v (e i))

/-- The square root of `-2` by which orientations are normalised. -/
def morseScale : ℂ := Complex.I * (Real.sqrt 2 : ℂ)

/-- The square of the normalising number. -/
theorem morseScale_sq : morseScale ^ 2 = -2 := by
  rw [morseScale, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- A form evaluated on combinations of vectors is multiplied by the determinant. -/
theorem alternatingMap_apply_col_mul {M : Type*} [AddCommGroup M] [Module ℂ M] {n k : ℕ}
    (f : M [⋀^Fin k]→ₗ[ℂ] ℂ) (a : (Fin n → ℂ) →ₗ[ℂ] M)
    (B : Matrix (Fin n) (Fin k) ℂ) (A : Matrix (Fin k) (Fin k) ℂ) :
    f (fun j => a ((B * A).col j)) = A.det * f (fun j => a (B.col j)) := by
  have h := alternatingMap_apply_matrix f (a ∘ₗ Matrix.toLin' B) A
  have e1 : ∀ j, (B * A).col j = B *ᵥ A.col j := fun j => rfl
  simpa [e1, Matrix.mulVec_single_one] using h

namespace ChartFamily

variable (c : ChartFamily L) (e : Fin L.halfDim ≃ Fin m ⊕ Fin k)
  (ν : V → V [⋀^Fin k]→ₗ[ℂ] ℂ)

/-- The point of the manifold under a critical point. -/
def critPoint (z : c.crit) : V := c.map (z.1.1.1, z.1.1.2, 0)

/-- The vectors tangent to the zero section are tangent to the first Lagrangian. -/
theorem fstTangent_mem_tangentConeAt (z : c.crit) (a : Coord L.halfDim) :
    c.fstTangent z a ∈ tangentConeAt ℂ L.fst (c.critPoint z) := by
  have hin : HasDerivAt (fun t : ℂ => (z.1.1.1, z.1.1.2 + t • a, (0 : Coord L.halfDim)))
      ((0 : Coord c.paramDim), a, (0 : Coord L.halfDim)) 0 :=
    (hasDerivAt_const _ z.1.1.1).prodMk ((by simpa using
      ((hasDerivAt_id (0 : ℂ)).smul_const a).const_add z.1.1.2 :
        HasDerivAt (fun t : ℂ => z.1.1.2 + t • a) a 0).prodMk (hasDerivAt_const _ _))
  have hd : HasFDerivAt c.map (fderiv ℂ c.map (z.1.1.1, z.1.1.2, 0))
      ((fun t : ℂ => (z.1.1.1, z.1.1.2 + t • a, (0 : Coord L.halfDim))) 0) := by
    simpa using (c.analyticOn_map _ z.1.2).differentiableAt.hasFDerivAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ),
      (z.1.1.1, z.1.1.2 + t • a, (0 : Coord L.halfDim)) ∈ c.domain :=
    hin.continuousAt.tendsto.eventually (c.isOpen_domain.eventually_mem (by
      simpa using (show (z.1.1.1, z.1.1.2, (0 : Coord L.halfDim)) ∈ c.domain from z.1.2)))
  have := mem_tangentConeAt_of_curve (hd.comp_hasDerivAt 0 hin)
    (hev.mono fun t ht => (c.mem_fst_iff _ _ _ ht).2 rfl)
  simpa [fstTangent_apply, critPoint, Function.comp_def] using this

/-- The vectors tangent to the graph are tangent to the second Lagrangian. -/
theorem sndTangent_mem_tangentConeAt (z : c.crit) (a : Coord L.halfDim) :
    c.sndTangent z a ∈ tangentConeAt ℂ L.snd (c.critPoint z) := by
  have hline : HasDerivAt (fun t : ℂ => (z.1.1.1, z.1.1.2 + t • a))
      ((0 : Coord c.paramDim), a) 0 :=
    (hasDerivAt_const _ z.1.1.1).prodMk (by simpa using
      ((hasDerivAt_id (0 : ℂ)).smul_const a).const_add z.1.1.2)
  have hz0 : (z.1.1.1, z.1.1.2 + (0 : ℂ) • a) = z.1.1 := by simp
  have hg : HasDerivAt (fun t : ℂ => coordGradient c.gen (z.1.1.1, z.1.1.2 + t • a))
      (c.hessian z *ᵥ a) 0 := by
    rw [c.hessian_mulVec]
    simpa [Function.comp_def] using
      ((hz0.symm ▸ (c.analyticAt_coordGradient z.1.2).differentiableAt.hasFDerivAt :
        HasFDerivAt (coordGradient c.gen) _ (z.1.1.1, z.1.1.2 + (0 : ℂ) • a))).comp_hasDerivAt 0
          hline
  have hin : HasDerivAt
      (fun t : ℂ => (z.1.1.1, z.1.1.2 + t • a, coordGradient c.gen (z.1.1.1, z.1.1.2 + t • a)))
      ((0 : Coord c.paramDim), a, c.hessian z *ᵥ a) 0 :=
    (hasDerivAt_const _ z.1.1.1).prodMk ((by simpa using
      ((hasDerivAt_id (0 : ℂ)).smul_const a).const_add z.1.1.2 :
        HasDerivAt (fun t : ℂ => z.1.1.2 + t • a) a 0).prodMk hg)
  have hd : HasFDerivAt c.map (fderiv ℂ c.map (z.1.1.1, z.1.1.2, 0))
      ((fun t : ℂ => (z.1.1.1, z.1.1.2 + t • a,
        coordGradient c.gen (z.1.1.1, z.1.1.2 + t • a))) 0) := by
    simpa [z.2] using (c.analyticOn_map _ z.1.2).differentiableAt.hasFDerivAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), (z.1.1.1, z.1.1.2 + t • a) ∈ zeroSection c.domain :=
    hline.continuousAt.tendsto.eventually (c.isOpen_zeroSection.eventually_mem (by
      rw [hz0]; exact z.1.2))
  have := mem_tangentConeAt_of_curve (hd.comp_hasDerivAt 0 hin)
    (hev.mono fun t ht => (c.mem_snd_iff _ _ _ (c.graph_mem _ ht)).2 ⟨ht, rfl⟩)
  simpa [sndTangent_apply, critPoint, Function.comp_def, z.2] using this

/-- The orienting value of `Y` with a left inverse `W` of a frame `Vm` of its kernel. -/
def orientingValue (z : c.crit) (Y : Matrix (Fin m) (Fin L.halfDim) ℂ)
    (W : Matrix (Fin k) (Fin L.halfDim) ℂ) (Vm : Matrix (Fin L.halfDim) (Fin k) ℂ) : ℂ :=
  morseScale ^ m * ν (c.critPoint z) (fun j => c.fstTangent z (Vm.col j)) *
    ((fromRows Y W).submatrix e id).det / c.sndJacobian z

/-- The orienting value does not depend on the frame and its left inverse. -/
theorem orientingValue_eq (z : c.crit) {Y : Matrix (Fin m) (Fin L.halfDim) ℂ}
    {U : Matrix (Fin L.halfDim) (Fin m) ℂ} {W W' : Matrix (Fin k) (Fin L.halfDim) ℂ}
    {Vm Vm' : Matrix (Fin L.halfDim) (Fin k) ℂ} (hYU : Y * U = 1) (hV : Y * Vm = 0)
    (hW : W * Vm = 1) (hV' : Y * Vm' = 0) (hW' : W' * Vm' = 1) :
    c.orientingValue e ν z Y W Vm = c.orientingValue e ν z Y W' Vm' := by
  -- the second frame is a combination of the first
  have hVV : Vm * (W * Vm') = Vm' := by
    set B := (fromRows Y W).submatrix e id with hB
    have hdet : B.det ≠ 0 := by
      have h := det_rows_mul_det_cols e (W := W) (U := U) hV
      rw [hYU, hW, det_one, det_one, mul_one] at h
      exact left_ne_zero_of_mul_eq_one h
    have hBm : B * (Vm * (W * Vm')) = B * Vm' := by
      have hsub : ∀ M : Matrix (Fin L.halfDim) (Fin k) ℂ,
          B * M = (fromRows (Y * M) (W * M)).submatrix e id := fun M => by
        rw [hB, ← fromRows_mul]
        rfl
      rw [hsub, hsub]
      simp [← Matrix.mul_assoc, hV, hW, hV']
    simpa [← Matrix.mul_assoc, nonsing_inv_mul B (isUnit_iff_ne_zero.2 hdet)] using
      congrArg (fun M => B⁻¹ * M) hBm
  have h2 := det_rows_of_mul_eq e (W' := W') hYU hV hW
  have h3 : (W * Vm').det * (W' * Vm).det = 1 := by
    rw [mul_comm, ← det_mul, Matrix.mul_assoc, hVV, hW', det_one]
  simp only [orientingValue]
  have h4 : ν (c.critPoint z) (fun j => c.fstTangent z (Vm'.col j)) =
      (W * Vm').det * ν (c.critPoint z) (fun j => c.fstTangent z (Vm.col j)) := by
    rw [← alternatingMap_apply_col_mul _ (c.fstTangent z) Vm (W * Vm'), hVV]
  rw [h4, h2]
  congr 1
  linear_combination (-(morseScale ^ m * ν (c.critPoint z) (fun j => c.fstTangent z (Vm.col j)) *
    ((fromRows Y W).submatrix e id).det)) * h3

/-- Data of a surjection: a right inverse, a frame of the kernel and a left inverse of it. -/
def HasSplitting (Y : Matrix (Fin m) (Fin L.halfDim) ℂ)
    (p : Matrix (Fin L.halfDim) (Fin m) ℂ × Matrix (Fin k) (Fin L.halfDim) ℂ ×
      Matrix (Fin L.halfDim) (Fin k) ℂ) : Prop :=
  Y * p.1 = 1 ∧ Y * p.2.2 = 0 ∧ p.2.1 * p.2.2 = 1

open scoped Classical in
/-- **The orienting root** of `Y` at a critical point; zero when `Y` has no splitting. -/
def orientingRoot (z : c.crit) (Y : Matrix (Fin m) (Fin L.halfDim) ℂ) : ℂ :=
  if h : ∃ p, HasSplitting (k := k) Y p then
    c.orientingValue e ν z Y h.choose.2.1 h.choose.2.2 else 0

variable {c e ν}

/-- The root is the value on any splitting. -/
theorem orientingRoot_eq {z : c.crit} {Y : Matrix (Fin m) (Fin L.halfDim) ℂ}
    {U : Matrix (Fin L.halfDim) (Fin m) ℂ} {W : Matrix (Fin k) (Fin L.halfDim) ℂ}
    {Vm : Matrix (Fin L.halfDim) (Fin k) ℂ} (hYU : Y * U = 1) (hV : Y * Vm = 0)
    (hW : W * Vm = 1) : c.orientingRoot e ν z Y = c.orientingValue e ν z Y W Vm := by
  have h : ∃ p, HasSplitting (k := k) Y p := ⟨(U, W, Vm), hYU, hV, hW⟩
  rw [orientingRoot, dif_pos h]
  exact c.orientingValue_eq e ν z hYU h.choose_spec.2.1 h.choose_spec.2.2 hV hW

/-- **A linear change of `Y` multiplies the root by the determinant.** -/
theorem orientingRoot_mul {z : c.crit} {Y : Matrix (Fin m) (Fin L.halfDim) ℂ}
    {U : Matrix (Fin L.halfDim) (Fin m) ℂ} {W : Matrix (Fin k) (Fin L.halfDim) ℂ}
    {Vm : Matrix (Fin L.halfDim) (Fin k) ℂ} (hYU : Y * U = 1) (hV : Y * Vm = 0) (hW : W * Vm = 1)
    {O : Matrix (Fin m) (Fin m) ℂ} (hO : IsUnit O.det) :
    c.orientingRoot e ν z (O * Y) = O.det * c.orientingRoot e ν z Y := by
  rw [orientingRoot_eq hYU hV hW, orientingRoot_eq (U := U * O⁻¹) (W := W) (Vm := Vm)
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y, hYU, Matrix.one_mul, mul_nonsing_inv _ hO])
    (by rw [Matrix.mul_assoc, hV, Matrix.mul_zero]) hW]
  simp only [orientingValue, det_rows_mul_left]
  ring

/-- **The root is a square root of the projection ratio.** -/
theorem orientingRoot_sq {X : Set V} (hν : IsOrientingForm L e X ν) {z : c.crit}
    (hz : c.critPoint z ∈ X) {Y : Matrix (Fin m) (Fin L.halfDim) ℂ}
    {U : Matrix (Fin L.halfDim) (Fin m) ℂ} {W : Matrix (Fin k) (Fin L.halfDim) ℂ}
    {Vm : Matrix (Fin L.halfDim) (Fin k) ℂ} (hH : c.hessian z = (2 : ℂ) • (Yᵀ * Y))
    (hYU : Y * U = 1) (hV : Y * Vm = 0) (hW : W * Vm = 1) :
    c.orientingRoot e ν z Y ^ 2 = projectionRatio L c.map c.gen z.1.1 := by
  rw [orientingRoot_eq hYU hV hW, orientingValue]
  have hk : ∀ j, c.hessian z *ᵥ Vm.col j = 0 := fun j => by
    have h : c.hessian z * Vm = 0 := by
      rw [hH, Matrix.smul_mul, Matrix.mul_assoc, hV, Matrix.mul_zero, smul_zero]
    exact funext fun i => congrFun (congrFun h i) j
  have hdet : (Matrix.of fun i j => L.form (c.map (z.1.1.1, z.1.1.2, 0))
      (c.fstTangent z (U.col i)) (c.sndTangent z (U.col j))).det ≠ 0 := by
    have h : (Matrix.of fun i j => L.form (c.map (z.1.1.1, z.1.1.2, 0))
        (c.fstTangent z (U.col i)) (c.sndTangent z (U.col j))) =
        (-2 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
      have e1 : Uᵀ * (c.hessian z * U) = (2 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
        rw [hH, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc Yᵀ, hYU, Matrix.mul_one,
          ← transpose_mul, hYU, transpose_one]
      ext i j
      rw [of_apply, form_fstTangent_sndTangent]
      refine (congrArg Neg.neg (congrFun (congrFun e1 i) j)).trans ?_
      simp
    rw [h, det_smul, det_one, mul_one]
    exact pow_ne_zero _ (by norm_num)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (projectionRatio L c.map c.gen z.1.1) two_pos
  have hsq := c.orientation_sq_eq_one e z (U := U) (U' := U) hH hV hW hdet
    (ν := ν (c.critPoint z) fun j => c.fstTangent z (Vm.col j)) (r := r) (a := morseScale) ?_ hr
    morseScale_sq
  · have hr0 : r ≠ 0 := fun h => c.ratio_ne_zero _ z.1.2 (by rw [← hr, h]; ring)
    rw [← hr, ← mul_right_inj' (inv_ne_zero (pow_ne_zero 2 hr0))]
    refine Eq.trans (Eq.trans ?_ hsq) (inv_mul_cancel₀ (pow_ne_zero 2 hr0)).symm
    simp only [div_pow, mul_pow]
    ring
  · rw [eq_div_iff hdet]
    exact hν.sq_mul_det _ hz _ _ _
      (fun i => ⟨c.fstTangent_mem_tangentConeAt z _,
        c.sndTangent_eq_fstTangent (hk i) ▸ c.sndTangent_mem_tangentConeAt z _⟩)
      (fun i => c.fstTangent_mem_tangentConeAt z _) fun i => c.sndTangent_mem_tangentConeAt z _

end ChartFamily

end FarTopology.SkeinFloer
