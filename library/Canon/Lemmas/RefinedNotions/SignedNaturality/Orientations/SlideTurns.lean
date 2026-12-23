/-
Turning frames for two circles that cross two others in four pairs.
-/
import Canon.Lemmas.FloerApplications.Signs.Lens.LensGauge
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.TurningFrames

/-!
# Turns of a slide

Two circles of a family cross two circles of another in all four pairs, at right angles after a
change of the lengths of the velocities, and every other circle crosses only its partner.  A turn of
the plane of the two velocities then moves the frames of the two tori, from multiples of the
velocities to their halves' sums and differences, and the angles at the common points rest.

## Main definitions

* `RefinedNotions.SignedNaturality.planeTurn`: the rotation of the plane of two coordinates.
* `RefinedNotions.SignedNaturality.SlideTurns`: the scales and directions.
* `RefinedNotions.SignedNaturality.SlideTurns.frames`: the turning frames.
-/

open Set Filter HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ClassMaslov FarFloer.Signs
open FloerAnalysis FloerAnalysis.Orientation FloerAnalysis.IndexBridge
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace RefinedNotions.SignedNaturality

section PlaneTurn

variable {d : ℕ} {κ ς : Fin d}

/-- The rotation of the plane of the coordinates `κ` and `ς`. -/
def planeTurn (κ ς : Fin d) (θ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  .of fun i j => if i = κ then if j = κ then Real.cos θ else if j = ς then -Real.sin θ else 0
    else if i = ς then if j = κ then Real.sin θ else if j = ς then Real.cos θ else 0
    else if j = i then 1 else 0

/-- The entries are smooth. -/
theorem contDiff_planeTurn (i j : Fin d) : ContDiff ℝ ∞ fun θ => planeTurn κ ς θ i j := by
  unfold planeTurn
  simp only [Matrix.of_apply]
  split_ifs <;> fun_prop

/-- The rotation of a complex vector. -/
theorem planeTurn_mulVec (h : κ ≠ ς) (θ : ℝ) (v : Fin d → ℂ) (k : Fin d) :
    ((planeTurn κ ς θ).map fun r : ℝ => (r : ℂ)).mulVec v k =
      if k = κ then Real.cos θ * v κ - Real.sin θ * v ς
      else if k = ς then Real.sin θ * v κ + Real.cos θ * v ς else v k := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, planeTurn, Matrix.of_apply]
  split_ifs with h1 h2
  · rw [Fintype.sum_eq_add κ ς h fun j hj => by simp [hj.1, hj.2]]
    simp [h.symm, sub_eq_add_neg]
  · rw [Fintype.sum_eq_add κ ς h fun j hj => by simp [hj.1, hj.2]]
    simp [h.symm]
  · simp [apply_ite Complex.ofReal]

/-- The rotation is invertible. -/
theorem det_planeTurn_ne_zero (h : κ ≠ ς) (θ : ℝ) : (planeTurn κ ς θ).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have e' (k : Fin d) := (planeTurn_mulVec h θ (fun k => (v k : ℂ)) k).symm.trans
    (congrFun (mulVec_ofReal _ v) k)
  simp only [e, Pi.zero_apply, Complex.ofReal_zero] at e'
  have h1 := e' κ
  have h2 := e' ς
  rw [if_pos rfl] at h1
  rw [if_neg h.symm, if_pos rfl] at h2
  norm_cast at h1 h2
  have h3 := Real.sin_sq_add_cos_sq θ
  refine hv (funext fun k => ?_)
  by_cases hk : k = κ
  · subst hk
    show v k = 0
    linear_combination (-v k) * h3 + Real.cos θ * h1 + Real.sin θ * h2
  · by_cases hk' : k = ς
    · subst hk'
      show v k = 0
      linear_combination (-v k) * h3 - Real.sin θ * h1 + Real.cos θ * h2
    · have h4 := e' k
      rw [if_neg hk, if_neg hk'] at h4
      exact_mod_cast h4

/-- A rotation after which the coordinates are scaled. -/
theorem diagonal_mul_planeTurn_mulVec (h : κ ≠ ς) (w : Fin d → ℝ) (θ : ℝ) (v : Fin d → ℂ)
    (k : Fin d) :
    ((Matrix.diagonal w * planeTurn κ ς θ).map fun r : ℝ => (r : ℂ)).mulVec v k =
      w k * if k = κ then Real.cos θ * v κ - Real.sin θ * v ς
        else if k = ς then Real.sin θ * v κ + Real.cos θ * v ς else v k := by
  rw [← planeTurn_mulVec h θ v k]
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- A scaled rotation is invertible. -/
theorem det_diagonal_mul_planeTurn_ne_zero (h : κ ≠ ς) (w : Fin d → ℝ) (θ : ℝ) :
    (Matrix.diagonal (fun k => Real.exp (w k)) * planeTurn κ ς θ).det ≠ 0 := by
  rw [Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (Real.exp_pos _).ne')
    (det_planeTurn_ne_zero h θ)

/-- Scaled rotations with smooth scales and angles are smooth. -/
theorem contDiff_diagonal_mul_planeTurn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → Fin d → ℝ} (hw : ∀ k, ContDiff ℝ ∞ fun p => w p k) {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (i j : Fin d) : ContDiff ℝ ∞ fun p =>
      (Matrix.diagonal (fun k => Real.exp (w p k)) * planeTurn κ ς (θ p)) i j := by
  refine contDiff_mul_entries (fun i j => ?_) (fun i j => (contDiff_planeTurn i j).comp hθ) i j
  by_cases h : i = j
  · subst h
    simpa using (hw i).exp
  · simpa [Matrix.diagonal_apply_ne _ h] using contDiff_const

end PlaneTurn

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Circle → S} {κ ς : Fin d}

/-- Frames of two tori at a common point, read on the same tuple. -/
theorem torusFrame_eq_of_perm {σ τ : Fin d → Circle} {ρ : Equiv.Perm (Fin d)}
    (hρ : (fun k => b k (τ k)) = (fun k => a k (σ k)) ∘ ρ) {M N : Matrix (Fin d) (Fin d) ℝ}
    {v w : Fin d → ℂ}
    (h : ∀ k, (M.map fun r : ℝ => (r : ℂ)).mulVec v (ρ k) * velocity (a (ρ k)) (σ (ρ k)) =
      (N.map fun r : ℝ => (r : ℂ)).mulVec w k * velocity (b k) (τ k)) :
    torusFrame a σ M v = torusFrame b τ N w := by
  rw [torusFrame_apply, torusFrame_apply, torusVector, torusVector, hρ,
    ← quotientDeriv_comp_perm (SymmetricProductSpace.contMDiff_mk.mdifferentiable one_ne_zero)
      SymmetricProductSpace.mk_eq_mk_iff _ ρ]
  exact congrArg _ (funext h)

/-- Scales and directions of two families in which the circles `κ` and `ς` of the one cross those
of the other in all four pairs, and every other circle crosses only its partner. -/
structure SlideTurns (a b : Fin d → Circle → S) (κ ς : Fin d) where
  /-- The logarithms of the scales of the velocities below. -/
  lower : Fin d → Circle → ℝ
  /-- The logarithms of the scales of the velocities above. -/
  upper : Fin d → Circle → ℝ
  /-- The directions of the circles below. -/
  direction : Fin d → Circle → ℝ
  /-- A function on the circle `b ς` that tells the circle below at a common point. -/
  exchange : Circle → ℝ
  ne : κ ≠ ς
  contDiff_lower : ∀ k, ContDiff ℝ ∞ fun θ : ℝ => lower k (Circle.exp θ)
  contDiff_upper : ∀ k, ContDiff ℝ ∞ fun θ : ℝ => upper k (Circle.exp θ)
  contDiff_direction : ∀ k, ContDiff ℝ ∞ fun θ : ℝ => direction k (Circle.exp θ)
  contDiff_exchange : ContDiff ℝ ∞ fun θ : ℝ => exchange (Circle.exp θ)
  eq_or : ∀ j k s t, a j s = b k t → j = k ∨ (j = κ ∨ j = ς) ∧ (k = κ ∨ k = ς)
  direction_eq_or : ∀ j k s t, (j = κ ∨ j = ς) → (k = κ ∨ k = ς) → a j s = b k t →
    direction j s = 1 ∨ direction j s = -1
  velocity_eq : ∀ j k s t, (j = κ ∨ j = ς) → (k = κ ∨ k = ς) → a j s = b k t →
    Real.exp (lower j s) * velocity (a j) s =
      Complex.I * direction j s * (Real.exp (upper k t) * velocity (b k) t)
  norm_eq : ∀ k s t, k ≠ κ → k ≠ ς → a k s = b k t →
    Real.exp (lower k s) * ‖velocity (a k) s‖ = Real.exp (upper k t) * ‖velocity (b k) t‖
  exchange_kept : ∀ s t, a κ s = b ς t → exchange t = 1
  exchange_old : ∀ s t, a ς s = b ς t → exchange t = 0

namespace SlideTurns

variable (T : SlideTurns a b κ ς)

/-- The matrices below. -/
def lowerMatrix (t : ℝ) (σ : Fin d → Circle) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun k => Real.exp (T.lower k (σ k))) *
    planeTurn κ ς (t * (π / 4) * (T.direction κ (σ κ) * T.direction ς (σ ς)))

/-- The matrices above. -/
def upperMatrix (t : ℝ) (σ : Fin d → Circle) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun k => Real.exp (T.upper k (σ k))) *
    planeTurn κ ς (t * (π / 4) + (1 - t) * (π / 2) * T.exchange (σ ς))

/-- The angles at the common points. -/
def angle (x : SymmetricProductSpace S d) (k : Fin d) : ℝ :=
  if k = κ then T.direction κ (torusParam a x κ) * (π / 2)
  else if k = ς then
    (1 - 2 * T.exchange (torusParam b x ς)) * T.direction ς (torusParam a x ς) * (π / 2)
  else Complex.arg (velocity (a k) (torusParam a x k) / velocity (b k) (torusParam b x k))

/-- The circles through the points of a common point of the tori. -/
theorem exists_perm (ha : IsCurveFamily a) (hb : IsCurveFamily b) {x : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) : ∃ ρ : Equiv.Perm (Fin d),
      (fun k => b k (torusParam b x k)) = (fun k => a k (torusParam a x k)) ∘ ρ ∧
      (∀ k, k ≠ κ → k ≠ ς → ρ k = k) ∧
      (ρ κ = κ ∧ ρ ς = ς ∧ T.exchange (torusParam b x ς) = 0 ∨
        ρ κ = ς ∧ ρ ς = κ ∧ T.exchange (torusParam b x ς) = 1) := by
  obtain ⟨ρ, hρ⟩ := (SymmetricProductSpace.mk_eq_mk_iff (fun k => a k (torusParam a x k))
    fun k => b k (torusParam b x k)).1 ((mk_torusParam ha hx.1).trans (mk_torusParam hb hx.2).symm)
  have h (k : Fin d) : a (ρ k) (torusParam a x (ρ k)) = b k (torusParam b x k) :=
    (congrFun hρ k).symm
  have hne := T.ne
  have hκ : ρ κ = κ ∨ ρ κ = ς := (T.eq_or _ _ _ _ (h κ)).elim .inl fun h => h.1
  have hς : ρ ς = κ ∨ ρ ς = ς := (T.eq_or _ _ _ _ (h ς)).elim .inr fun h => h.1
  refine ⟨ρ, hρ, fun k h1 h2 => (T.eq_or _ _ _ _ (h k)).resolve_right fun h3 =>
    h3.2.elim h1 h2, ?_⟩
  have hinj : ρ κ ≠ ρ ς := ρ.injective.ne hne
  rcases hκ with e | e <;> rcases hς with e' | e'
  · exact absurd (e.trans e'.symm) hinj
  · refine .inl ⟨e, e', T.exchange_old (torusParam a x ς) _ ?_⟩
    have h1 := h ς
    rwa [e'] at h1
  · refine .inr ⟨e, e', T.exchange_kept (torusParam a x κ) _ ?_⟩
    have h1 := h ς
    rwa [e'] at h1
  · exact absurd (e.trans e'.symm) hinj

/-- The directions at a common point of the tori are signs. -/
theorem direction_torusParam (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    {x : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) :
    (T.direction κ (torusParam a x κ) = 1 ∨ T.direction κ (torusParam a x κ) = -1) ∧
      (T.direction ς (torusParam a x ς) = 1 ∨ T.direction ς (torusParam a x ς) = -1) := by
  obtain ⟨ρ, hρ, -, h | h⟩ := T.exists_perm ha hb hx
  · have h1 := (congrFun hρ κ).symm
    have h2 := (congrFun hρ ς).symm
    simp only [Function.comp_apply, h.1, h.2.1] at h1 h2
    exact ⟨T.direction_eq_or _ _ _ _ (.inl rfl) (.inl rfl) h1,
      T.direction_eq_or _ _ _ _ (.inr rfl) (.inr rfl) h2⟩
  · have h1 := (congrFun hρ ς).symm
    have h2 := (congrFun hρ κ).symm
    simp only [Function.comp_apply, h.1, h.2.1] at h1 h2
    exact ⟨T.direction_eq_or _ _ _ _ (.inl rfl) (.inr rfl) h1,
      T.direction_eq_or _ _ _ _ (.inr rfl) (.inl rfl) h2⟩

/-- The turning frames. -/
def frames (ha : IsSmoothFamily a) (hb : IsSmoothFamily b) (hab : Crosses a b) :
    TurningFrames a b where
  lower := T.lowerMatrix
  upper := T.upperMatrix
  angle := T.angle
  contDiff_lower := contDiff_diagonal_mul_planeTurn
    (fun k => (T.contDiff_lower k).comp ((contDiff_apply ℝ ℝ k).comp contDiff_snd))
    ((contDiff_fst.mul contDiff_const).mul
      (((T.contDiff_direction κ).comp ((contDiff_apply ℝ ℝ κ).comp contDiff_snd)).mul
        ((T.contDiff_direction ς).comp ((contDiff_apply ℝ ℝ ς).comp contDiff_snd))))
  contDiff_upper := contDiff_diagonal_mul_planeTurn
    (fun k => (T.contDiff_upper k).comp ((contDiff_apply ℝ ℝ k).comp contDiff_snd))
    ((contDiff_fst.mul contDiff_const).add (((contDiff_const.sub contDiff_fst).mul
      contDiff_const).mul (T.contDiff_exchange.comp ((contDiff_apply ℝ ℝ ς).comp contDiff_snd))))
  det_lower_ne_zero t σ := det_diagonal_mul_planeTurn_ne_zero T.ne _ _
  det_upper_ne_zero t σ := det_diagonal_mul_planeTurn_ne_zero T.ne _ _
  isGeneric x hx := by
    have hhalf {c : ℝ} (hc : c = 1 ∨ c = -1) (n : ℤ) : c * (π / 2) ≠ n * π := fun h => by
      have h1 : c = 2 * n := by
        have := Real.pi_ne_zero
        field_simp at h
        linear_combination h
      have h2 : (1 : ℤ) = 2 * n ∨ (-1 : ℤ) = 2 * n := by
        rcases hc with rfl | rfl
        exacts [.inl (by exact_mod_cast h1), .inr (by exact_mod_cast h1)]
      omega
    obtain ⟨hκ, hς⟩ := T.direction_torusParam ha.1 hb.1 hx
    obtain ⟨ρ, hρ, hfix, he⟩ := T.exists_perm ha.1 hb.1 hx
    intro k n h
    unfold angle at h
    split_ifs at h with h1 h2
    · exact hhalf hκ n h
    · refine hhalf ?_ n h
      rcases he with he | he <;> rcases hς with e | e <;> rw [he.2.2, e] <;> norm_num
    · have h3 : a k (torusParam a x k) = b k (torusParam b x k) := by
        have := congrFun hρ k
        rw [Function.comp_apply, hfix k h1 h2] at this
        exact this.symm
      refine (Index.im_div_ne_zero (hab k k _ _ h3)).1 ?_
      rw [← Complex.norm_mul_sin_arg, h, Real.sin_int_mul_pi, mul_zero]
  rotation t x hx v := by
    obtain ⟨hκ, hς⟩ := T.direction_torusParam ha.1 hb.1 hx
    obtain ⟨ρ, hρ, hfix, he⟩ := T.exists_perm ha.1 hb.1 hx
    have hexp {c : ℝ} (hc : c = 1 ∨ c = -1) :
        Complex.exp (((c * (π / 2) : ℝ) : ℂ) * Complex.I) = c * Complex.I := by
      rcases hc with rfl | rfl
      · simp
      · simp [Complex.exp_neg]
    refine torusFrame_eq_of_perm hρ fun k => ?_
    rw [lowerMatrix, upperMatrix, diagonal_mul_planeTurn_mulVec T.ne,
      diagonal_mul_planeTurn_mulVec T.ne]
    simp only [TR.endRotation_apply, angle, if_pos, if_neg T.ne.symm, Complex.ofReal_one, mul_one]
    have h1 := (congrFun hρ k).symm
    rw [Function.comp_apply] at h1
    -- the cosine and the sine of the two angles
    set c := T.direction κ (torusParam a x κ)
    set e := T.direction ς (torusParam a x ς)
    have hcos : Real.cos (t * (π / 4) * (c * e)) = Real.cos (t * (π / 4)) := by
      rcases hκ with h | h <;> rcases hς with h' | h' <;> simp [h, h']
    have hsin : Real.sin (t * (π / 4) * (c * e)) = c * e * Real.sin (t * (π / 4)) := by
      rcases hκ with h | h <;> rcases hς with h' | h' <;> simp [h, h']
    have hc2 : (c : ℂ) * c = 1 := by rcases hκ with h | h <;> simp [h]
    have he2 : (e : ℂ) * e = 1 := by rcases hς with h | h <;> simp [h]
    have hturn : t * (π / 4) + (1 - t) * (π / 2) = π / 2 - t * (π / 4) := by ring
    have hneg : (1 - 2) * e = 1 ∨ (1 - 2) * e = -1 := by rcases hς with h | h <;> norm_num [h]
    by_cases hk : k = κ
    · subst hk
      rcases he with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · rw [e1] at h1 ⊢
        have h2 := T.velocity_eq _ _ _ _ (.inl rfl) (.inl rfl) h1
        simp only [e3, mul_zero, add_zero, sub_zero, one_mul, hexp hκ, hexp hς, if_pos, hcos, hsin]
        push_cast at h2 ⊢
        linear_combination (Complex.cos (t * (π / 4)) * v k -
          c * e * Complex.sin (t * (π / 4)) * v ς) * h2 - (Complex.I *
            (Complex.exp (T.upper k (torusParam b x k)) * velocity (b k) (torusParam b x k)) * e *
              Complex.sin (t * (π / 4)) * v ς) * hc2
      · rw [e1] at h1 ⊢
        have h2 := T.velocity_eq _ _ _ _ (.inr rfl) (.inl rfl) h1
        simp only [e3, mul_one, hexp hκ, hexp hneg, if_pos, if_neg T.ne.symm, hcos, hsin, hturn,
          Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
        push_cast at h2 ⊢
        linear_combination (c * e * Complex.sin (t * (π / 4)) * v k +
          Complex.cos (t * (π / 4)) * v ς) * h2 + (Complex.I *
            (Complex.exp (T.upper k (torusParam b x k)) * velocity (b k) (torusParam b x k)) * c *
              Complex.sin (t * (π / 4)) * v k) * he2
    · by_cases hk' : k = ς
      · subst hk'
        rcases he with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
        · rw [e2] at h1 ⊢
          have h2 := T.velocity_eq _ _ _ _ (.inr rfl) (.inr rfl) h1
          simp only [e3, mul_zero, add_zero, sub_zero, one_mul, hexp hκ, hexp hς, if_pos,
            if_neg T.ne.symm, hcos, hsin]
          push_cast at h2 ⊢
          linear_combination (c * e * Complex.sin (t * (π / 4)) * v κ +
            Complex.cos (t * (π / 4)) * v k) * h2 + (Complex.I *
              (Complex.exp (T.upper k (torusParam b x k)) * velocity (b k) (torusParam b x k)) * c *
                Complex.sin (t * (π / 4)) * v κ) * he2
        · rw [e2] at h1 ⊢
          have h2 := T.velocity_eq _ _ _ _ (.inl rfl) (.inr rfl) h1
          simp only [e3, mul_one, hexp hκ, hexp hneg, if_pos, if_neg T.ne.symm, hcos, hsin, hturn,
            Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
          push_cast at h2 ⊢
          linear_combination (Complex.cos (t * (π / 4)) * v κ -
            c * e * Complex.sin (t * (π / 4)) * v k) * h2 - (Complex.I *
              (Complex.exp (T.upper k (torusParam b x k)) * velocity (b k) (torusParam b x k)) * e *
                Complex.sin (t * (π / 4)) * v k) * hc2
      · rw [hfix k hk hk'] at h1 ⊢
        simp only [if_neg hk, if_neg hk']
        have h2 := T.norm_eq k _ _ hk hk' h1
        have hb0 := hb.1.velocity_ne_zero k (torusParam b x k)
        have h3 := Complex.norm_mul_exp_arg_mul_I
          (velocity (a k) (torusParam a x k) / velocity (b k) (torusParam b x k))
        have ha0 : (‖velocity (a k) (torusParam a x k)‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (ha.1.velocity_ne_zero k _))
        have hb1 : (‖velocity (b k) (torusParam b x k)‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hb0)
        rw [eq_div_iff hb0, norm_div, Complex.ofReal_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
          div_eq_iff hb1] at h3
        have h4 := congrArg Complex.ofReal h2
        push_cast at h4
        push_cast
        refine mul_left_cancel₀ ha0 ?_
        linear_combination (v k * velocity (a k) (torusParam a x k)) * h4 -
          (Complex.exp (T.upper k (torusParam b x k)) * v k) * h3

/-- The frames are coordinate frames. -/
theorem isCoordinateFrame [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]
    (ha : IsSmoothFamily a) (hb : IsSmoothFamily b) (hab : Crosses a b) (t : ℝ) :
    IsCoordinateFrame (torus (range ∘ a)) ((T.frames ha hb hab).tori ha hb t).frameα ∧
      IsCoordinateFrame (torus (range ∘ b)) ((T.frames ha hb hab).tori ha hb t).frameβ := by
  have key {c : Fin d → Circle → S} (hc : IsSmoothFamily c) {w : Fin d → Circle → ℝ}
      (hw : ∀ k, ContDiff ℝ ∞ fun θ : ℝ => w k (Circle.exp θ)) {θ : (Fin d → Circle) → ℝ}
      (hθ : ContDiff ℝ ∞ fun φ : Fin d → ℝ => θ fun k => Circle.exp (φ k))
      {f : SymmetricProductSpace S d → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
      (hf : ∀ σ, f (SymmetricProductSpace.mk fun k => c k (σ k)) = torusFrame c σ
        (Matrix.diagonal (fun k => Real.exp (w k (σ k))) * planeTurn κ ς (θ σ))) :
      IsCoordinateFrame (torus (range ∘ c)) f :=
    ⟨c, hc.1, hc.2, rfl, fun s σ => Matrix.diagonal (fun k => Real.exp (s * w k (σ k))) *
        planeTurn κ ς (s * θ σ), contDiff_diagonal_mul_planeTurn
          (fun k => contDiff_fst.mul ((hw k).comp ((contDiff_apply ℝ ℝ k).comp contDiff_snd)))
          (contDiff_fst.mul (hθ.comp contDiff_snd)),
      fun s σ => det_diagonal_mul_planeTurn_ne_zero T.ne _ _, fun σ σ' => by simp,
      fun σ => by simp only [one_mul]; exact hf σ⟩
  refine ⟨key ha T.contDiff_lower (θ := fun σ => t * (π / 4) *
      (T.direction κ (σ κ) * T.direction ς (σ ς))) ?_ fun σ => ?_,
    key hb T.contDiff_upper (θ := fun σ => t * (π / 4) + (1 - t) * (π / 2) * T.exchange (σ ς))
      ?_ fun σ => ?_⟩
  · exact contDiff_const.mul (((T.contDiff_direction κ).comp (contDiff_apply ℝ ℝ κ)).mul
      ((T.contDiff_direction ς).comp (contDiff_apply ℝ ℝ ς)))
  · rw [TurningFrames.tori_frameα, torusParam_apply ha.1]
    rfl
  · exact contDiff_const.add (contDiff_const.mul
      (T.contDiff_exchange.comp (contDiff_apply ℝ ℝ ς)))
  · rw [TurningFrames.tori_frameβ, torusParam_apply hb.1]
    rfl

end SlideTurns

end RefinedNotions.SignedNaturality

end
