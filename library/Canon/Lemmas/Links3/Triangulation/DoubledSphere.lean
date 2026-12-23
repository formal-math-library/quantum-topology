/-
The three-sphere glued from two tetrahedra.
-/
import Canon.TuraevViro.GluedTetrahedra
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The three-sphere as the double of a tetrahedron

Two tetrahedra glued along all four sides by the identity of the vertices make up the three-sphere:
each of them fills one of the hemispheres on which the last coordinate has a constant sign.

## Main definition

* `Published3.DoubledSphere.homeomorph`: the homeomorphism from the glued space onto the unit sphere
  of `ℝ⁴`.
-/

noncomputable section

open Set TuraevViro

namespace Published3.DoubledSphere

/-- The double of the tetrahedron. -/
abbrev Space : Type :=
  GluedSpace (Equiv.prodComm (Fin 4) Bool) (fun _ => 1) fun _ _ => False

/-- The points of the two tetrahedra before the gluing. -/
abbrev Piece : Type :=
  Σ _ : Bool, truncatedTetrahedron fun _ : Fin 4 => False

/-- The sign of the last coordinate on the two tetrahedra. -/
def sign (b : Bool) : ℝ := if b then -1 else 1

/-- The vector of `ℝ⁴` attached to a point of one of the tetrahedra. -/
def vector (b : Bool) (x : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x 0 - x 2, x 1 - x 3, min (x 1) (x 3) - min (x 0) (x 2),
    sign b * min (min (x 1) (x 3)) (min (x 0) (x 2))]

/-- A homogeneous function on `ℝ⁴` that is `1` on the vectors of the points of the tetrahedra. -/
def size (v : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  |v 0| + |v 1| + 2 * (|v 2| + 2 * |v 3|)

/-- The size is positively homogeneous. -/
theorem size_smul {c : ℝ} (hc : 0 ≤ c) (v : EuclideanSpace ℝ (Fin 4)) :
    size (c • v) = c * size v := by
  simp only [size, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
  ring

/-- The sum of two numbers is their distance and twice the smaller one. -/
theorem abs_sub_add_two_mul_min (a b : ℝ) : |a - b| + 2 * min a b = a + b := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (by linarith), min_eq_left h]; ring
  · rw [abs_of_nonneg (by linarith), min_eq_right h]; ring

/-- Two numbers are determined by their difference and the smaller one. -/
theorem eq_of_sub_eq_of_min_eq {a b a' b' : ℝ} (h : a - b = a' - b') (h' : min a b = min a' b') :
    a = a' ∧ b = b' := by
  have e := abs_sub_add_two_mul_min a b
  have e' := abs_sub_add_two_mul_min a' b'
  rw [h, h'] at e
  constructor <;> linarith

/-- The numbers `max a 0 + b` and `max (-a) 0 + b` have the difference `a`. -/
theorem max_add_sub_max_add (a b : ℝ) : max a 0 + b - (max (-a) 0 + b) = a := by
  rw [add_sub_add_right_eq_sub, max_zero_sub_max_neg_zero_eq_self]

/-- The smaller of the numbers `max a 0 + b` and `max (-a) 0 + b` is `b`. -/
theorem min_max_add_max_add (a b : ℝ) : min (max a 0 + b) (max (-a) 0 + b) = b := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha, zero_add]
    exact min_eq_left (le_add_of_nonneg_left (le_max_right _ _))
  · rw [max_eq_right (neg_nonpos.2 ha), zero_add]
    exact min_eq_right (le_add_of_nonneg_left (le_max_right _ _))

/-- A sign does not change the absolute value. -/
theorem abs_sign_mul (b : Bool) {a : ℝ} (ha : 0 ≤ a) : |sign b * a| = a := by
  cases b <;> simp [sign, abs_of_nonneg ha]

/-- A number that is equal to its negative vanishes. -/
theorem eq_zero_of_sign_mul_eq {b b' : Bool} (hb : b ≠ b') {a : ℝ}
    (h : sign b * a = sign b' * a) : a = 0 := by
  cases b <;> cases b' <;> simp only [sign] at h <;> first | exact absurd rfl hb | norm_num at h
  all_goals linarith

/-- The smallest barycentric coordinate is not negative. -/
theorem min_nonneg {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    0 ≤ min (min (x 1) (x 3)) (min (x 0) (x 2)) :=
  le_min (le_min (hx.1 1) (hx.1 3)) (le_min (hx.1 0) (hx.1 2))

/-- The vectors of the points of the tetrahedra have size one. -/
theorem size_vector (b : Bool) {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    size (vector b x) = 1 := by
  have hs := hx.2
  rw [Fin.sum_univ_four] at hs
  have e := abs_sub_add_two_mul_min (x 0) (x 2)
  have e' := abs_sub_add_two_mul_min (x 1) (x 3)
  have e'' := abs_sub_add_two_mul_min (min (x 1) (x 3)) (min (x 0) (x 2))
  change |x 0 - x 2| + |x 1 - x 3| + 2 * (|min (x 1) (x 3) - min (x 0) (x 2)| +
    2 * |sign b * min (min (x 1) (x 3)) (min (x 0) (x 2))|) = 1
  rw [abs_sign_mul b (min_nonneg hx)]
  linarith

/-- The vector of a point is not zero. -/
theorem vector_ne_zero (b : Bool) {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    vector b x ≠ 0 := by
  intro h
  have := size_vector b hx
  rw [h] at this
  simp [size] at this

/-- Two points have the same vector when they agree and lie in the same tetrahedron or on a side. -/
theorem vector_eq_iff {b b' : Bool} {x y : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4))
    (hy : y ∈ stdSimplex ℝ (Fin 4)) :
    vector b x = vector b' y ↔ x = y ∧ (b = b' ∨ ∃ a, x a = 0) := by
  constructor
  · intro h
    have h0 : x 0 - x 2 = y 0 - y 2 := congrArg (fun v => v 0) h
    have h1 : x 1 - x 3 = y 1 - y 3 := congrArg (fun v => v 1) h
    have h2 : min (x 1) (x 3) - min (x 0) (x 2) = min (y 1) (y 3) - min (y 0) (y 2) :=
      congrArg (fun v => v 2) h
    have h3 : sign b * min (min (x 1) (x 3)) (min (x 0) (x 2)) =
        sign b' * min (min (y 1) (y 3)) (min (y 0) (y 2)) := congrArg (fun v => v 3) h
    have h4 := congrArg abs h3
    rw [abs_sign_mul b (min_nonneg hx), abs_sign_mul b' (min_nonneg hy)] at h4
    obtain ⟨e, e'⟩ := eq_of_sub_eq_of_min_eq h2 h4
    obtain ⟨e0, e2⟩ := eq_of_sub_eq_of_min_eq h0 e'
    obtain ⟨e1, e3⟩ := eq_of_sub_eq_of_min_eq h1 e
    have exy : x = y := by
      funext i
      fin_cases i
      exacts [e0, e1, e2, e3]
    subst exy
    refine ⟨rfl, or_iff_not_imp_left.2 fun hb => ?_⟩
    have hz := eq_zero_of_sign_mul_eq hb h3
    rcases min_choice (min (x 1) (x 3)) (min (x 0) (x 2)) with h' | h' <;> rw [h'] at hz
    · rcases min_choice (x 1) (x 3) with h'' | h'' <;> rw [h''] at hz
      exacts [⟨1, hz⟩, ⟨3, hz⟩]
    · rcases min_choice (x 0) (x 2) with h'' | h'' <;> rw [h''] at hz
      exacts [⟨0, hz⟩, ⟨2, hz⟩]
  · rintro ⟨rfl, rfl | ⟨a, ha⟩⟩
    · rfl
    · have hz : min (min (x 1) (x 3)) (min (x 0) (x 2)) = 0 := by
        refine le_antisymm ?_ (min_nonneg hx)
        rw [← ha]
        fin_cases a
        exacts [(min_le_right _ _).trans (min_le_left _ _),
          (min_le_left _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
          (min_le_left _ _).trans (min_le_right _ _)]
      rw [vector, vector, hz, mul_zero, mul_zero]

/-- Every vector of size one comes from a point of one of the tetrahedra. -/
theorem exists_vector_eq {v : EuclideanSpace ℝ (Fin 4)} (h : size v = 1) :
    ∃ b, ∃ x ∈ stdSimplex ℝ (Fin 4), vector b x = v := by
  obtain ⟨b, hb⟩ : ∃ b, sign b * |v 3| = v 3 := by
    rcases le_total 0 (v 3) with hv | hv
    · exact ⟨false, by simp [sign, abs_of_nonneg hv]⟩
    · exact ⟨true, by simp [sign, abs_of_nonpos hv]⟩
  have hp : 0 ≤ max (v 2) 0 + |v 3| := add_nonneg (le_max_right _ _) (abs_nonneg _)
  have hq : 0 ≤ max (-v 2) 0 + |v 3| := add_nonneg (le_max_right _ _) (abs_nonneg _)
  refine ⟨b, ![max (v 0) 0 + (max (-v 2) 0 + |v 3|), max (v 1) 0 + (max (v 2) 0 + |v 3|),
    max (-v 0) 0 + (max (-v 2) 0 + |v 3|), max (-v 1) 0 + (max (v 2) 0 + |v 3|)],
    ⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    exacts [add_nonneg (le_max_right _ _) hq, add_nonneg (le_max_right _ _) hp,
      add_nonneg (le_max_right _ _) hq, add_nonneg (le_max_right _ _) hp]
  · rw [size, ← max_zero_add_max_neg_zero_eq_abs_self (v 0),
      ← max_zero_add_max_neg_zero_eq_abs_self (v 1),
      ← max_zero_add_max_neg_zero_eq_abs_self (v 2)] at h
    rw [Fin.sum_univ_four]
    change max (v 0) 0 + (max (-v 2) 0 + |v 3|) + (max (v 1) 0 + (max (v 2) 0 + |v 3|)) +
      (max (-v 0) 0 + (max (-v 2) 0 + |v 3|)) + (max (-v 1) 0 + (max (v 2) 0 + |v 3|)) = 1
    linarith
  · ext i
    fin_cases i
    · exact max_add_sub_max_add _ _
    · exact max_add_sub_max_add _ _
    · change min (max (v 1) 0 + (max (v 2) 0 + |v 3|)) (max (-v 1) 0 + (max (v 2) 0 + |v 3|)) -
        min (max (v 0) 0 + (max (-v 2) 0 + |v 3|)) (max (-v 0) 0 + (max (-v 2) 0 + |v 3|)) = v 2
      rw [min_max_add_max_add, min_max_add_max_add, max_add_sub_max_add]
    · change sign b * min
        (min (max (v 1) 0 + (max (v 2) 0 + |v 3|)) (max (-v 1) 0 + (max (v 2) 0 + |v 3|)))
        (min (max (v 0) 0 + (max (-v 2) 0 + |v 3|)) (max (-v 0) 0 + (max (-v 2) 0 + |v 3|))) = v 3
      rw [min_max_add_max_add, min_max_add_max_add, min_max_add_max_add, hb]

/-- The map from the two tetrahedra to the sphere. -/
def toSphere (p : Piece) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨‖vector p.1 p.2‖⁻¹ • vector p.1 p.2, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (vector_ne_zero p.1 p.2.2.1))]⟩

/-- Two points have the same image on the sphere exactly when they have the same vector. -/
theorem toSphere_eq_iff (p q : Piece) :
    toSphere p = toSphere q ↔ vector p.1 p.2 = vector q.1 q.2 := by
  constructor
  · intro h
    have e : ‖vector p.1 p.2‖⁻¹ • vector p.1 p.2 = ‖vector q.1 q.2‖⁻¹ • vector q.1 q.2 :=
      congrArg Subtype.val h
    have hs := congrArg size e
    rw [size_smul (by positivity), size_smul (by positivity), size_vector _ p.2.2.1,
      size_vector _ q.2.2.1, mul_one, mul_one] at hs
    rw [← hs] at e
    exact smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.2 (vector_ne_zero _ p.2.2.1))) e
  · intro h
    exact Subtype.ext (by simp only [toSphere, h])

/-- Two points are glued exactly when they have the same image on the sphere. -/
theorem mk_eq_mk_iff (p q : Piece) :
    (Quot.mk _ p : Space) = Quot.mk _ q ↔ toSphere p = toSphere q := by
  rw [toSphere_eq_iff, vector_eq_iff p.2.2.1 q.2.2.1]
  have hs : ∀ p q : Piece, GlueStep (Equiv.prodComm (Fin 4) Bool) (fun _ => 1) (fun _ _ => False)
      p q ↔ p.1 = false ∧ q.1 = true ∧ (p.2 : Fin 4 → ℝ) = q.2 ∧ ∃ a, (p.2 : Fin 4 → ℝ) a = 0 :=
    fun p q => ⟨fun ⟨f, h, h0, h', e⟩ => ⟨h, h', e.symm, f, h0⟩,
      fun ⟨h, h', e, f, h0⟩ => ⟨f, h, h0, h', e.symm⟩⟩
  constructor
  · intro h
    have hg := Quot.eqvGen_exact h
    clear h
    induction hg with
    | rel p q h =>
      obtain ⟨-, -, e, h⟩ := (hs p q).1 h
      exact ⟨e, Or.inr h⟩
    | refl p => exact ⟨rfl, Or.inl rfl⟩
    | symm p q _ ih =>
      obtain ⟨e, h⟩ := ih
      exact ⟨e.symm, h.imp Eq.symm fun h => e ▸ h⟩
    | trans p q r _ _ ih₁ ih₂ =>
      obtain ⟨e, h⟩ := ih₁
      obtain ⟨e', h'⟩ := ih₂
      refine ⟨e.trans e', ?_⟩
      rcases h with h | h
      · rcases h' with h' | h'
        exacts [Or.inl (h.trans h'), Or.inr (e ▸ h')]
      · exact Or.inr h
  · obtain ⟨b, x⟩ := p
    obtain ⟨b', y⟩ := q
    rintro ⟨e, h⟩
    obtain rfl : x = y := Subtype.ext e
    rcases h with rfl | h
    · rfl
    · cases b <;> cases b'
      · rfl
      · exact Quot.sound ((hs _ _).2 ⟨rfl, rfl, rfl, h⟩)
      · exact (Quot.sound ((hs ⟨false, x⟩ ⟨true, x⟩).2 ⟨rfl, rfl, rfl, h⟩)).symm
      · rfl

/-- The two tetrahedra cover the sphere. -/
theorem toSphere_surjective : Function.Surjective toSphere := by
  intro s
  have hs : s.1 ≠ 0 := fun h => by simpa [h] using s.2
  have hpos : 0 < size s.1 := by
    refine lt_of_le_of_ne (by unfold size; positivity) fun h => hs ?_
    have h0 := abs_nonneg (s.1 0)
    have h1 := abs_nonneg (s.1 1)
    have h2 := abs_nonneg (s.1 2)
    have h3 := abs_nonneg (s.1 3)
    unfold size at h
    have z0 : s.1 0 = 0 := abs_eq_zero.1 (by linarith)
    have z1 : s.1 1 = 0 := abs_eq_zero.1 (by linarith)
    have z2 : s.1 2 = 0 := abs_eq_zero.1 (by linarith)
    have z3 : s.1 3 = 0 := abs_eq_zero.1 (by linarith)
    ext i
    fin_cases i
    exacts [z0, z1, z2, z3]
  have hc : 0 ≤ (size s.1)⁻¹ := by positivity
  obtain ⟨b, x, hx, hv⟩ := exists_vector_eq (v := (size s.1)⁻¹ • s.1)
    (by rw [size_smul hc, inv_mul_cancel₀ hpos.ne'])
  refine ⟨⟨b, x, hx, fun _ h => h.elim⟩, Subtype.ext ?_⟩
  change ‖vector b x‖⁻¹ • vector b x = s.1
  have hnorm : ‖s.1‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
  rw [hv, norm_smul, hnorm, mul_one, Real.norm_of_nonneg hc, inv_inv, smul_smul,
    mul_inv_cancel₀ hpos.ne', one_smul]

/-- The map to the sphere is continuous. -/
theorem continuous_toSphere : Continuous toSphere := by
  have hv : Continuous fun p : Piece => vector p.1 p.2 := by
    refine continuous_sigma fun b => ?_
    have hc : ∀ i, Continuous fun x : truncatedTetrahedron fun _ : Fin 4 => False =>
      (x : Fin 4 → ℝ) i := fun i => (continuous_apply i).comp continuous_subtype_val
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (hc 0).sub (hc 2)
    · exact (hc 1).sub (hc 3)
    · exact ((hc 1).min (hc 3)).sub ((hc 0).min (hc 2))
    · exact (((hc 1).min (hc 3)).min ((hc 0).min (hc 2))).const_mul (sign b)
  exact Continuous.subtype_mk ((hv.norm.inv₀ fun p => norm_ne_zero_iff.2
    (vector_ne_zero p.1 p.2.2.1)).smul hv) _

/-- The tetrahedron is compact. -/
theorem compactSpace_tetrahedron : CompactSpace (truncatedTetrahedron fun _ : Fin 4 => False) := by
  have h : truncatedTetrahedron (fun _ : Fin 4 => False) = stdSimplex ℝ (Fin 4) := by
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, fun _ h => h.elim⟩⟩
  exact isCompact_iff_compactSpace.1 (h ▸ isCompact_stdSimplex ℝ (Fin 4))

/-- The **homeomorphism onto the three-sphere** from two tetrahedra glued along all four sides by
the identity of the vertices. -/
def homeomorph : Space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  haveI := compactSpace_tetrahedron
  haveI : CompactSpace Space := Quot.compactSpace
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (Quot.lift toSphere fun p q h => (mk_eq_mk_iff p q).1 (Quot.sound h))
      ⟨fun p q => Quot.induction_on₂ p q fun p q => (mk_eq_mk_iff p q).2,
        fun s => (toSphere_surjective s).imp' (Quot.mk _) fun _ h => h⟩)
    (continuous_quot_lift _ continuous_toSphere)

end Published3.DoubledSphere
