import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Quadratic
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Triangulations

/-!
# The partition values on the triangulations of `5₂`

On the ideal triangulation of either chirality the partition values are the Laplace transform of
the profile, and on the H-triangulation the renormalised ones tend to its value at the origin,
each up to the exponential of one quadratic polynomial of the angles over `ℏ = (b + b⁻¹) ^ (-2)`.

## Main results

* `QuantisationTheory.FiveTwo.IsIdealTriangulation.exists_partitionValue`
* `QuantisationTheory.FiveTwo.IsHTriangulation.exists_partitionValue`
-/

noncomputable section

open MeasureTheory Complex StateIntegral QuantumTeichmuller TuraevViro Filter
open scoped Real Topology

namespace QuantisationTheory.FiveTwo

variable {X : OrderedTriangulation} {s : ℤˣ}

/-- The profile for the sign `s` of the tetrahedra: conjugate for the opposite orientation. -/
def signedProfile (s : ℤˣ) (b : ℂ) (x : ℝ) : ℂ :=
  if s = 1 then waveProfile b x else starRingEnd ℂ (waveProfile b x)

/-- The opposite triangulation has the conjugate partition value. -/
theorem hasPartitionValue_of_reverse {α : X.Shape} {b z : ℂ}
    (h : α.reverse.HasPartitionValue b z) : α.HasPartitionValue b (starRingEnd ℂ z) := by
  have hw : ∀ (t : X.Tet) (x : Fin 4 → ℝ) (a c : ℝ),
      tetrahedralFactor b (X.sign t) a c x =
        starRingEnd ℂ (tetrahedralFactor b (-X.sign t) a c x) := by
    intro t x a c
    rcases Int.units_eq_one_or (X.sign t) with e | e <;>
      simp [tetrahedralFactor, e, show ((-1 : ℤˣ) ≠ 1) by decide]
  have hi : ∀ (ε : ℝ) (x : X.Face → ℝ),
      α.integrand b x * OrderedTriangulation.gaussianDamping ε x =
        starRingEnd ℂ (α.reverse.integrand b x *
          OrderedTriangulation.gaussianDamping (X := X.reverse) ε x) := by
    intro ε x
    rw [map_mul, Complex.conj_ofReal]
    exact congrArg₂ (· * ·) ((Finset.prod_congr rfl fun t _ => hw t _ _ _).trans
      (map_prod (starRingEnd ℂ) _ _).symm) rfl
  obtain ⟨hc, hs, hI, ht, hb⟩ := h
  refine ⟨hc, hs, hI.mono fun ε hε => ?_, ?_, hb⟩
  · exact ((Complex.conjLIE.toContinuousLinearEquiv.integrable_comp_iff).2 hε).congr
      (ae_of_all _ fun x => (hi ε x).symm)
  · refine ((Complex.continuous_conj.tendsto z).comp ht).congr fun ε => ?_
    rw [Function.comp_apply, ← integral_conj]
    exact integral_congr_ae (ae_of_all _ fun x => (hi ε x).symm)

/-- The conversions between `ħ = (b + b⁻¹) ^ (-2)` and the half width. -/
theorem inv_sq_eq {b : ℂ} (hb : IsParameter b) :
    (((b + b⁻¹).re ^ 2)⁻¹ : ℝ) = (4 * halfWidth b ^ 2)⁻¹ ∧
      Real.sqrt (((b + b⁻¹).re ^ 2)⁻¹) = (2 * halfWidth b)⁻¹ := by
  have h := hb.halfWidth_pos
  have e : (b + b⁻¹).re = 2 * halfWidth b := by rw [hb.add_inv_eq, ofReal_re]
  refine ⟨by rw [e]; ring, ?_⟩
  rw [e, ← inv_pow, Real.sqrt_sq (by positivity)]

/-- **The ideal triangulation of the complement of `5₂`.** -/
theorem IsIdealTriangulation.exists_partitionValue {τ : Fin 3 ≃ X.Tet}
    (h : IsIdealTriangulation X τ s) :
    ∃ p : MvPolynomial (X.Tet × Fin 3) ℝ, p.totalDegree ≤ 2 ∧
      ∀ b : ℂ, IsParameter b →
        let ħ : ℝ := ((b + b⁻¹).re ^ 2)⁻¹
        ∀ α : X.Shape, α.IsFullyBalanced →
          Integrable (fun x : ℝ => signedProfile s b x *
            Real.exp (-(x * idealForm τ α.angle) / Real.sqrt ħ)) ∧
          α.HasPartitionValue b
            (Complex.exp (Complex.I *
                (MvPolynomial.eval (fun q => α.angle q.1 q.2) p : ℝ) / ħ) *
              ∫ x : ℝ, signedProfile s b x *
                Real.exp (-(x * idealForm τ α.angle) / Real.sqrt ħ)) := by
  set v : ℝ := if s = 1 then π / 4 else -(π / 4) with hv
  have hA : ∀ k j, HasPolynomialDegree 1 fun x : X.Tet × Fin 3 → ℝ => π⁻¹ * x (τ k, j) := fun k j =>
    (hasPolynomialDegree_apply (τ k, j)).const_mul _
  have hP : HasPolynomialDegree 2 fun x : X.Tet × Fin 3 → ℝ =>
      v * idealPolynomial (fun k => π⁻¹ * x (τ k, 0)) (fun k => π⁻¹ * x (τ k, 2)) := by
    refine HasPolynomialDegree.const_mul v ?_
    have one := hasPolynomialDegree_const (σ := X.Tet × Fin 3) 1 1
    have a0 := hA 0 0
    have a1 := hA 1 0
    have a2 := hA 2 0
    have c0 := hA 0 2
    have c1 := hA 1 2
    simp only [idealPolynomial, sq, div_eq_inv_mul, mul_assoc (2 : ℝ)]
    exact (((((((HasPolynomialDegree.sum_three fun k => ((hA k 0).mul (hA k 2)).add
      ((((hA k 0).sub (hA k 2)).const_mul _).mono (by norm_num))).add
      (hasPolynomialDegree_const 2 _)).sub ((a1.mul c1).const_mul _)).sub
      ((one.sub c1).mul (one.sub c1))).add ((one.sub a2).mul (one.sub a2))).add
      ((a0.sub a2).mul (a0.sub a2))).sub
      (((a0.sub a2).mul (c0.sub ((one.sub a1).sub c1))).const_mul _))
  obtain ⟨p, hp, hpe⟩ := hP
  refine ⟨p, hp, fun b hb => ?_⟩
  intro ħ α hα
  obtain ⟨h1, h2⟩ := h.angle_eq_of_isFullyBalanced hα
  obtain ⟨e, he⟩ := h.exists_faces
  set A : Fin 3 → ℝ := fun k => α.angle (τ k) 0 / π
  set C : Fin 3 → ℝ := fun k => α.angle (τ k) 2 / π
  obtain ⟨hħ, hsq⟩ := inv_sq_eq hb
  have heval : (MvPolynomial.eval (fun q => α.angle q.1 q.2) p : ℝ) = v * idealPolynomial A C := by
    simp only [hpe, A, C, div_eq_inv_mul]
  have hl : ∀ x : ℝ, -(x * idealForm τ α.angle) / Real.sqrt ħ =
      -(2 * π * halfWidth b * idealExponent A C * x) := fun x => by
    have hsum := α.sum_angle (τ 1)
    rw [Fin.sum_univ_three] at hsum
    have e1 : π * idealExponent A C = idealForm τ α.angle := by
      simp only [idealExponent, idealForm, A, C, LinearMap.coe_mk, AddHom.coe_mk]
      field_simp
      linarith
    rw [hsq, div_inv_eq_mul, ← e1]
    ring
  have hħc : ∀ r : ℝ,
      Complex.I * (r : ℂ) / (ħ : ℂ) = 4 * halfWidth b ^ 2 * r * Complex.I := fun r => by
    rw [show ħ = (4 * halfWidth b ^ 2)⁻¹ from hħ]
    push_cast
    rw [div_inv_eq_mul]
    ring
  simp only [heval, hl, hħc]
  rcases Int.units_eq_one_or s with rfl | rfl
  · obtain ⟨hi, hz⟩ := hasPartitionValue_ideal τ e h.sign_eq he α h1 h2 hb
    simp only [signedProfile, if_true, hv]
    refine ⟨hi, ?_⟩
    convert hz using 3
    push_cast
    ring
  · obtain ⟨hi, hz⟩ := hasPartitionValue_ideal (X := X.reverse) τ e
      (fun k => show -X.sign (τ k) = 1 by rw [h.sign_eq]; decide) he α.reverse h1 h2 hb
    simp only [signedProfile, show ((-1 : ℤˣ) = 1) = False by simp, if_false, hv]
    have hc : ∀ x : ℝ, starRingEnd ℂ (waveProfile b x) *
        (Real.exp (-(2 * π * halfWidth b * idealExponent A C * x)) : ℝ) =
        starRingEnd ℂ (waveProfile b x *
          (Real.exp (-(2 * π * halfWidth b * idealExponent A C * x)) : ℝ)) := fun x => by
      rw [map_mul, Complex.conj_ofReal]
    simp only [hc]
    refine ⟨Complex.conjLIE.toContinuousLinearEquiv.integrable_comp_iff.2 hi, ?_⟩
    have hz' : α.HasPartitionValue b (starRingEnd ℂ
        (Complex.exp (π * halfWidth b ^ 2 * idealPolynomial A C * Complex.I) *
          ∫ x : ℝ, waveProfile b x *
            Real.exp (-(2 * π * halfWidth b * idealExponent A C * x)))) :=
      hasPartitionValue_of_reverse hz
    convert hz' using 1
    rw [map_mul, ← integral_conj, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring

open Classical in
/-- **The H-triangulation of `5₂`.** -/
theorem IsHTriangulation.exists_partitionValue {τ : Fin 4 ≃ X.Tet} (h : IsHTriangulation X τ s) :
    ∃ p : MvPolynomial (X.Tet × Fin 3) ℝ, p.totalDegree ≤ 2 ∧
      ∀ b : ℂ, IsParameter b →
        let ħ : ℝ := ((b + b⁻¹).re ^ 2)⁻¹
        let d : X.Edge := X.edge (τ 0) (tetEdge 5)
        let L : Filter X.Shape := comap OrderedTriangulation.Shape.weight
          (𝓝 (Function.update (fun _ : X.Edge => 2 * π) d 0))
        ∃ Z : X.Shape → ℂ, (∀ α : X.Shape, α.HasPartitionValue b (Z α)) ∧
          Tendsto (fun α => Complex.faddeevPhiC b
                (((π - α.weight d : ℝ) : ℂ) / (2 * π * Complex.I * Real.sqrt ħ)) * Z α *
              Complex.exp (-(Complex.I *
                (MvPolynomial.eval (fun q => α.angle q.1 q.2) p : ℝ)) / ħ))
            L (𝓝 (Complex.exp (-(π * Complex.I) / 12) * signedProfile s b 0)) := by
  have hA : ∀ k j, HasPolynomialDegree 1 fun x : X.Tet × Fin 3 → ℝ => π⁻¹ * x (τ k, j) := fun k j =>
    (hasPolynomialDegree_apply (τ k, j)).const_mul _
  have one := hasPolynomialDegree_const (σ := X.Tet × Fin 3) 1 1
  have hP : HasPolynomialDegree 2 fun x : X.Tet × Fin 3 → ℝ =>
      hPolynomial (π⁻¹ * x (τ 0, 0)) (π⁻¹ * x (τ 0, 2)) (fun k => π⁻¹ * x (τ k.succ, 0))
        (fun k => π⁻¹ * x (τ k.succ, 2)) := by
    have a := hA 0 0
    have c := hA 0 2
    have a1 := hA (Fin.succ 1) 0
    have a2 := hA (Fin.succ 2) 0
    have c0 := hA (Fin.succ 0) 2
    have c1 := hA (Fin.succ 1) 2
    have c2 := hA (Fin.succ 2) 2
    simp only [hPolynomial, sq, div_eq_inv_mul, mul_assoc (2 : ℝ)]
    exact ((((((((hasPolynomialDegree_const 2 _).sub ((a.mul c).add
      (((a.sub c).const_mul _).mono (by norm_num)))).sub ((one.sub a).mul (one.sub a))).add
      (HasPolynomialDegree.sum_three fun k => ((hA k.succ 0).mul (hA k.succ 2)).add
        ((((hA k.succ 0).sub (hA k.succ 2)).const_mul _).mono (by norm_num)))).add
      (hasPolynomialDegree_const 2 _)).sub ((a1.mul c1).const_mul _)).sub
      ((one.sub c1).mul (one.sub c1))).add ((a2.sub one).mul (a2.sub one))).sub
      (((a2.sub one).mul ((c0.add ((one.sub a1).sub c1)).sub ((one.sub a2).sub c2))).const_mul _)
  have hQ : HasPolynomialDegree 2 fun x : X.Tet × Fin 3 → ℝ =>
      π / 4 * (1 / 3 - (1 - π⁻¹ * x (τ 0, 0)) * (1 - π⁻¹ * x (τ 0, 0)) -
        hPolynomial (π⁻¹ * x (τ 0, 0)) (π⁻¹ * x (τ 0, 2)) (fun k => π⁻¹ * x (τ k.succ, 0))
          (fun k => π⁻¹ * x (τ k.succ, 2))) :=
    (((hasPolynomialDegree_const 2 _).sub ((one.sub (hA 0 0)).mul (one.sub (hA 0 0)))).sub
      hP).const_mul _
  obtain ⟨p₁, hp₁, hpe₁⟩ := hP.const_mul (π / 4)
  obtain ⟨p₂, hp₂, hpe₂⟩ := hQ
  refine ⟨if s = 1 then p₁ else p₂, by split <;> assumption, fun b hb => ?_⟩
  intro ħ d L
  obtain ⟨e, he⟩ := h.exists_faces
  have : L.IsCountablyGenerated := Filter.comap.isCountablyGenerated _ _
  have hπ := Real.pi_pos
  let a : X.Shape → ℝ := fun α => α.angle (τ 0) 0 / π
  let c : X.Shape → ℝ := fun α => α.angle (τ 0) 2 / π
  let A : X.Shape → Fin 3 → ℝ := fun α k => α.angle (τ k.succ) 0 / π
  let C : X.Shape → Fin 3 → ℝ := fun α k => α.angle (τ k.succ) 2 / π
  have hshape : ∀ α : X.Shape, 0 < a α ∧ a α < 1 ∧ IsShape (A α) (C α) := fun α => by
    have hlt : ∀ t, α.angle t 0 / π + α.angle t 2 / π < 1 := fun t => by
      have := α.sum_angle t
      rw [Fin.sum_univ_three] at this
      rw [← add_div, div_lt_one hπ]
      linarith [α.angle_pos t 1]
    exact ⟨div_pos (α.angle_pos _ _) hπ,
      by linarith [hlt (τ 0), div_pos (α.angle_pos (τ 0) 2) hπ],
      fun k => div_pos (α.angle_pos _ _) hπ, fun k => div_pos (α.angle_pos _ _) hπ,
      fun k => hlt _⟩
  have hL : ∀ q, Tendsto (fun α : X.Shape => α.weight q) L
      (𝓝 (Function.update (fun _ : X.Edge => 2 * π) d 0 q)) := fun q =>
    Tendsto.comp (g := fun w : X.Edge → ℝ => w q)
      ((continuous_apply q).tendsto (Function.update (fun _ : X.Edge => 2 * π) d 0)) tendsto_comap
  obtain ⟨t1, t2, t3⟩ := h.tendsto_deformation hL
  have key := tendsto_renormalised_hValue (L := L) hb (a := a) (c := c) (A := A) (C := C)
    hshape t1 t2 t3
  obtain ⟨hħ, hsq⟩ := inv_sq_eq hb
  have hren : ∀ α : X.Shape, Complex.faddeevPhiC b
      (((π - α.weight d : ℝ) : ℂ) / (2 * π * Complex.I * Real.sqrt ħ)) =
        dilogAt b 0 (a α - 1) := fun α => by
    rw [h.weight_knot, hsq, dilogAt]
    congr 1
    have := hb.halfWidth_pos
    have hne : (halfWidth b : ℂ) ≠ 0 := ofReal_ne_zero.2 this.ne'
    have hπ' : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    simp only [a]
    push_cast
    field_simp
    linear_combination ((π : ℂ) - α.angle (τ 0) 0) * halfWidth b * I_sq
  have hħc : ∀ r : ℝ, -(Complex.I * (r : ℂ)) / (ħ : ℂ) =
      -(4 * halfWidth b ^ 2 * r * Complex.I) := fun r => by
    rw [show ħ = (4 * halfWidth b ^ 2)⁻¹ from hħ]
    push_cast
    rw [div_inv_eq_mul]
    ring
  rcases Int.units_eq_one_or s with rfl | rfl
  · refine ⟨fun α => hValue b (a α) (c α) (A α) (C α), fun α =>
      hasPartitionValue_hTriangulation τ e h.sign_zero h.sign_succ he α hb, ?_⟩
    simp only [signedProfile, if_true, neg_div]
    refine key.congr fun α => ?_
    rw [hren, ← neg_div, hħc, hpe₁]
    congr 2
    simp only [a, c, A, C, div_eq_inv_mul]
    push_cast
    ring
  · refine ⟨fun α => starRingEnd ℂ (hValue b (a α) (c α) (A α) (C α)), fun α =>
      hasPartitionValue_of_reverse (hasPartitionValue_hTriangulation (X := X.reverse) τ e
        (show -X.sign (τ 0) = -1 by rw [h.sign_zero]; decide)
        (fun k => show -X.sign (τ k.succ) = 1 by rw [h.sign_succ]; decide) he α.reverse hb), ?_⟩
    simp only [signedProfile, show ((-1 : ℤˣ) = 1) = False by simp, if_false]
    have hlim := ((Complex.continuous_conj.tendsto _).comp key).const_mul
      (Complex.exp (-(π * Complex.I / 6)))
    rw [map_mul, ← Complex.exp_conj, ← mul_assoc, ← Complex.exp_add] at hlim
    have hcst : -(π * Complex.I / 6) + starRingEnd ℂ (-(π * Complex.I / 12)) =
        -(π * Complex.I) / 12 := by
      simp only [map_neg, map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      ring
    rw [hcst] at hlim
    refine hlim.congr fun α => ?_
    obtain ⟨ha, ha1, -⟩ := hshape α
    have h1a : |a α - 1| < 1 := by rw [abs_lt]; constructor <;> linarith
    have hinv := hb.dilogAt_mul_neg (r := 0) h1a
    rw [neg_zero, neg_sub, ← Complex.exp_add] at hinv
    have hne := hb.dilogAt_ne_zero (r := 0) (show |1 - a α| < 1 by rwa [abs_sub_comm])
    rw [Function.comp_apply, hren, hħc, hpe₂, map_mul, map_mul, hb.conj_dilogAt h1a, neg_sub,
      eq_div_of_mul_eq hne hinv, ← Complex.exp_conj]
    rw [div_eq_mul_inv (Complex.exp _),
      show ∀ u v w x : ℂ, Complex.exp u * (v * w * Complex.exp x) =
        Complex.exp u * Complex.exp x * (v * w) from fun u v w x => by ring,
      show ∀ u v w x : ℂ, Complex.exp u * v * w * Complex.exp x =
        Complex.exp u * Complex.exp x * (v * w) from fun u v w x => by ring,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    simp only [map_neg, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I, originPhase, a, c,
      A, C, div_eq_inv_mul]
    push_cast
    ring

end QuantisationTheory.FiveTwo

end
