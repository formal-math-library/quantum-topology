/-
At the end of the sweep the bent side consists of pieces of two other handlebodies.
-/
import Canon.Lemmas.SU2Rep.Liouville
import Canon.Lemmas.Walker.Sweep.ChangeOfVariable
import Canon.Lemmas.Walker.Sweep.Path

/-!
# The end of the sweep

The representations of a surface group that extend to a handlebody are given, on one handle, by the
pairs `(A, A⁻¹)`.  They are bent into the pairs `(bendBy δ e s A, (bendBy δ (-e) s A)⁻¹)`, where `e`
is `1` or `-1`.  At the end these are the pairs `(A, e)` and the pairs `(-e, A⁻¹)`, up to changes of
variable and up to pairs near the corner `(-e, e)`.

## Main definition

* `ComparisonTheorems.Walker.Sweep.IsNearCorner a b i e ε ρ`: the representation `ρ` is near the corner.

## Main result

* `ComparisonTheorems.Walker.Sweep.exists_bend_pieces`: the pieces of the bent side.
-/

open Matrix SU2Rep Function Set
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker.Sweep

variable {t δ e : ℝ} {A : specialUnitaryGroup (Fin 2) ℂ}

/-! ### Sliding by almost one -/

/-- Sliding by `1` or `-1` gives a central element, of order two. -/
theorem inv_slide_eq_slide (he : |e| = 1) (A B : specialUnitaryGroup (Fin 2) ℂ) :
    (slide e A)⁻¹ = slide e B := by
  rcases eq_or_eq_neg_of_abs_eq he with rfl | rfl
  · simp
  · rw [slide_neg_one, slide_neg_one, inv_eq_iff_mul_eq_one]
    refine Subtype.ext ?_
    rw [Submonoid.coe_mul, coe_negOne]
    simp

/-- This element does not depend on the one that slides. -/
theorem slide_eq_slide (he : |e| = 1) (A B : specialUnitaryGroup (Fin 2) ℂ) :
    slide e A = slide e B :=
  (inv_slide_eq_slide he A A).symm.trans (inv_slide_eq_slide he A B)

/-- Half the trace of this central element. -/
theorem mul_halfTrace_slide (he : |e| = 1) (A : specialUnitaryGroup (Fin 2) ℂ) :
    e * halfTrace (slide e A) = 1 := by
  rcases eq_or_eq_neg_of_abs_eq he with rfl | rfl
  · simp [halfTrace]
  · simp [halfTrace, negOne, su2Mk]

/-- Sliding towards `e`, by almost `1`, gives elements near `e`. -/
theorem one_sub_halfTrace_slide_le (he : |e| = 1) (ht : 0 ≤ t) (hA : -1 / 2 ≤ e * halfTrace A) :
    1 - e * halfTrace (slide (e * t) A) ≤ 2 * (1 - t) ^ 2 := by
  have he2 : e ^ 2 = 1 := by rw [← sq_abs, he, one_pow]
  have hc : e * halfTrace A ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, he, one_mul]
    exact abs_le.2 ⟨neg_one_le_halfTrace A, halfTrace_le_one A⟩
  have e0 : slideDet (e * t) A = 1 + 2 * t * (e * halfTrace A) + t ^ 2 := by
    rw [slideDet, mul_pow, he2]
    ring
  have hD : 3 / 4 ≤ slideDet (e * t) A := by
    rw [e0]
    nlinarith [sq_nonneg (t - 1 / 2), mul_le_mul_of_nonneg_left hA ht]
  have hD0 : slideDet (e * t) A ≠ 0 := by positivity
  have e1 : 1 - e * halfTrace (slide (e * t) A) =
      (1 - t) ^ 2 * (1 - e * halfTrace A) / slideDet (e * t) A := by
    rw [halfTrace_slide hD0, eq_div_iff hD0, sub_mul, mul_assoc, div_mul_cancel₀ _ hD0, e0]
    linear_combination (-2 * t - t ^ 2 * e * halfTrace A) * he2
  rw [e1, div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (sq_nonneg (1 - t)) (sub_nonneg.2 hA),
    mul_nonneg (sq_nonneg (1 - t)) (sub_nonneg.2 hD)]

/-- The same, if the time is written as a number with the sign of `-e`. -/
theorem one_add_halfTrace_slide_le (he : |e| = 1) (ht : 0 ≤ t) (hA : e * halfTrace A ≤ 1 / 2) :
    1 + e * halfTrace (slide (-(e * t)) A) ≤ 2 * (1 - t) ^ 2 := by
  have h := one_sub_halfTrace_slide_le (e := -e) (by rwa [abs_neg]) ht (A := A) (by linarith)
  rwa [neg_mul, neg_mul, sub_neg_eq_add] at h

/-! ### The corner -/

variable {Γ G : Type*} [Group Γ] [Group G] {g : ℕ} {a b : Fin g → Γ} {i : Fin g} {ε : ℝ}

/-- The representation `ρ` is trivial on `b k` for all handles `k` other than `i`, and on the handle
`i` it has commuting values near `-e` and `e`, which arise by sliding an element of `SU(2)` towards
`-e` and its inverse towards `e`; here `e` is `1` or `-1`. -/
def IsNearCorner (a b : Fin g → Γ) (i : Fin g) (e ε : ℝ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) : Prop :=
  (∀ k ≠ i, ρ (b k) = 1) ∧ ∃ A, ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
    ρ (a i) = slide (-(e * s)) A ∧ ρ (b i) = (slide (e * t) A)⁻¹ ∧
      1 + e * halfTrace (ρ (a i)) ≤ ε ∧ 1 - e * halfTrace (ρ (b i)) ≤ ε

/-- The representations of the bent side, and of the other two, are near the corner if the two
values on the handle `i` are. -/
theorem isNearCorner_sideRep (hab : IsStandardGenerators a b)
    {P Q : specialUnitaryGroup (Fin 2) ℂ → specialUnitaryGroup (Fin 2) ℂ}
    {y : Fin g → specialUnitaryGroup (Fin 2) ℂ} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hP : P (y i) = slide (-(e * s)) A)
    (hQ : Q (y i) = (slide (e * t) A)⁻¹)
    (hε : 1 + e * halfTrace (slide (-(e * s)) A) ≤ ε)
    (hε' : 1 - e * halfTrace (slide (e * t) A) ≤ ε) :
    IsNearCorner a b i e ε (sideRep hab i P Q y) := by
  have h : Commute (P (y i)) (Q (y i)) := by
    rw [hP, hQ]
    exact (commute_slide (commute_slide (Commute.refl A) _).symm _).inv_right
  have h1 := sideRep_fst hab h i
  have h2 := sideRep_snd hab h i
  rw [update_self] at h1 h2
  refine ⟨fun k hk => ?_, A, s, hs, t, ht, h1.trans hP, h2.trans hQ, ?_, ?_⟩
  · rw [sideRep_snd hab h, update_of_ne hk]
    rfl
  · rwa [h1, hP]
  · rwa [h2, hQ, halfTrace_inv]

section Bend

variable {y : Fin g → specialUnitaryGroup (Fin 2) ℂ}

/-- At the end of the path the bent side is the first of the two others where `Re (e y i) ≥ 1 / 2`.
-/
theorem sideRep_bend_of_ge (hab : IsStandardGenerators a b) (he : |e| = 1)
    (h : 1 / 2 ≤ e * halfTrace (y i)) :
    sideRep hab i (bendBy δ e 1) (fun A => (bendBy δ (-e) 1 A)⁻¹) y =
      sideRep hab i id (slide e) (update y i (slide (-(e * (1 - δ))) (y i))) := by
  have h1 : Commute (bendBy δ e 1 (y i)) (bendBy δ (-e) 1 (y i))⁻¹ :=
    (commute_slide (commute_slide (Commute.refl _) _).symm _).inv_right
  refine hab.hom_ext_tuple ?_
  rw [sideRep_comp hab h1, sideRep_comp hab (commute_slide (Commute.refl _) e), sideTuple,
    sideTuple, bendBy_one_of_ge h, bendBy_one_of_le (by linarith), neg_neg,
    inv_slide_eq_slide he _ (slide (-(e * (1 - δ))) (y i))]
  simp

/-- At the end of the path the bent side is the second of the two others where
`Re (e y i) ≤ -1 / 2`. -/
theorem sideRep_bend_of_le (hab : IsStandardGenerators a b) (he : |e| = 1)
    (h : e * halfTrace (y i) ≤ -1 / 2) :
    sideRep hab i (bendBy δ e 1) (fun A => (bendBy δ (-e) 1 A)⁻¹) y =
      sideRep hab i (slide (-e)) (fun A => A⁻¹) (update y i (slide (e * (1 - δ)) (y i))) := by
  have h1 : Commute (bendBy δ e 1 (y i)) (bendBy δ (-e) 1 (y i))⁻¹ :=
    (commute_slide (commute_slide (Commute.refl _) _).symm _).inv_right
  have h2 : ∀ A, Commute (slide (-e) A) A⁻¹ := fun A =>
    (commute_slide (Commute.refl A) _).symm.inv_right
  refine hab.hom_ext_tuple ?_
  rw [sideRep_comp hab h1, sideRep_comp hab (h2 _), sideTuple, sideTuple,
    bendBy_one_of_le h, bendBy_one_of_ge (by linarith), ← neg_mul, neg_neg,
    slide_eq_slide (by rwa [abs_neg]) (y i) (slide (e * (1 - δ)) (y i))]
  simp

/-- The rest of the bent side is near the corner. -/
theorem isNearCorner_bend (hab : IsStandardGenerators a b) (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1)
    (h : -1 / 2 ≤ e * halfTrace (y i)) (h' : e * halfTrace (y i) ≤ 1 / 2) :
    IsNearCorner a b i e (2 * δ ^ 2)
      (sideRep hab i (bendBy δ e 1) (fun A => (bendBy δ (-e) 1 A)⁻¹) y) := by
  have hb0 : ∀ c, bend δ c ∈ Icc (0 : ℝ) 1 := fun c =>
    ⟨bend_nonneg hδ.le hδ' c, bend_le_one hδ.le c⟩
  have hb1 : ∀ c, 2 * (1 - bend δ c) ^ 2 ≤ 2 * δ ^ 2 := fun c => by
    have h2 := one_sub_le_bend hδ.le c
    have h3 := (hb0 c).2
    nlinarith
  refine isNearCorner_sideRep hab (hb0 (e * halfTrace (y i))) (hb0 (-e * halfTrace (y i)))
    (A := y i) ?_ ?_ ((one_add_halfTrace_slide_le he (hb0 _).1 h').trans (hb1 _))
      ((one_sub_halfTrace_slide_le he (hb0 _).1 h).trans (hb1 _))
  · rw [bendBy, bendTime_one]
  · rw [bendBy, bendTime_one, neg_mul e (bend δ _), neg_neg]

/-- The rest of the first of the two others is near the corner. -/
theorem isNearCorner_fst (hab : IsStandardGenerators a b) (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1)
    (h : e * halfTrace (y i) ≤ 1 / 2) : IsNearCorner a b i e (2 * δ ^ 2)
      (sideRep hab i id (slide e) (update y i (slide (-(e * (1 - δ))) (y i)))) := by
  refine isNearCorner_sideRep hab (A := y i) (s := 1 - δ) (t := 1) ⟨sub_nonneg.2 hδ', by linarith⟩
    (right_mem_Icc.2 zero_le_one) (by simp) (by rw [mul_one, inv_slide_eq_slide he]) ?_ ?_
  · refine (one_add_halfTrace_slide_le he (sub_nonneg.2 hδ') h).trans ?_
    rw [sub_sub_cancel]
  · rw [mul_one, mul_halfTrace_slide he, sub_self]
    positivity

/-- The rest of the second of the two others is near the corner. -/
theorem isNearCorner_snd (hab : IsStandardGenerators a b) (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1)
    (h : -1 / 2 ≤ e * halfTrace (y i)) : IsNearCorner a b i e (2 * δ ^ 2)
      (sideRep hab i (slide (-e)) (fun A => A⁻¹) (update y i (slide (e * (1 - δ)) (y i)))) := by
  have he' : |(-e)| = 1 := by rwa [abs_neg]
  refine isNearCorner_sideRep hab (A := y i) (s := 1) (t := 1 - δ) (right_mem_Icc.2 zero_le_one)
    ⟨sub_nonneg.2 hδ', by linarith⟩ (by rw [mul_one, slide_eq_slide he']) (by simp) ?_ ?_
  · have h1 := mul_halfTrace_slide he' (y i)
    rw [mul_one]
    nlinarith [sq_nonneg δ]
  · refine (one_sub_halfTrace_slide_le he (sub_nonneg.2 hδ') h).trans ?_
    rw [sub_sub_cancel]

end Bend

/-! ### The pieces -/

section Pieces

variable {X : Type*} {m n : ℕ} [HasTraceCharts G m] [HasTraceCharts Γ n]
  (hG : HasTangentCharts G m) (hab : IsStandardGenerators a b) (x : FreeGroupBasis (Fin g) G)
  (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1) {r : X → irreducibleLocus Γ}
  {v v₁ v₂ : irreducibleLocus G → irreducibleLocus Γ}
  (hv : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G), (v ⟨RepSpace.mk σ, hσ⟩).1 =
    RepSpace.mk (sideRep hab i (bendBy δ e 1) (fun A => (bendBy δ (-e) 1 A)⁻¹) (σ ∘ x)))
  (hv₁ : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G), (v₁ ⟨RepSpace.mk σ, hσ⟩).1 =
    RepSpace.mk (sideRep hab i id (slide e) (σ ∘ x)))
  (hv₂ : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G), (v₂ ⟨RepSpace.mk σ, hσ⟩).1 =
    RepSpace.mk (sideRep hab i (slide (-e)) (fun A => A⁻¹) (σ ∘ x)))
  (hr : ∀ z ρ, (r z).1 = RepSpace.mk ρ → ¬IsNearCorner a b i e (2 * δ ^ 2) ρ)
include hG hδ hδ' he hv hv₁ hv₂ hr

/-- **The pieces of the bent side.**  On two disjoint open sets the bent side `v` agrees with the
handlebodies `v₁` and `v₂` of two other slopes, up to changes of variable that preserve
orientations. If no class of `r` is near the corner, all its meetings with the three sides lie in
these pieces. -/
theorem exists_bend_pieces (oG : Manifold.Orientation (𝓡 m) (irreducibleLocus G)) :
    ∃ (φ₁ φ₂ : irreducibleLocus G ≃ₘ⟮𝓡 m, 𝓡 m⟯ irreducibleLocus G)
      (U₁ U₂ : Set (irreducibleLocus G)), oG.Preserves oG φ₁ ∧ oG.Preserves oG φ₂ ∧
        IsOpen U₁ ∧ IsOpen U₂ ∧ Disjoint U₁ U₂ ∧ EqOn v (v₁ ∘ φ₁) U₁ ∧ EqOn v (v₂ ∘ φ₂) U₂ ∧
        (∀ z w, r z = v w → w ∈ U₁ ∪ U₂) ∧ (∀ z w, r z = v₁ w → φ₁.symm w ∈ U₁) ∧
        ∀ z w, r z = v₂ w → φ₂.symm w ∈ U₂ := by
  have hT : |e * (1 - δ)| < 1 := by
    rw [abs_mul, he, one_mul]
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  obtain ⟨φ₁, hφ₁, h₁⟩ := exists_slideDiffeomorph x i hG (t := -(e * (1 - δ))) (by rwa [abs_neg]) oG
  obtain ⟨φ₂, hφ₂, h₂⟩ := exists_slideDiffeomorph x i hG (t := e * (1 - δ)) hT oG
  have e₁ := classMap_comp_apply h₁ hv₁
  have e₂ := classMap_comp_apply h₂ hv₂
  simp only [slideRep_comp] at e₁ e₂
  have htr : Continuous fun z : irreducibleLocus G => e * RepSpace.trace (x i) z.1 :=
    continuous_const.mul ((continuous_repSpaceTrace (x i)).comp continuous_subtype_val)
  have htr' : ∀ σ : G →* specialUnitaryGroup (Fin 2) ℂ,
      e * RepSpace.trace (x i) (RepSpace.mk σ) = 2 * (e * halfTrace ((σ ∘ x) i)) := fun σ => by
    rw [repSpaceTrace_mk, trace_su2, Complex.ofReal_re, mul_left_comm]
    rfl
  refine ⟨φ₁, φ₂, {z | 1 < e * RepSpace.trace (x i) z.1}, {z | e * RepSpace.trace (x i) z.1 < -1},
    hφ₁, hφ₂, isOpen_lt continuous_const htr, isOpen_lt htr continuous_const,
    disjoint_left.2 fun z (h : 1 < e * RepSpace.trace (x i) z.1)
      (h' : e * RepSpace.trace (x i) z.1 < -1) => by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨-, σ, rfl, hσ⟩ h
    have h' : 1 < 2 * (e * halfTrace ((σ ∘ x) i)) := htr' σ ▸ h
    exact Subtype.ext ((hv σ _).trans ((congrArg RepSpace.mk
      (sideRep_bend_of_ge hab he (by linarith))).trans (e₁ σ _).symm))
  · rintro ⟨-, σ, rfl, hσ⟩ h
    have h' : 2 * (e * halfTrace ((σ ∘ x) i)) < -1 := htr' σ ▸ h
    exact Subtype.ext ((hv σ _).trans ((congrArg RepSpace.mk
      (sideRep_bend_of_le hab he (by linarith))).trans (e₂ σ _).symm))
  · rintro z ⟨-, σ, rfl, hσ⟩ h
    by_contra hcon
    have h1 : ¬1 < 2 * (e * halfTrace ((σ ∘ x) i)) :=
      fun h' => hcon (Or.inl (h'.trans_eq (htr' σ).symm))
    have h2 : ¬2 * (e * halfTrace ((σ ∘ x) i)) < -1 :=
      fun h' => hcon (Or.inr ((htr' σ).trans_lt h'))
    exact hr z _ ((congrArg Subtype.val h).trans (hv σ _))
      (isNearCorner_bend hab hδ hδ' he (by linarith) (by linarith))
  · intro z c h
    generalize hw : φ₁.symm c = w
    obtain rfl : c = φ₁ w := by rw [← hw, φ₁.apply_symm_apply]
    obtain ⟨-, σ, rfl, hσ⟩ := w
    by_contra hcon
    have h1 : ¬1 < 2 * (e * halfTrace ((σ ∘ x) i)) := fun h' => hcon (h'.trans_eq (htr' σ).symm)
    exact hr z _ ((congrArg Subtype.val h).trans (e₁ σ _))
      (isNearCorner_fst hab hδ hδ' he (by linarith))
  · intro z c h
    generalize hw : φ₂.symm c = w
    obtain rfl : c = φ₂ w := by rw [← hw, φ₂.apply_symm_apply]
    obtain ⟨-, σ, rfl, hσ⟩ := w
    by_contra hcon
    have h1 : ¬2 * (e * halfTrace ((σ ∘ x) i)) < -1 := fun h' => hcon ((htr' σ).trans_lt h')
    exact hr z _ ((congrArg Subtype.val h).trans (e₂ σ _))
      (isNearCorner_snd hab hδ hδ' he (by linarith))

variable [TopologicalSpace X] {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  [FiniteDimensional ℝ EA] {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA X] [IsManifold IA ∞ X]

end Pieces

end ComparisonTheorems.Walker.Sweep
