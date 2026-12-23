/-
The constraint measures of the two sides of a 3-2 move.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.ThreeTwo.Elimination
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.ThreeTwo.Faces

/-!
# The constraint measures of a 3-2 move

Both constraint measures are parametrised by the zeros of the forms of the outer faces: the side
of three tetrahedra has one coordinate more, the inner face `a'a''`.

## Main results

* `QuantumTeichmuller.ThreeTwoData.exists_sliceThree`
* `QuantumTeichmuller.ThreeTwoData.exists_sliceTwo`
-/

noncomputable section

open MeasureTheory Measure Matrix

namespace QuantumTeichmuller

open OrderedTriangulation

variable {X Y : OrderedTriangulation} {B : X.BoundaryFace ≃ Y.BoundaryFace}

/-- A coefficient `±1` as a real number has absolute value one. -/
theorem abs_intCast_eq_one {n : ℤ} (h : n = 1 ∨ n = -1) : |(n : ℝ)| = 1 := by
  rcases h with rfl | rfl <;> simp

namespace ThreeTwoData

variable (D : ThreeTwoData X Y B)

/-- The values of the faces of `X` that are given outer ones and zero on the inner ones. -/
def outerLift : (D.Outer → ℝ) →ₗ[ℝ] X.Face → ℝ :=
  (blockEquiv D.faceSplit₃).toLinearMap ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ LinearMap.inl ℝ _ _

/-- The forms of the outer faces common to the two sides. -/
def sharedForms : (D.Outer → ℝ) →ₗ[ℝ] D.Rest ⊕ Unit → ℝ :=
  LinearMap.pi (Sum.elim
    (fun o => (LinearMap.proj (D.u (.inr o)) : (X.Tet → ℝ) →ₗ[ℝ] ℝ) ∘ₗ X.faceForms ∘ₗ D.outerLift)
    fun _ => ((fiveSign D.a : ℝ) • (LinearMap.proj (D.u (.inl ⟨D.a, D.mem_a⟩)) :
        (X.Tet → ℝ) →ₗ[ℝ] ℝ) +
      (fiveSign D.a' : ℝ) • LinearMap.proj (D.u (.inl ⟨D.a', D.mem_a'⟩)) +
      (fiveSign D.a'' : ℝ) • LinearMap.proj (D.u (.inl ⟨D.a'', D.mem_a''⟩))) ∘ₗ
        X.faceForms ∘ₗ D.outerLift)

theorem sharedForms_inl (o : D.Outer → ℝ) (k : D.Rest) :
    D.sharedForms o (.inl k) = X.faceForms (D.outerLift o) (D.u (.inr k)) :=
  rfl

theorem sharedForms_inr (o : D.Outer → ℝ) :
    D.sharedForms o (.inr ()) = D.outerForm (D.outerLift o) := by
  simp [sharedForms, outerForm, D.faceForms_three]

/-- The outer values of the faces of `X`. -/
theorem outerLift_apply (o : D.Outer → ℝ) (k : D.Outer) : D.outerLift o k.1 = o k :=
  blockEquiv_apply D.faceSplit₃ o 0 0 (.inl (.inl k))

theorem agree_block (o : D.Outer → ℝ) (z : Fin 1 → ℝ) {x : X.Face → ℝ}
    (hx : ∀ k : D.Outer, x k.1 = o k) :
    D.Agree x (blockEquiv D.faceSplit₂ ((o, 0), z)) := fun k => by
  rw [hx]
  exact (blockEquiv_apply D.faceSplit₂ o 0 z (.inl (.inl k))).symm

/-- The forms of the other tetrahedra, and the combination, depend on the outer values only. -/
theorem sharedForms_outer (x : X.Face → ℝ) :
    (∀ k, D.sharedForms (fun o => x o.1) (.inl k) = X.faceForms x (D.u (.inr k))) ∧
      D.sharedForms (fun o => x o.1) (.inr ()) = D.outerForm x := by
  have h1 := D.agree_block (fun o => x o.1) 0 (x := x) fun _ => rfl
  have h2 := D.agree_block (fun o => x o.1) 0 (D.outerLift_apply fun o => x o.1)
  exact ⟨fun k => by rw [D.sharedForms_inl, ← D.faceForms_rest h2, D.faceForms_rest h1],
    by rw [D.sharedForms_inr, h2.outerForm_eq, h1.outerForm_eq]⟩

/-- The rows of `X`. -/
def rowSplit₃ : (D.Rest ⊕ Unit) ⊕ Fin 2 ≃ X.Tet :=
  Equiv.ofBijective (Sum.elim (Sum.elim (fun o => D.u (.inr o))
      fun _ => D.u (.inl ⟨D.a', D.mem_a'⟩))
    ![D.u (.inl ⟨D.a, D.mem_a⟩), D.u (.inl ⟨D.a'', D.mem_a''⟩)]) <| by
  constructor
  · rintro ((o | ⟨⟩) | i) ((o₁ | ⟨⟩) | i₁) h <;>
      (try fin_cases i) <;> (try fin_cases i₁) <;>
      simp [D.a_lt.ne, D.a_lt.ne', D.a'_lt.ne, D.a'_lt.ne', (D.a_lt.trans D.a'_lt).ne,
        (D.a_lt.trans D.a'_lt).ne'] at h ⊢
    exact h
  · intro t
    obtain ⟨t, rfl⟩ := D.u.surjective t
    rcases t with ⟨r, hr⟩ | o
    · rcases (D.mem_iff r).1 hr with rfl | rfl | rfl
      exacts [⟨.inr 0, rfl⟩, ⟨.inl (.inr ()), rfl⟩, ⟨.inr 1, rfl⟩]
    · exact ⟨.inl (.inl o), rfl⟩

/-- The rows of `Y`. -/
def rowSplit₂ : (D.Rest ⊕ Unit) ⊕ Fin 1 ≃ Y.Tet :=
  Equiv.ofBijective (Sum.elim (Sum.elim (fun o => D.v (.inr o))
      fun _ => D.v (.inl ⟨D.p, Or.inl rfl⟩)) fun _ => D.v (.inl ⟨D.q, Or.inr rfl⟩)) <| by
  constructor
  · rintro ((o | ⟨⟩) | i) ((o₁ | ⟨⟩) | i₁) h <;>
      simp [D.pq_lt.ne, D.pq_lt.ne'] at h ⊢
    · exact h
    · exact Subsingleton.elim i i₁
  · intro t
    obtain ⟨t, rfl⟩ := D.v.surjective t
    rcases t with ⟨r, rfl | rfl⟩ | o
    exacts [⟨.inl (.inr ()), rfl⟩, ⟨.inr 0, rfl⟩, ⟨.inl (.inl o), rfl⟩]

/-- The common forms are independent if those of `X` are. -/
theorem sharedForms_surjective (hX : Function.Surjective X.faceForms) :
    Function.Surjective D.sharedForms := by
  intro w
  have hs := (fiveCoeff_three D.a_lt D.a'_lt).2.2.1
  obtain ⟨x, hx⟩ := hX fun t => Sum.elim
    (Sum.elim (fun k => w (.inl k)) fun _ => w (.inr ()) / (fiveSign D.a' : ℝ)) 0
    (D.rowSplit₃.symm t)
  refine ⟨fun o => x o.1, funext fun k => ?_⟩
  obtain ⟨h1, h2⟩ := D.sharedForms_outer x
  have hv : ∀ i, X.faceForms x (D.rowSplit₃ i) = Sum.elim
      (Sum.elim (fun k => w (.inl k)) fun _ => w (.inr ()) / (fiveSign D.a' : ℝ)) 0 i := fun i => by
    rw [hx]
    simp only [Equiv.symm_apply_apply]
  rcases k with k | ⟨⟩
  · rw [h1]
    exact hv (.inl (.inl k))
  · rw [h2, outerForm, ← D.faceForms_three x D.mem_a, ← D.faceForms_three x D.mem_a',
      ← D.faceForms_three x D.mem_a'']
    rw [show X.faceForms x (D.u (.inl ⟨D.a, D.mem_a⟩)) = 0 from hv (.inr 0),
      show X.faceForms x (D.u (.inl ⟨D.a'', D.mem_a''⟩)) = 0 from hv (.inr 1),
      show X.faceForms x (D.u (.inl ⟨D.a', D.mem_a'⟩)) = w (.inr ()) / (fiveSign D.a' : ℝ)
        from hv (.inl (.inr ()))]
    have : (fiveSign D.a' : ℝ) ≠ 0 := Int.cast_ne_zero.2 hs
    field_simp
    ring

/-- The values of the outer faces of the five tetrahedra of `X`. -/
theorem valueThree_outer (o : D.Outer → ℝ) {x : X.Face → ℝ} (hx : ∀ k : D.Outer, x k.1 = o k)
    (ho : o = 0) {r s : Fin 5} (hr : r ≠ D.p ∧ r ≠ D.q) (hs : s = D.p ∨ s = D.q) :
    D.valueThree x r s = 0 := by
  rw [D.valueThree_of_mem x hr]
  exact (hx ⟨_, _, _, D.corr_side hr hs, rfl⟩).trans (by rw [ho]; rfl)

/-- **The side of three tetrahedra.** -/
theorem exists_sliceThree (hX : Function.Surjective X.faceForms) {μ' : Measure (D.Outer → ℝ)}
    (hμ' : IsSliceMeasure D.sharedForms μ') :
    ∃ j : ((D.Outer → ℝ) × (Fin 1 → ℝ)) →ₗ[ℝ] X.Face → ℝ,
      (∀ o t (k : D.Outer), j (o, t) k.1 = o k) ∧
      (∀ o t, D.valueThree (j (o, t)) D.a' D.a'' = t 0) ∧
      (∀ o t, D.sharedForms o = 0 → X.faceForms (j (o, t)) = 0) ∧
      X.constraintMeasure = (μ'.prod volume).map j := by
  obtain ⟨hc1, hc2, -, hs⟩ := fiveCoeff_three D.a_lt D.a'_lt
  set M : Matrix (Fin 2) (Fin 2) ℝ :=
    !![(fiveCoeff D.a D.a' : ℝ), (fiveCoeff D.a D.a'' : ℝ); 0, (fiveCoeff D.a'' D.a : ℝ)] with hM
  have hdet : |M.det| = 1 := by
    simp [hM, Matrix.det_fin_two, abs_intCast_eq_one hc1, abs_intCast_eq_one hc2]
  refine (exists_eliminationMap D.faceSplit₃ D.rowSplit₃ (f := X.faceForms)
    (f' := D.sharedForms) (D.sharedForms_surjective hX) hμ' hdet ?_ (.inr ())
    ((fiveSign D.a' : ℝ)) (abs_intCast_eq_one hs)
    ![-((fiveSign D.a' : ℝ) * fiveSign D.a), -((fiveSign D.a' : ℝ) * fiveSign D.a'')] ?_ ?_).elim fun j ⟨j1, j2, j3, j4⟩ => ?_
  · intro z i
    have h0 : ∀ k : D.Outer,
        blockEquiv D.faceSplit₃ (((0 : D.Outer → ℝ), 0), z) k.1 = (0 : D.Outer → ℝ) k :=
      fun k => blockEquiv_apply D.faceSplit₃ 0 0 z (.inl (.inl k))
    have e1 : D.valueThree (blockEquiv D.faceSplit₃ ((0, 0), z)) D.a D.a' = z 0 := by
      rw [D.valueThree_of_mem _ D.mem_a]
      exact blockEquiv_apply D.faceSplit₃ 0 0 z (.inr 0)
    have e2 : D.valueThree (blockEquiv D.faceSplit₃ ((0, 0), z)) D.a D.a'' = z 1 := by
      rw [D.valueThree_of_mem _ D.mem_a]
      exact blockEquiv_apply D.faceSplit₃ 0 0 z (.inr 1)
    have e3 : D.valueThree (blockEquiv D.faceSplit₃ ((0, 0), z)) D.a'' D.a' = 0 := by
      rw [D.valueThree_symm, D.valueThree_of_mem _ D.mem_a']
      exact blockEquiv_apply D.faceSplit₃ 0 0 z (.inl (.inr 0))
    have e4 : D.valueThree (blockEquiv D.faceSplit₃ ((0, 0), z)) D.a'' D.a = z 1 := by
      rw [D.valueThree_symm, e2]
    have hz : ∀ r (hr : r ≠ D.p ∧ r ≠ D.q),
        D.valueThree (blockEquiv D.faceSplit₃ ((0, 0), z)) r D.p = 0 ∧
          D.valueThree (blockEquiv D.faceSplit₃ ((0, 0), z)) r D.q = 0 := fun r hr =>
      ⟨D.valueThree_outer 0 h0 rfl hr (Or.inl rfl), D.valueThree_outer 0 h0 rfl hr (Or.inr rfl)⟩
    have hself : ∀ r, (fiveCoeff r r : ℝ) = 0 := fun r => by simp [fiveCoeff]
    fin_cases i
    · change X.faceForms _ (D.u (.inl ⟨D.a, D.mem_a⟩)) = _
      rw [D.faceForms_three _ D.mem_a, fiveForm_eq_sum, D.sum_five, e1, e2, (hz _ D.mem_a).1,
        (hz _ D.mem_a).2, hself]
      simp [hM, mulVec, dotProduct, Fin.sum_univ_two]
    · change X.faceForms _ (D.u (.inl ⟨D.a'', D.mem_a''⟩)) = _
      rw [D.faceForms_three _ D.mem_a'', fiveForm_eq_sum, D.sum_five, e3, e4,
        (hz _ D.mem_a'').1, (hz _ D.mem_a'').2, hself]
      simp [hM, mulVec, dotProduct, Fin.sum_univ_two]
  · rintro x (k | ⟨⟩) hk
    · exact ((D.sharedForms_outer x).1 k).symm
    · exact absurd rfl hk
  · intro x
    change X.faceForms x (D.u (.inl ⟨D.a', D.mem_a'⟩)) =
      (fiveSign D.a' : ℝ) * D.sharedForms (fun o => x o.1) (.inr ()) + ∑ i : Fin 2, _
    rw [(D.sharedForms_outer x).2, outerForm, ← D.faceForms_three x D.mem_a,
      ← D.faceForms_three x D.mem_a', ← D.faceForms_three x D.mem_a'', Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    change _ = _ + (_ * X.faceForms x (D.u (.inl ⟨D.a, D.mem_a⟩)) +
      _ * X.faceForms x (D.u (.inl ⟨D.a'', D.mem_a''⟩)))
    rcases hs with h | h <;> rw [h] <;> push_cast <;> ring
  · refine ⟨j, fun o t k => j1 o t k, fun o t => ?_, j3, j4.eq_constraintMeasure hX⟩
    rw [D.valueThree_of_mem _ D.mem_a']
    exact j2 o t 0

/-- **The side of two tetrahedra.** -/
theorem exists_sliceTwo (h34 : ¬(D.p = 3 ∧ D.q = 4)) (hX : Function.Surjective X.faceForms)
    (hY : Function.Surjective Y.faceForms) {μ' : Measure (D.Outer → ℝ)}
    (hμ' : IsSliceMeasure D.sharedForms μ') :
    ∃ j : (D.Outer → ℝ) →ₗ[ℝ] Y.Face → ℝ,
      (∀ o (k : D.Outer), j o (D.outerTwo k) = o k) ∧
      (∀ o, D.sharedForms o = 0 → Y.faceForms (j o) = 0) ∧
      Y.constraintMeasure = μ'.map j := by
  obtain ⟨hc, hs⟩ := fiveCoeff_two D.pq_lt h34
  set M : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => (fiveCoeff D.q D.p : ℝ) with hM
  have hdet : |M.det| = 1 := by
    rw [Matrix.det_fin_one]
    exact abs_intCast_eq_one hc
  refine (exists_eliminationMap D.faceSplit₂ D.rowSplit₂ (f := Y.faceForms)
    (f' := D.sharedForms) (D.sharedForms_surjective hX) hμ' hdet ?_ (.inr ())
    (-(fiveSign D.p : ℝ)) (by rw [abs_neg]; exact abs_intCast_eq_one hs)
    (fun _ => -((fiveSign D.p : ℝ) * fiveSign D.q)) ?_ ?_).elim fun j ⟨j1, _, j3, j4⟩ => ?_
  · intro z i
    have hy : ∀ r, (r ≠ D.p ∧ r ≠ D.q) →
        D.valueTwo (blockEquiv D.faceSplit₂ ((0, 0), z)) D.q r = 0 := fun r hr => by
      have hag := D.agree_block 0 z (D.outerLift_apply 0)
      rw [D.valueTwo_symm, ← hag.value D hr (Or.inr rfl),
        D.valueThree_outer 0 (D.outerLift_apply 0) rfl hr (Or.inr rfl)]
    have e1 : D.valueTwo (blockEquiv D.faceSplit₂ ((0, 0), z)) D.q D.p = z 0 := by
      rw [D.valueTwo_of_mem _ (Or.inr rfl)]
      exact blockEquiv_apply D.faceSplit₂ 0 0 z (.inr 0)
    change Y.faceForms _ (D.v (.inl ⟨D.q, Or.inr rfl⟩)) = _
    rw [D.faceForms_two _ (Or.inr rfl), fiveForm_eq_sum, D.sum_five, hy _ D.mem_a, hy _ D.mem_a',
      hy _ D.mem_a'', e1]
    simp [hM, mulVec, dotProduct, fiveCoeff, Fin.eq_zero i]
  · rintro y (k | ⟨⟩) hk
    · have hag : D.Agree (D.outerLift fun o => y (D.outerTwo o)) y := fun o =>
        D.outerLift_apply _ o
      exact (D.faceForms_rest hag k).trans (D.sharedForms_inl (fun o => y (D.outerTwo o)) k).symm
    · exact absurd rfl hk
  · intro y
    have hag : D.Agree (D.outerLift fun o => y (D.outerTwo o)) y := fun o =>
      D.outerLift_apply _ o
    change Y.faceForms y (D.v (.inl ⟨D.p, Or.inl rfl⟩)) =
      -(fiveSign D.p : ℝ) * D.sharedForms (fun o => y (D.outerTwo o)) (.inr ()) + ∑ i : Fin 1, _
    rw [D.sharedForms_inr, hag.outerForm_eq, ← D.faceForms_two y (Or.inl rfl),
      ← D.faceForms_two y (Or.inr rfl), Fin.sum_univ_one]
    change _ = _ + _ * Y.faceForms y (D.v (.inl ⟨D.q, Or.inr rfl⟩))
    rcases hs with h | h <;> rw [h] <;> push_cast <;> ring
  · refine ⟨j ∘ₗ LinearMap.inl ℝ _ _, fun o k => j1 o 0 k, fun o ho => j3 o 0 ho, ?_⟩
    have := hμ'.sfinite
    have hd : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac 0 := by
      rw [volume_pi, Measure.pi_of_empty (fun _ : Fin 0 => (volume : Measure ℝ)) 0]
    rw [j4.eq_constraintMeasure hY, hd, Measure.prod_dirac, Measure.map_map
      j.continuous_of_finiteDimensional.measurable (measurable_id'.prodMk measurable_const)]
    rfl

end ThreeTwoData

end QuantumTeichmuller

end
