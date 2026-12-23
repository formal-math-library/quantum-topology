import Canon.Lemmas.Hopf.FRT.ClassicalPresented
import Canon.Lemmas.Links3.QuantumGroup.ClassicalForm
import Canon.Lemmas.Links3.QuantumGroup.TwoLetterIntertwiners
import Canon.Published3.QuantumGroup.MetricIntertwiners

/-!
# The intertwiners of the quantum groups of the classical series

The braiding, the cup and the cap of a braiding datum are the intertwiners given by its R-matrix and
its metric.  For the datum of a classical series, in the basis in which the R-matrix is the standard
one, a matrix has these intertwiners and the top form exactly when it has the defining intertwiners
of the quantum group.

## Main results

* `Published3.Links.MetricIntertwiners.formParity_eq`: the sign of the form.
* `Published3.Links.MetricIntertwiners.metricRel_iff`: the intertwiners of a braiding datum.
* `Published3.Links.MetricIntertwiners.forall_classicalRel_iff`: the intertwiners of the quantum
  group.
-/

namespace Published3.Links.MetricIntertwiners

open Bialgebra.FRT Matrix

universe u v

/-- **The sign of the invariant form of a classical series.** -/
theorem formParity_eq (S : ClassicalSeries) : S.formParity = formParity S := rfl

section Datum

variable {k : Type u} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The cap of a braiding datum is the inverse of its cup. -/
theorem inv_cup (d : BMW.Datum k k ι) : (Matrix.of d.C)⁻¹ = Matrix.of d.D :=
  inv_eq_right_inv (Matrix.ext fun i l => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using d.snake_CD i l)

/-- **The braiding, the cup and the cap are the intertwiners given by the R-matrix and the metric.**
The R-matrix of a braiding datum is its braiding followed by the flip, and the metric is its cup. -/
theorem metricRel_iff (d : BMW.Datum k k ι) (a b : ℕ) (m : Matrix (Fin b → ι) (Fin a → ι) k) :
    d.MetricRel a b m ↔
      m ∈ metricIntertwiners (Matrix.of fun p q => d.X p.2 p.1 q.1 q.2) (Matrix.of d.C) a b := by
  constructor
  · rintro (_ | _ | _)
    · exact rfl
    · exact rfl
    · change _ = _
      rw [inv_cup]
      rfl
  · intro h
    unfold metricIntertwiners at h
    split at h
    · exact Set.mem_singleton_iff.1 h ▸ BMW.Datum.MetricRel.braid
    · exact Set.mem_singleton_iff.1 h ▸ BMW.Datum.MetricRel.cup
    · rw [inv_cup] at h
      exact Set.mem_singleton_iff.1 h ▸ BMW.Datum.MetricRel.cap
    · exact h.elim

end Datum

section Classical

variable {k : Type u} [Field k] {S : ClassicalSeries} {n : ℕ} {t : kˣ}
  {d : BMW.Datum k k (Fin (S.dim n))} {B : Type v} [Ring B] [Algebra k B]
  {X : Matrix (Fin (S.dim n)) (Fin (S.dim n)) B}

/-- A vector of a tensor power is an intertwiner from the scalars exactly when the tensor power of
the matrix fixes it. -/
theorem intertwines_vector_iff {ι : Type} [Fintype ι] {Y : Matrix ι ι B} {N : ℕ}
    (g : Matrix (Fin N → ι) (Fin 0 → ι) k) :
    Intertwines Y g ↔ ∀ I, ∑ J, g J ![] • wordMatrix Y N I J = g I ![] • (1 : B) := by
  unfold Intertwines
  rw [← Matrix.ext_iff]
  have e : (default : Fin 0 → ι) = ![] := Subsingleton.elim _ _
  refine forall_congr' fun I => ⟨fun h => ?_, fun h J => ?_⟩
  · simpa [Matrix.mul_apply, Algebra.smul_def, Algebra.commutes, e] using h ![]
  · obtain rfl : J = ![] := Subsingleton.elim _ _
    simpa [Matrix.mul_apply, Algebra.smul_def, Algebra.commutes, e] using h

/-- The braiding, the cup and the cap intertwine a matrix in the basis of the vector braiding
exactly when the intertwiners of the standard R-matrix and of the form do so in the standard basis.
-/
theorem forall_metricRel_iff (hS : S ≠ .A)
    (hd : BMW.IsVector S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) d) :
    (∀ a b m, d.MetricRel a b m → Intertwines (rescale (S.gauge n t) X) m) ↔
      ∀ a b, ∀ g ∈ metricIntertwiners (S.rMatrix n t) (S.formMatrix n t) a b, Intertwines X g := by
  have hl : (∀ a b m, d.MetricRel a b m → Intertwines (rescale (S.gauge n t) X) m) ↔
      Intertwines (rescale (S.gauge n t) X) d.braidWord ∧
        Intertwines (rescale (S.gauge n t) X) d.cupWord ∧
          Intertwines (rescale (S.gauge n t) X) d.capWord :=
    ⟨fun h => ⟨h _ _ _ .braid, h _ _ _ .cup, h _ _ _ .cap⟩, by
      rintro ⟨h₁, h₂, h₃⟩ a b m (_ | _ | _)
      exacts [h₁, h₂, h₃]⟩
  have hr : (∀ a b, ∀ g ∈ metricIntertwiners (S.rMatrix n t) (S.formMatrix n t) a b,
      Intertwines X g) ↔ IsRTT (S.rMatrix n t) X ∧
        X * (S.formMatrix n t).map (algebraMap k B) * Xᵀ = (S.formMatrix n t).map (algebraMap k B) ∧
          Xᵀ * (S.formMatrix n t)⁻¹.map (algebraMap k B) * X =
            (S.formMatrix n t)⁻¹.map (algebraMap k B) := by
    rw [← intertwines_braiding_iff, ← intertwines_cup_iff, ← intertwines_cap_iff]
    refine ⟨fun h => ⟨h 2 2 _ rfl, h 0 2 _ rfl, h 2 0 _ rfl⟩, fun h a b g hg => ?_⟩
    unfold metricIntertwiners at hg
    split at hg
    · exact Set.mem_singleton_iff.1 hg ▸ h.1
    · exact Set.mem_singleton_iff.1 hg ▸ h.2.1
    · exact Set.mem_singleton_iff.1 hg ▸ h.2.2
    · exact hg.elim
  rw [hl, hr, metric_iff, ClassicalSeries.isRTT_iff_gauge hS hd,
    ClassicalSeries.form_left_iff_gauge hS hd, ClassicalSeries.form_right_iff_gauge hS hd]

/-- With the intertwiners of the R-matrix and the form, the top form intertwines a matrix in the
basis of the vector braiding exactly when all top forms intertwine it in the standard basis. -/
theorem forall_topForm_iff (hS : S ≠ .A) (hC : S.formParity = 1)
    (hd : BMW.IsVector S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) d) (hn : S.minParam ≤ n)
    (ht : ∀ m : ℕ, 0 < m → (t ^ S.scale) ^ m ≠ 1) {f : List (Fin (S.dim n)) → k}
    (hf : d.KillsRelations (S.dim n) f) {J₀ : Fin (S.dim n) → Fin (S.dim n)}
    (hJ₀ : f (List.ofFn J₀) ≠ 0)
    (hX : ∀ a b m, d.MetricRel a b m → Intertwines (rescale (S.gauge n t) X) m) :
    Intertwines (rescale (S.gauge n t) X) (BMW.Datum.formWord (S.dim n) f) ↔
      ∀ g : Matrix (Fin (S.dim n) → Fin (S.dim n)) (Fin 0 → Fin (S.dim n)) k,
        (∀ w ∈ S.exteriorRelations n t (S.dim n), ∀ J, ∑ I, g I J * w I = 0) →
          Intertwines X g := by
  have hb : d.IsExteriorBounded (S.dim n) := hd.isExteriorBounded
    (ClassicalSeries.formParity_eq_one_or_two_dvd hS n) (ClassicalSeries.q_sq (S := S) ht).2
  have hg : ∀ I : Fin (S.dim n) → Fin (S.dim n), ∏ r, S.gauge n t (I r) ≠ 0 := fun I =>
    Finset.prod_ne_zero_iff.2 fun r _ => S.gauge_ne_zero n t _
  have hR : IsRTT (S.rMatrix n t) X :=
    (ClassicalSeries.isRTT_iff_gauge hS hd X).2 (hX _ _ _ .braid)
  obtain ⟨D, hD⟩ := d.exists_formScalar hb hf ((ClassicalSeries.isRTT_iff_gauge hS hd _).1
    (ClassicalSeries.isRTT_transpose hS hR))
  rw [← ClassicalSeries.scalar_eq_one_iff hS hd hb (hX _ _ _ .cup) (hX _ _ _ .cap) hf hJ₀ hD]
  have hD' : ∀ J : Fin (S.dim n) → Fin (S.dim n),
      ∑ I, (f (List.ofFn I) / ∏ r, S.gauge n t (I r)) • wordMatrix X (S.dim n) J I =
        (f (List.ofFn J) / ∏ r, S.gauge n t (J r)) • D := fun J => by
    have h := congrArg ((∏ r, S.gauge n t (J r))⁻¹ • ·) (hD J)
    simp only [Finset.smul_sum, ClassicalSeries.wordMatrix_gauge_transpose, smul_smul] at h
    rw [div_eq_inv_mul, ← h]
    refine Finset.sum_congr rfl fun I _ => congrArg (· • _) ?_
    field_simp [hg]
  have hker : ∀ f' : List (Fin (S.dim n)) → k, d.KillsRelations (S.dim n) f' ↔
      ∀ w ∈ S.exteriorRelations n t (S.dim n),
        ∑ I, f' (List.ofFn I) / (∏ r, S.gauge n t (I r)) * w I = 0 := fun f' => by
    rw [← ClassicalSeries.exteriorRelations_le_ker_iff hS hn ht hd hC]
    refine forall₂_congr fun w _ => ?_
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
    simp only [smul_eq_mul, mul_comm]
  constructor
  · rintro rfl g hgr
    rw [intertwines_vector_iff]
    intro I
    let f' : List (Fin (S.dim n)) → k := fun w => if h : w.length = S.dim n then
      (∏ r : Fin (S.dim n), S.gauge n t (w[(r : ℕ)]'(by omega))) *
        g (fun r => w[(r : ℕ)]'(by omega)) ![] else 0
    have hf'I : ∀ K, f' (List.ofFn K) = (∏ r, S.gauge n t (K r)) * g K ![] := fun K => by
      simp [f']
    have hf' : d.KillsRelations (S.dim n) f' := (hker f').2 fun w hw => by
      simpa [hf'I, mul_div_cancel_left₀ _ (hg _)] using hgr w hw ![]
    have hc : ∀ K : Fin (S.dim n) → Fin (S.dim n), g K ![] =
        f' (List.ofFn J₀) / f (List.ofFn J₀) * (f (List.ofFn K) / ∏ r, S.gauge n t (K r)) :=
      fun K => by
        have h := hb.proportional f' f hf' hf (List.ofFn K) (List.ofFn J₀) List.length_ofFn
          List.length_ofFn
        rw [hf'I K] at h
        have := hg K
        field_simp
        linear_combination h
    simp only [hc, mul_smul, ← Finset.smul_sum, hD']
  · intro h
    have h₁ := (intertwines_vector_iff _).1 (h
      (Matrix.of fun I _ => f (List.ofFn I) / ∏ r, S.gauge n t (I r))
      fun w hw _ => (hker f).1 hf w hw) J₀
    simp only [Matrix.of_apply, hD'] at h₁
    exact smul_right_injective _ (div_ne_zero hJ₀ (hg J₀)) h₁

/-- **The relations of the classical quotient are the defining intertwiners of the quantum group.**
A matrix `X` has the intertwiners of the quantum group of a classical series with a form exactly
when the same matrix, in the basis of the vector braiding `d`, has the braiding, the cup, the cap
and, for an orthogonal group, the top form `f` as intertwiners.  Here `q` is no root of unity, and
`f` is a form on the top exterior power, not zero if there is such a form. -/
theorem forall_classicalRel_iff (hS : S ≠ .A)
    (hd : BMW.IsVector S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) d) (hn : S.minParam ≤ n)
    (ht : ∀ m : ℕ, 0 < m → (t ^ S.scale) ^ m ≠ 1) {f : List (Fin (S.dim n)) → k}
    (hf : d.KillsRelations (S.dim n) f)
    (hne : S.formParity = 1 → ∃ J : Fin (S.dim n) → Fin (S.dim n), f (List.ofFn J) ≠ 0) :
    (∀ a b m, ClassicalSeries.ClassicalRel d f a b m → Intertwines (rescale (S.gauge n t) X) m) ↔
      ∀ a b, ∀ g ∈ classicalIntertwiners S n t a b, Intertwines X g := by
  constructor
  · rintro h a b g (⟨-, hg⟩ | ⟨hC, rfl, rfl, hg⟩)
    · exact (forall_metricRel_iff hS hd).1 (fun a b m hm => h a b m (.metric hm)) a b g hg
    · have hC' := (ClassicalSeries.ne_C_iff hS).1 hC
      obtain ⟨J₀, hJ₀⟩ := hne hC'
      exact (forall_topForm_iff hS hC' hd hn ht hf hJ₀ fun a b m hm => h a b m (.metric hm)).1
        (h _ _ _ (.top hC')) g hg
  · intro h
    have hm := (forall_metricRel_iff hS hd).2 fun a b g hg => h a b g (Or.inl ⟨Or.inl hS, hg⟩)
    rintro a b m (hm' | hC)
    · exact hm _ _ m hm'
    · obtain ⟨J₀, hJ₀⟩ := hne hC
      exact (forall_topForm_iff hS hC hd hn ht hf hJ₀ hm).2 fun g hg =>
        h _ _ g (Or.inr ⟨(ClassicalSeries.ne_C_iff hS).2 hC, rfl, rfl, hg⟩)

end Classical

end Published3.Links.MetricIntertwiners
