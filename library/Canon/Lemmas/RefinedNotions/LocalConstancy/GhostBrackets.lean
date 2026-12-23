/-
The brackets with constant ghosts in the theory of gauged translations.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Derivative
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder.Parts
import Canon.Lemmas.RefinedNotions.LocalConstancy.GaugedTranslations
import Canon.Lemmas.RefinedNotions.LocalConstancy.TranslationHomotopy

/-!
# Brackets with constant ghosts

Brackets of first order with constant coefficients see of a constant field in one of their places
only the terms that differentiate another place.  In the theory of gauged translations the constant
ghosts act by the derivatives along the axes, so the derivatives of observables in their directions
are homotopies for the infinitesimal translations.

## Main results

* `BVTheory.compositeFamily_constantField`: an operator after a field without arguments.
* `RefinedNotions.LocalConstancy.tableBracket_insertField`: a bracket with a constant field.
* `RefinedNotions.LocalConstancy.ceDifferential_add_ghost`: Cartan's formula for constant ghosts.
-/

open BVTheory FurtherNotions.PolyDifferential
open FurtherTheory.BVExamples (euclideanBundle)
open scoped Manifold ContDiff

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M}

/-- A field without arguments takes no other operator. -/
theorem compositeFamily_constantField_left (u : M → Fin E.size → ℝ) (Q : (k : ℕ) → MultiOp E k)
    (q : ℕ) (s : Kernel E q) : compositeFamily (constantField u) Q q s = 0 := by
  have h : ∀ j (t : Kernel E (1 + j)), constantField u (1 + j) t = 0 := fun j t => by
    cases j <;> rfl
  exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun _ _ => h _ _

/-- An operator after a field without arguments is the operator with the field in the first
place. -/
theorem compositeFamily_constantField {e : ℤ} {P : (k : ℕ) → MultiOp E k}
    (hP : ∀ k, IsInsertion e (P k)) (u : M → Fin E.size → ℝ) (q : ℕ) (s : Kernel E q) :
    compositeFamily P (constantField u) q s = P (1 + q) (insertField u s) := by
  have h0 : ∀ k, P k 0 = 0 := fun k => by
    simpa using (hP k).map_smul 0 (s := 0) contMDiff_const
  have h1 : shuffles 0 q = {1} := by
    have hcard := card_shuffles_mul 0 q
    obtain ⟨σ, hσ⟩ := Finset.card_eq_one.1 (by simpa [Nat.factorial_ne_zero] using hcard)
    have h : 1 ∈ shuffles 0 q := Finset.mem_filter.2 ⟨Finset.mem_univ _,
      Subsingleton.strictMono _, fun _ _ hij => Nat.add_lt_add_left hij 0⟩
    rw [hσ, Finset.mem_singleton] at h
    rw [hσ, h]
  rw [compositeFamily, Finset.sum_eq_single ⟨(0, q), Finset.mem_antidiagonal.2 (Nat.zero_add q)⟩
    (fun p _ hp => ?_) fun h => absurd (Finset.mem_univ _) h, h1, Finset.sum_singleton, reindex_one]
  · refine congrArg (P (1 + q)) (funext fun y => funext fun γ => ?_)
    change castKernel _ s (Fin.append Fin.elim0 (y ∘ Fin.natAdd 1))
      (Fin.append Fin.elim0 (γ ∘ Fin.natAdd 1)) * u _ _ = _
    simp [insertField, castKernel, Fin.elim0_append, Function.comp_def, mul_comm]
  · obtain ⟨⟨a, c⟩, hac⟩ := p
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := Nat.exists_eq_succ_of_ne_zero fun h : a = 0 =>
      hp (Subtype.ext (Prod.ext h (by
        have := Finset.mem_antidiagonal.1 hac
        simp only at this
        change c = q
        omega)))
    exact Finset.sum_eq_zero fun π _ => h0 _

end BVTheory

namespace RefinedNotions.LocalConstancy

section

variable {n k : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {s : Kernel E k}

/-- Derivatives in the place of a constant field vanish. -/
theorem slotDeriv_insertField_castAdd (hs : IsSmoothKernel s) (u : Fin E.size → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    slotDeriv (Fin.castAdd k 0) w (insertField (fun _ => u) s) = 0 := by
  funext y α
  rw [slotDeriv_eq_deriv w (isSmoothKernel_insertField contMDiff_const hs)]
  simp [insertField, Function.comp_def, Fin.ext_iff]

/-- Derivatives in the other places pass a constant field. -/
theorem slotDeriv_insertField_natAdd (hs : IsSmoothKernel s) (u : Fin E.size → ℝ) (j : Fin k)
    (w : EuclideanSpace ℝ (Fin n)) :
    slotDeriv (Fin.natAdd 1 j) w (insertField (fun _ => u) s) =
      insertField (fun _ => u) (slotDeriv j w s) := by
  funext y α
  rw [slotDeriv_eq_deriv w (isSmoothKernel_insertField contMDiff_const hs), insertField,
    slotDeriv_eq_deriv w hs, ← deriv_const_mul_field]
  refine congrArg (fun f => deriv f 0) (funext fun t => ?_)
  refine congrArg (fun z => u _ * s z _) (funext fun i => ?_)
  simp [Pi.single_apply, Fin.ext_iff]

end

variable {n N : ℕ} {deg : Fin N → ℤ}

/-- **A bracket with a constant field**: when for each component one term of the binary bracket
with the component `g` in the first place differentiates the second place, and this is the
derivative of the same component in the direction `i`, the constant field acts by this
derivative. -/
theorem tableBracket_insertField {L : Fin N → List (FirstOrderTerm n N 1)}
    {Q : Fin N → List (FirstOrderTerm n N 2)} {g : Fin N} {i : Fin n}
    (h : ∀ a, (((Q a).filter fun t => t.place = 1 ∧ t.word 0 = g).map fun t =>
      (t.coeff, t.word 1, t.dir)) = [(1, a, i)]) :
    ∀ (q : ℕ) {s : Kernel (euclideanBundle n deg) q}, IsSmoothKernel s →
      tableBracket L Q (1 + q) (insertField (fun _ => Pi.single g (-1)) s) =
        -partialFamily (EuclideanSpace.single i 1) q s
  | 0, s, hs => by
    funext x a
    refine (List.sum_eq_zero fun c hc => ?_).trans neg_zero.symm
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hc
    rw [Subsingleton.elim t.place (Fin.castAdd 0 0), slotDeriv_insertField_castAdd hs]
    exact mul_zero _
  | 1, s, hs => by
    funext x a
    let p : FirstOrderTerm n N 2 → Prop := fun t => t.place = 1 ∧ t.word 0 = g
    let f : FirstOrderTerm n N 2 → ℝ := fun t => t.coeff *
      slotDeriv t.place (EuclideanSpace.single t.dir 1)
        (insertField (fun _ => Pi.single g (-1)) s) (fun _ => x) t.word
    let F : ℤ × Fin N × Fin n → ℝ := fun c =>
      -(c.1 * slotDeriv 0 (EuclideanSpace.single c.2.2 1) s (fun _ => x) fun _ => c.2.1)
    have hplace : ∀ t : FirstOrderTerm n N 2, t.place = 1 → f t = t.coeff *
        ((Pi.single g (-1) : Fin N → ℝ) (t.word 0) *
          slotDeriv 0 (EuclideanSpace.single t.dir 1) s (fun _ => x) fun _ => t.word 1) :=
      fun t ht => by
        simp only [f, ht]
        rw [show (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) from rfl, slotDeriv_insertField_natAdd hs]
        refine congrArg (fun γ => (t.coeff : ℝ) * ((Pi.single g (-1) : Fin N → ℝ) (t.word 0) *
          slotDeriv 0 (EuclideanSpace.single t.dir 1) s (fun _ => x) γ)) (funext fun j => ?_)
        rw [Subsingleton.elim j 0]
        rfl
    have hF : ∀ t, p t → f t = F (t.coeff, t.word 1, t.dir) := fun t ht => by
      rw [hplace t ht.1, ht.2]
      simp [F]
    have h0 : ∀ t, ¬p t → f t = 0 := fun t ht => by
      by_cases h1 : t.place = 1
      · rw [hplace t h1, Pi.single_eq_of_ne fun h2 => ht ⟨h1, h2⟩]
        simp
      · simp only [f, show t.place = Fin.castAdd 1 0 from Fin.ext (by
          have := t.place.isLt
          simp only [Fin.ext_iff] at h1
          simp
          omega), slotDeriv_insertField_castAdd hs]
        exact mul_zero _
    calc ((Q a).map f).sum = (((Q a).filter p).map f).sum := by
          rw [← List.sum_map_filter_add_sum_map_filter_not p f (Q a), add_eq_left]
          refine List.sum_eq_zero fun c hc => ?_
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
          exact h0 t (by simpa using (List.mem_filter.1 ht).2)
      _ = ((((Q a).filter p).map fun t => (t.coeff, t.word 1, t.dir)).map F).sum := by
          rw [List.map_map]
          exact congrArg List.sum (List.map_congr_left fun t ht =>
            hF t (by simpa using (List.mem_filter.1 ht).2))
      _ = _ := by
          rw [h a]
          simp [F, partialFamily]
  | q + 2, s, _ => by
    have h0 : ∀ m, m = q + 3 → ∀ v : Kernel (euclideanBundle n deg) m,
        tableBracket L Q m v = 0 := by
      rintro _ rfl v
      rfl
    exact (h0 _ (by omega) _).trans neg_zero.symm

variable {U : Set (EuclideanSpace ℝ (Fin 2))} {d : ℤ}

/-- The constant ghosts are insertions. -/
theorem isInsertion_ghost (i : Fin 2) (k : ℕ) : IsInsertion (-1)
    (constantField (E := gaugedTranslations.bundle) (fun _ => Pi.single (ghost i 0) (-1)) k) :=
  isInsertion_constantField contMDiff_const (fun _ c hc => Function.update_of_ne (by
      rintro rfl
      exact hc (by fin_cases i <;> rfl)) _ _)
    (projectField_of_proj_eq_one (fun _ => rfl) _) k

/-- The commutator of a constant ghost and the brackets. -/
theorem compositeFamily_ghost (i : Fin 2) (q : ℕ) {s : Kernel gaugedTranslations.bundle q}
    (hs : IsSmoothKernel s) :
    compositeFamily gaugedTranslations.bracket
          (constantField fun _ => Pi.single (ghost i 0) (-1)) q s +
        compositeFamily (constantField fun _ => Pi.single (ghost i 0) (-1))
          gaugedTranslations.bracket q s =
      -partialFamily (EuclideanSpace.single i 1) q s := by
  rw [compositeFamily_constantField gaugedTranslations.isInsertion_bracket,
    compositeFamily_constantField_left, add_zero]
  exact tableBracket_insertField (by revert i; decide +kernel) q hs

/-- **Cartan's formula**: the derivative of observables in the direction of a constant ghost is a
homotopy for the infinitesimal translation. -/
theorem ceDifferential_add_ghost (i : Fin 2) {O : Jet gaugedTranslations.bundle}
    (hO : IsClassicalObservable U d O) :
    gaugedTranslations.ceDifferential
          (coderivation (-1) (constantField fun _ => Pi.single (ghost i 0) (-1)) O) +
        coderivation (-1) (constantField fun _ => Pi.single (ghost i 0) (-1))
          (gaugedTranslations.ceDifferential O) =
      coderivation 0 (partialFamily (EuclideanSpace.single i 1)) O :=
  gaugedTranslations.ceDifferential_add_coderivation (isInsertion_ghost i)
    exists_compact_constantField (isInsertion_partialFamily _ fun _ => rfl)
    (fun q _ hs => compositeFamily_ghost i q hs) hO

end RefinedNotions.LocalConstancy
