import Canon.Lemmas.Links5.Connection.Level
import Canon.Lemmas.VonNeumann.WeakClosure
import Canon.VonNeumann.Hyperfinite

/-!
# The string algebra of a graph is hyperfinite

The strings of one length act by a finite-dimensional algebra of operators. These algebras increase
with the length, and together they generate the string algebra.

## Main results

* `Links5.injective_ofLevel`: the strings of one length are linearly independent.
* `Links5.sum_weight_mul_card_path`: the number of paths of one length, counted with the weights.
* `Links5.isHyperfiniteB_stringAlgebra`: the string algebra is hyperfinite.
-/

open VonNeumannAlgebra
open scoped InnerProductSpace Matrix ComplexOrder

noncomputable section

namespace Links5

open Published5 PointedGraph PathSystem

variable (L : PointedGraph)

/-! ### The trace of the unit -/

theorem stringTrace_one (n : ℕ) :
    stringTrace n (fun w => (1 : Matrix (L.Path n w) (L.Path n w) ℂ)) = 1 := by
  induction n with
  | zero =>
    rw [stringTrace_apply, pow_zero, one_mul]
    refine (Finset.sum_eq_single L.base (fun w _ hw => ?_)
      fun h => absurd (Finset.mem_univ _) h).trans ?_
    · have : IsEmpty (L.Path 0 w) := ⟨fun p => hw p.down.symm⟩
      rw [Matrix.trace_one, Fintype.card_of_isEmpty, Nat.cast_zero, mul_zero]
    · have : Unique (L.Path 0 L.base) := ⟨⟨⟨rfl⟩⟩, fun ⟨_⟩ => rfl⟩
      rw [Matrix.trace_one, Fintype.card_unique, L.weight_base, Nat.cast_one, Complex.ofReal_one,
        mul_one]
  | succ n ih =>
    exact (congrArg (stringTrace (n + 1)) (funext fun w => (amplify_one w).symm)).trans
      ((stringTrace_amplify n _).trans ih)

/-- The paths of length `n` from the base vertex, counted with the weights of their ends. -/
theorem sum_weight_mul_card_path (n : ℕ) :
    ∑ w, L.weight w * (Fintype.card (L.Path n w) : ℝ) = L.norm ^ n := by
  have h := stringTrace_one L n
  rw [stringTrace_apply, inv_pow, inv_mul_eq_one₀] at h
  · refine Complex.ofReal_injective (Eq.trans ?_ ((Complex.ofReal_pow _ _).trans h).symm)
    simp
  · exact pow_ne_zero n (Complex.ofReal_ne_zero.2 L.norm_pos.ne')

theorem norm_vacuum : ‖L.vacuum‖ = 1 := by
  obtain ⟨n, h⟩ := (norm_vector_sq (PathSystem.id L.paths)).exists
  have h1 : (stringTrace n fun w =>
      ((PathSystem.id L.paths).1 n w)ᴴ * (PathSystem.id L.paths).1 n w) = 1 := by
    refine (congrArg (stringTrace n) (funext fun w => ?_)).trans (stringTrace_one L n)
    exact (congrArg (· * _) Matrix.conjTranspose_one).trans (Matrix.one_mul _)
  rw [h1, Complex.one_re] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-! ### The strings of one length -/

/-- Different combinations of strings of one length are different vectors. -/
theorem injective_ofLevel (n : ℕ) : Function.Injective (ofLevel L.paths n) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h := inner_ofLevel x x
  rw [hx, inner_zero_left, stringTrace_apply] at h
  have h1 := (mul_eq_zero.1 h.symm).resolve_left
    (pow_ne_zero n (inv_ne_zero (Complex.ofReal_ne_zero.2 L.norm_pos.ne')))
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => mul_nonneg
    (Complex.zero_le_real.2 (L.weight_pos w).le)
    (Matrix.posSemidef_conjTranspose_mul_self (x w)).trace_nonneg).1 h1
  exact funext fun w => Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1
    ((mul_eq_zero.1 (h2 w (Finset.mem_univ w))).resolve_left
      (Complex.ofReal_ne_zero.2 (L.weight_pos w).ne'))

variable {L} in
theorem StartsAt.eq_amplify {n : ℕ} {a : L.Strings} (h : StartsAt n a) {m : ℕ} (hm : n ≤ m) :
    a.1 (m + 1) = amplify L.Edge (a.1 m) :=
  funext fun w => (Matrix.mul_one _).symm.trans ((h m hm w).trans (Matrix.one_mul _))

variable {L} in
theorem startsAt_of_eq_amplify {n : ℕ} {a : L.Strings}
    (h : ∀ m, n ≤ m → a.1 (m + 1) = amplify L.Edge (a.1 m)) : StartsAt n a := fun m hm w =>
  (Matrix.mul_one _).trans ((congrFun (h m hm) w).trans (Matrix.one_mul _).symm)

/-- The operators of the strings that start at the length `n`. -/
def levelOperators (n : ℕ) : StarSubalgebra ℂ (L.paths.Space →L[ℂ] L.paths.Space) where
  carrier := {x | ∃ a : L.Strings, StartsAt n a ∧ toCLM a = x}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨PathSystem.comp a b, ha.comp hb, toCLM_comp a b⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a + b, startsAt_of_eq_amplify fun m hm => ?_, map_add _ _ _⟩
    refine (congrArg₂ (· + ·) (ha.eq_amplify hm) (hb.eq_amplify hm)).trans ?_
    exact funext fun w => (amplify_add _ _ w).symm
  algebraMap_mem' r := by
    refine ⟨r • PathSystem.id L.paths, startsAt_of_eq_amplify fun m hm => funext fun w => ?_, ?_⟩
    · exact (congrArg (r • ·) (amplify_one w).symm).trans (amplify_smul r _ w).symm
    · rw [Algebra.algebraMap_eq_smul_one, ← toCLM_id]
      exact map_smul _ _ _
  star_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨dagger a, startsAt_of_eq_amplify fun m hm => funext fun w => ?_,
      (adjoint_toCLM a).symm⟩
    exact (congrArg Matrix.conjTranspose (congrFun (ha.eq_amplify hm) w)).trans
      (amplify_conjTranspose _ w)

theorem monotone_levelOperators : Monotone (levelOperators L) :=
  monotone_nat_of_le_succ fun _ _ ⟨a, ha, h⟩ => ⟨a, ha.succ, h⟩

theorem iUnion_levelOperators :
    ⋃ n, (levelOperators L n : Set (L.paths.Space →L[ℂ] L.paths.Space)) =
      Set.range fun a : L.Strings => toCLM a := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun n x ⟨a, _, h⟩ => ⟨a, h⟩) ?_
  rintro _ ⟨a, rfl⟩
  exact Set.mem_iUnion.2 ((eventually_startsAt a).exists.imp fun n h => ⟨a, h, rfl⟩)

theorem finiteDimensional_levelOperators (n : ℕ) :
    FiniteDimensional ℂ (levelOperators L n) := by
  let f : levelOperators L n →ₗ[ℂ] LinearMap.range (ofLevel L.paths n) :=
    { toFun x := ⟨x.1 L.vacuum, by
        obtain ⟨_, a, ha, rfl⟩ := x
        exact ⟨a.1 n, (ofLevel_eq_vector ha).trans (toCLM_vacuum a).symm⟩⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine FiniteDimensional.of_injective f ((injective_iff_map_eq_zero f).2 fun x hx => ?_)
  refine Subtype.ext ((isCyclicSeparating L).eq_zero ?_ (congrArg Subtype.val hx))
  obtain ⟨_, a, -, rfl⟩ := x
  exact toCLM_mem a

/-- **The string algebra of a graph is hyperfinite.** -/
theorem isHyperfiniteB_stringAlgebra : L.stringAlgebra.IsHyperfiniteB := by
  refine ⟨levelOperators L, monotone_levelOperators L, finiteDimensional_levelOperators L, ?_⟩
  rw [WeakClosure.closure_image_iUnion _ (monotone_levelOperators L), iUnion_levelOperators]
  refine congrArg _ (Set.ext fun x => Iff.trans ?_ (mem_bicommutant_iff (A := L.stringOperators)))
  refine ⟨fun h => stringAlgebra_le h, fun h => bicommutant_le ?_ h⟩
  rintro _ ⟨a, rfl⟩
  exact toCLM_mem a

end Links5
