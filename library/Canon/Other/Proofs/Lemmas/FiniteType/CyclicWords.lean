import Canon.Other.Proofs.FiniteType.KashiwaraVergne.FreeLie
import Canon.Other.Proofs.Lemmas.FiniteType.Series.Free
import Mathlib.Data.List.Rotate

/-!
# Detecting cyclic words by sums over rotations
-/

namespace Canon.CyclicWords

open Canon.FreeSeries Canon.GradedCompletion

variable {R : Type*} [CommRing R] {X : Type*}

theorem sum_range_periodic {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n k : ℕ)
    (hg : ∀ i, g (i + n) = g i) :
    ∑ i ∈ Finset.range n, g (i + k) = ∑ i ∈ Finset.range n, g i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih]
    rcases n with _ | n
    · simp
    · rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun i => g (i + k))]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by rw [show i + (k + 1) = i + 1 + k by omega]
      · rw [zero_add, show n + (k + 1) = k + (n + 1) by omega, hg]

/-- The sum of the coefficients of an element of the free algebra at the rotations of `w`. -/
noncomputable def rotationSumAlg (w : List X) : FreeAlgebra R X →ₗ[R] R where
  toFun a := ∑ i ∈ Finset.range w.length,
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid a).coeff (FreeMonoid.ofList (w.rotate i))
  map_add' a b := by simp [Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.mul_sum]

theorem rotationSumAlg_wordProd_comm (w u v : List X) :
    rotationSumAlg (R := R) w (wordProd (u ++ v)) = rotationSumAlg w (wordProd (v ++ u)) := by
  classical
  have hvu : v ++ u = (u ++ v).rotate u.length := by simp [List.rotate_append_length_eq]
  simp only [rotationSumAlg, LinearMap.coe_mk, AddHom.coe_mk, equiv_wordProd,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, EmbeddingLike.apply_eq_iff_eq]
  conv_rhs => rw [← sum_range_periodic _ w.length u.length fun i => by
    simp [← List.rotate_mod w (i + w.length)]]
  refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
  rw [hvu, ← List.rotate_rotate w i u.length, List.rotate_eq_rotate]

theorem freeAlgebra_span_wordProd :
    Submodule.span R (Set.range (wordProd : List X → FreeAlgebra R X)) = ⊤ := by
  refine top_unique fun a _ => ?_
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨[], by simp [wordProd]⟩)
  | grade1 i => exact Submodule.subset_span ⟨[i], by simp [wordProd]⟩
  | mul a b ha hb =>
    have h : ∀ a ∈ Submodule.span R (Set.range (wordProd : List X → FreeAlgebra R X)),
        ∀ b ∈ Submodule.span R (Set.range (wordProd : List X → FreeAlgebra R X)),
          a * b ∈ Submodule.span R (Set.range (wordProd : List X → FreeAlgebra R X)) := by
      intro a ha b hb
      have := Submodule.mul_mem_mul ha hb
      rw [Submodule.span_mul_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
      exact ⟨u ++ v, wordProd_append u v⟩
    exact h a (ha trivial) b (hb trivial)
  | add a b ha hb => exact Submodule.add_mem _ (ha trivial) (hb trivial)

theorem rotationSumAlg_mul_comm (w : List X) (a b : FreeAlgebra R X) :
    rotationSumAlg w (a * b) = rotationSumAlg w (b * a) := by
  have h : (LinearMap.mul R (FreeAlgebra R X)).compr₂ (rotationSumAlg w) =
      (LinearMap.mul R (FreeAlgebra R X)).flip.compr₂ (rotationSumAlg w) := by
    refine LinearMap.ext_on_range freeAlgebra_span_wordProd fun u => ?_
    refine LinearMap.ext_on_range freeAlgebra_span_wordProd fun v => ?_
    simpa [← wordProd_append] using rotationSumAlg_wordProd_comm w u v
  exact LinearMap.congr_fun (LinearMap.congr_fun h a) b

/-- The sum of the coefficients of a series at the rotations of `w`, on series of cyclic words. -/
noncomputable def rotationSum (w : List X) : CyclicWords R X →ₗ[R] R :=
  (cyclicRelations R X).liftQ (rotationSumAlg w ∘ₗ component w.length) fun s hs => by
    rcases w with _ | ⟨a, l⟩
    · simp [rotationSumAlg]
    · have h : component (l.length + 1) s ∈ commutatorSpan R X := by
        simp only [cyclicRelations, Submodule.mem_iInf, Submodule.mem_comap] at hs
        exact hs _
      rw [commutatorSpan] at h
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      refine Submodule.span_induction (p := fun y _ => rotationSumAlg (a :: l) y = 0) ?_ ?_ ?_ ?_ h
      · rintro _ ⟨⟨p, q⟩, rfl⟩
        simp [rotationSumAlg_mul_comm (a :: l) p q]
      · simp
      · intro p q _ _ hp hq; simp [hp, hq]
      · intro r p _ hp; simp [hp]

theorem rotationSum_tr (w : List X) (s : FreeSeries R X) :
    rotationSum w (CyclicWords.tr R X s) =
      ∑ i ∈ Finset.range w.length, coeff (w.rotate i) s := by
  simp [rotationSum, CyclicWords.tr, rotationSumAlg, coeff]

theorem tr_mul_comm (a b : FreeSeries R X) :
    CyclicWords.tr R X (a * b) = CyclicWords.tr R X (b * a) := by
  refine (Submodule.Quotient.eq _).mpr ?_
  simp only [cyclicRelations, Submodule.mem_iInf, Submodule.mem_comap, map_sub, component_mul]
  intro n
  rw [← Finset.Nat.sum_antidiagonal_swap (f := fun p => component p.1 b * component p.2 a),
    ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun p _ => Submodule.subset_span ⟨(_, _), rfl⟩

end Canon.CyclicWords
