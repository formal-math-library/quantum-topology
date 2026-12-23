import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.Coefficient
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Dual

/-!
# The span of the monomials on a word

The products `wordProd w m` of divided powers on a word span a submodule that is stable under the
raising operators and that the coproduct maps to the tensors of two of its elements. So a product
with a functional that kills this span kills it.

## Main definitions

* `Canon.DividedPresentation.wordSpan`: the span.
* `Canon.DividedPresentation.wordAnnihilator`: the functionals that vanish on it.

## Main statements

* `Canon.DividedPresentation.raising_mem_wordSpan`: stability under raising.
* `Canon.DividedPresentation.convMul_apply_eq_zero_of_mem_wordSpan`: the annihilator is an ideal.
-/

noncomputable section

open TensorProduct WithConv

namespace Canon

variable {I : Type*} {C : GeneralizedCartanMatrix I} {R : Type*} [CommRing R] {n : ℕ}

namespace DividedPresentation

variable (C R) in
/-- The span of the monomials in divided powers on a word. -/
def wordSpan (w : Fin n → I) : Submodule R (DividedPresentation C R) :=
  Submodule.span R (Set.range (wordProd w))

lemma wordProd_mem_wordSpan (w : Fin n → I) (m : Fin n →₀ ℕ) :
    wordProd w m ∈ wordSpan C R w :=
  Submodule.subset_span ⟨m, rfl⟩

lemma x_mul_mem_wordSpan {w : Fin n → I} {u : DividedPresentation C R} (i : I) (a : ℕ)
    (hu : u ∈ wordSpan C R w) : x i a * u ∈ wordSpan C R (Fin.cons i w : Fin (n + 1) → I) := by
  refine (Submodule.span_le.2 ?_ : wordSpan C R w ≤
    (wordSpan C R (Fin.cons i w : Fin (n + 1) → I)).comap (LinearMap.mulLeft R (x i a))) hu
  rintro _ ⟨m, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, ← wordProd_cons]
  exact wordProd_mem_wordSpan _ _

/-- The span on a word is stable under raising. -/
theorem raising_mem_wordSpan (l : I → ℤ) (i : I) : ∀ {n : ℕ} (w : Fin n → I) (p : ℕ)
    {u : DividedPresentation C R}, u ∈ wordSpan C R w → raising l i p u ∈ wordSpan C R w
  | 0, w, p, u, hu => by
    refine (Submodule.span_le.2 ?_ :
      wordSpan C R w ≤ (wordSpan C R w).comap (raising l i p)) hu
    rintro _ ⟨m, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, wordProd_nil, raising_one]
    split_ifs
    · exact Submodule.subset_span ⟨0, wordProd_nil _ _⟩
    · exact zero_mem _
  | n + 1, w, p, u, hu => by
    refine (Submodule.span_le.2 ?_ :
      wordSpan C R w ≤ (wordSpan C R w).comap (raising l i p)) hu
    rintro _ ⟨m, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ← m.cons_tail, ← Fin.cons_self_tail w, wordProd_cons]
    generalize w 0 = j
    have hv := wordProd_mem_weightPiece (C := C) (R := R) (Fin.tail w) m.tail
    have hm := wordProd_mem_wordSpan (C := C) (R := R) (Fin.tail w) m.tail
    rcases eq_or_ne j i with rfl | h
    · rw [raising_x_mul_self l j _ p hv]
      exact Submodule.sum_mem _ fun t _ =>
        zsmul_mem (x_mul_mem_wordSpan j _ (raising_mem_wordSpan l j _ _ hm)) _
    · rw [raising_x_mul_of_ne l h]
      exact x_mul_mem_wordSpan j _ (raising_mem_wordSpan l i _ p hm)

/-- The coproduct maps the span on a word to the tensors of two such. -/
lemma comul_mem_span_wordSpan : ∀ {n : ℕ} (w : Fin n → I) {u : DividedPresentation C R},
    u ∈ wordSpan C R w → Coalgebra.comul (R := R) u ∈
      Submodule.span R (Set.image2 (· ⊗ₜ[R] ·) (wordSpan C R w : Set _) (wordSpan C R w : Set _))
  | 0, w, u, hu => by
    refine (Submodule.span_le.2 ?_ : wordSpan C R w ≤
      (Submodule.span R _).comap (Coalgebra.comul (R := R))) hu
    rintro _ ⟨m, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, wordProd_nil, Bialgebra.comul_one]
    exact Submodule.subset_span ⟨1, Submodule.subset_span ⟨0, wordProd_nil _ _⟩, 1,
      Submodule.subset_span ⟨0, wordProd_nil _ _⟩, rfl⟩
  | n + 1, w, u, hu => by
    refine (Submodule.span_le.2 ?_ : wordSpan C R w ≤
      (Submodule.span R _).comap (Coalgebra.comul (R := R))) hu
    rintro _ ⟨m, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ← m.cons_tail, ← Fin.cons_self_tail w, wordProd_cons,
      Bialgebra.comul_mul, comul_x, Finset.sum_mul]
    refine Submodule.sum_mem _ fun p _ => ?_
    refine (Submodule.span_le.2 ?_ : _ ≤ (Submodule.span R _).comap
      (LinearMap.mulLeft R (x (w 0) p.1 ⊗ₜ[R] x (w 0) p.2)))
      (comul_mem_span_wordSpan (Fin.tail w) (wordProd_mem_wordSpan _ m.tail))
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact Submodule.subset_span ⟨_, x_mul_mem_wordSpan _ p.1 ha, _, x_mul_mem_wordSpan _ p.2 hb,
      (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm⟩

variable {A : Type*} [CommRing A] [Algebra R A]

/-- A product with a functional that kills the span on a word kills it. -/
theorem convMul_apply_eq_zero_of_mem_wordSpan {w : Fin n → I}
    {f : WithConv (DividedPresentation C R →ₗ[R] A)} (hf : ∀ u ∈ wordSpan C R w, f u = 0)
    (g : WithConv (DividedPresentation C R →ₗ[R] A)) {u : DividedPresentation C R}
    (hu : u ∈ wordSpan C R w) : (f * g) u = 0 :=
  convMul_apply_eq_zero (comul_mem_span_wordSpan w hu) (by
    rintro _ ⟨a, ha, b, _, rfl⟩
    simp [hf a ha])

variable (C R) in
/-- The functionals that vanish on the span on a word. -/
def wordAnnihilator (w : Fin n → I) :
    Submodule R (WithConv (DividedPresentation C R →ₗ[R] R)) where
  carrier := {f | ∀ u ∈ wordSpan C R w, f u = 0}
  add_mem' {f g} hf hg u hu := by simp [hf u hu, hg u hu]
  zero_mem' _ _ := rfl
  smul_mem' a f hf u hu := by simp [hf u hu]

lemma mem_wordAnnihilator {w : Fin n → I} {f : WithConv (DividedPresentation C R →ₗ[R] R)} :
    f ∈ wordAnnihilator C R w ↔ ∀ m, f (wordProd w m) = 0 := by
  refine ⟨fun h m => h _ (wordProd_mem_wordSpan w m), fun h u hu => ?_⟩
  exact (Submodule.span_le.2 (by rintro _ ⟨m, rfl⟩; exact h m) :
    wordSpan C R w ≤ LinearMap.ker f.ofConv) hu

/-- The functionals that vanish on the span on a word form an ideal. -/
lemma mul_mem_wordAnnihilator {w : Fin n → I} {f : WithConv (DividedPresentation C R →ₗ[R] R)}
    (hf : f ∈ wordAnnihilator C R w) (g : WithConv (DividedPresentation C R →ₗ[R] R)) :
    f * g ∈ wordAnnihilator C R w :=
  fun _ hu => convMul_apply_eq_zero_of_mem_wordSpan hf g hu

end DividedPresentation

end Canon

end
