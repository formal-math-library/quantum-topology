/-
Projective varieties as sets of zeros of homogeneous polynomials.
-/
import Canon.Lemmas.Supplements.ComplexVariety.Irreducible
import Canon.Lemmas.Supplements.ComplexVariety.ProjectiveEmbedding

/-!
# Zeros of homogeneous polynomials

The closed sets of a projective space are the sets of zeros of finitely many homogeneous
polynomials, and on such a set the regular functions are locally the quotients of two homogeneous
polynomials of the same degree.  Every projective variety is isomorphic to one of these sets.

## Main results

* `Supplements.isRegularAt_iff_isHomogeneous`: the regular functions.
* `Supplements.isZariskiClosedPair_iff_isHomogeneous`: the closed sets.
* `Supplements.exists_equiv_hypersurface`: projective varieties.
-/

open FurtherTheory Module Module.Grassmannian MvPolynomial FurtherNotions Set WeightFiltration

namespace Supplements

attribute [local instance] Grassmannian.classicalTopology

variable {n : ℕ} {Z : Set (Grassmannian ℂ (Fin n → ℂ) 1 × Grassmannian ℂ (Fin n → ℂ) 0)}

/-- If a polynomial vanishes at the multiples of a vector, then so do its homogeneous components. -/
private theorem eval_homogeneousComponent_eq_zero {p : MvPolynomial (Fin n) ℂ} {v : Fin n → ℂ}
    (h : ∀ t : ℂ, t ≠ 0 → eval (t • v) p = 0) (d : ℕ) : eval v (homogeneousComponent d p) = 0 := by
  let F : Polynomial ℂ := ∑ i ∈ Finset.range (p.totalDegree + 1),
    .monomial i (eval v (homogeneousComponent i p))
  have hF : F = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.finite_singleton 0).infinite_compl.mono
      fun t ht => ?_)
    have := h t ht
    rw [← sum_homogeneousComponent p, map_sum] at this
    simpa [F, Polynomial.eval_finsetSum, mul_comm,
      eval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous _ p)] using this
  by_cases hd : p.totalDegree < d
  · rw [homogeneousComponent_eq_zero _ _ hd, map_zero]
  · have := congrArg (Polynomial.coeff · d) hF
    simpa [F, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Nat.lt_succ_iff,
      not_lt.1 hd] using this

/-- The multiples of a coframe are coframes. -/
theorem isCoframe_smul {W : Grassmannian ℂ (Fin n → ℂ) 1} {φ : Fin 1 → Dual ℂ (Fin n → ℂ)}
    (hφ : W.IsCoframe φ) {t : ℂ} (ht : t ≠ 0) : W.IsCoframe (t • φ) :=
  (iInf_congr fun _ => LinearMap.ker_smul _ _ ht).trans hφ

/-- On a closed subset of a projective space a function is regular at a point when near the point it
is the quotient of two homogeneous polynomials of the same degree in the homogeneous coordinates. -/
theorem isRegularAt_iff_isHomogeneous {z : Z → ℂ} {x : Z} : FurtherNotions.IsRegularAt z x ↔
    ∃ (d : ℕ) (P Q : MvPolynomial (Fin n) ℂ), P.IsHomogeneous d ∧ Q.IsHomogeneous d ∧
      x.1 ∉ hypersurface Q ∧ ∀ (y : Z) φ, y.1 ∉ hypersurface Q → y.1.1.IsCoframe φ →
        z y = eval (homogeneousCoord φ) P / eval (homogeneousCoord φ) Q := by
  constructor
  · rintro ⟨P, Q, hQ, h⟩
    choose s hs using exists_eval_homogeneousCoord (n := n)
    have key (y : Z) (φ) (hφ : y.1.1.IsCoframe φ) (d : ℕ) :
        eval (homogeneousCoord φ) (homogeneousComponent d (s Q)) * z y =
          eval (homogeneousCoord φ) (homogeneousComponent d (s P)) := by
      have := eval_homogeneousComponent_eq_zero (p := C (z y) * s Q - s P)
        (v := homogeneousCoord φ) (fun t ht => ?_) d
      · rw [map_sub, map_sub, homogeneousComponent_C_mul, map_mul, eval_C, sub_eq_zero] at this
        rw [← this, mul_comm]
      · have := h y _ _ (isCoframe_smul hφ ht) (isCoframe_fin_zero _ 0)
        rw [← hs, ← hs] at this
        rw [map_sub, map_mul, eval_C, mul_comm, sub_eq_zero]
        exact this
    obtain ⟨φ, hφ⟩ := exists_isCoframe x.1.1
    obtain ⟨d, hd⟩ : ∃ d, eval (homogeneousCoord φ) (homogeneousComponent d (s Q)) ≠ 0 := by
      by_contra! h0
      refine hQ φ 0 hφ (isCoframe_fin_zero _ 0) ?_
      rw [← hs, ← sum_homogeneousComponent (s Q), map_sum]
      exact Finset.sum_eq_zero fun d _ => h0 d
    have hQd := homogeneousComponent_isHomogeneous d (s Q)
    refine ⟨d, _, _, homogeneousComponent_isHomogeneous d (s P), hQd,
      fun h0 => hd (h0 φ hφ), fun y φ hy hφ => ?_⟩
    rw [← key y φ hφ, mul_div_cancel_left₀ _ fun h0 => hy ((mem_hypersurface_iff hQd hφ).2 h0)]
  · rintro ⟨d, P, Q, hP, hQ, hx, h⟩
    let k (j : Fin n) : (Fin 1 → Fin n → ℂ) ⊕ (Fin 0 → Fin n → ℂ) := .inl fun _ => Pi.single j 1
    have key (φ ψ) (R : MvPolynomial (Fin n) ℂ) :
        eval (pairCoord φ ψ) (rename k R) = eval (homogeneousCoord φ) R := by
      rw [eval_rename]
      exact congrArg (eval · R) (funext fun j => (homogeneousCoord_eq_pluckerCoord φ j).symm)
    refine ⟨rename k (Q * P), rename k (Q * Q), fun φ ψ hφ _ => ?_, fun y φ ψ hφ _ => ?_⟩
    · rw [key, map_mul, mul_self_ne_zero]
      exact fun h0 => hx ((mem_hypersurface_iff hQ hφ).2 h0)
    · rw [key, key, map_mul, map_mul]
      by_cases hy : eval (homogeneousCoord φ) Q = 0
      · simp [hy]
      · rw [h y φ (fun h0 => hy ((mem_hypersurface_iff hQ hφ).1 h0)) hφ]
        field_simp

/-- **The closed sets of a projective space** are the sets of zeros of finitely many homogeneous
polynomials in the homogeneous coordinates. -/
theorem isZariskiClosedPair_iff_isHomogeneous : IsZariskiClosedPair Z ↔
    ∃ S : Finset (MvPolynomial (Fin n) ℂ), (∀ P ∈ S, ∃ d, P.IsHomogeneous d) ∧
      Z = {W | ∀ P ∈ S, W ∈ hypersurface P} := by
  constructor
  · intro hZ
    let S : Set (MvPolynomial (Fin n) ℂ) :=
      {P | (∃ d, P.IsHomogeneous d) ∧ Z ⊆ hypersurface P}
    obtain ⟨S', hS', h⟩ :=
      (Submodule.fg_span_iff_fg_span_finset_subset S).1 (IsNoetherian.noetherian (Ideal.span S))
    refine ⟨S', fun P hP => (hS' hP).1, Subset.antisymm (fun W hW P hP => (hS' hP).2 hW)
      fun W hW => ?_⟩
    by_contra hWZ
    obtain ⟨q, -, -, -, hq, hqZ⟩ := exists_bihomogeneous_separating hZ hWZ
    obtain ⟨Q, hQ⟩ := exists_eval_homogeneousCoord q
    obtain ⟨φ, hφ⟩ := exists_isCoframe W.1
    obtain ⟨d, hd⟩ : ∃ d, eval (homogeneousCoord φ) (homogeneousComponent d Q) ≠ 0 := by
      by_contra! h0
      refine hq φ 0 hφ (isCoframe_fin_zero _ 0) ?_
      rw [← hQ, ← sum_homogeneousComponent Q, map_sum]
      exact Finset.sum_eq_zero fun d _ => h0 d
    have hQS : homogeneousComponent d Q ∈ Ideal.span S :=
      Ideal.subset_span ⟨⟨d, homogeneousComponent_isHomogeneous d Q⟩, fun x hx ψ hψ =>
        eval_homogeneousComponent_eq_zero (fun t ht => (hQ (t • ψ) 0).trans
          (hqZ _ hx _ _ (isCoframe_smul hψ ht) (isCoframe_fin_zero _ 0))) d⟩
    refine hd ((Submodule.span_le (p := RingHom.ker (eval (homogeneousCoord φ)))).2 ?_ (h.le hQS))
    exact fun P hP => hW P hP φ hφ
  · rintro ⟨S, hS, rfl⟩
    convert isZariskiClosedPair_iInter fun P : S =>
      isZariskiClosedPair_hypersurface (hS P P.2).choose_spec using 1
    ext W
    simp

/-- **Projective varieties** are isomorphic to the sets of zeros of finitely many homogeneous
polynomials in a projective space.  The regular functions correspond to those that are locally
quotients of two homogeneous polynomials of the same degree. -/
theorem exists_equiv_hypersurface {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {a b : ℕ} {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} (hZ : IsZariskiClosedPair Z) :
    ∃ (n : ℕ) (S : Finset (MvPolynomial (Fin n) ℂ)), (∀ P ∈ S, ∃ d, P.IsHomogeneous d) ∧
      ∃ s : Z ≃ {W | ∀ P ∈ S, W ∈ hypersurface P}, ∀ (z : Z → ℂ) x,
        (ComplexVariety.ofPair hZ).IsRegularAt z x ↔
          ∃ (d : ℕ) (P Q : MvPolynomial (Fin n) ℂ), P.IsHomogeneous d ∧ Q.IsHomogeneous d ∧
            (s x).1 ∉ hypersurface Q ∧
              ∀ y φ, (s y).1 ∉ hypersurface Q → (s y).1.1.IsCoframe φ →
                z y = eval (homogeneousCoord φ) P / eval (homogeneousCoord φ) Q := by
  obtain ⟨n, Z', hZ', s, hs, hs'⟩ := exists_isRegularMap_projectiveSpace hZ
  obtain ⟨S, hS, rfl⟩ := isZariskiClosedPair_iff_isHomogeneous.1 hZ'
  rw [isRegularMap_ofPair_iff, isRegularOver_coe_iff,
    isRegularPairMap_iff_isRegularAt] at hs hs'
  refine ⟨n, S, hS, s, fun z x => ?_⟩
  rw [isRegularAt_ofPair]
  have h1 : FurtherNotions.IsRegularAt z x ↔ FurtherNotions.IsRegularAt (z ∘ s.symm) (s x) := by
    refine ⟨fun h => hs' _ _ (by rwa [s.symm_apply_apply]), fun h => ?_⟩
    have h2 := hs x _ h
    rwa [Function.comp_assoc, s.symm_comp_self, Function.comp_id] at h2
  rw [h1, isRegularAt_iff_isHomogeneous]
  refine exists₃_congr fun d P Q => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => s.symm.forall_congr fun {y} => ?_
  rw [s.apply_symm_apply]
  rfl

end Supplements
