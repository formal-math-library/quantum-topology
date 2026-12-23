/-
The modules of the line layers mapped to the rings of the configurations of the words.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Centred.LineModule
import Canon.Lemmas.QuantumGroup.Positivity.Word.Kernel

/-!
# The modules of the words in the rings of their configurations

The module of the line layer of a word maps to the ring of the configuration of the word.  The
product of the kernels of these maps is spanned by the multiples by symmetric polynomials in the
null space of the coordinates, so it is stable under every map that commutes with the symmetric
polynomials, and it vanishes in the weights that are small against the size of the blocks.

## Main definitions and results

* `QuantumGroup.PositivityRoute.lineMap`, `QuantumGroup.PositivityRoute.lineKernel`
* `QuantumGroup.PositivityRoute.mem_lineKernel_iff`
* `QuantumGroup.PositivityRoute.eq_zero_of_mem_lineKernel`
-/

open Finset MvPolynomial

noncomputable section

namespace QuantumGroup.PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] (C : CartanDatum I) {ν : I → ℕ} {N : ℕ}

omit [Fintype I] [LinearOrder I] in
theorem map_rename_mem_lineDegree {τ : Type} (side : Var ν → τ) {n : ℕ} {g : Polynomial (Pol ν)}
    (hg : g ∈ lineDegree (Var ν) ℝ n) :
    Polynomial.mapAlgHom (rename side) g ∈ lineDegree τ ℝ n := fun k => by
  rw [Polynomial.coe_mapAlgHom, Polynomial.coeff_map]
  exact ⟨fun h => IsHomogeneous.rename_isHomogeneous ((hg k).1 h), fun h => by
    rw [(hg k).2 h, map_zero]⟩

/-- The class of a homogeneous polynomial in the line layer is homogeneous. -/
theorem wordClass_mem_gr (w : Word ν) {n : ℕ} {f : Polynomial (MvPolynomial (Var ν ⊕ Var ν) ℝ)}
    (hf : f ∈ lineDegree (Var ν ⊕ Var ν) ℝ n) :
    wordClass C w N f ∈ (wordLefschetz C w N).gr n := by
  rw [f.as_sum_support_C_mul_X_pow, map_sum]
  refine sum_mem fun k hk => ?_
  have hkn : k ≤ n := not_lt.1 fun h => Polynomial.mem_support_iff.1 hk ((hf k).2 h)
  rw [wordClass, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, map_mul, map_pow, wordMap_C,
    wordMap_X]
  refine HodgeRiemann.Configuration.mk_mem_gradePiece ?_
  have h1 := ((hf k).1 hkn).aeval (coordClass ν N) isHomogeneous_coordClass
  have h2 := h1.mul (isHomogeneous_X_pow (R := ℝ)
    (Sum.inr (Sum.inr ()) : (Stage.tower ν N).config.Gen) k)
  rw [one_mul, Nat.sub_add_cancel hkn] at h2
  exact h2

/-- The map of the module of the line layer of a word to the ring of its configuration. -/
def lineMap (hN : 0 < N) (w : Word ν) : LineQuotient C w →ₐ[ℝ] WordRing C w N :=
  AdjoinRoot.liftAlgHom (relation C ν w)
    (((wordClass C w N).comp (lineLift ν)).comp Polynomial.CAlgHom)
    ((wordClass C w N).comp (lineLift ν) Polynomial.X) <| by
      have h : ∀ g : Polynomial (Pol ν), g.eval₂
          ((((wordClass C w N).comp (lineLift ν)).comp Polynomial.CAlgHom : Pol ν →ₐ[ℝ] _) :
            Pol ν →+* WordRing C w N)
          ((wordClass C w N).comp (lineLift ν) Polynomial.X) =
          (wordClass C w N).comp (lineLift ν) g := fun g => by
        induction g using Polynomial.induction_on' with
        | add f g hf hg => rw [Polynomial.eval₂_add, hf, hg, map_add]
        | monomial k a =>
          rw [Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
          rfl
      exact (h _).trans (wordClass_relation C w hN)

theorem lineMap_lineClass (hN : 0 < N) (w : Word ν) (g : Polynomial (Pol ν)) :
    lineMap C hN w (lineClass C w g) = wordClass C w N (lineLift ν g) := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow]
    congr 1
    · exact (AdjoinRoot.liftAlgHom_of _ _ _ _ a).trans rfl
    · exact congrArg (· ^ k) (AdjoinRoot.liftAlgHom_root _ _ _ _)

variable (N) in
/-- The span of the multiples by the symmetric polynomials in the null space of the coordinates. -/
def lineKernel : Submodule ℝ (LineModules C ν) :=
  Submodule.span ℝ {x | ∃ (s : symmetricPart ν) (z : LineModules C ν),
    (s : Pol ν) ∈ coordNull ν N ∧ lineOperator C ν (some s) z = x}

theorem relation_mul_mem_wordNull (w : Word ν) (q : Polynomial (Pol ν)) :
    relation C ν w * q ∈ wordNull C w N :=
  Ideal.mul_mem_right _ _ (by rw [wordNull_eq_span]; exact Ideal.subset_span (Or.inl rfl))

/-- The span is the product of the null spaces of the words. -/
theorem mem_lineKernel_iff [Fintype (Word ν)] {x : LineModules C ν} :
    x ∈ lineKernel C N ↔ ∀ w g, lineClass C w g = x w → g ∈ wordNull C w N := by
  classical
  constructor
  · intro hx w
    suffices h : ∃ g ∈ wordNull C w N, lineClass C w g = x w by
      obtain ⟨g', hg', hgx⟩ := h
      intro g hg
      obtain ⟨q, rfl⟩ := exists_eq_add_of_lineClass_eq C (hg.trans hgx.symm)
      exact add_mem hg' (relation_mul_mem_wordNull C w q)
    induction hx using Submodule.span_induction with
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨g, hg, hga⟩ := ha
      obtain ⟨g', hg', hgb⟩ := hb
      exact ⟨g + g', add_mem hg hg', by rw [map_add, hga, hgb]; rfl⟩
    | smul r a _ ha =>
      obtain ⟨g, hg, hga⟩ := ha
      exact ⟨r • g, Submodule.smul_of_tower_mem _ r hg, by rw [map_smul, hga]; rfl⟩
    | mem a ha =>
      obtain ⟨s, z, hs, rfl⟩ := ha
      obtain ⟨g, hg⟩ := lineClass_surjective C w (z w)
      exact ⟨Polynomial.C (s : Pol ν) * g, Ideal.mul_mem_right _ _ ((C_mem_wordNull_iff C w).2 hs),
        by rw [map_mul, lineOperator_some, hg]⟩
  · intro hx
    rw [← Finset.univ_sum_single x]
    refine sum_mem fun w _ => ?_
    obtain ⟨g, hg⟩ := lineClass_surjective C w (x w)
    have hmem := hx w g hg
    rw [wordNull_eq_span] at hmem
    suffices h : ∀ a, (Pi.single w (lineClass C w (a * g)) : LineModules C ν) ∈ lineKernel C N by
      simpa [hg] using h 1
    clear hg
    induction hmem using Submodule.span_induction with
    | zero => intro a; simp
    | add u v _ _ hu hv =>
      intro a
      rw [mul_add, map_add, Pi.single_add]
      exact add_mem (hu a) (hv a)
    | smul r u _ hu =>
      intro a
      rw [smul_eq_mul, ← mul_assoc]
      exact hu _
    | mem u hu =>
      intro a
      rcases hu with rfl | ⟨s, ⟨hs, hsn⟩, rfl⟩
      · rw [mul_comm, lineClass_relation_mul, Pi.single_zero]
        exact zero_mem _
      · refine Submodule.subset_span ⟨⟨s, hs⟩, Pi.single w (lineClass C w a), hsn,
          funext fun v => ?_⟩
        rw [lineOperator_some]
        by_cases hv : v = w
        · subst hv
          rw [Pi.single_eq_same, Pi.single_eq_same, ← map_mul, mul_comm a]
        · rw [Pi.single_eq_of_ne hv, Pi.single_eq_of_ne hv, mul_zero]

/-- The span is stable under the maps commuting with the symmetric polynomials. -/
theorem apply_mem_lineKernel {φ : Module.End ℝ (LineModules C ν)}
    (hφ : φ ∈ commutant (lineOperator C ν)) {x : LineModules C ν} (hx : x ∈ lineKernel C N) :
    φ x ∈ lineKernel C N := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | mem a ha =>
    obtain ⟨s, z, hs, rfl⟩ := ha
    exact Submodule.subset_span ⟨s, φ z, hs, (commutant_apply ⟨φ, hφ⟩ (some s) z).symm⟩

/-- The span has nothing in weights that are small against the size of the blocks. -/
theorem eq_zero_of_mem_lineKernel [Fintype (Word ν)] {d₀ y : ℤ} {x : LineModules C ν}
    (hx : x ∈ lineKernel C N) (hy : x ∈ lineWeights C ν d₀ y)
    (hsmall : ∀ (w : Word ν) (n : ℕ), 2 * (n : ℤ) - entryCount C w - d₀ = y →
      n + (levelVandermonde ν).totalDegree < N) : x = 0 := by
  funext w
  rcases (mem_lineWeights_iff C).1 hy w with h0 | ⟨n, hn, g, hg, hgx⟩
  · exact h0
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1
    (mem_span_relation_of_mem_wordNull C w ((mem_lineKernel_iff C).1 hx w g hgx) hg (hsmall w n hn))
  rw [← hgx, lineClass_relation_mul]
  rfl

end QuantumGroup.PositivityRoute
