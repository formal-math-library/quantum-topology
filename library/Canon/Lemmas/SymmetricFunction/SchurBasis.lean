/-
The Schur functions form a basis of the symmetric functions.
-/
import Canon.Lemmas.SymmetricFunction.CompleteFunctions
import Canon.Lemmas.SymmetricFunction.JacobiTrudiPieri
import Canon.Lemmas.SymmetricFunction.SchurIndependent
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The basis of Schur functions

By the rule of Pieri the span of the Schur functions is closed under multiplication by every
complete function, so it is the whole ring.

## Main results

* `SymmetricFunction.span_range_schur`: the Schur functions span.
* `SymmetricFunction.schurBasis`: the basis that they form.
-/

noncomputable section

open MvPolynomial

namespace SymmetricFunction

variable {R : Type*} [CommRing R]

/-- The product of a variable and a Schur function lies in the span of the Schur functions. -/
theorem X_mul_schur_mem_span (m : ℕ) (μ : YoungDiagram) :
    (X m : MvPolynomial ℕ R) * schur R μ ∈ Submodule.span R (Set.range (schur R)) := by
  set h : ℕ → MvPolynomial ℕ R := fun k => complete R (k : ℤ) with hh
  have h0 : h 0 = 1 := by simp [hh, complete]
  have hX : ∀ j, (RingHom.id (MvPolynomial ℕ R)) (X j) = h (j + 1) := fun j => by
    simp only [hh, complete]
    rw [if_neg (by omega), if_neg (by omega)]
    simp
  set a : Fin (μ.colLen 0 + 1) → ℕ := fun i => μ.rowLen i with ha
  have hlast : a (Fin.last _) = 0 := by
    by_contra hc
    have : ((μ.colLen 0 : ℕ), 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hc)
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.1 this)
  have hmono : Antitone a := fun i j hij => μ.rowLen_anti _ _ hij
  have hμ : schur R μ = JacobiTrudi.jtDet h fun i : Fin (μ.colLen 0) => a i.castSucc :=
    JacobiTrudi.map_schur (RingHom.id _) h0 hX μ le_rfl
  have hm : (X m : MvPolynomial ℕ R) = h (m + 1) := hX m
  rw [hμ, hm, JacobiTrudi.mul_jtDet_eq_sum_strip h a hmono hlast]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hstrip : JacobiTrudi.IsStrip a d := (Finset.mem_filter.1 hd).2
  have hanti : Antitone (a + d) := by
    refine Fin.antitone_iff_succ_le.2 fun i => ?_
    simp only [Pi.add_apply]
    exact (hstrip i).trans (Nat.le_add_right _ _)
  set ν := YoungDiagram.ofRowLens (List.ofFn (a + d)) (List.sortedGE_ofFn_iff.2 hanti) with hν
  have hrow : ∀ i : Fin (μ.colLen 0 + 1), ν.rowLen i = (a + d) i := fun i => by
    have := YoungDiagram.rowLen_ofRowLens (hw := List.sortedGE_ofFn_iff.2 hanti)
      (⟨i, by simp; omega⟩ : Fin (List.ofFn (a + d)).length)
    rw [hν]
    exact this.trans (List.getElem_ofFn ..)
  have hcol : ν.colLen 0 ≤ μ.colLen 0 + 1 := by
    by_contra hc
    obtain ⟨hlt, _⟩ := YoungDiagram.mem_ofRowLens.1
      (YoungDiagram.mem_iff_lt_colLen.2 (not_le.1 hc) : (μ.colLen 0 + 1, 0) ∈ ν)
    simp at hlt
  refine Submodule.subset_span ⟨ν, ?_⟩
  exact (JacobiTrudi.map_schur (RingHom.id _) h0 hX ν hcol).trans (congrArg _ (funext hrow))

variable (R)

/-- The Schur functions span the symmetric functions. -/
theorem span_range_schur : Submodule.span R (Set.range (schur R)) = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  have one_mem : (1 : MvPolynomial ℕ R) ∈ Submodule.span R (Set.range (schur R)) := by
    refine Submodule.subset_span ⟨⊥, ?_⟩
    have : IsEmpty (Fin ((⊥ : YoungDiagram).colLen 0)) := by
      refine ⟨fun i => ?_⟩
      exact YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.2 i.isLt)
    exact Matrix.det_isEmpty
  induction f using MvPolynomial.induction_on with
  | C r => simpa [MvPolynomial.smul_eq_C_mul] using Submodule.smul_mem _ r one_mem
  | add p q hp hq => exact Submodule.add_mem _ (hp trivial) (hq trivial)
  | mul_X p m hp =>
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (hp trivial)
    · rintro _ ⟨μ, rfl⟩
      rw [mul_comm]
      exact X_mul_schur_mem_span m μ
    · simp
    · intro x y _ _ hx hy
      rw [add_mul]
      exact Submodule.add_mem _ hx hy
    · intro r x _ hx
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ r hx

/-- The basis of the symmetric functions formed by the Schur functions. -/
def schurBasis : Module.Basis YoungDiagram R (MvPolynomial ℕ R) :=
  Module.Basis.mk (linearIndependent_schur R) (span_range_schur R).ge

/-- The members of the basis are the Schur functions. -/
@[simp]
theorem schurBasis_apply (μ : YoungDiagram) : schurBasis R μ = schur R μ :=
  Module.Basis.mk_apply _ _ μ

end SymmetricFunction
