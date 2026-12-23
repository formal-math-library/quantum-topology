import Canon.Lemmas.MainEquivalence.Frame.FiltrationProduct
import Canon.Lemmas.MainEquivalence.ProjectiveLine.Chart
import Mathlib.Algebra.Module.TransferInstance

/-!
# Filtrations in a chart of the projective line

A filtration of a module over the operators on the product of a base with the line is a filtration
over the operators on the base. The operators on the line act on its graded module by the
coordinate and by the symbol of the derivation.

## Main definitions

* `DifferentialFrame.IsLineChart.restrict`: the filtration over the operators on the base.
* `DifferentialFrame.IsLineChart.grModule`: the operation of all symbols on its graded module.
-/

noncomputable section

open MvPolynomial

namespace DifferentialFrame

variable {R D E : Type*} [CommRing R] [Ring D] [Ring E] {n : ℕ}

theorem lineSymbol_eq (s : MvPolynomial (Fin n) R) :
    lineSymbol R n s = rename Fin.castSucc (map Polynomial.C s) := by
  induction s using MvPolynomial.induction_on with
  | C r => simp [lineSymbol]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, hp]; simp [lineSymbol]

theorem lineSymbol_isHomogeneous {s : MvPolynomial (Fin n) R} {a : ℕ} (hs : s.IsHomogeneous a) :
    (lineSymbol R n s).IsHomogeneous a := by
  rw [lineSymbol_eq]
  exact (hs.map _).rename_isHomogeneous

theorem lineSymbol_mem_polyLT {s : MvPolynomial (Fin n) R} {a : ℕ} (hs : s ∈ polyLT R n a) :
    lineSymbol R n s ∈ polyLT (Polynomial R) (n + 1) a := by
  refine polyLT_induction (P := fun s => lineSymbol R n s ∈ polyLT (Polynomial R) (n + 1) a)
    (by simp) (fun p q hp hq => by rw [map_add]; exact add_mem hp hq) (fun α c hα => ?_) hs
  exact polyLT_mono (Nat.succ_le_of_lt hα)
    (isHomogeneous_mem_polyLT (lineSymbol_isHomogeneous (isHomogeneous_monomial c rfl)))

variable (R n) in
/-- The symbols on the product with the line as an algebra over the symbols on the base. -/
abbrev lineAlgebra :
    Algebra (MvPolynomial (Fin n) R) (MvPolynomial (Fin (n + 1)) (Polynomial R)) :=
  (lineSymbol R n).toAlgebra

theorem adjoin_eq_top :
    letI := lineAlgebra R n
    Algebra.adjoin (MvPolynomial (Fin n) R)
      {(C Polynomial.X : MvPolynomial (Fin (n + 1)) (Polynomial R)), X (Fin.last n)} = ⊤ := by
  let := lineAlgebra R n
  rw [eq_top_iff]
  rintro s -
  induction s using MvPolynomial.induction_on with
  | C f =>
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [C_add]; exact add_mem hp hq
    | monomial i r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, C_mul, C_pow]
      refine mul_mem ?_ (pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) i)
      have h1 := Subalgebra.algebraMap_mem (Algebra.adjoin (MvPolynomial (Fin n) R)
        {(C Polynomial.X : MvPolynomial (Fin (n + 1)) (Polynomial R)), X (Fin.last n)}) (C r)
      rwa [show algebraMap (MvPolynomial (Fin n) R) (MvPolynomial (Fin (n + 1)) (Polynomial R))
        (C r) = C (Polynomial.C r) by simp [RingHom.algebraMap_toAlgebra, lineSymbol]] at h1
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp =>
    refine mul_mem hp (Fin.lastCases ?_ (fun i => ?_) i)
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
    · have h1 := Subalgebra.algebraMap_mem (Algebra.adjoin (MvPolynomial (Fin n) R)
        {(C Polynomial.X : MvPolynomial (Fin (n + 1)) (Polynomial R)), X (Fin.last n)}) (X i)
      rwa [show algebraMap (MvPolynomial (Fin n) R) (MvPolynomial (Fin (n + 1)) (Polynomial R))
        (X i) = X i.castSucc by simp [RingHom.algebraMap_toAlgebra, lineSymbol]] at h1

namespace IsLineChart

variable {Φ : DifferentialFrame R D n} {Ψ : DifferentialFrame (Polynomial R) E (n + 1)}
  {M : Type*} [AddCommGroup M] [Module D M] [Module E M] {t d : Module.End D M}
  (h : IsLineChart Φ Ψ t d) (G : Ψ.Filtration M)

/-- A filtration over the operators on the product with the line as a filtration over the operators
on the base. -/
def restrict : Φ.Filtration M where
  level := G.level
  level_zero := G.level_zero
  mono' := G.mono'
  exhaustive := G.exhaustive
  smul_mem' {a j P m} hP hm := by
    have h1 := G.smul_mem' (Ψ.nf_mem_orderLT (lineSymbol_mem_polyLT (Φ.mem_orderLT.1 hP))) hm
    rwa [h.nf_lineSymbol_smul, Φ.nf.apply_symm_apply] at h1

/-- The graded module over the operators on the base. -/
def grRestrict : (h.restrict G).Gr ≃+ G.Gr := AddEquiv.refl G.Gr

theorem grRestrict_cls (j : ℕ) (x : (h.restrict G).level (j + 1)) :
    h.grRestrict G ((h.restrict G).cls j x) = G.cls j ⟨x, x.2⟩ := rfl

theorem grRestrict_smul (s : MvPolynomial (Fin n) R) (y : (h.restrict G).Gr) :
    h.grRestrict G (s • y) = lineSymbol R n s • h.grRestrict G y := by
  induction y using (h.restrict G).gr_induction with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add p q hp hq => rw [smul_add, map_add, hp, hq, map_add, smul_add]
  | cls j x =>
    induction s using MvPolynomial.induction_on' with
    | monomial α c =>
      have h1 : (monomial α c).IsHomogeneous α.degree := isHomogeneous_monomial _ rfl
      rw [Filtration.smul_cls _ h1, grRestrict_cls, grRestrict_cls,
        Filtration.smul_cls _ (lineSymbol_isHomogeneous h1)]
      exact G.cls_congr rfl (h.nf_lineSymbol_smul _ _).symm
    | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_smul]

/-- The operation of all symbols on the graded module over the operators on the base. -/
abbrev grModule : Module (MvPolynomial (Fin (n + 1)) (Polynomial R)) (h.restrict G).Gr :=
  (h.grRestrict G).module _

theorem isScalarTower_grModule :
    letI := lineAlgebra R n
    letI := h.grModule G
    IsScalarTower (MvPolynomial (Fin n) R) (MvPolynomial (Fin (n + 1)) (Polynomial R))
      (h.restrict G).Gr :=
  letI := lineAlgebra R n
  letI := h.grModule G
  .of_algebraMap_smul fun s y => (h.grRestrict G).injective (h.grRestrict_smul G s y).symm

theorem annihilator_grModule :
    letI := h.grModule G
    Module.annihilator (MvPolynomial (Fin (n + 1)) (Polynomial R)) (h.restrict G).Gr =
      Module.annihilator (MvPolynomial (Fin (n + 1)) (Polynomial R)) G.Gr :=
  letI := h.grModule G
  ((h.grRestrict G).linearEquiv _).annihilator_eq

theorem finite_grModule (hG : G.IsGood) :
    letI := h.grModule G
    Module.Finite (MvPolynomial (Fin (n + 1)) (Polynomial R)) (h.restrict G).Gr :=
  letI := h.grModule G
  haveI : Module.Finite (MvPolynomial (Fin (n + 1)) (Polynomial R)) G.Gr := hG
  Module.Finite.equiv ((h.grRestrict G).linearEquiv _).symm

include h in
theorem t_mem_restrict (j : ℕ) (x : M) (hx : x ∈ (h.restrict G).level j) :
    t x ∈ (h.restrict G).level j := by
  have h1 := G.smul_mem' (Ψ.coeff_mem_orderLT Polynomial.X) hx
  rwa [h.coeff_X_smul, zero_add] at h1

theorem d_mem_restrict (j : ℕ) (x : M) (hx : x ∈ (h.restrict G).raise.level j) :
    d x ∈ (h.restrict G).level j := by
  rcases j with _ | j
  · rw [show x = 0 by simpa [Filtration.level_zero] using hx, map_zero]
    exact zero_mem _
  · have h1 : Ψ.op (Fin.last n) • x ∈ G.level (1 + j) :=
      G.smul_mem' (Ψ.op_mem_orderLT (Fin.last n)) hx
    rwa [h.op_last_smul, add_comm 1 j] at h1

theorem grMap_t (y : (h.restrict G).Gr) :
    letI := h.grModule G
    Filtration.grMap _ _ t (h.t_mem_restrict G) y = (C Polynomial.X :
      MvPolynomial (Fin (n + 1)) (Polynomial R)) • y := by
  let := h.grModule G
  refine (h.grRestrict G).injective ?_
  change _ = (C Polynomial.X : MvPolynomial (Fin (n + 1)) (Polynomial R)) • h.grRestrict G y
  induction y using (h.restrict G).gr_induction with
  | zero => rw [map_zero, map_zero, smul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, smul_add]
  | cls j x =>
    rw [Filtration.grMap_cls, grRestrict_cls, grRestrict_cls,
      Filtration.smul_cls _ (isHomogeneous_C _ _)]
    refine G.cls_congr (zero_add j).symm ?_
    change t x = Ψ.nf (C Polynomial.X) • (x : M)
    rw [nf_C, h.coeff_X_smul]

theorem grSucc_d (y : (h.restrict G).Gr) :
    letI := h.grModule G
    (h.restrict G).grSucc d (h.d_mem_restrict G) y = (X (Fin.last n) :
      MvPolynomial (Fin (n + 1)) (Polynomial R)) • y := by
  let := h.grModule G
  refine (h.grRestrict G).injective ?_
  change _ = (X (Fin.last n) : MvPolynomial (Fin (n + 1)) (Polynomial R)) • h.grRestrict G y
  induction y using (h.restrict G).gr_induction with
  | zero => rw [map_zero, map_zero, smul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, smul_add]
  | cls j x =>
    rw [Filtration.grSucc_cls, grRestrict_cls, grRestrict_cls,
      Filtration.smul_cls _ (isHomogeneous_X _ _)]
    refine G.cls_congr (add_comm j 1) ?_
    change d x = Ψ.nf (X (Fin.last n)) • (x : M)
    rw [nf_X, h.op_last_smul]

end IsLineChart

end DifferentialFrame
