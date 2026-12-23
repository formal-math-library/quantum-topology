import Canon.Lemmas.Subfactor.Connection.FlatSector
import Canon.Lemmas.Subfactor.Connection.SectorComp

/-!
# The cup of a connection and the sectors

The cup of a biunitary connection `γ` is a flat field from the identity connection to the product
of `γ` with its conjugate (`Subfactor.Connection.cup_mem`); its adjoint is a flat field back.
Read entry by entry, the two intertwining identities of these fields with the sectors are the two
identities of this file: the weighted sums over a vertical edge `f` of the entries
`γ.dual.sector (γ.sector b g f) h f` and `γ.dual.sector (γ.sector b f q) f e'` of the composite
of the sectors are the element `b` itself, cut down by a vertex projection, on the diagonal, and
vanish off the diagonal.

## Main results

* `Subfactor.Connection.sum_smul_dual_sector_sector`.
* `Subfactor.Connection.sum_smul_vertexProj_mul_dual_sector_sector`.
-/

open Matrix
open scoped ComplexConjugate

namespace Subfactor

namespace Connection

variable {K L : StringGraph} (γ : Connection K L)

/-- The entry at a pair of vertical edges `(g, h)` with the same lower end and a vertex `w` of
the intertwining identity of the cup with the sectors. -/
theorem ite_smul_vertexProj_mul_mul_vertexProj (b : K.Alg) {g h : γ.E} (hgh : γ.t g = γ.t h)
    (w : K.V) :
    (if g = h then (Real.sqrt (L.μ (γ.t g) / K.μ (γ.s g)) : ℂ) •
        (K.vertexProj (γ.s g) * b * K.vertexProj w) else 0) =
      ∑ f, if γ.s f = w then (Real.sqrt (L.μ (γ.t f) / K.μ (γ.s f)) : ℂ) •
        γ.dual.sector (γ.sector b g f) h f else 0 := by
  have h0 := congrFun (congrFun (flatMat_mul_sector (cup_mem γ) b) ⟨(g, h), hgh⟩) w
  rw [Matrix.mul_apply, Matrix.mul_apply] at h0
  refine Eq.trans ?_ (h0.trans ?_)
  · symm
    rw [Finset.sum_eq_single (γ.s g)]
    · rw [flatMat_apply, sector_one_apply, Matrix.of_apply]
      by_cases hh : g = h
      · rw [if_pos ⟨hh, rfl⟩, if_pos hh, smul_mul_assoc]
        change _ • (K.vertexProj (γ.s g) * (K.vertexProj (γ.s g) * b * K.vertexProj w)) = _
        rw [← mul_assoc, ← mul_assoc, K.vertexProj_mul_vertexProj, if_pos rfl]
      · rw [if_neg fun h' => hh h'.1, if_neg hh, zero_smul, zero_mul]
    · intro v _ hv
      rw [flatMat_apply, Matrix.of_apply, if_neg fun h' => hv h'.2.symm, zero_smul, zero_mul]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · have hF : ∀ (e : γ.E) (f : γ.dual.E), γ.t e ≠ γ.dual.s f →
        γ.dual.sector (γ.sector b g e) h f *
          ((if e = f ∧ γ.s e = w then (Real.sqrt (L.μ (γ.t e) / K.μ (γ.s e)) : ℂ) else 0) •
            K.vertexProj w) = 0 := by
      intro e f hef
      have hne : ¬ (e = f ∧ γ.s e = w) := fun h' => hef (congrArg γ.t h'.1)
      rw [if_neg hne, zero_smul, mul_zero]
    refine Eq.trans ?_ ((sum_comp_eq_sum_sum γ γ.dual (fun (e : γ.E) (f : γ.dual.E) =>
      γ.dual.sector (γ.sector b g e) h f *
        ((if e = f ∧ γ.s e = w then (Real.sqrt (L.μ (γ.t e) / K.μ (γ.s e)) : ℂ) else 0) •
          K.vertexProj w)) hF).trans ?_)
    · refine Finset.sum_congr rfl fun p' _ => ?_
      rw [sector_comp, flatMat_apply, Matrix.of_apply]
      rfl
    · refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_eq_single f]
      · by_cases hs : γ.s f = w
        · rw [if_pos ⟨rfl, hs⟩, if_pos hs, mul_smul_comm]
          subst hs
          exact congrArg _ (sector_mul_vertexProj γ.dual (γ.sector b g f) h f)
        · rw [if_neg fun h' => hs h'.2, if_neg hs, zero_smul, mul_zero]
      · intro f' _ hf'
        rw [if_neg fun h' => hf' h'.1.symm, zero_smul, mul_zero]
      · intro h'
        exact absurd (Finset.mem_univ _) h'

/-- The weighted trace over the second vertical edge of the composite of the sector of `γ` with
the sector of its conjugate. -/
theorem sum_smul_dual_sector_sector (b : K.Alg) (g h : γ.E) :
    ∑ f, (Real.sqrt (L.μ (γ.t f) / K.μ (γ.s f)) : ℂ) • γ.dual.sector (γ.sector b g f) h f =
      if g = h then (Real.sqrt (L.μ (γ.t g) / K.μ (γ.s g)) : ℂ) • (K.vertexProj (γ.s g) * b)
      else 0 := by
  by_cases hgh : γ.t g = γ.t h
  swap
  · rw [if_neg fun hh : g = h => hgh (congrArg γ.t hh)]
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [sector_sector_eq_zero γ γ.dual b g f h f fun hh => hgh hh.1, smul_zero]
  calc ∑ f, (Real.sqrt (L.μ (γ.t f) / K.μ (γ.s f)) : ℂ) • γ.dual.sector (γ.sector b g f) h f
      = ∑ w, ∑ f, if γ.s f = w then (Real.sqrt (L.μ (γ.t f) / K.μ (γ.s f)) : ℂ) •
          γ.dual.sector (γ.sector b g f) h f else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    _ = ∑ w, (if g = h then (Real.sqrt (L.μ (γ.t g) / K.μ (γ.s g)) : ℂ) •
          (K.vertexProj (γ.s g) * b * K.vertexProj w) else 0) :=
        Finset.sum_congr rfl fun w _ => (γ.ite_smul_vertexProj_mul_mul_vertexProj b hgh w).symm
    _ = _ := by
        by_cases hh : g = h
        · simp only [if_pos hh]
          rw [← Finset.smul_sum, ← Finset.mul_sum, K.sum_vertexProj, mul_one]
        · simp only [if_neg hh, Finset.sum_const_zero]

/-- The weighted trace over the first vertical edge, out of a vertex `v`, of the composite of the
sector of `γ` with the sector of its conjugate. -/
theorem sum_smul_vertexProj_mul_dual_sector_sector (b : K.Alg) (v : K.V) (q e' : γ.E) :
    ∑ f, (if γ.s f = v then (Real.sqrt (L.μ (γ.t f) / K.μ (γ.s f)) : ℂ) •
        (K.vertexProj v * γ.dual.sector (γ.sector b f q) f e') else 0) =
      if q = e' then (Real.sqrt (L.μ (γ.t q) / K.μ (γ.s q)) : ℂ) •
        (K.vertexProj v * b * K.vertexProj (γ.s q)) else 0 := by
  by_cases hqe : γ.t q = γ.t e'
  swap
  · rw [if_neg fun hh : q = e' => hqe (congrArg γ.t hh)]
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [sector_sector_eq_zero γ γ.dual b f q f e' fun hh => hqe hh.2, mul_zero, smul_zero,
      ite_self]
  have h0 := congrFun (congrFun
    (flatMat_mul_sector (Flat.conjTranspose_mem (cup_mem γ)) b) v) ⟨(q, e'), hqe⟩
  rw [Matrix.mul_apply, Matrix.mul_apply] at h0
  refine Eq.trans ?_ (h0.trans ?_)
  · have hF : ∀ (e : γ.E) (f : γ.dual.E), γ.t e ≠ γ.dual.s f →
        ((if e = f ∧ γ.s e = v then (Real.sqrt (L.μ (γ.t e) / K.μ (γ.s e)) : ℂ) else 0) •
          K.vertexProj (γ.s f)) * γ.dual.sector (γ.sector b e q) f e' = 0 := by
      intro e f hef
      have hne : ¬ (e = f ∧ γ.s e = v) := fun h' => hef (congrArg γ.t h'.1)
      rw [if_neg hne, zero_smul, zero_mul]
    symm
    refine Eq.trans ?_ ((sum_comp_eq_sum_sum γ γ.dual (fun (e : γ.E) (f : γ.dual.E) =>
      ((if e = f ∧ γ.s e = v then (Real.sqrt (L.μ (γ.t e) / K.μ (γ.s e)) : ℂ) else 0) •
        K.vertexProj (γ.s f)) * γ.dual.sector (γ.sector b e q) f e') hF).trans ?_)
    · refine Finset.sum_congr rfl fun p' _ => ?_
      rw [sector_comp, flatMat_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      congr 2
      split_ifs
      · exact Complex.conj_ofReal _
      · exact star_zero _
    · refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_eq_single f]
      · by_cases hs : γ.s f = v
        · rw [if_pos ⟨rfl, hs⟩, if_pos hs, smul_mul_assoc, hs]
        · rw [if_neg fun h' => hs h'.2, if_neg hs, zero_smul, zero_mul]
      · intro f' _ hf'
        rw [if_neg fun h' => hf' h'.1.symm, zero_smul, zero_mul]
      · intro h'
        exact absurd (Finset.mem_univ _) h'
  · rw [Finset.sum_eq_single (γ.s q)]
    · rw [flatMat_apply, sector_one_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases hh : q = e'
      · rw [if_pos ⟨hh, rfl⟩, if_pos hh, mul_smul_comm]
        change star ((Real.sqrt (L.μ (γ.t q) / K.μ (γ.s q)) : ℂ)) •
          (K.vertexProj v * b * K.vertexProj (γ.s q) * K.vertexProj (γ.s e')) = _
        rw [← hh, mul_assoc, K.vertexProj_mul_vertexProj, if_pos rfl]
        congr 1
        exact Complex.conj_ofReal _
      · rw [if_neg fun h' => hh h'.1, if_neg hh, star_zero, zero_smul, mul_zero]
    · intro w _ hw
      rw [flatMat_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        if_neg fun h' => hw h'.2.symm, star_zero, zero_smul, mul_zero]
    · intro h'
      exact absurd (Finset.mem_univ _) h'

end Connection

end Subfactor
