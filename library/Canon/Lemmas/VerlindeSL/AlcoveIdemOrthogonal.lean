/-
The idempotents of the paths of alcove diagrams: orthogonality and Jucys–Murphy eigenvalues.
-/
import Canon.Lemmas.VerlindeSL.PathIdemJucysMurphy
import Canon.Lemmas.VerlindeSL.AlcoveIdem

/-!
# Orthogonality and Jucys–Murphy eigenvalues of the idempotents of alcove paths

Let `q` be a complex unit with `q ^ 2` of order `l > n`. The standard tableaux of the paths of
alcove diagrams of `SL_n` at level `l - n` are regular at `q ^ 2`, and different paths have
different tableaux. Hence the results on the path idempotents of regular tableaux apply to the
idempotents `VerlindeSL.alcoveIdem` of these paths on the comodules of words:

* `VerlindeSL.alcoveIdem_comp_self`, `VerlindeSL.alcoveIdem_comp_of_ne`: the idempotents of the
  paths of one length are idempotent and pairwise orthogonal.
* `VerlindeSL.heckeEnd_jmMul_comp_alcoveIdem`: the multiplicative Jucys–Murphy element of the last
  strand acts on the idempotent of a path with `m + 1` steps by `t ^ (m + c)`, `t = q ^ 2`, where
  `c` is the content of the last cell.
-/

open CategoryTheory QuantumGroup KazhdanWenzl HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

namespace VerlindeSL

variable {q : ℂˣ} {n l : ℕ}

/-- The idempotent of a path of alcove diagrams is idempotent. -/
theorem alcoveIdem_comp_self (hl : orderOf (q ^ 2) = l) (hnl : n < l) (m : ℕ) (μ : Alc n l m)
    (s : PieriPath (Alc.edge n l) m μ) :
    alcoveIdem q n l m μ s ≫ alcoveIdem q n l m μ s = alcoveIdem q n l m μ s :=
  OqSL.pathIdem_comp_self q n (Alc.isRegular_pathStd hl hnl.le s)

/-- The idempotents of different paths of alcove diagrams of one length are orthogonal. -/
theorem alcoveIdem_comp_of_ne (hl : orderOf (q ^ 2) = l) (hnl : n < l) (m : ℕ)
    (a b : Σ μ : Alc n l m, PieriPath (Alc.edge n l) m μ) (hab : a ≠ b) :
    alcoveIdem q n l m a.1 a.2 ≫ alcoveIdem q n l m b.1 b.2 = 0 :=
  OqSL.pathIdem_comp_of_ne q n (Alc.isRegular_pathStd hl hnl.le a.2)
    (Alc.isRegular_pathStd hl hnl.le b.2) fun h => hab (Alc.pathStd_injective m a b h)

/-- The multiplicative Jucys–Murphy element of the last strand acts on the idempotent of a path
of alcove diagrams followed by a step by `t ^ (m + c)`, where `t = q ^ 2`, `m` is the length of
the path and `c` the content of the cell added by the step. -/
theorem heckeEnd_jmMul_comp_alcoveIdem (hl : orderOf (q ^ 2) = l) (hnl : n < l) (m : ℕ)
    (μ : Alc n l m) (ν : Alc n l (m + 1)) (h : Alc.edge n l m μ ν)
    (s : PieriPath (Alc.edge n l) m μ) :
    OqSL.heckeEnd q n (m + 1) (jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m) ≫
        alcoveIdem q n l (m + 1) ν ⟨⟨μ, h⟩, s⟩ =
      ((q : ℂ) ^ 2) ^ ((m : ℤ) + addedContent n μ ν) • alcoveIdem q n l (m + 1) ν ⟨⟨μ, h⟩, s⟩ := by
  have h1 := heckeEnd_jmMul_comp_pathIdem
    (Alc.isRegular_pathStd hl hnl.le (μ := ν) ⟨⟨μ, h⟩, s⟩)
  rw [content_pathStd_last h s] at h1
  have h2 : ((q : ℂ) ^ 2) ^ m * zp (q ^ 2) (addedContent n μ ν) =
      ((q : ℂ) ^ 2) ^ ((m : ℤ) + addedContent n μ ν) := by
    rw [zp, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
      zpow_add₀ (pow_ne_zero 2 q.ne_zero), zpow_natCast]
  rw [← h2]
  exact h1

end VerlindeSL
