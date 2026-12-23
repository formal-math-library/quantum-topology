/-
The virtual integral as a sum over localisation graphs.
-/
import Canon.Lemmas.StatementNotions.GromovWitten.ConifoldNumber
import Canon.StatementNotions.VirtualClass

/-!
# The virtual integral as a sum over graphs

## Main results

* `StatementNotions.GromovWitten.virtualIntegral_eq_fixedIntegral`: the parameters of the torus.
* `StatementNotions.GromovWitten.virtualIntegral_eq_conifoldSum`: the virtual integral is the sum of
  the terms of the localisation graphs.
* `StatementNotions.GromovWitten.virtualIntegral_zero`: a torus that does not move the line gives the
  value of another torus.
* `StatementNotions.GromovWitten.virtualIntegral_smul`: the virtual integral has degree zero in the
  weights of the torus.
* `StatementNotions.GromovWitten.virtualIntegral_eq_conifoldNumber`: its value for every torus that
  fixes the volume form.
-/

open GromovWitten

namespace StatementNotions.GromovWitten

/-- **The virtual integral** is the integral over the fixed maps for these parameters of the torus.
-/
theorem virtualIntegral_eq_fixedIntegral {t : ℂ} (ht : t ≠ 0) (g d : ℕ) (a b : ℂ) :
    virtualIntegral t g d a b =
      resolvedConifold.fixedIntegral ![a, b, a + b + t] g (conifoldClass d) (n := 0) (fun _ => 0)
        fun _ _ => 1 := by
  simp only [virtualIntegral, if_neg ht]
  rw [torusWeight_eq_iff.1 (existsUnique_torusWeight_eq t a b).choose_spec.1]

/-- **The virtual integral is the sum over the localisation graphs.** -/
theorem virtualIntegral_eq_conifoldSum {t : ℂ} (ht : t ≠ 0) (g : ℕ) {d : ℕ} (hd : 0 < d) (a b : ℂ) :
    virtualIntegral t g d a b = conifoldSum t g d a b := by
  rw [← fixedIntegral_eq_conifoldSum ht g hd a b, virtualIntegral_eq_fixedIntegral ht]
  congr 1 <;> exact Subsingleton.elim _ _

/-- **If the torus does not move the line**, the virtual integral is that of another torus. -/
theorem virtualIntegral_zero (g d : ℕ) (a b : ℂ) :
    virtualIntegral 0 g d a b = virtualIntegral 1 g d 0 (-1) := by
  simp [virtualIntegral]

/-- **The virtual integral does not change** when all weights of the torus are multiplied by a
number. -/
theorem virtualIntegral_smul {s : ℂ} (hs : s ≠ 0) (t : ℂ) (g : ℕ) {d : ℕ} (hd : 0 < d) (a b : ℂ) :
    virtualIntegral (s * t) g d (s * a) (s * b) = virtualIntegral t g d a b := by
  obtain rfl | ht := eq_or_ne t 0
  · rw [mul_zero, virtualIntegral_zero, virtualIntegral_zero]
  rw [virtualIntegral_eq_conifoldSum (mul_ne_zero hs ht) g hd,
    virtualIntegral_eq_conifoldSum ht g hd]
  exact finsum_congr fun Γ => conifoldTerm_smul hs a b Γ.1

/-- **The virtual integral is the multiple-cover number** for every torus that fixes the volume form
of the threefold, if the Hodge integrals up to its genus are the numbers of the recursions. -/
theorem virtualIntegral_eq_conifoldNumber {g : ℕ} (H : HasHodgeNumbers g) {d : ℕ} (hd : 0 < d)
    {t a b : ℂ} (h : t + a + b = 0) :
    virtualIntegral t g d a b = (GopakumarVafa.conifoldNumber g d : ℂ) := by
  wlog ht : t ≠ 0 generalizing t a b
  · rw [not_not.1 ht, virtualIntegral_zero]
    exact this (by norm_num) one_ne_zero
  rw [virtualIntegral_eq_conifoldSum ht g hd, conifoldSum_eq H hd ht h, eq_ratCast]

end StatementNotions.GromovWitten
