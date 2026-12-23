import Canon.AlgebraicGeometry.GromovWitten.MultipleCover
import Canon.Lemmas.StatementNotions.GromovWitten.VirtualClass

/-!
# The invariants of the resolved conifold are the multiple-cover numbers

## Main results

* `StatementNotions.GromovWitten.conifoldInvariant_eq`: the multiple-cover numbers.
* `StatementNotions.GromovWitten.virtualIntegral_eq_conifoldInvariant`: the invariants are the virtual
  integrals for every torus that fixes the volume form.
* `StatementNotions.GromovWitten.ratCast_conifoldInvariant`: the equivariant invariants.
-/

open GromovWitten

noncomputable section

namespace StatementNotions.GromovWitten

/-- The rational number `N_{g,d}` is the virtual integral. -/
theorem ratCast_conifoldInvariant_eq_virtualIntegral (g d : ℕ) :
    (conifoldInvariant g d : ℂ) = virtualIntegral 1 g d 0 (-1) :=
  (existsUnique_ratCast_eq_virtualIntegral g d).choose_spec.1

/-- The invariants of positive degree are the multiple-cover numbers, if the Hodge integrals up to
their genus are the numbers of the recursions. -/
theorem conifoldInvariant_eq {g : ℕ} (H : HasHodgeNumbers g) {d : ℕ} (hd : 0 < d) :
    conifoldInvariant g d = GopakumarVafa.conifoldNumber g d := by
  refine Rat.cast_injective (α := ℂ) ?_
  rw [ratCast_conifoldInvariant_eq_virtualIntegral,
    virtualIntegral_eq_conifoldNumber H hd (by norm_num)]

/-- **The virtual integral is the invariant** for every torus that fixes the volume form. -/
theorem virtualIntegral_eq_conifoldInvariant {g : ℕ} (H : HasHodgeNumbers g) {d : ℕ} (hd : 0 < d)
    {t a b : ℂ} (h : t + a + b = 0) : virtualIntegral t g d a b = conifoldInvariant g d := by
  rw [virtualIntegral_eq_conifoldNumber H hd h, conifoldInvariant_eq H hd]

/-- **The equivariant invariants of the resolved conifold are constants**: in positive degree they
are the integrals of the Euler class of the obstruction bundle. -/
theorem ratCast_conifoldInvariant {g : ℕ} (H : HasHodgeNumbers g) {d : ℕ} (hd : 0 < d) :
    (conifoldInvariant g d : EquivariantField) =
      resolvedConifold.gwInvariant g (conifoldClass d) := by
  rw [conifoldInvariant_eq H hd, GopakumarVafa.gwInvariant_conifoldClass H hd, eq_ratCast]

end StatementNotions.GromovWitten
