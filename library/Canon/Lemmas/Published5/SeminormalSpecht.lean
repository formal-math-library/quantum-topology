/-
The seminormal representations and the Specht modules of the Hecke algebra have the same
annihilators.
-/
import Canon.Lemmas.KazhdanWenzl.YoungLabels
import Canon.Published5.SeminormalRep

/-!
# The seminormal representations and the Specht modules

* `Published5.seminormalRep_eq_zero_iff_smul`: an element of the Hecke algebra acts by zero in the
  seminormal representation of a Young diagram exactly when it kills the Specht module.
* `Published5.forall_seminormalRep_eq_zero_iff_smul`: the same for all Young diagrams with at most
  `n` rows.
-/

namespace Published5

open HeckeAlgebraB.Seminormal

variable {k : Type*} [Field k] {t : k} (ht : IsGeneric t) {m : ℕ}

/-- An element acts by zero in the seminormal representation of a Young diagram exactly when it
kills the Specht module of the diagram. -/
theorem seminormalRep_eq_zero_iff_smul {μ : YoungDiagram} (hμ : μ.card = m)
    (x : HeckeAlgebraB k (t - 1) t m) :
    seminormalRep ht hμ x = 0 ↔ ∀ v : Specht ht ⟨μ, hμ⟩, x • v = 0 := by
  rw [seminormalRep_eq_conj, map_eq_zero_iff _ (AlgEquiv.injective _)]
  exact ⟨fun h v => LinearMap.congr_fun h v, fun h => LinearMap.ext fun v => h v⟩

/-- An element acts by zero in the seminormal representations of the Young diagrams with at most `n`
rows exactly when it kills their Specht modules. -/
theorem forall_seminormalRep_eq_zero_iff_smul (n : ℕ) (x : HeckeAlgebraB k (t - 1) t m) :
    (∀ (μ : YoungDiagram) (hμ : μ.card = m), μ.colLen 0 ≤ n → seminormalRep ht hμ x = 0) ↔
      ∀ (μ : KazhdanWenzl.YDn n m) (v : Specht ht μ.toYD), x • v = 0 :=
  ⟨fun h μ => (seminormalRep_eq_zero_iff_smul ht μ.2.1 x).1 (h μ.1 μ.2.1 μ.2.2),
    fun h μ hμ hn => (seminormalRep_eq_zero_iff_smul ht hμ x).2 (h ⟨μ, hμ, hn⟩)⟩

end Published5
