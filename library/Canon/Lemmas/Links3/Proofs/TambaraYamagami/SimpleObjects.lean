import Canon.Lemmas.Links3.Proofs.Category.TambaraYamagami
import Canon.Published3.TambaraYamagami.SimpleObjects

/-!
# Simple objects of Tambara–Yamagami categories

Some proofs have their own version of the Tambara–Yamagami categories, with the simple objects `a`
and `m` in it.  One equivalence with the official category takes all of them to the official ones.

## Main result

* `Published3.Links.TambaraYamagami.exists_equivalence_simpleObjects`
-/

universe v u

open CategoryTheory

namespace Published3.Links.TambaraYamagami

variable {k : Type v} [Field k] {A : Type u} [CommGroup A] [Fintype A] [DecidableEq A]

/-- **The simple objects** `a` and `m` of the proofs are the official ones. -/
theorem exists_equivalence_simpleObjects (D : Canon.TambaraYamagamiDatum k A) :
    ∃ (Φ : Canon.TambaraYamagami D ⥤ (TambaraYamagami.TY (datumEquiv D)).1) (_ : Φ.Monoidal)
      (_ : Φ.Additive), Φ.Linear k ∧ Φ.IsEquivalence ∧
        (∀ a, Nonempty (Φ.obj (Canon.TambaraYamagami.invertibleObj D a) ≅
          Published3.TambaraYamagami.invertibleObj (datumEquiv D) a)) ∧
        Nonempty (Φ.obj (Canon.TambaraYamagami.nonInvertibleObj D) ≅
          Published3.TambaraYamagami.nonInvertibleObj (datumEquiv D)) :=
  exists_equivalence D

end Published3.Links.TambaraYamagami
