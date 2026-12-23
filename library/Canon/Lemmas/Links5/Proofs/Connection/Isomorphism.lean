import Canon.Lemmas.Links5.Proofs.Connection.Functor
import Canon.Lemmas.Subfactor.Connection.AutProduct

/-!
# Isomorphisms of connections from flat fields

Two mutually inverse flat fields give an isomorphism of sectors in the proofs and an isomorphism of
bimodules in the published category. The functor `Links5.toPublished` sends the first to the second.

## Main results

* `Links5.toPublished_mapIso_toSectIsoOfFlat`
-/

open CategoryTheory
open Subfactor

noncomputable section

namespace Links5

open Published5

variable {K : StringGraph} (hK : K.IsConnected) {b : K.V} (hb : K.start b)
  {γ δ : Subfactor.Connection K K}

theorem toFlatField_mul_eq_one {c : Connection.Flat γ δ} {d : Connection.Flat δ γ}
    (h : d.1 * c.1 = 1) (x z : K.V) :
    (toFlatField hK hb d).val x z * (toFlatField hK hb c).val x z = 1 :=
  congrFun (congrFun (congrArg FlatField.val ((toFlatField_mulField hK hb c d).symm.trans
    ((congrArg (toFlatField hK hb) (Subtype.ext h)).trans (toFlatField_oneField hK hb γ)))) x) z

/-- **The isomorphism of sectors of two mutually inverse flat fields is the published isomorphism of
bimodules.** -/
theorem toPublished_mapIso_toSectIsoOfFlat {c : Matrix δ.E γ.E ℂ} {d : Matrix γ.E δ.E ℂ}
    (hc : c ∈ Connection.Flat γ δ) (hd : d ∈ Connection.Flat δ γ) (h : d * c = 1) (h' : c * d = 1) :
    (toPublished hK hb).mapIso (X := γ) (Y := δ)
        (InducedCategory.isoMk (Connection.toSectIsoOfFlat hc hd h h')) =
      InducedCategory.isoMk ((toFlatField hK hb ⟨c, hc⟩).toIso (toFlatField hK hb ⟨d, hd⟩)
        (toFlatField_mul_eq_one hK hb h) (toFlatField_mul_eq_one hK hb h')) :=
  Iso.ext (toPublished_map_ofField (γ := γ) (δ := δ) hK hb ⟨c, hc⟩)

end Links5
