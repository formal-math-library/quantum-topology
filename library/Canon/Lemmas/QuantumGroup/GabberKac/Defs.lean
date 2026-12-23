/-
Restriction of a Cartan datum and of its lattice data along an injective map of index sets.
-/
import Canon.QuantumGroup.CartanDatum

/-!
# Restriction of a Cartan datum to a subset of the index set

The quantum Gabber–Kac theorem for an arbitrary index set is reduced to finite index sets: a
combination of words involves finitely many letters, and Lusztig's form and the quantum Serre
elements of the Cartan datum restricted to these letters are those of the datum.

* `CartanDatum.comap`: the Cartan datum on `J` obtained from a Cartan datum on `I` along an
  injective map `J → I`.
* `LatticeDatum.comap`: the lattice data of the restricted Cartan datum, with the same lattice.
-/

namespace QuantumGroup

/-- The Cartan datum on `J` obtained from a Cartan datum on `I` along an injective map. -/
def CartanDatum.comap {I J : Type*} (C : CartanDatum I) (ι : J → I)
    (hι : Function.Injective ι) : CartanDatum J where
  cartan a b := C.cartan (ι a) (ι b)
  d a := C.d (ι a)
  cartan_diag a := C.cartan_diag (ι a)
  cartan_nonpos a b hab := C.cartan_nonpos (ι a) (ι b) fun h => hab (hι h)
  d_pos a := C.d_pos (ι a)
  symm a b := C.symm (ι a) (ι b)

/-- The lattice data of the restricted Cartan datum, with the same lattice. -/
def LatticeDatum.comap {I J : Type*} {C : CartanDatum I} {Λ : Type*} [AddCommGroup Λ]
    (R : LatticeDatum C Λ) (ι : J → I) (hι : Function.Injective ι) :
    LatticeDatum (C.comap ι hι) Λ :=
  LatticeDatum.mk (fun a => R.root (ι a)) (fun a => R.pairing (ι a))
    (fun a b => R.pairing_root (ι a) (ι b))

end QuantumGroup
