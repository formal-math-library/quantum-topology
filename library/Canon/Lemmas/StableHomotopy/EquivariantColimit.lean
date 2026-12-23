import Canon.AlgebraicTopology.StableHomotopy.StableMadsenTillmann
import Canon.Lemmas.StableHomotopy.ColimitDesc
import Canon.Lemmas.StableHomotopy.StabInjective
import Canon.Lemmas.StableHomotopy.ThomNorm

/-!
# The universal property of the colimit of a sequence of naive `G`-spectra

The underlying spectrum of the colimit `GSpectrum.colimit` of a sequence
`F 0 → F 1 → F 2 → ⋯` of naive `G`-spectra is the colimit of the underlying spectra, the maps
into it are compatible with the maps of the sequence, and a compatible family of maps
`g m : F m ⟶ Y` factors uniquely through it.

## Main results

* `GSpectrum.colimit_toSequentialSpectrum`: the underlying spectrum of the colimit.
* `GSpectrum.exists_iso_colimit_toSequentialSpectrum`: it is the colimit of any sequence
  isomorphic to the sequence of the underlying spectra.
* `GSpectrum.colimitIncl_comp`: the maps into the colimit are compatible.
* `GSpectrum.colimitDesc`, `GSpectrum.colimitIncl_desc`, `GSpectrum.colimit_hom_ext`: the induced
  map out of the colimit, and its uniqueness.
* `GSpectrum.exists_colimitIncl_app_eq`: the maps into the colimit are jointly onto.
* `GSpectrum.colimitIncl_app_injective`: they are injective when the maps of the sequence are.
-/

universe u

open CategoryTheory

namespace GSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  (F : ℕ → GSpectrum.{u} G) (f : ∀ m, F m ⟶ F (m + 1))

/-- The underlying spectrum of the colimit of a sequence of naive `G`-spectra is the colimit of
the underlying spectra. -/
theorem colimit_toSequentialSpectrum :
    (colimit F f).toSequentialSpectrum =
      SequentialSpectrum.colimit (fun m => (F m).toSequentialSpectrum) fun m => Hom.hom (f m) :=
  rfl

/-- The underlying spectrum of the colimit of a sequence of naive `G`-spectra is isomorphic to the
colimit of any sequence of spectra that is isomorphic to the sequence of the underlying spectra,
by an isomorphism that commutes with the maps into the colimits. -/
theorem exists_iso_colimit_toSequentialSpectrum {K : ℕ → SequentialSpectrum.{u}}
    (κ : ∀ m, K m ⟶ K (m + 1)) (e : ∀ m, K m ≅ (F m).toSequentialSpectrum)
    (h : ∀ m, (e m).hom ≫ Hom.hom (f m) = κ m ≫ (e (m + 1)).hom) :
    ∃ E : SequentialSpectrum.colimit K κ ≅ (colimit F f).toSequentialSpectrum,
      ∀ m, SequentialSpectrum.colimitIncl K κ m ≫ E.hom =
        (e m).hom ≫ Hom.hom (colimitIncl F f m) :=
  SequentialSpectrum.exists_iso_colimit K κ (fun m => Hom.hom (f m)) e h

theorem colimitIncl_comp (m : ℕ) : f m ≫ colimitIncl F f (m + 1) = colimitIncl F f m :=
  hom_ext (SequentialSpectrum.colimitIncl_comp (fun m => (F m).toSequentialSpectrum)
    (fun m => Hom.hom (f m)) m)

/-- The map out of the colimit of a sequence of naive `G`-spectra induced by a compatible family
of maps. -/
def colimitDesc {Y : GSpectrum.{u} G} (g : ∀ m, F m ⟶ Y) (hg : ∀ m, f m ≫ g (m + 1) = g m) :
    colimit F f ⟶ Y where
  hom := SequentialSpectrum.colimitDesc (fun m => (F m).toSequentialSpectrum)
    (fun m => Hom.hom (f m)) (fun m => Hom.hom (g m)) fun m => congrArg Hom.hom (hg m)
  hom_act n a := Quot.ind fun x => (g x.1).hom_act n a x.2

theorem colimitIncl_desc {Y : GSpectrum.{u} G} (g : ∀ m, F m ⟶ Y)
    (hg : ∀ m, f m ≫ g (m + 1) = g m) (m : ℕ) :
    colimitIncl F f m ≫ colimitDesc F f g hg = g m :=
  rfl

/-- Two maps out of the colimit of a sequence of naive `G`-spectra agree when their composites
with the maps into the colimit agree. -/
theorem colimit_hom_ext {Y : GSpectrum.{u} G} {φ ψ : colimit F f ⟶ Y}
    (h : ∀ m, colimitIncl F f m ≫ φ = colimitIncl F f m ≫ ψ) : φ = ψ :=
  hom_ext (SequentialSpectrum.colimit_hom_ext (fun m => (F m).toSequentialSpectrum)
    (fun m => Hom.hom (f m)) fun m => congrArg Hom.hom (h m))

/-- Every point of a space of the colimit of a sequence of naive `G`-spectra comes from a space
of some spectrum of the sequence. -/
theorem exists_colimitIncl_app_eq (n : ℕ) (z : (colimit F f).space n) :
    ∃ (m : ℕ) (x : (F m).space n), SequentialSpectrum.Hom.app (colimitIncl F f m).hom n x = z :=
  SequentialSpectrum.exists_colimitIncl_app_eq (fun m => (F m).toSequentialSpectrum)
    (fun m => Hom.hom (f m)) n z

/-- The maps into the colimit of a sequence of naive `G`-spectra are injective on the `n`-th
spaces when the maps of the sequence are. -/
theorem colimitIncl_app_injective (n : ℕ)
    (hf : ∀ m, Function.Injective (SequentialSpectrum.Hom.app (f m).hom n)) (m : ℕ) :
    Function.Injective (SequentialSpectrum.Hom.app (colimitIncl F f m).hom n) :=
  SequentialSpectrum.colimitIncl_app_injective (fun m => (F m).toSequentialSpectrum)
    (fun m => Hom.hom (f m)) n hf m

end GSpectrum
