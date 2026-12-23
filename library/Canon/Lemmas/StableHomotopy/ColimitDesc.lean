import Canon.AlgebraicTopology.StableHomotopy.Colimit

/-!
# The universal property of the colimit of a sequence of spectra

A compatible family of maps `g m : F m ⟶ Y` out of a sequence `F 0 → F 1 → F 2 → ⋯` of spectra
factors uniquely through the colimit.

## Main results

* `SequentialSpectrum.colimitDesc`, `SequentialSpectrum.colimitIncl_desc`,
  `SequentialSpectrum.colimit_hom_ext`: the induced map out of the colimit, and its uniqueness.
* `SequentialSpectrum.exists_iso_colimit`: isomorphic sequences have isomorphic colimits.
-/

universe u

open CategoryTheory

namespace SequentialSpectrum

variable (F : ℕ → SequentialSpectrum.{u}) (f : ∀ m, F m ⟶ F (m + 1))

/-- The map out of the colimit of a sequence of spectra induced by a compatible family of
maps. -/
def colimitDesc {Y : SequentialSpectrum.{u}} (g : ∀ m, F m ⟶ Y)
    (hg : ∀ m, f m ≫ g (m + 1) = g m) : colimit F f ⟶ Y where
  app n := ⟨Quot.lift (fun a : Σ m, (F m).space n => Hom.app (g a.1) n a.2) (by
      rintro a _ rfl
      exact (congrArg (fun φ : F a.1 ⟶ Y => Hom.app φ n a.2) (hg a.1)).symm),
    isQuotientMap_quot_mk.continuous_iff.2
      (continuous_sigma fun m => (Hom.app (g m) n).continuous)⟩
  app_base n := (g 0).app_base n
  app_structMap n t := Quot.ind fun a => (g a.1).app_structMap n t a.2

theorem colimitIncl_desc {Y : SequentialSpectrum.{u}} (g : ∀ m, F m ⟶ Y)
    (hg : ∀ m, f m ≫ g (m + 1) = g m) (m : ℕ) :
    colimitIncl F f m ≫ colimitDesc F f g hg = g m :=
  rfl

/-- Two maps out of the colimit of a sequence of spectra agree when their composites with the
maps into the colimit agree. -/
theorem colimit_hom_ext {Y : SequentialSpectrum.{u}} {φ ψ : colimit F f ⟶ Y}
    (h : ∀ m, colimitIncl F f m ≫ φ = colimitIncl F f m ≫ ψ) : φ = ψ :=
  hom_ext fun n => Quot.ind fun a =>
    congrArg (fun χ : F a.1 ⟶ Y => Hom.app χ n a.2) (h a.1)

/-- The colimit of a sequence of spectra is functorial: a family of isomorphisms `e m : F m ≅ G m`
that commutes with the maps of two sequences induces an isomorphism of the colimits, which
commutes with the maps into the colimits. -/
theorem exists_iso_colimit {G : ℕ → SequentialSpectrum.{u}} (g : ∀ m, G m ⟶ G (m + 1))
    (e : ∀ m, F m ≅ G m) (h : ∀ m, (e m).hom ≫ g m = f m ≫ (e (m + 1)).hom) :
    ∃ E : colimit F f ≅ colimit G g,
      ∀ m, colimitIncl F f m ≫ E.hom = (e m).hom ≫ colimitIncl G g m := by
  have h' : ∀ m, g m ≫ (e (m + 1)).inv = (e m).inv ≫ f m := fun m => by
    rw [Iso.comp_inv_eq, Category.assoc, ← h m, Iso.inv_hom_id_assoc]
  refine ⟨⟨colimitDesc F f (fun m => (e m).hom ≫ colimitIncl G g m) (fun m => by
      rw [← Category.assoc, ← h m, Category.assoc, colimitIncl_comp]),
    colimitDesc G g (fun m => (e m).inv ≫ colimitIncl F f m) (fun m => by
      rw [← Category.assoc, h' m, Category.assoc, colimitIncl_comp]), ?_, ?_⟩, fun m => rfl⟩
  · refine colimit_hom_ext F f fun m => ?_
    rw [← Category.assoc, colimitIncl_desc, Category.assoc, colimitIncl_desc,
      Iso.hom_inv_id_assoc, Category.comp_id]
  · refine colimit_hom_ext G g fun m => ?_
    rw [← Category.assoc, colimitIncl_desc, Category.assoc, colimitIncl_desc,
      Iso.inv_hom_id_assoc, Category.comp_id]

end SequentialSpectrum
