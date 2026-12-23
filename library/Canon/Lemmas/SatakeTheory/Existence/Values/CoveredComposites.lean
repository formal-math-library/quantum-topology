import Canon.Lemmas.SatakeTheory.Existence.Values.CoveredLocus

/-!
# Covers of covers of a locus

## Main results

* `SatakeTheory.CoversLocus.comp`: covers of a cover of a locus.
-/

universe u

open CategoryTheory DerivedGeometry

namespace SatakeTheory

variable {k : Type u} [CommRing k] {D E P : ClassicalPrestack k}

/-- **Covers of a cover of a locus** cover it. -/
theorem CoversLocus.comp {Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory} {S : Set P.obj}
    (hΦ : CoversLocus Φ S) {Ψ : D.toBasedCategory ⥤ᵇ E.toBasedCategory}
    (hΨ : CoversLocus Ψ Set.univ) : CoversLocus (Ψ.comp Φ) S where
  mem b hb := hΦ.mem (Ψ.obj b) ((Ψ.w_obj b).symm ▸ hb)
  exists_smooth a ha hred p := by
    obtain ⟨b, m, hm, q, rfl⟩ := hΦ.exists_smooth a ha hred p
    have hb : IsReduced (P.p.obj (Φ.obj b)) := by
      algebraize [(P.p.map m).hom.toRingHom]
      exact isReduced_of_smooth (P.p.obj a) _
    obtain ⟨z, n, hn, hr⟩ := hΨ.exists_smooth b trivial (Φ.w_obj b ▸ hb)
      (PrimeSpectrum.comap (eqToHom (Φ.w_obj b).symm).hom.toRingHom q)
    obtain ⟨hn', r, rfl⟩ := smooth_eqToHom_comp (Φ.w_obj b) (Φ.w_obj (Ψ.obj z)).symm hn hr
    have h : P.p.map (m ≫ Φ.map n) = P.p.map m ≫ eqToHom (Φ.w_obj b) ≫ E.p.map n ≫
        eqToHom (Φ.w_obj (Ψ.obj z)).symm :=
      (P.p.map_comp _ _).trans (congrArg (P.p.map m ≫ ·) (CategoryTheory.Functor.congr_hom Φ.w n))
    exact ⟨z, m ≫ Φ.map n, h ▸ hm.comp hn', r,
      congrArg (fun f => PrimeSpectrum.comap f.hom.toRingHom r) h⟩

end SatakeTheory
