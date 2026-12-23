import Canon.Lemmas.Links3.Proofs.Manifold3.UnknotExterior
import Canon.Published3.Manifold3.UnknotExterior

/-!
# The solid torus, the longitude and the spanning disc of the exterior of the unknot

`Manifold3.UnknotExterior` has its own homeomorphism of the exterior of the unknot with a solid
torus, its own longitude and its own spanning disc.  They are the official ones of
`Published3.UnknotExterior`.

## Main results

* `Published3.Links.UnknotExterior.homeomorph_setCongr`: the homeomorphism with the solid torus.
* `Published3.Links.UnknotExterior.setCongr_longitude`: the longitude.
* `Published3.Links.UnknotExterior.preimage_spanningDisc`: the spanning disc.
-/

namespace Published3.Links.UnknotExterior

open Metric Surgery.Unknot

/-- **The solid torus.** The two homeomorphisms of the exterior of the unknot with the solid torus
agree. -/
theorem homeomorph_setCongr (x : Manifold3.UnknotExterior.carrier) :
    UnknotExterior.homeomorphSolidTorus (Homeomorph.setCongr carrier_eq_exterior x) =
      Manifold3.UnknotExterior.homeomorph x := by
  obtain ⟨y, rfl⟩ := Manifold3.UnknotExterior.homeomorph.symm.surjective x
  rw [Homeomorph.apply_symm_apply, UnknotExterior.homeomorphSolidTorus, Homeomorph.symm_apply_eq]
  have hr : Manifold3.UnknotExterior.height y.1 = Complex.cliffordRadius y.1 := by
    rw [Manifold3.UnknotExterior.height, Complex.cliffordRadius, Complex.sq_norm,
      Complex.normSq_apply, pow_two, pow_two]
  refine Subtype.ext (Subtype.ext ?_)
  ext i
  fin_cases i
  · exact (Complex.div_ofReal_re _ _).symm
  · exact (Complex.div_ofReal_im _ _).symm
  · exact (congrArg (· * _) hr).trans (Complex.re_ofReal_mul _ _).symm
  · exact (congrArg (· * _) hr).trans (Complex.im_ofReal_mul _ _).symm

/-- **The longitude.** The two longitudes of the unknot agree. -/
theorem setCongr_longitude (u : Circle) :
    Homeomorph.setCongr carrier_eq_exterior (Manifold3.UnknotExterior.longitude u) =
      UnknotExterior.longitude u :=
  Subtype.ext (Manifold3.UnknotExterior.coe_longitude u)

/-- **The spanning disc.** The two spanning discs of the unknot agree. -/
theorem preimage_spanningDisc :
    Homeomorph.setCongr carrier_eq_exterior ⁻¹' UnknotExterior.spanningDisc =
      Manifold3.UnknotExterior.spanningDisc := by
  ext x
  refine and_congr_right fun h3 => ⟨fun h2 => lt_of_le_of_ne h2 fun h0 => ?_, le_of_lt⟩
  have hx : 1 / 2 ≤ x.1.1 2 ^ 2 + x.1.1 3 ^ 2 := x.2
  have h2' : x.1.1 2 = 0 := h0.symm
  have h3' : x.1.1 3 = 0 := h3
  rw [h2', h3'] at hx
  norm_num at hx

end Published3.Links.UnknotExterior
