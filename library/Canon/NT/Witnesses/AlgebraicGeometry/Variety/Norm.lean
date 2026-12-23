import Canon.AlgebraicGeometry.Variety.Norm
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

universe u

open CategoryTheory AlgebraicGeometry Polynomial

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.Variety.Norm

variable {F : Type u} [NormedField F] {A : Type u} [CommRing A] [Algebra F A]

/-- `f.appLE ⊤ ⊤ e` is `f.appTop`. -/
theorem appLE_top_top {X Y : Scheme.{u}} (f : X ⟶ Y) (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ e = f.appTop :=
  (Scheme.Hom.app_eq_appLE f).symm

/-- The structure morphism `Spec A → Spec F` of an `F`-algebra `A`. -/
abbrev specStructure (F A : Type u) [NormedField F] [CommRing A] [Algebra F A] :
    Spec (.of A) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom (algebraMap F A))

/-- The one-chart normed affine cover of `Spec A` by `⊤`, with the images in `Γ(Spec A, ⊤)` of a
finite generating set `s` of the `F`-algebra `A`. -/
def specCover (s : Finset A) (hs : Algebra.adjoin F (s : Set A) = ⊤) :
    Scheme.NormedAffineCover (specStructure F A) := by
  classical
  exact
  { ι := Unit
    finite := inferInstance
    U := fun _ => ⊤
    isAffine := fun _ => isAffineOpen_top _
    iSup_eq_top := ciSup_const
    gens := fun _ => s.image (Scheme.ΓSpecIso (.of A)).inv.hom
    adjoin_eq_top := fun _ => by
      let _ : Algebra F Γ(Spec (.of A), ⊤) := (((specStructure F A).appLE ⊤ ⊤ le_top).hom.comp
        (Scheme.ΓSpecIso (.of F)).inv.hom).toAlgebra
      let e : A →ₐ[F] Γ(Spec (.of A), ⊤) :=
        { (Scheme.ΓSpecIso (.of A)).inv.hom with
          commutes' := fun r => by
            have h := congrArg (fun g => g.hom r)
              (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap F A)))
            simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h
            refine h.trans ?_
            exact (congrArg (fun g => CommRingCat.Hom.hom g
              ((Scheme.ΓSpecIso (.of F)).inv.hom r)) (appLE_top_top _ _)).symm }
      have he : Function.Surjective e := fun y =>
        ⟨(Scheme.ΓSpecIso (.of A)).hom.hom y, by
          show (Scheme.ΓSpecIso (.of A)).inv.hom ((Scheme.ΓSpecIso (.of A)).hom.hom y) = y
          rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]⟩
      rw [Finset.coe_image]
      change Algebra.adjoin F (e '' (s : Set A)) = ⊤
      rw [Algebra.adjoin_image, hs, Algebra.map_top, AlgHom.range_eq_top]
      exact he }

/-- The affine line `𝔸¹_ℝ = Spec ℝ[X] → Spec ℝ` covered by the single chart `⊤` with the
generator `X`: the normed affine cover whose norm on `𝔸¹(ℝ) = ℝ` is `sup {1, |a|}`
(Kottwitz §18.2 eq. (18.2.1), §18.5). -/
def lineCover : Scheme.NormedAffineCover (specStructure ℝ ℝ[X]) :=
  specCover {X} (by rw [Finset.coe_singleton]; exact adjoin_X)

end NT.Witnesses.AlgebraicGeometry.Variety.Norm
