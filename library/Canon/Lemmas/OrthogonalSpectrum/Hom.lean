import Canon.AlgebraicTopology.Spectrum.Equivariant.OrthogonalGSpectrum

/-!
# Morphisms of orthogonal `G`-spectra

Equality of morphisms of orthogonal spectra and of orthogonal `G`-spectra level by level, and
the trivial morphism between two orthogonal `G`-spectra.
-/

universe u

open CategoryTheory

namespace OrthogonalGSpectrum

variable {G : Type} [Group G] [TopologicalSpace G]

/-- Two morphisms of orthogonal spectra with the same maps at all levels are equal. -/
theorem hom_ext_of_f_eq {X Y : OrthogonalSpectrum.{u}} {φ ψ : X ⟶ Y} (h : φ.f = ψ.f) : φ = ψ := by
  cases φ
  cases ψ
  cases h
  rfl

/-- Two morphisms of orthogonal `G`-spectra with the same maps at all levels are equal. -/
theorem hom_ext_levels {X Y : OrthogonalGSpectrum.{u} G} {φ ψ : X ⟶ Y}
    (h : ∀ n x, φ.hom.hom.f n x = ψ.hom.hom.f n x) : φ = ψ := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  exact hom_ext_of_f_eq (funext fun n => funext fun x => h n x)

/-- The trivial morphism between two orthogonal `G`-spectra: it sends every point to the base
point. -/
def trivialHom (X Y : OrthogonalGSpectrum.{u} G) : X ⟶ Y :=
  ObjectProperty.homMk
    { hom := ⟨fun n _ => Y.obj.V.base n, fun _ => continuous_const, fun _ => rfl,
        fun n A _ => (Y.obj.V.act_base n A).symm,
        fun n m k h _ v => (Y.obj.V.σ_base n m k h v).symm⟩
      comm := fun g =>
        hom_ext_of_f_eq (funext fun n => funext fun _ => ((Y.obj.ρ g).f_base n).symm) }

/-- The trivial morphism sends every point of the level `n` to the base point of that level. -/
@[simp]
theorem trivialHom_apply (X Y : OrthogonalGSpectrum.{u} G) (n : ℕ) (x : X.obj.V.X n) :
    (trivialHom X Y).hom.hom.f n x = Y.obj.V.base n :=
  rfl

end OrthogonalGSpectrum
