import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.TorsorProduct
import Canon.Lemmas.SatakeTheory.Existence.Spinor.CurveCoordinate

/-!
# Charts of a curve for a square root of the canonical bundle

Around every point of a smooth curve there is an affine open with a coordinate `t` and a generator
`s` of a given square root of the canonical bundle.  The square of `s` is a multiple of `dt` by a
unit, the generators of two charts differ by a unit on the intersection, and so the multiples of
the differentials of the coordinates differ by its square.

## Main definitions

* `SatakeTheory.HalfFormChart`: the charts.
* `SatakeTheory.HalfFormChart.density`, `SatakeTheory.HalfFormChart.change`: the units.

## Main results

* `SatakeTheory.HalfFormChart.exists_mem`: there are charts around every point.
* `SatakeTheory.HalfFormChart.change_mul`: the quotients are multiplicative.
* `SatakeTheory.HalfFormChart.density_smul_eq`: the relation of the differentials.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules ClassicalLanglands.CurveBridge

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  [SmoothOfRelativeDimension 1 f]

/-- An affine open with a coordinate and a generator of a square root of the canonical bundle. -/
structure HalfFormChart (θ : CanonicalSquareRoot f) where
  /-- The open. -/
  domain : X.Opens
  isAffineOpen : IsAffineOpen domain
  /-- The coordinate. -/
  coordinate : Γ(X, domain)
  isCoordinate : IsCoordinate f coordinate
  /-- The generator of the square root. -/
  halfForm : Γ(θ.lineBundle.obj, domain)
  isGenerator : IsGenerator θ.lineBundle.obj halfForm

namespace HalfFormChart

variable {θ : CanonicalSquareRoot f} (C C' C'' : HalfFormChart θ) {W : X.Opens}

variable (θ) in
/-- There is a chart around every point. -/
theorem exists_mem (x : X) : ∃ C : HalfFormChart θ, x ∈ C.domain := by
  obtain ⟨U, hU, hUa, t, ht⟩ := exists_isCoordinate f x
  obtain ⟨V, hV, s, hs⟩ := θ.lineBundle.property.exists_isGenerator x
  obtain ⟨g, hg, hx⟩ := hUa.exists_basicOpen_le (V := V) ⟨x, hV⟩ hU
  exact ⟨⟨_, hUa.basicOpen g, _, ht.res hUa (hUa.basicOpen g) (X.basicOpen_le g), _,
    hs.res hg⟩, hx⟩

/-- The square of the generator is a multiple of the differential of the coordinate. -/
theorem exists_density : ∃ δ : Γ(X, C.domain)ˣ,
    (δ : Γ(X, C.domain)) • Scheme.canonicalDifferential f C.domain C.coordinate =
      θ.iso.hom.app C.domain (tmul C.halfForm C.halfForm) := by
  obtain ⟨_, ⟨δ, rfl⟩, h⟩ := (C.isCoordinate.isGenerator C.isAffineOpen).exists_isUnit_smul
    ((C.isGenerator.tmul C.isGenerator).app_iso θ.iso)
  exact ⟨δ, h⟩

/-- The square of the generator in the coordinate. -/
def density : Γ(X, C.domain)ˣ := C.exists_density.choose

theorem density_smul : (C.density : Γ(X, C.domain)) •
    Scheme.canonicalDifferential f C.domain C.coordinate =
      θ.iso.hom.app C.domain (tmul C.halfForm C.halfForm) :=
  C.exists_density.choose_spec

/-- The generators of two charts differ by a unit. -/
theorem exists_change : ∃ c : Γ(X, C.domain ⊓ C'.domain)ˣ,
    (c : Γ(X, C.domain ⊓ C'.domain)) • θ.lineBundle.obj.res inf_le_right C'.halfForm =
      θ.lineBundle.obj.res inf_le_left C.halfForm := by
  obtain ⟨_, ⟨c, rfl⟩, h⟩ := (C'.isGenerator.res
    (inf_le_right : C.domain ⊓ C'.domain ≤ C'.domain)).exists_isUnit_smul
      (C.isGenerator.res inf_le_left)
  exact ⟨c, h⟩

/-- The quotient of the generators of two charts. -/
def change : Γ(X, C.domain ⊓ C'.domain)ˣ := (C.exists_change C').choose

theorem change_smul : (C.change C' : Γ(X, C.domain ⊓ C'.domain)) •
    θ.lineBundle.obj.res inf_le_right C'.halfForm = θ.lineBundle.obj.res inf_le_left C.halfForm :=
  (C.exists_change C').choose_spec

/-- The quotients on a smaller open. -/
theorem res_change_smul (h : W ≤ C.domain ⊓ C'.domain) :
    X.presheaf.map (homOfLE h).op (C.change C' : Γ(X, C.domain ⊓ C'.domain)) •
      θ.lineBundle.obj.res (h.trans inf_le_right) C'.halfForm =
        θ.lineBundle.obj.res (h.trans inf_le_left) C.halfForm := by
  have := congrArg (θ.lineBundle.obj.res h) (C.change_smul C')
  rwa [res_smul, res_res, res_res] at this

/-- The quotients are multiplicative. -/
theorem change_mul (h : W ≤ C.domain ⊓ C'.domain) (h' : W ≤ C'.domain ⊓ C''.domain)
    (h'' : W ≤ C.domain ⊓ C''.domain) :
    X.presheaf.map (homOfLE h).op (C.change C' : Γ(X, C.domain ⊓ C'.domain)) *
      X.presheaf.map (homOfLE h').op (C'.change C'' : Γ(X, C'.domain ⊓ C''.domain)) =
        X.presheaf.map (homOfLE h'').op (C.change C'' : Γ(X, C.domain ⊓ C''.domain)) := by
  refine (C''.isGenerator W (h'.trans inf_le_right)).1 ?_
  dsimp only
  rw [mul_smul, res_change_smul, res_change_smul, res_change_smul]

/-- The square of the generator on a smaller open. -/
theorem res_density_smul (h : W ≤ C.domain) :
    X.presheaf.map (homOfLE h).op (C.density : Γ(X, C.domain)) •
      Scheme.canonicalDifferential f W (X.presheaf.map (homOfLE h).op C.coordinate) =
        θ.iso.hom.app W (tmul (θ.lineBundle.obj.res h C.halfForm)
          (θ.lineBundle.obj.res h C.halfForm)) := by
  rw [← res_canonicalDifferential h, ← res_smul, density_smul, ← res_tmul h]
  exact (ConcreteCategory.congr_hom (θ.iso.hom.mapPresheaf.naturality (homOfLE h).op) _).symm

/-- **The squares of the generators of two charts in their coordinates.** -/
theorem density_smul_eq (hW : IsAffineOpen W) (h : W ≤ C.domain ⊓ C'.domain)
    {M : Type v} [AddCommGroup M] [Module Γ(X, W) M] {d : Γ(X, W) →+ M}
    (hd : ∀ a b, d (a * b) = a • d b + b • d a) (hk : ∀ c, d (constants f W c) = 0) :
    X.presheaf.map (homOfLE (h.trans inf_le_left)).op (C.density : Γ(X, C.domain)) •
      d (X.presheaf.map (homOfLE (h.trans inf_le_left)).op C.coordinate) =
    (X.presheaf.map (homOfLE h).op (C.change C' : Γ(X, C.domain ⊓ C'.domain)) ^ 2 *
      X.presheaf.map (homOfLE (h.trans inf_le_right)).op (C'.density : Γ(X, C'.domain))) •
      d (X.presheaf.map (homOfLE (h.trans inf_le_right)).op C'.coordinate) := by
  refine (C.isCoordinate.res C.isAffineOpen hW (h.trans inf_le_left)).smul_eq_smul hW ?_ hd hk
  rw [mul_smul, res_density_smul, res_density_smul, ← C.res_change_smul C' h, smul_tmul_left,
    tmul_smul_right, smul_smul, ← pow_two]
  exact θ.iso.hom.app_smul _ _

end HalfFormChart

end SatakeTheory
