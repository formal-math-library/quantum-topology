import Canon.Lemmas.DerivedGeometry.ClassicalDeRham.CentreAction
import Mathlib.RingTheory.Idempotents

/-!
# Central coverings

Let `F` be a finite central subgroup of `G`. The map from `G`-bundles to `G / F`-bundles forgets the
automorphisms in `F`, is unramified, and two bundles with the same image differ by a torsor of `F`.

## Main definitions

* `SatakeTheory.MainEquivalence.IsCentralCovering`: morphisms of prestacks in groupoids like this one.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {W V : ClassicalPrestack k} {Γ Ξ : Type*} [Group Γ]

/-- A *central covering* with central group `Γ` and with translations `t ξ` over the target: maps
with the same image differ by `Γ` on clopen parts, maps lift along square-zero thickenings when
their images do, and points over the ground ring with the same image differ by exactly one
translation. -/
structure IsCentralCovering {T : W.toBasedCategory ⥤ᵇ V.toBasedCategory} (ρ : Γ →* W.baseCenter)
    {t : Ξ → W.toBasedCategory ⥤ᵇ W.toBasedCategory} (θ : ∀ ξ, T ⟶ (t ξ).comp T) : Prop where
  map_centre (z : Γ) (b : W.obj) : T.map ((ρ z).1.app b) = 𝟙 (T.obj b)
  map_translation (ξ : Ξ) (z : Γ) (b : W.obj) :
    (t ξ).map ((ρ z).1.app b) = (ρ z).1.app ((t ξ).obj b)
  eq_one {b : W.obj} (hb : Nontrivial (W.p.obj b)) {z : Γ} : (ρ z).1.app b = 𝟙 b → z = 1
  exists_idempotents {a b : W.obj} {g g' : a ⟶ b} (h : T.map g = T.map g') :
    ∃ (n : ℕ) (e : Fin n → W.p.obj b) (z : Fin n → Γ), CompleteOrthogonalIdempotents e ∧
      ∀ i {y : W.obj} (φ : b ⟶ y), (W.p.map φ).hom (e i) = 1 →
        g' ≫ φ = g ≫ φ ≫ (ρ (z i)).1.app y
  exists_lift {a b b₀ : W.obj} (p : b ⟶ b₀) (hp : Function.Surjective (W.p.map p).hom)
    (hp₀ : ∀ x y, (W.p.map p).hom x = 0 → (W.p.map p).hom y = 0 → x * y = 0) (g₀ : a ⟶ b₀)
    (h : T.obj a ⟶ T.obj b) (hh : h ≫ T.map p = T.map g₀) : ∃ g : a ⟶ b, g ≫ p = g₀ ∧ T.map g = h
  existsUnique_translation {a b : W.obj} (hb : Function.Bijective (algebraMap k (W.p.obj b)))
    (n : T.obj a ⟶ T.obj b) :
    ∃! ξ : Ξ, ∃ g : (t ξ).obj a ⟶ b, (θ ξ).toNatTrans.app a ≫ T.map g = n

end SatakeTheory.MainEquivalence
