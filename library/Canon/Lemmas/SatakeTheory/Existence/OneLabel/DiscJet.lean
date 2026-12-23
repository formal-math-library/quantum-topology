import Canon.Lemmas.SatakeTheory.Existence.OneLabel.TruncatedDisc
import Canon.RingTheory.HopfAlgebra.Points
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# Jets of changes of coordinate and arcs

Over an algebra `R` a change `T ↦ T u` of the coordinate of the formal disc and an arc `a` of an
affine group `G` act together on the vectors of loops, first the change and then `a`.  Modulo the
power `T ^ m` these pairs form a group, functorial in `R`.

## Main definitions

* `SatakeTheory.OneLabel.DiscJet k H R m`: the group of the pairs.
* `SatakeTheory.OneLabel.DiscJet.map`: the map along a map of algebras.
* `SatakeTheory.OneLabel.DiscJet.truncate`: the truncation at a lower power.
-/

noncomputable section

universe u

namespace SatakeTheory.OneLabel

open HopfAlgebra

variable (k H R : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  (m : ℕ)

/-- A change `T ↦ T u` of the coordinate and an arc, modulo `T ^ m`. -/
@[ext]
structure DiscJet where
  /-- The factor of the coordinate. -/
  factor : (TruncatedDisc R m)ˣ
  /-- The arc. -/
  arc : Points k H (TruncatedDisc R m)

namespace DiscJet

variable {k H R m} (g h : DiscJet k H R m)

/-- The effect on functions. -/
def change : TruncatedDisc R m →ₐ[k] TruncatedDisc R m :=
  (TruncatedDisc.rescale (g.factor : TruncatedDisc R m)).restrictScalars k

instance : Mul (DiscJet k H R m) where
  mul g h := ⟨g.factor * Units.map g.change h.factor, g.arc * pointsMap k H g.change h.arc⟩

theorem factor_mul : (g * h).factor = g.factor * Units.map g.change h.factor :=
  rfl

theorem arc_mul : (g * h).arc = g.arc * pointsMap k H g.change h.arc :=
  rfl

theorem change_mul : (g * h).change = g.change.comp h.change :=
  congrArg (AlgHom.restrictScalars k)
    (TruncatedDisc.rescale_comp (g.factor : TruncatedDisc R m) h.factor).symm

instance : One (DiscJet k H R m) where
  one := ⟨1, 1⟩

theorem change_one : (1 : DiscJet k H R m).change = AlgHom.id k _ :=
  congrArg (AlgHom.restrictScalars k) TruncatedDisc.rescale_one

theorem change_bijective : Function.Bijective g.change :=
  TruncatedDisc.rescale_bijective g.factor

instance : Inv (DiscJet k H R m) where
  inv g :=
    { factor := Units.map (AlgEquiv.ofBijective g.change g.change_bijective).symm g.factor⁻¹
      arc := pointsMap k H (AlgEquiv.ofBijective g.change g.change_bijective).symm g.arc⁻¹ }

instance : Group (DiscJet k H R m) :=
  Group.ofRightAxioms
    (fun f g h => DiscJet.ext
      (by
        rw [factor_mul, factor_mul, factor_mul, factor_mul, change_mul, map_mul, mul_assoc]
        rfl)
      (by
        rw [arc_mul, arc_mul, arc_mul, arc_mul, change_mul, map_mul, mul_assoc]
        rfl))
    (fun g => DiscJet.ext
      ((congrArg (g.factor * ·) (map_one _)).trans (mul_one _))
      ((congrArg (g.arc * ·) (map_one _)).trans (mul_one _)))
    (fun g => by
      let e := AlgEquiv.ofBijective g.change g.change_bijective
      refine DiscJet.ext (mul_eq_one_iff_eq_inv'.2 ?_) (mul_eq_one_iff_eq_inv'.2 ?_)
      · exact Units.ext (e.apply_symm_apply _)
      · exact Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => e.apply_symm_apply _)))

variable {S T : Type u} [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]

/-- The map of jets along a map of functions that keeps the rescalings. -/
def mapFunctions {n : ℕ} (φ : TruncatedDisc R m →ₐ[k] TruncatedDisc S n)
    (hφ : ∀ u a, φ (TruncatedDisc.rescale u a) = TruncatedDisc.rescale (φ u) (φ a)) :
    DiscJet k H R m →* DiscJet k H S n where
  toFun g := ⟨Units.map φ g.factor, pointsMap k H φ g.arc⟩
  map_one' := DiscJet.ext (map_one _) (map_one _)
  map_mul' g h := by
    let φ' : TruncatedDisc R m →* TruncatedDisc S n := φ
    let g' : DiscJet k H S n := ⟨Units.map φ' g.factor, pointsMap k H φ g.arc⟩
    have hc : φ.comp g.change = g'.change.comp φ := AlgHom.ext fun a => hφ _ a
    have h1 : Units.map φ' (Units.map g.change h.factor) =
        Units.map g'.change (Units.map φ' h.factor) := Units.ext (AlgHom.congr_fun hc h.factor)
    have h2 : pointsMap k H φ (pointsMap k H g.change h.arc) =
        pointsMap k H g'.change (pointsMap k H φ h.arc) := congrArg (pointsMap k H · h.arc) hc
    exact DiscJet.ext ((map_mul (Units.map φ') _ _).trans (congrArg (g'.factor * ·) h1))
      ((map_mul (pointsMap k H φ) _ _).trans (congrArg (g'.arc * ·) h2))

/-- The map of jets along a map of algebras. -/
def map (φ : R →ₐ[k] S) : DiscJet k H R m →* DiscJet k H S m :=
  mapFunctions (TruncatedDisc.map φ) (TruncatedDisc.map_rescale φ)

theorem map_id (g : DiscJet k H R m) : map (AlgHom.id k R) g = g :=
  DiscJet.ext (Units.ext (TruncatedDisc.map_id _))
    (Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => TruncatedDisc.map_id _)))

theorem map_comp (φ : R →ₐ[k] S) (ψ : S →ₐ[k] T) (g : DiscJet k H R m) :
    map (ψ.comp φ) g = map ψ (map φ g) :=
  DiscJet.ext (Units.ext (TruncatedDisc.map_comp φ ψ _))
    (Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => TruncatedDisc.map_comp φ ψ _)))

/-- The truncation of jets at a lower power of the coordinate. -/
def truncate {n : ℕ} (h : m ≤ n) : DiscJet k H R n →* DiscJet k H R m :=
  mapFunctions ((TruncatedDisc.truncate h).restrictScalars k) (TruncatedDisc.truncate_rescale h)

theorem truncate_map {n : ℕ} (h : m ≤ n) (φ : R →ₐ[k] S) (g : DiscJet k H R n) :
    truncate h (map φ g) = map φ (truncate h g) :=
  DiscJet.ext (Units.ext (TruncatedDisc.truncate_map h φ _))
    (Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => TruncatedDisc.truncate_map h φ _)))

end DiscJet

end SatakeTheory.OneLabel
