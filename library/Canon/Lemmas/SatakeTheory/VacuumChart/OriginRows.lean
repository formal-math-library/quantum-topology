import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Agrees
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Coordinates
import Canon.Lemmas.SatakeTheory.VacuumChart.SplitFamily

/-!
# Kodaira–Spencer classes at the origin of a family

A family over an algebra with coordinates has a member at the origin, where all coordinates vanish.
The Kodaira–Spencer classes of the coordinate fields are there given by adjoint rows.

## Main definitions

* `SatakeTheory.CoarseFunctor.AreRowsAt`: the classes in a member.
* `SatakeTheory.CoarseFunctor.AreOriginRows`: the classes in the member at the origin.

## Main results

* `SatakeTheory.CoarseFunctor.exists_extendChartLifts_map`: classes under maps of families.
* `SatakeTheory.CoarseFunctor.AreOriginRows.map`: maps of families that preserve coordinates.
-/

noncomputable section

open TensorProduct DerivedGeometry
open HopfAlgebra (PointDerivation adjointCoact antipode)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {C : TwoChartCurve k} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] {r n : ℕ}
  {b : Module.Basis (Fin r) k (PointDerivation k H)} {d : Fin r → Fin r → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) (c : CoordinateSystem k R (Fin n))
  (T : TwoChartTorsor H C R) {T₀ : TwoChartTorsor H C k}

variable {T} in
/-- In the member `T₀` of a family the coordinate fields have the Kodaira–Spencer classes of the
rows `κ`. -/
def AreRowsAt {z : R →ₐ[k] k} (p : TwoChartTorsor.Hom z T T₀)
    (κ : Fin n → T₀.P.rows fun i j ↦ antipode k (d j i)) : Prop :=
  ∀ i, ∃ e₀ e₁, ExtendChartLifts T (c.deriv i) e₀ e₁ ∧
    ∀ a, p.map (e₀ a - e₁ a) = (adjointDerivation T₀.P hd (κ i)).1 (p.map a)

/-- The torsor `T₀` is the member of a family at the origin of the parameters, and there the
coordinate fields have the Kodaira–Spencer classes of the rows `κ`. -/
def AreOriginRows (κ : Fin n → T₀.P.rows fun i j ↦ antipode k (d j i)) : Prop :=
  ∃ (z : R →ₐ[k] k) (p : TwoChartTorsor.Hom z T T₀), (∀ i, z (c.coord i) = 0) ∧ AreRowsAt hd c p κ

variable {hd c T}

/-- **Classes at a point of the parameters** are those of the images under a map of families that
preserves the coordinates. -/
theorem exists_extendChartLifts_map {i : Fin n} {e₀ e₁ : Module.End k T.P}
    (he : ExtendChartLifts T (c.deriv i) e₀ e₁) {T' : TwoChartTorsor H C R'} {φ : R →ₐ[k] R'}
    (f : TwoChartTorsor.Hom φ T T') {c' : CoordinateSystem k R' (Fin n)}
    (hc : ∀ i, φ (c.coord i) = c'.coord i) {z : R →ₐ[k] k} {p : TwoChartTorsor.Hom z T T₀}
    {z' : R' →ₐ[k] k} {p' : TwoChartTorsor.Hom z' T' T₀} (hp : ∀ a, p'.map (f.map a) = p.map a)
    {κ : T₀.P.rows fun i j ↦ antipode k (d j i)}
    (hκ : ∀ a, p.map (e₀ a - e₁ a) = (adjointDerivation T₀.P hd κ).1 (p.map a)) :
    ∃ e₀' e₁', ExtendChartLifts T' (c'.deriv i) e₀' e₁' ∧
      ∀ a, p'.map (e₀' a - e₁' a) = (adjointDerivation T₀.P hd κ).1 (p'.map a) := by
  let : Algebra R R' := φ.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have hD (x) : c'.deriv i (φ x) = φ (c.deriv i x) := DFunLike.congr_fun
    (c.derivation_ext (d := (c'.deriv i).compAlgebraMap R)
      (e := (Algebra.linearMap R R').compDer (c.deriv i)) fun j ↦ by
        classical
        show c'.deriv i (φ (c.coord j)) = φ (c.deriv i (c.coord j))
        rw [hc, c'.deriv_coord, c.deriv_coord]
        split_ifs <;> simp) x
  obtain ⟨e₀', e₁', he', h₀, h₁⟩ := he.exists_extend f hD
  refine ⟨e₀', e₁', he', fun a ↦ ?_⟩
  induction a using f.homOverlap.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add e₀', map_add e₁', add_sub_add_comm, map_add, hx, hy, map_add,
      map_add]
  | mul x y =>
    have h₂ : e₀' (algebraMap _ T'.P x * f.map y) - e₁' (algebraMap _ T'.P x * f.map y) =
        algebraMap _ T'.P x * (e₀' (f.map y) - e₁' (f.map y)) :=
      apply_algebraMap_mul he'.sub_mem x (f.map y)
    show p'.map (e₀' (algebraMap _ T'.P x * f.map y) - e₁' (algebraMap _ T'.P x * f.map y)) =
      (adjointDerivation T₀.P hd κ).1 (p'.map (algebraMap _ T'.P x * f.map y))
    rw [h₂, map_mul, map_mul, p'.map_algebraMap, apply_algebraMap_mul (adjointDerivation _ hd _).2,
      h₀, h₁, ← map_sub, hp, hp, hκ]

variable {κ : Fin n → T₀.P.rows fun i j ↦ antipode k (d j i)}

/-- Maps of families that preserve the coordinates preserve the classes in their members. -/
theorem AreRowsAt.map {z : R →ₐ[k] k} {p : TwoChartTorsor.Hom z T T₀} (h : AreRowsAt hd c p κ)
    {T' : TwoChartTorsor H C R'} {φ : R →ₐ[k] R'} (f : TwoChartTorsor.Hom φ T T')
    {c' : CoordinateSystem k R' (Fin n)} (hc : ∀ i, φ (c.coord i) = c'.coord i) {z' : R' →ₐ[k] k}
    {p' : TwoChartTorsor.Hom z' T' T₀} (hp : ∀ a, p'.map (f.map a) = p.map a) :
    AreRowsAt hd c' p' κ := fun i ↦
  have ⟨_, _, he, hκ⟩ := h i
  exists_extendChartLifts_map he f hc hp hκ

/-- Maps of families that preserve the coordinates and the origin preserve the classes. -/
theorem AreOriginRows.map (h : AreOriginRows hd c T κ) {T' : TwoChartTorsor H C R'}
    {φ : R →ₐ[k] R'} (f : TwoChartTorsor.Hom φ T T') {c' : CoordinateSystem k R' (Fin n)}
    (hc : ∀ i, φ (c.coord i) = c'.coord i)
    (hφ : ∀ z : R →ₐ[k] k, (∀ i, z (c.coord i) = 0) → ∃ z' : R' →ₐ[k] k, z'.comp φ = z) :
    AreOriginRows hd c' T' κ := by
  obtain ⟨z, p, hz, hp⟩ := h
  obtain ⟨z', hz'⟩ := hφ z hz
  obtain ⟨p', hp'⟩ := f.exists_agrees_factor hz' p
  refine ⟨z', p', fun i ↦ ?_, hp.map f hc (DFunLike.congr_fun hp'.2.2.2)⟩
  rw [← hc, ← hz i, ← hz']
  rfl

end SatakeTheory.CoarseFunctor
