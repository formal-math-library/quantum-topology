/-
Derivations of families of torsors acting on Čech complexes.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Rows

/-!
# Derivations acting on the Čech complex of an associated bundle

A derivation along a map of families of torsors acts on the sections of an associated bundle on
the charts and on the overlap, and commutes with the Čech differentials.

* `SatakeTheory.CoarseFunctor.FamilyDerivation.mapRows`: the action on the overlap.
* `SatakeTheory.CoarseFunctor.FamilyDerivation.mapPair`: the action on pairs of sections.
* `SatakeTheory.CoarseFunctor.FamilyDerivation.cech_mapPair`: the Čech differentials.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor.FamilyDerivation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H} {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  {f : R →ₐ[k] R'} {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}
  {h : TwoChartTorsor.Hom f T T'}

/-- The action on the sections of an associated bundle over the overlap. -/
def mapRows (x : FamilyDerivation h) : T.P.rows c →ₗ[k] T'.P.rows c :=
  x.isDerivation.mapRows

/-- The action on pairs of sections of an associated bundle over the charts. -/
def mapPair (x : FamilyDerivation h) :
    T.P₀.rows c × T.P₁.rows c →ₗ[k] T'.P₀.rows c × T'.P₁.rows c :=
  x.isDerivation₀.mapRows.prodMap x.isDerivation₁.mapRows

/-- The action over the overlap is constant along the curve. -/
theorem mapRows_tmul_smul (x : FamilyDerivation h) (a : C.A) (v : T.P.rows c) :
    x.mapRows (((1 : R) ⊗ₜ[k] a) • v) = ((1 : R') ⊗ₜ[k] a) • x.mapRows v := by
  have h1 : x.base 1 = 0 := by
    have := x.leibniz 1 1
    simpa using this
  refine (x.isDerivation.mapRows_smul _ v).trans ?_
  rw [LinearMap.rTensor_tmul, h1, zero_tmul, zero_smul, add_zero]
  simp [mapRows]

/-- The powers of the coordinate are constant along the parameters. -/
theorem exists_coord_zpow (C : TwoChartCurve k) (m : ℤ) : ∃ a : C.A, ∀ (R : Type u) [CommRing R]
    [Algebra k R], (↑(C.coord R ^ m) : R ⊗[k] C.A) = 1 ⊗ₜ a := by
  obtain ⟨j, rfl | rfl⟩ := m.eq_nat_or_neg
  · exact ⟨C.i₀ C.t ^ j, fun R _ _ ↦ by simp [TwoChartCurve.coord]⟩
  · exact ⟨C.i₁ C.s ^ j, fun R _ _ ↦ by
      rw [zpow_neg, ← inv_zpow, zpow_natCast, Units.val_pow_eq_pow_val]
      simp [TwoChartCurve.coord]⟩

/-- Derivations commute with the Čech differentials. -/
theorem cech_mapPair (x : FamilyDerivation h) (m : ℤ) (v : T.P₀.rows c × T.P₁.rows c) :
    T'.cech c m (x.mapPair v) = x.mapRows (T.cech c m v) := by
  obtain ⟨a, ha⟩ := exists_coord_zpow C m
  have h₀ : x.mapRows (T.ι₀.mapRows v.1) = T'.ι₀.mapRows (x.isDerivation₀.mapRows v.1) :=
    Subtype.ext (funext fun j ↦ x.map_ι₀ _)
  have h₁ : x.mapRows (T.ι₁.mapRows v.2) = T'.ι₁.mapRows (x.isDerivation₁.mapRows v.2) :=
    Subtype.ext (funext fun j ↦ x.map_ι₁ _)
  simp only [TwoChartTorsor.cech, LinearMap.coe_mk, AddHom.coe_mk, ha, map_sub, mapRows_tmul_smul,
    h₀, h₁]
  rfl

/-- Derivations carry global sections of a twisted bundle to global sections. -/
theorem mapPair_mem_sections (x : FamilyDerivation h) {m : ℤ} {v : T.P₀.rows c × T.P₁.rows c}
    (hv : v ∈ T.sections c m) : x.mapPair v ∈ T'.sections c m := by
  rw [LinearMap.mem_ker] at hv ⊢
  rw [cech_mapPair, hv, map_zero]

/-- The Leibniz rule on pairs of sections. -/
theorem mapPair_baseSMul (x : FamilyDerivation h) (r : R) (v : T.P₀.rows c × T.P₁.rows c) :
    x.mapPair (T.baseSMul c r v) =
      T'.baseSMul c (f r) (x.mapPair v) + T'.baseSMul c (x.base r) (h.mapPair v) :=
  Prod.ext ((x.isDerivation₀.mapRows_smul _ v.1).trans (by simp [TwoChartTorsor.baseSMul]; rfl))
    ((x.isDerivation₁.mapRows_smul _ v.2).trans (by simp [TwoChartTorsor.baseSMul]; rfl))

/-- The action on pairs is additive in the derivation. -/
theorem add_mapPair (x y : FamilyDerivation h) :
    ((x + y).mapPair : T.P₀.rows c × T.P₁.rows c →ₗ[k] _) = x.mapPair + y.mapPair :=
  rfl

/-- The action on pairs is linear over the parameters in the derivation. -/
theorem smul_mapPair (r : R') (x : FamilyDerivation h) (v : T.P₀.rows c × T.P₁.rows c) :
    (r • x).mapPair v = T'.baseSMul c r (x.mapPair v) :=
  Prod.ext (Subtype.ext (funext fun _ ↦ (Algebra.smul_def (r ⊗ₜ[k] (1 : C.A₀)) _).symm))
    (Subtype.ext (funext fun _ ↦ (Algebra.smul_def (r ⊗ₜ[k] (1 : C.A₁)) _).symm))

/-- A derivation of the source followed by the map of families. -/
theorem ofSource_mapPair (x : Atiyah T) (v : T.P₀.rows c × T.P₁.rows c) :
    (ofSource h x).mapPair v = h.mapPair (x.mapPair v) :=
  rfl

/-- A derivation of the target preceded by the map of families. -/
theorem ofTarget_mapPair (x : Atiyah T') (v : T.P₀.rows c × T.P₁.rows c) :
    (ofTarget h x).mapPair v = x.mapPair (h.mapPair v) :=
  rfl

/-- Commutators act by commutators on pairs. -/
theorem lie_mapPair (x y : Atiyah T) (v : T.P₀.rows c × T.P₁.rows c) :
    ⁅x, y⁆.mapPair v = x.mapPair (y.mapPair v) - y.mapPair (x.mapPair v) :=
  rfl

end SatakeTheory.CoarseFunctor.FamilyDerivation
