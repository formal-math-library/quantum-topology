/-
Goldman's pairing as the cup product on the fundamental class of a surface.
-/
import Canon.Lemmas.Goldman.Parabolic.FundamentalCycle
import Canon.Lemmas.Links3.Goldman.FoxChain
import Canon.SU2Rep.SymplecticVolume

/-!
# Goldman's pairing and the fundamental class

`SU2Rep.goldmanPairing` is written with the Fox derivatives of the relation of the standard
generators.  It is the cup product of the two crossed homomorphisms, evaluated on the fundamental
class of the surface, whatever cycle represents this class.

## Main results

* `SU2Rep.goldmanPairing_eq_cup_fundamentalCycle`: the value on every fundamental cycle.
-/

open Matrix
open scoped Manifold ContDiff

namespace SU2Rep

/-- The cup product of two crossed homomorphisms is a two-cocycle. -/
theorem cupForm_cocycle {Γ : Type*} [Group Γ] {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (u v : cocycles ρ) (x y z : Γ) : cupForm ρ u v y z + cupForm ρ u v x (y * z) =
      cupForm ρ u v (x * y) z + cupForm ρ u v x y := by
  have hx : (ρ x)⁻¹.1 * (ρ x).1 = 1 := by
    rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
  have h : ((ρ x).1 * u.1 y * (ρ x)⁻¹.1 * ((ρ (x * y)).1 * v.1 z * (ρ (x * y))⁻¹.1)).trace =
      (u.1 y * ((ρ y).1 * v.1 z * (ρ y)⁻¹.1)).trace := by
    rw [map_mul, _root_.mul_inv_rev, Submonoid.coe_mul, Submonoid.coe_mul]
    calc _ = ((ρ x).1 * (u.1 y * ((ρ x)⁻¹.1 * (ρ x).1) *
          ((ρ y).1 * v.1 z * (ρ y)⁻¹.1)) * (ρ x)⁻¹.1).trace := by simp only [mul_assoc]
      _ = _ := by rw [hx, mul_one, trace_mul_comm, ← mul_assoc, hx, one_mul]
  have e : cupForm ρ u v (x * y) z = cupForm ρ u v y z -
      ((u.1 x * ((ρ (x * y)).1 * v.1 z * (ρ (x * y))⁻¹.1)).trace).re := by
    rw [cupForm, u.2.2 x y, add_mul, trace_add, Complex.add_re, h, cupForm]
    ring
  have e' : cupForm ρ u v x (y * z) = cupForm ρ u v x y -
      ((u.1 x * ((ρ (x * y)).1 * v.1 z * (ρ (x * y))⁻¹.1)).trace).re := by
    have hc : (ρ x).1 * v.1 (y * z) * (ρ x)⁻¹.1 = (ρ x).1 * v.1 y * (ρ x)⁻¹.1 +
        (ρ (x * y)).1 * v.1 z * (ρ (x * y))⁻¹.1 := by
      rw [v.2.2 y z, map_mul, _root_.mul_inv_rev, Submonoid.coe_mul, Submonoid.coe_mul]
      simp only [mul_add, add_mul, mul_assoc]
    rw [cupForm, hc, mul_add, trace_add, Complex.add_re, cupForm]
    ring
  rw [e, e']
  ring

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x : S}

/-- **Goldman's pairing is the cup product on the fundamental class.**  Let `a`, `b` be standard
generators of the fundamental group of a closed oriented surface.  For all crossed homomorphisms
`u`, `v` and every two-cycle `z` that represents the fundamental class, the pairing of `u` and `v`
is the value on `z` of the two-cocycle `B_* (u ∪ v)`, which is `B (u p, ρ(p) (v q) ρ(p)⁻¹)` on
`(p, q)`, for the form `B (X, Y) = -Re tr (X Y)`. -/
theorem goldmanPairing_eq_cup_fundamentalCycle {g : ℕ} {a b : Fin g → FundamentalGroup.Concat S x}
    {c : Fin 0 → FundamentalGroup.Concat S x} (h : Surface.IsStandardGeneratorSystem o x a b c)
    (hab : IsStandardGenerators a b)
    (ρ : FundamentalGroup.Concat S x →* specialUnitaryGroup (Fin 2) ℂ) (u v : cocycles ρ)
    {z : FundamentalGroup.Concat S x × FundamentalGroup.Concat S x →₀ ℤ}
    (hz : Goldman.IsFundamentalGroupCycle o x z) :
    goldmanPairing hab ρ u v = z.sum fun pq n =>
      n • -((u.1 pq.1 * ((ρ pq.1).1 * v.1 pq.2 * (ρ pq.1)⁻¹.1)).trace).re := by
  have := h.1.1.compactSpace
  have := h.1.1.t2Space
  have hb : (𝓡∂ 2).boundary S = ∅ := by
    obtain ⟨γ, -, -, hγ, -⟩ := h.2.1
    rw [← hγ, Set.iUnion_of_empty]
  have : BoundarylessManifold (𝓡∂ 2) S := ModelWithCorners.Boundaryless.of_boundary_eq_empty hb
  have h1 : cupForm ρ u v 1 1 = 0 := by
    have := v.2.2 1 1
    simp at this
    simp [cupForm, this]
  have hf := cupForm_cocycle u v
  have e := Goldman.linearCombination_eq_zero_of_mem_boundaries₂ hf
    (Published3.surfaceFundamentalCycle_sub_relatorChain_mem a b c)
  rw [map_sub, sub_eq_zero] at e
  refine Eq.trans ?_ (e.trans ((h.2.2 rfl).linearCombination_congr hz hf h1))
  rw [Published3.linearCombination_surfaceFundamentalCycle, goldmanPairing, goldmanForm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [commutatorProd, commutatorElement_def, mul_assoc]
  ring

end SU2Rep
