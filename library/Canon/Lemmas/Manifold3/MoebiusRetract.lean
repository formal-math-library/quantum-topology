/-
The Möbius band is a retract of the solid torus.
-/
import Canon.Lemmas.Manifold3.Moebius
import Canon.Lemmas.Manifold3.MoebiusDouble
import Canon.Lemmas.Manifold3.Pi1Injective

/-!
# The Möbius band as a retract of the solid torus

Over the point `w = u²` of the circle, the Möbius band of the solid torus `ℂ × Circle` is the real
line through `u` in the disc coordinate.  The orthogonal projection of the disc coordinate onto
this line is `z ↦ (z + conj z * w) / 2`; it does not depend on the choice of the square root `u`,
so these projections form a retraction of the solid torus onto the band, which does not increase
the norm of the disc coordinate.

## Main statements

* `Manifold3.moebiusRetract`, `Manifold3.moebiusRetract_mem`, `Manifold3.moebiusRetract_of_mem`:
  the retraction.
* `Manifold3.isPi1Injective_moebiusBand`, `Manifold3.isPi1Injective_moebiusBandIn_closedBall`:
  the Möbius band of the open solid torus and the compact Möbius band of the closed solid torus
  are π₁-injective.
* `Manifold3.isPi1Injective_moebiusDouble`: so is the boundary of the tubular neighbourhood of
  the band in the open solid torus.
-/

open Set Topology Metric

namespace Manifold3

/-- The retraction `(z, w) ↦ ((z + conj z * w) / 2, w)` of the solid torus `ℂ × Circle` onto the
Möbius band: over `w = u²` it is the orthogonal projection onto the real line through `u`. -/
noncomputable def moebiusRetract (p : ℂ × Circle) : ℂ × Circle :=
  ((p.1 + (starRingEnd ℂ) p.1 * (p.2 : ℂ)) / 2, p.2)

/-- The retraction onto the Möbius band is continuous. -/
theorem continuous_moebiusRetract : Continuous moebiusRetract := by
  unfold moebiusRetract
  fun_prop

/-- The retraction takes its values in the Möbius band. -/
theorem moebiusRetract_mem (p : ℂ × Circle) : moebiusRetract p ∈ moebiusBand := by
  obtain ⟨z, w⟩ := p
  obtain ⟨u, rfl⟩ := exists_circle_sq_eq w
  have hu : (starRingEnd ℂ) (u : ℂ) * (u : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  refine mem_moebiusBand_iff.mpr ⟨(z * (starRingEnd ℂ) (u : ℂ)).re, u, ?_, rfl⟩
  rw [Complex.re_eq_add_conj, map_mul, Complex.conj_conj, Circle.coe_pow]
  linear_combination (-(z / 2)) * hu

/-- The retraction fixes the points of the Möbius band. -/
theorem moebiusRetract_of_mem {p : ℂ × Circle} (hp : p ∈ moebiusBand) : moebiusRetract p = p := by
  obtain ⟨⟨r, u⟩, rfl⟩ := hp
  have hu : (starRingEnd ℂ) (u : ℂ) * (u : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  refine Prod.ext ?_ rfl
  change ((r : ℂ) * (u : ℂ) + (starRingEnd ℂ) ((r : ℂ) * (u : ℂ)) * ((u ^ 2 : Circle) : ℂ)) / 2 =
    (r : ℂ) * (u : ℂ)
  rw [map_mul, Complex.conj_ofReal, Circle.coe_pow]
  linear_combination ((r : ℂ) * (u : ℂ) / 2) * hu

/-- The retraction does not increase the norm of the disc coordinate. -/
theorem norm_moebiusRetract_fst_le (p : ℂ × Circle) : ‖(moebiusRetract p).1‖ ≤ ‖p.1‖ := by
  change ‖(p.1 + (starRingEnd ℂ) p.1 * (p.2 : ℂ)) / 2‖ ≤ ‖p.1‖
  have h : ‖p.1 + (starRingEnd ℂ) p.1 * (p.2 : ℂ)‖ ≤ ‖p.1‖ + ‖p.1‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Circle.norm_coe, mul_one, RCLike.norm_conj]
  rw [norm_div, Complex.norm_ofNat]
  linarith

/-- The Möbius band of the open solid torus is π₁-injective: it is a retract. -/
theorem isPi1Injective_moebiusBand : IsPi1Injective moebiusBand :=
  isPi1Injective_of_retraction moebiusRetract continuous_moebiusRetract moebiusRetract_mem
    fun _ hp => moebiusRetract_of_mem hp

/-- The compact Möbius band of the closed solid torus `D² × S¹` is π₁-injective: the retraction
of the open solid torus onto the Möbius band preserves the closed solid torus. -/
theorem isPi1Injective_moebiusBandIn_closedBall :
    IsPi1Injective (moebiusBandIn (closedBall (0 : ℂ) 1)) := by
  have hmem : ∀ p : closedBall (0 : ℂ) 1 × Circle,
      (moebiusRetract ((p.1 : ℂ), p.2)).1 ∈ closedBall (0 : ℂ) 1 := fun p =>
    mem_closedBall_zero_iff.2
      ((norm_moebiusRetract_fst_le _).trans (mem_closedBall_zero_iff.1 p.1.2))
  refine isPi1Injective_of_retraction
    (fun p => (⟨(moebiusRetract ((p.1 : ℂ), p.2)).1, hmem p⟩, p.2)) ?_ (fun p => ?_)
    fun p hp => ?_
  · refine Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_snd
    exact continuous_fst.comp (continuous_moebiusRetract.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  · exact moebiusRetract_mem ((p.1 : ℂ), p.2)
  · have h := moebiusRetract_of_mem (p := ((p.1 : ℂ), p.2)) hp
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) rfl

/-- The boundary `moebiusDouble` of the tubular neighbourhood of the Möbius band in the open
solid torus is π₁-injective: a loop on it that bounds a singular disc of the solid torus bounds
one on the surface. -/
theorem isPi1Injective_moebiusDouble : IsPi1Injective moebiusDouble :=
  isPi1Injective_of_forall_exists_extension moebiusDouble_exists_extension

end Manifold3
