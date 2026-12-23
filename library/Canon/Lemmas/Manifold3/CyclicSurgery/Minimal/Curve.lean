/-
Zeros of trace discriminants at the points of a curve of characters that are no ideal points.
-/
import Canon.CharacterVariety.IdealPoint
import Canon.Lemmas.AlgebraicSet.CurveLift
import Canon.Lemmas.AlgebraicSet.FunctionField
import Canon.Lemmas.CharacterVariety.Cyclic
import Canon.Lemmas.Manifold3.CyclicSurgery.Minimal.Divisibility

/-!
# Minimality at the points that are no ideal points

Let `C` be an irreducible curve of `SL₂(ℂ)`-characters of a finitely generated group `G` with a
commutator trace different from `2` somewhere on it, let `a`, `b` commute, with the quotient
of `G` by the normal closure of `a` cyclic modulo the centre, and let the abelianisation of `G`
have rank at most one.  At every point `x` of the smooth projective model at which all traces are
regular, `(tr a)² - 4` vanishes to no higher order than `(tr b)² - 4`.

* `Manifold3.CyclicSurgery.exists_mul_eq_curveTrace`: the divisibility in the local ring of `x`.
-/

namespace Manifold3.CyclicSurgery

open Matrix AlgebraicSet CharacterVariety

variable {G : Type*} [Group G]

/-- The pull-back to a curve of representations of a trace function on a curve of characters is
the trace of the tautological representation. -/
theorem functionFieldMap_trace {n : ℕ} (D : Curve (coordinateRingSL n G))
    (C : Curve (characterCoordinateRingSL n G))
    (hcl : @closure _ (zariskiTopology (characterCoordinateRingSL n G))
        (characterMapSL '' D.carrier) = C.carrier) (g : G) :
    functionFieldMap D C hcl (algebraMap (characterCoordinateRingSL n G) C.functionField
        ⟨traceFunctionSL g, Algebra.subset_adjoin (Set.mem_range_self g)⟩) =
      (curveTautologicalRep D g).1.trace := by
  refine (Ideal.ResidueField.map_algebraMap _ _ _ _ _).trans ?_
  have h : (characterComap n G).toRingHom
      ⟨traceFunctionSL g, Algebra.subset_adjoin (Set.mem_range_self g)⟩ =
        (tautologicalRep n G g).1.trace := by
    refine Subtype.ext (funext fun ρ => ?_)
    change Matrix.trace (ρ g).1 = ((∑ i, entryFunction g i i : coordinateRingSL n G) :
      (G →* SpecialLinearGroup (Fin n) ℂ) → ℂ) ρ
    simp [entryFunction, Matrix.trace]
  rw [h, Matrix.trace, map_sum]
  rfl

/-- The pull-back to a curve of `SL₂(ℂ)`-representations of a trace function on a curve of
characters is the trace of the tautological representation. -/
theorem map_curveTrace (D : Curve (coordinateRing G)) (C : Curve (characterCoordinateRing G))
    (hcl : @closure _ (zariskiTopology (characterCoordinateRing G))
        (characterMapB '' D.carrier) = C.carrier)
    (φ : C.functionField →+* D.functionField) (hφ : φ = functionFieldMap (n := 2) D C hcl)
    (g : G) : φ (curveTrace C g) = (curveTautologicalRep D g).1.trace :=
  hφ ▸ functionFieldMap_trace (n := 2) D C hcl g

/-- **Minimality at a point that is no ideal point.** At a point `x` of the smooth model of a
curve of characters where all traces are regular, `(tr a)² - 4` divides `(tr b)² - 4` in the
local ring, if `a` and `b` commute, the quotient by the normal closure of `a` is cyclic modulo
the centre, the abelianisation has rank at most one and some commutator trace is not the constant
`2` on the curve. -/
theorem exists_mul_eq_curveTrace [Group.FG G] (C : Curve (characterCoordinateRing G))
    (x : Place ℂ C.functionField) (hx : ¬ C.IsIdealPoint x)
    (hirr : ∃ g h : G, curveTrace C (g * h * g⁻¹ * h⁻¹) ≠ 2) (a b : G) (hab : Commute a b)
    [IsCyclic (G ⧸ (Subgroup.normalClosure {a} ⊔ Subgroup.center G))]
    (hrank : ∀ x y : G, ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ x ^ m * y ^ n ∈ commutator G) :
    ∃ q ∈ x.ring, q * (curveTrace C a ^ 2 - 4) = curveTrace C b ^ 2 - 4 := by
  obtain ⟨D, hid, y, hcl, hy⟩ := exists_curve_place_comap_eq (coordinateRing G)
    (characterCoordinateRing G) (characterComap 2 G) coordinateRing.eq_of_forall_apply_eq
    coordinateRing.exists_forall_eq_apply characterCoordinateRing.eq_of_forall_apply_eq
    characterCoordinateRing.exists_forall_eq_apply characterMapB (fun _ _ => rfl)
    (fun χ => by
      obtain ⟨_, ρ, rfl⟩ := χ
      exact ⟨ρ, rfl⟩) C x
  set φ : C.functionField →+* D.functionField := functionFieldMap (n := 2) D C hcl with hφdef
  replace hy : x.ring = y.ring.comap φ := hy
  have hchar : CharZero D.functionField :=
    charZero_of_injective_algebraMap (algebraMap ℂ D.functionField).injective
  have hn : ∀ n : ℕ, n ≠ 0 → (n : D.functionField)⁻¹ ∈ y.ring := fun n _ => by
    rw [← map_natCast (algebraMap ℂ D.functionField) n, ← map_inv₀]
    exact y.algebraMap_mem _
  have htr : ∀ g, (curveTautologicalRep D g).1.trace ∈ y.ring := fun g => by
    rw [← map_curveTrace D C hcl φ hφdef g, ← ValuationSubring.mem_comap, ← hy]
    exact by_contra fun hg => hx ⟨_, hg⟩
  obtain ⟨g, h, hgh⟩ := hirr
  obtain ⟨q, hq, hqeq⟩ := exists_mul_eq_of_isCyclic y.ring hn (curveTautologicalRep D) htr
    ⟨g, h, fun he => hgh (φ.injective (by rw [map_ofNat]; exact (map_curveTrace D C hcl φ hφdef _).trans he))⟩
    a b hab hrank
  have hφ : ∀ g, φ (curveTrace C g ^ 2 - 4) = (curveTautologicalRep D g).1.trace ^ 2 - 4 :=
    fun g => by rw [map_sub, map_pow, map_ofNat, map_curveTrace D C hcl φ hφdef g]
  rw [← hφ, ← hφ] at hqeq
  by_cases ha : curveTrace C a ^ 2 - 4 = 0
  · refine ⟨0, x.ring.zero_mem, ?_⟩
    rw [ha, map_zero, mul_zero] at hqeq
    rw [zero_mul, φ.injective (hqeq.symm.trans (map_zero φ).symm)]
  · refine ⟨(curveTrace C b ^ 2 - 4) / (curveTrace C a ^ 2 - 4), ?_, div_mul_cancel₀ _ ha⟩
    rw [hy, ValuationSubring.mem_comap, map_div₀, ← hqeq,
      mul_div_cancel_right₀ _ ((map_ne_zero _).2 ha)]
    exact hq

end Manifold3.CyclicSurgery
