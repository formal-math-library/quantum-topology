import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleFoams

/-!
# Three closed foams

Beside the sphere and the theta foam of `ExampleFoams`:

* `GlFoam.Witness.septumFoam`: a sphere with an equatorial disc and half a disc in the upper
  chamber, with two singular points, four bindings and six facets of thicknesses
  `1, 2, 1, 3, 2, 1`.
-/

namespace GlFoam.Witness

open Triangulation FiniteCheck

/-- The vertices of the septum foam: `0` is the centre, `1` to `4` the equator, `5` and `6` the
poles. -/
def septumVertex : Fin 14 → Fin 3 → Fin 7 :=
  ![![6, 2, 1], ![5, 1, 2], ![0, 1, 2], ![6, 3, 2], ![5, 2, 3], ![0, 2, 3], ![6, 4, 3],
    ![5, 3, 4], ![0, 3, 4], ![6, 1, 4], ![5, 4, 1], ![0, 4, 1], ![0, 1, 5], ![0, 5, 3]]

/-- The cyclic orders of the septum foam. -/
def septumNext (s : Fin 14 × Fin 3) : Fin 14 × Fin 3 :=
  (![![(0, 0), (2, 1), (0, 2)], ![(12, 1), (0, 1), (1, 2)], ![(12, 0), (1, 1), (2, 2)],
    ![(3, 0), (5, 1), (3, 2)], ![(4, 0), (3, 1), (13, 1)], ![(5, 0), (4, 1), (13, 2)],
    ![(6, 0), (8, 1), (6, 2)], ![(4, 2), (6, 1), (7, 2)], ![(5, 2), (7, 1), (8, 2)],
    ![(9, 0), (11, 1), (9, 2)], ![(10, 0), (9, 1), (1, 0)], ![(11, 0), (10, 1), (2, 0)],
    ![(11, 2), (10, 2), (12, 2)], ![(13, 0), (7, 0), (8, 0)]] :
      Fin 14 → Fin 3 → Fin 14 × Fin 3) s.1 s.2

/-- The thickness of a triangle of the septum foam. -/
def septumLabel : Fin 14 → ℕ := ![3, 2, 1, 3, 2, 1, 3, 1, 2, 3, 1, 2, 1, 1]

/-- The successor of a dart around its end in the septum foam. -/
def septumSucc (d : (Fin 14 × Fin 3) × Bool) : (Fin 14 × Fin 3) × Bool :=
  dartOfIndex (([8, 55, 54, 23, 22, 15, 2, 25, 24, 75, 64, 14, 9, 31, 30, 71, 73, 3, 26, 1, 0, 41, 40, 33,
    20, 81, 42, 11, 10, 32, 27, 49, 83, 17, 16, 21, 44, 19, 18, 59, 58, 51, 38, 61, 60, 80, 28,
    50, 45, 67, 66, 35, 82, 39, 62, 37, 36, 5, 4, 69, 56, 74, 6, 47, 46, 68, 63, 13, 72, 53,
    52, 57, 65, 79, 78, 12, 70, 7, 43, 34, 48, 77, 76, 29] : List ℕ).getD (dartIndex d) 0)

/-- The first dart of the region of a dart in the septum foam. -/
def septumRegion (d : (Fin 14 × Fin 3) × Bool) : ℕ :=
  ([0, 1, 2, 3, 4, 5, 2, 7, 0, 9, 10, 11, 9, 13, 11, 5, 16, 3, 18, 1, 0, 21, 4, 3, 0, 7, 18,
    11, 10, 29, 11, 13, 29, 3, 16, 21, 36, 1, 18, 39, 4, 21, 18, 43, 36, 45, 10, 47, 45, 13,
    47, 21, 52, 39, 2, 1, 36, 5, 4, 39, 36, 43, 2, 47, 10, 65, 47, 13, 65, 39, 52, 5, 65, 16,
    43, 9, 52, 7, 43, 16, 45, 7, 52, 29] : List ℕ).getD (dartIndex d) 0

/-- The regions are respected by the turns. -/
theorem septumRegion_turns : ∀ a b, dartPoint septumVertex a = dartPoint septumVertex b →
    TurnsTo septumVertex septumNext (otherCorner a) b → septumRegion a = septumRegion b := by
  decide +kernel

/-- The successor is a turn. -/
theorem septumSucc_turns : ∀ a, dartPoint septumVertex (septumSucc a) = dartPoint septumVertex a ∧
    TurnsTo septumVertex septumNext (otherCorner a) (septumSucc a) := by
  decide +kernel

/-- Each region is one orbit of the successor. -/
theorem septumRegion_orbit : ∀ a b, dartPoint septumVertex a = dartPoint septumVertex b →
    septumRegion a = septumRegion b → ∃ j : Fin 10, septumSucc^[j] a = b := by
  decide +kernel

/-- Euler's formula at every vertex of the septum foam. -/
theorem septum_euler : ∀ v, ((Finset.univ.filter fun d => dartPoint septumVertex d = v).image
      septumRegion).card + (Finset.univ.filter fun w => w ∈ neighbours septumVertex v).card =
    (Finset.univ.filter fun t => ∃ k, septumVertex t k = v).card + 2 := by
  decide +kernel

/-- The links of the septum foam. -/
theorem septum_links : ∀ v, InteriorCheck septumVertex 10 v := by
  decide +kernel

/-- A sphere with an equatorial disc and half a disc in the upper chamber. -/
def septumFoam : Foam (Fin 7) where
  numTriangles := 14
  vertex := septumVertex
  prev := septumNext
  vertex_injective := by decide +kernel
  triangle_injective := by decide +kernel
  sides_le := by decide +kernel
  regular_opposite := by decide +kernel
  prev_of_not_binding := by decide +kernel
  prev_of_binding := by decide +kernel
  exists_thick := by decide +kernel
  thickness := Quot.lift septumLabel (by decide +kernel)
  thickness_pos := by
    rintro ⟨t⟩
    fin_cases t <;> simp [septumLabel]
  flow := by
    have key : ∀ s, IsThick septumVertex septumNext s → septumLabel s.1 =
        septumLabel (septumNext s).1 + septumLabel (septumNext (septumNext s)).1 := by
      decide +kernel
    exact key
  link v _ := Or.inl (interiorLink_of_check _ (septum_links v))
  compatible v _ := isCompatibleAt_of_certificate _ _ septumSucc septumRegion 10
    septumRegion_turns septumSucc_turns septumRegion_orbit v (septum_euler v)

/-- The sphere is closed. -/
theorem sphere_isClosed (a : ℕ) (ha : 0 < a) : (sphere a ha).IsClosed := by
  show ∀ s, ¬ IsBoundary sphereVertex s
  decide +kernel

/-- The theta foam is closed. -/
theorem theta_isClosed (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : (theta a b ha hb).IsClosed := by
  show ∀ s, ¬ IsBoundary thetaVertex s
  decide +kernel

/-- The septum foam is closed. -/
theorem septumFoam_isClosed : septumFoam.IsClosed := by
  show ∀ s, ¬ IsBoundary septumVertex s
  decide +kernel

end GlFoam.Witness
