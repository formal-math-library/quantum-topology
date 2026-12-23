/-
Linear diffeomorphisms of the flat torus `ℝ² / ℤ²` and their mapping classes.
-/
import Canon.Lemmas.Surface.DiffeoTransport
import Canon.Lemmas.Surface.MappingClassExamples
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Surface.ClosedOriented

/-!
# Linear diffeomorphisms of the flat torus

The flat torus `ℝ² / ℤ²` is a smooth surface modelled on the plane, diffeomorphic to the product
of two circles by `[x] ↦ (exp (2 π i x₀), exp (2 π i x₁))`.  Through this diffeomorphism the
monomial maps of `S¹ × S¹` become the linear maps of the flat torus: a matrix `A` of `SL(2, ℤ)`
acts by `[x] ↦ [A x]`.

## Main definitions and results

* `Surface.flatTorusClosedOriented`: the flat torus with its standard orientation, as a closed
  oriented surface of genus one.
* `Surface.flatSL`: the homomorphism from `SL(2, ℤ)` to the group of orientation-preserving
  diffeomorphisms of the flat torus; `Surface.flatSL_proj` gives its values.
* `Surface.flatModHom_injective`: different matrices give different mapping classes.
* `Surface.flatSL_neg_one_apply`: the matrix `-1` acts by `q ↦ -q`;
  `Surface.ncard_fixedPoints_flatSL_neg_one`: this map has exactly four fixed points.
-/

open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace Surface

/-- The flat torus `ℝ² / ℤ²` with its standard orientation is a closed oriented surface of genus
one. -/
def flatTorusClosedOriented : ClosedOriented (FlatTorus 2) 1 :=
  ⟨FlatTorus.orientation 2, isOfType_of_homeomorph_standard
    (FlatTorus.circleProd.toHomeomorph.trans torusHomeomorphStandard)⟩

/-- The orientation of `flatTorusClosedOriented` is the standard orientation. -/
theorem flatTorusClosedOriented_orientation :
    flatTorusClosedOriented.orientation = FlatTorus.orientation 2 :=
  rfl

/-- The linear diffeomorphism `[x] ↦ [A x]` of the flat torus attached to a matrix `A` of
`SL(2, ℤ)`, as a homomorphism to the group of orientation-preserving diffeomorphisms: the
conjugate of the monomial map of `S¹ × S¹` by the diffeomorphism
`[x] ↦ (exp (2 π i x₀), exp (2 π i x₁))`. -/
def flatSL : Matrix.SpecialLinearGroup (Fin 2) ℤ →*
    diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)) :=
  ((conjHomeo FlatTorus.circleProd.toHomeomorph).comp
    ((diffeoGroup torusOrientation (∅ : Set (Circle × Circle))).subtype.comp
      (Torus.slDiffeo torusOrientation))).codRestrict _ fun A =>
    conjHomeo_mem_diffeoGroup FlatTorus.circleProd FlatTorus.preserves_circleProd
      (Torus.slDiffeo torusOrientation A).2

/-- The linear diffeomorphism of a matrix is the conjugate of its monomial map. -/
theorem coe_flatSL (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ((flatSL A : diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :
      FlatTorus 2 ≃ₜ FlatTorus 2) =
      conjHomeo FlatTorus.circleProd.toHomeomorph
        (Torus.slDiffeo torusOrientation A : Circle × Circle ≃ₜ Circle × Circle) :=
  rfl

/-- The linear diffeomorphism of the matrix `A` sends the class of `x` to the class of `A x`. -/
theorem flatSL_proj (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    ((flatSL A : diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :
      FlatTorus 2 ≃ₜ FlatTorus 2) (FlatTorus.proj x) =
      FlatTorus.proj !₂[A.1 0 0 * x 0 + A.1 0 1 * x 1, A.1 1 0 * x 0 + A.1 1 1 * x 1] := by
  rw [coe_flatSL, conjHomeo_apply]
  change FlatTorus.circleProd.symm ((Torus.slDiffeo torusOrientation A :
    Circle × Circle ≃ₜ Circle × Circle) (FlatTorus.circleProd (FlatTorus.proj x))) = _
  rw [FlatTorus.circleProd_proj, Torus.slDiffeo_apply, ← FlatTorus.circleProd_symm_exp]
  congr 2
  · rw [mul_add, Circle.exp_add, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul]
    congr 2 <;> ring
  · rw [mul_add, Circle.exp_add, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul]
    congr 2 <;> ring

/-- The homomorphism from `SL(2, ℤ)` to the mapping class group of the flat torus: the matrix
`A` goes to the class of `[x] ↦ [A x]`. -/
def flatModHom : Matrix.SpecialLinearGroup (Fin 2) ℤ →*
    Mod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)) :=
  (QuotientGroup.mk' _).comp flatSL

/-- The mapping class of a matrix is the class of its linear diffeomorphism. -/
theorem flatModHom_apply (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    flatModHom A = QuotientGroup.mk (flatSL A) :=
  rfl

/-- Different matrices of `SL(2, ℤ)` give different mapping classes of the flat torus: their
linear diffeomorphisms are not even homotopic. -/
theorem flatModHom_injective : Function.Injective flatModHom := by
  refine (injective_iff_map_eq_one flatModHom).2 fun A hA => ?_
  have h1 : SmoothIsotopicThrough (𝓡 2)
      (diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)))
      (flatSL A : FlatTorus 2 ≃ₜ FlatTorus 2) 1 := (QuotientGroup.eq_one_iff _).1 hA
  have h2 := h1.homotopic
  rw [coe_flatSL, ← map_one (conjHomeo FlatTorus.circleProd.toHomeomorph)] at h2
  have h3 := homotopic_of_conjHomeo _ h2
  have h4 : (((1 : Circle × Circle ≃ₜ Circle × Circle)) : C(Circle × Circle, Circle × Circle)) =
      Torus.monomialMap 1 := by
    rw [Torus.monomialMap_one]
    rfl
  rw [Torus.coe_slDiffeo, h4] at h3
  exact Subtype.ext (Torus.monomialMap_homotopic_iff.1 h3)

/-! ### The matrix `-1`: the map `q ↦ -q` -/

/-- The covering projection of the flat torus commutes with negation. -/
theorem FlatTorus.proj_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    FlatTorus.proj (-x) = -FlatTorus.proj x := by
  rw [eq_neg_iff_add_eq_zero, ← FlatTorus.proj_add, neg_add_cancel, FlatTorus.proj_zero]

/-- The linear diffeomorphism of the matrix `-1` is `q ↦ -q`. -/
theorem flatSL_neg_one_apply (q : FlatTorus 2) :
    ((flatSL (-1) : diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :
      FlatTorus 2 ≃ₜ FlatTorus 2) q = -q := by
  obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective q
  rw [flatSL_proj, ← FlatTorus.proj_neg]
  congr 1
  ext i
  fin_cases i <;> simp

/-- On the circle, the elements equal to their inverse are `1` and `-1`. -/
theorem circle_inv_eq_self_iff (a : Circle) : a⁻¹ = a ↔ a = 1 ∨ a = -1 := by
  constructor
  · intro h
    have h1 : a * a = 1 := mul_eq_one_iff_eq_inv.2 h.symm
    have h2 : (a : ℂ) * (a : ℂ) = 1 := by
      rw [← Circle.coe_mul, h1, Circle.coe_one]
    rcases mul_self_eq_one_iff.1 h2 with h3 | h3
    · exact Or.inl (Circle.ext (by rw [h3, Circle.coe_one]))
    · exact Or.inr (Circle.ext (by rw [h3]; simp))
  · rintro (rfl | rfl) <;> simp

/-- The four points `(±1, ±1)` of the torus `S¹ × S¹`. -/
def signPoint (s : Bool × Bool) : Circle × Circle :=
  (if s.1 then 1 else -1, if s.2 then 1 else -1)

/-- The four points `(±1, ±1)` are distinct. -/
theorem signPoint_injective : Function.Injective signPoint := by
  have hne : (1 : Circle) ≠ -1 := by
    intro h
    have h1 := congrArg (fun a : Circle => (a : ℂ)) h
    norm_num at h1
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [signPoint] at h1 h2
  refine Prod.ext ?_ ?_
  · cases a <;> cases a' <;> simp_all
  · cases b <;> cases b' <;> simp_all

/-- The fixed points of the inversion of the torus `S¹ × S¹` are the four points `(±1, ±1)`. -/
theorem fixedPoints_inv_torus :
    Function.fixedPoints (Homeomorph.inv (Circle × Circle)) = Set.range signPoint := by
  ext ⟨a, b⟩
  constructor
  · intro h
    have h1 : (a⁻¹, b⁻¹) = (a, b) := h
    have ha := (circle_inv_eq_self_iff a).1 (congrArg Prod.fst h1)
    have hb := (circle_inv_eq_self_iff b).1 (congrArg Prod.snd h1)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact ⟨(true, true), rfl⟩
    · exact ⟨(true, false), rfl⟩
    · exact ⟨(false, true), rfl⟩
    · exact ⟨(false, false), rfl⟩
  · rintro ⟨⟨s, t⟩, h⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [signPoint] at h1 h2
    change (a⁻¹, b⁻¹) = (a, b)
    refine Prod.ext ?_ ?_
    · exact (circle_inv_eq_self_iff a).2 (by cases s <;> simp_all)
    · exact (circle_inv_eq_self_iff b).2 (by cases t <;> simp_all)

/-- The monomial map of the matrix `-1` is the inversion of the torus `S¹ × S¹`. -/
theorem coe_slDiffeo_neg_one :
    (Torus.slDiffeo torusOrientation (-1) : Circle × Circle ≃ₜ Circle × Circle) =
      Homeomorph.inv (Circle × Circle) := by
  ext x : 1
  rw [Torus.slDiffeo_apply]
  refine Prod.ext ?_ ?_ <;> simp

/-- **The map `q ↦ -q` of the flat torus has exactly four fixed points**, the classes of the
points with coordinates in `{0, 1/2}`. -/
theorem ncard_fixedPoints_flatSL_neg_one :
    (Function.fixedPoints ((flatSL (-1) :
      diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :
        FlatTorus 2 ≃ₜ FlatTorus 2)).ncard = 4 := by
  rw [coe_flatSL, ncard_fixedPoints_conjHomeo, coe_slDiffeo_neg_one, fixedPoints_inv_torus,
    ← Set.image_univ, Set.ncard_image_of_injective _ signPoint_injective, Set.ncard_univ,
    Nat.card_eq_fintype_card]
  rfl

end Surface
