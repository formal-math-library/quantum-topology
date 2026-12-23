import Canon.Lemmas.StatementNotions.WebsterWilliamson.Braid.Tail

/-!
# The direct image of the constant sheaf to the braid without its first letter

Forgetting the first letter of a braid word is a bundle of projective lines, with the circle bundle
of the line of the first strand of the letter.
-/

universe w

open scoped lp ComplexConjugate
open CategoryTheory Limits TopCat.Sheaf.Microlocal StatementNotions.WebsterWilliamson Metric Set
open Soergel InnerProductSpace

noncomputable section

namespace WebsterWilliamson.OpenBraid

variable {n : ℕ} {l : Fin (n - 1) × Bool} {w : List (Fin (n - 1) × Bool)}

theorem norm_sq_add_eq_one (v : PlaneSphere) : ‖v.1 0‖ ^ 2 + ‖v.1 1‖ ^ 2 = 1 := by
  have := mem_sphere_zero_iff_norm.1 v.2
  rwa [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at this

section Sphere

variable {u v : ℓ²(ℕ, ℂ)} (hu : u ≠ 0) (hv : v ≠ 0)

/-- The unit vector with given coordinates in the plane of two vectors. -/
def planeVector (z : PlaneSphere) : UnitVector :=
  ⟨(z.1 0 / ‖u‖) • copy 0 u + (z.1 1 / ‖v‖) • copy 1 v, by
    have h₁ := norm_ne_zero_iff.2 hu
    have h₂ := norm_ne_zero_iff.2 hv
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_sq_copy_add, norm_div,
      norm_div, Complex.norm_real, Complex.norm_real, norm_norm, norm_norm, div_pow, div_pow,
      div_mul_cancel₀ _ (pow_ne_zero 2 h₁), div_mul_cancel₀ _ (pow_ne_zero 2 h₂),
      norm_sq_add_eq_one]⟩

theorem continuous_planeVector : Continuous (planeVector hu hv) := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

theorem planeVector_injective : Function.Injective (planeVector hu hv) := fun z z' h ↦ by
  have h₁ : (‖u‖ : ℂ) ≠ 0 := by simpa using hu
  have h₂ : (‖v‖ : ℂ) ≠ 0 := by simpa using hv
  obtain ⟨h₃, h₄⟩ := copy_add_injective hu hv (congrArg Subtype.val h)
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · exact (div_left_inj' h₁).1 h₃
  · exact (div_left_inj' h₂).1 h₄

theorem planeVector_smul {t : Circle} {z z' : PlaneSphere}
    (h : (z' : EuclideanSpace ℂ (Fin 2)) = (t : ℂ) • (z : EuclideanSpace ℂ (Fin 2))) :
    planeVector hu hv z' = t • planeVector hu hv z := by
  have h₀ : z'.1 0 = t * z.1 0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h
  have h₁ : z'.1 1 = t * z.1 1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h
  refine Subtype.ext ?_
  change (z'.1 0 / ‖u‖) • copy 0 u + (z'.1 1 / ‖v‖) • copy 1 v =
    (t : ℂ) • ((z.1 0 / ‖u‖) • copy 0 u + (z.1 1 / ‖v‖) • copy 1 v)
  rw [h₀, h₁, smul_add, smul_smul, smul_smul, mul_div_assoc, mul_div_assoc]

/-- The row for which the line of the first strand is that of a unit vector. -/
def planeRow (u v : ℓ²(ℕ, ℂ)) (z : PlaneSphere) : ℂ × ℂ :=
  (-(conj (z.1 1) / ‖u‖), conj (z.1 0) / ‖v‖)

theorem continuous_planeRow (u v : ℓ²(ℕ, ℂ)) : Continuous (planeRow u v) := by
  unfold planeRow
  fun_prop

theorem planeRow_ne_zero (hu : u ≠ 0) (hv : v ≠ 0) (z : PlaneSphere) : planeRow u v z ≠ 0 :=
  fun h ↦ by
    have h₁ := norm_sq_add_eq_one z
    simp only [planeRow, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero, div_eq_zero_iff,
      map_eq_zero, Complex.ofReal_eq_zero, norm_eq_zero, hu, hv, or_false] at h
    simp [h.1, h.2] at h₁

theorem loVector_planeRow (z : PlaneSphere) :
    loVector (planeRow u v z) u v = ((‖u‖ * ‖v‖ : ℝ) : ℂ) • (planeVector hu hv z).1 := by
  have h₁ : (‖u‖ : ℂ) ≠ 0 := by simpa using hu
  have h₂ : (‖v‖ : ℂ) ≠ 0 := by simpa using hv
  have h₃ : ‖hiVector (planeRow u v z) u v‖ ^ 2 = 1 := by
    have h₁ := norm_ne_zero_iff.2 hu
    have h₂ := norm_ne_zero_iff.2 hv
    rw [hiVector, norm_sq_copy_add, planeRow]
    simp only [norm_neg, norm_div, Complex.norm_real, norm_norm, div_pow, RCLike.norm_conj]
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 h₁), div_mul_cancel₀ _ (pow_ne_zero 2 h₂), add_comm,
      norm_sq_add_eq_one]
  have h₄ : (‖hiVector (planeRow u v z) u v‖ : ℂ) ^ 2 = 1 := by exact_mod_cast h₃
  rw [loVector, h₄, inv_one, one_smul, planeVector, smul_add, smul_smul, smul_smul]
  congr 2
  · simp only [planeRow, map_div₀, Complex.conj_conj, Complex.conj_ofReal]
    push_cast
    field_simp
  · simp only [planeRow, map_neg, map_div₀, Complex.conj_conj, Complex.conj_ofReal]
    push_cast
    field_simp

/-- The point whose row is that of a unit vector. -/
def planePoint (l : Fin (n - 1) × Bool) (x : Coordinates w) (z : PlaneSphere) :
    OpenBraid (l :: w) :=
  mk (.cons l ⟨planeRow (x.first (lo n l.1)) (x.first (hi n l.1)) z,
    planeRow_ne_zero (x.first_ne_zero _) (x.first_ne_zero _) z⟩ x)

theorem continuous_planePoint (x : Coordinates w) : Continuous (planePoint l x) :=
  mk.continuous.comp (Coordinates.continuous_cons.comp (.prodMk
    (.subtype_mk (continuous_planeRow _ _) _) continuous_const))

theorem line_planeVector (x : Coordinates w) (z : PlaneSphere) :
    (planeVector (x.first_ne_zero (lo n l.1)) (x.first_ne_zero (hi n l.1)) z).line =
      firstLine (l :: w) (lo n l.1) (planePoint l x z) := by
  set u := planeVector (x.first_ne_zero (lo n l.1)) (x.first_ne_zero (hi n l.1)) z with hu
  have hu₀ : u.1 ≠ 0 := norm_ne_zero_iff.1 (by rw [u.2]; exact one_ne_zero)
  rw [planePoint, IsEquivariant.line_mk, ← UnitVector.normalize_eq hu₀ rfl]
  refine (UnitVector.line_normalize_eq_iff _ (Coordinates.first_ne_zero _ _)).2
    ⟨Units.mk0 ((‖x.first (lo n l.1)‖ * ‖x.first (hi n l.1)‖ : ℝ) : ℂ) ?_, ?_⟩
  · simp [x.first_ne_zero]
  · rw [Coordinates.first_lo]
    exact loVector_planeRow _ _ z

theorem planePoint_eq {x : Coordinates w} {t : Circle} {z z' : PlaneSphere}
    (h : (z' : EuclideanSpace ℂ (Fin 2)) = (t : ℂ) • (z : EuclideanSpace ℂ (Fin 2))) :
    planePoint l x z' = planePoint l x z := by
  have h₀ : z'.1 0 = t * z.1 0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h
  have h₁ : z'.1 1 = t * z.1 1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h
  refine Eq.symm (mk_cons_eq_mk_cons_iff.2 ⟨Units.mk0 (conj (t : ℂ)) (by simp), Prod.ext ?_ ?_⟩)
  · simp only [planeRow, h₁, map_mul, Units.val_mk0, Prod.smul_fst, smul_eq_mul]
    ring
  · simp only [planeRow, h₀, map_mul, Units.val_mk0, Prod.smul_snd, smul_eq_mul]
    ring

theorem exists_planePoint_eq {y : OpenBraid (l :: w)} {x : Coordinates w} (h : tail y = mk x) :
    ∃ z : PlaneSphere, planePoint l x z = y := by
  obtain ⟨r, rfl⟩ := exists_eq_mk_cons h
  set u := x.first (lo n l.1) with hu
  set v := x.first (hi n l.1) with hv
  have h₁ : (‖u‖ : ℂ) ≠ 0 := by simpa using x.first_ne_zero _
  have h₂ : (‖v‖ : ℂ) ≠ 0 := by simpa using x.first_ne_zero _
  obtain ⟨z, hz₀, hz₁⟩ : ∃ z : EuclideanSpace ℂ (Fin 2), z 0 = conj r.1.2 * ‖v‖ ∧
      z 1 = -(conj r.1.1 * ‖u‖) := ⟨!₂[_, _], rfl, rfl⟩
  have hz : z ≠ 0 := by
    rintro rfl
    exact r.2 (Prod.ext (by simpa [h₁] using hz₁) (by simpa [h₂] using hz₀))
  have hz' : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  refine ⟨⟨((‖z‖⁻¹ : ℝ) : ℂ) • z, ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  · refine mk_cons_eq_mk_cons_iff.2 ⟨Units.mk0 (‖z‖ : ℂ) hz', Prod.ext ?_ ?_⟩
    · simp [planeRow, hz₁, ← hu]
      field_simp
    · simp [planeRow, hz₀, ← hv]
      field_simp

end Sphere

/-- The unit vectors over the points with a given tail form a sphere. -/
theorem exists_sphere_tail (y : OpenBraid w) :
    ∃ φ : PlaneSphere → CircleBundle (firstLine (l :: w) (lo n l.1)), Continuous φ ∧
      Function.Injective φ ∧ range φ = {z | tail z.1.1 = y} ∧
        ∀ (t : Circle) (v v' : PlaneSphere), (v' : EuclideanSpace ℂ (Fin 2)) =
          (t : ℂ) • (v : EuclideanSpace ℂ (Fin 2)) → φ v' = t • φ v := by
  obtain ⟨x, rfl⟩ := isOpenQuotientMap_mk.surjective y
  have hu := x.first_ne_zero (lo n l.1)
  have hv := x.first_ne_zero (hi n l.1)
  refine ⟨fun z ↦ ⟨(planePoint l x z, planeVector hu hv z), line_planeVector x z⟩, ?_,
    fun z z' h ↦ planeVector_injective hu hv (congrArg (fun z ↦ z.1.2) h), ?_, ?_⟩
  · exact ((continuous_planePoint x).prodMk (continuous_planeVector hu hv)).subtype_mk _
  · refine Subset.antisymm (range_subset_iff.2 fun z ↦ rfl) fun z hz ↦ ?_
    obtain ⟨v, hv'⟩ := exists_planePoint_eq hz
    obtain ⟨t, ht⟩ := (UnitVector.line_eq_iff (planeVector hu hv v) z.1.2).1
      ((line_planeVector x v).trans ((congrArg _ hv').trans z.2.symm))
    have ht' : (t : ℂ) • v.1 ∈ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Circle.norm_coe, one_mul,
        mem_sphere_zero_iff_norm.1 v.2]
    exact ⟨⟨_, ht'⟩, Subtype.ext (Prod.ext ((planePoint_eq rfl).trans hv')
      ((planeVector_smul hu hv rfl).trans ht.symm))⟩
  · exact fun t z z' h ↦ Subtype.ext (Prod.ext (planePoint_eq h) (planeVector_smul hu hv h))

variable {k : Type} [CommRing k]
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]

/-- The direct image of the constant sheaf under forgetting the first letter is the sum of the
constant sheaf and of its shift by `-2`, by the class of the line of the first strand. -/
theorem isIso_biprodDesc_tail {x : CohomologyClass k (TopCat.of Line) 2}
    (hx : HasEulerClass (TopCat.ofHom UnitVector.line) x) (l : Fin (n - 1) × Bool)
    (w : List (Fin (n - 1) × Bool)) :
    IsIso (biprod.desc ((directImageAdjunction k (TopCat.ofHom (tail (l := l) (w := w)))).unit.app
      (constantPlus k _)) (lower (classEquiv (TopCat.ofHom (tail (l := l) (w := w))) 2
        (pullClass (TopCat.ofHom (firstLine (l :: w) (lo n l.1))) x)))) :=
  isIso_biprodDesc_projectiveLine
    (isFreeQuotient_circleProj (X := TopCat.of (OpenBraid (l :: w))) _) isClosedMap_tail
    (hasEulerClass_circleProj _ hx) exists_sphere_tail

end WebsterWilliamson.OpenBraid
