import Canon.Lemmas.Skein.Teichmuller.TorusTriangulation
import Canon.Lemmas.Topology.TorusWinding
import Canon.Topology.MappingClassGroup.CentralExtension

/-!
# The counterclockwise orientation of the once-punctured torus

The once-punctured torus `S¹ × S¹ ∖ {(1, 1)}` lies in the torus `(ℝ/ℤ)²`, where an embedded
square has a winding number around its centre. The embedded squares that wind once
counterclockwise form an orientation of the punctured torus, `TorusTriangulation.orientation`:
the two triangles of `torusIdealTriangulation`, run through `v₀ → v₁ → v₂`, are positive for it.
-/

noncomputable section

open Set unitInterval CombinatorialTriangulation Topology TorusWinding

namespace TorusTriangulation

/-- The once-punctured torus inside `(ℝ/ℤ)²`: `(ang a, ang b) ↦ (a, b)`. -/
def toT2 : C(torusPunctured.carrier, T2) where
  toFun z := ((AddCircle.homeomorphCircle one_ne_zero).symm z.1.1,
    (AddCircle.homeomorphCircle one_ne_zero).symm z.1.2)
  continuous_toFun := by fun_prop

theorem isEmbedding_toT2 : IsEmbedding toT2 :=
  (((AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm.prodCongr
    (AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm).isEmbedding).comp
      IsEmbedding.subtypeVal

theorem homeomorphCircle_symm_ang (a : ℝ) :
    (AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm (ang a) = (a : UnitAddCircle) := by
  rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  simp [ang]

theorem continuous_stdVec : Continuous stdVec :=
  Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun
    x : I × I => ((x.1 : ℝ) / 2 - 1 / 4, (x.2 : ℝ) / 2 - 1 / 4))

theorem stdVec_ne {x : I × I} (hx : x ≠ ctr) : stdVec x ≠ 0 := fun h => by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [stdVec, Complex.zero_re, Complex.zero_im] at h1 h2
  exact hx (Prod.ext (Subtype.ext (by simp only [ctr, half]; linarith))
    (Subtype.ext (by simp only [ctr, half]; linarith)))

/-- An injective square of the punctured torus with the angles `a + b (s + t)` and `a' + b t`,
`b ≠ 0`, winds once counterclockwise. -/
theorem mem_posSquares_of_shear (φ : C(I × I, torusPunctured.carrier))
    (hφ : Function.Injective φ) (a a' b : ℝ) (hb : b ≠ 0)
    (h₁ : ∀ p : I × I, (φ p).1.1 = ang (a + b * (p.1 + p.2)))
    (h₂ : ∀ p : I × I, (φ p).1.2 = ang (a' + b * p.2)) :
    IsEmbedding φ ∧ toT2.comp φ ∈ posSquares := by
  have hemb : IsEmbedding φ := (φ.continuous.isClosedEmbedding hφ).isEmbedding
  refine ⟨hemb, isEmbedding_toT2.comp hemb, ?_⟩
  have hv : vec (toT2.comp φ) = fun x => ((2 * b : ℝ) : ℂ) *
      (⟨(stdVec x).re + (stdVec x).im, (stdVec x).im⟩ : ℂ) := by
    rw [vec_eq (toT2.comp φ) ⟨fun p => a + b * (p.1 + p.2), by fun_prop⟩
      ⟨fun p => a' + b * p.2, by fun_prop⟩
      (fun x => by
        change _ = (AddCircle.homeomorphCircle one_ne_zero).symm (φ x).1.1
        rw [h₁, homeomorphCircle_symm_ang]; rfl)
      (fun x => by
        change _ = (AddCircle.homeomorphCircle one_ne_zero).symm (φ x).1.2
        rw [h₂, homeomorphCircle_symm_ang]; rfl)]
    funext x
    apply Complex.ext <;> simp [vecOf, stdVec, ctr, half] <;> ring
  have hc : Continuous fun x : I × I => (⟨(stdVec x).re + (stdVec x).im, (stdVec x).im⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (by
      have := continuous_stdVec
      fun_prop : Continuous fun x : I × I => ((stdVec x).re + (stdVec x).im, (stdVec x).im))
  have h0 : ∀ x : I × I, x ≠ ctr →
      (⟨(stdVec x).re + (stdVec x).im, (stdVec x).im⟩ : ℂ) ≠ 0 := fun x hx h => by
    have h2 : (stdVec x).im = 0 := congrArg Complex.im h
    have h1 : (stdVec x).re + (stdVec x).im = 0 := congrArg Complex.re h
    exact stdVec_ne hx (Complex.ext (by simpa [h2] using h1) h2)
  rw [wind, hv, W_const_mul hc h0 (by exact_mod_cast mul_ne_zero two_ne_zero hb),
    W_shear continuous_stdVec fun x hx => stdVec_ne hx, W_stdVec]

theorem le_one_of_mem (x : stdSimplex ℝ (Fin 3)) (j : Fin 3) : x.1 j ≤ 1 := by
  have := x.2.1 0; have := x.2.1 1; have := x.2.1 2; have := sum_three x
  fin_cases j <;> simp <;> linarith

/-- Two points of one face are joined in the punctured torus: a triangle without its vertices is
convex. -/
theorem joined_realMap (f : Fin 2) (y z : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) :
    Joined (realMap ⟨f, y⟩) (realMap ⟨f, z⟩) := by
  let γ : Path y z :=
    { toFun := fun t => ⟨⟨fun j => (1 - t) * y.1.1 j + t * z.1.1 j,
          fun j => add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) (y.1.2.1 j))
            (mul_nonneg t.2.1 (z.1.2.1 j)), by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, y.1.2.2, z.1.2.2]
          ring⟩, fun j h => by
          have hy := lt_of_le_of_ne (le_one_of_mem y.1 j) (y.2 j)
          have hz := lt_of_le_of_ne (le_one_of_mem z.1 j) (z.2 j)
          have h' : (1 - (t : ℝ)) * y.1.1 j + t * z.1.1 j = 1 := h
          have ht0 := t.2.1
          have ht1 := t.2.2
          nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hy.le),
            mul_nonneg ht0 (sub_nonneg.2 hz.le)]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun j => ?_) _) _
        fun_prop
      source' := Subtype.ext (Subtype.ext (funext fun j => by simp))
      target' := Subtype.ext (Subtype.ext (funext fun j => by simp)) }
  exact ⟨γ.map (realMap.continuous.comp continuous_sigmaMk)⟩

/-- The point `((2 - s - t) / 4, (1 + s) / 4, (1 + t) / 4)` of the triangle without its
vertices: it runs through a square around the barycentre, from `v₀` towards `v₁` with `s` and
towards `v₂` with `t`. -/
def squarePoint (p : I × I) : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  ⟨mk3 ((2 - p.1 - p.2) / 4) ((1 + p.1) / 4) ((1 + p.2) / 4)
    (by linarith [p.1.2.2, p.2.2.2]) (by linarith [p.1.2.1]) (by linarith [p.2.2.1]) (by ring),
    fun j => by
      have := p.1.2.2; have := p.2.2.2; have := p.1.2.1; have := p.2.2.1
      match j with
      | 0 => exact fun h => by have h' : (2 - (p.1 : ℝ) - p.2) / 4 = 1 := h; linarith
      | 1 => exact fun h => by have h' : (1 + (p.1 : ℝ)) / 4 = 1 := h; linarith
      | 2 => exact fun h => by have h' : (1 + (p.2 : ℝ)) / 4 = 1 := h; linarith⟩

theorem continuous_squarePoint : Continuous squarePoint := by
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun j => ?_) _) _
  match j with
  | 0 => exact (by fun_prop : Continuous fun p : I × I => (2 - (p.1 : ℝ) - p.2) / 4)
  | 1 => exact (by fun_prop : Continuous fun p : I × I => (1 + (p.1 : ℝ)) / 4)
  | 2 => exact (by fun_prop : Continuous fun p : I × I => (1 + (p.2 : ℝ)) / 4)

/-- The square `squarePoint` inside the face `f` of the punctured torus. -/
def faceSquare (f : Fin 2) : C(I × I, torusPunctured.carrier) :=
  realMap.comp ⟨fun p => ⟨f, squarePoint p⟩, continuous_sigmaMk.comp continuous_squarePoint⟩

theorem faceSquare_injective (f : Fin 2) : Function.Injective (faceSquare f) := by
  intro p q h
  have h' : torusMap ⟨f, (squarePoint p).1⟩ = torusMap ⟨f, (squarePoint q).1⟩ :=
    congrArg Subtype.val h
  have e := eq_of_torusMap_eq (squarePoint p).2 (squarePoint q).2 h'
  have e1 := congrArg (fun x : stdSimplex ℝ (Fin 3) => x.1 1) e
  have e2 := congrArg (fun x : stdSimplex ℝ (Fin 3) => x.1 2) e
  simp [squarePoint, mk3] at e1 e2
  exact Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (by linarith))

theorem faceSquare_mem_posSquares (f : Fin 2) :
    IsEmbedding (faceSquare f) ∧ toT2.comp (faceSquare f) ∈ posSquares := by
  fin_cases f
  · refine mem_posSquares_of_shear _ (faceSquare_injective 0) (1 / 2) (1 / 4) (1 / 4)
      (by norm_num) (fun p => ?_) fun p => ?_
    · change ang (sq 0 (squarePoint p).1).1 = _
      congr 1
      simp [sq_zero, squarePoint, mk3]
      ring
    · change ang (sq 0 (squarePoint p).1).2 = _
      congr 1
      simp [sq_zero, squarePoint, mk3]
      ring
  · refine mem_posSquares_of_shear _ (faceSquare_injective 1) (1 / 2) (3 / 4) (-(1 / 4))
      (by norm_num) (fun p => ?_) fun p => ?_
    · change ang (sq 1 (squarePoint p).1).1 = _
      congr 1
      simp [sq_one, squarePoint, mk3]
      ring
    · change ang (sq 1 (squarePoint p).1).2 = _
      congr 1
      simp [sq_one, squarePoint, mk3]
      ring

/-- The orientation of the once-punctured torus whose discs are the embedded squares that wind
once counterclockwise in `(ℝ/ℤ)²`. -/
def orientation : DiscOrientation torusPunctured.carrier where
  discs := {φ | IsEmbedding φ ∧ toT2.comp φ ∈ posSquares}
  isEmbedding _ h := h.1
  isotopy_mem H hH h0 :=
    ⟨hH 1, posSquares_isotopy (toT2.comp H) (fun t => isEmbedding_toT2.comp (hH t)) h0.2⟩
  covers x := by
    obtain ⟨⟨f, y⟩, rfl⟩ := realMap_surjective x
    exact ⟨faceSquare f, faceSquare_mem_posSquares f, joined_realMap f y _⟩
  swap_notMem _ h h' := posSquares_swap h.2 h'.2

/-- An injective square of the punctured torus with the angles `a + b (s + t)` and `a' + b t`,
`b ≠ 0`, is a disc of the counterclockwise orientation. -/
theorem mem_orientation_of_shear (φ : C(I × I, torusPunctured.carrier))
    (hφ : Function.Injective φ) (a a' b : ℝ) (hb : b ≠ 0)
    (h₁ : ∀ p : I × I, (φ p).1.1 = ang (a + b * (p.1 + p.2)))
    (h₂ : ∀ p : I × I, (φ p).1.2 = ang (a' + b * p.2)) : φ ∈ orientation.discs :=
  mem_posSquares_of_shear φ hφ a a' b hb h₁ h₂

/-- A homeomorphism of the punctured torus of the form `(a, b) ↦ (a b, b)`, a Dehn twist, keeps
the counterclockwise orientation. -/
theorem comp_mem_orientation_iff_of_shear (g : torusPunctured.carrier ≃ₜ torusPunctured.carrier)
    (hg : ∀ z, (g z).1 = (z.1.1 * z.1.2, z.1.2)) (φ : C(I × I, torusPunctured.carrier)) :
    (g : C(torusPunctured.carrier, torusPunctured.carrier)).comp φ ∈ orientation.discs ↔
      φ ∈ orientation.discs := by
  have hemb : IsEmbedding ((g : C(torusPunctured.carrier, torusPunctured.carrier)).comp φ) ↔
      IsEmbedding φ := g.isEmbedding.of_comp_iff
  have hw : ∀ hφ : IsEmbedding φ,
      wind (toT2.comp ((g : C(torusPunctured.carrier, torusPunctured.carrier)).comp φ)) =
        wind (toT2.comp φ) := fun hφ =>
    wind_shear (isEmbedding_toT2.comp hφ).injective fun x => by
      have e := hg (φ x)
      refine Prod.ext ?_ ?_
      · change (AddCircle.homeomorphCircle one_ne_zero).symm (g (φ x)).1.1 =
          (AddCircle.homeomorphCircle one_ne_zero).symm (φ x).1.1 +
            (AddCircle.homeomorphCircle one_ne_zero).symm (φ x).1.2
        rw [e, Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply,
          AddCircle.toCircle_add, ← AddCircle.homeomorphCircle_apply one_ne_zero,
          ← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.apply_symm_apply,
          Homeomorph.apply_symm_apply]
      · change (AddCircle.homeomorphCircle one_ne_zero).symm (g (φ x)).1.2 =
          (AddCircle.homeomorphCircle one_ne_zero).symm (φ x).1.2
        rw [e]
  constructor
  · rintro ⟨h₁, -, h₃⟩
    have hφ := hemb.1 h₁
    exact ⟨hφ, isEmbedding_toT2.comp hφ, (hw hφ).symm.trans h₃⟩
  · rintro ⟨hφ, -, h₃⟩
    exact ⟨hemb.2 hφ, isEmbedding_toT2.comp (hemb.2 hφ), (hw hφ).trans h₃⟩

end TorusTriangulation
