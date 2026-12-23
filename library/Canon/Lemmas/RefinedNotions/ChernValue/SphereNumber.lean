/-
The Chern number of the tangent planes of the sphere.
-/
import Canon.Lemmas.ComplementaryLemmas.Clutching.Sphere
import Canon.Lemmas.ComparisonTheorems.FramingNumber.OriginValue
import Canon.Lemmas.ComparisonTheorems.FramingNumber.RealThom
import Canon.Lemmas.ComparisonTheorems.FramingNumber.TautologicalLine
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ThomFrame
import Canon.Lemmas.OpenCochains.PowerMap
import Canon.Lemmas.RefinedNotions.ChernValue.SphereTangent

/-!
# The Chern number of the sphere

The line bundle of the tangent planes of the sphere has a section whose only zero, of order two, is
the south pole.  So its first Chern class has the value two on the sphere.

## Main result

* `RefinedNotions.linearCombination_sphereTangent`
-/

open AlgebraicTopology ComparisonTheorems.FramingNumber Bundle CategoryTheory Manifold Module OpenCochains
  Set Simplicial
open ComplementaryLemmas.Clutching

noncomputable section

namespace RefinedNotions

/-- The tangent vector at `n` with the coordinate `c` in the frame `ε`. -/
def tangentVector (ε : ℤˣ) (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (c : ℂ) :
    TotalSpace ℂ sphereTangent.Fiber :=
  ⟨n, sphereTangent.coordChange ε (sphereTangent.indexAt n) n c⟩

theorem continuousOn_tangentVector (ε : ℤˣ) :
    ContinuousOn (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℂ =>
      tangentVector ε p.1 p.2) {p | poleDistance ε p.1 ≠ 0} :=
  (sphereTangent.localTriv ε).toOpenPartialHomeomorph.symm.continuousOn.mono
    fun _ hp => ⟨hp, mem_univ _⟩

variable {n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}

/-- The change of the frames. -/
theorem tangentVector_neg {ε : ℤˣ} (h : poleDistance ε n ≠ 0) (h' : poleDistance (-ε) n ≠ 0)
    (c : ℂ) : tangentVector (-ε) n (-sphereCoord (-ε) n ^ 2 * c) = tangentVector ε n c := by
  refine congrArg (TotalSpace.mk n) ?_
  have e := sphereTangent.coordChange_comp ε (-ε) (sphereTangent.indexAt n) n
    ⟨⟨h, h'⟩, sphereTangent.mem_baseSet_at n⟩ c
  rw [← e]
  refine congrArg _ ?_
  change _ = (if ε = -ε then (1 : ℂ) else -sphereCoord (-ε) n ^ 2) • c
  rw [if_neg (by rcases Int.units_eq_one_or ε with rfl | rfl <;> decide), smul_eq_mul]

/-- The values of the section: the vector with the coordinate `-1` in the frame of the north pole.
-/
def tangentSectionFun (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    TotalSpace ℂ sphereTangent.Fiber :=
  if 0 ≤ n.1 2 then tangentVector 1 n (-1) else tangentVector (-1) n (sphereCoord (-1) n ^ 2)

theorem tangentSectionFun_eq (h : poleDistance 1 n ≠ 0) :
    tangentSectionFun n = tangentVector 1 n (-1) := by
  unfold tangentSectionFun
  split_ifs with hn
  · rfl
  · have h' : poleDistance (-1) n ≠ 0 := by
      simp [poleDistance]
      linarith
    rw [← tangentVector_neg h h', neg_mul_neg, mul_one]

theorem tangentSectionFun_eq_neg (h : poleDistance (-1) n ≠ 0) :
    tangentSectionFun n = tangentVector (-1) n (sphereCoord (-1) n ^ 2) := by
  unfold tangentSectionFun
  split_ifs with hn
  · have h' : poleDistance 1 n ≠ 0 := by
      simp [poleDistance]
      linarith
    rw [← tangentVector_neg h' h, neg_mul_neg, mul_one]
  · rfl

/-- The section of the tangent planes whose only zero is the south pole. -/
def tangentSection : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    TotalSpace ℂ sphereTangent.Fiber) where
  toFun := tangentSectionFun
  continuous_toFun := continuous_iff_continuousAt.2 fun n => by
    have h1 (ε : ℤˣ) : IsOpen {n | poleDistance ε n ≠ 0} :=
      isOpen_ne_fun (continuous_poleDistance ε) continuous_const
    by_cases h : poleDistance 1 n = 0
    · have h' : poleDistance (-1) n ≠ 0 := by
        simp [poleDistance] at h ⊢
        linarith
      refine ContinuousOn.continuousAt ?_ ((h1 (-1)).mem_nhds h')
      exact ((continuousOn_tangentVector (-1)).comp (continuousOn_id.prodMk
        ((continuousOn_sphereCoord (-1)).pow 2)) fun _ h => h).congr
          fun _ => tangentSectionFun_eq_neg
    · refine ContinuousOn.continuousAt ?_ ((h1 1).mem_nhds h)
      exact ((continuousOn_tangentVector 1).comp (continuousOn_id.prodMk continuousOn_const)
        fun _ h => h).congr fun _ => tangentSectionFun_eq

/-- A vector with a coordinate other than zero is not zero. -/
theorem tangentVector_mem_nonzeroVectors {ε : ℤˣ} (h : poleDistance ε n ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    tangentVector ε n c ∈ nonzeroVectors ℂ sphereTangent.Fiber := by
  intro h0
  refine hc ?_
  have e := sphereTangent.coordChange_comp ε (sphereTangent.indexAt n) ε n
    ⟨⟨h, sphereTangent.mem_baseSet_at n⟩, h⟩ c
  rw [sphereTangent.coordChange_self ε n h] at e
  rw [← e, show sphereTangent.coordChange ε (sphereTangent.indexAt n) n c = 0 from h0, map_zero]

/-- The points of the sphere other than the south pole. -/
def offPole : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {n | horizontal n.1 = 0 → 0 < n.1 2}

theorem mapsTo_tangentSection :
    MapsTo tangentSection offPole (nonzeroVectors ℂ sphereTangent.Fiber) := by
  intro n hn
  have h : poleDistance 1 n ≠ 0 := fun h => by
    have h2 : n.1 2 = -1 := by
      simp [poleDistance] at h
      linarith
    have hs := sum_sq_sphere n
    rw [h2] at hs
    have h0 : n.1 0 = 0 := by nlinarith [sq_nonneg (n.1 0), sq_nonneg (n.1 1)]
    have h1 : n.1 1 = 0 := by nlinarith [sq_nonneg (n.1 0), sq_nonneg (n.1 1)]
    have := hn (Complex.ext h0 h1)
    linarith
  change tangentSectionFun n ∈ _
  rw [tangentSectionFun_eq h]
  exact tangentVector_mem_nonzeroVectors h (neg_ne_zero.2 one_ne_zero)

/-- The value of a relative class on the image of a chain. -/
theorem evalChain_push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X}
    {T : Set Y} (f : C(X, Y)) (hf : MapsTo f S T) {k : ℕ} {z : singularChain X k}
    (hz : singularChainBoundary X k z ∈ singularChainsIn X S (k - 1))
    (hz' : singularChainBoundary Y k (singularChainPush k f z) ∈ singularChainsIn Y T (k - 1))
    (w : relativeCohomology ℤ Y ℤ T k) :
    relativeCohomology.evalChain ℤ ℤ (singularChainPush k f z) hz' w =
      relativeCohomology.evalChain ℤ ℤ z hz (relativeCohomology.map ℤ ℤ k f hf w) := by
  obtain ⟨χ, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [relativeCohomology.map_mk, relativeCohomology.evalChain_mk, relativeCohomology.evalChain_mk,
    linearCombination_singularChainPush]
  rfl

/-- The triangle as a chain of itself. -/
def triangle : singularChain (stdSimplex ℝ (Fin 3)) 2 :=
  Finsupp.single (SingularSimplex.ofMap (ContinuousMap.id _)) 1

theorem singularChainPush_triangle {X : Type} [TopologicalSpace X]
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :
    singularChainPush 2 (SingularSimplex.toMap s) triangle = Finsupp.single s 1 := by
  rw [triangle, singularChainPush_single]
  refine congrArg (Finsupp.single · 1) (SingularSimplex.ext_toMap fun t => ?_)
  rfl

/-- The boundary of the triangle, as a set of points. -/
def triangleBoundary : Set (stdSimplex ℝ (Fin 3)) := {t | ∃ i, t.1 i = 0}

theorem singularChainBoundary_triangle_mem :
    singularChainBoundary _ 2 triangle ∈ singularChainsIn _ triangleBoundary (2 - 1) := by
  rw [triangle, singularChainBoundary_single_eq_sum_single]
  refine Submodule.sum_mem _ fun i _ => single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) _
  refine ⟨i, ?_⟩
  rw [toMap_δ, SingularSimplex.toMap_ofMap]
  exact stdSimplex_map_apply_eq_zero _ t i fun j => Fin.succAbove_ne i j

/-- The vertices of a small triangle round the origin. -/
def triangleVertex (i : Fin 3) (_ : Fin 1) : ℂ := ![1, Complex.I, -1 - Complex.I] i / 2

theorem affine_triangleVertex (t : stdSimplex ℝ (Fin 3)) :
    SingularSimplex.affine triangleVertex t 0 =
      (t.1 0 - t.1 2 + (t.1 1 - t.1 2) * Complex.I) / 2 := by
  have h : SingularSimplex.affine triangleVertex t = ∑ i, t.1 i • triangleVertex i := rfl
  rw [h, Fin.sum_univ_three]
  simp [triangleVertex]
  ring

/-- On the face round the south pole the coordinate is a positive multiple of an affine map. -/
theorem exists_sphereCoord_face (t : stdSimplex ℝ (Fin 3)) : ∃ ρ : ℝ, 0 < ρ ∧
    sphereCoord (-1) (SingularSimplex.toMap (face 0) t) =
      ρ * SingularSimplex.affine triangleVertex t 0 := by
  obtain ⟨r, hr, h⟩ := exists_toMap_face 0 t
  have ht : (t.1 0 + t.1 1 + t.1 2 : ℂ) = 1 := by
    exact_mod_cast (Fin.sum_univ_three t.1).symm.trans t.2.2
  have hr' : (1 + r : ℂ) ≠ 0 := by exact_mod_cast (add_pos one_pos hr).ne'
  refine ⟨2 * r / (1 + r), by positivity, ?_⟩
  rw [affine_triangleVertex, sphereCoord, poleDistance, h, Fin.sum_univ_three]
  simp [vertex]
  rw [show (1 : ℂ) + (r * t.1 2 + (r * t.1 1 + r * t.1 0)) = 1 + r by linear_combination r * ht]
  field_simp
  ring

theorem poleDistance_face (t : stdSimplex ℝ (Fin 3)) :
    poleDistance (-1) (SingularSimplex.toMap (face 0) t) ≠ 0 := by
  have h := face_zero_mem t
  simp [poleDistance]
  linarith

theorem isPositiveSimplexAtZero_triangleVertex :
    ModuliIntersectionData.IsPositiveSimplexAtZero (d := 1) triangleVertex := by
  refine ⟨fun j => ?_, ⟨fun _ => 1 / 3, fun _ => by norm_num, ?_, ?_⟩, ?_⟩
  · rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    intro _
    fin_cases j
    · simp [triangleVertex]
      norm_num
    · simp [triangleVertex]
      norm_num
    · have h : ‖(-1 - Complex.I : ℂ)‖ ^ 2 = 2 := by
        rw [← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply]
        norm_num
      simp [triangleVertex]
      nlinarith [norm_nonneg (-1 - Complex.I : ℂ)]
  · simp
  · funext k
    simp [triangleVertex, Fin.sum_univ_three]
    ring
  · rw [Matrix.det_fin_two]
    simp [triangleVertex]
    norm_num

/-- On the boundary of the triangle the affine map does not vanish. -/
theorem affine_triangleVertex_ne_zero {t : stdSimplex ℝ (Fin 3)} (ht : t ∈ triangleBoundary) :
    SingularSimplex.affine triangleVertex t 0 ≠ 0 := by
  intro h
  rw [affine_triangleVertex] at h
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  have h2 := (Fin.sum_univ_three t.1).symm.trans t.2.2
  simp at h0 h1
  obtain ⟨i, hi⟩ := ht
  fin_cases i <;> simp at hi <;> linarith

/-- The square of a function on the triangle, as a map to `ℂ^1`. -/
def squareMap {X : Type} [TopologicalSpace X] (q : C(X, ℂ)) : C(X, Fin 1 → ℂ) :=
  ⟨fun t _ => q t ^ 2, by fun_prop⟩

/-- **The square of the affine coordinate** of the triangle has the degree two. -/
theorem evalChain_squareMap_affine {q : C(stdSimplex ℝ (Fin 3), ℂ)}
    (hq : ∀ t, q t = SingularSimplex.affine triangleVertex t 0)
    (h : MapsTo (squareMap q) triangleBoundary ({0}ᶜ : Set (Fin 1 → ℂ))) :
    relativeCohomology.evalChain ℤ ℤ triangle singularChainBoundary_triangle_mem
      (relativeCohomology.map ℤ ℤ 2 (squareMap q) h
        (relativeCohomology.complexGenerator 1)) = 2 := by
  let A : C(stdSimplex ℝ (Fin 3), Fin 1 → ℂ) := SingularSimplex.affine triangleVertex
  have hA : MapsTo A triangleBoundary ({0}ᶜ : Set (Fin 1 → ℂ)) := fun t ht h0 =>
    affine_triangleVertex_ne_zero ht (congrFun h0 0)
  have hs := singularChainPush_triangle (SingularSimplex.ofMap A)
  rw [SingularSimplex.toMap_ofMap] at hs
  have hz : singularChainBoundary (Fin 1 → ℂ) 2 (singularChainPush 2 A triangle) ∈
      singularChainsIn (Fin 1 → ℂ) ({0}ᶜ : Set (Fin 1 → ℂ)) (2 - 1) := by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ A hA singularChainBoundary_triangle_mem
  have h1 := evalChain_push A hA singularChainBoundary_triangle_mem hz
    (relativeCohomology.complexGenerator 1)
  have h2 : relativeCohomology.map ℤ ℤ 2 (squareMap q) h (relativeCohomology.complexGenerator 1) =
      2 • relativeCohomology.map ℤ ℤ 2 A hA (relativeCohomology.complexGenerator 1) := by
    have hB := mapsTo_oneCoord.comp hA
    have e := relativeCohomology.map_map ℤ ℤ 2 (powMap 2) (oneCoord.comp A) (mapsTo_powMap 2) hB
      (complexClass ℤ) ((mapsTo_powMap 2).comp hB)
    rw [map_pow_complexClass, map_nsmul, ← relativeCohomology.map_map ℤ ℤ 2 oneCoord A
      mapsTo_oneCoord hA _ hB] at e
    rw [complexGenerator_one, e, relativeCohomology.map_map ℤ ℤ 2 oneCoord (squareMap q)
      mapsTo_oneCoord h _ (mapsTo_oneCoord.comp h)]
    exact LinearMap.congr_fun (relativeCohomology.map_congr ℤ ℤ 2 _ _ (ContinuousMap.ext fun t =>
      congrArg (· ^ 2) (hq t))) _
  rw [h2, map_nsmul, ← h1]
  have h3 : relativeCohomology.evalChain ℤ ℤ (singularChainPush 2 A triangle) hz
      (relativeCohomology.complexGenerator 1) = 1 := by
    generalize singularChainPush 2 A triangle = c at hs hz
    subst hs
    exact evalChain_complexGenerator_single (m := 0) isPositiveSimplexAtZero_triangleVertex
      (fun t => by rw [SingularSimplex.toMap_ofMap]) hz
  rw [h3]
  rfl

/-- The coordinate of the south pole on the face round it. -/
def faceCoord : C(stdSimplex ℝ (Fin 3), ℂ) where
  toFun t := sphereCoord (-1) (SingularSimplex.toMap (face 0) t)
  continuous_toFun := (continuousOn_sphereCoord (-1)).comp_continuous (ContinuousMap.continuous _)
    fun t => poleDistance_face t

/-- On the face round the south pole the square of the coordinate has the degree two. -/
theorem evalChain_squareMap_faceCoord
    (h : MapsTo (squareMap faceCoord) triangleBoundary ({0}ᶜ : Set (Fin 1 → ℂ))) :
    relativeCohomology.evalChain ℤ ℤ triangle singularChainBoundary_triangle_mem
      (relativeCohomology.map ℤ ℤ 2 (squareMap faceCoord) h
        (relativeCohomology.complexGenerator 1)) = 2 := by
  let q : C(stdSimplex ℝ (Fin 3), ℂ) :=
    ⟨fun t => SingularSimplex.affine triangleVertex t 0, by fun_prop⟩
  have hq : MapsTo (squareMap q) triangleBoundary ({0}ᶜ : Set (Fin 1 → ℂ)) := fun t ht h0 =>
    pow_ne_zero 2 (affine_triangleVertex_ne_zero ht) (congrFun h0 0)
  rw [← evalChain_squareMap_affine (q := q) (fun _ => rfl) hq]
  refine congrArg _ (LinearMap.congr_fun (relativeCohomology.map_eq_of_homotopy ℤ ℤ 2 h hq
    ⟨fun p _ => ((1 - (p.1 : ℝ) : ℝ) * faceCoord p.2 + (p.1 : ℝ) * q p.2) ^ 2, by fun_prop⟩
    (fun t => ?_) (fun t => ?_) fun s t ht h0 => ?_) _)
  · funext _
    simp [squareMap]
  · funext _
    simp [squareMap]
  · obtain ⟨ρ, hρ, h⟩ := exists_sphereCoord_face t
    have h1 : ((1 - (s : ℝ) : ℝ) : ℂ) * faceCoord t + (s : ℝ) * q t = 0 :=
      (pow_eq_zero_iff two_ne_zero).1 (congrFun h0 0)
    have h2 : 0 < (1 - (s : ℝ)) * ρ + s := by
      rcases s.2.1.eq_or_lt with h | h
      · rw [← h]
        simpa
      · linarith [mul_nonneg (sub_nonneg.2 s.2.2) hρ.le]
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 h2.ne') (affine_triangleVertex_ne_zero ht) ?_
    rw [← h1, show faceCoord t = _ from h,
      show q t = SingularSimplex.affine triangleVertex t 0 from rfl]
    push_cast
    ring

attribute [local instance] vectorBundle_real

/-- **The Chern number of the tangent planes of the sphere is two.** -/
theorem linearCombination_sphereTangent
    {y : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2}
    (hy : IsFundamentalCycle (sphereOrientation 2) y)
    {φ : singularCocyclesB ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 2}
    (hφ : IsChernClass ℂ sphereTangent.Fiber 1 (Submodule.Quotient.mk φ)) :
    Finsupp.linearCombination ℤ φ.1 y = 2 := by
  obtain ⟨k, hk, hφ⟩ | ⟨h, -⟩ := hφ
  swap
  · simp at h
  obtain rfl : k = 0 := by simpa using hk
  obtain ⟨-, u, hu, hc⟩ := hφ
  have hψ := (map_projection_eq_forget_iff ℂ sphereTangent.Fiber u _).1 ((hc _).2 rfl)
  let g := SingularSimplex.toMap (face 0)
  have hq {t : stdSimplex ℝ (Fin 3)} (ht : t ∈ triangleBoundary) : faceCoord t ≠ 0 := by
    obtain ⟨ρ, hρ, h⟩ := exists_sphereCoord_face t
    exact h.trans_ne (mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne')
      (affine_triangleVertex_ne_zero ht))
  have hg : MapsTo g triangleBoundary offPole := fun t ht h0 => (hq ht (by
    change sphereCoord (-1) (g t) = 0
    rw [sphereCoord, show (g t).1 0 = 0 from congrArg Complex.re h0,
      show (g t).1 1 = 0 from congrArg Complex.im h0]
    simp)).elim
  -- near the south pole the cycle is one face of a tetrahedron
  have hn : singularChainBoundary _ 2 (singularChainPush 2 g triangle) ∈
      singularChainsIn _ offPole (2 - 1) := by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ _ hg singularChainBoundary_triangle_mem
  obtain ⟨w, hw⟩ := isFundamentalCycle_face.exists_boundary_eq_sub hy
  have h : HomologousRel offPole (singularChainPush 2 g triangle) y := by
    refine ⟨w, ∑ j : Fin 3, Finsupp.single (face j.succ) ((-1) ^ (j.succ : ℕ)),
      Submodule.sum_mem _ fun j _ => single_mem_singularChainsIn_of_forall_mem _
        (face_succ_mem j) _, ?_⟩
    rw [hw, singularChainPush_triangle, sub_add_eq_sub_sub]
  rw [linearCombination_eq_evalChain_section ℂ sphereTangent.Fiber u tangentSection (fun b => ?_)
    mapsTo_tangentSection hψ hn hy.boundary_eq_zero h,
    evalChain_push g hg singularChainBoundary_triangle_mem hn]
  · have hf : MapsTo (squareMap faceCoord) triangleBoundary ({0}ᶜ : Set (Fin 1 → ℂ)) :=
      fun t ht h0 => pow_ne_zero 2 (hq ht) (congrFun h0 0)
    rw [relativeCohomology.map_map ℤ ℤ 2 tangentSection g mapsTo_tangentSection hg u
      (mapsTo_tangentSection.comp hg), ← evalChain_squareMap_faceCoord hf]
    refine congrArg _ (IsThomClass.map_eq (m := 0) (finrank_self ℂ) ((hu u).2 rfl) (g := g)
      g.continuous (t := fun _ t => (tangentVector (-1) (g t) 1).2) (fun _ => ?_) (fun t => ?_)
      (squareMap faceCoord) hf _ (fun t => ?_) _)
    · exact (continuousOn_tangentVector (-1)).comp_continuous (g.continuous.prodMk continuous_const)
        poleDistance_face
    · exact .of_subsingleton (ι := Fin 1) 0
        (tangentVector_mem_nonzeroVectors (poleDistance_face t) one_ne_zero)
    · refine (tangentSectionFun_eq_neg (poleDistance_face t)).trans
        (congrArg (TotalSpace.mk (g t)) ?_)
      rw [Fin.sum_univ_one]
      exact (congrArg _ (mul_one _).symm).trans (map_smul (sphereTangent.coordChange (-1) _ (g t))
        (sphereCoord (-1) (g t) ^ 2) (1 : ℂ))
  · change (tangentSectionFun b).proj = b
    unfold tangentSectionFun
    split_ifs <;> rfl

end RefinedNotions
