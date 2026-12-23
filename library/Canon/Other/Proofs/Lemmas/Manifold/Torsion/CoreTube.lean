import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.ClassTransport
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.InteriorNonzero
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Neg
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.StraightPush
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.ChartSign
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.AxisPair

/-!
# A loop about the core of a tube and its filling

In a tube chart of an oriented three-manifold the triangle about the core has a filling, the
difference of the cones from two points of the core on either side of a point, whose class at that
point is the orientation class, with the sign of the direction from the first point to the second.

## Main definitions

* `Canon.coreTriangle`, `Canon.coreTriangleLoop`

## Main results

* `Canon.exists_isHalvesFilling_coreTriangleLoop`
-/

noncomputable section

open Set Module
open scoped Manifold Topology

namespace Canon

/-- The cube roots of unity in the plane at height `y`, a triangle about the axis. -/
def coreTriangle (y : ℝ) : Fin 3 → ℝ × ℂ :=
  ![(y, 1), (y, ⟨-1 / 2, √3 / 2⟩), (y, ⟨-1 / 2, -(√3 / 2)⟩)]

theorem coreTriangle_fst (y : ℝ) (i : Fin 3) : (coreTriangle y i).1 = y := by
  fin_cases i <;> rfl

/-- A combination of the corners of the triangle with a point of the axis is on the axis only when
it weighs the corners equally. -/
theorem coreTriangle_combination {y : ℝ} {w : Fin 3 → ℝ}
    (h : ∑ i, w i • (coreTriangle y i).2 = 0) : w 0 = w 1 ∧ w 1 = w 2 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [Fin.sum_univ_three, coreTriangle] at hre him
  have h3 : √3 * (w 1 - w 2) = 0 := by linarith
  have h12 := (mul_eq_zero.1 h3).resolve_left (by positivity)
  constructor <;> linarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : ManifoldOrientation (𝓡 3) M} (Φ : C(ℝ × ℂ, M))

/-- The straight simplex in a tube, as a chain. -/
def tubePiece {m : ℕ} (v : Fin (m + 1) → ℝ × ℂ) : singularChains M m :=
  SingularSimplex.toChain (Φ.comp (straightSimplex v))

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] in
theorem singularBoundary_tubePiece {m : ℕ} (v : Fin (m + 2) → ℝ × ℂ) :
    singularBoundary M m (tubePiece Φ v) =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • tubePiece Φ (v ∘ i.succAbove) := by
  rw [tubePiece, singularBoundary_toChain]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  exact ContinuousMap.ext fun t ↦ congrArg Φ (straightSimplex_comp v i.succAbove t).symm

/-- The loop of the three sides of the triangle, in a tube. -/
def coreTriangleLoop (y : ℝ) : singularChains M 1 :=
  tubePiece Φ ![coreTriangle y 1, coreTriangle y 2] -
    tubePiece Φ ![coreTriangle y 0, coreTriangle y 2] +
      tubePiece Φ ![coreTriangle y 0, coreTriangle y 1]

variable {Φ} {I : Set ℝ}

/-- The derivative data of a positive tube chart at a point. -/
def IsPositiveTubeAt (o : ManifoldOrientation (𝓡 3) M) (Φ : C(ℝ × ℂ, M)) (x : ℝ) : Prop :=
  ∃ L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
    HasFDerivAt (extChartAt (𝓡 3) (Φ (x, 0)) ∘ Φ ∘ PropertyR.lineTimesPlane)
      (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (PropertyR.lineTimesPlane.symm (x, 0)) ∧
    IsPositiveFrame (o.orient (Φ (x, 0))) fun k ↦
      L (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) 1)

variable (hI : Convex ℝ I) (hinj : InjOn Φ (I ×ˢ univ))
include hI hinj

/-- The class at an inner point of the tetrahedron on the triangle and a point of the axis is the
orientation class with the sign of the side of that point. -/
theorem hasLocalOrientationClass_coreTetrahedron {x y b : ℝ} (hy : y ∈ I) (hb : b ∈ I)
    (hx : 0 < (b - x) * (x - y)) (hpos : IsPositiveTubeAt o Φ x) :
    (y < b → HasLocalOrientationClass o (Φ (x, 0))
      (tubePiece Φ ![coreTriangle y 0, coreTriangle y 1, coreTriangle y 2, (b, 0)])) ∧
    (b < y → HasLocalOrientationClass (-o) (Φ (x, 0))
      (tubePiece Φ ![coreTriangle y 0, coreTriangle y 1, coreTriangle y 2, (b, 0)])) := by
  obtain ⟨L, hd, hframe⟩ := hpos
  let e := PropertyR.lineTimesPlane
  let v : Fin 4 → ℝ × ℂ := ![coreTriangle y 0, coreTriangle y 1, coreTriangle y 2, (b, 0)]
  let v' : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun k ↦ e.symm (v k)
  let F : C(EuclideanSpace ℝ (Fin 3), M) := Φ.comp (e : C(EuclideanSpace ℝ (Fin 3), ℝ × ℂ))
  have he : ∀ t, e (straightSimplex v' t) = straightSimplex v t := fun t ↦ by
    simp [straightSimplex_apply, map_sum, v']
  have hchain : tubePiece Φ v = SingularSimplex.toChain (F.comp (straightSimplex v')) :=
    congrArg SingularSimplex.toChain (ContinuousMap.ext fun t ↦ congrArg Φ (he t).symm)
  have hby : b - y ≠ 0 := fun h ↦ by
    rw [sub_eq_zero] at h
    subst h
    nlinarith [sq_nonneg (x - b)]
  set l := (x - y) / (b - y) with hl
  have hl0 : 0 < l ∧ l < 1 := by
    rcases hby.lt_or_gt with h | h
    · have : x - y < 0 := by nlinarith
      exact ⟨div_pos_of_neg_of_neg this h, (div_lt_one_of_neg h).2 (by nlinarith)⟩
    · have : 0 < x - y := by nlinarith
      exact ⟨div_pos this h, (div_lt_one h).2 (by nlinarith)⟩
  let t₀ : stdSimplex ℝ (Fin 4) := ⟨![(1 - l) / 3, (1 - l) / 3, (1 - l) / 3, l],
    fun k ↦ by fin_cases k <;> simp <;> linarith [hl0.1, hl0.2],
    by simp [Fin.sum_univ_four]; ring⟩
  have ht₀ : ∀ k, 0 < t₀ k := by
    have h : ∀ k, (0 : ℝ) < ![(1 - l) / 3, (1 - l) / 3, (1 - l) / 3, l] k := fun k ↦ by
      fin_cases k <;> simp <;> linarith [hl0.1, hl0.2]
    exact h
  have hp : straightSimplex v t₀ = (x, 0) := by
    rw [straightSimplex_apply, Fin.sum_univ_four]
    show ((1 - l) / 3) • v 0 + ((1 - l) / 3) • v 1 + ((1 - l) / 3) • v 2 + l • v 3 = (x, 0)
    have hlx : l * (b - y) = x - y := div_mul_cancel₀ _ hby
    refine Prod.ext ?_ ?_
    · simp [v, coreTriangle]
      linear_combination hlx
    · simp [v, coreTriangle, Complex.ext_iff]
      ring
  have hp' : straightSimplex v' t₀ = e.symm (x, 0) := by
    rw [← e.symm_apply_apply (straightSimplex v' t₀), he, hp]
  have hV : ∀ k, v k ∈ I ×ˢ (univ : Set ℂ) := fun k ↦ by
    fin_cases k <;> simp [v, coreTriangle, hy, hb]
  have huniq : ∀ z ∈ convexHull ℝ (range v'), F z = Φ (x, 0) → z = e.symm (x, 0) := by
    intro z hz hzq
    have hez : e z ∈ I ×ˢ (univ : Set ℂ) := by
      have : convexHull ℝ (range v') ⊆ e ⁻¹' (I ×ˢ univ) := convexHull_min
        (range_subset_iff.2 fun k ↦ by simpa [v'] using hV k)
        ((hI.prod convex_univ).linear_preimage e.toLinearEquiv.toLinearMap)
      exact this hz
    have hx' : (x, (0 : ℂ)) ∈ I ×ˢ (univ : Set ℂ) :=
      hp ▸ straightSimplex_mem (hI.prod convex_univ) hV t₀
    rw [← hinj hez hx' hzq, e.symm_apply_apply]
  obtain ⟨β, ε, -, hsign⟩ := exists_basis_isPositiveFrame (o.orient (Φ (x, 0)))
    finrank_euclideanSpace_fin
  let std := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hfr := (hsign fun k ↦ L (EuclideanSpace.single k 1)).1.1 hframe
  have hdet : β.det (fun k ↦ L (simplexEdges v' k)) =
      (3 * √3 / 2 * (b - y)) * β.det fun k ↦ L (EuclideanSpace.single k 1) := by
    have h := β.det_comp (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    have h1 := h (simplexEdges v')
    have h2 := h fun k ↦ EuclideanSpace.single k (1 : ℝ)
    have hedge : β.det (simplexEdges v') = std.det (simplexEdges v') * β.det std := by
      conv_lhs => rw [β.det.eq_smul_basis_det std]
      simp [mul_comm]
    have hstd : (fun k ↦ EuclideanSpace.single k (1 : ℝ)) = ⇑std := funext fun k ↦ by simp [std]
    have hval : std.det (simplexEdges v') = 3 * √3 / 2 * (b - y) := by
      rw [Basis.det_apply, Matrix.det_fin_three]
      simp [std, Basis.toMatrix_apply, simplexEdges, v', v, coreTriangle, e,
        PropertyR.lineTimesPlane]
      ring
    calc β.det (fun k ↦ L (simplexEdges v' k))
        = LinearMap.det (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) *
          β.det (simplexEdges v') := h1
      _ = (3 * √3 / 2 * (b - y)) * β.det fun k ↦ L (EuclideanSpace.single k 1) := by
        rw [hedge, hval, ← hstd, show β.det (fun k ↦ L (EuclideanSpace.single k 1)) = _ from h2]
        ring
  have hc : (0 : ℝ) < 3 * √3 / 2 := by positivity
  constructor <;> intro hlt <;> rw [show tubePiece Φ ![coreTriangle y 0, coreTriangle y 1,
    coreTriangle y 2, (b, 0)] = _ from hchain]
  · refine hasLocalOrientationClass_comp_straightSimplex ht₀ hp' (by simp [F, e]) huniq hd
      ((hsign fun k ↦ L (simplexEdges v' k)).1.2 ?_)
    rw [hdet]
    nlinarith [mul_pos hc (mul_pos (sub_pos.2 hlt) hfr)]
  · refine hasLocalOrientationClass_comp_straightSimplex ht₀ hp' (by simp [F, e]) huniq hd
      ((hsign fun k ↦ L (simplexEdges v' k)).2.2 ?_)
    rw [hdet]
    nlinarith [mul_pos hc (mul_pos (sub_pos.2 hlt) hfr)]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] in
/-- The three tetrahedra on the sides of the triangle and two points of the axis are, modulo the
chains missing a point, the one tetrahedron on the triangle and the second point. -/
theorem isNullAway_coreFilling_sub {x y a b : ℝ} (hy : y ∈ I) (ha : a ∈ I) (hxI : x ∈ I)
    (hax : a ≠ x) (hy_def : y = (a + x) / 2) :
    IsNullAway {Φ (x, 0)}
      (tubePiece Φ ![coreTriangle y 1, coreTriangle y 2, (a, 0), (b, 0)] -
          tubePiece Φ ![coreTriangle y 0, coreTriangle y 2, (a, 0), (b, 0)] +
          tubePiece Φ ![coreTriangle y 0, coreTriangle y 1, (a, 0), (b, 0)] -
        tubePiece Φ ![coreTriangle y 0, coreTriangle y 1, coreTriangle y 2, (b, 0)]) := by
  set p := coreTriangle y with hp
  have hfst : ∀ i, (p i).1 = y := fun i ↦ coreTriangle_fst y i
  refine ⟨tubePiece Φ ![p 0, p 1, p 2, (a, 0), (b, 0)], ?_⟩
  have hmem : tubePiece Φ ![p 0, p 1, p 2, (a, 0)] ∈
      chainsWithin ({Φ (x, 0)}ᶜ : Set M) 3 := toChain_mem_chainsOf (by
    rintro _ ⟨t, rfl⟩ h
    have hz := hinj (straightSimplex_mem (hI.prod convex_univ) (fun l ↦ by
      fin_cases l <;> simp [hfst, hy, ha]) t) ⟨hxI, trivial⟩ h
    have h1 := congrArg Prod.fst hz
    simp [straightSimplex_apply, Fin.sum_univ_four, hfst] at h1
    have hs : t 0 + t 1 + t 2 + t 3 = 1 :=
      (Fin.sum_univ_four _).symm.trans (stdSimplex.sum_eq_one t)
    have h3 : 0 ≤ t 3 := t.2.1 3
    have : (a - x) * (1 + t 3) = 0 := by
      linear_combination 2 * h1 - 2 * y * hs - 2 * (1 - t 3) * hy_def
    exact hax (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (by linarith))))
  rw [singularBoundary_tubePiece, Fin.sum_univ_five,
    show ![p 0, p 1, p 2, ((a, 0) : ℝ × ℂ), (b, 0)] ∘ (0 : Fin 5).succAbove =
      ![p 1, p 2, (a, 0), (b, 0)] from funext fun l => by fin_cases l <;> rfl,
    show ![p 0, p 1, p 2, ((a, 0) : ℝ × ℂ), (b, 0)] ∘ (1 : Fin 5).succAbove =
      ![p 0, p 2, (a, 0), (b, 0)] from funext fun l => by fin_cases l <;> rfl,
    show ![p 0, p 1, p 2, ((a, 0) : ℝ × ℂ), (b, 0)] ∘ (2 : Fin 5).succAbove =
      ![p 0, p 1, (a, 0), (b, 0)] from funext fun l => by fin_cases l <;> rfl,
    show ![p 0, p 1, p 2, ((a, 0) : ℝ × ℂ), (b, 0)] ∘ (3 : Fin 5).succAbove =
      ![p 0, p 1, p 2, (b, 0)] from funext fun l => by fin_cases l <;> rfl,
    show ![p 0, p 1, p 2, ((a, 0) : ℝ × ℂ), (b, 0)] ∘ (4 : Fin 5).succAbove =
      ![p 0, p 1, p 2, (a, 0)] from funext fun l => by fin_cases l <;> rfl]
  convert neg_mem hmem using 1
  simp [show (-1 : ℤ) ^ 3 = -1 from rfl, show (-1 : ℤ) ^ 4 = 1 from rfl]
  abel

/-- The triangle below a point of the axis has a filling by halves with the class of the
orientation at the point, signed by the direction from the first half to the second. -/
theorem exists_isHalvesFilling_coreTriangleLoop {x a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hab : (a - x) * (b - x) < 0) (hpos : IsPositiveTubeAt o Φ x) :
    ∃ J, coreTriangleLoop Φ ((a + x) / 2) ∈ chainsWithin (Φ '' slabOffAxis I) 1 ∧
      singularBoundary M 0 (coreTriangleLoop Φ ((a + x) / 2)) = 0 ∧
      IsHalvesFilling (Φ '' (I ×ˢ univ)) (Φ '' slabOffHalf I x (b - x))
        (Φ '' slabOffHalf I x (a - x)) (coreTriangleLoop Φ ((a + x) / 2)) J ∧
      (a < b → HasLocalOrientationClass o (Φ (x, 0)) J) ∧
      (b < a → HasLocalOrientationClass (-o) (Φ (x, 0)) J) := by
  set y := (a + x) / 2 with hy_def
  have hxI : x ∈ I := by
    rcases lt_or_gt_of_ne (show a ≠ b from fun h ↦ by subst h; nlinarith) with h | h
    · exact hI.ordConnected.out ha hb ⟨by nlinarith, by nlinarith⟩
    · exact hI.ordConnected.out hb ha ⟨by nlinarith, by nlinarith⟩
  have hy : y ∈ I := by
    have := hI ha hxI (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    convert this using 1
    rw [hy_def]
    ring
  let p := coreTriangle y
  let J := tubePiece Φ ![p 1, p 2, (a, 0), (b, 0)] - tubePiece Φ ![p 0, p 2, (a, 0), (b, 0)] +
    tubePiece Φ ![p 0, p 1, (a, 0), (b, 0)]
  let cone : ℝ → singularChains M 2 := fun c ↦ tubePiece Φ ![p 1, p 2, (c, 0)] -
    tubePiece Φ ![p 0, p 2, (c, 0)] + tubePiece Φ ![p 0, p 1, (c, 0)]
  have hb1 : ∀ u v : ℝ × ℂ, singularBoundary M 0 (tubePiece Φ ![u, v]) =
      tubePiece Φ ![v] - tubePiece Φ ![u] := fun u v ↦ by
    rw [singularBoundary_tubePiece, Fin.sum_univ_two,
      show ![u, v] ∘ (0 : Fin 2).succAbove = ![v] from funext fun l => by fin_cases l; rfl,
      show ![u, v] ∘ (1 : Fin 2).succAbove = ![u] from funext fun l => by fin_cases l; rfl]
    simp [sub_eq_add_neg]
  have hb2 : ∀ u v w : ℝ × ℂ, singularBoundary M 1 (tubePiece Φ ![u, v, w]) =
      tubePiece Φ ![v, w] - tubePiece Φ ![u, w] + tubePiece Φ ![u, v] := fun u v w ↦ by
    rw [singularBoundary_tubePiece, Fin.sum_univ_three,
      show ![u, v, w] ∘ (0 : Fin 3).succAbove = ![v, w] from funext fun l => by fin_cases l <;> rfl,
      show ![u, v, w] ∘ (1 : Fin 3).succAbove = ![u, w] from funext fun l => by fin_cases l <;> rfl,
      show ![u, v, w] ∘ (2 : Fin 3).succAbove = ![u, v] from funext fun l => by fin_cases l <;> rfl]
    simp [sub_eq_add_neg]
  have hb3 : ∀ u v w z : ℝ × ℂ, singularBoundary M 2 (tubePiece Φ ![u, v, w, z]) =
      tubePiece Φ ![v, w, z] - tubePiece Φ ![u, w, z] + tubePiece Φ ![u, v, z] -
        tubePiece Φ ![u, v, w] := fun u v w z ↦ by
    rw [singularBoundary_tubePiece, Fin.sum_univ_four,
      show ![u, v, w, z] ∘ (0 : Fin 4).succAbove = ![v, w, z] from
        funext fun l => by fin_cases l <;> rfl,
      show ![u, v, w, z] ∘ (1 : Fin 4).succAbove = ![u, w, z] from
        funext fun l => by fin_cases l <;> rfl,
      show ![u, v, w, z] ∘ (2 : Fin 4).succAbove = ![u, v, z] from
        funext fun l => by fin_cases l <;> rfl,
      show ![u, v, w, z] ∘ (3 : Fin 4).succAbove = ![u, v, w] from
        funext fun l => by fin_cases l <;> rfl]
    simp [sub_eq_add_neg, show (-1 : ℤ) ^ 3 = -1 from rfl]
  have hside : ∀ i j : Fin 3, i ≠ j →
      tubePiece Φ ![p i, p j] ∈ chainsWithin (Φ '' slabOffAxis I) 1 := fun i j hij ↦
    toChain_mem_chainsOf (by
      rintro _ ⟨t, rfl⟩
      refine ⟨straightSimplex ![p i, p j] t, ⟨?_, fun h0 ↦ ?_⟩, rfl⟩
      · simp [straightSimplex_apply, Fin.sum_univ_two, p, coreTriangle_fst, ← add_mul,
          show t 0 + t 1 = 1 from (Fin.sum_univ_two _).symm.trans (stdSimplex.sum_eq_one t), hy]
      · have h' := coreTriangle_combination (y := y)
          (w := fun l ↦ (if l = i then t 0 else 0) + if l = j then t 1 else 0) (by
            simpa [straightSimplex_apply, Fin.sum_univ_two, add_smul, Finset.sum_add_distrib, p,
              ite_smul] using h0)
        have hs : t 0 + t 1 = 1 := (Fin.sum_univ_two _).symm.trans (stdSimplex.sum_eq_one t)
        fin_cases i <;> fin_cases j <;> simp_all <;> linarith [h'.1, h'.2])
  have hcone : ∀ c ∈ I, c ≠ y → ∀ δ : ℝ, 0 < δ * (c - x) →
      cone c ∈ chainsWithin (Φ '' slabOffHalf I x δ) 2 := fun c hc hcy δ hδ ↦ by
    have key : ∀ i j : Fin 3, i ≠ j →
        tubePiece Φ ![p i, p j, (c, 0)] ∈ chainsWithin (Φ '' slabOffHalf I x δ) 2 := fun i j hij ↦
      toChain_mem_chainsOf (by
        rintro _ ⟨t, rfl⟩
        refine ⟨straightSimplex ![p i, p j, (c, 0)] t, ⟨straightSimplex_mem
          (hI.prod convex_univ) (fun l ↦ by
            fin_cases l <;> simp [p, coreTriangle_fst, hy, hc]) t, ?_⟩, rfl⟩
        by_cases h0 : (straightSimplex ![p i, p j, (c, 0)] t).2 = 0
        · right
          have h' := coreTriangle_combination (y := y)
            (w := fun l ↦ (if l = i then t 0 else 0) + if l = j then t 1 else 0) (by
              simpa [straightSimplex_apply, Fin.sum_univ_three, add_smul, Finset.sum_add_distrib,
                p, ite_smul] using h0)
          have hs : t 0 + t 1 + t 2 = 1 :=
            (Fin.sum_univ_three _).symm.trans (stdSimplex.sum_eq_one t)
          have h01 : t 0 = 0 ∧ t 1 = 0 := by
            fin_cases i <;> fin_cases j <;> simp_all
          show 0 < δ * ((straightSimplex ![p i, p j, (c, 0)] t).1 - x)
          simp [straightSimplex_apply, Fin.sum_univ_three, h01.1, h01.2,
            show t 2 = 1 by linarith, hδ]
        · exact Or.inl h0)
    exact add_mem (sub_mem (key 1 2 (by decide)) (key 0 2 (by decide))) (key 0 1 (by decide))
  have hne : a ≠ x ∧ b ≠ x :=
    ⟨fun h ↦ by simp [h] at hab, fun h ↦ by simp [h] at hab⟩
  have hay : a ≠ y := fun h ↦ hne.1 (by rw [hy_def] at h; linarith)
  have hby : b ≠ y := fun h ↦ by
    have : a - x = 2 * (b - x) := by rw [h, hy_def]; ring
    rw [this] at hab
    nlinarith [sq_nonneg (b - x)]
  refine ⟨J, add_mem (sub_mem (hside 1 2 (by decide)) (hside 0 2 (by decide)))
    (hside 0 1 (by decide)), ?_,
    ⟨?_, cone b, hcone b hb hby _ (mul_self_pos.2 (sub_ne_zero.2 hne.2)),
      cone a, hcone a ha hay _ (mul_self_pos.2 (sub_ne_zero.2 hne.1)), ?_, ?_, ?_⟩, ?_⟩
  · simp only [coreTriangleLoop, map_add, map_sub, hb1]
    abel
  · have key : ∀ i j : Fin 3,
        tubePiece Φ ![p i, p j, (a, 0), (b, 0)] ∈ chainsWithin (Φ '' (I ×ˢ univ)) 3 := fun i j ↦
      toChain_mem_chainsOf (by
        rintro _ ⟨t, rfl⟩
        exact mem_image_of_mem Φ (straightSimplex_mem (hI.prod convex_univ) (fun l ↦ by
          fin_cases l <;> simp [p, coreTriangle_fst, hy, ha, hb]) t))
    exact add_mem (sub_mem (key _ _) (key _ _)) (key _ _)
  · simp only [cone, coreTriangleLoop, map_add, map_sub, hb2, p]
    abel
  · simp only [cone, coreTriangleLoop, map_add, map_sub, hb2, p]
    abel
  · simp only [J, cone, map_add, map_sub, hb3, p]
    abel
  · have hx' : 0 < (b - x) * (x - y) := by rw [hy_def]; nlinarith
    obtain ⟨hpos', hneg'⟩ := hasLocalOrientationClass_coreTetrahedron hI hinj hy hb hx' hpos
    have hnull : IsNullAway {Φ (x, 0)} (J - tubePiece Φ ![p 0, p 1, p 2, (b, 0)]) :=
      isNullAway_coreFilling_sub hI hinj hy ha hxI hne.1 hy_def
    exact ⟨fun h ↦ (hpos' (by rw [hy_def]; nlinarith)).congr hnull,
      fun h ↦ (hneg' (by rw [hy_def]; nlinarith)).congr hnull⟩

end Canon

end
