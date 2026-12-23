/-
An edge of the 3-sphere that crosses a triangle.
-/
import Canon.Lemmas.Published5.ChainIntersection.InteriorMeeting
import Canon.Lemmas.Published5.ChainIntersection.RadialSimplex

/-!
# An edge that crosses a triangle

The radial edge from `(1, 1, 1, -s)` to `(1, 1, 1, s)` and the radial triangle on the first three
unit vectors of `ℝ⁴` meet in one point, inside both, where the frame has the sign of `s`.

## Main definitions

* `Published5.ChainIntersection.crossEdge`, `Published5.ChainIntersection.crossTriangle`: the edge
  and the triangle.

## Main results

* `Published5.ChainIntersection.crossEdge_eq_crossTriangle_iff`: they meet in their centres.
* `Published5.ChainIntersection.exists_crossingDet_eq`: the sign of the frame.
* `Published5.ChainIntersection.exists_detour`: the edge is homologous to a chain that misses the
  triangle.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Metric RadialStraightening
open scoped Manifold

noncomputable section

namespace Published5.ChainIntersection

/-- The points over the edge from `(1, 1, 1, -s)` to `(1, 1, 1, s)`. -/
theorem sum_edge (s : ℝ) (x : stdSimplex ℝ (Fin 2)) :
    ∑ i, x.1 i • (![!₂[1, 1, 1, -s], !₂[1, 1, 1, s]] : Fin 2 → EuclideanSpace ℝ (Fin 4)) i =
      !₂[1, 1, 1, (x.1 1 - x.1 0) * s] := by
  have h := x.2.2
  rw [Fin.sum_univ_two] at h ⊢
  ext j
  fin_cases j <;> simp <;> linarith

/-- The points over the triangle on the first three unit vectors. -/
theorem sum_triangle (y : stdSimplex ℝ (Fin 3)) :
    ∑ i, y.1 i • (![!₂[1, 0, 0, 0], !₂[0, 1, 0, 0], !₂[0, 0, 1, 0]] :
      Fin 3 → EuclideanSpace ℝ (Fin 4)) i = !₂[y.1 0, y.1 1, y.1 2, 0] := by
  rw [Fin.sum_univ_three]
  ext j
  fin_cases j <;> simp

/-- The radial edge from `(1, 1, 1, -s)` to `(1, 1, 1, s)`. -/
def crossEdge (s : ℝ) :
    (TopCat.toSSet.obj (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) _⦋1⦌ :=
  radialSimplex ![!₂[1, 1, 1, -s], !₂[1, 1, 1, s]] fun x h => by
    rw [sum_edge] at h
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h

/-- The radial triangle on the first three unit vectors. -/
def crossTriangle :
    (TopCat.toSSet.obj (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) _⦋2⦌ :=
  radialSimplex ![!₂[1, 0, 0, 0], !₂[0, 1, 0, 0], !₂[0, 0, 1, 0]] fun y h => by
    rw [sum_triangle] at h
    have hy := y.2.2
    rw [Fin.sum_univ_three] at hy
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
    simp at h0 h1 h2
    linarith

/-- The points of the edge. -/
theorem crossEdge_apply (s : ℝ) (x : stdSimplex ℝ (Fin 2)) :
    (TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (op ⦋1⦌)
      (crossEdge s) x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        radial !₂[1, 1, 1, (x.1 1 - x.1 0) * s] :=
  (radialSimplex_apply _ _ x).trans (congrArg radial (sum_edge s x))

/-- The points of the triangle. -/
theorem crossTriangle_apply (y : stdSimplex ℝ (Fin 3)) :
    (TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (op ⦋2⦌)
      crossTriangle y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        radial !₂[y.1 0, y.1 1, y.1 2, 0] :=
  (radialSimplex_apply _ _ y).trans (congrArg radial (sum_triangle y))

/-- The directions of the points of the edge and of the triangle. -/
theorem sameRay_cross (s : ℝ) :
    (∀ x, SameRay ℝ (TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (op ⦋1⦌) (crossEdge s) x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1
        !₂[1, 1, 1, (x.1 1 - x.1 0) * s]) ∧
    ∀ y, SameRay ℝ (TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (op ⦋2⦌) crossTriangle y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1
        !₂[y.1 0, y.1 1, y.1 2, 0] := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [crossEdge_apply]
    exact SameRay.sameRay_nonneg_smul_left _ (by positivity)
  · rw [crossTriangle_apply]
    exact SameRay.sameRay_nonneg_smul_left _ (by positivity)

/-- The directions determine the edge and the triangle. -/
theorem eq_cross {s : ℝ}
    {σ : (TopCat.toSSet.obj (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) _⦋1⦌}
    {τ : (TopCat.toSSet.obj (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) _⦋2⦌}
    (hσ : ∀ x, SameRay ℝ (TopCat.toSSetObjEquiv
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (op ⦋1⦌) σ x :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1 !₂[1, 1, 1, (x.1 1 - x.1 0) * s])
    (hτ : ∀ y, SameRay ℝ (TopCat.toSSetObjEquiv
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (op ⦋2⦌) τ y :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1 !₂[y.1 0, y.1 1, y.1 2, 0]) :
    σ = crossEdge s ∧ τ = crossTriangle := by
  refine ⟨eq_of_sameRay (fun x h => ?_) hσ (sameRay_cross s).1,
    eq_of_sameRay (fun y h => ?_) hτ (sameRay_cross s).2⟩
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  · have hy := y.2.2
    rw [Fin.sum_univ_three] at hy
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
    simp at h0 h1 h2
    linarith

/-- **The edge and the triangle meet in their centres.** -/
theorem crossEdge_eq_crossTriangle_iff {s : ℝ} (hs : s ≠ 0) (x : stdSimplex ℝ (Fin 2))
    (y : stdSimplex ℝ (Fin 3)) :
    TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (op ⦋1⦌)
        (crossEdge s) x =
      TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (op ⦋2⦌)
        crossTriangle y ↔ x = stdSimplex.barycenter ∧ y = stdSimplex.barycenter := by
  have hx := x.2.2
  have hy := y.2.2
  rw [Fin.sum_univ_two] at hx
  rw [Fin.sum_univ_three] at hy
  rw [← Subtype.coe_inj, crossEdge_apply, crossTriangle_apply]
  constructor
  · intro h
    obtain ⟨κ, hκ, he⟩ := exists_pos_smul_eq (fun h => by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h) h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) he
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) he
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) he
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) he
    simp [hs] at h0 h1 h2 h3
    have hκ3 : κ = 3 := by linear_combination -κ * hy - h0 - h1 - h2
    subst hκ3
    exact ⟨Subtype.ext (funext fun i => by fin_cases i <;> simp <;> linarith),
      Subtype.ext (funext fun i => by fin_cases i <;> simp <;> linarith)⟩
  · rintro ⟨rfl, rfl⟩
    have h : (!₂[(stdSimplex.barycenter : stdSimplex ℝ (Fin 3)).1 0,
        (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)).1 1,
        (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)).1 2, 0] : EuclideanSpace ℝ (Fin 4)) =
        (3 : ℝ)⁻¹ • !₂[1, 1, 1, 0] := by
      ext j
      fin_cases j <;> simp
    rw [h, radial, radial, norm_smul, smul_smul]
    simp

/-- The only common point of the edge and the triangle. -/
theorem setOf_crossEdge_eq {s : ℝ} (hs : s ≠ 0) :
    ({z | TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (op ⦋1⦌)
        (crossEdge s) z.1 =
      TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (op ⦋2⦌)
        crossTriangle z.2} : Set (stdSimplex ℝ (Fin 2) × stdSimplex ℝ (Fin 3))) =
          {(stdSimplex.barycenter, stdSimplex.barycenter)} :=
  Set.ext fun z => (crossEdge_eq_crossTriangle_iff hs z.1 z.2).trans
    (by rw [Set.mem_singleton_iff, Prod.ext_iff])

/-- **The frame at the centres** has the sign of `s`. -/
theorem exists_crossingDet_eq (s : ℝ) : ∃ c : ℝ, 0 < c ∧
    Knot.crossingDet (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1) (crossEdge s)
      crossTriangle stdSimplex.barycenter stdSimplex.barycenter = c * s := by
  have hS : ∑ i, (stdSimplex.barycenter : stdSimplex ℝ (Fin 2)).1 i •
      (![!₂[1, 1, 1, -s], !₂[1, 1, 1, s]] : Fin 2 → EuclideanSpace ℝ (Fin 4)) i =
        !₂[1, 1, 1, 0] := by
    rw [sum_edge]
    simp
  have hT : ∑ i, (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)).1 i •
      (![!₂[1, 0, 0, 0], !₂[0, 1, 0, 0], !₂[0, 0, 1, 0]] : Fin 3 → EuclideanSpace ℝ (Fin 4)) i =
        !₂[3⁻¹, 3⁻¹, 3⁻¹, 0] := by
    rw [sum_triangle]
    simp
  have hS0 : (!₂[1, 1, 1, 0] : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun h => by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have hT0 : (!₂[3⁻¹, 3⁻¹, 3⁻¹, 0] : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun h => by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  obtain ⟨L, hL⟩ := Knot.exists_fderiv_simplexInCoordinates
    (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1) (crossEdge s) _
    (radialSimplex_apply _ _) stdSimplex.barycenter (fun i => by simp) (hS ▸ hS0)
  obtain ⟨L', hL'⟩ := Knot.exists_fderiv_simplexInCoordinates
    (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1) crossTriangle _
    (radialSimplex_apply _ _) stdSimplex.barycenter (fun i => by simp) (hT ▸ hT0)
  rw [hS] at hL
  rw [hT] at hL'
  have ha := inv_pos.2 (norm_pos_iff.2 hS0)
  have hb := inv_pos.2 (norm_pos_iff.2 hT0)
  refine ⟨6 * ‖(!₂[1, 1, 1, 0] : EuclideanSpace ℝ (Fin 4))‖⁻¹ ^ 2 *
    ‖(!₂[3⁻¹, 3⁻¹, 3⁻¹, 0] : EuclideanSpace ℝ (Fin 4))‖⁻¹ ^ 2, by positivity, ?_⟩
  have hr : radial (!₂[1, 1, 1, ((stdSimplex.barycenter : stdSimplex ℝ (Fin 2)).1 1 -
      (stdSimplex.barycenter : stdSimplex ℝ (Fin 2)).1 0) * s] : EuclideanSpace ℝ (Fin 4)) =
        ‖(!₂[1, 1, 1, 0] : EuclideanSpace ℝ (Fin 4))‖⁻¹ • !₂[1, 1, 1, 0] := by simp [radial]
  rw [Knot.crossingDet, hL, hL', hL', crossEdge_apply, hr]
  generalize ‖(!₂[1, 1, 1, 0] : EuclideanSpace ℝ (Fin 4))‖⁻¹ = a
  generalize ‖(!₂[3⁻¹, 3⁻¹, 3⁻¹, 0] : EuclideanSpace ℝ (Fin 4))‖⁻¹ = b
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, show Fin.succAbove (1 : Fin 4) 2 = 3 from rfl,
    show Fin.succAbove (2 : Fin 4) 2 = 3 from rfl]
  ring

/-- The edge and the triangle are smooth and meet in one point, which is interior to both and at
which they are transversal. -/
theorem generalPosition_cross {s : ℝ} (hs : s ≠ 0) (m n : ℤ) :
    (∀ σ ∈ (Finsupp.single (crossEdge s) m).support,
      Manifold.IsSmoothOnSimplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) 1
        fun x => (TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
          (op ⦋1⦌) σ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1) ∧
    (∀ τ ∈ (Finsupp.single crossTriangle n).support,
      Manifold.IsSmoothOnSimplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) 2
        fun y => (TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
          (op ⦋2⦌) τ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1) ∧
    ∀ σ ∈ (Finsupp.single (crossEdge s) m).support, ∀ τ ∈ (Finsupp.single crossTriangle n).support,
      ({z | TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (op ⦋1⦌) σ
          z.1 =
        TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (op ⦋2⦌) τ
          z.2} : Set (stdSimplex ℝ (Fin 2) × stdSimplex ℝ (Fin 3))).Finite ∧
      ∀ z ∈ ({z | TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
          (op ⦋1⦌) σ z.1 =
        TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (op ⦋2⦌) τ
          z.2} : Set (stdSimplex ℝ (Fin 2) × stdSimplex ℝ (Fin 3))),
        (∀ i, 0 < z.1.1 i) ∧ (∀ i, 0 < z.2.1 i) ∧ Knot.crossingDet
          (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1) σ τ z.1 z.2 ≠ 0 := by
  have h1 : ∀ {k : ℕ} {σ τ : (TopCat.toSSet.obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) _⦋k⦌} {m : ℤ},
      σ ∈ (Finsupp.single τ m).support → σ = τ := fun h =>
    Finset.mem_singleton.1 (Finsupp.support_single_subset h)
  refine ⟨fun σ hσ => ?_, fun τ hτ => ?_, fun σ hσ τ hτ => ?_⟩
  · rw [h1 hσ]
    exact isSmoothOnSimplex_radialSimplex _ _
  · rw [h1 hτ]
    exact isSmoothOnSimplex_radialSimplex _ _
  · rw [h1 hσ, h1 hτ, setOf_crossEdge_eq hs]
    refine ⟨Set.finite_singleton _, fun z hz => ?_⟩
    obtain ⟨c, hc, h⟩ := exists_crossingDet_eq s
    rw [Set.mem_singleton_iff.1 hz]
    exact ⟨fun i => by simp, fun i => by simp, h.trans_ne (mul_ne_zero hc.ne' hs)⟩

/-- The edge and the triangle miss each other's boundary. -/
theorem chainsDisjoint_cross {s : ℝ} (hs : s ≠ 0) (m n : ℤ) :
    ChainsDisjoint (singularChainBoundary _ 1 (Finsupp.single (crossEdge s) m))
        (Finsupp.single crossTriangle n) ∧
      ChainsDisjoint (Finsupp.single (crossEdge s) m)
        (singularChainBoundary _ 2 (Finsupp.single crossTriangle n)) :=
  chainsDisjoint_single (fun x y h => by
    obtain ⟨rfl, rfl⟩ := (crossEdge_eq_crossTriangle_iff hs x y).1 h
    exact ⟨fun i => by simp, fun i => by simp⟩) m n

/-- The sign of the only common point. -/
theorem finsum_sign_cross {s : ℝ} (hs : s ≠ 0) :
    ∑ᶠ z ∈ ({z | TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
          (op ⦋1⦌) (crossEdge s) z.1 =
        TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (op ⦋2⦌)
          crossTriangle z.2} : Set (stdSimplex ℝ (Fin 2) × stdSimplex ℝ (Fin 3))),
      (SignType.sign (Knot.crossingDet (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1)
        (crossEdge s) crossTriangle z.1 z.2) : ℤ) = SignType.sign s := by
  obtain ⟨c, hc, h⟩ := exists_crossingDet_eq s
  rw [setOf_crossEdge_eq hs, finsum_mem_singleton, h, sign_mul, sign_pos hc, one_mul]

/-- **A way round the triangle.**  The edge that crosses the triangle is homologous to a chain of
two smooth edges that miss the triangle. -/
theorem exists_detour : ∃ (c : singularChain (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (u : singularChain (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2),
    singularChainBoundary _ 2 u = c - Finsupp.single (crossEdge 1) 1 ∧ ∀ σ ∈ c.support,
      Manifold.IsSmoothOnSimplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) 1
        (fun x => (TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
          (op ⦋1⦌) σ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1) ∧
      ∀ x y, TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (op ⦋1⦌)
        σ x ≠ TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (op ⦋2⦌)
          crossTriangle y := by
  classical
  let u : Fin 3 → EuclideanSpace ℝ (Fin 4) := ![!₂[1, 1, 1, -1], !₂[-1, 1, 1, 0], !₂[1, 1, 1, 1]]
  have hu : ∀ x : stdSimplex ℝ (Fin 3), ∑ i, x.1 i • u i ≠ 0 := fun x h => by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
    have hx := x.2.2
    rw [Fin.sum_univ_three] at h1 hx
    simp [u] at h1
    linarith
  have hface : ∀ (i : Fin 3) (x : stdSimplex ℝ (Fin 2)), ∑ j, x.1 j • (u ∘ i.succAbove) j ≠ 0 :=
    fun i x h => hu (stdSimplex.map i.succAbove x)
      ((SingularSimplex.affine_map u i.succAbove x).trans h)
  have hmiss : ∀ i : Fin 3, i ≠ 1 → ∀ x y,
      TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (op ⦋1⦌)
        (radialSimplex (u ∘ i.succAbove) (hface i)) x ≠
      TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (op ⦋2⦌)
        crossTriangle y := fun i hi x y h => by
    have h' := (radialSimplex_apply _ (hface i) x).symm.trans
      ((congrArg Subtype.val h).trans (crossTriangle_apply y))
    obtain ⟨κ, hκ, he⟩ := exists_pos_smul_eq (hface i x) h'
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) he
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) he
    have hx := x.2.2
    have hy := mul_nonneg hκ.le (y.2.1 0)
    rw [Fin.sum_univ_two] at h0 h3 hx
    fin_cases i
    · simp [u] at h0 h3
      linarith
    · exact hi rfl
    · simp [u, show Fin.succAbove (2 : Fin 3) 1 = 1 from rfl] at h0 h3
      linarith
  have hedge : (TopCat.toSSet.obj (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))).δ 1
      (radialSimplex u hu) = crossEdge 1 :=
    (δ_radialSimplex u hu 1 (hface 1)).trans (by
      rw [crossEdge]
      congr 1
      funext j
      fin_cases j <;> rfl)
  refine ⟨Finsupp.single (radialSimplex _ (hface 0)) 1 +
    Finsupp.single (radialSimplex _ (hface 2)) 1, Finsupp.single (radialSimplex u hu) 1, ?_,
    fun σ hσ => ?_⟩
  · rw [(singularChainBoundary_single_one_two (crossEdge 1) _).2, Fin.sum_univ_three, hedge,
      δ_radialSimplex u hu 0 (hface 0), δ_radialSimplex u hu 2 (hface 2)]
    simp
    abel
  · have h : σ = radialSimplex _ (hface 0) ∨ σ = radialSimplex _ (hface 2) :=
      (Finset.mem_union.1 (Finsupp.support_add hσ)).imp
        (fun h => Finset.mem_singleton.1 (Finsupp.support_single_subset h))
        fun h => Finset.mem_singleton.1 (Finsupp.support_single_subset h)
    rcases h with rfl | rfl
    · exact ⟨isSmoothOnSimplex_radialSimplex _ _, hmiss 0 (by decide)⟩
    · exact ⟨isSmoothOnSimplex_radialSimplex _ _, hmiss 2 (by decide)⟩

end Published5.ChainIntersection
