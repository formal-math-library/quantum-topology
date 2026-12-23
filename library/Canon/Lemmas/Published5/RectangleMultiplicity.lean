/-
The multiplicity of a class of Whitney rectangles at a point off the curves.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity
import Canon.Lemmas.Published5.RectangleHeight

/-!
# Multiplicities of classes of rectangles

At a point off the four families of subsets every class of Whitney rectangles in the symmetric
product has exactly one multiplicity, and it is the winding of any representative about the divisor
of the point.

## Main results

* `Published5.existsUnique_isRectangleMultiplicity`.
* `Published5.isRectangleMultiplicity_mk_iff`: it is a winding.
-/

noncomputable section

open Complex Metric Set HeegaardFloer FloerAnalysis
open scoped Topology

namespace Published5

section Boundary

variable {X : Type*} [TopologicalSpace X] {Tα Tβ Tγ Tδ : Set X} {x y v w : X} {h : ℝ}
  {u u' : C(closedBall (0 : ℂ) 1, X)}

/-- Whether a map is a rectangle depends on its values on the circle only. -/
theorem IsWhitneyRectangle.congr (hu : IsWhitneyRectangle h Tα Tβ Tγ Tδ x y v w u)
    (he : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u' z = u z) :
    IsWhitneyRectangle h Tα Tβ Tγ Tδ x y v w u' := by
  have hF : ‖fourthVertex h‖ = 1 := by rw [fourthVertex_eq_arcPoint, norm_arcPoint]
  obtain ⟨hh, ⟨hx, hy, hv, hw⟩, ha, hr⟩ := hu
  exact ⟨hh, ⟨fun z hz => (he z (by simp [hz])).trans (hx z hz),
    fun z hz => (he z (by simp [hz])).trans (hy z hz),
    fun z hz => (he z (hz ▸ hF)).trans (hv z hz),
    fun z hz => (he z (by simp [hz])).trans (hw z hz)⟩,
    fun z hz h0 => he z hz ▸ ha z hz h0, fun z hz h0 => he z hz ▸ hr z hz h0⟩

end Boundary

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Set S} {p : S} {x y v w : SymmetricProductSpace S d}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {n : ℤ} {h : ℝ}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The boundary of a rectangle misses the divisor of a point off the curves. -/
theorem rectangle_boundary_off (hpa : ∀ k, p ∉ a k) (hpb : ∀ k, p ∉ b k) (hpc : ∀ k, p ∉ c k)
    (hpe : ∀ k, p ∉ e k)
    (hu : IsWhitneyRectangle h (torus a) (torus b) (torus c) (torus e) x y v w u) :
    (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → p ∉ SymmetricProductSpace.points (u z)) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ∀ P, SymmetricProductSpace.mk P = diskExtension u z →
        ∀ k, P k ≠ p := by
  have h : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      p ∉ SymmetricProductSpace.points (u z) := fun z hz => by
    rcases le_total 0 (z : ℂ).re with hr | hr
    · exact notMem_points_of_mem_torus hpa (hu.2.2.1 z hz hr)
    · obtain ⟨h1, h2, h3⟩ := hu.2.2.2 z hz hr
      rcases le_total (z : ℂ).im 0 with hi | hi
      · exact notMem_points_of_mem_torus hpb (h1 hi)
      · rcases le_total (z : ℂ).im (fourthVertex h).im with hj | hj
        · exact notMem_points_of_mem_torus hpc (h2 hi hj)
        · exact notMem_points_of_mem_torus hpe (h3 hj)
  refine ⟨h, fun z hz P hP k hk => h ⟨z, sphere_subset_closedBall hz⟩
    (mem_sphere_zero_iff_norm.1 hz) ?_⟩
  rw [← Pinch.diskExtension_coe u ⟨z, sphere_subset_closedBall hz⟩, ← hP]
  exact SymmetricProductSpace.mem_points_mk.2 ⟨k, hk⟩

/-- Every class of rectangles has a multiplicity at a point off the curves. -/
theorem exists_isRectangleMultiplicity (hpa : ∀ k, p ∉ a k) (hpb : ∀ k, p ∉ b k)
    (hpc : ∀ k, p ∉ c k) (hpe : ∀ k, p ∉ e k)
    (φ : RectangleClass (torus a) (torus b) (torus c) (torus e) x y v w) :
    ∃ n, IsRectangleMultiplicity p φ n := by
  induction φ using Quotient.ind with
  | _ u =>
    obtain ⟨⟨h, u⟩, hu⟩ := u
    obtain ⟨u', ⟨H⟩, n, hn⟩ :=
      CLS.exists_homotopicRel_hasMultiplicity u (rectangle_boundary_off hpa hpb hpc hpe hu).1
    have hu' := hu.congr fun z hz => (H.fst_eq_snd hz).symm
    refine ⟨n, ⟨(h, u'), hu'⟩, ?_, hn⟩
    exact ((rectangleClass_mk_eq_iff (h := ⟨h, hu.1⟩) hu hu').2
      ⟨{ toHomotopy := H.toHomotopy
         prop' := fun t => hu.congr fun z hz => H.eq_fst t hz }⟩).symm

omit [RiemannSurface S] [Nonempty S] in
/-- Rectangles with one class wind alike about the divisor of a point off the curves. -/
theorem hasDiscWinding_of_joined [T2Space S] (hpa : ∀ k, p ∉ a k) (hpb : ∀ k, p ∉ b k)
    (hpc : ∀ k, p ∉ c k) (hpe : ∀ k, p ∉ e k)
    {r r' : WhitneyRectangle (torus a) (torus b) (torus c) (torus e) x y v w} (hj : Joined r r')
    (hn : HasDiscWinding SymmetricProductSpace.mk p (diskExtension r.1.2) n) :
    HasDiscWinding SymmetricProductSpace.mk p (diskExtension r'.1.2) n := by
  obtain ⟨γ⟩ := hj
  set F : ℝ × ℂ → SymmetricProductSpace S d :=
    fun a => diskExtension (γ (projIcc 0 1 zero_le_one a.1)).1.2 a.2 with hF
  have hG : Continuous fun t => (γ t).1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp γ.continuous)
  have hFc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    rw [show (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1).domRestrict F =
      fun a => (γ (projIcc 0 1 zero_le_one a.1.1)).1.2 ⟨a.1.2, a.2.2⟩ from
      funext fun a => Pinch.diskExtension_coe _ ⟨a.1.2, a.2.2⟩]
    exact (hG.comp (continuous_projIcc.comp (continuous_fst.comp continuous_subtype_val))).eval
      (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)
  have h0 : ∀ z, F (0, z) = diskExtension r.1.2 z := fun z => by
    simp only [hF, projIcc_left]
    exact congrArg (fun q : WhitneyRectangle (torus a) (torus b) (torus c) (torus e) x y v w =>
      diskExtension q.1.2 z) γ.source
  have h1 : ∀ z, F (1, z) = diskExtension r'.1.2 z := fun z => by
    simp only [hF, projIcc_right]
    exact congrArg (fun q : WhitneyRectangle (torus a) (torus b) (torus c) (torus e) x y v w =>
      diskExtension q.1.2 z) γ.target
  exact (HasDiscWinding.of_homotopy SymmetricProductSpace.isQuotientMap_mk
    SymmetricProductSpace.mk_eq_mk_iff hFc (fun s _ z hz =>
      (rectangle_boundary_off hpa hpb hpc hpe (γ (projIcc 0 1 zero_le_one s)).2).2 z hz)
      (hn.congr fun z _ => (h0 z).symm)).congr fun z _ => h1 z

/-- The multiplicity of the class of a rectangle is its winding about the divisor. -/
theorem isRectangleMultiplicity_mk_iff (hpa : ∀ k, p ∉ a k) (hpb : ∀ k, p ∉ b k)
    (hpc : ∀ k, p ∉ c k) (hpe : ∀ k, p ∉ e k)
    (r : WhitneyRectangle (torus a) (torus b) (torus c) (torus e) x y v w) :
    IsRectangleMultiplicity p
        (Quotient.mk _ r : RectangleClass (torus a) (torus b) (torus c) (torus e) x y v w) n ↔
      HasDiscWinding SymmetricProductSpace.mk p (diskExtension r.1.2) n := by
  have key : ∀ {n}, IsRectangleMultiplicity p
      (Quotient.mk _ r : RectangleClass (torus a) (torus b) (torus c) (torus e) x y v w) n →
        HasDiscWinding SymmetricProductSpace.mk p (diskExtension r.1.2) n := by
    rintro n ⟨r', he, hn⟩
    exact hasDiscWinding_of_joined hpa hpb hpc hpe (Quotient.exact he)
      (hasDiscWinding_of_hasMultiplicity SymmetricProductSpace.isQuotientMap_mk
        SymmetricProductSpace.mk_eq_mk_iff hn)
  refine ⟨key, fun h => ?_⟩
  obtain ⟨m, hm⟩ := exists_isRectangleMultiplicity hpa hpb hpc hpe
    (Quotient.mk _ r : RectangleClass (torus a) (torus b) (torus c) (torus e) x y v w)
  rwa [h.unique SymmetricProductSpace.isQuotientMap_mk.surjective (key hm)]

/-- Every class of rectangles has exactly one multiplicity at a point off the curves. -/
theorem existsUnique_isRectangleMultiplicity (hpa : ∀ k, p ∉ a k) (hpb : ∀ k, p ∉ b k)
    (hpc : ∀ k, p ∉ c k) (hpe : ∀ k, p ∉ e k)
    (φ : RectangleClass (torus a) (torus b) (torus c) (torus e) x y v w) :
    ∃! n, IsRectangleMultiplicity p φ n := by
  obtain ⟨n, hn⟩ := exists_isRectangleMultiplicity hpa hpb hpc hpe φ
  refine ⟨n, hn, fun m hm => ?_⟩
  induction φ using Quotient.ind with
  | _ r =>
    exact ((isRectangleMultiplicity_mk_iff hpa hpb hpc hpe r).1 hm).unique
      SymmetricProductSpace.isQuotientMap_mk.surjective
      ((isRectangleMultiplicity_mk_iff hpa hpb hpc hpe r).1 hn)

/-- At a point of its first vertex no class of rectangles has a multiplicity. -/
theorem not_isRectangleMultiplicity_of_vertex {Tα Tβ Tγ Tδ : Set (SymmetricProductSpace S d)}
    {P : Fin d → S} {k : Fin d} (h : P k = p)
    (φ : RectangleClass Tα Tβ Tγ Tδ (SymmetricProductSpace.mk P) y v w) :
    ¬ IsRectangleMultiplicity p φ n := by
  rintro ⟨r, -, Z, ε, hZ, hε, -⟩
  have h1 : -Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
  have h2 : diskExtension r.1.2 (-Complex.I) = SymmetricProductSpace.mk P := by
    rw [diskExtension, dif_pos h1]
    exact r.2.2.1.1 _ rfl
  have h3 := (hε _ ((hZ _ h1).1 ⟨P, h2.symm, k, h⟩)).1
  simp at h3

end Published5
