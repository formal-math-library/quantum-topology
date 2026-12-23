import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Basic
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Lipschitz
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Secant

/-!
# Piecewise-affine approximation of smooth functions

A smooth function composed with a smooth complex is approximated by maps which are affine on the
faces of a subdivision, with small error and small Lipschitz constant of the error on each face.
-/

open Set Filter Geometry
open scoped Manifold ContDiff Topology

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : SimplicialComplex ℝ E}

/-- A piecewise-affine map on a finite complex is affine on the faces of a finite subdivision. -/
theorem exists_isSubdivision_eqOn_vertexMap [FiniteDimensional ℝ F] (hK : K.faces.Finite)
    {f : E → F} (hf : IsPiecewiseAffineOn f K.space) :
    ∃ K' : SimplicialComplex ℝ E, K'.faces.Finite ∧ IsSubdivision K' K ∧
      EqOn (vertexMap K' f) f K.space := by
  obtain ⟨L, hL, haff⟩ := exists_eqOn_of_isSignFace hK hf
  have hsub := isSubdivision_signComplex hL (isBounded_space hK)
  refine ⟨_, finite_faces_signComplex L K.space, hsub, fun x hx ↦ ?_⟩
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 (hsub.space_eq.symm ▸ hx)
  obtain ⟨t, ht, htop⟩ := exists_top_signComplex hs
  obtain ⟨g, hg⟩ := haff t (hs.2.1 t ht).1
  rw [vertexMap_eq_affine hs hxs fun v hv ↦ (hg v (htop v (subset_convexHull ℝ _ hv))).symm,
    hg x (htop x hxs)]

/-- Where a map agrees on each face with a continuously differentiable one, for fine lattices its
secant map differs from it by a map with small values and small Lipschitz constant on each face. -/
theorem eventually_secantMap_sub_le_of_faces [CompleteSpace F] {N : ℕ} {e : Fin N → E}
    (he : IsVertexNumbering K e) (hK : K.faces.Finite) {v : E → F}
    (hv : ∀ s ∈ K.faces, ∃ (g : E → F) (O : Set E), IsOpen O ∧ convexHull ℝ (s : Set E) ⊆ O ∧
      ContDiffOn ℝ 1 g O ∧ EqOn v g (convexHull ℝ (s : Set E)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E),
      ‖secantMap K e n v x - v x‖ ≤ ε ∧ ∀ y ∈ convexHull ℝ (s : Set E),
        ‖(secantMap K e n v x - v x) - (secantMap K e n v y - v y)‖ ≤ ε * ‖x - y‖ := by
  rw [eventually_all_finite hK]
  intro s hs
  obtain ⟨g, O, hO, hsub, hg, heq⟩ := hv s hs
  choose r hr hev using fun x₀ : convexHull ℝ (s : Set E) ↦
    eventually_secantMap_sub_le he hK hs hO hg (hsub x₀.2) hε
  obtain ⟨T, hT⟩ := (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).elim_finite_subcover
    (fun x₀ : convexHull ℝ (s : Set E) ↦ Metric.ball (x₀ : E) (r x₀)) (fun _ ↦ Metric.isOpen_ball)
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hr _)⟩
  filter_upwards [(eventually_all_finset T).2 fun x₀ _ ↦ hev x₀] with n hn
  have hnear : ∀ x ∈ convexHull ℝ (s : Set E), ∃ x₀ ∈ T, x ∈ Metric.ball (x₀ : E) (r x₀) :=
    fun x hx ↦ by simpa using hT hx
  refine fun x hx ↦ ⟨?_, fun y hy ↦ ?_⟩
  · obtain ⟨x₀, hx₀, hxb⟩ := hnear x hx
    exact (hn x₀ hx₀ v (heq.mono inter_subset_left) x ⟨hx, hxb⟩).1
  refine norm_sub_le_of_eventually_le (f := fun z ↦ secantMap K e n v z - v z)
    (convex_convexHull ℝ _)
    (fun z hz ↦ ?_) hy hx
  obtain ⟨x₀, hx₀, hzb⟩ := hnear z hz
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hzb)] with w hw hwb
  exact (hn x₀ hx₀ v (heq.mono inter_subset_left) w ⟨hw, hwb⟩).2 z ⟨hz, hzb⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h : E → M}

/-- A continuously differentiable function composed with a smooth complex is approximated by a map
which is affine on the faces of a subdivision, with small error and small Lipschitz constant of
the error on each face. -/
theorem IsSmoothComplex.exists_subdivision_vertexMap_sub_le [FiniteDimensional ℝ F]
    (hh : IsSmoothComplex K h) {U : Set M} (hU : IsOpen U) (hKU : MapsTo h K.space U) {u : M → F}
    (hu : ContMDiffOn (𝓡 3) 𝓘(ℝ, F) 1 u U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K' : SimplicialComplex ℝ E) (P : E → F), K'.faces.Finite ∧ IsSubdivision K' K ∧
      (∀ x ∈ K.space, ‖vertexMap K' P x - u (h x)‖ ≤ ε) ∧
      ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E), ∀ y ∈ convexHull ℝ (s : Set E),
        ‖(vertexMap K' P x - u (h x)) - (vertexMap K' P y - u (h y))‖ ≤ ε * ‖x - y‖ := by
  obtain ⟨N, e, he⟩ := exists_isVertexNumbering hh.finite
  have hv : ∀ s ∈ K.faces, ∃ (g : E → F) (O : Set E), IsOpen O ∧ convexHull ℝ (s : Set E) ⊆ O ∧
      ContDiffOn ℝ 1 g O ∧ EqOn (u ∘ h) g (convexHull ℝ (s : Set E)) := fun s hs ↦ by
    obtain ⟨g, O, hO, hsub, hg, heq, -⟩ := hh.smooth s hs
    refine ⟨u ∘ g, O ∩ g ⁻¹' U, hg.continuousOn.isOpen_inter_preimage hO hU,
      fun x hx ↦ ⟨hsub hx, ?_⟩, contMDiffOn_iff_contDiffOn.1
        (hu.comp ((hg.of_le (by simp)).mono inter_subset_left) fun x hx ↦ hx.2),
      fun x hx ↦ congrArg u (heq hx)⟩
    exact mem_preimage.2 (heq hx ▸ hKU (K.convexHull_subset_space hs hx))
  obtain ⟨n, hn⟩ := (eventually_secantMap_sub_le_of_faces he hh.finite hv hε).exists
  obtain ⟨K', hfin, hsub, heq⟩ := exists_isSubdivision_eqOn_vertexMap hh.finite
    (isPiecewiseAffineOn_secantMap (n := n) he hh.finite (u ∘ h))
  refine ⟨K', secantMap K e n (u ∘ h), hfin, hsub, fun x hx ↦ ?_, fun s hs x hx y hy ↦ ?_⟩
  · obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    rw [heq hx]
    exact (hn s hs x hxs).1
  · rw [heq (K.convexHull_subset_space hs hx), heq (K.convexHull_subset_space hs hy)]
    exact (hn s hs x hx).2 y hy

end Canon
