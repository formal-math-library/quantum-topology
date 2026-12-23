/-
Tests for graph manifolds.
-/
import Canon.Manifold3.GraphManifold
import Canon.Lemmas.Manifold3.SeifertBall
import Canon.Lemmas.Manifold3.SeifertSphereCircle
import Canon.Lemmas.TopManifold.PrimeCircleSphere
import Canon.Manifold3.Irreducible.Sanity
import Canon.Manifold3.Models.TorusBundles
import Canon.Manifold3.JSJDecomposition.Sanity
import Canon.TopManifold.PrimeDecomposition
import Canon.Lemmas.TopManifold.Basic

/-!
# Tests for `Manifold3.IsGraphManifold`

* Examples: irreducible Seifert fibred spaces, such as the three-sphere and the three-torus; the
  product of the circle and the two-sphere, which is prime and not irreducible; the product of
  the Klein bottle and the circle, cut by one torus into a Seifert fibred piece.
* Non-examples: two copies of the product of the circle and the two-sphere, not connected and so
  not prime; the empty space; the closed ball, irreducible and geometric but with a hyperbolic
  piece that is not Seifert fibred; a point, which is no 3-manifold.
* A graph manifold is a connected 3-manifold: second countable, Hausdorff and locally Euclidean
  or half-Euclidean.
* The notion of the source: in a closed, connected, oriented 3-manifold a graph manifold is prime,
  has finitely many incompressible tori with no superfluous one among them and Seifert fibred
  pieces; conversely for the irreducible manifolds and for the product of circle and sphere.
* Graph manifolds are preserved by homeomorphisms.
-/

namespace Manifold3

open Set Topology Metric
open scoped Manifold

namespace GraphManifoldSanity

variable {M : Type*} [TopologicalSpace M]

/-- A Seifert fibred space is a 3-manifold. -/
theorem isTopologicalManifold_of_seifertFibration (h : Nonempty (SeifertFibration M)) :
    TopManifold.IsTopologicalManifold 3 M := by
  obtain ⟨hT, hsc, cs, -⟩ := h.some.isOrientableManifold
  exact TopManifold.isTopologicalManifold_of_forall_exists_chart fun x =>
    ⟨chartAt _ x, mem_chart_source _ x⟩

/-- A graph manifold is a connected 3-manifold: second countable and Hausdorff, every point with
a chart into `ℝ³` or into the half-space. -/
theorem connected_manifold_of_isGraphManifold (h : IsGraphManifold M) :
    ConnectedSpace M ∧ SecondCountableTopology M ∧ T2Space M ∧
      ∀ x : M, (∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), x ∈ Φ.source) ∨
        ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), x ∈ Φ.source ∧ (Φ x).1 0 = 0 :=
  ⟨h.2.1.1, TopManifold.isTopologicalManifold_iff.1 h.1⟩

/-- The empty space is not a graph manifold: prime manifolds are connected, so not empty. -/
theorem not_isGraphManifold_of_isEmpty [IsEmpty M] : ¬ IsGraphManifold M := fun h =>
  have := h.2.1.1
  not_isEmpty_of_nonempty M ‹_›

/-- An irreducible Seifert fibred space is a graph manifold, with the empty family of tori. -/
theorem isGraphManifold_of_seifertFibration [LocallyConnectedSpace M] [ConnectedSpace M]
    (hM : IsIrreducible M) (h : Nonempty (SeifertFibration M)) : IsGraphManifold M := by
  refine ⟨isTopologicalManifold_of_seifertFibration h, ⟨‹_›, fun c hc _ => hM c hc⟩, ∅, ⟨isGeometricDecomposition_empty_of_nonempty_seifertFibration h,
    fun 𝒮 h𝒮 => absurd h𝒮.subset (fun h' => h𝒮.ne (subset_empty_iff.1 h'))⟩, fun x _ => ?_⟩
  rw [connectedComponentIn_compl_sUnion_empty]
  exact nonempty_seifertFibration_connectedComponent h x

/-- The three-sphere is a graph manifold. -/
theorem isGraphManifold_sphere :
    IsGraphManifold (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  haveI : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  haveI : LocallyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  isGraphManifold_of_seifertFibration
    (isIrreducible_sphere3.of_homeomorph (Homeomorph.setCongr (Set.ext fun x => by
      rw [mem_sphere_zero_iff_norm]; rfl)))
    nonempty_seifertFibration_sphere

/-- The three-torus is a graph manifold. -/
theorem isGraphManifold_torus3 : IsGraphManifold ((Circle × Circle) × Circle) :=
  haveI : LocallyConnectedSpace ((Circle × Circle) × Circle) :=
    haveI : LocallyConnectedSpace
        (ModelProd (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
          (EuclideanSpace ℝ (Fin 1))) :=
      inferInstanceAs (LocallyConnectedSpace
        ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)))
    ChartedSpace.locallyConnectedSpace
      (ModelProd (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
        (EuclideanSpace ℝ (Fin 1))) _
  isGraphManifold_of_seifertFibration isIrreducible_torus
    ⟨SeifertFibration.prodCircle hasDiscNhds_circle_prod_circle isOrientableManifold_torus3⟩

/-- A graph manifold with a torus: the product of the Klein bottle and the circle is not Seifert
fibred as an orientable manifold and falls into one Seifert fibred piece along one torus. -/
theorem isGraphManifold_reflectionTorusBundle :
    IsGraphManifold ReflectionTorusBundle ∧ IsEmpty (SeifertFibration ReflectionTorusBundle) := by
  refine ⟨⟨ReflectionTorusBundle.isTopologicalManifold, ⟨ReflectionTorusBundle.connectedSpace,
    fun c hc _ => ReflectionTorusBundle.isIrreducible c hc⟩, {ReflectionTorusBundle.fibre},
    isJSJDecomposition_singleton_fibre.1, fun x hx => ?_⟩, isJSJDecomposition_singleton_fibre.2.1⟩
  rw [sUnion_singleton] at hx ⊢
  exact isJSJDecomposition_singleton_fibre.2.2.2 x hx

/-- The unit sphere of `ℝ³` in its two spellings. -/
private def sphereCongr : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
    {x : EuclideanSpace ℝ (Fin 3) // ‖x‖ = 1} :=
  Homeomorph.setCongr (Set.ext fun x => by rw [mem_sphere_zero_iff_norm]; rfl)

/-- In a space homeomorphic to the product of the circle and the two-sphere every separating
sphere bounds a ball. -/
theorem boundsBall_of_homeomorph_circle_prod_sphere
    (e : M ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} (hc : IsOpenEmbedding c)
    (hsep : ¬ IsPreconnected (range fun x => c (x, 0))ᶜ) :
    BoundsBall (range fun x => c (x, 0)) := by
  obtain ⟨f, hf, hfo, hfS⟩ := exists_ball_circle_prod_sphere_of_not_isPreconnected
    (e.isOpenEmbedding.comp hc) fun hpre => hsep (by
      have := hpre.image _ e.symm.continuous.continuousOn
      rwa [e.symm.image_compl, ← range_comp, show (e.symm ∘ fun v => (e ∘ c) (v, 0)) =
        fun v => c (v, 0) from funext fun v => e.symm_apply_apply _] at this)
  refine ⟨e.symm ∘ f, e.symm.isEmbedding.comp hf, ?_, ?_⟩
  · rw [image_comp]
    exact e.symm.isOpenMap _ hfo
  · rw [image_comp, hfS, ← range_comp]
    exact congrArg range (funext fun v => e.symm_apply_apply _)

/-- Example: the product of the circle and the two-sphere is a graph manifold, being prime and
Seifert fibred, though it is not irreducible. -/
theorem isGraphManifold_circle_prod_sphere :
    IsGraphManifold (Circle × {x : EuclideanSpace ℝ (Fin 3) // ‖x‖ = 1}) ∧
      ¬ IsIrreducible (Circle × {x : EuclideanSpace ℝ (Fin 3) // ‖x‖ = 1}) := by
  let e := (Homeomorph.refl Circle).prodCongr sphereCongr
  have := locallyConnectedSpace_circle_prod_sphere
  have : LocallyConnectedSpace (Circle × {x : EuclideanSpace ℝ (Fin 3) // ‖x‖ = 1}) :=
    e.symm.isOpenEmbedding.locallyConnectedSpace
  have hF := nonempty_seifertFibration_circle_prod_sphere.map fun S => S.map e
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  have hconn : ConnectedSpace (Circle × {x : EuclideanSpace ℝ (Fin 3) // ‖x‖ = 1}) :=
    e.surjective.connectedSpace e.continuous
  refine ⟨⟨isTopologicalManifold_of_seifertFibration hF,
    ⟨hconn, fun c hc => boundsBall_of_homeomorph_circle_prod_sphere e.symm hc⟩, ∅,
    ⟨isGeometricDecomposition_empty_of_nonempty_seifertFibration hF,
      fun 𝒮 h𝒮 => absurd h𝒮.subset (fun h' => h𝒮.ne (subset_empty_iff.1 h'))⟩, fun x _ => ?_⟩,
    not_isIrreducible_circle_prod_sphere⟩
  rw [connectedComponentIn_compl_sUnion_empty]
  exact nonempty_seifertFibration_connectedComponent hF x

/-- Non-example: two copies of the product of the circle and the two-sphere.  Each is a graph
manifold, and their union is not connected, so not prime. -/
theorem not_isGraphManifold_two_circle_prod_sphere :
    ¬ IsGraphManifold ((Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ⊕
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  rintro ⟨-, ⟨h, -⟩, -⟩
  obtain ⟨x, -, ⟨a, ha⟩, b, hb⟩ := h.toPreconnectedSpace.isPreconnected_univ (range Sum.inl)
    (range Sum.inr) isOpen_range_inl isOpen_range_inr (by simp)
    ⟨Sum.inl (1, ⟨EuclideanSpace.single 0 1, by simp⟩), trivial, mem_range_self _⟩
    ⟨Sum.inr (1, ⟨EuclideanSpace.single 0 1, by simp⟩), trivial, mem_range_self _⟩
  exact Sum.inl_ne_inr (ha.trans hb.symm)

/-- A point is not a graph manifold: it has no geometric decomposition. -/
theorem not_isGraphManifold_unit : ¬ IsGraphManifold Unit := by
  rintro ⟨-, -, 𝒯, h, -⟩
  exact not_isJSJDecomposition_unit.1 𝒯 h

/-- The closed three-ball is irreducible and geometric, but not a graph manifold: its only piece
is not Seifert fibred. -/
theorem not_isGraphManifold_closedBall3 : ¬ IsGraphManifold closedBall3 := by
  rintro ⟨-, -, 𝒯, h, hp⟩
  have h0 := ((minimal_isGeometricDecomposition_closedBall3_iff 𝒯).1).1
    (isJSJDecomposition_iff_minimal.1 h)
  subst h0
  have hc : Convex ℝ closedBall3 := convex_closedBall 0 1
  have : PreconnectedSpace closedBall3 :=
    isPreconnected_iff_preconnectedSpace.mp hc.isPreconnected
  obtain ⟨S⟩ := hp ⟨0, Metric.mem_closedBall_self zero_le_one⟩ (by simp)
  rw [connectedComponentIn_compl_sUnion_empty,
    PreconnectedSpace.connectedComponent_eq_univ] at S
  exact isEmpty_seifertFibration_closedBall.false (S.map (Homeomorph.Set.univ _))

/-- The notion of the source: a connected oriented graph manifold without boundary, in
particular a closed one, is a prime manifold
with a minimal finite family of disjoint incompressible tori that cut it into Seifert fibred
pieces; conversely, for the irreducible manifolds and the product of circle and sphere, which by
Milnor are all the closed prime ones. -/
theorem isGraphManifold_iff_isPrime {P : TopManifold.OrientedManifold 3}
    [ConnectedSpace P.carrier] (hb : TopManifold.boundary 3 P.carrier = ∅) :
    (IsGraphManifold P.carrier → TopManifold.IsPrime P ∧ ∃ 𝒯, IsToralFamily 𝒯 ∧
        (∀ 𝒮 ⊂ 𝒯, ¬ IsToralFamily 𝒮) ∧ ∀ x ∉ ⋃₀ 𝒯,
          Nonempty (SeifertFibration (connectedComponentIn (⋃₀ 𝒯)ᶜ x : Set P.carrier))) ∧
      ((IsIrreducible P.carrier ∨
          Nonempty (P.carrier ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →
        (∃ 𝒯, IsToralFamily 𝒯 ∧ (∀ 𝒮 ⊂ 𝒯, ¬ IsToralFamily 𝒮) ∧ ∀ x ∉ ⋃₀ 𝒯,
          Nonempty (SeifertFibration (connectedComponentIn (⋃₀ 𝒯)ᶜ x : Set P.carrier))) →
        IsGraphManifold P.carrier) := by
  have hM : CompactSpace P.carrier → ∀ y ∈ TopManifold.boundary 3 P.carrier,
      Nonempty (↥(connectedComponentIn (TopManifold.boundary 3 P.carrier) y) ≃ₜ
        Circle × Circle) := fun _ y hy => absurd hy (by simp [hb])
  refine ⟨?_, ?_⟩
  · rintro ⟨-, ⟨-, h⟩, 𝒯, h𝒯, hp⟩
    exact ⟨TopManifold.isPrime_of_forall_separating h, 𝒯,
      ((isJSJDecomposition_iff_isToralFamily hM).1 h𝒯).1,
      ((isJSJDecomposition_iff_isToralFamily hM).1 h𝒯).2, hp⟩
  · rintro hP ⟨𝒯, h₁, h₂, hp⟩
    refine ⟨P.isTopologicalManifold, ⟨‹_›, fun c hc hsep => ?_⟩, 𝒯,
      (isJSJDecomposition_iff_isToralFamily hM).2 ⟨h₁, h₂⟩, hp⟩
    rcases hP with hirr | ⟨⟨e⟩⟩
    · exact hirr c hc
    · exact boundsBall_of_homeomorph_circle_prod_sphere e hc hsep

/-- The property is invariant under homeomorphisms. -/
theorem isGraphManifold_of_homeomorph {N : Type*} [TopologicalSpace N] (h : IsGraphManifold M)
    (e : M ≃ₜ N) : IsGraphManifold N := by
  obtain ⟨hmfd, ⟨hconn, hprime⟩, 𝒯, h𝒯, hp⟩ := h
  refine ⟨hmfd.of_homeomorph e, ⟨e.surjective.connectedSpace e.continuous, fun c hc hsep => ?_⟩, (e '' ·) '' 𝒯, h𝒯.image_homeomorph e, fun y hy => ?_⟩
  · have hc' := e.symm.isOpenEmbedding.comp hc
    obtain ⟨f, hf, hfo, hfS⟩ := hprime _ hc' fun hpre => hsep (by
      have := hpre.image _ e.continuous.continuousOn
      rwa [e.image_compl, ← range_comp, show (e ∘ fun v => (e.symm ∘ c) (v, 0)) =
        fun v => c (v, 0) from funext fun v => e.apply_symm_apply _] at this)
    refine ⟨e ∘ f, e.isEmbedding.comp hf, ?_, ?_⟩
    · rw [image_comp]
      exact e.isOpenMap _ hfo
    · rw [image_comp, hfS, ← range_comp]
      exact congrArg range (funext fun v => e.apply_symm_apply _)
  have hunion : ⋃₀ ((e '' ·) '' 𝒯) = e '' ⋃₀ 𝒯 := by
    rw [image_sUnion]
  have hx : e.symm y ∉ ⋃₀ 𝒯 := fun hx =>
    hy (hunion ▸ ⟨_, hx, e.apply_symm_apply y⟩)
  obtain ⟨S⟩ := hp _ hx
  rw [hunion, ← image_compl_eq e.bijective, ← e.apply_symm_apply y,
    ← e.image_connectedComponentIn hx]
  exact ⟨S.map (e.image _)⟩

end GraphManifoldSanity

end Manifold3
