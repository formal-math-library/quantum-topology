/-
Incompressible surfaces: the loop condition and the three excluded surfaces.
-/
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Manifold3.BoundaryParallel
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Manifold3.SliceSurface
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.Manifold3.Transport
import Canon.Lemmas.Surface.AntipodalQuotient
import Canon.Lemmas.Surface.ContractibleCurveDisc
import Canon.Lemmas.Topology.CircleLog
import Canon.Lemmas.Topology.NotHomeomorph
import Canon.Manifold3.Incompressible

/-!
# Incompressible surfaces and the excluded surfaces

`Manifold3.IsIncompressible S` asks that `S` be a closed subset of a 3-manifold that is a surface
with `∂S ⊂ ∂M` (`Manifold3.IsSurfaceIn S`), that it be nonempty, that none of its components be
a 2-sphere, a projective plane or a disc that is isotopic into the boundary
(`Manifold3.IsIsotopicIntoBoundary`), and that it satisfy the loop condition
`Manifold3.IsLoopIncompressible S`: the boundary circle of every compressing disc bounds a disc
in `S`.  This file gives the means to
pass between the two, and from the homotopy form `Manifold3.IsLoopContractible S` of the loop
condition to the loop condition itself on tori, spheres, discs, annuli and planes, where a
null-homotopic simple closed curve bounds a disc.

A space that carries a continuous complex function without zeros and without continuous
logarithm is neither a sphere, nor a projective plane, nor a disc, since on these three every
such function has a logarithm.  A function that restricts to the inclusion of the unit circle
along a map of the circle is of this kind; so tori, annuli and all products with the circle are
none of the three excluded surfaces.

## Main statements

* `Manifold3.IsIncompressible.isSurfaceIn`, `Manifold3.IsIncompressible.nonempty`,
  `Manifold3.IsIncompressible.isLoopIncompressible`,
  `Manifold3.IsIncompressible.isLoopContractible`, `Manifold3.isIncompressible_iff`, and
  `Manifold3.isIncompressible_iff_of_isConnected` for a connected subset.
* `Manifold3.IsLoopContractible.isLoopIncompressible_of_torus`, `…_of_sphere`, `…_of_disc`,
  `…_of_annulus`, `…_of_circle_prod`, `…_of_plane`: on these surfaces the homotopy form of the
  loop condition gives the loop condition.
* `Manifold3.isIsotopicIntoBoundary_of_subset_boundary`,
  `Manifold3.IsBoundaryParallel.isIsotopicIntoBoundary`: a subset of the boundary, and a
  boundary-parallel subset whose boundary lies in the boundary, are isotopic into the boundary.
* `Manifold3.IsIsotopicIntoBoundary.nullhomotopic`: if a subset is isotopic into the boundary,
  the boundary loop of every singular disc in it, with boundary circle in the boundary of the
  subset, is null-homotopic in the boundary of the ambient space.
* `Manifold3.IsIsotopicIntoBoundary.exists_homeomorph_subset`,
  `Manifold3.isIsotopicIntoBoundary_image_iff`: the end of the isotopy, and invariance under
  homeomorphisms of the ambient space.
* `Manifold3.IsLoopIncompressible.isIncompressible_of_not_log`, `…_of_circle`,
  `…_of_prod_circle`, `…_of_torus`, `…_of_disc`: the loop condition gives incompressibility for
  connected surfaces in a 3-manifold with a function without logarithm, such as tori, and for
  discs that are not isotopic into the boundary.
* `Manifold3.IsLoopContractible.isIncompressible_of_torus`, `…_of_annulus`, `…_of_disc`: a
  torus, an annulus, or a disc that is not isotopic into the boundary, in a 3-manifold, is
  incompressible as soon as the boundary loops of its compressing discs are null-homotopic in
  it.
* `Manifold3.not_isIncompressible_of_sphere`,
  `Manifold3.not_isIncompressible_of_disc_of_isIsotopicIntoBoundary`,
  `Manifold3.not_isIncompressible_of_disc_of_isBoundaryParallel`,
  `Manifold3.not_isIncompressible_of_disc_of_subset_boundary`: the excluded surfaces.
* `Manifold3.isIncompressible_image_iff`: invariance under homeomorphisms of the ambient space.
* `Manifold3.nonempty_homeomorph_of_antipodal_quotients`,
  `Manifold3.exists_antipodal_quotient_iff_nonempty_homeomorph`: the projective plane, as a
  quotient of the 2-sphere by the antipodal map, is determined up to homeomorphism.
* `Manifold3.not_isIncompressible_univ_prod_singleton_of_antipodal_quotient`: the slice
  `P² × {u}` of `P² × S¹` satisfies the loop condition and is not incompressible.
-/

open Set Topology Metric

namespace Manifold3

section Logarithms

variable {X : Type*} [TopologicalSpace X]

/-- On the unit sphere of `ℝ³` every continuous complex function without zeros has a continuous
logarithm. -/
theorem exists_continuous_log_sphere (F : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ)
    (hF : Continuous F) (h0 : ∀ x, F x ≠ 0) :
    ∃ l : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ, Continuous l ∧
      ∀ x, Complex.exp (l x) = F x := by
  have hloc : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have hs : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere le_rfl
  exact CircleLog.exists_continuous_log F hF h0

/-- On the closed unit disc of `ℂ` every continuous complex function without zeros has a
continuous logarithm. -/
theorem exists_continuous_log_closedBall (F : closedBall (0 : ℂ) 1 → ℂ)
    (hF : Continuous F) (h0 : ∀ x, F x ≠ 0) :
    ∃ l : closedBall (0 : ℂ) 1 → ℂ, Continuous l ∧ ∀ x, Complex.exp (l x) = F x := by
  have hc : Continuous fun z : ℂ => F ⟨CircleLog.retract z, CircleLog.retract_mem z⟩ :=
    hF.comp (CircleLog.continuous_retract.subtype_mk _)
  obtain ⟨l, hl, hexp⟩ := CircleLog.exists_continuous_log
    (fun z : ℂ => F ⟨CircleLog.retract z, CircleLog.retract_mem z⟩) hc (fun z => h0 _)
  refine ⟨fun x => l x, hl.comp continuous_subtype_val, fun x => ?_⟩
  rw [hexp]
  congr 1
  exact Subtype.ext (CircleLog.retract_of_mem x.2)

/-- A space that carries a continuous complex function without zeros and without continuous
logarithm is not homeomorphic to the 2-sphere. -/
theorem not_nonempty_homeomorph_sphere_of_not_log {F : X → ℂ} (hF : Continuous F)
    (h0 : ∀ x, F x ≠ 0) (hno : ¬ ∃ l : X → ℂ, Continuous l ∧ ∀ x, Complex.exp (l x) = F x) :
    ¬ Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rintro ⟨e⟩
  obtain ⟨l, hl, hexp⟩ := exists_continuous_log_sphere (fun x => F (e.symm x))
    (hF.comp e.symm.continuous) (fun x => h0 _)
  refine hno ⟨fun x => l (e x), hl.comp e.continuous, fun x => ?_⟩
  rw [hexp, e.symm_apply_apply]

/-- A space that carries a continuous complex function without zeros and without continuous
logarithm is not homeomorphic to the closed disc. -/
theorem not_nonempty_homeomorph_closedBall_of_not_log {F : X → ℂ} (hF : Continuous F)
    (h0 : ∀ x, F x ≠ 0) (hno : ¬ ∃ l : X → ℂ, Continuous l ∧ ∀ x, Complex.exp (l x) = F x) :
    ¬ Nonempty (X ≃ₜ closedBall (0 : ℂ) 1) := by
  rintro ⟨e⟩
  obtain ⟨l, hl, hexp⟩ := exists_continuous_log_closedBall (fun x => F (e.symm x))
    (hF.comp e.symm.continuous) (fun x => h0 _)
  refine hno ⟨fun x => l (e x), hl.comp e.continuous, fun x => ?_⟩
  rw [hexp, e.symm_apply_apply]

omit [TopologicalSpace X] in
/-- The two ways of writing that the fibres of a map of the sphere are the pairs of antipodal
points. -/
theorem antipodal_fibres_comm {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X}
    (hfib : ∀ v w, q v = q w ↔ v = w ∨ v = -w) (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    q x = q y ↔ y = x ∨ y = -x := by
  rw [hfib]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg])
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg])

/-- A space that carries a continuous complex function without zeros and without continuous
logarithm is not a projective plane: it is not a quotient of the 2-sphere whose fibres are the
pairs of antipodal points. -/
theorem not_exists_antipodal_quotient_of_not_log {F : X → ℂ} (hF : Continuous F)
    (h0 : ∀ x, F x ≠ 0) (hno : ¬ ∃ l : X → ℂ, Continuous l ∧ ∀ x, Complex.exp (l x) = F x) :
    ¬ ∃ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X, IsQuotientMap q ∧
      ∀ v w, q v = q w ↔ v = w ∨ v = -w := by
  rintro ⟨q, hq, hfib⟩
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hconn : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one)
  obtain ⟨φ, hφ, hφF⟩ := Surface.exists_log_of_antipodal hq (antipodal_fibres_comm hfib)
    (fun G hG hG0 => by
      obtain ⟨l, hl, hexp⟩ := exists_continuous_log_sphere G hG hG0
      exact ⟨l, hl, fun x => (hexp x).symm⟩) F hF h0
  exact hno ⟨φ, hφ, fun x => (hφF x).symm⟩

/-- A continuous complex function that restricts to the inclusion of the unit circle along some
continuous map of the circle has no continuous logarithm. -/
theorem not_exists_log_of_circle {F : X → ℂ} {c : Circle → X} (hc : Continuous c)
    (hFc : ∀ z : Circle, F (c z) = z) :
    ¬ ∃ l : X → ℂ, Continuous l ∧ ∀ x, Complex.exp (l x) = F x := by
  rintro ⟨l, hl, hexp⟩
  refine CircleLog.not_exists_log_sq ⟨fun z => 2 * l (c z), ?_, fun z => ?_⟩
  · exact continuous_const.mul (hl.comp hc)
  · change Complex.exp (2 * l (c z)) = (z : ℂ) ^ 2
    rw [two_mul, Complex.exp_add, hexp, hFc, sq]

/-- The 2-sphere is connected. -/
theorem connectedSpace_sphere_two :
    ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine isConnected_iff_connectedSpace.1 (isConnected_sphere ?_ 0 zero_le_one)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- The closed disc is not the 2-sphere. -/
theorem not_nonempty_homeomorph_sphere_of_homeomorph_closedBall
    (h : Nonempty (X ≃ₜ closedBall (0 : ℂ) 1)) :
    ¬ Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rintro ⟨e'⟩
  obtain ⟨e⟩ := h
  exact Metric.isEmpty_homeomorph_closedBall_sphere.false (e.symm.trans e')

end Logarithms

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- An incompressible subset is a surface in a 3-manifold, closed in it, whose boundary lies in
the boundary of the 3-manifold. -/
theorem IsIncompressible.isSurfaceIn (h : IsIncompressible S) : IsSurfaceIn S :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- An incompressible subset is not empty. -/
theorem IsIncompressible.nonempty (h : IsIncompressible S) : S.Nonempty :=
  h.2.2.2.2.1

/-- An incompressible subset satisfies the loop condition. -/
theorem IsIncompressible.isLoopIncompressible (h : IsIncompressible S) :
    IsLoopIncompressible S :=
  h.2.2.2.2.2.2.2.2

/-- An incompressible subset satisfies the loop condition in its homotopy form. -/
theorem IsIncompressible.isLoopContractible (h : IsIncompressible S) :
    IsLoopContractible S :=
  h.isLoopIncompressible.isLoopContractible

/-- Incompressibility, clause by clause: a closed surface in a 3-manifold with `∂S ⊂ ∂M`, not
empty, no component of which is a sphere, a projective plane or a disc that is isotopic into the
boundary of the 3-manifold, and the loop condition. -/
theorem isIncompressible_iff :
    IsIncompressible S ↔
      IsSurfaceIn S ∧ S.Nonempty ∧
      (∀ x ∈ S, ¬ Nonempty
        (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      (∀ x ∈ S, ¬ Surface.IsProjectivePlane (connectedComponentIn S x)) ∧
      (∀ x ∈ S, ¬ (Nonempty (connectedComponentIn S x ≃ₜ closedBall (0 : ℂ) 1) ∧
        IsIsotopicIntoBoundary (connectedComponentIn S x))) ∧
      IsLoopIncompressible S :=
  ⟨fun h => ⟨h.isSurfaceIn, h.2.2.2.2⟩,
    fun h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩⟩

/-- A connected subset is incompressible exactly when it is a closed surface in a 3-manifold with
`∂S ⊂ ∂M`, not a sphere, not a projective plane, not a disc that is isotopic into the boundary
of the 3-manifold, and satisfies the loop condition. -/
theorem isIncompressible_iff_of_isConnected (hc : IsConnected S) :
    IsIncompressible S ↔
      IsSurfaceIn S ∧
      ¬ Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (¬ ∃ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → S, IsQuotientMap q ∧
        ∀ v w, q v = q w ↔ v = w ∨ v = -w) ∧
      ¬ (Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) ∧ IsIsotopicIntoBoundary S) ∧
      IsLoopIncompressible S := by
  have hcomp : ∀ x ∈ S, connectedComponentIn S x = S := fun x hx =>
    hc.isPreconnected.connectedComponentIn hx
  rw [isIncompressible_iff]
  constructor
  · rintro ⟨hR, ⟨x, hx⟩, hs, hp, hd, hl⟩
    have hs' := hs x hx
    have hp' := hp x hx
    have hd' := hd x hx
    rw [hcomp x hx] at hs' hp' hd'
    exact ⟨hR, hs', hp', hd', hl⟩
  · rintro ⟨hR, hs, hp, hd, hl⟩
    refine ⟨hR, hc.nonempty, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, hl⟩ <;>
      rw [hcomp x hx]
    · exact hs
    · exact hp
    · exact hd

/-- A subset that is homeomorphic to the closed disc is connected. -/
theorem isConnected_of_nonempty_homeomorph_closedBall
    (hd : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1)) : IsConnected S := by
  obtain ⟨e⟩ := hd
  have : ConnectedSpace (closedBall (0 : ℂ) 1) :=
    isConnected_iff_connectedSpace.1
      ((convex_closedBall (0 : ℂ) 1).isConnected (nonempty_closedBall.2 zero_le_one))
  exact isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous)

/-! ### Subsets that are isotopic into the boundary -/

/-- A subset of the boundary of the ambient space is isotopic into the boundary, by the constant
isotopy. -/
theorem isIsotopicIntoBoundary_of_subset_boundary (hS : S ⊆ TopManifold.boundary 3 M) :
    IsIsotopicIntoBoundary S :=
  ⟨fun p => p.1, continuous_subtype_val.comp continuous_fst, fun _ => IsEmbedding.subtypeVal,
    fun _ => rfl, fun s => hS s.2, fun s _ _ => hS s.2⟩

/-- A boundary-parallel subset whose boundary points are boundary points of the ambient space is
isotopic into the boundary: the levels of the product region are the embeddings. -/
theorem IsBoundaryParallel.isIsotopicIntoBoundary (h : IsBoundaryParallel S)
    (hb : ∀ x : S, x ∈ TopManifold.boundary 2 S → (x : M) ∈ TopManifold.boundary 3 M) :
    IsIsotopicIntoBoundary S := by
  obtain ⟨H, hH, hemb, h0, h1, hside⟩ := IsBoundaryParallelRel.exists_isotopy h
  exact ⟨H, hH, hemb, h0, h1, fun s hs t => hside s (hb s hs) t⟩

/-- A nonempty subset is isotopic into the boundary only if the boundary is nonempty. -/
theorem IsIsotopicIntoBoundary.nonempty_boundary (h : IsIsotopicIntoBoundary S)
    (hS : S.Nonempty) : (TopManifold.boundary 3 M).Nonempty := by
  obtain ⟨H, -, -, -, h1, -⟩ := h
  obtain ⟨s, hs⟩ := hS
  exact ⟨H (⟨s, hs⟩, 1), h1 ⟨s, hs⟩⟩

/-- In a space with empty boundary, such as a closed 3-manifold, only the empty subset is
isotopic into the boundary. -/
theorem isIsotopicIntoBoundary_iff_eq_empty_of_boundary_eq_empty
    (hM : TopManifold.boundary 3 M = ∅) : IsIsotopicIntoBoundary S ↔ S = ∅ := by
  constructor
  · intro h
    by_contra hS
    exact (h.nonempty_boundary (Set.nonempty_iff_ne_empty.2 hS)).ne_empty hM
  · rintro rfl
    exact isIsotopicIntoBoundary_of_subset_boundary (Set.empty_subset _)

/-- A subset that is isotopic into the boundary is homeomorphic to a subset of the boundary: the
end of the isotopy. -/
theorem IsIsotopicIntoBoundary.exists_homeomorph_subset (h : IsIsotopicIntoBoundary S) :
    ∃ T : Set M, T ⊆ TopManifold.boundary 3 M ∧ Nonempty (S ≃ₜ T) := by
  obtain ⟨H, -, hemb, -, h1, -⟩ := h
  refine ⟨Set.range fun s : S => H (s, 1), ?_, ⟨(hemb 1).toHomeomorph⟩⟩
  rintro _ ⟨s, rfl⟩
  exact h1 s

/-- If a subset `S` is isotopic into the boundary, every loop of the boundary of the ambient
space that is the boundary circle of a singular disc `G` of `S`, with that circle in the
boundary of `S`, is null-homotopic in the boundary of the ambient space: the isotopy moves the
loop, inside the boundary, to the boundary circle of a singular disc of the boundary.  Here the
boundary of the ambient space is given as a set `B`. -/
theorem IsIsotopicIntoBoundary.nullhomotopic {B : Set M} (hB : TopManifold.boundary 3 M = B)
    (h : IsIsotopicIntoBoundary S) (G : C(closedBall (0 : ℂ) 1, S))
    (hG : ∀ u : Circle, G (Circle.toClosedBall u) ∈ TopManifold.boundary 2 S)
    (γ : C(Circle, B)) (hγ : ∀ u : Circle, (γ u : M) = G (Circle.toClosedBall u)) :
    γ.Nullhomotopic := by
  subst hB
  obtain ⟨H, hH, -, h0, h1, hside⟩ := h
  -- the singular disc at the end of the isotopy lies in the boundary
  let G₁ : C(closedBall (0 : ℂ) 1, TopManifold.boundary 3 M) :=
    ⟨fun z => ⟨H (G z, 1), h1 (G z)⟩, Continuous.subtype_mk (hH.comp (by fun_prop)) _⟩
  -- the isotopy moves the loop inside the boundary
  let F : ContinuousMap.Homotopy γ (G₁.comp Circle.toClosedBall) :=
    { toFun := fun p => ⟨H (G (Circle.toClosedBall p.2), p.1), hside _ (hG p.2) p.1⟩
      continuous_toFun := Continuous.subtype_mk (hH.comp (by fun_prop)) _
      map_zero_left := fun u => Subtype.ext ((h0 _).trans (hγ u).symm)
      map_one_left := fun u => rfl }
  obtain ⟨c, hc⟩ := Circle.nullhomotopic_of_extends_closedBall G₁
  exact ⟨c, ContinuousMap.Homotopic.trans ⟨F⟩ hc⟩

section IsotopyImage

variable {N : Type*} [TopologicalSpace N]

/-- The image under a homeomorphism of the ambient spaces of a subset that is isotopic into the
boundary is isotopic into the boundary. -/
theorem IsIsotopicIntoBoundary.image (e : M ≃ₜ N) (h : IsIsotopicIntoBoundary S) :
    IsIsotopicIntoBoundary (e '' S) := by
  obtain ⟨H, hH, hemb, h0, h1, hside⟩ := h
  refine ⟨fun p => e (H ((e.image S).symm p.1, p.2)), ?_, fun t => ?_, fun s => ?_, fun s => ?_,
    fun s hs t => ?_⟩
  · exact e.continuous.comp (hH.comp (((e.image S).symm.continuous.comp continuous_fst).prodMk
      continuous_snd))
  · exact e.isEmbedding.comp ((hemb t).comp (e.image S).symm.isEmbedding)
  · change e (H ((e.image S).symm s, 0)) = s
    rw [h0]
    exact congrArg Subtype.val ((e.image S).apply_symm_apply s)
  · rw [← TopManifold.image_boundary e]
    exact Set.mem_image_of_mem e (h1 _)
  · rw [← TopManifold.image_boundary e]
    refine Set.mem_image_of_mem e (hside _ ?_ t)
    rw [← TopManifold.preimage_boundary (e.image S), mem_preimage, Homeomorph.apply_symm_apply]
    exact hs

/-- Being isotopic into the boundary is invariant under homeomorphisms of the ambient space. -/
theorem isIsotopicIntoBoundary_image_iff (e : M ≃ₜ N) :
    IsIsotopicIntoBoundary (e '' S) ↔ IsIsotopicIntoBoundary S := by
  refine ⟨fun h => ?_, IsIsotopicIntoBoundary.image e⟩
  have h' := h.image e.symm
  rwa [Transport.symm_image_image] at h'

end IsotopyImage

/-- A subset of a space that is not a 3-manifold is not incompressible. -/
theorem not_isIncompressible_of_not_isTopologicalManifold
    (h : ¬ TopManifold.IsTopologicalManifold 3 M) : ¬ IsIncompressible S :=
  fun hS => h hS.1

/-- A 2-sphere is not incompressible, whatever loops it carries. -/
theorem not_isIncompressible_of_sphere
    (h : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : ¬ IsIncompressible S :=
  fun hS => by
    obtain ⟨e⟩ := h
    have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := connectedSpace_sphere_two
    exact ((isIncompressible_iff_of_isConnected
      (isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous))).1
        hS).2.1 ⟨e⟩

/-- A projective plane is not incompressible. -/
theorem not_isIncompressible_of_antipodal_quotient
    (h : ∃ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → S, IsQuotientMap q ∧
      ∀ v w, q v = q w ↔ v = w ∨ v = -w) : ¬ IsIncompressible S :=
  fun hS => by
    obtain ⟨q, hq, hfib⟩ := h
    have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := connectedSpace_sphere_two
    exact ((isIncompressible_iff_of_isConnected
      (isConnected_iff_connectedSpace.2 (hq.surjective.connectedSpace hq.continuous))).1
        hS).2.2.1 ⟨q, hq, hfib⟩

/-- A disc that is isotopic into the boundary is not incompressible. -/
theorem not_isIncompressible_of_disc_of_isIsotopicIntoBoundary
    (hd : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1)) (hb : IsIsotopicIntoBoundary S) :
    ¬ IsIncompressible S :=
  fun hS => ((isIncompressible_iff_of_isConnected
    (isConnected_of_nonempty_homeomorph_closedBall hd)).1 hS).2.2.2.1 ⟨hd, hb⟩

/-- A disc that is parallel into the boundary is not incompressible. -/
theorem not_isIncompressible_of_disc_of_isBoundaryParallel
    (hd : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1)) (hb : IsBoundaryParallel S) :
    ¬ IsIncompressible S :=
  fun hS => not_isIncompressible_of_disc_of_isIsotopicIntoBoundary hd
    (hb.isIsotopicIntoBoundary hS.2.2.1) hS

/-- A disc that lies in the boundary of the ambient 3-manifold is not incompressible: the
constant isotopy keeps it there. -/
theorem not_isIncompressible_of_disc_of_subset_boundary
    (hd : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1)) (hb : S ⊆ TopManifold.boundary 3 M) :
    ¬ IsIncompressible S :=
  not_isIncompressible_of_disc_of_isIsotopicIntoBoundary hd
    (isIsotopicIntoBoundary_of_subset_boundary hb)

/-! ### From the homotopy form to the loop condition -/

/-- On a torus the homotopy form of the loop condition gives the loop condition: a
null-homotopic simple closed curve of the torus bounds a disc. -/
theorem IsLoopContractible.isLoopIncompressible_of_torus (h : IsLoopContractible S)
    (e : Nonempty (S ≃ₜ Circle × Circle)) : IsLoopIncompressible S := by
  obtain ⟨e⟩ := e
  exact h.isLoopIncompressible fun _ hC =>
    hC.boundsDisk_of_homeomorph e fun _ hD => hD.boundsDisk_torus

/-- On a 2-sphere the homotopy form of the loop condition gives the loop condition: every simple
closed curve of the sphere bounds a disc. -/
theorem IsLoopContractible.isLoopIncompressible_of_sphere (h : IsLoopContractible S)
    (e : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : IsLoopIncompressible S := by
  obtain ⟨e⟩ := e
  exact h.isLoopIncompressible fun _ hC =>
    hC.boundsDisk_of_homeomorph e fun _ hD => hD.isSimpleClosedCurve.boundsDisk_sphere

/-- On a disc the homotopy form of the loop condition gives the loop condition: every simple
closed curve of the closed disc bounds a disc. -/
theorem IsLoopContractible.isLoopIncompressible_of_disc (h : IsLoopContractible S)
    (e : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1)) : IsLoopIncompressible S := by
  obtain ⟨e⟩ := e
  exact h.isLoopIncompressible fun _ hC =>
    hC.boundsDisk_of_homeomorph e fun _ hD => hD.isSimpleClosedCurve.boundsDisk_closedBall

/-- On an annulus `Circle × J`, with `J` an order-connected set of real numbers, the homotopy
form of the loop condition gives the loop condition. -/
theorem IsLoopContractible.isLoopIncompressible_of_circle_prod (h : IsLoopContractible S)
    {J : Set ℝ} (hJ : J.OrdConnected) (e : Nonempty (S ≃ₜ Circle × J)) :
    IsLoopIncompressible S := by
  obtain ⟨e⟩ := e
  exact h.isLoopIncompressible fun _ hC =>
    hC.boundsDisk_of_homeomorph e fun _ hD => hD.boundsDisk_circle_prod hJ

/-- On a closed annulus `[0, 1] × Circle` the homotopy form of the loop condition gives the loop
condition. -/
theorem IsLoopContractible.isLoopIncompressible_of_annulus (h : IsLoopContractible S)
    (e : Nonempty (S ≃ₜ unitInterval × Circle)) : IsLoopIncompressible S := by
  obtain ⟨e⟩ := e
  exact h.isLoopIncompressible_of_circle_prod ordConnected_Icc
    ⟨e.trans (Homeomorph.prodComm unitInterval Circle)⟩

/-- On a plane the homotopy form of the loop condition gives the loop condition: every simple
closed curve of the plane bounds a disc. -/
theorem IsLoopContractible.isLoopIncompressible_of_plane (h : IsLoopContractible S)
    (e : Nonempty (S ≃ₜ ℂ)) : IsLoopIncompressible S := by
  obtain ⟨e⟩ := e
  exact h.isLoopIncompressible fun _ hC =>
    hC.boundsDisk_of_homeomorph e fun _ hD => hD.isSimpleClosedCurve.boundsDisk_complex

/-! ### The loop condition and the excluded surfaces -/

/-- A connected surface in a 3-manifold that satisfies the loop condition and carries a
continuous complex function without zeros and without continuous logarithm is incompressible. -/
theorem IsLoopIncompressible.isIncompressible_of_not_log (h : IsLoopIncompressible S)
    (hS : IsSurfaceIn S) (hconn : IsConnected S) {F : S → ℂ} (hF : Continuous F)
    (h0 : ∀ x, F x ≠ 0)
    (hno : ¬ ∃ l : S → ℂ, Continuous l ∧ ∀ x, Complex.exp (l x) = F x) : IsIncompressible S :=
  (isIncompressible_iff_of_isConnected hconn).2 ⟨hS,
      not_nonempty_homeomorph_sphere_of_not_log hF h0 hno,
    not_exists_antipodal_quotient_of_not_log hF h0 hno,
    fun hd => not_nonempty_homeomorph_closedBall_of_not_log hF h0 hno hd.1, h⟩

/-- A connected surface in a 3-manifold that satisfies the loop condition and carries a
continuous complex function without zeros that restricts to the inclusion of the unit circle
along a map of the circle is incompressible. -/
theorem IsLoopIncompressible.isIncompressible_of_circle (h : IsLoopIncompressible S)
    (hS : IsSurfaceIn S) (hconn : IsConnected S) {F : S → ℂ} (hF : Continuous F)
    (h0 : ∀ x, F x ≠ 0) {c : Circle → S}
    (hc : Continuous c) (hFc : ∀ z : Circle, F (c z) = z) : IsIncompressible S :=
  h.isIncompressible_of_not_log hS hconn hF h0 (not_exists_log_of_circle hc hFc)

/-- A subset of a space that is homeomorphic to a connected space is connected. -/
theorem isConnected_of_homeomorph {Y : Type*} [TopologicalSpace Y] [ConnectedSpace Y]
    (e : S ≃ₜ Y) : IsConnected S :=
  isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous)

/-- A surface in a 3-manifold that satisfies the loop condition and is homeomorphic to the
product of a connected space with the circle is incompressible. -/
theorem IsLoopIncompressible.isIncompressible_of_prod_circle (h : IsLoopIncompressible S)
    (hS : IsSurfaceIn S) {Y : Type*} [TopologicalSpace Y] [ConnectedSpace Y]
    (e : S ≃ₜ Y × Circle) : IsIncompressible S := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  refine h.isIncompressible_of_circle hS (isConnected_of_homeomorph e)
    (F := fun x => ((e x).2 : ℂ))
    (c := fun z => e.symm (y₀, z)) ?_ (fun x => Circle.coe_ne_zero _) ?_ (fun z => ?_)
  · exact continuous_subtype_val.comp (continuous_snd.comp e.continuous)
  · exact e.symm.continuous.comp (continuous_const.prodMk continuous_id)
  · rw [e.apply_symm_apply]

/-- A torus in a 3-manifold that satisfies the loop condition is incompressible. -/
theorem IsLoopIncompressible.isIncompressible_of_torus (h : IsLoopIncompressible S)
    (hM : TopManifold.IsTopologicalManifold 3 M) (e : Nonempty (S ≃ₜ Circle × Circle)) :
    IsIncompressible S := by
  have hS := IsSurfaceIn.of_torus hM e
  obtain ⟨e⟩ := e
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  exact h.isIncompressible_of_prod_circle hS e

/-- A disc in a 3-manifold that satisfies the loop condition and is not isotopic into the
boundary is incompressible. -/
theorem IsLoopIncompressible.isIncompressible_of_disc (h : IsLoopIncompressible S)
    (hS : IsSurfaceIn S) (hd : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1))
    (hb : ¬ IsIsotopicIntoBoundary S) : IsIncompressible S := by
  exact (isIncompressible_iff_of_isConnected
    (isConnected_of_nonempty_homeomorph_closedBall hd)).2 ⟨hS,
    not_nonempty_homeomorph_sphere_of_homeomorph_closedBall hd,
    Surface.not_exists_antipodal_quotient_of_homeomorph_closedBall hd,
    fun hd' => hb hd'.2, h⟩

/-- A torus in a 3-manifold is incompressible as soon as the boundary loops of its compressing
discs are null-homotopic in it. -/
theorem IsLoopContractible.isIncompressible_of_torus (h : IsLoopContractible S)
    (hM : TopManifold.IsTopologicalManifold 3 M) (e : Nonempty (S ≃ₜ Circle × Circle)) :
    IsIncompressible S :=
  (h.isLoopIncompressible_of_torus e).isIncompressible_of_torus hM e

/-- A closed annulus in a 3-manifold, with its boundary in the boundary, is incompressible as
soon as the boundary loops of its compressing discs are null-homotopic in it. -/
theorem IsLoopContractible.isIncompressible_of_annulus (h : IsLoopContractible S)
    (hS : IsSurfaceIn S) (e : S ≃ₜ unitInterval × Circle) : IsIncompressible S :=
  (h.isLoopIncompressible_of_annulus ⟨e⟩).isIncompressible_of_prod_circle hS e

/-- A disc in a 3-manifold that is not isotopic into the boundary is incompressible as soon as
the boundary loops of its compressing discs are null-homotopic in it. -/
theorem IsLoopContractible.isIncompressible_of_disc (h : IsLoopContractible S)
    (hS : IsSurfaceIn S) (hd : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1))
    (hb : ¬ IsIsotopicIntoBoundary S) : IsIncompressible S :=
  (h.isLoopIncompressible_of_disc hd).isIncompressible_of_disc hS hd hb

section Image

variable {N : Type*} [TopologicalSpace N]

/-- The image of an incompressible subset under a homeomorphism of the ambient spaces is
incompressible. -/
theorem IsIncompressible.image (e : M ≃ₜ N) (h : IsIncompressible S) :
    IsIncompressible (e '' S) := by
  obtain ⟨hR, hne, hs, hp, hd, hl⟩ := isIncompressible_iff.1 h
  refine isIncompressible_iff.2 ⟨hR.image e, hne.image e, ?_, ?_, ?_,
    Transport.isLoopIncompressible_image e hl⟩ <;>
    rintro _ ⟨x, hx, rfl⟩ <;> rw [← e.image_connectedComponentIn hx]
  · rintro ⟨f⟩
    exact hs x hx ⟨(e.image _).trans f⟩
  · rintro ⟨q, hq, hfib⟩
    refine hp x hx ⟨(e.image _).symm ∘ q, (e.image _).symm.isQuotientMap.comp hq, fun v w => ?_⟩
    rw [← hfib v w]
    exact (e.image _).symm.injective.eq_iff
  · rintro ⟨⟨f⟩, hb⟩
    exact hd x hx ⟨⟨(e.image _).trans f⟩, (isIsotopicIntoBoundary_image_iff e).1 hb⟩

/-- Incompressibility is invariant under homeomorphisms of the ambient space. -/
theorem isIncompressible_image_iff (e : M ≃ₜ N) :
    IsIncompressible (e '' S) ↔ IsIncompressible S := by
  refine ⟨fun h => ?_, IsIncompressible.image e⟩
  have h' := h.image e.symm
  rwa [Transport.symm_image_image] at h'

end Image

section ProjectivePlane

/-- Any two quotients of the 2-sphere whose fibres are the pairs of antipodal points are
homeomorphic: the projective plane is determined up to homeomorphism. -/
theorem nonempty_homeomorph_of_antipodal_quotients {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X}
    {q' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Y}
    (hq : IsQuotientMap q) (hfib : ∀ v w, q v = q w ↔ v = w ∨ v = -w)
    (hq' : IsQuotientMap q') (hfib' : ∀ v w, q' v = q' w ↔ v = w ∨ v = -w) :
    Nonempty (X ≃ₜ Y) := by
  have e : Quotient (Setoid.ker q) ≃ₜ X :=
    IsQuotientMap.homeomorph (f := (⟨q, hq.continuous⟩ : C(_, X))) hq
  have e' : Quotient (Setoid.ker q') ≃ₜ Y :=
    IsQuotientMap.homeomorph (f := (⟨q', hq'.continuous⟩ : C(_, Y))) hq'
  exact ⟨e.symm.trans ((Homeomorph.Quotient.congrRight
    fun v w => (hfib v w).trans (hfib' v w).symm).trans e')⟩

/-- Being a quotient of the 2-sphere by the antipodal map is the same as being homeomorphic to
any one such quotient. -/
theorem exists_antipodal_quotient_iff_nonempty_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {q' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Y}
    (hq' : IsQuotientMap q') (hfib' : ∀ v w, q' v = q' w ↔ v = w ∨ v = -w) :
    (∃ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X, IsQuotientMap q ∧
      ∀ v w, q v = q w ↔ v = w ∨ v = -w) ↔ Nonempty (X ≃ₜ Y) := by
  constructor
  · rintro ⟨q, hq, hfib⟩
    exact nonempty_homeomorph_of_antipodal_quotients hq hfib hq' hfib'
  · rintro ⟨e⟩
    exact ⟨e.symm ∘ q', e.symm.isQuotientMap.comp hq', fun v w => by
      rw [Function.comp_apply, Function.comp_apply, e.symm.injective.eq_iff, hfib']⟩

/-- The projective plane `P² × {u}` in `P² × S¹` satisfies the loop condition, being a retract,
but it is not incompressible: projective planes are excluded. -/
theorem not_isIncompressible_univ_prod_singleton_of_antipodal_quotient {Y : Type*}
    [TopologicalSpace Y] {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Y}
    (hq : IsQuotientMap q) (hfib : ∀ v w, q v = q w ↔ v = w ∨ v = -w) (u : Circle) :
    ¬ IsIncompressible ((univ : Set Y) ×ˢ ({u} : Set Circle)) :=
  not_isIncompressible_of_antipodal_quotient
    ((exists_antipodal_quotient_iff_nonempty_homeomorph hq hfib).2
      ⟨Slice.univProdSingletonHomeomorph Y u⟩)

end ProjectivePlane

end Manifold3
