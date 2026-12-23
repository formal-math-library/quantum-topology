/-
Vertex balls and edge columns are balls.
-/
import Canon.Lemmas.NormalSurfaces.Closing.ColumnCharts
import Canon.Lemmas.NormalSurfaces.Crushing.CornerCaps
import Canon.NormalSurfaces.Crushing.Proofs.FibredFilling
import Canon.NormalSurfaces.ZeroEfficient.Proofs.VertexLinks.Sphere

/-!
# Vertex balls and edge columns

In a glued closed 3-manifold the part near a vertex is a cone on the link, hence a ball.  In a
gluing that reverses no edge the part along an edge is a cylinder, and its end at the tail is a
disc whose rim is where it meets the side.

## Main results

* `NormalSurfaces.isBallPair_of_fibres`: a set is a ball when it has a parametrisation with the
  fibres of one of a ball.
* `NormalSurfaces.exists_isBallPair_vertexBall`, `NormalSurfaces.isBallPair_edgeColumn`,
  `NormalSurfaces.isBallPair_columnEnd`.
-/

open Set Metric Topology TetrahedralGluing
open scoped unitInterval

namespace NormalSurfaces

/-- Maps of a compact space with the same fibres have homeomorphic images, so balls go over. -/
theorem isBallPair_of_fibres {P X Y : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y] {E : Type*}
    [NormedAddCommGroup E] {G : P → X} {S : P → Y} (hG : Continuous G) (hS : Continuous S)
    (hfib : ∀ p q, G p = G q ↔ S p = S q) {A T : Set Y} (hA : range S = A)
    (h : BallCut.IsBallPair E A T) {T' : Set X} (hT : ∀ p, G p ∈ T' ↔ S p ∈ T) :
    BallCut.IsBallPair E (range G) T' := by
  subst hA
  obtain ⟨a, ha⟩ := h
  choose u hu using fun z : range G => z.2
  let ψ : range G → range S := fun z => ⟨S (u z), mem_range_self _⟩
  have hψ : ∀ p, ψ ⟨G p, mem_range_self p⟩ = ⟨S p, mem_range_self p⟩ := fun p =>
    Subtype.ext ((hfib _ _).1 (hu _))
  have hq : IsQuotientMap (rangeFactorization G) :=
    hG.rangeFactorization.isClosedMap.isQuotientMap hG.rangeFactorization
      rangeFactorization_surjective
  have hψc : Continuous ψ := hq.continuous_iff.2 <|
    hS.rangeFactorization.congr fun p => (hψ p).symm
  have hbij : Function.Bijective ψ := by
    refine ⟨fun z z' e => Subtype.ext ?_, fun ⟨_, p, rfl⟩ => ⟨_, hψ p⟩⟩
    rw [← hu z, ← hu z']
    exact (hfib _ _).2 (congrArg Subtype.val e)
  have : CompactSpace (range G) := isCompact_iff_compactSpace.1 (isCompact_range hG)
  refine ⟨(hψc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ hbij)).trans a, ?_⟩
  rintro ⟨_, p, rfl⟩
  rw [Homeomorph.trans_apply, ← ha]
  refine (hT p).trans (Iff.of_eq (congrArg (· ∈ T) ?_))
  exact (congrArg Subtype.val (hψ p)).symm

/-- The closed ball with its sphere is a ball pair. -/
theorem isBallPair_closedBall {E : Type*} [NormedAddCommGroup E] :
    BallCut.IsBallPair E (closedBall (0 : E) 1) (sphere 0 1) :=
  ⟨Homeomorph.refl _, fun _ => mem_sphere_zero_iff_norm⟩

variable {τ : Type} (g : TetrahedralGluing τ)

/-- The part of a cylinder in the model. -/
private noncomputable def modelPoint (z : ℂ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr z.1

/-- The radius of a point of a sector is its first parameter. -/
private theorem norm_modelPoint_sectorPoint (k j : ℕ) (p : Wedge) :
    ‖modelPoint (sectorPoint k j p)‖ = p.1 := by
  rw [modelPoint, LinearIsometryEquiv.norm_map, sectorPoint, norm_smul, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg p.1.2.1]

/-- The sectors fill the disc. -/
private theorem exists_modelPoint_eq {k : ℕ} (hk : 0 < k) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : ‖z‖ ≤ 1)
    (l : Icc (-1 : ℝ) 1) : ∃ j : Fin k, ∃ r w : I, modelPoint (sectorPoint k j (r, w, l)) = z := by
  obtain ⟨j, hj, ⟨r, w, l'⟩, hp⟩ := exists_sectorPoint_eq hk
    (z := (Complex.orthonormalBasisOneI.repr.symm z, (l : ℝ)))
    ((LinearIsometryEquiv.norm_map _ _).trans_le hz) l.2
  obtain rfl : l' = l := Subtype.ext (congrArg Prod.snd hp)
  refine ⟨⟨j, hj⟩, r, w, ?_⟩
  show Complex.orthonormalBasisOneI.repr (sectorPoint k j (r, w, l')).1 = z
  rw [hp]
  exact LinearIsometryEquiv.apply_symm_apply _ _

variable {g}

/-- **The column along an edge is a ball**, with the side and the two ends as its sphere. -/
theorem isBallPair_edgeColumn [Finite τ] (hrev : g.HasNoReversedEdge) (t : τ) {i j : Fin 4}
    (hij : i ≠ j) :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (edgeColumn g (g.endPair (t, i, j)))
      (columnSide g ∪ (columnEnd g (g.endPair (t, i, j)) ∪
        columnEnd g (g.reverse (g.endPair (t, i, j))))) := by
  have := g.t2Space_space
  obtain ⟨k, G, l₀, hk, -, hG, hr, hfib, hside, -, hends⟩ := exists_columnChart hrev t hij
  let S : Fin k × Wedge → (EuclideanSpace ℝ (Fin 2)) × I := fun p =>
    (modelPoint (sectorPoint k p.1 p.2), ⟨((p.2.2.2 : ℝ) + 1) / 2, by
      obtain ⟨h1, h2⟩ := p.2.2.2.2
      constructor <;> linarith⟩)
  have hS : Continuous S := continuous_prod_of_discrete_left.2 fun m =>
    ((Complex.orthonormalBasisOneI.repr.continuous.comp
      (continuous_fst.comp (continuous_sectorPoint k m))).prodMk
      (Continuous.subtype_mk (by fun_prop) _))
  rw [← hr]
  refine isBallPair_of_fibres (E := EuclideanSpace ℝ (Fin 3)) hG hS
    (fun p q => (hfib p q).trans ⟨fun h => ?_, fun h => ?_⟩) ?_
      (isBallPair_prod_unitInterval isBallPair_closedBall) fun p => ?_
  · refine Prod.ext (congrArg modelPoint h) (Subtype.ext ?_)
    have : (p.2.2.2 : ℝ) = q.2.2.2 := congrArg Prod.snd h
    simp [S, this]
  · refine Prod.ext (Complex.orthonormalBasisOneI.repr.injective (congrArg Prod.fst h)) ?_
    have := congrArg (fun z : (EuclideanSpace ℝ (Fin 2)) × I => (z.2 : ℝ)) h
    simp only [S] at this
    show (p.2.2.2 : ℝ) = q.2.2.2
    linarith
  · refine Subset.antisymm ?_ fun ⟨z, s⟩ hz => ?_
    · rintro _ ⟨p, rfl⟩
      exact ⟨mem_closedBall_zero_iff.2 ((norm_modelPoint_sectorPoint _ _ _).trans_le p.2.1.2.2),
        trivial⟩
    · obtain ⟨m, r, w, hm⟩ := exists_modelPoint_eq hk (mem_closedBall_zero_iff.1 hz.1)
        ⟨2 * (s : ℝ) - 1, by constructor <;> linarith [s.2.1, s.2.2]⟩
      exact ⟨(m, r, w, _), Prod.ext hm (Subtype.ext (by simp [S]))⟩
  · rw [mem_union, hside, hends]
    simp only [mem_union, mem_prod, mem_univ, true_and, and_true, mem_insert_iff,
      mem_singleton_iff, mem_sphere_zero_iff_norm, S, norm_modelPoint_sectorPoint,
      ← Set.Icc.coe_eq_zero, ← Set.Icc.coe_eq_one]
    refine or_congr Iff.rfl (or_congr ?_ ?_) <;> constructor <;> intro h <;> linarith

/-- **The end of a column at the tail is a disc, and its rim is on the side.** -/
theorem isBallPair_columnEnd [Finite τ] (hrev : g.HasNoReversedEdge) (t : τ) {i j : Fin 4}
    (hij : i ≠ j) :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 2)) (columnEnd g (g.endPair (t, i, j)))
      (columnSide g) := by
  have := g.t2Space_space
  obtain ⟨k, G, l₀, hk, -, hG, hr, hfib, hside, hend, -⟩ := exists_columnChart hrev t hij
  let G' : Fin k × I × I → g.space := fun p => G (p.1, p.2.1, p.2.2, l₀)
  let S : Fin k × I × I → EuclideanSpace ℝ (Fin 2) := fun p =>
    modelPoint (sectorPoint k p.1 (p.2.1, p.2.2, l₀))
  have hS : Continuous S := continuous_prod_of_discrete_left.2 fun m =>
    Complex.orthonormalBasisOneI.repr.continuous.comp
      (continuous_fst.comp ((continuous_sectorPoint k m).comp (by fun_prop)))
  have hG' : range G' = columnEnd g (g.endPair (t, i, j)) := by
    refine Subset.antisymm (range_subset_iff.2 fun p => (hend _).2 rfl) fun z hz => ?_
    have hz' : z ∈ range G := by
      rw [hr]
      obtain ⟨q, ⟨a, b, hab, hC, ha, hs⟩, rfl⟩ := hz
      obtain ⟨c, d, hac, had, hbc, hbd, hcd, -⟩ := exists_others a b hab
      have hc0 : (0 : ℝ) ≤ (q.2 : Fin 4 → ℝ) c := q.2.2.1 c
      have hd0 : (0 : ℝ) ≤ (q.2 : Fin 4 → ℝ) d := q.2.2.1 d
      exact ⟨q, ⟨a, b, hab, hC, ha.le,
        by linarith [add_four_eq_one q.2 hab hac had hbc hbd hcd], hs⟩, rfl⟩
    obtain ⟨⟨m, r, w, l⟩, rfl⟩ := hz'
    exact ⟨(m, r, w), congrArg (fun l => G (m, r, w, l)) ((hend _).1 hz).symm⟩
  rw [← hG']
  have hG'c : Continuous G' :=
    hG.comp (g := G) (f := fun p : Fin k × I × I => (p.1, p.2.1, p.2.2, l₀)) (by fun_prop)
  have hfib' : ∀ p q, G' p = G' q ↔ S p = S q := fun p q => (hfib _ _).trans
    ⟨congrArg modelPoint, fun h => Prod.ext (Complex.orthonormalBasisOneI.repr.injective h) rfl⟩
  refine isBallPair_of_fibres (E := EuclideanSpace ℝ (Fin 2)) hG'c hS hfib' ?_ isBallPair_closedBall
    fun p => (hside _).trans ?_
  · refine Subset.antisymm (range_subset_iff.2 fun p => mem_closedBall_zero_iff.2
      ((norm_modelPoint_sectorPoint _ _ _).trans_le p.2.1.2.2)) fun z hz => ?_
    obtain ⟨m, r, w, hm⟩ := exists_modelPoint_eq hk (mem_closedBall_zero_iff.1 hz) l₀
    exact ⟨(m, r, w), hm⟩
  · rw [mem_sphere_zero_iff_norm, norm_modelPoint_sectorPoint]

/-- The cap at a vertex is its ball. -/
theorem cornerCap_eq_vertexBall (t : τ) (a : Fin 4) :
    cornerCap g (g.endPair (t, a, a)) = vertexBall g (g.vertex t a) := by
  ext z
  obtain ⟨⟨u, y⟩, rfl⟩ := Quot.exists_rep z
  rw [mk_mem_cornerCap_iff, vertexBall, mk_mem_glueImage_iff g (glued_mem_vertexPart g)]
  refine exists_congr fun b => and_comm.trans (and_congr_left fun _ => ?_)
  exact (g.vertex_eq_vertex_iff (u, b) (t, a)).symm

/-- **The part of a closed manifold near a vertex is a ball.** -/
theorem exists_isBallPair_vertexBall [Fintype τ] (hM : TopManifold.IsClosedManifold 3 g.space)
    (t : τ) (a : Fin 4) :
    ∃ T, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (vertexBall g (g.vertex t a)) T := by
  have := hM.2.1
  have hrim : capRim g (g.endPair (t, a, a)) = linkSet g (g.vertex t a) := by
    ext z
    obtain ⟨⟨u, y⟩, rfl⟩ := Quot.exists_rep z
    rw [mk_mem_capRim_iff]
    refine exists_congr fun b => and_comm.trans (and_congr_left fun _ => ?_)
    exact (g.vertex_eq_vertex_iff (u, b) (t, a)).symm
  obtain ⟨e⟩ := nonempty_homeomorph_linkSet_of_isClosedManifold g hM t a
  rw [← cornerCap_eq_vertexBall]
  exact ⟨_, isBallPair_of_isConeOn (isConeOn_cornerCap _) ((Homeomorph.setCongr hrim).trans e)⟩

end NormalSurfaces
