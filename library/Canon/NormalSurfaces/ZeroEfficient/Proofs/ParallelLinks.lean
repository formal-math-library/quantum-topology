/-
Parallel links of a vertex with a tube between them.
-/
import Canon.Lemmas.NormalSurfaces.Orientation.SignOrientation
import Canon.NormalSurfaces.Crushing.Proofs.Fallback
import Canon.NormalSurfaces.ZeroEfficient.Proofs.TwoVertices

/-!
# Parallel links of a vertex with a tube between them

In a glued closed 3-manifold, the linking surfaces of a vertex at two levels are parallel spheres.
A short tube along an edge at the vertex makes one sphere of them, and it is almost normal when
tubes between parallel discs are allowed.  So every closed manifold then has an almost normal
sphere, the lens space of `fallbackGluing` among them, and the criterion for the 3-sphere fails
without the condition on the tubes.

## Main results

* `NormalSurfaces.exists_almostNormal_sphere_hasParallelTube`
* `NormalSurfaces.not_forall_homeomorph_sphere_iff_exists_almostNormal_sphere`
-/

open Set Metric Topology Function TetrahedralGluing NormalSurface
open scoped unitInterval

noncomputable section

namespace NormalSurfaces

/-- The flat triangle at height `h` in the corner `a`. -/
def levelTriangle (h : ℝ) (a : Fin 4) : Set (stdSimplex ℝ (Fin 4)) :=
  {x | x a = h}

/-- The affine function whose zero set is that triangle. -/
def levelFunction (h : ℝ) (a i : Fin 4) : ℝ :=
  if i = a then h - 1 else h

/-- The value of that function is the height less the coordinate at the corner. -/
theorem affineValue_levelFunction (h : ℝ) (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) :
    affineValue (levelFunction h a) x = h - x a := by
  have e : ∀ i, levelFunction h a i * x i = h * x i - if i = a then x i else 0 := fun i => by
    unfold levelFunction
    split_ifs <;> ring
  rw [affineValue]
  change ∑ i, levelFunction h a i * x i = _
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, ← Finset.mul_sum,
    stdSimplex.sum_eq_one x, Finset.sum_ite_eq' Finset.univ a, if_pos (Finset.mem_univ a), mul_one]

/-- The triangle at a corner cuts that corner off. -/
theorem isDiscSeparating_levelTriangle {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (a : Fin 4) :
    IsDiscSeparating {a} (levelTriangle h a) := by
  refine ⟨Homeomorph.refl _, levelFunction h a, fun _ _ => Iff.rfl, fun i hi => ?_, fun i hi => ?_,
    ?_⟩
  · rw [levelFunction, if_pos (Finset.mem_singleton.1 hi)]
    linarith
  · rwa [levelFunction, if_neg (Finset.notMem_singleton.1 hi)]
  · ext x
    simp [levelTriangle, affineValue_levelFunction, sub_eq_zero, eq_comm (a := h)]

/-- Triangles above the middle are disjoint unless corner and height agree. -/
theorem disjoint_levelTriangle {h h' : ℝ} {a b : Fin 4} (h0 : 1 / 2 < h) (h0' : 1 / 2 < h')
    (hne : a ≠ b ∨ h ≠ h') : Disjoint (levelTriangle h a) (levelTriangle h' b) :=
  disjoint_left.2 fun x (hx : _ = _) (hy : _ = _) => by
    by_cases hab : a = b
    · subst hab
      exact hne.elim (absurd rfl) fun e => e (hx.symm.trans hy)
    · have := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => x i)
        (Finset.subset_univ {a, b}) fun i _ _ => x.2.1 i).trans_eq (stdSimplex.sum_eq_one x)
      rw [Finset.sum_pair hab, hx, hy] at this
      linarith

variable {τ : Type} (g : TetrahedralGluing τ)

/-- The points with coordinate `h` at a corner at `v`. -/
def levelLink (h : ℝ) (v : g.space) : Set g.space :=
  {p | Quot.lift (fun q : Σ _ : τ, stdSimplex ℝ (Fin 4) =>
    ∃ a, g.vertex q.1 a = v ∧ q.2 ∈ levelTriangle h a ∧ h ≠ 0) (fun p q ⟨i, hi, hq, hc⟩ =>
      propext (by
        have hne : ∀ {a}, p.2 ∈ levelTriangle h a → h ≠ 0 → i ≠ a := fun {a} ha h0 e =>
          h0 (ha.symm.trans (e ▸ hi))
        have hv : ∀ {a}, i ≠ a → g.vertex q.1 (g.vertexMap (p.1, i) a) = g.vertex p.1 a :=
          fun {a} hia => by
            rw [← hq]
            exact vertex_vertexMap g hia
        constructor
        · rintro ⟨a, hva, ha, h0⟩
          exact ⟨g.vertexMap (p.1, i) a, (hv (hne ha h0)).trans hva, (hc a).trans ha, h0⟩
        · rintro ⟨b, hvb, hb, h0⟩
          obtain ⟨a, rfl⟩ := (g.vertexMap (p.1, i)).surjective b
          have ha : p.2 ∈ levelTriangle h a := (hc a).symm.trans hb
          exact ⟨a, (hv (hne ha h0)).symm.trans hvb, ha, h0⟩)) p}

/-- The part of the surface at a level in a tetrahedron. -/
theorem mem_tetrahedronPart_levelLink {h : ℝ} (h0 : 0 < h) {v : g.space} {t : τ}
    {x : stdSimplex ℝ (Fin 4)} :
    x ∈ g.tetrahedronPart t (levelLink g h v) ↔ ∃ a, g.vertex t a = v ∧ x ∈ levelTriangle h a :=
  exists_congr fun _ => and_congr_right fun _ => and_iff_left h0.ne'

/-- Above the middle it is the link of its vertex. -/
theorem isVertexLink_levelLink {h : ℝ} (h0 : 1 / 2 < h) (h1 : h < 1) (t : τ) (a : Fin 4) :
    g.IsVertexLink (g.vertex t a) (levelLink g h (g.vertex t a)) := by
  classical
  have h0' : 0 < h := by linarith
  refine ⟨⟨t, a, rfl⟩, fun s => ⟨fun b => if g.vertex s b = g.vertex t a then levelTriangle h b
    else ∅, fun b hb => ?_, fun b hb => if_neg hb, fun b c hbc => ?_, ?_⟩⟩
  · simp only [if_pos hb]
    exact isDiscSeparating_levelTriangle h0' h1 b
  · dsimp only
    split_ifs <;> simp [disjoint_levelTriangle h0 h0 (Or.inl hbc)]
  · ext x
    rw [mem_tetrahedronPart_levelLink g h0']
    simp only [mem_iUnion, mem_ite_empty_right]

/-- In a closed manifold it is a sphere. -/
theorem nonempty_homeomorph_levelLink [Fintype τ] (hM : TopManifold.IsClosedManifold 3 g.space)
    {h : ℝ} (h0 : 1 / 2 < h) (h1 : h < 1) (t : τ) (a : Fin 4) :
    Nonempty (levelLink g h (g.vertex t a) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ((isVertexLink_levelLink g h0 h1 t a).hasPieceCoordinates.nonempty_homeomorph_sphere_iff
    (g.hasNoReversedEdge_of_isClosedManifold hM)
    fun s => by simp [linkCoordinates, show ∀ o : Fin 3, ¬ (7 + o.val < 4) from fun o =>
        by omega]).2
    ⟨isConnectedCoordinates_linkCoordinates g t a,
      hasEulerCharacteristic_linkCoordinates_of_isClosedManifold g hM t a⟩

/-- A sphere off the inside of a disc in a tetrahedron is a disc with the same rim. -/
theorem exists_disc_of_homeomorph_sphere [Fintype τ] {Z : Set g.space} (e : Z ≃ₜ Canon.Sphere2)
    (t : τ) {f : Canon.planeDisc → stdSimplex ℝ (Fin 4)} (hf : Continuous f) (hfi : Injective f)
    (hpos : ∀ u i, f u i ≠ 0) (hfZ : ∀ u, f u ∈ g.tetrahedronPart t Z) :
    ∃ G : Canon.planeDisc → g.space, IsEmbedding G ∧
      (∀ u, ‖u.1‖ = 1 → G u = Quot.mk g.Glued ⟨t, f u⟩) ∧ ∀ y, y ∈ range G ↔
        y ∈ Z ∧ ¬∃ u, ‖u.1‖ < 1 ∧ Quot.mk g.Glued ⟨t, f u⟩ = y := by
  have := g.t2Space_space
  let φ : Canon.planeDisc → g.space := fun u => Quot.mk g.Glued ⟨t, f u⟩
  have hφi : Injective φ := fun u w h =>
    hfi (eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_mk_eq_of_interior (hpos u) h)).2)
  have hφc : Continuous φ := continuous_quot_mk.comp (continuous_sigmaMk.comp hf)
  have hφ : IsEmbedding φ := (hφc.isClosedEmbedding hφi).isEmbedding
  obtain ⟨G₁, hG₁, hrim, hint, hun⟩ :=
    exists_disc_complement_of_homeomorph e hφ (range_subset_iff.2 hfZ)
  obtain ⟨G, hG, hGr, hagree⟩ := Canon.exists_disc_eq_on_rim hφ hG₁ hrim
  rw [← hGr] at hint hun
  refine ⟨G, hG, hagree, fun y => ⟨fun hy => ⟨hun.subset (.inr hy), ?_⟩, fun ⟨hy, hno⟩ => ?_⟩⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨w, hw, he⟩ := hint ⟨mem_range_self u, hy⟩
    exact hu.ne (hφi he ▸ hw)
  · obtain ⟨u, rfl⟩ | h := hun.superset hy
    · rcases (mem_closedBall_zero_iff.1 u.2).lt_or_eq with hu | hu
      exacts [absurd ⟨u, hu, rfl⟩ hno, ⟨u, hagree u hu⟩]
    · exact h

/-- The coordinates of the point over `u` at the time `s` of the solid tube along the edge between
the first two corners, from the height `3 / 4` to the height `5 / 8` in the first corner. -/
def shortTubeCoord (u : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : Fin 4 → ℝ :=
  ![3 / 4 - s / 8, 1 / 4 + s / 8 - (4 + u 0 + u 1) / 30, (2 + u 0) / 30, (2 + u 1) / 30]

/-- The coordinates are positive. -/
theorem shortTubeCoord_pos (u : Canon.planeDisc) (s : I) (i : Fin 4) :
    0 < shortTubeCoord u.1 s i := by
  obtain ⟨h0, h0'⟩ := disc_coord_bounds u 0
  obtain ⟨h1, h1'⟩ := disc_coord_bounds u 1
  obtain ⟨hs, hs'⟩ := s.2
  fin_cases i <;> simp [shortTubeCoord] <;> linarith

/-- The solid tube. -/
def shortTubePoint (q : Canon.planeDisc × I) : stdSimplex ℝ (Fin 4) :=
  ⟨shortTubeCoord q.1.1 q.2, fun i => (shortTubeCoord_pos q.1 q.2 i).le, by
    simp [shortTubeCoord, Fin.sum_univ_four]
    ring⟩

/-- The parametrisation of the solid tube is continuous. -/
theorem continuous_shortTubePoint : Continuous shortTubePoint := by
  refine (continuous_pi fun i => ?_).subtype_mk _
  fin_cases i <;> simp [shortTubeCoord] <;> fun_prop

/-- The parametrisation of the solid tube is injective. -/
theorem injective_shortTubePoint : Injective shortTubePoint := by
  intro p q h
  have hk : ∀ i, shortTubeCoord p.1.1 p.2 i = shortTubeCoord q.1.1 q.2 i := fun i =>
    congrArg (fun x : stdSimplex ℝ (Fin 4) => x i) h
  have h0 := hk 0
  have h2 := hk 2
  have h3 := hk 3
  simp only [shortTubeCoord, Matrix.cons_val] at h0 h2 h3
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (by linarith))
  ext i
  fin_cases i
  · show p.1.1 0 = q.1.1 0
    linarith
  · show p.1.1 1 = q.1.1 1
    linarith

/-- The distance to the axis. -/
theorem tubeRadiusSq_shortTubePoint (q : Canon.planeDisc × I) :
    tubeRadiusSq 1 (1 / 30) (shortTubePoint q) = (1 / 30) ^ 2 * ‖q.1.1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]
  change ((2 + q.1.1 0) / 30 - 2 * (1 / 30)) ^ 2 + ((2 + q.1.1 1) / 30 - 2 * (1 / 30)) ^ 2 = _
  ring

/-- Two inequalities cut out the solid tube. -/
theorem mem_range_shortTubePoint {x : stdSimplex ℝ (Fin 4)}
    (h : tubeRadiusSq 1 (1 / 30) x ≤ (1 / 30) ^ 2) (ha : x 0 ≤ 3 / 4) (hb : 5 / 8 ≤ x 0) :
    x ∈ range shortTubePoint := by
  set u : EuclideanSpace ℝ (Fin 2) := !₂[30 * x 2 - 2, 30 * x 3 - 2] with hu
  have hu1 : ‖u‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [hu, Real.norm_eq_abs, sq_abs, Matrix.cons_val]
    change (x 2 - 2 * (1 / 30)) ^ 2 + (x 3 - 2 * (1 / 30)) ^ 2 ≤ _ at h
    linarith
  have hsum : x 0 + x 1 + x 2 + x 3 = 1 := coord_sum 1 x
  refine ⟨(⟨u, mem_closedBall_zero_iff.2 hu1⟩, ⟨8 * (3 / 4 - x 0), by linarith, by linarith⟩), ?_⟩
  ext i
  change shortTubeCoord u _ i = x i
  fin_cases i <;> simp only [shortTubeCoord, hu, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val] <;> linarith

/-- The two triangles in the first corner and the radius `1 / 30` are tube data. -/
theorem isTubeData_levelFunction :
    IsTubeData 1 (levelFunction (3 / 4) 0) (levelFunction (5 / 8) 0) (1 / 30) := by
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, fun x hx hx' => ?_, by norm_num, by norm_num,
    fun x hx => ?_⟩
  · dsimp only [levelFunction]
    constructor <;> split_ifs <;> norm_num
  iterate 4 · norm_num [levelFunction]
  · rw [affineValue_levelFunction] at hx hx'
    linarith
  · obtain ⟨⟨h2, h2'⟩, h3, h3'⟩ := coord_bounds 1 hx
    have hsum := coord_sum 1 x
    simp only [Equiv.Perm.coe_one, id] at *
    rw [affineValue_levelFunction, affineValue_levelFunction]
    exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩

/-- The two punctured triangles with the tube between them. -/
def shortTubePiece : Set (stdSimplex ℝ (Fin 4)) :=
  tubedModel 1 (levelFunction (3 / 4) 0) (levelFunction (5 / 8) 0) (1 / 30)

/-- They form a tubed piece with parallel discs. -/
theorem isParallelTubedPiece_shortTubePiece : IsParallelTubedPiece shortTubePiece := by
  refine ⟨Homeomorph.refl _, 1, _, _, _, fun _ _ => Iff.rfl, isTubeData_levelFunction, fun i => ?_,
    (image_id _).symm⟩
  dsimp only [levelFunction]
  split_ifs <;> norm_num

/-- The tubed piece: each triangle off the inside of its end of the solid tube, and the side. -/
theorem mem_shortTubePiece_iff {x : stdSimplex ℝ (Fin 4)} :
    x ∈ shortTubePiece ↔
      (x ∈ levelTriangle (3 / 4) 0 ∧
          ¬∃ u : Canon.planeDisc, ‖u.1‖ < 1 ∧ shortTubePoint (u, 0) = x) ∨
        (x ∈ levelTriangle (5 / 8) 0 ∧
          ¬∃ u : Canon.planeDisc, ‖u.1‖ < 1 ∧ shortTubePoint (u, 1) = x) ∨
        ∃ q : Canon.planeDisc × I, ‖q.1.1‖ = 1 ∧ shortTubePoint q = x := by
  have hρ : ∀ q : Canon.planeDisc × I,
      (tubeRadiusSq 1 (1 / 30) (shortTubePoint q) < (1 / 30) ^ 2 ↔ ‖q.1.1‖ < 1) := fun q => by
    rw [tubeRadiusSq_shortTubePoint]
    constructor <;> intro h <;> nlinarith [norm_nonneg q.1.1]
  have hhole : ∀ s : I, x 0 = 3 / 4 - s / 8 → ((1 / 30) ^ 2 ≤ tubeRadiusSq 1 (1 / 30) x ↔
      ¬∃ u : Canon.planeDisc, ‖u.1‖ < 1 ∧ shortTubePoint (u, s) = x) := fun s hs => by
    constructor
    · rintro h ⟨u, hu, rfl⟩
      exact absurd ((hρ (u, s)).2 hu) h.not_gt
    · refine fun h => le_of_not_gt fun hlt => h ?_
      obtain ⟨⟨u, s'⟩, rfl⟩ := mem_range_shortTubePoint hlt.le (by linarith [s.2.1])
        (by linarith [s.2.2])
      have hs' : (3 / 4 - s' / 8 : ℝ) = 3 / 4 - s / 8 := hs
      obtain rfl : s' = s := Subtype.ext (by linarith)
      exact ⟨u, (hρ (u, s')).1 hlt, rfl⟩
  simp only [shortTubePiece, tubedModel, mem_union, mem_ofPred_eq, affineValue_levelFunction,
    levelTriangle, sub_eq_zero]
  constructor
  · rintro (⟨ha | hb, h⟩ | ⟨h, hcd⟩)
    · exact .inl ⟨ha.symm, (hhole 0 (by simp [ha])).1 h⟩
    · exact .inr (.inl ⟨hb.symm, (hhole 1 (by norm_num [← hb])).1 h⟩)
    · obtain ⟨q, rfl⟩ := mem_range_shortTubePoint h.le (by nlinarith) (by nlinarith)
      refine .inr (.inr ⟨q, ?_, rfl⟩)
      rw [tubeRadiusSq_shortTubePoint] at h
      nlinarith [norm_nonneg q.1.1]
  · rintro (⟨ha, h⟩ | ⟨hb, h⟩ | ⟨q, hq, rfl⟩)
    · exact .inl ⟨.inl ha.symm, (hhole 0 (by simp [ha])).2 h⟩
    · exact .inl ⟨.inr hb.symm, (hhole 1 (by norm_num [hb])).2 h⟩
    · have h0 : shortTubePoint q 0 = 3 / 4 - (q.2 : ℝ) / 8 := rfl
      refine .inr ⟨by rw [tubeRadiusSq_shortTubePoint, hq]; ring, ?_⟩
      rw [h0]
      nlinarith [q.2.2.1, q.2.2.2]

/-- The solid tube stays off the triangles in the other corners. -/
theorem shortTubePoint_notMem_levelTriangle (q : Canon.planeDisc × I) {h : ℝ} (h0 : 1 / 2 < h)
    {c : Fin 4} (hc : c ≠ 0) : shortTubePoint q ∉ levelTriangle h c := by
  intro hx
  have e0 : shortTubePoint q 0 = 3 / 4 - (q.2 : ℝ) / 8 := rfl
  refine disjoint_left.1 (disjoint_levelTriangle (h := shortTubePoint q 0) (h' := h) ?_ h0
    (Or.inl hc.symm)) (show shortTubePoint q ∈ levelTriangle _ 0 from rfl) hx
  rw [e0]
  linarith [q.2.2.2]

/-- Triangles at two heights in some corners of one tetrahedron are normal pieces. -/
theorem isNormalPieces_levelTriangles (P : Set (Fin 4)) :
    IsNormalPieces (⋃ c ∈ P, (levelTriangle (3 / 4) c ∪ levelTriangle (5 / 8) c)) := by
  let D : Fin 4 × Bool → Set (stdSimplex ℝ (Fin 4)) := fun p =>
    levelTriangle (if p.2 then 3 / 4 else 5 / 8) p.1
  have hh : ∀ b : Bool, (1 / 2 : ℝ) < (if b then 3 / 4 else 5 / 8) ∧
      (if b then 3 / 4 else 5 / 8 : ℝ) < 1 := fun b => by
    cases b <;> norm_num
  refine ⟨D '' {p | p.1 ∈ P}, (toFinite _).image _, ?_, ?_, ?_⟩
  · rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩ hne
    refine disjoint_levelTriangle (hh p.2).1 (hh q.2).1 ?_
    by_contra! e
    exact hne (by simp only [D, e.1, e.2])
  · rintro _ ⟨p, -, rfl⟩
    exact (isDiscSeparating_levelTriangle (by linarith [(hh p.2).1]) (hh p.2).2 p.1).isNormalDisc
      (Finset.singleton_nonempty p.1) (by generalize p.1 = c; fin_cases c <;> decide)
  · ext x
    simp [D, or_comm]

/-- **In every glued closed 3-manifold two parallel links of a vertex with a tube between them are
an almost normal 2-sphere.** -/
theorem exists_almostNormal_sphere_hasParallelTube [Fintype τ]
    (hM : TopManifold.IsClosedManifold 3 g.space) (t : τ) :
    ∃ S : Set g.space, g.IsAlmostNormalSurface S ∧ g.HasParallelTube S ∧
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  classical
  have := g.t2Space_space
  set v := g.vertex t 0 with hv
  let T : Canon.planeDisc × I → g.space := fun q => Quot.mk g.Glued ⟨t, shortTubePoint q⟩
  have hpos : ∀ q i, shortTubePoint q i ≠ 0 := fun q i => (shortTubeCoord_pos q.1 q.2 i).ne'
  have hTeq : ∀ {q s x}, T q = Quot.mk g.Glued ⟨s, x⟩ → s = t ∧ shortTubePoint q = x :=
    fun {q s x} e => by
      have := Sigma.mk.inj_iff.1 (eq_of_mk_eq_of_interior (hpos q) e)
      exact ⟨this.1.symm, eq_of_heq this.2⟩
  have hTc : Continuous T :=
    continuous_quot_mk.comp (continuous_sigmaMk.comp continuous_shortTubePoint)
  have hTi : Injective T := fun p q e => injective_shortTubePoint (hTeq e).2
  have hT0 : ∀ q, shortTubePoint q 0 = 3 / 4 - (q.2 : ℝ) / 8 := fun _ => rfl
  have hTlink : ∀ {q h}, 1 / 2 < h → T q ∈ levelLink g h v → shortTubePoint q 0 = h :=
    fun {q h} h0 hq => by
      obtain ⟨c, -, hx⟩ := (mem_tetrahedronPart_levelLink g (by linarith)).1 hq
      by_cases hc : c = 0
      · subst hc
        exact hx
      · exact absurd hx (shortTubePoint_notMem_levelTriangle q h0 hc)
  -- the two punctured spheres
  obtain ⟨ev⟩ := nonempty_homeomorph_levelLink g hM (h := 3 / 4) (by norm_num) (by norm_num) t 0
  obtain ⟨ew⟩ := nonempty_homeomorph_levelLink g hM (h := 5 / 8) (by norm_num) (by norm_num) t 0
  obtain ⟨Gv, hGv, hGvrim, hGvmem⟩ := exists_disc_of_homeomorph_sphere g ev t
    (f := fun u => shortTubePoint (u, 0))
    (continuous_shortTubePoint.comp (Continuous.prodMk_left 0))
    (fun a b e => (Prod.ext_iff.1 (injective_shortTubePoint e)).1) (fun u => hpos _)
    fun u => (mem_tetrahedronPart_levelLink g (by norm_num)).2 ⟨0, rfl, by
      simp [levelTriangle, hT0]⟩
  obtain ⟨Gw, hGw, hGwrim, hGwmem⟩ := exists_disc_of_homeomorph_sphere g ew t
    (f := fun u => shortTubePoint (u, 1))
    (continuous_shortTubePoint.comp (Continuous.prodMk_left 1))
    (fun a b e => (Prod.ext_iff.1 (injective_shortTubePoint e)).1) (fun u => hpos _)
    fun u => (mem_tetrahedronPart_levelLink g (by norm_num)).2 ⟨0, rfl, by
      norm_num [levelTriangle, hT0]⟩
  obtain ⟨H, hH, hHrim, hHr⟩ := exists_disc_collar hGw hTc hTi hGwrim fun u s _ hu => by
    have := hTlink (by norm_num) ((hGwmem _).1 hu).1
    rw [hT0] at this
    exact Subtype.ext (by simp only [Icc.coe_one]; linarith)
  have hrim : ∀ u : Canon.planeDisc, ‖u.1‖ = 1 → Gv u = H u := fun u hu =>
    (hGvrim u hu).trans (hHrim u hu).symm
  have hint : range Gv ∩ range H ⊆ Gv '' {p | ‖p.1‖ = 1} := by
    rintro y ⟨hy, hy'⟩
    have hyv := ((hGvmem y).1 hy).1
    rw [hHr] at hy'
    obtain hy' | ⟨⟨u, s⟩, hu, rfl⟩ := hy'
    · obtain ⟨⟨r, x⟩, rfl⟩ := Quot.exists_rep y
      obtain ⟨c, -, hx⟩ := (mem_tetrahedronPart_levelLink g (by norm_num)).1 hyv
      obtain ⟨c', -, hx'⟩ :=
        (mem_tetrahedronPart_levelLink g (by norm_num)).1 ((hGwmem _).1 hy').1
      exact (disjoint_left.1 (disjoint_levelTriangle (by norm_num) (by norm_num)
        (Or.inr (by norm_num))) hx hx').elim
    · have := hTlink (by norm_num) hyv
      rw [hT0] at this
      obtain rfl : s = 0 := Subtype.ext (by simp only [Icc.coe_zero]; linarith)
      exact ⟨u, hu, hGvrim u hu⟩
  -- the parts in the tetrahedra
  have hpart : ∀ s x, x ∈ g.tetrahedronPart s (range Gv ∪ range H) ↔
      ((∃ c, g.vertex s c = v ∧ x ∈ levelTriangle (3 / 4) c) ∧
          ¬∃ u : Canon.planeDisc, ‖u.1‖ < 1 ∧ s = t ∧ shortTubePoint (u, 0) = x) ∨
        ((∃ c, g.vertex s c = v ∧ x ∈ levelTriangle (5 / 8) c) ∧
          ¬∃ u : Canon.planeDisc, ‖u.1‖ < 1 ∧ s = t ∧ shortTubePoint (u, 1) = x) ∨
        ∃ q : Canon.planeDisc × I, ‖q.1.1‖ = 1 ∧ s = t ∧ shortTubePoint q = x := by
    intro s x
    have hmk : ∀ q, T q = Quot.mk g.Glued ⟨s, x⟩ ↔ s = t ∧ shortTubePoint q = x :=
      fun q => ⟨hTeq, fun ⟨e, e'⟩ => by rw [e, ← e']⟩
    change Quot.mk g.Glued ⟨s, x⟩ ∈ range Gv ∪ range H ↔ _
    rw [mem_union, hGvmem, hHr, mem_union, hGwmem, mem_image]
    simp only [← mem_tetrahedronPart_levelLink g (show (0 : ℝ) < 3 / 4 by norm_num),
      ← mem_tetrahedronPart_levelLink g (show (0 : ℝ) < 5 / 8 by norm_num), ← hmk]
    exact Iff.rfl
  set B := ⋃ c ∈ {c | c ≠ 0 ∧ g.vertex t c = v},
    (levelTriangle (3 / 4) c ∪ levelTriangle (5 / 8) c) with hBdef
  have hB : IsNormalPieces B := isNormalPieces_levelTriangles _
  have hAB : Disjoint shortTubePiece B := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨c, ⟨hc, -⟩, hxc⟩ := mem_iUnion₂.1 hx'
    rcases mem_shortTubePiece_iff.1 hx with ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨q, -, rfl⟩
    · exact hxc.elim
        (disjoint_left.1 (disjoint_levelTriangle (by norm_num) (by norm_num) (.inl hc.symm)) ha)
        (disjoint_left.1 (disjoint_levelTriangle (by norm_num) (by norm_num) (.inl hc.symm)) ha)
    · exact hxc.elim
        (disjoint_left.1 (disjoint_levelTriangle (by norm_num) (by norm_num) (.inl hc.symm)) ha)
        (disjoint_left.1 (disjoint_levelTriangle (by norm_num) (by norm_num) (.inl hc.symm)) ha)
    · exact hxc.elim (shortTubePoint_notMem_levelTriangle q (by norm_num) hc)
        (shortTubePoint_notMem_levelTriangle q (by norm_num) hc)
  have hp : g.tetrahedronPart t (range Gv ∪ range H) = shortTubePiece ∪ B := by
    ext x
    simp only [hBdef, hpart, mem_union, mem_shortTubePiece_iff, mem_iUnion₂, mem_ofPred_eq,
      true_and, exists_prop]
    constructor
    · rintro (⟨⟨c, hc, hx⟩, hno⟩ | ⟨⟨c, hc, hx⟩, hno⟩ | hq)
      · by_cases hc0 : c = 0
        · exact .inl (.inl ⟨hc0 ▸ hx, hno⟩)
        · exact .inr ⟨c, ⟨hc0, hc⟩, .inl hx⟩
      · by_cases hc0 : c = 0
        · exact .inl (.inr (.inl ⟨hc0 ▸ hx, hno⟩))
        · exact .inr ⟨c, ⟨hc0, hc⟩, .inr hx⟩
      · exact .inl (.inr (.inr hq))
    · rintro ((⟨hx, hno⟩ | ⟨hx, hno⟩ | hq) | ⟨c, ⟨hc0, hc⟩, hx | hx⟩)
      · exact .inl ⟨⟨_, rfl, hx⟩, hno⟩
      · exact .inr (.inl ⟨⟨_, rfl, hx⟩, hno⟩)
      · exact .inr (.inr hq)
      · refine .inl ⟨⟨c, hc, hx⟩, ?_⟩
        rintro ⟨u, -, rfl⟩
        exact shortTubePoint_notMem_levelTriangle _ (by norm_num) hc0 hx
      · refine .inr (.inl ⟨⟨c, hc, hx⟩, ?_⟩)
        rintro ⟨u, -, rfl⟩
        exact shortTubePoint_notMem_levelTriangle _ (by norm_num) hc0 hx
  refine ⟨range Gv ∪ range H, ⟨t, shortTubePiece, B,
    .inr (IsParallelTubedPiece.isTubedPiece isParallelTubedPiece_shortTubePiece), hB, hAB, hp,
    fun s hs => ?_⟩, ⟨t, shortTubePiece, isParallelTubedPiece_shortTubePiece,
    subset_union_left.trans hp.symm.subset, ?_⟩,
    Canon.nonempty_homeomorph_sphere_of_discs hGv hH (image_congr hrim) hint⟩
  · have : g.tetrahedronPart s (range Gv ∪ range H) =
        ⋃ c ∈ {c | g.vertex s c = v}, (levelTriangle (3 / 4) c ∪ levelTriangle (5 / 8) c) := by
      ext x
      simp only [hpart, hs, mem_iUnion₂, mem_ofPred_eq, exists_prop, false_and, and_false,
        exists_false, not_false_iff, and_true, or_false, mem_union, and_or_left, exists_or]
    exact this ▸ isNormalPieces_levelTriangles _
  · rw [hp, union_sdiff_cancel_left hAB.le_bot]
    exact IsNormalPieces.isClosed hB

/-- **The criterion for the 3-sphere is false when a tube may join parallel discs**: the lens space
of `fallbackGluing` has only vertex links as normal spheres and contains an almost normal sphere
with such a tube. -/
theorem not_forall_homeomorph_sphere_iff_exists_almostNormal_sphere :
    ¬ ∀ (n : ℕ) (g : TetrahedralGluing (Fin n)), ConnectedSpace g.space →
      TopManifold.IsClosedManifold 3 g.space → Nonempty (TopManifold.Orientation 3 g.space) →
      (∀ S : Set g.space, g.IsNormalSurface S →
        Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S) →
      (Nonempty (g.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
        ∃ S : Set g.space, g.IsAlmostNormalSurface S ∧
          Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := fun h => by
  obtain ⟨ε, hε⟩ := hasSigns_fallbackGluing
  obtain ⟨S, hS, -, e⟩ :=
    exists_almostNormal_sphere_hasParallelTube fallbackGluing isClosedManifold_fallbackGluing 0
  exact isEmpty_fallbackGluing_homeomorph_sphere.false
    ((h 1 fallbackGluing connectedSpace_fallbackGluing isClosedManifold_fallbackGluing
      (nonempty_orientation_of_isSigning isClosedManifold_fallbackGluing hε)
      forall_normalSphere_fallbackGluing).2 ⟨S, hS, e⟩).some

end NormalSurfaces

end
