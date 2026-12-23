/-
Surfaces made of levels near the ideal vertices of a triangulation.
-/
import Canon.Lemmas.KnotResurgence.EdgeLoops
import Canon.Lemmas.NormalEfficiency.BoundarySurface
import Canon.Lemmas.NormalEfficiency.TetrahedronPart
import Canon.ThreeDIndex.NormalSurface

/-!
# Levels near the ideal vertices

In a corner of a tetrahedron the barycentric coordinate of the vertex is a height above the opposite
side.  The points at a given height near one ideal vertex form a surface parallel to the truncation
triangles there.  Finitely many such levels at each ideal vertex, each between `1 / 2` and `2 / 3`,
give explicit normal surfaces.

## Main definitions and results

* `ComparisonTheorems.NormalEfficiency.heightSet T P`: the points whose height at an ideal vertex
  satisfies a condition.
* `ComparisonTheorems.NormalEfficiency.levelSurface T L`: the levels `L h` at each ideal vertex `h`, with
  the vector `ComparisonTheorems.NormalEfficiency.levelVector L`.
* `ComparisonTheorems.NormalEfficiency.tetrahedronPart_levelSurface`: its parts are flat triangles.
* `ComparisonTheorems.NormalEfficiency.isNormalPieces_levelSurface`,
  `ComparisonTheorems.NormalEfficiency.isClosedManifold_levelSurface`: it consists of disjoint normal
  triangles and is a closed surface.
* `ComparisonTheorems.NormalEfficiency.frontier_heightSet`: a single level is the frontier of the part of
  the space above it.
-/

open Set Topology TuraevViro

namespace ComparisonTheorems.NormalEfficiency

open _root_.NormalSurface

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The points of `M` in corners of tetrahedra whose heights satisfy the condition `P h` for the
vertex `h` of the corner. -/
def heightSet (P : T.Cusp → ℝ → Prop) : Set M :=
  {m | ∃ (t : T.Tet) (x : TuraevViro.truncatedTetrahedron (T.ideal t)) (a : Fin 4),
    P (T.cuspAt t a) ((x : Fin 4 → ℝ) a) ∧ T.homeo (Quot.mk _ ⟨t, x⟩) = m}

/-- The points of `M` at the levels `L h` of the corners at `h`, for all vertices `h`. -/
def levelSurface (L : T.Cusp → Finset ℝ) : Set M :=
  heightSet T fun h r => r ∈ L h

variable {T} {P : T.Cusp → ℝ → Prop} {L : T.Cusp → Finset ℝ}

variable (L) in
/-- The vector with as many triangles at each corner as there are levels at its vertex. -/
@[simps]
def levelVector : T.NormalSurface where
  tri t a := (L (T.cuspAt t a)).card
  quad _ _ := 0
  admissible := by simp
  matching f c hc := by
    have e : T.cuspAt (T.side (f, true)).1 (T.perm f c) = T.cuspAt (T.side (f, false)).1 c :=
      (Quot.sound (a := ((T.side (f, false)).1, c)) ⟨f, rfl, hc, rfl⟩).symm
    simp [GluedTetrahedra.faceArcs, e]

/-- A condition on positive heights can be checked in any tetrahedron. -/
theorem homeo_mem_heightSet_iff (hP : ∀ h r, P h r → 0 < r) (t : T.Tet)
    (x : TuraevViro.truncatedTetrahedron (T.ideal t)) :
    T.homeo (Quot.mk _ ⟨t, x⟩) ∈ heightSet T P ↔ ∃ a, P (T.cuspAt t a) ((x : Fin 4 → ℝ) a) := by
  let Q (p : Σ t : T.Tet, TuraevViro.truncatedTetrahedron (T.ideal t)) : Prop :=
    ∃ a, P (T.cuspAt p.1 a) ((p.2 : Fin 4 → ℝ) a)
  have step : ∀ p q, GlueStep T.side T.perm T.ideal p q → Q p = Q q := by
    rintro p q ⟨f, h1, h0, h2, hq⟩
    have hc : ∀ a, a ≠ (T.side (f, false)).2 → T.cuspAt p.1 a = T.cuspAt q.1 (T.perm f a) :=
      fun a ha => Quot.sound ⟨f, h1, ha, by rw [h2]⟩
    have hne : ∀ a h, P h ((p.2 : Fin 4 → ℝ) a) → a ≠ (T.side (f, false)).2 := by
      rintro a h ha rfl
      rw [h0] at ha
      exact (hP _ _ ha).false
    refine propext ⟨fun ⟨a, ha⟩ => ⟨T.perm f a, ?_⟩, fun ⟨b, hb⟩ => ⟨(T.perm f).symm b, ?_⟩⟩
    · rw [← hc a (hne a _ ha), hq]
      simpa using ha
    · obtain ⟨a, rfl⟩ := (T.perm f).surjective b
      rw [hq, Function.comp_apply, Equiv.symm_apply_apply] at hb
      rwa [Equiv.symm_apply_apply, hc a (hne a _ hb)]
  refine ⟨?_, fun ⟨a, ha⟩ => ⟨t, x, a, ha, rfl⟩⟩
  rintro ⟨u, y, a, ha, e⟩
  exact (congrArg (Quot.lift Q step) (T.homeo.injective e)).mp ⟨a, ha⟩

variable (T) in
/-- A subset of `M` is open if its preimages in all tetrahedra are. -/
theorem isOpen_iff_preimage (S : Set M) : IsOpen S ↔ ∀ t, IsOpen
    {x : TuraevViro.truncatedTetrahedron (T.ideal t) | T.homeo (Quot.mk _ ⟨t, x⟩) ∈ S} :=
  T.homeo.isOpen_preimage.symm.trans
    ((isQuotientMap_quot_mk (r := GlueStep T.side T.perm T.ideal)).isOpen_preimage.symm.trans
      isOpen_sigma_iff)


/-- An open condition on positive heights defines an open set. -/
theorem isOpen_heightSet (hP : ∀ h r, P h r → 0 < r) (ho : ∀ h, IsOpen {r | P h r}) :
    IsOpen (heightSet T P) := by
  refine (isOpen_iff_preimage T _).2 fun t => ?_
  simp only [homeo_mem_heightSet_iff hP, ofPred_exists]
  exact isOpen_iUnion fun a =>
    (ho _).preimage ((continuous_apply a).comp continuous_subtype_val)

/-- A closed condition on positive heights defines a closed set. -/
theorem isClosed_heightSet (hP : ∀ h r, P h r → 0 < r) (hc : ∀ h, IsClosed {r | P h r}) :
    IsClosed (heightSet T P) := by
  refine isOpen_compl_iff.1 ((isOpen_iff_preimage T _).2 fun t => ?_)
  have h : IsClosed {x : TuraevViro.truncatedTetrahedron (T.ideal t) |
      ∃ a, P (T.cuspAt t a) ((x : Fin 4 → ℝ) a)} := by
    rw [ofPred_exists]
    exact isClosed_iUnion_of_finite fun a =>
      (hc _).preimage ((continuous_apply a).comp continuous_subtype_val)
  simp only [mem_compl_iff, homeo_mem_heightSet_iff hP]
  exact h.isOpen_compl

/-- The middle of the truncation triangle at `a`. -/
theorem exists_truncation_point (I : Fin 4 → Prop) (a : Fin 4) :
    ∃ x ∈ TuraevViro.truncatedTetrahedron I, x a = 2 / 3 := by
  refine ⟨fun i => if i = a then 2 / 3 else 1 / 9, ⟨⟨fun i => ?_, ?_⟩, fun i _ => ?_⟩, if_pos rfl⟩
  · dsimp only
    split_ifs <;> norm_num
  · fin_cases a <;> simp [Fin.sum_univ_four] <;> norm_num
  · dsimp only
    split_ifs <;> norm_num

/-- **A level near an ideal vertex is the frontier of the part above it.** -/
theorem frontier_heightSet (h : T.Cusp) {s : ℝ} (h1 : 1 / 2 < s) (h2 : s < 2 / 3) :
    frontier (heightSet T fun k r => k = h ∧ s < r) = heightSet T fun k r => k = h ∧ r = s := by
  have hlt : ∀ (k : T.Cusp) r, k = h ∧ s < r → 0 < r := fun k r hr => by linarith [hr.2]
  have hle : ∀ (k : T.Cusp) r, k = h ∧ s ≤ r → 0 < r := fun k r hr => by linarith [hr.2]
  have ho : IsOpen (heightSet T fun k r => k = h ∧ s < r) :=
    isOpen_heightSet hlt fun k => by
      by_cases hk : k = h
      · simp only [hk, true_and]
        exact isOpen_Ioi
      · simp [hk]
  have hc : IsClosed (heightSet T fun k r => k = h ∧ s ≤ r) :=
    isClosed_heightSet hle fun k => by
      by_cases hk : k = h
      · simp only [hk, true_and]
        exact isClosed_Ici
      · simp [hk]
  have hcl : closure (heightSet T fun k r => k = h ∧ s < r) =
      heightSet T fun k r => k = h ∧ s ≤ r := by
    refine Subset.antisymm (closure_minimal ?_ hc) ?_
    · rintro _ ⟨t, x, a, ⟨ha, hx⟩, rfl⟩
      exact ⟨t, x, a, ⟨ha, hx.le⟩, rfl⟩
    · rintro _ ⟨t, x, a, ⟨ha, hx⟩, rfl⟩
      obtain ⟨y, hy, hya⟩ := exists_truncation_point (T.ideal t) a
      have hγ : ∀ r : unitInterval, AffineMap.lineMap (x : Fin 4 → ℝ) y (r : ℝ) ∈
          TuraevViro.truncatedTetrahedron (T.ideal t) := fun r =>
        (GluedTetrahedra.EdgeLoops.convex_truncatedTetrahedron _).lineMap_mem x.2 hy r.2
      let f (r : unitInterval) : M := T.homeo (Quot.mk _ ⟨t, _, hγ r⟩)
      have hf : Continuous f := by
        refine T.homeo.continuous.comp (continuous_quot_mk.comp (continuous_sigmaMk.comp ?_))
        exact Continuous.subtype_mk (AffineMap.lineMap_continuous.comp continuous_subtype_val) _
      have h0 : (0 : unitInterval) ∈ closure (Ioi 0) := by
        rw [closure_Ioi' ⟨1, one_pos⟩]
        exact self_mem_Ici
      have hf0 : f 0 = T.homeo (Quot.mk _ ⟨t, x⟩) := by
        simp [f]
      rw [← hf0]
      refine closure_mono ?_ (image_closure_subset_closure_image hf ⟨0, h0, rfl⟩)
      rintro _ ⟨r, hr, rfl⟩
      refine ⟨t, _, a, ⟨ha, ?_⟩, rfl⟩
      have hr' : (0 : ℝ) < r := hr
      have hr1 := r.2.2
      simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hya]
      nlinarith
  have heq : ∀ (k : T.Cusp) r, k = h ∧ r = s → 0 < r := fun k r hr => by linarith [hr.2]
  rw [ho.frontier_eq, hcl]
  ext m
  obtain ⟨t, x, rfl⟩ := exists_homeo_mk_eq T m
  rw [mem_sdiff, homeo_mem_heightSet_iff hle, homeo_mem_heightSet_iff hlt,
    homeo_mem_heightSet_iff heq]
  refine ⟨fun ⟨⟨a, ha, hx⟩, hn⟩ => ⟨a, ha, le_antisymm (not_lt.1 fun h => hn ⟨a, ha, h⟩) hx⟩,
    fun ⟨a, ha, hx⟩ => ⟨⟨a, ha, hx.ge⟩, fun ⟨b, hb, hlt⟩ => ?_⟩⟩
  rcases eq_or_ne a b with rfl | hab
  · exact hlt.ne' hx
  · have : (x : Fin 4 → ℝ) a + (x : Fin 4 → ℝ) b ≤ 1 := add_coord_le_one ⟨x, x.2.1⟩ hab
    linarith

/-- The parts of the levels are flat triangles at the corners. -/
theorem tetrahedronPart_levelSurface (hL : ∀ h, ∀ s ∈ L h, 0 < s) (t : T.Tet) :
    tetrahedronPart T t (levelSurface T L) =
      {x : stdSimplex ℝ (Fin 4) | (x : Fin 4 → ℝ) ∈ TuraevViro.truncatedTetrahedron (T.ideal t) ∧
        ∃ a, (x : Fin 4 → ℝ) a ∈ L (T.cuspAt t a)} := by
  ext x
  exact ⟨fun ⟨hx, h⟩ => ⟨hx, (homeo_mem_heightSet_iff hL t ⟨x, hx⟩).1 h⟩,
    fun ⟨hx, h⟩ => ⟨hx, (homeo_mem_heightSet_iff hL t ⟨x, hx⟩).2 h⟩⟩

/-- Levels above the middle do not meet. -/
theorem disjoint_levels {a b : Fin 4} {r s : ℝ} (hr : 1 / 2 < r) (hs : 1 / 2 < s)
    (h : (a, r) ≠ (b, s)) : Disjoint {x : stdSimplex ℝ (Fin 4) | (x : Fin 4 → ℝ) a = r}
      {x | (x : Fin 4 → ℝ) b = s} := by
  refine Set.disjoint_left.2 fun x (ha : (x : Fin 4 → ℝ) a = r) (hb : (x : Fin 4 → ℝ) b = s) => ?_
  rcases eq_or_ne a b with rfl | hab
  · exact h (by rw [← ha, ← hb])
  · have := add_coord_le_one x hab
    linarith

variable (hL : ∀ h, ∀ s ∈ L h, 1 / 2 < s ∧ s < 2 / 3)
include hL

/-- The levels stay away from the truncation triangles. -/
theorem lt_of_mem_levelSurface {t : T.Tet} {x : stdSimplex ℝ (Fin 4)}
    (hx : x ∈ tetrahedronPart T t (levelSurface T L)) (b : Fin 4) : (x : Fin 4 → ℝ) b < 2 / 3 := by
  rw [tetrahedronPart_levelSurface fun h s hs => by linarith [(hL h s hs).1]] at hx
  obtain ⟨-, a, ha⟩ := hx
  rcases eq_or_ne a b with rfl | hab
  · exact (hL _ _ ha).2
  · linarith [add_coord_le_one x hab, (hL _ _ ha).1]

/-- Each part of the levels is the union of the flat triangles at these levels. -/
theorem tetrahedronPart_levelSurface_eq (t : T.Tet) :
    tetrahedronPart T t (levelSurface T L) =
      ⋃ p : Σ a, L (T.cuspAt t a), {x : stdSimplex ℝ (Fin 4) | (x : Fin 4 → ℝ) p.1 = p.2} := by
  ext x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [tetrahedronPart_levelSurface fun h s hs => by linarith [(hL h s hs).1]] at hx
    obtain ⟨-, a, ha⟩ := hx
    exact mem_iUnion.2 ⟨⟨a, _, ha⟩, rfl⟩
  · obtain ⟨⟨a, s, hs⟩, hx⟩ := mem_iUnion.1 hx
    have ha : (x : Fin 4 → ℝ) a = s := hx
    rw [tetrahedronPart_levelSurface fun h s hs => by linarith [(hL h s hs).1]]
    refine ⟨⟨x.2, fun b _ => ?_⟩, a, ha ▸ hs⟩
    rcases eq_or_ne a b with rfl | hab
    · exact (ha ▸ (hL _ _ hs).2).le
    · linarith [add_coord_le_one x hab, (hL _ _ hs).1]

/-- **Levels near the ideal vertices consist of disjoint normal triangles.** -/
theorem isNormalPieces_levelSurface (t : T.Tet) :
    IsNormalPieces (tetrahedronPart T t (levelSurface T L)) := by
  rw [tetrahedronPart_levelSurface_eq hL]
  refine ⟨range fun p : Σ a, L (T.cuspAt t a) =>
    {x : stdSimplex ℝ (Fin 4) | (x : Fin 4 → ℝ) p.1 = p.2}, finite_range _, ?_, ?_, sUnion_range _⟩
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hne
    exact disjoint_levels (hL _ _ p.2.2).1 (hL _ _ q.2.2).1 fun e => hne
      (congrArg (fun p : Fin 4 × ℝ => {x : stdSimplex ℝ (Fin 4) | (x : Fin 4 → ℝ) p.1 = p.2}) e)
  · rintro _ ⟨p, rfl⟩
    have := hL _ _ p.2.2
    exact (isDiscSeparating_coord_eq p.1 (by linarith) (by linarith)).isNormalDisc
      (Finset.singleton_nonempty p.1) ((by decide : ∀ a : Fin 4, {a} ≠ Finset.univ) p.1)

/-- **Levels near the ideal vertices form a closed surface.** -/
theorem isClosedManifold_levelSurface : TopManifold.IsClosedManifold 2 (levelSurface T L) := by
  obtain ⟨g, hg⟩ := T.exists_tetrahedralGluing
  refine (TetrahedralGluing.Checks.isClosedManifold_of_isNormalSurface (g := g)
    (S := inclusion hg '' levelSurface T L) fun t => ?_).of_homeomorph
    ((isClosedEmbedding_inclusion hg).isEmbedding.homeomorphImage _).symm
  rw [tetrahedronPart_image_inclusion]
  exact isNormalPieces_levelSurface hL t

end ComparisonTheorems.NormalEfficiency
