/-
Normal surfaces with equal coordinates correspond under maps of the truncated tetrahedra.
-/
import Canon.Lemmas.NormalEfficiency.BoundarySurface
import Canon.Lemmas.NormalEfficiency.CompatibleMaps
import Canon.Lemmas.NormalEfficiency.TetrahedronPart

/-!
# Maps of the truncated tetrahedra

Two normal surfaces in a triangulated space with equally many discs of each type correspond under
face-preserving homeomorphisms of the tetrahedra which agree on glued faces and keep the truncation
triangles: these triangles are counted among the discs of both surfaces.

## Main results

* `ComparisonTheorems.NormalEfficiency.exists_truncated_maps`
-/

open Set TuraevViro NormalSurface TetrahedralGluing

namespace ComparisonTheorems.NormalEfficiency

/-- The corner cut off at a level is a connected set, and it is dense in the closed corner. -/
theorem corner_topology (a : Fin 4) {r : ℝ} (hr : r < 1) :
    IsPreconnected {y : stdSimplex ℝ (Fin 4) | r < (y : Fin 4 → ℝ) a} ∧
      {y : stdSimplex ℝ (Fin 4) | r ≤ (y : Fin 4 → ℝ) a} ⊆
        closure {y | r < (y : Fin 4 → ℝ) a} := by
  let f (y : stdSimplex ℝ (Fin 4)) (s : unitInterval) : stdSimplex ℝ (Fin 4) :=
    ⟨(1 - (s : ℝ)) • (y : Fin 4 → ℝ) + (s : ℝ) • Pi.single a 1, convex_stdSimplex ℝ (Fin 4) y.2
      (single_mem_stdSimplex ℝ a) (by linarith [s.2.2]) s.2.1 (by ring)⟩
  have hf : ∀ y, Continuous (f y) := fun y => Continuous.subtype_mk (by fun_prop) _
  have hfa : ∀ y s, (f y s : Fin 4 → ℝ) a = (1 - s) * (y : Fin 4 → ℝ) a + s := fun y s => by
    show (1 - (s : ℝ)) * (y : Fin 4 → ℝ) a + s * (Pi.single a 1 : Fin 4 → ℝ) a = _
    rw [Pi.single_eq_same, mul_one]
  have hf0 : ∀ y, f y 0 = y := fun y => Subtype.ext (by simp [f]; rfl)
  have hf1 : ∀ y, f y 1 = cornerPoint a := fun y => Subtype.ext (by simp [f, cornerPoint])
  refine ⟨isPreconnected_of_forall (cornerPoint a) fun y hy => ⟨range (f y), ?_, ⟨1, hf1 y⟩,
    ⟨0, hf0 y⟩, isPreconnected_range (hf y)⟩, fun y hy => ?_⟩
  · rintro _ ⟨s, rfl⟩
    show r < (f y s : Fin 4 → ℝ) a
    rw [hfa]
    have hy : r < (y : Fin 4 → ℝ) a := hy
    linarith [mul_nonneg s.2.1 (sub_nonneg.2 (coord_le_one y a))]
  · have h0 : (0 : unitInterval) ∈ closure (Ioi 0) :=
      (closure_Ioi' (a := (0 : unitInterval)) ⟨1, show (0 : unitInterval) < 1 from
        zero_lt_one⟩).ge (mem_Ici.2 le_rfl)
    rw [← hf0 y]
    refine map_mem_closure (hf y) h0 fun s hs => ?_
    show r < (f y s : Fin 4 → ℝ) a
    rw [hfa]
    have hy : r ≤ (y : Fin 4 → ℝ) a := hy
    have hs : (0 : ℝ) < s := hs
    nlinarith [s.2.2]

variable {I : Fin 4 → Prop} {P P' : Set (stdSimplex ℝ (Fin 4))}

/-- A face-preserving map that keeps the triangles at a level, among other discs below it, maps the
corners above it into themselves. -/
theorem lt_apply_of_lt {φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)} (hφ : IsFacePreserving φ)
    {r : ℝ} (hr : 1 / 2 ≤ r) (hr1 : r < 1) (hP : ∀ y ∈ P, ∀ a, I a → (y : Fin 4 → ℝ) a < r)
    (h : φ '' (P ∪ {y | ∃ a, I a ∧ (y : Fin 4 → ℝ) a = r}) =
      P' ∪ {y | ∃ a, I a ∧ (y : Fin 4 → ℝ) a = r}) {a : Fin 4} (ha : I a)
    {y : stdSimplex ℝ (Fin 4)} (hy : r < (y : Fin 4 → ℝ) a) : r < (φ y : Fin 4 → ℝ) a := by
  have hU := ((corner_topology a hr1).1.image φ φ.continuous.continuousOn).image
    (fun z => (z : Fin 4 → ℝ) a) ((continuous_apply a).comp continuous_subtype_val).continuousOn
  by_contra hle
  obtain ⟨_, ⟨z, hz, rfl⟩, hza⟩ := hU.ordConnected.out ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    ⟨_, ⟨cornerPoint a, by simpa [cornerPoint] using hr1, rfl⟩, rfl⟩
    ⟨not_lt.1 hle, by
      rw [hφ.apply_cornerPoint]; simpa [cornerPoint] using hr1.le⟩
  have hz : r < (z : Fin 4 → ℝ) a := hz
  obtain hzP | ⟨b, -, hb⟩ := φ.injective.mem_set_image.1 (h.ge (.inr ⟨a, ha, hza⟩))
  · exact (hP z hzP a ha).not_gt hz
  · rcases eq_or_ne a b with rfl | hab
    · exact hz.ne' hb
    · linarith [add_coord_le_one z hab]

/-- **Such a map keeps the triangles at the level and maps the discs below it onto each other.** -/
theorem apply_eq_iff_and_image_eq {φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)}
    (hφ : IsFacePreserving φ) {r : ℝ} (hr : 1 / 2 ≤ r) (hr1 : r < 1)
    (hP : ∀ y ∈ P, ∀ a, I a → (y : Fin 4 → ℝ) a < r)
    (hP' : ∀ y ∈ P', ∀ a, I a → (y : Fin 4 → ℝ) a < r)
    (h : φ '' (P ∪ {y | ∃ a, I a ∧ (y : Fin 4 → ℝ) a = r}) =
      P' ∪ {y | ∃ a, I a ∧ (y : Fin 4 → ℝ) a = r}) :
    (∀ y a, I a → ((φ y : Fin 4 → ℝ) a = r ↔ (y : Fin 4 → ℝ) a = r)) ∧ φ '' P = P' := by
  have hs : IsFacePreserving φ.symm := fun y a => by
    rw [← hφ, φ.apply_symm_apply]
  have h' : φ.symm '' (P' ∪ {y | ∃ a, I a ∧ (y : Fin 4 → ℝ) a = r}) =
      P ∪ {y | ∃ a, I a ∧ (y : Fin 4 → ℝ) a = r} := by
    rw [← h, image_image]
    simp
  have hlt : ∀ y a, I a → (r < (φ y : Fin 4 → ℝ) a ↔ r < (y : Fin 4 → ℝ) a) := fun y a ha =>
    ⟨fun hy => by simpa using lt_apply_of_lt hs hr hr1 hP' h' ha hy,
      lt_apply_of_lt hφ hr hr1 hP h ha⟩
  have hle : ∀ {φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)} {a},
      (∀ y : stdSimplex ℝ (Fin 4), r < (y : Fin 4 → ℝ) a → r < (φ y : Fin 4 → ℝ) a) →
        ∀ y : stdSimplex ℝ (Fin 4), r ≤ (y : Fin 4 → ℝ) a → r ≤ (φ y : Fin 4 → ℝ) a :=
    fun {φ a} hφ y hy => by
      have hcl : IsClosed {y : stdSimplex ℝ (Fin 4) | r ≤ (y : Fin 4 → ℝ) a} :=
        isClosed_le continuous_const ((continuous_apply a).comp continuous_subtype_val)
      have hy' := (corner_topology a hr1).2 hy
      have hm : φ y ∈ closure {y : stdSimplex ℝ (Fin 4) | r < (y : Fin 4 → ℝ) a} :=
        map_mem_closure φ.continuous hy' hφ
      exact hcl.closure_subset_iff.2 (fun z (hz : r < (z : Fin 4 → ℝ) a) => hz.le) hm
  have heq : ∀ y a, I a → ((φ y : Fin 4 → ℝ) a = r ↔ (y : Fin 4 → ℝ) a = r) := fun y a ha => by
    have h1 := hle (φ := φ) (fun y => (hlt y a ha).2) y
    have h2 := hle (φ := φ.symm) (a := a) (fun y hy => by
      rwa [← hlt _ a ha, φ.apply_symm_apply]) (φ y)
    rw [φ.symm_apply_apply] at h2
    exact ⟨fun e => le_antisymm (not_lt.1 fun hy => ((hlt y a ha).2 hy).ne' e) (h2 e.ge),
      fun e => le_antisymm (not_lt.1 fun hy => ((hlt y a ha).1 hy).ne' e) (h1 e.ge)⟩
  refine ⟨heq, ?_⟩
  ext z
  obtain ⟨y, rfl⟩ := φ.surjective z
  rw [φ.injective.mem_set_image]
  have hL : (∃ a, I a ∧ (φ y : Fin 4 → ℝ) a = r) ↔ ∃ a, I a ∧ (y : Fin 4 → ℝ) a = r :=
    exists_congr fun a => and_congr_right fun ha => heq y a ha
  have hU : φ y ∈ P' ∨ (∃ a, I a ∧ (φ y : Fin 4 → ℝ) a = r) ↔
      y ∈ P ∨ ∃ a, I a ∧ (y : Fin 4 → ℝ) a = r :=
    (iff_of_eq (congrArg (φ y ∈ ·) h)).symm.trans φ.injective.mem_set_image
  exact ⟨fun hy => (hU.2 (.inl hy)).resolve_right fun h =>
      let ⟨a, ha, e⟩ := hL.1 h
      (hP y hy a ha).ne e,
    fun hy => (hU.1 (.inl hy)).resolve_right fun h =>
      let ⟨a, ha, e⟩ := hL.2 h
      (hP' _ hy a ha).ne e⟩

/-- The coordinates of a union of disjoint surfaces are the sums. -/
theorem hasPieceCoordinates_union {τ : Type} {g : TetrahedralGluing τ} {S S' : Set g.space}
    {x x' : τ × Fin 10 → ℕ} (h : g.HasPieceCoordinates S x) (h' : g.HasPieceCoordinates S' x')
    (hd : Disjoint S S') : g.HasPieceCoordinates (S ∪ S') (x + x') := fun t => by
  obtain ⟨D, hD, hdD, hpart⟩ := h t
  obtain ⟨D', hD', hdD', hpart'⟩ := h' t
  let E : (Σ k : Fin 10, Fin (x (t, k) + x' (t, k))) → Set (stdSimplex ℝ (Fin 4)) := fun p =>
    Fin.addCases (fun i => D ⟨p.1, i⟩) (fun i => D' ⟨p.1, i⟩) p.2
  have hl : ∀ k i, E ⟨k, Fin.castAdd _ i⟩ = D ⟨k, i⟩ := fun k i => Fin.addCases_left i
  have hr : ∀ k i, E ⟨k, Fin.natAdd _ i⟩ = D' ⟨k, i⟩ := fun k i => Fin.addCases_right i
  have hdis : ∀ p q, Disjoint (D p) (D' q) := fun p q =>
    (hd.preimage fun y => Quot.mk g.Glued ⟨t, y⟩).mono ((subset_iUnion D p).trans hpart.ge)
      ((subset_iUnion D' q).trans hpart'.ge)
  refine ⟨E, ?_, ?_, ?_⟩
  · rintro ⟨k, i⟩
    induction i using Fin.addCases with
    | left i => exact (hl k i).symm ▸ hD ⟨k, i⟩
    | right i => exact (hr k i).symm ▸ hD' ⟨k, i⟩
  · rintro ⟨k, i⟩ ⟨l, j⟩ hne
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        show Disjoint (E _) (E _)
        rw [hl, hl]
        refine hdD fun e => hne ?_
        cases e
        rfl
      | right j =>
        show Disjoint (E _) (E _)
        rw [hl, hr]
        exact hdis _ _
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        show Disjoint (E _) (E _)
        rw [hr, hl]
        exact (hdis _ _).symm
      | right j =>
        show Disjoint (E _) (E _)
        rw [hr, hr]
        refine hdD' fun e => hne ?_
        cases e
        rfl
  · have hU : g.tetrahedronPart t (S ∪ S') = (⋃ p, D p) ∪ ⋃ p, D' p :=
      congrArg₂ (· ∪ ·) hpart hpart'
    rw [hU]
    refine subset_antisymm (union_subset ?_ ?_) (iUnion_subset ?_)
    · exact iUnion_subset fun ⟨k, i⟩ => (hl k i).symm.subset.trans (subset_iUnion E _)
    · exact iUnion_subset fun ⟨k, i⟩ => (hr k i).symm.subset.trans (subset_iUnion E _)
    · rintro ⟨k, i⟩
      induction i using Fin.addCases with
      | left i => exact (hl k i).subset.trans (subset_union_of_subset_left (subset_iUnion D _) _)
      | right i => exact (hr k i).subset.trans (subset_union_of_subset_right (subset_iUnion D' _) _)

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {g : TetrahedralGluing T.Tet}

/-- **Normal surfaces with equal coordinates correspond under maps of the truncated tetrahedra**
which agree on glued faces and keep the faces and the truncation triangles. -/
theorem exists_truncated_maps (hg : T.HasSamePairings g) {S S' : Set M} {x : T.Tet × Fin 10 → ℕ}
    (hS : ∀ t, ∀ y ∈ tetrahedronPart T t S, ∀ a, T.ideal t a → (y : Fin 4 → ℝ) a < 2 / 3)
    (hS' : ∀ t, ∀ y ∈ tetrahedronPart T t S', ∀ a, T.ideal t a → (y : Fin 4 → ℝ) a < 2 / 3)
    (h : g.HasPieceCoordinates (inclusion hg '' S) x)
    (h' : g.HasPieceCoordinates (inclusion hg '' S') x) :
    ∃ φ : T.Tet → stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4), (∀ t, IsFacePreserving (φ t)) ∧
      (∀ t a, ∀ y : stdSimplex ℝ (Fin 4), (y : Fin 4 → ℝ) a = 0 →
        φ (g.partner (t, a)).1 (permPoint (g.vertexMap (t, a)) y) =
          permPoint (g.vertexMap (t, a)) (φ t y)) ∧
      (∀ t y a, T.ideal t a → ((φ t y : Fin 4 → ℝ) a = 2 / 3 ↔ (y : Fin 4 → ℝ) a = 2 / 3)) ∧
        ∀ t, φ t '' tetrahedronPart T t S = tetrahedronPart T t S' := by
  have hL : g.IsNormalSurface (inclusion hg '' T.truncationSurface) := fun t => by
    rw [tetrahedronPart_image_inclusion]
    exact isNormalPieces_truncationSurface t
  obtain ⟨N, hN, -⟩ := GluedTetrahedra.NormalSurface.existsUnique_hasPieceCoordinates hg hL
  have hpart : ∀ (S : Set M) t, g.tetrahedronPart t
      (inclusion hg '' S ∪ inclusion hg '' T.truncationSurface) = tetrahedronPart T t S ∪
        {y | ∃ a, T.ideal t a ∧ (y : Fin 4 → ℝ) a = 2 / 3} := fun S t => by
    refine congrArg₂ (· ∪ ·) (tetrahedronPart_image_inclusion hg t S)
      ((tetrahedronPart_image_inclusion hg t _).trans (Set.ext fun y => ?_))
    refine ⟨fun ⟨hy, hm⟩ => (mem_truncationSurface_iff_exists t ⟨y, hy⟩).1 hm,
      fun ⟨a, ha, e⟩ => ?_⟩
    have hy : (y : Fin 4 → ℝ) ∈ TuraevViro.truncatedTetrahedron (T.ideal t) := ⟨y.2, fun b _ => by
      rcases eq_or_ne a b with rfl | hab
      · exact e.le
      · linarith [add_coord_le_one y hab]⟩
    exact ⟨hy, (mem_truncationSurface_iff_exists t ⟨y, hy⟩).2 ⟨a, ha, e⟩⟩
  have hdis : ∀ {S : Set M}, (∀ t, ∀ y ∈ tetrahedronPart T t S, ∀ a, T.ideal t a →
      (y : Fin 4 → ℝ) a < 2 / 3) →
        Disjoint (inclusion hg '' S) (inclusion hg '' T.truncationSurface) :=
    fun hS => disjoint_image_of_injective (isClosedEmbedding_inclusion hg).injective
      (Set.disjoint_left.2 fun m hm hm' => by
        obtain ⟨t, y, rfl⟩ := exists_homeo_mk_eq T m
        obtain ⟨a, ha, e⟩ := (mem_truncationSurface_iff_exists t y).1 hm'
        exact (hS t ⟨y, y.2.1⟩ ⟨y.2, hm⟩ a ha).ne e)
  obtain ⟨φ, hφ, hcomp, hU⟩ := exists_compatible_maps (hasPieceCoordinates_union h hN (hdis hS))
    (hasPieceCoordinates_union h' hN (hdis hS'))
  have key := fun t => apply_eq_iff_and_image_eq (hφ t) (by norm_num) (by norm_num) (hS t) (hS' t)
    ((hpart S t) ▸ (hpart S' t) ▸ hU t)
  exact ⟨φ, hφ, hcomp, fun t => (key t).1, fun t => (key t).2⟩

end ComparisonTheorems.NormalEfficiency
