/-
The weights of a point at the vertices of a triangulation.
-/
import Canon.Lemmas.SpineCalculus.Moves.Pieces

/-!
# The weights of a point at the vertices

In a quasi-regular triangulation a point has at each vertex, a point too, its barycentric
coordinate there in any tetrahedron that contains it. These weights are continuous, and they do
not see the gluing: they tell the coordinates in every tetrahedron. A point common to two
tetrahedra has one smallest face in both, and the two tetrahedra agree on all of that face. A set
of points is a region if it is the union of the tetrahedra with their centres in it.

## Main definitions

* `SpineCalculus.pointWeight`: the weight of a point at a vertex.
* `SpineCalculus.cellsIn`, `SpineCalculus.IsRegion`: the tetrahedra inside a set of points.

## Main results

* `SpineCalculus.pointWeight_tetMap_cornerPoint`: the weights are the coordinates.
* `SpineCalculus.exists_face_of_tetMap_eq`: the common face of two tetrahedra at a common point.
-/

noncomputable section

open Finset TuraevViro

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

open Classical in
/-- The sum of the coordinates of a point of a tetrahedron at its corners at `c`. -/
def cornerWeight (hT : T.IsQuasiRegular) (c : M) (t : T.Tet) (x : stdSimplex ℝ (Fin 4)) : ℝ :=
  ∑ a, if cornerPoint hT t a = c then (x : Fin 4 → ℝ) a else 0

/-- The weight of the point `p` at the vertex `c`. -/
def pointWeight (hT : T.IsQuasiRegular) (p c : M) : ℝ :=
  descend hT (cornerWeight hT c) p

/-- The weight of a point with given coordinates. -/
theorem pointWeight_tetMap (hT : T.IsQuasiRegular) (t : T.Tet) (x : stdSimplex ℝ (Fin 4)) (c : M) :
    pointWeight hT (tetMap hT t x) c = cornerWeight hT c t x := by
  refine descend_tetMap hT (fun f x y hx hy => ?_) t x
  classical
  rw [cornerWeight, cornerWeight]
  rw [← Equiv.sum_comp (T.perm f) fun a =>
    if cornerPoint hT (T.side (f, true)).1 a = c then (y : Fin 4 → ℝ) a else 0]
  refine sum_congr rfl fun a _ => ?_
  have hya : (y : Fin 4 → ℝ) (T.perm f a) = (x : Fin 4 → ℝ) a := by simp [hy]
  rw [hya]
  by_cases h : a = (T.side (f, false)).2
  · simp [h, hx]
  · rw [cornerPoint_perm hT f h]

/-- The weight of a point at a corner of a tetrahedron containing it is its coordinate there. -/
theorem pointWeight_tetMap_cornerPoint (hT : T.IsQuasiRegular) (t : T.Tet)
    (x : stdSimplex ℝ (Fin 4)) (a : Fin 4) :
    pointWeight hT (tetMap hT t x) (cornerPoint hT t a) = (x : Fin 4 → ℝ) a := by
  classical
  rw [pointWeight_tetMap, cornerWeight, Finset.sum_eq_single a]
  · simp
  · exact fun b _ hb => if_neg fun h => hb (cornerPoint_injective hT t h)
  · simp

/-- Where a tetrahedron containing the point has no corner, the point has no weight. -/
theorem pointWeight_tetMap_of_ne (hT : T.IsQuasiRegular) {t : T.Tet} {c : M}
    (h : ∀ a, cornerPoint hT t a ≠ c) (x : stdSimplex ℝ (Fin 4)) :
    pointWeight hT (tetMap hT t x) c = 0 := by
  classical
  rw [pointWeight_tetMap, cornerWeight]
  exact sum_eq_zero fun a _ => if_neg (h a)

/-- The weights of a vertex of the triangulation. -/
theorem pointWeight_cornerPoint (hT : T.IsQuasiRegular) (t : T.Tet) (a : Fin 4) (c : M)
    [Decidable (c = cornerPoint hT t a)] :
    pointWeight hT (cornerPoint hT t a) c = if c = cornerPoint hT t a then 1 else 0 := by
  change pointWeight hT (tetMap hT t ⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩) c = _
  split_ifs with h
  · rw [h, pointWeight_tetMap_cornerPoint]
    exact Pi.single_eq_same (M := fun _ => ℝ) a 1
  · by_cases hb : ∃ b, cornerPoint hT t b = c
    · obtain ⟨b, rfl⟩ := hb
      rw [pointWeight_tetMap_cornerPoint]
      exact Pi.single_eq_of_ne (M := fun _ => ℝ) (fun e : b = a => h (congrArg _ e)) 1
    · exact pointWeight_tetMap_of_ne hT (fun b e => hb ⟨b, e⟩) _

/-- The weights lie between `0` and `1`. -/
theorem pointWeight_mem_Icc (hT : T.IsQuasiRegular) (p c : M) :
    pointWeight hT p c ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨t, x, rfl⟩ := exists_tetMap_eq hT p
  by_cases h : ∃ a, cornerPoint hT t a = c
  · obtain ⟨a, rfl⟩ := h
    rw [pointWeight_tetMap_cornerPoint]
    exact mem_Icc_of_mem_stdSimplex x.2 a
  · rw [pointWeight_tetMap_of_ne hT (fun a e => h ⟨a, e⟩)]
    simp

/-- The weight at a vertex depends continuously on the point. -/
theorem continuous_pointWeight [T2Space M] (hT : T.IsQuasiRegular) (c : M) :
    Continuous fun p => pointWeight hT p c := by
  let q : (Σ _ : T.Tet, stdSimplex ℝ (Fin 4)) → M := fun z => tetMap hT z.1 z.2
  have hq : Continuous q := continuous_sigma fun t => continuous_tetMap hT t
  have hs : Function.Surjective q := fun p =>
    let ⟨t, x, h⟩ := exists_tetMap_eq hT p
    ⟨⟨t, x⟩, h⟩
  rw [(hq.isClosedMap.isQuotientMap hq hs).continuous_iff]
  refine Continuous.congr (continuous_sigma fun t => ?_)
    fun z => (pointWeight_tetMap hT z.1 z.2 c).symm
  refine continuous_finsetSum _ fun a _ => ?_
  dsimp only
  split_ifs
  · exact (continuous_apply a).comp continuous_subtype_val
  · exact continuous_const

/-- Two tetrahedra with a common point share its smallest face with one renaming of the
vertices: they agree on all points supported there. -/
theorem exists_face_of_tetMap_eq (hT : T.IsQuasiRegular) {t u : T.Tet}
    {x y : stdSimplex ℝ (Fin 4)} (h : tetMap hT t x = tetMap hT u y) :
    ∃ σ : Equiv.Perm (Fin 4), y = renamePoint σ x ∧ ∀ z : stdSimplex ℝ (Fin 4),
      (∀ a, (x : Fin 4 → ℝ) a = 0 → (z : Fin 4 → ℝ) a = 0) →
        tetMap hT t z = tetMap hT u (renamePoint σ z) := by
  let S : (Σ t : T.Tet, TuraevViro.truncatedTetrahedron (T.ideal t)) → Prop := fun c =>
    ∃ σ : Equiv.Perm (Fin 4), (c.2 : Fin 4 → ℝ) = (x : Fin 4 → ℝ) ∘ σ.symm ∧
      ∀ z : stdSimplex ℝ (Fin 4), (∀ a, (x : Fin 4 → ℝ) a = 0 → (z : Fin 4 → ℝ) a = 0) →
        tetMap hT t z = tetMap hT c.1 (renamePoint σ z)
  have hS : ∀ p q, GlueStep T.side T.perm T.ideal p q → (S p ↔ S q) := by
    rintro ⟨t₁, p⟩ ⟨t₂, q⟩ ⟨f, h₁, h₀, h₂, hq⟩
    dsimp only at h₁ h₀ h₂ hq
    subst h₁ h₂
    have key : ∀ (σ : Equiv.Perm (Fin 4)), (p : Fin 4 → ℝ) = (x : Fin 4 → ℝ) ∘ σ.symm →
        ∀ z : stdSimplex ℝ (Fin 4), (∀ a, (x : Fin 4 → ℝ) a = 0 → (z : Fin 4 → ℝ) a = 0) →
          tetMap hT (T.side (f, true)).1 (renamePoint (T.perm f * σ) z) =
            tetMap hT (T.side (f, false)).1 (renamePoint σ z) := fun σ hσ z hz => by
      refine tetMap_perm hT f ?_ ?_
      · exact hz _ ((congrFun hσ _).symm.trans h₀)
      · exact (congrArg Subtype.val (renamePoint_renamePoint σ (T.perm f) z)).symm
    constructor
    · rintro ⟨σ, hσ, hz⟩
      exact ⟨T.perm f * σ, by dsimp only; rw [hq, hσ]; rfl,
        fun z hz' => (hz z hz').trans (key σ hσ z hz').symm⟩
    · rintro ⟨σ, hσ, hz⟩
      dsimp only at hσ
      have hσ' : (p : Fin 4 → ℝ) = (x : Fin 4 → ℝ) ∘ ((T.perm f).symm * σ).symm :=
        funext fun c => by
        have := congrFun (hσ.symm.trans hq) (T.perm f c)
        simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
        exact this.symm
      refine ⟨(T.perm f).symm * σ, hσ', fun z hz' => (hz z hz').trans ?_⟩
      rw [← key _ hσ' z hz', show T.perm f * ((T.perm f).symm * σ) = σ by
        rw [← mul_assoc, ← Equiv.Perm.inv_def, mul_inv_cancel, one_mul]]
  obtain ⟨σ, hσ, hz⟩ := (QuotInvariant.iff_of_mk_eq hS (a := ⟨t, simplexPoint hT t x⟩)
    (b := ⟨u, simplexPoint hT u y⟩) (T.homeo.injective h)).1 ⟨1, rfl, fun z _ => rfl⟩
  exact ⟨σ, Subtype.ext hσ, hz⟩

/-- The tetrahedra whose centres lie in `R`. -/
def cellsIn (hT : T.IsQuasiRegular) (R : Set M) : Set T.Tet :=
  {t | tetMap hT t stdSimplex.barycenter ∈ R}

/-- The set `R` is the union of the tetrahedra whose centres it contains. -/
def IsRegion (hT : T.IsQuasiRegular) (R : Set M) : Prop :=
  ⋃ t ∈ cellsIn hT R, Set.range (tetMap hT t) = R

/-- All points of a tetrahedron inside a region lie in it. -/
theorem IsRegion.tetMap_mem {hT : T.IsQuasiRegular} {R : Set M} (h : IsRegion hT R) {t : T.Tet}
    (ht : t ∈ cellsIn hT R) (x : stdSimplex ℝ (Fin 4)) : tetMap hT t x ∈ R := by
  rw [← h]
  exact Set.mem_biUnion ht (Set.mem_range_self x)

/-- A point of a region has coordinates in a tetrahedron inside it. -/
theorem IsRegion.exists_tetMap_eq {hT : T.IsQuasiRegular} {R : Set M} (h : IsRegion hT R) {p : M}
    (hp : p ∈ R) : ∃ t ∈ cellsIn hT R, ∃ x, tetMap hT t x = p := by
  rw [← h] at hp
  obtain ⟨t, ht, x, hx⟩ := Set.mem_iUnion₂.1 hp
  exact ⟨t, ht, x, hx⟩

/-- A region is compact. -/
theorem IsRegion.isCompact {hT : T.IsQuasiRegular} {R : Set M} (h : IsRegion hT R) :
    IsCompact R := by
  rw [← h]
  exact (Set.toFinite _).isCompact_biUnion fun t _ => isCompact_range (continuous_tetMap hT t)

/-- The tetrahedra in a set form a region, and they are the ones inside it. -/
theorem cellsIn_biUnion_range (hT : T.IsQuasiRegular) (D : Set T.Tet) :
    cellsIn hT (⋃ t ∈ D, Set.range (tetMap hT t)) = D := by
  ext t
  refine ⟨fun h => ?_, fun h => Set.mem_biUnion h (Set.mem_range_self _)⟩
  obtain ⟨u, hu, y, hy⟩ := Set.mem_iUnion₂.1 h
  exact (eq_of_tetMap_eq_of_forall_ne_zero hT (renamePoint_barycenter_ne_zero 1) hy.symm).1 ▸ hu

/-- The union of some tetrahedra is a region. -/
theorem isRegion_biUnion_range (hT : T.IsQuasiRegular) (D : Set T.Tet) :
    IsRegion hT (⋃ t ∈ D, Set.range (tetMap hT t)) := by
  rw [IsRegion, cellsIn_biUnion_range]

end SpineCalculus
