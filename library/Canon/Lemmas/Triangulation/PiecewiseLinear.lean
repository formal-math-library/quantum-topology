/-
Piecewise-linearly equivalent triangulations: an equivalence relation, renumbered vertices,
and two triangulations of the unit interval that are not equivalent.
-/
import Canon.Lemmas.Triangulation.Interval
import Canon.Triangulation.PiecewiseLinear
import Mathlib.Combinatorics.Pigeonhole

/-!
# Piecewise-linearly equivalent triangulations

* `TriangulationB.IsPLEquivalent.refl`, `TriangulationB.IsPLEquivalent.symm`,
  `TriangulationB.IsPLEquivalent.trans`: the relation is an equivalence relation.
* `TriangulationB.IsPLEquivalent.exists_finset`: the transition map agrees at every point with
  one of finitely many affine maps.
* `TriangulationB.reindex`, `TriangulationB.isPLEquivalent_reindex`: the triangulation with its
  vertices renumbered by a permutation is equivalent to the triangulation.
* `TriangulationB.edgeHomeomorph`: the homeomorphism `(1 - t, t) ↦ t` from the edge onto the
  unit interval.
* `TriangulationB.not_isPLEquivalent_edge_sq`: the triangulations of the unit interval by one
  edge through `(1 - t, t) ↦ t` and through `(1 - t, t) ↦ t ^ 2` are not equivalent.
-/

open AbstractSimplicialComplex

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X]

/-- A triangulation is piecewise-linearly equivalent to itself. -/
theorem IsPLEquivalent.refl (T : TriangulationB X) : T.IsPLEquivalent T :=
  ⟨⟨Unit, inferInstance, fun _ => Set.univ, fun _ => AffineMap.id ℝ _, fun _ => convex_univ,
      fun _ => ⟨(), Set.mem_univ _⟩, fun _ x _ => by simp⟩,
    ⟨Unit, inferInstance, fun _ => Set.univ, fun _ => AffineMap.id ℝ _, fun _ => convex_univ,
      fun _ => ⟨(), Set.mem_univ _⟩, fun _ x _ => by simp⟩⟩

/-- Piecewise-linear equivalence of triangulations is symmetric. -/
theorem IsPLEquivalent.symm {T T' : TriangulationB X} (h : T.IsPLEquivalent T') :
    T'.IsPLEquivalent T :=
  ⟨h.2, h.1⟩

/-- Piecewise-linear equivalence of triangulations is transitive: on the part of a convex
piece of the first map that the map carries into a convex piece of the second, the composite
is the composite of the two affine maps. -/
theorem IsPLEquivalent.trans {T T' T'' : TriangulationB X} (h : T.IsPLEquivalent T')
    (h' : T'.IsPLEquivalent T'') : T.IsPLEquivalent T'' := by
  have key : ∀ {T₁ T₂ T₃ : TriangulationB X},
      (∃ (ι : Type) (_ : Finite ι) (P : ι → Set (Fin T₁.numVertices → ℝ))
        (a : ι → (Fin T₁.numVertices → ℝ) →ᵃ[ℝ] (Fin T₂.numVertices → ℝ)),
        (∀ j, Convex ℝ (P j)) ∧
          (∀ x : T₁.complex.stdRealization, ∃ j, (x : Fin T₁.numVertices → ℝ) ∈ P j) ∧
          ∀ (j : ι) (x : T₁.complex.stdRealization), (x : Fin T₁.numVertices → ℝ) ∈ P j →
            (T₂.toHomeomorph.symm (T₁.toHomeomorph x) : Fin T₂.numVertices → ℝ) = a j x) →
      (∃ (ι : Type) (_ : Finite ι) (P : ι → Set (Fin T₂.numVertices → ℝ))
        (a : ι → (Fin T₂.numVertices → ℝ) →ᵃ[ℝ] (Fin T₃.numVertices → ℝ)),
        (∀ j, Convex ℝ (P j)) ∧
          (∀ x : T₂.complex.stdRealization, ∃ j, (x : Fin T₂.numVertices → ℝ) ∈ P j) ∧
          ∀ (j : ι) (x : T₂.complex.stdRealization), (x : Fin T₂.numVertices → ℝ) ∈ P j →
            (T₃.toHomeomorph.symm (T₂.toHomeomorph x) : Fin T₃.numVertices → ℝ) = a j x) →
      ∃ (ι : Type) (_ : Finite ι) (P : ι → Set (Fin T₁.numVertices → ℝ))
        (a : ι → (Fin T₁.numVertices → ℝ) →ᵃ[ℝ] (Fin T₃.numVertices → ℝ)),
        (∀ j, Convex ℝ (P j)) ∧
          (∀ x : T₁.complex.stdRealization, ∃ j, (x : Fin T₁.numVertices → ℝ) ∈ P j) ∧
          ∀ (j : ι) (x : T₁.complex.stdRealization), (x : Fin T₁.numVertices → ℝ) ∈ P j →
            (T₃.toHomeomorph.symm (T₁.toHomeomorph x) : Fin T₃.numVertices → ℝ) = a j x := by
    rintro T₁ T₂ T₃ ⟨ι, hι, P, a, hP, hcov, hag⟩ ⟨ι', hι', P', a', hP', hcov', hag'⟩
    refine ⟨ι × ι', inferInstance, fun p => P p.1 ∩ a p.1 ⁻¹' P' p.2,
      fun p => (a' p.2).comp (a p.1),
      fun p => (hP p.1).inter ((hP' p.2).affine_preimage (a p.1)), fun x => ?_, ?_⟩
    · obtain ⟨j, hj⟩ := hcov x
      obtain ⟨l, hl⟩ := hcov' (T₂.toHomeomorph.symm (T₁.toHomeomorph x))
      exact ⟨(j, l), hj, by rw [Set.mem_preimage, ← hag j x hj]; exact hl⟩
    · rintro ⟨j, l⟩ x ⟨hj, hl⟩
      have h1 := hag j x hj
      rw [Set.mem_preimage, ← h1] at hl
      have h2 := hag' l _ hl
      rw [Homeomorph.apply_symm_apply] at h2
      rw [h2, AffineMap.comp_apply, h1]
  exact ⟨key h.1 h'.1, key h'.2 h.2⟩

/-- The transition map of piecewise-linearly equivalent triangulations agrees at every point
with one of finitely many affine maps. -/
theorem IsPLEquivalent.exists_finset {T T' : TriangulationB X} (h : T.IsPLEquivalent T') :
    ∃ A : Finset ((Fin T.numVertices → ℝ) →ᵃ[ℝ] (Fin T'.numVertices → ℝ)),
      ∀ x, ∃ a ∈ A,
        (T'.toHomeomorph.symm (T.toHomeomorph x) : Fin T'.numVertices → ℝ) = a x := by
  classical
  obtain ⟨⟨ι, hι, P, a, -, hcov, hag⟩, -⟩ := h
  have := Fintype.ofFinite ι
  exact ⟨Finset.univ.image a, fun x =>
    let ⟨j, hj⟩ := hcov x
    ⟨a j, Finset.mem_image_of_mem a (Finset.mem_univ j), hag j x hj⟩⟩

/-- Renumbering the coordinates by a permutation `σ` carries the closed face spanned by `s` to
the closed face spanned by the vertices that `σ` sends into `s`. -/
theorem comp_mem_closedFace {n : ℕ} (σ : Equiv.Perm (Fin n)) {s : Finset (Fin n)}
    {x : Fin n → ℝ} (hx : x ∈ closedFace s) :
    x ∘ σ ∈ closedFace (s.map σ.symm.toEmbedding) := by
  refine ⟨⟨fun i => hx.1.1 (σ i), ?_⟩, fun i hi => hx.2 (σ i) fun h => hi ?_⟩
  · rw [← hx.1.2]
    exact Equiv.sum_comp σ x
  · exact Finset.mem_map.2 ⟨σ i, h, σ.symm_apply_apply i⟩

/-- Renumbering the coordinates carries the realisation of the renumbered family of faces into
the realisation of the family. -/
theorem comp_mem_iUnion_closedFace {n : ℕ} (F : Set (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    {x : Fin n → ℝ}
    (hx : x ∈ ⋃ s ∈ {s : Finset (Fin n) | s.map σ.symm.toEmbedding ∈ F}, closedFace s) :
    x ∘ σ ∈ ⋃ s ∈ F, closedFace s := by
  obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.1 hx
  exact Set.mem_iUnion₂.2 ⟨_, hs, comp_mem_closedFace σ hxs⟩

/-- Renumbering the coordinates backwards carries the realisation of a family of faces into
the realisation of the renumbered family. -/
theorem comp_symm_mem_iUnion_closedFace {n : ℕ} (F : Set (Finset (Fin n)))
    (σ : Equiv.Perm (Fin n)) {x : Fin n → ℝ} (hx : x ∈ ⋃ s ∈ F, closedFace s) :
    x ∘ σ.symm ∈ ⋃ s ∈ {s : Finset (Fin n) | s.map σ.symm.toEmbedding ∈ F}, closedFace s := by
  obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.1 hx
  refine Set.mem_iUnion₂.2 ⟨s.map σ.toEmbedding, ?_, ?_⟩
  · show (s.map σ.toEmbedding).map σ.symm.toEmbedding ∈ F
    rw [Finset.map_map]
    simpa using hs
  · have := comp_mem_closedFace σ.symm hxs
    simpa using this

/-- The renumbering of the coordinates by a permutation `σ`, as a homeomorphism from the
realisation of the renumbered family of faces onto the realisation of the family. -/
noncomputable def reindexHomeomorph {n : ℕ} (F : Set (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) :
    ↥(⋃ s ∈ {s : Finset (Fin n) | s.map σ.symm.toEmbedding ∈ F}, closedFace s) ≃ₜ
      ↥(⋃ s ∈ F, closedFace s) where
  toFun x := ⟨(x : Fin n → ℝ) ∘ σ, comp_mem_iUnion_closedFace F σ x.2⟩
  invFun y := ⟨(y : Fin n → ℝ) ∘ σ.symm, comp_symm_mem_iUnion_closedFace F σ y.2⟩
  left_inv x := Subtype.ext (funext fun i => by simp)
  right_inv y := Subtype.ext (funext fun i => by simp)
  continuous_toFun := Continuous.subtype_mk
    (f := fun x : ↥(⋃ s ∈ {s : Finset (Fin n) | s.map σ.symm.toEmbedding ∈ F}, closedFace s) =>
      (x : Fin n → ℝ) ∘ σ)
    (continuous_pi fun i => (continuous_apply (σ i)).comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    (f := fun y : ↥(⋃ s ∈ F, closedFace s) => (y : Fin n → ℝ) ∘ σ.symm)
    (continuous_pi fun i => (continuous_apply (σ.symm i)).comp continuous_subtype_val) _

/-- The triangulation `T` with its vertices renumbered by the permutation `σ`: the vertex `v`
of `T` becomes the vertex `σ v`, and the homeomorphism is that of `T` after the renumbering of
the coordinates. -/
noncomputable def reindex (T : TriangulationB X) (σ : Equiv.Perm (Fin T.numVertices)) :
    TriangulationB X where
  numVertices := T.numVertices
  faces := {s | s.map σ.symm.toEmbedding ∈ T.faces}
  nonempty_of_mem s hs :=
    (Finset.map_nonempty (f := σ.symm.toEmbedding)).1 (T.nonempty_of_mem _ hs)
  down_closed s hs t hts ht :=
    T.down_closed _ hs _ (Finset.map_subset_map.2 hts) (Finset.map_nonempty.2 ht)
  singleton_mem v := by
    show ({v} : Finset _).map σ.symm.toEmbedding ∈ T.faces
    rw [Finset.map_singleton]
    exact T.singleton_mem _
  toHomeomorph := (reindexHomeomorph T.faces σ).trans T.toHomeomorph

/-- Renumbering the vertices does not change the piecewise-linear structure: the transition
homeomorphism is the renumbering of the coordinates, a linear map. -/
theorem isPLEquivalent_reindex (T : TriangulationB X) (σ : Equiv.Perm (Fin T.numVertices)) :
    (T.reindex σ).IsPLEquivalent T := by
  refine ⟨⟨Unit, inferInstance, fun _ => Set.univ,
      fun _ => ((LinearMap.funLeft ℝ ℝ σ).toAffineMap :
        (Fin T.numVertices → ℝ) →ᵃ[ℝ] (Fin T.numVertices → ℝ)),
      fun _ => convex_univ, fun _ => ⟨(), Set.mem_univ _⟩, fun _ x _ => ?_⟩,
    ⟨Unit, inferInstance, fun _ => Set.univ,
      fun _ => ((LinearMap.funLeft ℝ ℝ σ.symm).toAffineMap :
        (Fin T.numVertices → ℝ) →ᵃ[ℝ] (Fin T.numVertices → ℝ)),
      fun _ => convex_univ, fun _ => ⟨(), Set.mem_univ _⟩, fun _ x _ => ?_⟩⟩
  · have h : (T.reindex σ).toHomeomorph x = T.toHomeomorph (reindexHomeomorph T.faces σ x) := rfl
    rw [h, Homeomorph.symm_apply_apply]
    rfl
  · have h : (T.reindex σ).toHomeomorph.symm (T.toHomeomorph x) =
        (reindexHomeomorph T.faces σ).symm (T.toHomeomorph.symm (T.toHomeomorph x)) := rfl
    rw [h, Homeomorph.symm_apply_apply]
    rfl

/-- The homeomorphism from the edge onto the unit interval that sends the point with
barycentric coordinates `(1 - t, t)` to `t`. -/
noncomputable def edgeHomeomorph :
    (⊤ : AbstractSimplicialComplex (Fin 2)).stdRealization ≃ₜ unitInterval :=
  (Homeomorph.setCongr realization_top).trans stdSimplexHomeomorphUnitInterval

/-- The homeomorphism from the edge onto the unit interval reads the second barycentric
coordinate. -/
theorem coe_edgeHomeomorph (y : (⊤ : AbstractSimplicialComplex (Fin 2)).stdRealization) :
    (edgeHomeomorph y : ℝ) = (y : Fin 2 → ℝ) 1 :=
  rfl

/-- The point of the edge over the point `t` of the unit interval lies at the parameter `t`
of the segment from the first vertex to the second. -/
theorem edgeHomeomorph_symm_apply (t : unitInterval) :
    ((edgeHomeomorph.symm t : (⊤ : AbstractSimplicialComplex (Fin 2)).stdRealization) :
      Fin 2 → ℝ) =
      AffineMap.lineMap (k := ℝ) (Pi.single 0 1 : Fin 2 → ℝ) (Pi.single 1 1 : Fin 2 → ℝ)
        (t : ℝ) := by
  have h1 : ((edgeHomeomorph.symm t : (⊤ : AbstractSimplicialComplex (Fin 2)).stdRealization) :
      Fin 2 → ℝ) 1 = t := by
    rw [← coe_edgeHomeomorph, Homeomorph.apply_symm_apply]
  have hmem : ((edgeHomeomorph.symm t : (⊤ : AbstractSimplicialComplex (Fin 2)).stdRealization) :
      Fin 2 → ℝ) ∈ stdSimplex ℝ (Fin 2) :=
    (Set.ext_iff.1 realization_top _).1 (edgeHomeomorph.symm t).2
  have hsum := hmem.2
  rw [Fin.sum_univ_two, h1] at hsum
  funext i
  fin_cases i
  · simp [AffineMap.lineMap_apply]
    linarith
  · simp [AffineMap.lineMap_apply, h1]

/-- The two triangulations of the unit interval by one edge, through `(1 - t, t) ↦ t` and
through `(1 - t, t) ↦ t ^ 2`, are not piecewise-linearly equivalent: the map between the
realisations is the square root of the second coordinate, and a square root agrees with no
affine function at three points. -/
theorem not_isPLEquivalent_edge_sq :
    ¬ (TriangulationB.ofHomeomorph ⊤ edgeHomeomorph).IsPLEquivalent
      (TriangulationB.ofHomeomorph ⊤ (edgeHomeomorph.trans unitInterval.sqHomeomorph)) := by
  classical
  intro h
  obtain ⟨A, hA⟩ := h.exists_finset
  -- the points `u i = 1 / (i + 1)` of the unit interval
  let u : ℕ → unitInterval := fun i =>
    ⟨1 / ((i : ℝ) + 1), by positivity, by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]⟩
  have hu : ∀ i j, (u i : ℝ) = u j → i = j := by
    intro i j h
    have h' : (1 : ℝ) / ((i : ℝ) + 1) = 1 / ((j : ℝ) + 1) := h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h'
    have : (i : ℝ) = j := by linarith
    exact_mod_cast this
  -- over each of them one of the affine maps takes the value of the square root
  have key : ∀ i : ℕ, ∃ a ∈ A, (u i : ℝ) =
      (a (Pi.single 0 1 : Fin 2 → ℝ) : Fin 2 → ℝ) 1 +
        (u i : ℝ) ^ 2 * ((a (Pi.single 1 1 : Fin 2 → ℝ) : Fin 2 → ℝ) 1 -
          (a (Pi.single 0 1 : Fin 2 → ℝ) : Fin 2 → ℝ) 1) := by
    intro i
    obtain ⟨a, ha, hax⟩ := hA (edgeHomeomorph.symm (unitInterval.sqHomeomorph (u i)))
    refine ⟨a, ha, ?_⟩
    have h1 : (TriangulationB.ofHomeomorph ⊤
        (edgeHomeomorph.trans unitInterval.sqHomeomorph)).toHomeomorph.symm
          ((TriangulationB.ofHomeomorph ⊤ edgeHomeomorph).toHomeomorph
            (edgeHomeomorph.symm (unitInterval.sqHomeomorph (u i)))) =
        edgeHomeomorph.symm (u i) := by
      rw [Homeomorph.symm_apply_eq]
      show edgeHomeomorph (edgeHomeomorph.symm (unitInterval.sqHomeomorph (u i))) =
        unitInterval.sqHomeomorph (edgeHomeomorph (edgeHomeomorph.symm (u i)))
      rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    rw [h1, edgeHomeomorph_symm_apply, edgeHomeomorph_symm_apply, AffineMap.apply_lineMap] at hax
    have h2 := congrFun hax 1
    simp only [AffineMap.lineMap_apply, unitInterval.coe_sqHomeomorph] at h2
    simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, Pi.single_eq_same, Pi.single_apply] at h2
    norm_num at h2
    linarith
  choose f hfA hf using key
  -- three of them belong to one affine map
  obtain ⟨a, -, ha⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := Finset.range (2 * A.card + 1)) (t := A) (f := f) (n := 2)
    (fun i _ => hfA i) (by rw [Finset.card_range]; omega)
  obtain ⟨i, hi, j, hj, l, hl, hij, hil, hjl⟩ := Finset.two_lt_card.1 ha
  have ei := hf i
  have ej := hf j
  have el := hf l
  rw [(Finset.mem_filter.1 hi).2] at ei
  rw [(Finset.mem_filter.1 hj).2] at ej
  rw [(Finset.mem_filter.1 hl).2] at el
  set α := (a (Pi.single 0 1 : Fin 2 → ℝ) : Fin 2 → ℝ) 1
  set β := (a (Pi.single 1 1 : Fin 2 → ℝ) : Fin 2 → ℝ) 1 - α
  have hij' : (u i : ℝ) ≠ u j := fun h => hij (hu i j h)
  have hil' : (u i : ℝ) ≠ u l := fun h => hil (hu i l h)
  have hjl' : (u j : ℝ) ≠ u l := fun h => hjl (hu j l h)
  have p1 : β * ((u i : ℝ) + u j) = 1 := by
    have : ((u i : ℝ) - u j) * (β * ((u i : ℝ) + u j) - 1) = 0 := by
      linear_combination ej - ei
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hij'
    · linarith
  have p2 : β * ((u i : ℝ) + u l) = 1 := by
    have : ((u i : ℝ) - u l) * (β * ((u i : ℝ) + u l) - 1) = 0 := by
      linear_combination el - ei
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hil'
    · linarith
  have p3 : β * ((u j : ℝ) - u l) = 0 := by linarith
  rcases mul_eq_zero.1 p3 with h | h
  · rw [h, zero_mul] at p1
    exact zero_ne_one p1
  · exact hjl' (sub_eq_zero.1 h)

end TriangulationB
