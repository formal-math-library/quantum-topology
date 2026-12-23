/-
The opposite orientation of a triangulation, and the fundamental class of a triangulation moved
along a homeomorphism and of a disjoint union of triangulations.
-/
import Canon.Triangulation.FundamentalClass
import Canon.Lemmas.Triangulation.Realization

/-!
# The fundamental class under homeomorphisms and disjoint unions

A triangulation of a space gives a triangulation of every homeomorphic space, with the same
simplicial complex, and two triangulations give a triangulation of the disjoint union of the two
spaces, whose vertices are those of the first followed by those of the second.  Orientations
pass to these triangulations, and the fundamental class follows:

* `TriangulationB.fundamentalClass_mapHomeomorph`: the fundamental class of the triangulation
  moved along a homeomorphism is the image of the fundamental class;
* `TriangulationB.fundamentalClass_sum`: the fundamental class of a disjoint union is the sum of
  the images of the fundamental classes of the two parts.

## Main definitions

* `TriangulationB.Orientation.neg`: the opposite orientation.
* `TriangulationB.mapHomeomorph`, `TriangulationB.Orientation.mapHomeomorph`: a triangulation and
  an orientation moved along a homeomorphism.
* `TriangulationB.sum`, `TriangulationB.Orientation.sum`: the disjoint union of two triangulations
  and of two orientations.
* `TriangulationB.Simplex.sumEquiv`: the simplices of a disjoint union are those of the two parts.
-/

universe u

open CategoryTheory AlgebraicTopology Simplicial Opposite

namespace TriangulationB

open AbstractSimplicialComplex

section Neg

variable {X : Type u} [TopologicalSpace X] {T : TriangulationB X} {d : ℕ}

/-- The opposite orientation of an oriented triangulation: every simplex gets the opposite
sign. -/
def Orientation.neg (o : T.Orientation d) : T.Orientation d where
  sign s := -o.sign s
  boundary_eq_zero t ht := by
    have h := o.boundary_eq_zero t ht
    rw [finsum_eq_sum_of_fintype] at h ⊢
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) h
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [Units.val_neg, mul_neg, neg_neg]
    · exact neg_zero

/-- The signs of the opposite orientation. -/
theorem Orientation.neg_sign (o : T.Orientation d) (s : T.Simplex d) :
    o.neg.sign s = -o.sign s :=
  rfl

end Neg

section Homeomorph

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {d : ℕ}

/-- The triangulation of `Y` obtained from a triangulation of `X` by a homeomorphism from `X`
onto `Y`: the same simplicial complex, with the homeomorphism from the realisation onto `X`
followed by the given one. -/
abbrev mapHomeomorph (T : TriangulationB X) (e : X ≃ₜ Y) : TriangulationB Y :=
  .ofHomeomorph T.complex (T.toHomeomorph.trans e)

/-- The orientation of the transported triangulation with the same signs. -/
abbrev Orientation.mapHomeomorph {T : TriangulationB X} (o : T.Orientation d) (e : X ≃ₜ Y) :
    (T.mapHomeomorph e).Orientation d :=
  ⟨o.sign, o.boundary_eq_zero⟩

/-- The chain of the transported orientation is the image of the chain of the orientation. -/
theorem Orientation.chain_mapHomeomorph {T : TriangulationB X} (o : T.Orientation d)
    (e : X ≃ₜ Y) :
    (o.mapHomeomorph e).chain =
      o.chain ≫ (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (e : C(X, Y))))
        (ModuleCat.of ℤ (ULift.{u} ℤ))).f d := by
  rw [Orientation.chain, Orientation.chain, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Preadditive.zsmul_comp, SSet.ι_chainComplexMap_f]
  rfl

/-- The fundamental class of the transported triangulation is the image of the fundamental
class under the homeomorphism. -/
theorem fundamentalClass_mapHomeomorph (T : TriangulationB X) (o : T.Orientation d)
    (e : X ≃ₜ Y) :
    (T.mapHomeomorph e).fundamentalClass (o.mapHomeomorph e) =
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) d).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom (e : C(X, Y)))).hom (T.fundamentalClass o) := by
  have key : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex
          (ModuleCat.of ℤ (ULift.{u} ℤ))).liftCycles o.chain _ rfl (o.chain_comp_d _) ≫
        ((TopCat.toSSet.obj (TopCat.of X)).chainComplex
          (ModuleCat.of ℤ (ULift.{u} ℤ))).homologyπ d ≫
        SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (e : C(X, Y))))
          (ModuleCat.of ℤ (ULift.{u} ℤ)) d =
      ((TopCat.toSSet.obj (TopCat.of Y)).chainComplex
          (ModuleCat.of ℤ (ULift.{u} ℤ))).liftCycles (o.mapHomeomorph e).chain _ rfl
            ((o.mapHomeomorph e).chain_comp_d _) ≫
        ((TopCat.toSSet.obj (TopCat.of Y)).chainComplex
          (ModuleCat.of ℤ (ULift.{u} ℤ))).homologyπ d := by
    dsimp only [SSet.homologyMap]
    rw [HomologicalComplex.homologyπ_naturality,
      HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
    congr 1
    rw [← cancel_mono (HomologicalComplex.iCycles _ d), HomologicalComplex.liftCycles_i,
      HomologicalComplex.liftCycles_i, Orientation.chain_mapHomeomorph]
  exact (congrArg (fun f => f.hom (ULift.up 1)) key).symm

end Homeomorph

section Sum

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The simplices of the disjoint union of two triangulations: the simplices of the first, on
the first vertices, and those of the second, on the last vertices. -/
def sumFaces (T₁ : TriangulationB X) (T₂ : TriangulationB Y) :
    Set (Finset (Fin (T₁.numVertices + T₂.numVertices))) :=
  (fun s => s.map (Fin.castAddEmb T₂.numVertices)) '' T₁.faces ∪
    (fun s => s.map (Fin.natAddEmb T₁.numVertices)) '' T₂.faces

variable {m n : ℕ}

/-- A first vertex of a disjoint union is not one of the last vertices. -/
theorem castAdd_ne_natAdd (i : Fin m) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd m j := by
  intro h
  have h' := congrArg Fin.val h
  rw [Fin.val_castAdd, Fin.val_natAdd] at h'
  exact absurd i.isLt (by omega)

/-- A point of a closed face, extended by zero on the last vertices, lies in the closed face
of the same vertices among all the vertices. -/
theorem append_zero_mem_closedFace {s : Finset (Fin m)} {x : Fin m → ℝ} (hx : x ∈ closedFace s) :
    Fin.append x (0 : Fin n → ℝ) ∈ closedFace (s.map (Fin.castAddEmb n)) := by
  refine ⟨⟨fun k => ?_, ?_⟩, fun k hk => ?_⟩
  · induction k using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hx.1.1 i
    | right j => rw [Fin.append_right]; exact le_rfl
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, Finset.sum_const_zero, add_zero]
    exact hx.1.2
  · induction k using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact hx.2 i fun hi => hk (Finset.mem_map_of_mem _ hi)
    | right j => rw [Fin.append_right]; rfl

/-- A point of a closed face, extended by zero on the first vertices, lies in the closed face
of the same vertices among all the vertices. -/
theorem zero_append_mem_closedFace {s : Finset (Fin n)} {y : Fin n → ℝ} (hy : y ∈ closedFace s) :
    Fin.append (0 : Fin m → ℝ) y ∈ closedFace (s.map (Fin.natAddEmb m)) := by
  refine ⟨⟨fun k => ?_, ?_⟩, fun k hk => ?_⟩
  · induction k using Fin.addCases with
    | left i => rw [Fin.append_left]; exact le_rfl
    | right j => rw [Fin.append_right]; exact hy.1.1 j
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, Finset.sum_const_zero, zero_add]
    exact hy.1.2
  · induction k using Fin.addCases with
    | left i => rw [Fin.append_left]; rfl
    | right j =>
      rw [Fin.append_right]
      exact hy.2 j fun hj => hk (Finset.mem_map_of_mem _ hj)

/-- A point of the closed face of some first vertices is the extension by zero of a point of
the closed face of these vertices. -/
theorem exists_append_zero_of_mem_closedFace {s : Finset (Fin m)} {z : Fin (m + n) → ℝ}
    (hz : z ∈ closedFace (s.map (Fin.castAddEmb n))) :
    ∃ x ∈ closedFace s, Fin.append x (0 : Fin n → ℝ) = z := by
  have h0 : ∀ j : Fin n, z (Fin.natAdd m j) = 0 := fun j => hz.2 _ fun hj => by
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 hj
    exact castAdd_ne_natAdd i j hi
  refine ⟨fun i => z (Fin.castAdd n i), ⟨⟨fun i => hz.1.1 _, ?_⟩, fun i hi => ?_⟩, ?_⟩
  · have h := hz.1.2
    rw [Fin.sum_univ_add] at h
    simpa only [h0, Finset.sum_const_zero, add_zero] using h
  · exact hz.2 _ fun h => hi (by
      obtain ⟨i', hi', h'⟩ := Finset.mem_map.1 h
      rwa [← (Fin.castAddEmb n).injective h'])
  · funext k
    induction k using Fin.addCases with
    | left i => rw [Fin.append_left]
    | right j => rw [Fin.append_right, h0]; rfl

/-- A point of the closed face of some last vertices is the extension by zero of a point of
the closed face of these vertices. -/
theorem exists_zero_append_of_mem_closedFace {s : Finset (Fin n)} {z : Fin (m + n) → ℝ}
    (hz : z ∈ closedFace (s.map (Fin.natAddEmb m))) :
    ∃ y ∈ closedFace s, Fin.append (0 : Fin m → ℝ) y = z := by
  have h0 : ∀ i : Fin m, z (Fin.castAdd n i) = 0 := fun i => hz.2 _ fun hi => by
    obtain ⟨j, -, hj⟩ := Finset.mem_map.1 hi
    exact castAdd_ne_natAdd i j hj.symm
  refine ⟨fun j => z (Fin.natAdd m j), ⟨⟨fun j => hz.1.1 _, ?_⟩, fun j hj => ?_⟩, ?_⟩
  · have h := hz.1.2
    rw [Fin.sum_univ_add] at h
    simpa only [h0, Finset.sum_const_zero, zero_add] using h
  · exact hz.2 _ fun h => hj (by
      obtain ⟨j', hj', h'⟩ := Finset.mem_map.1 h
      rwa [← (Fin.natAddEmb m).injective h'])
  · funext k
    induction k using Fin.addCases with
    | left i => rw [Fin.append_left, h0]; rfl
    | right j => rw [Fin.append_right]

variable (T₁ : TriangulationB X) (T₂ : TriangulationB Y)

/-- The map from the disjoint union of the realisations of two triangulations to the union of
the closed faces of the simplices of their disjoint union: a point of the first realisation is
extended by zero on the last vertices, a point of the second on the first vertices. -/
def sumRealizationMap :
    (↥(⋃ s ∈ T₁.faces, closedFace s) ⊕ ↥(⋃ s ∈ T₂.faces, closedFace s)) →
      ↥(⋃ s ∈ T₁.sumFaces T₂, closedFace s) :=
  Sum.elim
    (fun x => ⟨Fin.append x.1 0, by
      obtain ⟨s, hs, hx⟩ := Set.mem_iUnion₂.1 x.2
      exact Set.mem_iUnion₂.2 ⟨_, Or.inl ⟨s, hs, rfl⟩, append_zero_mem_closedFace hx⟩⟩)
    (fun y => ⟨Fin.append 0 y.1, by
      obtain ⟨s, hs, hy⟩ := Set.mem_iUnion₂.1 y.2
      exact Set.mem_iUnion₂.2 ⟨_, Or.inr ⟨s, hs, rfl⟩, zero_append_mem_closedFace hy⟩⟩)

/-- The map from the disjoint union of the realisations is continuous. -/
theorem continuous_sumRealizationMap : Continuous (T₁.sumRealizationMap T₂) := by
  refine Continuous.sumElim ?_ ?_
  · refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    induction k using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact (continuous_apply i).comp continuous_subtype_val
    | right j =>
      simp only [Fin.append_right]
      exact continuous_const
  · refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    induction k using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact continuous_const
    | right j =>
      simp only [Fin.append_right]
      exact (continuous_apply j).comp continuous_subtype_val

/-- The map from the disjoint union of the realisations is a bijection. -/
theorem bijective_sumRealizationMap : Function.Bijective (T₁.sumRealizationMap T₂) := by
  have hsum₁ : ∀ x : ↥(⋃ s ∈ T₁.faces, closedFace s), ∑ i, x.1 i = 1 := fun x => by
    obtain ⟨s, -, hx⟩ := Set.mem_iUnion₂.1 x.2
    exact hx.1.2
  have hsum₂ : ∀ y : ↥(⋃ s ∈ T₂.faces, closedFace s), ∑ j, y.1 j = 1 := fun y => by
    obtain ⟨s, -, hy⟩ := Set.mem_iUnion₂.1 y.2
    exact hy.1.2
  have hne : ∀ (x : ↥(⋃ s ∈ T₁.faces, closedFace s)) (y : ↥(⋃ s ∈ T₂.faces, closedFace s)),
      Fin.append x.1 (0 : Fin T₂.numVertices → ℝ) ≠ Fin.append 0 y.1 := fun x y h => by
    have h1 := hsum₁ x
    rw [Finset.sum_eq_zero fun i _ => ?_] at h1
    · exact zero_ne_one h1
    · have h2 := congrFun h (Fin.castAdd _ i)
      rwa [Fin.append_left, Fin.append_left] at h2
  constructor
  · rintro (x | y) (x' | y') h
    · have h' : Fin.append x.1 (0 : Fin T₂.numVertices → ℝ) = Fin.append x'.1 0 :=
        congrArg Subtype.val h
      refine congrArg Sum.inl (Subtype.ext (funext fun i => ?_))
      have h2 := congrFun h' (Fin.castAdd _ i)
      rwa [Fin.append_left, Fin.append_left] at h2
    · exact absurd (congrArg Subtype.val h) (hne x y')
    · exact absurd (congrArg Subtype.val h).symm (hne x' y)
    · have h' : Fin.append (0 : Fin T₁.numVertices → ℝ) y.1 = Fin.append 0 y'.1 :=
        congrArg Subtype.val h
      refine congrArg Sum.inr (Subtype.ext (funext fun j => ?_))
      have h2 := congrFun h' (Fin.natAdd _ j)
      rwa [Fin.append_right, Fin.append_right] at h2
  · rintro ⟨z, hz⟩
    obtain ⟨s, hs, hzs⟩ := Set.mem_iUnion₂.1 hz
    rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := exists_append_zero_of_mem_closedFace hzs
      exact ⟨Sum.inl ⟨x, Set.mem_iUnion₂.2 ⟨t, ht, hx⟩⟩, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := exists_zero_append_of_mem_closedFace hzs
      exact ⟨Sum.inr ⟨y, Set.mem_iUnion₂.2 ⟨t, ht, hy⟩⟩, rfl⟩

/-- The disjoint union of two triangulations, a triangulation of the disjoint union of the two
spaces: its vertices are the vertices of the first triangulation followed by those of the
second, its simplices are the simplices of the two, and a point of the realisation goes to the
point of the first or of the second space that it gives there. -/
noncomputable def sum : TriangulationB (X ⊕ Y) where
  numVertices := T₁.numVertices + T₂.numVertices
  faces := T₁.sumFaces T₂
  nonempty_of_mem := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact (T₁.nonempty_of_mem t ht).map
    · exact (T₂.nonempty_of_mem t ht).map
  down_closed := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) r hr hne
    · obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.1 hr
      exact Or.inl ⟨u, T₁.down_closed t ht u hu (Finset.map_nonempty.1 hne), rfl⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.1 hr
      exact Or.inr ⟨u, T₂.down_closed t ht u hu (Finset.map_nonempty.1 hne), rfl⟩
  singleton_mem := fun v => by
    induction v using Fin.addCases with
    | left i => exact Or.inl ⟨{i}, T₁.singleton_mem i, Finset.map_singleton _ _⟩
    | right j => exact Or.inr ⟨{j}, T₂.singleton_mem j, Finset.map_singleton _ _⟩
  toHomeomorph :=
    haveI : CompactSpace ↥(⋃ s ∈ T₁.faces, closedFace s) :=
      (inferInstance : CompactSpace T₁.complex.stdRealization)
    haveI : CompactSpace ↥(⋃ s ∈ T₂.faces, closedFace s) :=
      (inferInstance : CompactSpace T₂.complex.stdRealization)
    (Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ (T₁.bijective_sumRealizationMap T₂))
      (T₁.continuous_sumRealizationMap T₂)).symm.trans
      (Homeomorph.sumCongr T₁.toHomeomorph T₂.toHomeomorph)

/-- The homeomorphism of the disjoint union of two triangulations sends the extension by zero
of a point of the first realisation to the point that it gives in the first space. -/
theorem sum_toHomeomorph_inl (x : ↥(⋃ s ∈ T₁.faces, closedFace s)) :
    (T₁.sum T₂).toHomeomorph (T₁.sumRealizationMap T₂ (Sum.inl x)) =
      Sum.inl (T₁.toHomeomorph x) := by
  change Sum.map T₁.toHomeomorph T₂.toHomeomorph
    ((Equiv.ofBijective _ (T₁.bijective_sumRealizationMap T₂)).symm
      (Equiv.ofBijective _ (T₁.bijective_sumRealizationMap T₂) (Sum.inl x))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The homeomorphism of the disjoint union of two triangulations sends the extension by zero
of a point of the second realisation to the point that it gives in the second space. -/
theorem sum_toHomeomorph_inr (y : ↥(⋃ s ∈ T₂.faces, closedFace s)) :
    (T₁.sum T₂).toHomeomorph (T₁.sumRealizationMap T₂ (Sum.inr y)) =
      Sum.inr (T₂.toHomeomorph y) := by
  change Sum.map T₁.toHomeomorph T₂.toHomeomorph
    ((Equiv.ofBijective _ (T₁.bijective_sumRealizationMap T₂)).symm
      (Equiv.ofBijective _ (T₁.bijective_sumRealizationMap T₂) (Sum.inr y))) = _
  rw [Equiv.symm_apply_apply]
  rfl

variable {T₁ T₂} {d : ℕ}

/-- Barycentric coordinates placed at first vertices of a disjoint union are those placed at
the vertices, extended by zero on the last vertices. -/
theorem coe_stdSimplex_map_castAdd (v : Fin (d + 1) → Fin m) (w : Fin (d + 1) → Fin (m + n))
    (hw : ∀ i, w i = Fin.castAdd n (v i)) (x : stdSimplex ℝ (Fin (d + 1))) :
    (stdSimplex.map w x : Fin (m + n) → ℝ) =
      Fin.append (stdSimplex.map v x : Fin m → ℝ) 0 := by
  funext k
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  induction k using Fin.addCases with
  | left i =>
    rw [Fin.append_left, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    refine Finset.sum_congr (Finset.filter_congr fun j _ => ?_) fun _ _ => rfl
    rw [hw j]
    exact ⟨fun h => Fin.castAdd_injective _ _ h, fun h => congrArg _ h⟩
  | right j =>
    rw [Fin.append_right]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_filter, hw i] at hi
    exact absurd hi.2 (castAdd_ne_natAdd _ _)

/-- Barycentric coordinates placed at last vertices of a disjoint union are those placed at
the vertices, extended by zero on the first vertices. -/
theorem coe_stdSimplex_map_natAdd (v : Fin (d + 1) → Fin n) (w : Fin (d + 1) → Fin (m + n))
    (hw : ∀ i, w i = Fin.natAdd m (v i)) (x : stdSimplex ℝ (Fin (d + 1))) :
    (stdSimplex.map w x : Fin (m + n) → ℝ) =
      Fin.append 0 (stdSimplex.map v x : Fin n → ℝ) := by
  funext k
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  induction k using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_filter, hw j] at hj
    exact absurd hj.2.symm (castAdd_ne_natAdd _ _)
  | right j =>
    rw [Fin.append_right, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
    rw [hw i]
    exact ⟨fun h => Fin.natAdd_injective _ _ h, fun h => congrArg _ h⟩

namespace Simplex

/-- A simplex of the first of two triangulations as a simplex of their disjoint union. -/
def sumInl (s : T₁.Simplex d) : (T₁.sum T₂).Simplex d :=
  ⟨s.1.map (Fin.castAddEmb T₂.numVertices), Or.inl ⟨s.1, s.2.1, rfl⟩,
    (Finset.card_map _).trans s.2.2⟩

/-- A simplex of the second of two triangulations as a simplex of their disjoint union. -/
def sumInr (s : T₂.Simplex d) : (T₁.sum T₂).Simplex d :=
  ⟨s.1.map (Fin.natAddEmb T₁.numVertices), Or.inr ⟨s.1, s.2.1, rfl⟩,
    (Finset.card_map _).trans s.2.2⟩

/-- The vertices of a simplex of the first triangulation, in the disjoint union. -/
theorem sumInl_vertex (s : T₁.Simplex d) (i : Fin (d + 1)) :
    (s.sumInl (T₂ := T₂)).vertex i = Fin.castAdd T₂.numVertices (s.vertex i) :=
  (congrFun (Finset.orderEmbOfFin_unique (s := (s.sumInl (T₂ := T₂)).1)
    (s.sumInl (T₂ := T₂)).2.2 (f := fun i => Fin.castAdd T₂.numVertices (s.vertex i))
    (fun _ => Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem _ _ _))
    ((Fin.strictMono_castAdd _).comp s.vertex.strictMono)) i).symm

/-- The vertices of a simplex of the second triangulation, in the disjoint union. -/
theorem sumInr_vertex (s : T₂.Simplex d) (i : Fin (d + 1)) :
    (s.sumInr (T₁ := T₁)).vertex i = Fin.natAdd T₁.numVertices (s.vertex i) :=
  (congrFun (Finset.orderEmbOfFin_unique (s := (s.sumInr (T₁ := T₁)).1)
    (s.sumInr (T₁ := T₁)).2.2 (f := fun i => Fin.natAdd T₁.numVertices (s.vertex i))
    (fun _ => Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem _ _ _))
    ((Fin.strictMono_natAdd _).comp s.vertex.strictMono)) i).symm

/-- The singular simplex of a simplex of the first triangulation, in the disjoint union, is
the singular simplex of the simplex followed by the inclusion of the first space. -/
theorem sumInl_toSingular (s : T₁.Simplex d) (x : stdSimplex ℝ (Fin (d + 1))) :
    (s.sumInl (T₂ := T₂)).toSingular x = Sum.inl (s.toSingular x) := by
  have h : (⟨stdSimplex.map (s.sumInl (T₂ := T₂)).vertex x,
      (T₁.sum T₂).complex.map_mem_realization (s.sumInl (T₂ := T₂)).vertex
        (s.sumInl (T₂ := T₂)).2.1 (Finset.orderEmbOfFin_mem _ _) x⟩ :
        ↥(⋃ s ∈ (T₁.sum T₂).faces, closedFace s)) =
      T₁.sumRealizationMap T₂ (Sum.inl ⟨stdSimplex.map s.vertex x,
        T₁.complex.map_mem_realization s.vertex s.2.1 (Finset.orderEmbOfFin_mem _ _) x⟩) :=
    Subtype.ext (coe_stdSimplex_map_castAdd _ _ (fun i => sumInl_vertex s i) x)
  exact (congrArg (T₁.sum T₂).toHomeomorph h).trans (sum_toHomeomorph_inl T₁ T₂ _)

/-- The singular simplex of a simplex of the second triangulation, in the disjoint union, is
the singular simplex of the simplex followed by the inclusion of the second space. -/
theorem sumInr_toSingular (s : T₂.Simplex d) (x : stdSimplex ℝ (Fin (d + 1))) :
    (s.sumInr (T₁ := T₁)).toSingular x = Sum.inr (s.toSingular x) := by
  have h : (⟨stdSimplex.map (s.sumInr (T₁ := T₁)).vertex x,
      (T₁.sum T₂).complex.map_mem_realization (s.sumInr (T₁ := T₁)).vertex
        (s.sumInr (T₁ := T₁)).2.1 (Finset.orderEmbOfFin_mem _ _) x⟩ :
        ↥(⋃ s ∈ (T₁.sum T₂).faces, closedFace s)) =
      T₁.sumRealizationMap T₂ (Sum.inr ⟨stdSimplex.map s.vertex x,
        T₂.complex.map_mem_realization s.vertex s.2.1 (Finset.orderEmbOfFin_mem _ _) x⟩) :=
    Subtype.ext (coe_stdSimplex_map_natAdd _ _ (fun i => sumInr_vertex s i) x)
  exact (congrArg (T₁.sum T₂).toHomeomorph h).trans (sum_toHomeomorph_inr T₁ T₂ _)

end Simplex

namespace Simplex

/-- Removing a vertex from a simplex of the first triangulation commutes with passing to the
disjoint union. -/
theorem sumInl_erase_vertex (s : T₁.Simplex d) (i : Fin (d + 1)) :
    (s.sumInl (T₂ := T₂)).1.erase ((s.sumInl (T₂ := T₂)).vertex i) =
      (s.1.erase (s.vertex i)).map (Fin.castAddEmb T₂.numVertices) := by
  rw [sumInl_vertex, Finset.map_erase]
  rfl

/-- Removing a vertex from a simplex of the second triangulation commutes with passing to the
disjoint union. -/
theorem sumInr_erase_vertex (s : T₂.Simplex d) (i : Fin (d + 1)) :
    (s.sumInr (T₁ := T₁)).1.erase ((s.sumInr (T₁ := T₁)).vertex i) =
      (s.1.erase (s.vertex i)).map (Fin.natAddEmb T₁.numVertices) := by
  rw [sumInr_vertex, Finset.map_erase]
  rfl

end Simplex

/-- A set of first vertices of a disjoint union is not a set of last vertices, unless both are
empty. -/
theorem map_castAddEmb_ne_map_natAddEmb {s : Finset (Fin m)} {t : Finset (Fin n)}
    (h : s.Nonempty ∨ t.Nonempty) : s.map (Fin.castAddEmb n) ≠ t.map (Fin.natAddEmb m) := by
  intro he
  rcases h with ⟨a, ha⟩ | ⟨b, hb⟩
  · have h' : Fin.castAddEmb n a ∈ t.map (Fin.natAddEmb m) := he ▸ Finset.mem_map_of_mem _ ha
    obtain ⟨b, -, hb⟩ := Finset.mem_map.1 h'
    exact castAdd_ne_natAdd a b hb.symm
  · have h' : Fin.natAddEmb m b ∈ s.map (Fin.castAddEmb n) := he ▸ Finset.mem_map_of_mem _ hb
    obtain ⟨a, -, ha⟩ := Finset.mem_map.1 h'
    exact castAdd_ne_natAdd a b ha

/-- The simplices of the disjoint union of two triangulations are the simplices of the first
and the simplices of the second. -/
theorem Simplex.bijective_sumElim :
    Function.Bijective (Sum.elim (sumInl (T₂ := T₂) (d := d)) (sumInr (T₁ := T₁) (d := d))) := by
  have hne : ∀ (s : T₁.Simplex d) (s' : T₂.Simplex d),
      s.sumInl (T₂ := T₂) ≠ s'.sumInr (T₁ := T₁) := fun s s' h =>
    map_castAddEmb_ne_map_natAddEmb
      (Or.inl (Finset.card_pos.1 (by rw [s.2.2]; exact Nat.succ_pos d))) (congrArg Subtype.val h)
  constructor
  · rintro (s | s) (s' | s') h
    · exact congrArg Sum.inl (Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h)))
    · exact absurd h (hne s s')
    · exact absurd h.symm (hne s' s)
    · exact congrArg Sum.inr (Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h)))
  · rintro ⟨s, hs, hcard⟩
    rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact ⟨Sum.inl ⟨t, ht, (Finset.card_map _).symm.trans hcard⟩, rfl⟩
    · exact ⟨Sum.inr ⟨t, ht, (Finset.card_map _).symm.trans hcard⟩, rfl⟩

/-- The simplices of the disjoint union of two triangulations: those of the first and those of
the second. -/
noncomputable def Simplex.sumEquiv : T₁.Simplex d ⊕ T₂.Simplex d ≃ (T₁.sum T₂).Simplex d :=
  Equiv.ofBijective _ Simplex.bijective_sumElim

/-- The orientation of the disjoint union of two oriented triangulations: every simplex keeps
its sign. -/
noncomputable def Orientation.sum (o₁ : T₁.Orientation d) (o₂ : T₂.Orientation d) :
    (T₁.sum T₂).Orientation d where
  sign s := Sum.elim o₁.sign o₂.sign (Simplex.sumEquiv.symm s)
  boundary_eq_zero := by
    intro t ht
    have hl : ∀ s : T₁.Simplex d, Sum.elim o₁.sign o₂.sign
        (Simplex.sumEquiv.symm (s.sumInl (T₂ := T₂))) = o₁.sign s := fun s =>
      congrArg _ (Simplex.sumEquiv.symm_apply_apply (Sum.inl s))
    have hr : ∀ s : T₂.Simplex d, Sum.elim o₁.sign o₂.sign
        (Simplex.sumEquiv.symm (s.sumInr (T₁ := T₁))) = o₂.sign s := fun s =>
      congrArg _ (Simplex.sumEquiv.symm_apply_apply (Sum.inr s))
    rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp Simplex.sumEquiv, Fintype.sum_sum_type]
    rcases ht with ⟨u, hu, hut⟩ | ⟨u, hu, hut⟩
    · obtain rfl : u.map (Fin.castAddEmb T₂.numVertices) = t := hut
      have h1 := o₁.boundary_eq_zero u hu
      rw [finsum_eq_sum_of_fintype] at h1
      refine (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_)
        (Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun i _ => ?_)).trans
        ((add_zero _).trans h1)
      · change (if (s.sumInl (T₂ := T₂)).1.erase ((s.sumInl (T₂ := T₂)).vertex i) = _ then
          (-1) ^ (i : ℕ) * ((Sum.elim o₁.sign o₂.sign
            (Simplex.sumEquiv.symm (s.sumInl (T₂ := T₂))) : ℤˣ) : ℤ) else 0) = _
        rw [Simplex.sumInl_erase_vertex, hl]
        by_cases h : s.1.erase (s.vertex i) = u
        · exact (if_pos (congrArg (Finset.map (Fin.castAddEmb T₂.numVertices)) h)).trans
            (if_pos h).symm
        · exact (if_neg fun h' => h (Finset.map_injective _ h')).trans (if_neg h).symm
      · change (if (s.sumInr (T₁ := T₁)).1.erase ((s.sumInr (T₁ := T₁)).vertex i) = _ then
          _ else 0) = 0
        rw [Simplex.sumInr_erase_vertex]
        exact if_neg (map_castAddEmb_ne_map_natAddEmb (Or.inl (T₁.nonempty_of_mem u hu))).symm
    · obtain rfl : u.map (Fin.natAddEmb T₁.numVertices) = t := hut
      have h1 := o₂.boundary_eq_zero u hu
      rw [finsum_eq_sum_of_fintype] at h1
      refine (congrArg₂ (· + ·)
        (Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun i _ => ?_)
        (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_)).trans
        ((zero_add _).trans h1)
      · change (if (s.sumInl (T₂ := T₂)).1.erase ((s.sumInl (T₂ := T₂)).vertex i) = _ then
          _ else 0) = 0
        rw [Simplex.sumInl_erase_vertex]
        exact if_neg (map_castAddEmb_ne_map_natAddEmb (Or.inr (T₂.nonempty_of_mem u hu)))
      · change (if (s.sumInr (T₁ := T₁)).1.erase ((s.sumInr (T₁ := T₁)).vertex i) = _ then
          (-1) ^ (i : ℕ) * ((Sum.elim o₁.sign o₂.sign
            (Simplex.sumEquiv.symm (s.sumInr (T₁ := T₁))) : ℤˣ) : ℤ) else 0) = _
        rw [Simplex.sumInr_erase_vertex, hr]
        by_cases h : s.1.erase (s.vertex i) = u
        · exact (if_pos (congrArg (Finset.map (Fin.natAddEmb T₁.numVertices)) h)).trans
            (if_pos h).symm
        · exact (if_neg fun h' => h (Finset.map_injective _ h')).trans (if_neg h).symm

/-- The singular simplex of a simplex of the first triangulation, in the disjoint union, is
the image of its singular simplex under the inclusion of the first space. -/
theorem Simplex.sumInl_toSSet (s : T₁.Simplex d) :
    (s.sumInl (T₂ := T₂)).toSSet =
      (TopCat.toSSet.map (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).app _
        s.toSSet := by
  have h : (s.sumInl (T₂ := T₂)).toSingular =
      (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)).comp s.toSingular :=
    ContinuousMap.ext (sumInl_toSingular s)
  rw [Simplex.toSSet, h]
  rfl

/-- The singular simplex of a simplex of the second triangulation, in the disjoint union, is
the image of its singular simplex under the inclusion of the second space. -/
theorem Simplex.sumInr_toSSet (s : T₂.Simplex d) :
    (s.sumInr (T₁ := T₁)).toSSet =
      (TopCat.toSSet.map (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).app _
        s.toSSet := by
  have h : (s.sumInr (T₁ := T₁)).toSingular =
      (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)).comp s.toSingular :=
    ContinuousMap.ext (sumInr_toSingular s)
  rw [Simplex.toSSet, h]
  rfl

/-- The chain of the disjoint union of two oriented triangulations is the sum of the images of
the chains of the two. -/
theorem Orientation.chain_sum (o₁ : T₁.Orientation d) (o₂ : T₂.Orientation d) :
    (o₁.sum o₂).chain =
      o₁.chain ≫ (SSet.chainComplexMap
          (TopCat.toSSet.map (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y))))
          (ModuleCat.of ℤ (ULift.{u} ℤ))).f d +
        o₂.chain ≫ (SSet.chainComplexMap
          (TopCat.toSSet.map (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y))))
          (ModuleCat.of ℤ (ULift.{u} ℤ))).f d := by
  rw [Orientation.chain, finsum_eq_sum_of_fintype, ← Equiv.sum_comp Simplex.sumEquiv,
    Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Orientation.chain, finsum_eq_sum_of_fintype, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Preadditive.zsmul_comp, SSet.ι_chainComplexMap_f, ← Simplex.sumInl_toSSet]
    change ((Sum.elim o₁.sign o₂.sign
      (Simplex.sumEquiv.symm (Simplex.sumEquiv (Sum.inl s))) : ℤˣ) : ℤ) • _ = _
    rw [Equiv.symm_apply_apply]
    rfl
  · rw [Orientation.chain, finsum_eq_sum_of_fintype, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Preadditive.zsmul_comp, SSet.ι_chainComplexMap_f, ← Simplex.sumInr_toSSet]
    change ((Sum.elim o₁.sign o₂.sign
      (Simplex.sumEquiv.symm (Simplex.sumEquiv (Sum.inr s))) : ℤˣ) : ℤ) • _ = _
    rw [Equiv.symm_apply_apply]
    rfl

/-- The fundamental class of the disjoint union of two oriented triangulations is the sum of
the images of the fundamental classes of the two under the inclusions. -/
theorem fundamentalClass_sum (o₁ : T₁.Orientation d) (o₂ : T₂.Orientation d) :
    (T₁.sum T₂).fundamentalClass (o₁.sum o₂) =
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) d).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
          (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).hom
            (T₁.fundamentalClass o₁) +
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) d).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
          (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).hom
            (T₂.fundamentalClass o₂) := by
  have key : ((TopCat.toSSet.obj (TopCat.of (X ⊕ Y))).chainComplex
          (ModuleCat.of ℤ (ULift.{u} ℤ))).liftCycles (o₁.sum o₂).chain _ rfl
            ((o₁.sum o₂).chain_comp_d _) ≫
        ((TopCat.toSSet.obj (TopCat.of (X ⊕ Y))).chainComplex
          (ModuleCat.of ℤ (ULift.{u} ℤ))).homologyπ d =
      ((TopCat.toSSet.obj (TopCat.of X)).chainComplex
          (ModuleCat.of ℤ (ULift.{u} ℤ))).liftCycles o₁.chain _ rfl (o₁.chain_comp_d _) ≫
        ((TopCat.toSSet.obj (TopCat.of X)).chainComplex
          (ModuleCat.of ℤ (ULift.{u} ℤ))).homologyπ d ≫
        SSet.homologyMap
          (TopCat.toSSet.map (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y))))
          (ModuleCat.of ℤ (ULift.{u} ℤ)) d +
      ((TopCat.toSSet.obj (TopCat.of Y)).chainComplex
          (ModuleCat.of ℤ (ULift.{u} ℤ))).liftCycles o₂.chain _ rfl (o₂.chain_comp_d _) ≫
        ((TopCat.toSSet.obj (TopCat.of Y)).chainComplex
          (ModuleCat.of ℤ (ULift.{u} ℤ))).homologyπ d ≫
        SSet.homologyMap
          (TopCat.toSSet.map (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y))))
          (ModuleCat.of ℤ (ULift.{u} ℤ)) d := by
    dsimp only [SSet.homologyMap]
    rw [HomologicalComplex.homologyπ_naturality, HomologicalComplex.homologyπ_naturality,
      HomologicalComplex.liftCycles_comp_cyclesMap_assoc,
      HomologicalComplex.liftCycles_comp_cyclesMap_assoc, ← Preadditive.add_comp]
    congr 1
    rw [← cancel_mono (HomologicalComplex.iCycles _ d), Preadditive.add_comp,
      HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i,
      HomologicalComplex.liftCycles_i, Orientation.chain_sum]
  exact congrArg (fun f => f.hom (ULift.up 1)) key

end Sum

end TriangulationB
