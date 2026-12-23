/-
The relation that lets a strand cross a vertex, for closed loops and for pointed categories.
-/
import Canon.Lemmas.StringNet.CrossRelations
import Canon.Lemmas.StringNet.PointedSkelLoop
import Canon.Lemmas.TensorCat.PointedSkelPivotal

/-!
# The crossing relations for closed loops and for the pointed category of a group

The relations `StringNet.crossRelations` contract a loop around a vertex, joined to a strand
that it crosses, across the vertex. For a loop that is not joined to the strand this closes the
loop next to the strand: in the closed surface a loop around a vertex is removed for the value
of the closed loop `η_ A Aᘁ ≫ pivotalEvaluation A`, the trace of the identity of its colour
taken on the side of the vertex. No sphericity is needed for this.

In the pointed category `TensorCat.PointedSkel k A` of a group every morphism is a scalar, so
every crossing relation is a multiple of such a relation for a closed loop, and the value of
the closed loop coloured `a` is the scalar of the pivotal isomorphism of `a`. A loop that is
contracted away from the vertex gives the scalar of the inverse instead, which is how the
closed surface sees whether the pivotal structure is spherical.

## Main results

* `StringNet.loops_apply_sub_smul_mem_crossRelations`: a closed loop around a vertex is removed
  for its value, up to crossing relations.
* `StringNet.crossRelations_pointedSkel`: for the pointed category of a group the crossing
  relations are spanned by the relations that remove a closed loop coloured `a` around a vertex
  for the scalar of the pivotal isomorphism of `a`.
* `StringNet.crossRelations_pointedSkel_eq_bot`, `StringNet.crossRelations_pointedSkel_eq_top`:
  the two extreme cases, in which every closed loop around a vertex already has this value, and
  in which the loops of one colour around one vertex have another value.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB CombinatorialMapB Autonomous

section Loop

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- The partial trace of the identity is the value of the closed loop when that value is a
scalar. -/
theorem traceLeft_id_eq_smul_of_eq {A B : C} (hB : B = A) (Z : C) (c : k)
    (hc : η_ A (Aᘁ : C) ≫ pivotalEvaluation A = c • 𝟙 (𝟙_ C)) :
    traceLeft B Z (𝟙 _) = c • 𝟙 Z := by
  subst hB
  rw [traceLeft_id, hc, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]

/-- **In the closed surface a closed loop around a vertex is removed for its value**: if the
closed loop coloured `A`, the coevaluation of `A` followed by the evaluation of the pivotal
structure, is the scalar `c`, then adding a loop coloured `A` around a vertex is multiplication
by `c` up to crossing relations. Here `base f` is a side of the face `f` for every face `f`. -/
theorem loops_apply_sub_smul_mem_crossRelations (hbase : ∀ f, M.face (base f) = f) (p : V)
    (A : C) (c : k) (hc : η_ A (Aᘁ : C) ≫ pivotalEvaluation A = c • 𝟙 (𝟙_ C))
    (x : space k C M o base) :
    loops k M o base (loopAt p A) x - c • x ∈ crossRelations k C M o base := by
  have hle : Submodule.span k (Set.range fun G : Graph C M o base => mk k M o base G.1 G.2) ≤
      (crossRelations k C M o base).comap (loops k M o base (loopAt p A) - c • LinearMap.id) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨G, rfl⟩
    obtain ⟨d₀, rfl⟩ := M.vert_surjective p
    have hgen : couponMk k o base (loopAt (M.vert d₀) A)
          (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _) G.1 G.2
          (couponAt o (loopAt (M.vert d₀) A) G.1 d₀ (𝟙 _)) -
        mk k M o base G.1 (fun f => G.2 f ≫
          listMap (legAt o G.1 d₀ (traceLeft _ _ (𝟙 _))) (walk M (base f))) ∈
        crossRelations k C M o base :=
      couponMk_sub_mk_mem_crossRelations k o base A G d₀ (𝟙 _)
        ((mem_walk_base_iff M hbase _ _).2 rfl)
    rw [couponMk_couponAt_id, traceLeft_id_eq_smul_of_eq k (loopAt_of_eq rfl A) _ c hc,
      mk_comp_listMap_legAt_smul o base hbase, legAt_id] at hgen
    simp only [listMap_id, Category.comp_id] at hgen
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply]
    exact hgen
  rw [span_range_mk] at hle
  exact hle (Submodule.mem_top (x := x))

end Loop

section Pointed

variable {k : Type w} [Field k] {A : Type u} [Group A] [PivotalCategoryB (PointedSkel k A)]

/-- The scalar of the partial trace of an endomorphism of `Tᘁ ⊗ Z` in the pointed category of a
group: the scalar of the pivotal isomorphism of `T` times the scalar of the endomorphism. -/
theorem traceLeft_val (T Z : PointedSkel k A)
    (φ : (Tᘁ : PointedSkel k A) ⊗ Z ⟶ (Tᘁ : PointedSkel k A) ⊗ Z) :
    (traceLeft T Z φ).1 = (pivotalIso T).hom.1 * φ.1 := by
  simp [traceLeft, mul_comm]

/-- In the pointed category of a group the closed loop coloured `a`, the coevaluation of `a`
followed by the evaluation of the pivotal structure, is the scalar of the pivotal isomorphism
of `a`. -/
theorem coevaluation_comp_pivotalEvaluation_pointedSkel (a : PointedSkel k A) :
    η_ a (aᘁ : PointedSkel k A) ≫ pivotalEvaluation a =
      (pivotalIso a).hom.1 • 𝟙 (𝟙_ (PointedSkel k A)) :=
  PointedSkel.hom_ext (by simp)

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- In the pointed category of a group a crossing relation is a multiple of the relation that
removes the closed loop for the scalar of the pivotal isomorphism of its colour: the multiple
is the scalar of the endomorphism that joins the loop to the strand. Here `base f` is a side of
the face `f` for every face `f`. -/
theorem couponMk_sub_mk_pointedSkel (hbase : ∀ f, M.face (base f) = f) (a : PointedSkel k A)
    (G : Graph (PointedSkel k A) M o base) (d₀ : D)
    (φ : ((loopAt (M.vert d₀) a (M.vert d₀))ᘁ : PointedSkel k A) ⊗ leg M o G.1 d₀ ⟶
      ((loopAt (M.vert d₀) a (M.vert d₀))ᘁ : PointedSkel k A) ⊗ leg M o G.1 d₀) :
    couponMk k o base (loopAt (M.vert d₀) a)
        (fun d => η_ (loopAt (M.vert d₀) a (M.vert ((M.rot⁻¹ * M.flip) d))) _) G.1 G.2
        (couponAt o (loopAt (M.vert d₀) a) G.1 d₀ φ) -
      mk k M o base G.1 (fun f => G.2 f ≫
        listMap (legAt o G.1 d₀ (traceLeft _ _ φ)) (walk M (base f))) =
    φ.1 • (loops k M o base (loopAt (M.vert d₀) a) (mk k M o base G.1 G.2) -
      (pivotalIso a).hom.1 • mk k M o base G.1 G.2) := by
  obtain ⟨c, rfl⟩ : ∃ c : k, φ = c • 𝟙 _ := ⟨φ.1, PointedSkel.hom_ext (by simp)⟩
  have ht : (pivotalIso (loopAt (M.vert d₀) a (M.vert d₀))).hom.1 = (pivotalIso a).hom.1 := by
    rw [loopAt_of_eq rfl a]
  have htr : traceLeft (loopAt (M.vert d₀) a (M.vert d₀)) (leg M o G.1 d₀) (c • 𝟙 _) =
      (c * (pivotalIso a).hom.1) • 𝟙 _ :=
    PointedSkel.hom_ext (by rw [traceLeft_val, ht]; simp [mul_comm])
  rw [couponMk_couponAt_smul o base hbase, couponMk_couponAt_id, htr,
    mk_comp_listMap_legAt_smul o base hbase, legAt_id]
  simp only [listMap_id, Category.comp_id, PointedSkel.smul_val, PointedSkel.id_val, mul_one,
    smul_sub, smul_smul]

/-- **The crossing relations of the pointed category of a group**: they are spanned by the
relations that remove a closed loop coloured `a` around a vertex for the scalar of the pivotal
isomorphism of `a`, the value of the loop closed across the vertex. Here `base f` is a side of
the face `f` for every face `f`. -/
theorem crossRelations_pointedSkel (hbase : ∀ f, M.face (base f) = f) :
    crossRelations k (PointedSkel k A) M o base = Submodule.span k
      {x | ∃ (p : V) (a : PointedSkel k A) (G : Graph (PointedSkel k A) M o base),
        x = loops k M o base (loopAt p a) (mk k M o base G.1 G.2) -
          (pivotalIso a).hom.1 • mk k M o base G.1 G.2} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ hx
    refine (crossRelations_eq_span_contract k o base hbase).le.trans
      (Submodule.span_le.2 ?_) (Submodule.subset_span hx)
    rintro _ ⟨a, G, d₀, φ, -, rfl⟩
    rw [couponMk_sub_mk_pointedSkel o base hbase]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨M.vert d₀, a, G, rfl⟩)
  · rintro _ ⟨p, a, G, rfl⟩
    exact loops_apply_sub_smul_mem_crossRelations k M o base hbase p a _
      (coevaluation_comp_pivotalEvaluation_pointedSkel a) _

/-- For the pointed category of a group, if every closed loop around a vertex is already the
scalar of the pivotal isomorphism of its colour in the string-net space of the surface without
the vertices, there are no crossing relations. Here `base f` is a side of the face `f` for
every face `f`. -/
theorem crossRelations_pointedSkel_eq_bot (hbase : ∀ f, M.face (base f) = f)
    (h : ∀ (p : V) (a : PointedSkel k A) (G : Graph (PointedSkel k A) M o base),
      loops k M o base (loopAt p a) (mk k M o base G.1 G.2) =
        (pivotalIso a).hom.1 • mk k M o base G.1 G.2) :
    crossRelations k (PointedSkel k A) M o base = ⊥ := by
  rw [crossRelations_pointedSkel o base hbase, Submodule.span_eq_bot]
  rintro _ ⟨p, a, G, rfl⟩
  rw [h, sub_self]

/-- For the pointed category of a group, if the closed loops of one colour `a` around one
vertex are a scalar other than the scalar of the pivotal isomorphism of `a` in the string-net
space of the surface without the vertices, every element is a crossing relation: the
string-net space of the closed surface is zero. Here `base f` is a side of the face `f` for
every face `f`. -/
theorem crossRelations_pointedSkel_eq_top (hbase : ∀ f, M.face (base f) = f) (p : V)
    (a : PointedSkel k A) (c : k) (hc : c ≠ (pivotalIso a).hom.1)
    (h : ∀ G : Graph (PointedSkel k A) M o base,
      loops k M o base (loopAt p a) (mk k M o base G.1 G.2) = c • mk k M o base G.1 G.2) :
    crossRelations k (PointedSkel k A) M o base = ⊤ := by
  rw [eq_top_iff, ← span_range_mk]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨G, rfl⟩
  have hmem := loops_apply_sub_smul_mem_crossRelations k M o base hbase p a _
    (coevaluation_comp_pivotalEvaluation_pointedSkel a) (mk k M o base G.1 G.2)
  rw [h, ← sub_smul] at hmem
  have hne : c - (pivotalIso a).hom.1 ≠ 0 := sub_ne_zero.2 hc
  have h2 := Submodule.smul_mem _ (c - (pivotalIso a).hom.1)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h2

end Pointed

end StringNet
