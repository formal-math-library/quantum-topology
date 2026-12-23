/-
The relation that lets a strand cross a vertex of a cell decomposition.
-/
import Canon.Lemmas.StringNet.CouponSanity
import Canon.Lemmas.StringNet.CrossLoop
import Canon.Lemmas.StringNet.CrossNull
import Canon.Lemmas.StringNet.LoopRelations

/-!
# The relation that lets a strand cross a filled vertex

When a vertex `p` of a cell decomposition is filled in, a strand of a coloured graph may be
moved across `p`. For graphs dual to the decomposition this reads: a small loop around `p` that
is joined to a strand of the graph, where it crosses an edge at `p`, may be contracted across
`p`, which closes the loop on the strand. These relations span the submodule
`StringNet.crossRelations`, the span of the null graphs in discs around the vertices
(`StringNet.crossRelations_eq_span_contract`), and the string-net space of the closed surface is
the quotient by it. This file compares it with the submodule `StringNet.loopRelations`, which
only removes closed loops around the vertices.

## Main results

* `StringNet.crossRelations_eq_span_cupCap`: the relations are spanned by those in which a
  strand `A` of the bundle of strands across an edge at `p` runs around `p` on the other side:
  there the loop is joined to the strand by the cap and the cup of `A`
  (`StringNet.whiskerLeft_comp_cupCap_comp_whiskerLeft`: every endomorphism of the loop and the
  strand has this form).
* `StringNet.loopRelations_le_crossRelations`: a closed loop is a loop joined to a strand by the
  identity, so the loop relations are among the crossing relations.
* `StringNet.crossRelations_eq_loopRelations`: for a spherical fusion category over an
  algebraically closed field of characteristic zero the two submodules are equal.
* `StringNet.bijective_toClosed_comp_subtype_plaquette`: the vectors fixed by every plaquette
  operator form a copy of the string-net space of the closed surface.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

section Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The zigzag identity of the coevaluation `𝟙 ⟶ Hᘁ ⊗ H` and the evaluation `H ⊗ Hᘁ ⟶ 𝟙` of a
pivotal category, on the dual object. -/
theorem pivotalCoevaluation_whiskerRight_comp_whiskerLeft_pivotalEvaluation (H : C) :
    pivotalCoevaluation H ▷ (Hᘁ : C) ≫ (α_ (Hᘁ : C) H (Hᘁ : C)).hom ≫
      (Hᘁ : C) ◁ pivotalEvaluation H = (λ_ (Hᘁ : C)).hom ≫ (ρ_ (Hᘁ : C)).inv := by
  have h := ExactPairing.evaluation_coevaluation (Hᘁ : C) ((Hᘁ : C)ᘁ : C)
  calc
    _ = η_ (Hᘁ : C) ((Hᘁ : C)ᘁ : C) ▷ (Hᘁ : C) ≫ (α_ (Hᘁ : C) ((Hᘁ : C)ᘁ : C) (Hᘁ : C)).hom ≫
        (Hᘁ : C) ◁ (((PivotalCategoryB.pivotalIso H).inv ≫ (PivotalCategoryB.pivotalIso H).hom) ▷
          (Hᘁ : C)) ≫ (Hᘁ : C) ◁ ε_ (Hᘁ : C) ((Hᘁ : C)ᘁ : C) := by
      dsimp only [pivotalEvaluation, pivotalCoevaluation]
      monoidal
    _ = _ := by
      rw [Iso.inv_hom_id, id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, h]

/-- **Every endomorphism of a loop next to a strand joins the loop to a part of the strand by
a cap and a cup**: an endomorphism `φ` of `Aᘁ ⊗ L` is the cap and the cup of `A` on
`Aᘁ ⊗ (A ⊗ Z)`, for `Z = Aᘁ ⊗ L`, between the morphism `L ⟶ A ⊗ Z` that splits a strand `A`
off the strand `L` by the coevaluation of `A` and the morphism `A ⊗ Z ⟶ L` that joins them by
`φ` and the evaluation. The composite of these two morphisms of the strand is the partial trace
of `φ`. -/
theorem whiskerLeft_comp_cupCap_comp_whiskerLeft (A L : C)
    (φ : (Aᘁ : C) ⊗ L ⟶ (Aᘁ : C) ⊗ L) :
    (Aᘁ : C) ◁ ((λ_ L).inv ≫ η_ A (Aᘁ : C) ▷ L ≫ (α_ A (Aᘁ : C) L).hom) ≫
        cupCap A ((Aᘁ : C) ⊗ L) ≫
        (Aᘁ : C) ◁ (A ◁ φ ≫ (α_ A (Aᘁ : C) L).inv ≫ pivotalEvaluation A ▷ L ≫ (λ_ L).hom) =
      φ := by
  have h1 := ExactPairing.coevaluation_evaluation A (Aᘁ : C)
  have h2 := pivotalCoevaluation_whiskerRight_comp_whiskerLeft_pivotalEvaluation A
  calc
    _ = 𝟙 _ ⊗≫ ((Aᘁ : C) ◁ η_ A (Aᘁ : C) ≫ (α_ (Aᘁ : C) A (Aᘁ : C)).inv ≫
          ε_ A (Aᘁ : C) ▷ (Aᘁ : C)) ▷ L ⊗≫
        (pivotalCoevaluation A ▷ ((Aᘁ : C) ⊗ L) ≫ ((Aᘁ : C) ⊗ A) ◁ φ) ⊗≫
        (Aᘁ : C) ◁ pivotalEvaluation A ▷ L ⊗≫ 𝟙 _ := by
      dsimp only [cupCap]
      monoidal
    _ = 𝟙 _ ⊗≫ ((Aᘁ : C) ◁ η_ A (Aᘁ : C) ≫ (α_ (Aᘁ : C) A (Aᘁ : C)).inv ≫
          ε_ A (Aᘁ : C) ▷ (Aᘁ : C)) ▷ L ⊗≫
        (𝟙_ C ◁ φ ≫ pivotalCoevaluation A ▷ ((Aᘁ : C) ⊗ L)) ⊗≫
        (Aᘁ : C) ◁ pivotalEvaluation A ▷ L ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((Aᘁ : C) ◁ η_ A (Aᘁ : C) ≫ (α_ (Aᘁ : C) A (Aᘁ : C)).inv ≫
          ε_ A (Aᘁ : C) ▷ (Aᘁ : C)) ▷ L ⊗≫ φ ⊗≫
        (pivotalCoevaluation A ▷ (Aᘁ : C) ≫ (α_ (Aᘁ : C) A (Aᘁ : C)).hom ≫
          (Aᘁ : C) ◁ pivotalEvaluation A) ▷ L ⊗≫ 𝟙 _ := by
      monoidal
    _ = φ := by
      rw [h1, h2]
      monoidal

end Pivotal

section Compare

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

variable {C M} in
/-- **The relations that let a strand cross a vertex are the relations of a strand next to the
vertex**: they are spanned by the relations for the endomorphisms that join the loop to the
strand by a cap and a cup. There the strand of the graph across the dart `d₀` is split into a
strand coloured like the loop and the remaining strands `Z` by `u` and put together again by
`v`; in the graph with the loop the first strand runs around the vertex of `d₀` on the other
side, across all the other edges at the vertex. -/
theorem crossRelations_eq_span_cupCap [RightRigidCategory C] [PivotalCategoryB C]
    (hbase : ∀ f, M.face (base f) = f) :
    crossRelations k C M o base = Submodule.span k
      {x | ∃ (A : C) (G : Graph C M o base) (d₀ : D) (Z : C)
          (u : leg M o G.1 d₀ ⟶ loopAt (M.vert d₀) A (M.vert d₀) ⊗ Z)
          (v : loopAt (M.vert d₀) A (M.vert d₀) ⊗ Z ⟶ leg M o G.1 d₀),
          d₀ ∈ walk M (base (M.face d₀)) ∧
          x = couponMk k o base (loopAt (M.vert d₀) A)
                (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _) G.1 G.2
                (couponAt o (loopAt (M.vert d₀) A) G.1 d₀
                  (((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ◁ u ≫
                    cupCap (loopAt (M.vert d₀) A (M.vert d₀)) Z ≫
                    ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ◁ v)) -
              mk k M o base G.1 (fun f => G.2 f ≫
                listMap (legAt o G.1 d₀ (u ≫ v)) (walk M (base f)))} := by
  rw [crossRelations_eq_span_contract k o base hbase]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨A, G, d₀, φ, hd₀, rfl⟩
    refine Submodule.subset_span ⟨A, G, d₀,
      ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀,
      (λ_ (leg M o G.1 d₀)).inv ≫ η_ (loopAt (M.vert d₀) A (M.vert d₀)) _ ▷ leg M o G.1 d₀ ≫
        (α_ _ _ _).hom,
      loopAt (M.vert d₀) A (M.vert d₀) ◁ φ ≫ (α_ _ _ _).inv ≫
        pivotalEvaluation (loopAt (M.vert d₀) A (M.vert d₀)) ▷ leg M o G.1 d₀ ≫ (λ_ _).hom,
      hd₀, ?_⟩
    rw [whiskerLeft_comp_cupCap_comp_whiskerLeft]
    simp only [traceLeft, Category.assoc]
  · rintro _ ⟨A, G, d₀, Z, u, v, hd₀, rfl⟩
    refine Submodule.subset_span ⟨A, G, d₀,
      ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ◁ u ≫
        cupCap (loopAt (M.vert d₀) A (M.vert d₀)) Z ≫
        ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ◁ v, hd₀, ?_⟩
    rw [traceLeft_whiskerLeft_comp, traceLeft_cupCap, Category.id_comp]

/-- **The loop relations are crossing relations**: a closed loop around a vertex is a loop
joined to a strand by the identity, whose partial trace is the dimension of the colour of the
loop. Here the category is spherical, the endomorphisms of its unit object are the scalars, and
`base f` is a side of the face `f` for every face `f`. -/
theorem loopRelations_le_crossRelations [RightRigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hbase : ∀ f, M.face (base f) = f) :
    loopRelations k C M o base ≤ crossRelations k C M o base := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨p, A, G, rfl⟩
  obtain ⟨d₀, rfl⟩ := M.vert_surjective p
  have hgen : couponMk k o base (loopAt (M.vert d₀) A)
        (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _) G.1 G.2
        (couponAt o (loopAt (M.vert d₀) A) G.1 d₀ (𝟙 _)) -
      mk k M o base G.1 (fun f => G.2 f ≫
        listMap (legAt o G.1 d₀ (traceLeft _ _ (𝟙 _))) (walk M (base f))) ∈
      crossRelations k C M o base :=
    couponMk_sub_mk_mem_crossRelations k o base A G d₀ (𝟙 _)
      ((mem_walk_base_iff M hbase _ _).2 rfl)
  have h1 : couponMk k o base (loopAt (M.vert d₀) A)
        (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _) G.1 G.2
        (couponAt o (loopAt (M.vert d₀) A) G.1 d₀ (𝟙 _)) =
      mk k M o base (graphWithLoops C o base (loopAt (M.vert d₀) A) G).1
        (graphWithLoops C o base (loopAt (M.vert d₀) A) G).2 := by
    rw [couponMk_couponAt_id]
    dsimp only [loops]
    rw [cornerLoops_mk]
    rfl
  have h2 : mk k M o base G.1 (fun f => G.2 f ≫
      listMap (legAt o G.1 d₀ (traceLeft (loopAt (M.vert d₀) A (M.vert d₀)) (leg M o G.1 d₀)
        (𝟙 _))) (walk M (base f))) =
      PivotalCategoryB.scalarDim k A • mk k M o base G.1 G.2 := by
    rw [traceLeft_id_eq_smul k hunit, mk_comp_listMap_legAt_smul o base hbase, legAt_id,
      loopAt_of_eq rfl A]
    simp only [listMap_id, Category.comp_id]
  rw [h1, h2] at hgen
  exact hgen

/-- **For a spherical fusion category, the crossing relations follow from the loop
relations**: the plaquette operator of a vertex absorbs a loop around the vertex that is joined
to a strand, and it is the identity up to loop relations. Here the field is algebraically closed
of characteristic zero and `base f` is a side of the face `f` for every face `f`. -/
theorem crossRelations_le_loopRelations [IsAlgClosed k] [CharZero k] [RigidCategory C]
    [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] (hbase : ∀ f, M.face (base f) = f) :
    crossRelations k C M o base ≤ loopRelations k C M o base := by
  rw [crossRelations_eq_span_contract k o base hbase]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨A, G, d₀, φ, -, rfl⟩
  have hφ : ((loopAtIso (rfl : M.vert d₀ = M.vert d₀) A).invᘁ ▷ leg M o G.1 d₀) ≫
      ((loopAtIso (rfl : M.vert d₀ = M.vert d₀) A).homᘁ ▷ leg M o G.1 d₀ ≫ φ ≫
        (loopAtIso (rfl : M.vert d₀ = M.vert d₀) A).invᘁ ▷ leg M o G.1 d₀) ≫
      ((loopAtIso (rfl : M.vert d₀ = M.vert d₀) A).homᘁ ▷ leg M o G.1 d₀) = φ := by
    rw [Category.assoc, Category.assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight,
      ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id, id_whiskerRight,
      Category.id_comp, Category.comp_id]
  have hL : couponMk k o base (loopAt (M.vert d₀) A)
        (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _) G.1 G.2
        (couponAt o (loopAt (M.vert d₀) A) G.1 d₀ φ) =
      loopCoupon k o base (rfl : M.vert d₀ = M.vert d₀) G.1 G.2 A
        ((loopAtIso (rfl : M.vert d₀ = M.vert d₀) A).homᘁ ▷ leg M o G.1 d₀ ≫ φ ≫
          (loopAtIso (rfl : M.vert d₀ = M.vert d₀) A).invᘁ ▷ leg M o G.1 d₀) := by
    dsimp only [loopCoupon]
    rw [hφ]
  have ht := traceLeft_conj (loopAtIso (rfl : M.vert d₀ = M.vert d₀) A)
    ((loopAtIso (rfl : M.vert d₀ = M.vert d₀) A).homᘁ ▷ leg M o G.1 d₀ ≫ φ ≫
      (loopAtIso (rfl : M.vert d₀ = M.vert d₀) A).invᘁ ▷ leg M o G.1 d₀)
  rw [hφ] at ht
  have h := sub_plaquette_apply_mem k M o base (M.vert d₀)
    (couponMk k o base (loopAt (M.vert d₀) A)
        (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _) G.1 G.2
        (couponAt o (loopAt (M.vert d₀) A) G.1 d₀ φ) -
      mk k M o base G.1 (fun f => G.2 f ≫
        listMap (legAt o G.1 d₀ (traceLeft _ _ φ)) (walk M (base f))))
  rw [map_sub, hL, plaquette_loopCoupon k o base hbase, ← ht, sub_self, sub_zero] at h
  rw [hL]
  exact h

/-- **For a spherical fusion category over an algebraically closed field of characteristic
zero, the relations that let a strand cross a vertex are spanned by the relations that remove a
closed loop around a vertex.** Here `base f` is a side of the face `f` for every face `f`. -/
theorem crossRelations_eq_loopRelations [IsAlgClosed k] [CharZero k] [RigidCategory C]
    [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] (hbase : ∀ f, M.face (base f) = f) :
    crossRelations k C M o base = loopRelations k C M o base :=
  le_antisymm (crossRelations_le_loopRelations k C M o base hbase)
    (loopRelations_le_crossRelations k C M o base IsFusion.unit_end hbase)

/-- The vectors that vanish in the string-net space of the closed surface are the combinations
of the relations that let a strand cross a vertex. -/
theorem ker_toClosed [RightRigidCategory C] [PivotalCategoryB C] :
    LinearMap.ker (toClosed k C M o base) = crossRelations k C M o base :=
  Submodule.ker_mkQ _

/-- **A vector of the string-net space and its image under a plaquette operator have the same
class in the string-net space of the closed surface**, for a spherical fusion category over an
algebraically closed field of characteristic zero. Here `base f` is a side of the face `f` for
every face `f`. -/
theorem toClosed_comp_plaquette [IsAlgClosed k] [CharZero k] [RigidCategory C]
    [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] (hbase : ∀ f, M.face (base f) = f)
    (p : V) : toClosed k C M o base ∘ₗ plaquette k M o base p = toClosed k C M o base := by
  refine LinearMap.ext fun x => ((Submodule.Quotient.eq _).2 ?_).symm
  exact loopRelations_le_crossRelations k C M o base IsFusion.unit_end hbase
    (sub_plaquette_apply_mem k M o base p x)

/-- **The space of ground states is the string-net space of the closed surface**: for a
spherical fusion category over an algebraically closed field of characteristic zero, the map
from the string-net space of the surface without the vertices to the string-net space of the
closed surface restricts to a bijection from the space of the vectors fixed by every plaquette
operator. Here `base f` is a side of the face `f` for every face `f`. -/
theorem bijective_toClosed_comp_subtype_plaquette [IsAlgClosed k] [CharZero k] [RigidCategory C]
    [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] (hbase : ∀ f, M.face (base f) = f) :
    Function.Bijective (toClosed k C M o base ∘ₗ
      (⨅ p, LinearMap.ker (plaquette k (C := C) M o base p - 1)).subtype) := by
  change Function.Bijective ((crossRelations k C M o base).mkQ ∘ₗ _)
  rw [crossRelations_eq_loopRelations k C M o base hbase]
  exact bijective_mkQ_comp_subtype_plaquette k M o base hbase

end Compare

end StringNet
