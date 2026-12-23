/-
The contraction round a line in a projective plane for opposite roots of the twists.
-/
import Canon.Lemmas.StatementNotions.ShadowCircles.SwappedSheets

/-!
# Opposite roots where two sheets are swapped

A disc is glued to a projective plane along a line.  If all square roots of the twists change their
signs, the contraction round the line changes its sign too, while the dimensions of the multiplicity
spaces stay.  The complex may lie on any points.

## Main definitions

* `StatementNotions.ShadowCircles.listedFrame`: a frame that goes round the line.

## Main results

* `StatementNotions.ShadowCircles.vertexEdgeFactor_neg`: the contraction for the opposite roots.
-/

open CategoryTheory TensorCat

noncomputable section

namespace StatementNotions.ShadowCircles

open FurtherTheory.ShadowFrames Geometry Geometry.SimplicialComplex
  Geometry.SimplicialComplex.TriangleModel

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}
  {p : Fin 7 → E} (h : IsListed T planeTriangles p)

include h in
/-- Orders of the triangles, by numbers. -/
theorem isOrderedFace_listed_iff (i j l : Fin 7) : T.IsOrderedFace ![p i, p j, p l] ↔
    i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ ∃ t ∈ planeTriangles, {i, j, l} ⊆ t := by
  have e : ({p i, p j, p l} : Finset E) = ({i, j, l} : Finset (Fin 7)).image p := by
    simp [Finset.image_insert]
  rw [isOrderedFace_triple, e, h.image_mem_faces, h.injective.ne_iff, h.injective.ne_iff,
    h.injective.ne_iff, and_iff_right (Finset.insert_nonempty _ _)]

/-- A frame that goes round the line, for the complex on other points. -/
def listedFrame : T.GermFrame where
  side w x l := p (planeSide (IsListed.number p w) (IsListed.number p x) l)
  isFirst w x := IsListed.number p x = planePair (IsListed.number p w) 0
  pairNumbering w l := p (planePair (IsListed.number p w) l)
  quadNumbering _ _ := 0
  side_spec w x hs := by
    obtain ⟨i, j, rfl, rfl, hij, hc⟩ := (h.isSingularEdge_iff card_planeTriangles w x).1 hs
    have key : ∀ i, ∀ j ∈ nbrs planeTriangles i, Function.Injective (planeSide i j) ∧ ∀ l,
        (i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ ∃ t ∈ planeTriangles, {i, j, l} ⊆ t) ↔
          ∃ m, planeSide i j m = l := by
      decide +kernel
    obtain ⟨h1, h2⟩ := key i j (by simp [nbrs, hij, hc])
    simp only [h.number_apply]
    refine ⟨h.injective.comp h1, fun y => ⟨fun hy => ?_, ?_⟩⟩
    · obtain ⟨l, rfl⟩ := h.eq_image_of_mem_faces hy.2
        (Finset.mem_image_of_mem ![p i, p j, y] (Finset.mem_univ 2))
      exact ((h2 l).1 ((isOrderedFace_listed_iff h i j l).1 hy)).imp fun _ => congrArg p
    · rintro ⟨m, rfl⟩
      exact (isOrderedFace_listed_iff h i j _).2 ((h2 _).2 ⟨m, rfl⟩)
  isFirst_spec w x hs := by
    obtain ⟨i, j, rfl, rfl, hij, hc⟩ := (h.isSingularEdge_iff card_planeTriangles w x).1 hs
    rw [h.number_apply, h.number_apply]
    have key : ∀ i, ∀ j ∈ nbrs planeTriangles i, j = planePair i 0 ↔ ¬i = planePair j 0 := by
      decide +kernel
    exact key i j (by simp [nbrs, hij, hc])
  pair_spec w hw := by
    obtain ⟨i, rfl⟩ := h.exists_eq_of_branches card_planeTriangles (ne_of_eq_of_ne hw two_ne_zero)
    rw [h.ncard_branches card_planeTriangles] at hw
    have key : ∀ i, (nbrs planeTriangles i).card = 2 →
        Finset.univ.image (planePair i) = nbrs planeTriangles i ∧ ∀ l : Fin 3,
          ∃ t ∈ planeTriangles,
            Near planeTriangles i {i, planePair i 0, planeSide i (planePair i 0) l} t ∧
            Near planeTriangles i t {i, planePair i 1, planeSide i (planePair i 1) l.rev} := by
      decide +kernel
    obtain ⟨hr, hc⟩ := key i hw
    simp only [h.number_apply]
    refine ⟨?_, fun l => ?_⟩
    · rw [h.branches_eq card_planeTriangles, ← hr, Finset.coe_image, Finset.coe_univ,
        Set.image_univ, Set.range_comp']
    · obtain ⟨t, -, h1, h2⟩ := hc l
      have h3 : T.SameCorner (p i) _ _ := (h.sameCorner_of_near card_planeTriangles h1).trans
        (h.sameCorner_of_near card_planeTriangles h2)
      simpa [Finset.image_insert] using h3
  quad_spec w hw := by
    obtain ⟨i, rfl⟩ := h.exists_eq_of_branches card_planeTriangles (ne_of_eq_of_ne hw four_ne_zero)
    rw [h.ncard_branches card_planeTriangles] at hw
    exact absurd hw (by revert i; decide +kernel)

universe w v u

variable {ι : Type*} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {V : ι → C} (r : ι → k) {ε : T.RegionOrientation} {col : Finset E → ι}

/-- A transposition of two legs for the opposite roots of the twists is the opposite one. -/
theorem relist_neg {E : Type*} [DecidableEq E] {leg : E → ι × Bool} {p q : Fin 3 → E} (h : q ≠ p)
    (h' : q = ![p 1, p 0, p 2]) (f : multiplicitySpace V (leg (p 0)) (leg (p 1)) (leg (p 2))) :
    relist k V (fun i => -r i) leg p q f = (-1 : k) • relist k V r leg p q f := by
  have e : ∀ {x y z : ι × Bool} (f : multiplicitySpace V x y z),
      swapFirst k V (fun i => -r i) f = (-1 : k) • swapFirst k V r f := fun f => by
    rw [swapFirst, swapFirst, smul_smul, neg_mul_neg, div_neg, neg_one_mul]
  rw [relist, if_neg h, if_pos h', relist, if_neg h, if_pos h', e, recast, recast]
  split_ifs
  · rw [Linear.smul_comp]
  · rw [smul_zero]

/-- With the opposite roots of the twists the vector at one germ of the line is the opposite one,
and the others are the same. -/
theorem germVector_neg (s : EdgeStates k V ε (listedFrame h) col) (w x : E) :
    germVector k θ V (fun i => -r i) ε (listedFrame h) col s w x =
      (if w = p 0 ∧ x = p 2 then (-1 : k) else 1) •
        germVector k θ V r ε (listedFrame h) col s w x := by
  by_cases h1 : T.IsSingularEdge w x ∧ (listedFrame h).isFirst w x
  · rw [germVector, dif_pos h1, germVector, dif_pos h1, if_neg, one_smul]
    rintro ⟨rfl, rfl⟩
    exact absurd h1.2 (by simp [listedFrame, h.number_apply, planePair])
  by_cases h2 : T.IsSingularEdge x w ∧ (listedFrame h).isFirst x w
  · rw [germVector, dif_neg h1, dif_pos h2, germVector, dif_neg h1, dif_pos h2]
    obtain ⟨i, j, rfl, rfl, hij, hc⟩ := (h.isSingularEdge_iff card_planeTriangles x w).1 h2.1
    obtain rfl : j = planePair i 0 := by simpa [listedFrame, h.number_apply] using h2.2
    have hside : ∀ i j, (listedFrame h).side (p i) (p j) = p ∘ planeSide i j := fun i j => by
      ext l : 1
      simp [listedFrame, h.number_apply]
    by_cases hi : i = 2
    · subst hi
      rw [if_pos ⟨rfl, rfl⟩]
      refine relist_neg r ?_ ?_ _
      · rw [hside, hside]
        intro e
        have := congrFun e 0
        simp [planePair, planeSide, h.injective.eq_iff] at this
      · rw [hside, hside]
        ext l : 1
        fin_cases l <;> rfl
    · rw [if_neg fun e => hi (h.injective e.2), one_smul]
      have hq : (listedFrame h).side (p (planePair i 0)) (p i) =
          ![(listedFrame h).side (p i) (p (planePair i 0)) 2,
            (listedFrame h).side (p i) (p (planePair i 0)) 1,
            (listedFrame h).side (p i) (p (planePair i 0)) 0] := by
        rw [hside, hside]
        have key : ∀ i, planePair i 0 ∈ nbrs planeTriangles i → i ≠ 2 →
            planeSide (planePair i 0) i = ![planeSide i (planePair i 0) 2,
              planeSide i (planePair i 0) 1, planeSide i (planePair i 0) 0] := by
          decide +kernel
        rw [key i (by simp [nbrs, hij, hc]) hi]
        ext l : 1
        fin_cases l <;> rfl
      rw [relist, if_pos hq, relist, if_pos hq]
  · rw [germVector, dif_neg h1, dif_neg h2, germVector, dif_neg h1, dif_neg h2, smul_zero]

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]

/-- **With the opposite roots of the twists** the contraction round the line is the opposite one. -/
theorem vertexEdgeFactor_neg :
    vertexEdgeFactor k θ V (fun i => -r i) ε (listedFrame h) col =
      -vertexEdgeFactor k θ V r ε (listedFrame h) col := by
  have := finite_nodes (T := T) h.finite_faces
  have h2 : Finite {w // (T.branches w).ncard = 2} :=
    .of_injective (Sum.inl : _ → Nodes T) Sum.inl_injective
  have h4 : IsEmpty {w // (T.branches w).ncard = 4} := ⟨fun ⟨w, hw⟩ => by
    obtain ⟨i, rfl⟩ := h.exists_eq_of_branches card_planeTriangles (ne_of_eq_of_ne hw four_ne_zero)
    rw [h.ncard_branches card_planeTriangles] at hw
    revert i
    decide +kernel⟩
  have h0 : (T.branches (p 0)).ncard = 2 := by
    rw [h.ncard_branches card_planeTriangles]
    decide +kernel
  have hp : ∀ s (w : {w // (T.branches w).ncard = 2}),
      pairValue k θ V (fun i => -r i) ε (listedFrame h) col s w =
        (if w.1 = p 0 then -1 else 1) * pairValue k θ V r ε (listedFrame h) col s w := by
    rintro s ⟨w, hw⟩
    obtain ⟨i, rfl⟩ := h.exists_eq_of_branches card_planeTriangles (ne_of_eq_of_ne hw two_ne_zero)
    have e : ∀ l, (listedFrame h).pairNumbering (p i) l = p (planePair i l) := fun l => by
      simp [listedFrame, h.number_apply]
    have h1 : i = 0 → planePair i 0 = 1 ∧ planePair i 1 = 2 := by
      rintro rfl
      exact ⟨rfl, rfl⟩
    have hc : ∀ (c : k) {x y z x' y' z' : ι × Bool} (f : multiplicitySpace V x y z),
        recast V (c • f) = c • (recast V f : multiplicitySpace V x' y' z') :=
      fun c _ _ _ _ _ _ f => (isLinearMap_recast (k := k) (V := V)).map_smul c f
    simp only [pairValue, germVector_neg, e, h.injective.eq_iff, hc]
    rw [if_neg (fun h' => absurd ((h1 h'.1).1.symm.trans h'.2) (by decide)), one_smul,
      Shadow.multiplicityPairing_eq_pairForm, Shadow.multiplicityPairing_eq_pairForm, map_smul,
      smul_eq_mul]
    congr 1
    exact if_congr (and_iff_left_of_imp fun h' => (h1 h').2) rfl rfl
  have e4 : ∀ f : {w // (T.branches w).ncard = 4} → k, ∏ᶠ w, f w = 1 :=
    fun f => finprod_of_isEmpty f
  simp only [vertexEdgeFactor, ← finsum_neg_distrib, e4, mul_one]
  refine finsum_congr fun s => ?_
  rw [finprod_congr (hp s), finprod_mul_distrib (Set.toFinite _) (Set.toFinite _),
    finprod_eq_single _ ⟨p 0, h0⟩ fun w hw => if_neg fun e => hw (Subtype.ext e), if_pos rfl,
    neg_one_mul]

end StatementNotions.ShadowCircles
