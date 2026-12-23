/-
Loops around the vertices and the erasure of a vertex on an extended surface.
-/
import Canon.Lemmas.StringNet.ExtendedLoopUnit
import Canon.Lemmas.StringNet.ExtendedVertexLoops
import Canon.Lemmas.StringNet.ExtendedVertexNet
import Canon.Lemmas.StringNet.VertexNetLoop

/-!
# Loops and the erasure of a vertex on an extended surface

The map `StringNet.extendedEraseVertexNet` that bundles the strands at an erased vertex carries
the loops around the vertices that are kept to loops around these vertices, and a loop around
the erased vertex to the dimension of its colour, as on a closed surface.

## Main results

* `StringNet.extendedMk_comp_signedMap_eq_smul`: a pair of families of morphisms whose
  composites are scalars multiplies the class of a coloured graph.
* `StringNet.extendedEraseVertexNet_comp_extendedLoops`: erasing the vertex after adding loops.
* `StringNet.extendedEraseVertexNet_comp_extendedLoops_loopAt_vertMap`,
  `StringNet.extendedEraseVertexNet_comp_extendedLoops_loopAt_vert`: a single loop.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Space

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : F → D} {Y : F → Option (Center C)}

/-- Two families of morphisms on the strands of a coloured graph on an extended surface whose
composite is the identity on every strand but one, where it is the scalar `c`: the graph with
them absorbed at the two ends of the strands is `c` times the graph. -/
theorem extendedMk_comp_signedMap_eq_smul (hbase : ∀ f, M.face (base f) = f) {X X₂ : E → C}
    (β : ∀ e, X e ⟶ X₂ e) (γ : ∀ e, X₂ e ⟶ X e) (e₀ : E) (c : k)
    (h₀ : β e₀ ≫ γ e₀ = c • 𝟙 (X e₀)) (h : ∀ e, e ≠ e₀ → β e ≫ γ e = 𝟙 (X e))
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) :
    extendedMk k M o base Y X₂ (fun f => ψ f ≫
        listMap (fun d => signedMap (o.1 d) (β (M.edge d)) (γ (M.edge d))) (walk M (base f))) =
      c • extendedMk k M o base Y X ψ := by
  obtain ⟨d₀, rfl, hs⟩ := exists_edge_eq_and_sign M o e₀ true
  rw [extendedMk_comp_signedMap k o base Y β γ ψ]
  have hu : ∀ d, d ≠ d₀ →
      𝟙 (leg M o X d) =
        signedMap (o.1 d) (β (M.edge d) ≫ γ (M.edge d)) (𝟙 (X (M.edge d))) := by
    intro d hd
    by_cases he : M.edge d = M.edge d₀
    · have hsd : o.1 d = false := by rw [sign_eq_not_of_edge_eq M o he hd, hs]; rfl
      exact signedMap_id_right_of_eq_false hsd _
    · rw [h _ he]
      exact (signedMap_id _ _).symm
  have hu₀ : signedMap (o.1 d₀) (β (M.edge d₀) ≫ γ (M.edge d₀)) (𝟙 (X (M.edge d₀))) =
      c • 𝟙 (leg M o X d₀) := by
    rw [h₀]
    exact signedMap_smul_id_of_eq_true hs c
  refine extendedMk_smul (M.face d₀) c (fun f' hf' => ?_) ?_
  · rw [← listMap_congr (fun d hd => hu d (fun hdd => hf'
      (by rw [← hdd]; exact ((mem_walk_base_iff M hbase f' d).1 hd).symm))), listMap_id,
      Category.comp_id]
  · rw [listMap_smul_of_mem d₀ c (fun d hd => hu d hd) hu₀ (nodup_walk M _)
      ((mem_walk_base_iff M hbase _ _).2 rfl), listMap_id, Linear.comp_smul, Category.comp_id]

end Space

section Cast

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- The vertex with loops in a 2-cell, for two equal boundary values. -/
theorem eqToHom_comp_extendedCornerVertex (o : Orientation M) (base : F → D) (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      ((a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ : C))
    (X : E → C) (f : F) {y y' : Option (Center C)} (hy : y' = y)
    (ψ : discSource y ⟶ boundaryWord M o base X f) :
    eqToHom (congrArg discSource hy) ≫ extendedCornerVertex o base a κ X f y ψ =
      extendedCornerVertex o base a κ X f y' (eqToHom (congrArg discSource hy) ≫ ψ) := by
  subst hy
  exact (Category.id_comp _).trans
    (congrArg (extendedCornerVertex o base a κ X f y') (Category.id_comp ψ).symm)

end Cast

section Erase

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)}
  (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f)) (hbase' : ∀ f, M'.face (base' f) = f)
  (hY : ∀ f', Y (M.face (ι (base' f'))) = Y' f')

/-- **Loops and the erasure of a vertex on an extended surface.** Erasing a vertex of valency
two after adding loops coloured `a v` around the vertices is adding the loops around the
vertices that are kept after erasing the vertex, times the scalar `c` of the loop around the
erased vertex. -/
theorem extendedEraseVertexNet_comp_extendedLoops (a : V → C) (a' : V' → C)
    (ha : ∀ x, a' (M'.vert x) = a (M.vert (ι x))) (c : k)
    (hc : η_ (a (M.vert d)) ((a (M.vert d))ᘁ : C) ≫ pivotalEvaluation (a (M.vert d)) =
      c • 𝟙 (𝟙_ C)) :
    extendedEraseVertexNet k h ho hbase hbase' hY ∘ₗ extendedLoops k M o base Y a =
      c • (extendedLoops k M' o' base' Y' a' ∘ₗ
        extendedEraseVertexNet k h ho hbase hbase' hY) := by
  obtain ⟨e₀, he₀⟩ := exists_isMerged_posDart_iff h o'
  refine extendedHom_ext fun X ψ => ?_
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, extendedLoops_mk,
    extendedEraseVertexNet_mk, extendedEraseVertexNet_mk, extendedLoops_mk]
  simp only [restrictVertices, eqToHom_comp_extendedCornerVertex _ _ _ _ _ _ (hY _).symm,
    extendedCornerVertex_comp_wordIso h ho hbase a a' ha]
  refine extendedMk_comp_signedMap_eq_smul hbase' (eraseVertexLoopSplit h ho a a' ha X)
    (eraseVertexLoopJoin h ho a a' ha X) e₀ c ?_ (fun e he => ?_) _
  · rw [eraseVertexLoopSplit_comp_eraseVertexLoopJoin k h ho a a' ha X c hc, (he₀ e₀).2 rfl]
    rfl
  · rw [eraseVertexLoopSplit_comp_eraseVertexLoopJoin k h ho a a' ha X c hc,
      Bool.eq_false_iff.2 fun hm => he ((he₀ e).1 hm)]
    exact one_smul k _

/-- **A loop around a vertex that is kept.** -/
theorem extendedEraseVertexNet_comp_extendedLoops_loopAt_vertMap (p' : V') (X : C) :
    extendedEraseVertexNet k h ho hbase hbase' hY ∘ₗ
        extendedLoops k M o base Y (loopAt (h.vertMap p') X) =
      extendedLoops k M' o' base' Y' (loopAt p' X) ∘ₗ
        extendedEraseVertexNet k h ho hbase hbase' hY := by
  have hp : M.vert d ≠ h.vertMap p' := fun hp => by
    have hmem : M.vert d ∈ Set.range h.vertMap := ⟨p', hp.symm⟩
    rw [h.range_vertMap] at hmem
    exact hmem rfl
  have ha : ∀ x, loopAt p' X (M'.vert x) = loopAt (h.vertMap p') X (M.vert (ι x)) := by
    intro x
    by_cases hx : M'.vert x = p'
    · rw [loopAt_of_eq hx, loopAt_of_eq (by rw [← h.vertMap_vert, hx])]
    · rw [loopAt_of_ne hx, loopAt_of_ne (fun hx' => hx (h.vertMap_injective
        (by rw [h.vertMap_vert, hx'])))]
  rw [extendedEraseVertexNet_comp_extendedLoops k h ho hbase hbase' hY (loopAt (h.vertMap p') X)
    (loopAt p' X) ha 1
    (by rw [coevaluation_comp_pivotalEvaluation_of_eq_unit (loopAt_of_ne hp X), one_smul]),
    one_smul]

/-- **A loop around the erased vertex.** Erasing the vertex after adding a loop around it
multiplies the map that erases it by the dimension of the colour of the loop. -/
theorem extendedEraseVertexNet_comp_extendedLoops_loopAt_vert [IsSpherical C]
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X : C) :
    extendedEraseVertexNet k h ho hbase hbase' hY ∘ₗ
        extendedLoops k M o base Y (loopAt (M.vert d) X) =
      PivotalCategoryB.scalarDim k X • extendedEraseVertexNet k h ho hbase hbase' hY := by
  have ha : ∀ x : D', 𝟙_ C = loopAt (M.vert d) X (M.vert (ι x)) := by
    intro x
    refine (loopAt_of_ne (fun hx => ?_) X).symm
    have hmem : M.vert d ∈ Set.range h.vertMap := ⟨M'.vert x, by rw [h.vertMap_vert, hx]⟩
    rw [h.range_vertMap] at hmem
    exact hmem rfl
  have hc : ∀ A : C, A = X → η_ A (Aᘁ : C) ≫ pivotalEvaluation A =
      PivotalCategoryB.scalarDim k X • 𝟙 (𝟙_ C) := by
    rintro A rfl
    exact coevaluation_comp_pivotalEvaluation_eq_smul k hunit A
  rw [extendedEraseVertexNet_comp_extendedLoops k h ho hbase hbase' hY (loopAt (M.vert d) X)
    (fun _ => 𝟙_ C) ha (PivotalCategoryB.scalarDim k X) (hc _ (loopAt_of_eq rfl X)),
    extendedLoops_unit, LinearMap.id_comp]

end Erase

end StringNet
