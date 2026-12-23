import Canon.Lemmas.StringNet.LoopAdditive
import Canon.Lemmas.StringNet.LoopUnit
import Canon.Lemmas.StringNet.NegBlock
import Canon.Lemmas.StringNet.VertexAdd
import Canon.Lemmas.StringNet.VertexLoops
import Canon.Lemmas.StringNet.VertexMoveState
import Canon.Lemmas.StringNet.VertexNet

/-!
# Loops and the erasure of a vertex

The map of string-net spaces that erases a vertex of valency two intertwines the operators
that add loops around the vertices: a loop around the erased vertex becomes a loop in a disc,
which is the dimension of its colour.

## Main results

* `StringNet.mk_comp_signedMap_eq_smul`: a pair of families of morphisms on the strands of a
  coloured graph whose composite is a scalar on one strand and the identity on the others
  multiplies the class of the graph by the scalar.
* `StringNet.eraseVertexNetOfCompatible_comp_loops`: erasing a vertex after adding loops is adding
  loops
  after erasing the vertex, times the scalar of the loop around the erased vertex.
* `StringNet.eraseVertexNetOfCompatible_comp_loops_loopAt_vertMap`,
  `StringNet.eraseVertexNetOfCompatible_comp_loops_loopAt_vert`: the cases of a single loop around
      a vertex
  that is kept, and around the erased vertex.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Pair

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- On a strand of sign `false` the action of a pair of morphisms whose second member is the
identity is the identity. -/
theorem signedMap_id_right_of_eq_false {s : Bool} (hs : s = false) {X : C} (f : X ⟶ X) :
    𝟙 (signed s X) = signedMap s f (𝟙 X) := by
  subst hs
  exact rightAdjointMate_id.symm

/-- On a strand of sign `true` the action of a pair of morphisms whose first member is a
scalar is that scalar. -/
theorem signedMap_smul_id_of_eq_true {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    {s : Bool} (hs : s = true) (c : k) {X : C} :
    signedMap s (c • 𝟙 X) (𝟙 X) = c • 𝟙 (signed s X) := by
  subst hs
  rfl

end Pair

section Space

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : F → D}

/-- Two families of morphisms `β e : X e ⟶ Y e` and `γ e : Y e ⟶ X e` on the strands of a
coloured graph, such that `β e ≫ γ e` is the identity on every strand but one, where it is the
scalar `c`: the graph with `β` absorbed in the vertices at the positive ends of the strands and
the duals of `γ` at the negative ends is `c` times the graph. -/
theorem mk_comp_signedMap_eq_smul (hbase : ∀ f, M.face (base f) = f) {X Y : E → C}
    (β : ∀ e, X e ⟶ Y e) (γ : ∀ e, Y e ⟶ X e) (e₀ : E) (c : k)
    (h₀ : β e₀ ≫ γ e₀ = c • 𝟙 (X e₀)) (h : ∀ e, e ≠ e₀ → β e ≫ γ e = 𝟙 (X e))
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    mk k M o base Y (fun f => ψ f ≫
        listMap (fun d => signedMap (o.1 d) (β (M.edge d)) (γ (M.edge d))) (walk M (base f))) =
      c • mk k M o base X ψ := by
  obtain ⟨d₀, rfl, hs⟩ := exists_edge_eq_and_sign M o e₀ true
  have hslide := mk_slide (k := k) (M := M) (o := o) (base := base) γ
    (fun f => ψ f ≫ listMap (fun d => signedToMixed (o.1 d) (X (M.edge d)) ≫
      mixedMap (o.1 d) (β (M.edge d)) (𝟙 (X (M.edge d)))) (walk M (base f)))
  simp only [Category.assoc, ← listMap_comp, signedToMixed_mixedMap_toSource,
    signedToMixed_mixedMap_toTarget, Category.comp_id] at hslide
  rw [hslide]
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
  refine mk_smul (M.face d₀) c (fun f' hf' => ?_) ?_
  · rw [← listMap_congr (fun d hd => hu d (fun hdd => hf'
      (by rw [← hdd]; exact ((mem_walk_base_iff M hbase f' d).1 hd).symm))), listMap_id,
      Category.comp_id]
  · rw [listMap_smul_of_mem d₀ c (fun d hd => hu d hd) hu₀ (nodup_walk M _)
      ((mem_walk_base_iff M hbase _ _).2 rfl), listMap_id, Linear.comp_smul, Category.comp_id]

end Space

section Erase

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The merged edge is the one edge of the new map whose positive dart is an end of the merged
edge. -/
theorem exists_isMerged_posDart_iff (h : M.IsVertexErasure M' ι d) (o' : Orientation M') :
    ∃ e₀ : E', ∀ e, isMerged M ι d (posDart M' o' e) = true ↔ e = e₀ := by
  obtain ⟨x₀, hx₀⟩ := h.exists_eq_flip
  refine ⟨M'.edge x₀, fun e => ?_⟩
  rw [isMerged_eq_true_iff, ← edge_posDart M' o' e, eq_comm (a := M'.edge (posDart M' o' e)),
    M'.edge_eq_iff, edge_posDart]
  constructor
  · rintro (h1 | h1)
    · exact Or.inl (h.injective (h1.trans hx₀.symm))
    · exact Or.inr (h.injective (h1.trans (h.flip_apply_flip x₀ hx₀).symm))
  · rintro (h1 | h1)
    · exact Or.inl (h1 ▸ hx₀)
    · exact Or.inr (h1 ▸ h.flip_apply_flip x₀ hx₀)

/-- **Loops and the erasure of a vertex.** Erasing a vertex of valency two after adding loops
coloured `a v` around the vertices is adding the loops around the vertices that are kept after
erasing the vertex, times the scalar `c` of the loop around the erased vertex: the coevaluation
of its colour followed by the pivotal evaluation. -/
theorem eraseVertexNetOfCompatible_comp_loops (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (a : V → C) (a' : V' → C)
    (ha : ∀ x, a' (M'.vert x) = a (M.vert (ι x))) (c : k)
    (hc : η_ (a (M.vert d)) ((a (M.vert d))ᘁ : C) ≫ pivotalEvaluation (a (M.vert d)) =
      c • 𝟙 (𝟙_ C)) :
    eraseVertexNetOfCompatible k h ho hbase hbase' ∘ₗ loops k M o base a =
      c • (loops k M' o' base' a' ∘ₗ eraseVertexNetOfCompatible k h ho hbase hbase') := by
  obtain ⟨e₀, he₀⟩ := exists_isMerged_posDart_iff h o'
  apply hom_ext
  intro X ψ
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  dsimp only [loops]
  rw [cornerLoops_mk, eraseVertexNetOfCompatible_mk, eraseVertexNetOfCompatible_mk, cornerLoops_mk]
  simp only [cornerVertex_comp_wordIso h ho hbase a a' ha]
  refine mk_comp_signedMap_eq_smul hbase' (eraseVertexLoopSplit h ho a a' ha X)
    (eraseVertexLoopJoin h ho a a' ha X) e₀ c ?_ (fun e he => ?_) _
  · rw [eraseVertexLoopSplit_comp_eraseVertexLoopJoin k h ho a a' ha X c hc, (he₀ e₀).2 rfl]
    rfl
  · rw [eraseVertexLoopSplit_comp_eraseVertexLoopJoin k h ho a a' ha X c hc,
      Bool.eq_false_iff.2 fun hm => he ((he₀ e).1 hm)]
    exact one_smul k _

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The coevaluation of an object equal to the unit object, followed by the pivotal evaluation,
is the identity. -/
theorem coevaluation_comp_pivotalEvaluation_of_eq_unit {A : C} (hA : A = 𝟙_ C) :
    η_ A (Aᘁ : C) ≫ pivotalEvaluation A = 𝟙 (𝟙_ C) := by
  subst hA
  rw [pivotalEvaluation_unit, ← leftUnitor_naturality, ← Category.assoc,
    coevaluation_comp_unitDualIso_hom, unitors_equal, Iso.inv_hom_id]

section Assembly

variable (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f)) (hbase' : ∀ f, M'.face (base' f) = f)

/-- **A loop around a vertex that is kept.** Erasing a vertex of valency two after adding a
loop around another vertex is adding the loop around that vertex after erasing the vertex. -/
theorem eraseVertexNetOfCompatible_comp_loops_loopAt_vertMap (p' : V') (X : C) :
    eraseVertexNetOfCompatible k h ho hbase hbase' ∘ₗ loops k M o base (loopAt (h.vertMap p') X) =
      loops k M' o' base' (loopAt p' X) ∘ₗ eraseVertexNetOfCompatible k h ho hbase hbase' := by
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
  have key := eraseVertexNetOfCompatible_comp_loops k h ho hbase hbase' (loopAt (h.vertMap p') X)
    (loopAt p' X) ha 1
    (by rw [coevaluation_comp_pivotalEvaluation_of_eq_unit (loopAt_of_ne hp X), one_smul])
  rw [key, one_smul]

/-- **A loop around the erased vertex.** Erasing a vertex of valency two after adding a loop
around it multiplies the map that erases the vertex by the dimension of the colour of the
loop: the loop bounds a disc once the vertex is filled in. -/
theorem eraseVertexNetOfCompatible_comp_loops_loopAt_vert [IsSpherical C]
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X : C) :
    eraseVertexNetOfCompatible k h ho hbase hbase' ∘ₗ loops k M o base (loopAt (M.vert d) X) =
      PivotalCategoryB.scalarDim k X • eraseVertexNetOfCompatible k h ho hbase hbase' := by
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
  have key := eraseVertexNetOfCompatible_comp_loops k h ho hbase hbase' (loopAt (M.vert d) X)
    (fun _ => 𝟙_ C) ha (PivotalCategoryB.scalarDim k X) (hc _ (loopAt_of_eq rfl X))
  rw [key, loops_unit, LinearMap.id_comp]

end Assembly

end Erase

end StringNet
