import Canon.Lemmas.StringNet.CouponSanity
import Canon.Lemmas.StringNet.ExtendedLoops

/-!
# Loops on an extended surface that are joined to the strands they cross

A loop around a vertex of a cell decomposition of an extended surface, added to a coloured
graph dual to the decomposition, runs next to the strand of the graph across every edge at the
vertex, and crosses the strand from the marked point of an embedded disc when the vertex is
that marked point. As on a closed surface (`StringNet.couponMk`, `StringNet.loopCoupon`), this
file treats the classes of the graphs in which a loop and a strand are joined, where they cross
an edge, by an endomorphism of the two strands together.

## Main definitions and results

* `StringNet.extendedCouponMk`: the class of the graph with loops in which every leg, with the
  loops next to it, passes through an endomorphism.
* `StringNet.extendedLoopCoupon`: the class of the graph with one loop around a vertex that is
  joined to one strand at that vertex.
* `StringNet.extendedLoopCoupon_add`, `StringNet.extendedLoopCoupon_smul`: it is linear in the
  endomorphism.
* `StringNet.extendedLoopCoupon_whiskerLeft`: for an endomorphism of the strand alone it is the
  loop added to the graph with that endomorphism on the strand.
* `StringNet.extendedCouponMk_couponAt_id`: loops joined to a strand by the identity are not
  joined to it.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

section Coupon

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

/-- The class of the coloured graph `(X, ψ)` on an extended surface with loops coloured `a v`
added around the vertices `v`, with the morphism `κ d` in the corner of a face after its side
`d`, in which the leg across the dart `d`, together with the loops next to it, passes through
the endomorphism `Θ d`. -/
noncomputable def extendedCouponMk (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f)
    (Θ : ∀ d : D, ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⟶
      ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d))) :
    extendedSpace k C M o base Y :=
  extendedMk k M o base Y (loopColour o a X) fun f =>
    discCornerDress o base a κ X f (Y f) (ψ f) ≫ listMap Θ (walk M (base f)) ≫
      listMap (loopConv o a X) (walk M (base f))

end Coupon

section Linear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

/-- Without endomorphisms of the legs, the class is the value of the operator that adds loops
with the given corner morphisms. -/
theorem extendedCouponMk_id (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) :
    extendedCouponMk k o base Y a κ X ψ (fun _ => 𝟙 _) =
      extendedCornerLoops k M o base Y a κ (extendedMk k M o base Y X ψ) := by
  rw [extendedCornerLoops_mk]
  dsimp only [extendedCouponMk, extendedCornerVertex]
  congr 1
  funext f
  rw [listMap_id, Category.id_comp]

omit [MonoidalLinear k C] in
/-- The class of a graph with loops is additive in the endomorphism of each leg with the loops
next to it. -/
theorem extendedCouponMk_couponAt_add (hbase : ∀ f, M.face (base f) = f) (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) (d₀ : D)
    (θ θ' : (a (M.vert d₀))ᘁ ⊗ leg M o X d₀ ⟶ (a (M.vert d₀))ᘁ ⊗ leg M o X d₀) :
    extendedCouponMk k o base Y a κ X ψ (couponAt o a X d₀ (θ + θ')) =
      extendedCouponMk k o base Y a κ X ψ (couponAt o a X d₀ θ) +
        extendedCouponMk k o base Y a κ X ψ (couponAt o a X d₀ θ') := by
  classical
  dsimp only [extendedCouponMk]
  refine extendedMk_add (M.face d₀) (fun f' hf' => ?_) ?_
  · have hnot : d₀ ∉ walk M (base f') := fun hmem =>
      hf' ((mem_walk_base_iff M hbase f' d₀).1 hmem).symm
    dsimp only [couponAt]
    rw [listMap_update_of_notMem _ _ hnot, listMap_update_of_notMem _ _ hnot,
      listMap_update_of_notMem _ _ hnot]
    exact ⟨rfl, rfl⟩
  · dsimp only [couponAt]
    rw [MonoidalPreadditive.add_whiskerRight, listMap_update_add _ _ _ _ (nodup_walk M _)
      ((mem_walk_base_iff M hbase _ _).2 rfl), Preadditive.add_comp, Preadditive.comp_add]

/-- The class of a graph with loops is homogeneous in the endomorphism of each leg with the
loops next to it. -/
theorem extendedCouponMk_couponAt_smul (hbase : ∀ f, M.face (base f) = f) (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) (d₀ : D) (c : k)
    (θ : (a (M.vert d₀))ᘁ ⊗ leg M o X d₀ ⟶ (a (M.vert d₀))ᘁ ⊗ leg M o X d₀) :
    extendedCouponMk k o base Y a κ X ψ (couponAt o a X d₀ (c • θ)) =
      c • extendedCouponMk k o base Y a κ X ψ (couponAt o a X d₀ θ) := by
  classical
  dsimp only [extendedCouponMk]
  refine extendedMk_smul (M.face d₀) c (fun f' hf' => ?_) ?_
  · have hnot : d₀ ∉ walk M (base f') := fun hmem =>
      hf' ((mem_walk_base_iff M hbase f' d₀).1 hmem).symm
    dsimp only [couponAt]
    rw [listMap_update_of_notMem _ _ hnot, listMap_update_of_notMem _ _ hnot]
  · dsimp only [couponAt]
    rw [MonoidalLinear.smul_whiskerRight, listMap_update_smul _ _ _ _ (nodup_walk M _)
      ((mem_walk_base_iff M hbase _ _).2 rfl), Linear.smul_comp, Linear.comp_smul]

omit [PivotalCategoryB C] in
/-- The class of a coloured graph on an extended surface is homogeneous in an endomorphism of
one of its strands. -/
theorem extendedMk_comp_listMap_legAt_smul (hbase : ∀ f, M.face (base f) = f)
    (X : E → C) (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) (d₀ : D) (c : k)
    (χ : leg M o X d₀ ⟶ leg M o X d₀) :
    extendedMk k M o base Y X
        (fun f => ψ f ≫ listMap (legAt o X d₀ (c • χ)) (walk M (base f))) =
      c • extendedMk k M o base Y X
        (fun f => ψ f ≫ listMap (legAt o X d₀ χ) (walk M (base f))) := by
  classical
  refine extendedMk_smul (M.face d₀) c (fun f' hf' => ?_) ?_
  · have hnot : d₀ ∉ walk M (base f') := fun hmem =>
      hf' ((mem_walk_base_iff M hbase f' d₀).1 hmem).symm
    dsimp only [legAt]
    rw [listMap_update_of_notMem _ _ hnot, listMap_update_of_notMem _ _ hnot]
  · dsimp only [legAt]
    rw [listMap_update_smul _ _ _ _ (nodup_walk M _) ((mem_walk_base_iff M hbase _ _).2 rfl),
      Linear.comp_smul]

/-- Loops that are joined to a strand by the identity are not joined to it: the class of the
graph is the value of the operator that adds the loops. -/
theorem extendedCouponMk_couponAt_id (a : V → C) (X : E → C)
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) (d₀ : D) :
    extendedCouponMk k o base Y a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X ψ
        (couponAt o a X d₀ (𝟙 _)) =
      extendedLoops k M o base Y a (extendedMk k M o base Y X ψ) := by
  rw [couponAt_id, extendedCouponMk_id]
  rfl

end Linear

section Single

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

/-- The class of the coloured graph `(X, ψ)` on an extended surface with a loop coloured `T`
around the vertex `p` that is joined to the strand of the graph across the dart `d₀` at `p`,
where the loop crosses the edge of `d₀`, by the endomorphism `θ` of `Tᘁ ⊗ leg X d₀`. -/
noncomputable def extendedLoopCoupon {p : V} {d₀ : D} (hv : M.vert d₀ = p) (X : E → C)
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) (T : C)
    (θ : (Tᘁ : C) ⊗ leg M o X d₀ ⟶ (Tᘁ : C) ⊗ leg M o X d₀) : extendedSpace k C M o base Y :=
  extendedCouponMk k o base Y (loopAt p T)
    (fun d => η_ (loopAt p T (M.vert ((M.rot⁻¹ * M.flip) d))) _)
    X ψ (couponAt o (loopAt p T) X d₀
      (((loopAtIso hv T).invᘁ ▷ leg M o X d₀) ≫ θ ≫ ((loopAtIso hv T).homᘁ ▷ leg M o X d₀)))

variable {p : V} {d₀ : D} (hv : M.vert d₀ = p) (X : E → C)
  (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f)

omit [MonoidalLinear k C] in
/-- The class of the graph with a loop joined to a strand is additive in the endomorphism that
joins them. -/
theorem extendedLoopCoupon_add (hbase : ∀ f, M.face (base f) = f) (T : C)
    (θ θ' : (Tᘁ : C) ⊗ leg M o X d₀ ⟶ (Tᘁ : C) ⊗ leg M o X d₀) :
    extendedLoopCoupon k o base Y hv X ψ T (θ + θ') =
      extendedLoopCoupon k o base Y hv X ψ T θ + extendedLoopCoupon k o base Y hv X ψ T θ' := by
  dsimp only [extendedLoopCoupon]
  rw [Preadditive.add_comp, Preadditive.comp_add, extendedCouponMk_couponAt_add o base Y hbase]

/-- The class of the graph with a loop joined to a strand is homogeneous in the endomorphism
that joins them. -/
theorem extendedLoopCoupon_smul (hbase : ∀ f, M.face (base f) = f) (T : C) (c : k)
    (θ : (Tᘁ : C) ⊗ leg M o X d₀ ⟶ (Tᘁ : C) ⊗ leg M o X d₀) :
    extendedLoopCoupon k o base Y hv X ψ T (c • θ) =
      c • extendedLoopCoupon k o base Y hv X ψ T θ := by
  dsimp only [extendedLoopCoupon]
  rw [Linear.smul_comp, Linear.comp_smul, extendedCouponMk_couponAt_smul o base Y hbase]

/-- **A loop next to an endomorphism of the strand alone** is the loop added to the graph with
that endomorphism on the strand. -/
theorem extendedLoopCoupon_whiskerLeft (j : C) (χ : leg M o X d₀ ⟶ leg M o X d₀) :
    extendedLoopCoupon k o base Y hv X ψ j ((jᘁ : C) ◁ χ) =
      extendedLoops k M o base Y (loopAt p j)
        (extendedMk k M o base Y X fun f =>
          ψ f ≫ listMap (legAt o X d₀ χ) (walk M (base f))) := by
  have hθ : ((loopAtIso hv j).invᘁ ▷ leg M o X d₀) ≫ ((jᘁ : C) ◁ χ) ≫
      ((loopAtIso hv j).homᘁ ▷ leg M o X d₀) = ((loopAt p j (M.vert d₀))ᘁ : C) ◁ χ := by
    rw [← whisker_exchange_assoc, ← comp_whiskerRight, ← comp_rightAdjointMate,
      Iso.hom_inv_id, rightAdjointMate_id, id_whiskerRight, Category.comp_id]
  dsimp only [extendedLoopCoupon, extendedLoops]
  rw [hθ, extendedCornerLoops_mk, couponAt_whiskerLeft]
  dsimp only [extendedCouponMk, extendedCornerVertex]
  congr 1
  funext f
  rw [← Category.assoc]
  congr 1
  exact (discCornerDress_natural_leg o o base _ _ X X (legAt o X d₀ χ) f (Y f) (ψ f)).symm

end Single

end StringNet
