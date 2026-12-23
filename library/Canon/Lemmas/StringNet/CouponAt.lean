/-
A loop around a vertex joined to one of the strands that it crosses.
-/
import Canon.Lemmas.StringNet.CouponLoop

/-!
# A loop around a vertex joined to a strand that it crosses

For a coloured graph `(X, ψ)` dual to a cell decomposition, a vertex `p` of the decomposition
and a dart `d₀` at `p`, this file defines the class `StringNet.loopCoupon` of the graph with a
loop coloured `T` around `p` that is joined to the strand of the graph across the edge of `d₀`,
where the loop crosses that edge, by an endomorphism `θ` of `Tᘁ ⊗ leg X d₀`.

## Main results

* `StringNet.loopCoupon_add`, `StringNet.loopCoupon_smul`: the class is linear in `θ`.
* `StringNet.loopCoupon_whiskerLeft`: for an endomorphism of the strand alone, it is the loop
  added to the graph with that endomorphism on the strand.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Families

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)

/-- The family concentrated at one dart has the given morphism there. -/
theorem legAt_self (X : E → C) (d₀ : D) (χ : leg M o X d₀ ⟶ leg M o X d₀) :
    legAt o X d₀ χ d₀ = χ := by
  classical exact Function.update_self ..

/-- The family concentrated at one dart is the identity elsewhere. -/
theorem legAt_of_ne (X : E → C) {d₀ d : D} (h : d ≠ d₀) (χ : leg M o X d₀ ⟶ leg M o X d₀) :
    legAt o X d₀ χ d = 𝟙 _ := by
  classical exact Function.update_of_ne h ..

/-- The coupons concentrated at one dart have the given morphism there. -/
theorem couponAt_self (a : V → C) (X : E → C) (d₀ : D)
    (θ : (a (M.vert d₀))ᘁ ⊗ leg M o X d₀ ⟶ (a (M.vert d₀))ᘁ ⊗ leg M o X d₀) :
    couponAt o a X d₀ θ d₀ = θ ▷ a (M.vert ((M.rot⁻¹ * M.flip) d₀)) := by
  classical exact Function.update_self ..

/-- The coupons concentrated at one dart are identities elsewhere. -/
theorem couponAt_of_ne (a : V → C) (X : E → C) {d₀ d : D} (h : d ≠ d₀)
    (θ : (a (M.vert d₀))ᘁ ⊗ leg M o X d₀ ⟶ (a (M.vert d₀))ᘁ ⊗ leg M o X d₀) :
    couponAt o a X d₀ θ d = 𝟙 _ := by
  classical exact Function.update_of_ne h ..

/-- An endomorphism of the strand alone, next to the loops: the family of endomorphisms of the
legs with the loops next to them. -/
theorem couponAt_whiskerLeft (a : V → C) (X : E → C) (d₀ : D)
    (χ : leg M o X d₀ ⟶ leg M o X d₀) :
    couponAt o a X d₀ ((a (M.vert d₀))ᘁ ◁ χ) =
      fun d => ((a (M.vert d))ᘁ ◁ legAt o X d₀ χ d) ▷ a (M.vert ((M.rot⁻¹ * M.flip) d)) := by
  funext d
  by_cases h : d = d₀
  · subst h
    rw [couponAt_self, legAt_self]
  · rw [couponAt_of_ne o a X h, legAt_of_ne o X h, MonoidalCategory.whiskerLeft_id,
      id_whiskerRight]

end Families

section Linear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- The class of a graph with loops is additive in the endomorphism of each leg with the loops
next to it. -/
theorem couponMk_couponAt_add (hbase : ∀ f, M.face (base f) = f) (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) (d₀ : D)
    (θ θ' : (a (M.vert d₀))ᘁ ⊗ leg M o X d₀ ⟶ (a (M.vert d₀))ᘁ ⊗ leg M o X d₀) :
    couponMk k o base a κ X ψ (couponAt o a X d₀ (θ + θ')) =
      couponMk k o base a κ X ψ (couponAt o a X d₀ θ) +
        couponMk k o base a κ X ψ (couponAt o a X d₀ θ') := by
  classical
  dsimp only [couponMk]
  refine mk_add (M.face d₀) (fun f' hf' => ?_) ?_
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
theorem couponMk_couponAt_smul (hbase : ∀ f, M.face (base f) = f) (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) (d₀ : D) (c : k)
    (θ : (a (M.vert d₀))ᘁ ⊗ leg M o X d₀ ⟶ (a (M.vert d₀))ᘁ ⊗ leg M o X d₀) :
    couponMk k o base a κ X ψ (couponAt o a X d₀ (c • θ)) =
      c • couponMk k o base a κ X ψ (couponAt o a X d₀ θ) := by
  classical
  dsimp only [couponMk]
  refine mk_smul (M.face d₀) c (fun f' hf' => ?_) ?_
  · have hnot : d₀ ∉ walk M (base f') := fun hmem =>
      hf' ((mem_walk_base_iff M hbase f' d₀).1 hmem).symm
    dsimp only [couponAt]
    rw [listMap_update_of_notMem _ _ hnot, listMap_update_of_notMem _ _ hnot]
  · dsimp only [couponAt]
    rw [MonoidalLinear.smul_whiskerRight, listMap_update_smul _ _ _ _ (nodup_walk M _)
      ((mem_walk_base_iff M hbase _ _).2 rfl), Linear.smul_comp, Linear.comp_smul]

end Linear

section Single

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- The colour at the vertex `p` of a single loop around `p` is the colour of the loop. -/
noncomputable def loopAtIso {p v : V} (h : v = p) (T : C) : loopAt p T v ≅ T :=
  eqToIso (loopAt_of_eq h T)

/-- The class of the coloured graph `(X, ψ)` with a loop coloured `T` around the vertex `p`
that is joined to the strand of the graph across the dart `d₀` at `p`, where the loop crosses
the edge of `d₀`, by the endomorphism `θ` of `Tᘁ ⊗ leg X d₀`. -/
noncomputable def loopCoupon {p : V} {d₀ : D} (hv : M.vert d₀ = p) (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) (T : C)
    (θ : (Tᘁ : C) ⊗ leg M o X d₀ ⟶ (Tᘁ : C) ⊗ leg M o X d₀) : space k C M o base :=
  couponMk k o base (loopAt p T) (fun d => η_ (loopAt p T (M.vert ((M.rot⁻¹ * M.flip) d))) _)
    X ψ (couponAt o (loopAt p T) X d₀
      (((loopAtIso hv T).invᘁ ▷ leg M o X d₀) ≫ θ ≫ ((loopAtIso hv T).homᘁ ▷ leg M o X d₀)))

variable {p : V} {d₀ : D} (hv : M.vert d₀ = p) (X : E → C)
  (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f)

/-- The class of the graph with a loop joined to a strand is additive in the endomorphism that
joins them. -/
theorem loopCoupon_add (hbase : ∀ f, M.face (base f) = f) (T : C)
    (θ θ' : (Tᘁ : C) ⊗ leg M o X d₀ ⟶ (Tᘁ : C) ⊗ leg M o X d₀) :
    loopCoupon k o base hv X ψ T (θ + θ') =
      loopCoupon k o base hv X ψ T θ + loopCoupon k o base hv X ψ T θ' := by
  dsimp only [loopCoupon]
  rw [Preadditive.add_comp, Preadditive.comp_add, couponMk_couponAt_add o base hbase]

/-- The class of the graph with a loop joined to a strand is homogeneous in the endomorphism
that joins them. -/
theorem loopCoupon_smul (hbase : ∀ f, M.face (base f) = f) (T : C) (c : k)
    (θ : (Tᘁ : C) ⊗ leg M o X d₀ ⟶ (Tᘁ : C) ⊗ leg M o X d₀) :
    loopCoupon k o base hv X ψ T (c • θ) = c • loopCoupon k o base hv X ψ T θ := by
  dsimp only [loopCoupon]
  rw [Linear.smul_comp, Linear.comp_smul, couponMk_couponAt_smul o base hbase]

/-- **A loop next to an endomorphism of the strand alone** is the loop added to the graph with
that endomorphism on the strand. -/
theorem loopCoupon_whiskerLeft (j : C) (χ : leg M o X d₀ ⟶ leg M o X d₀) :
    loopCoupon k o base hv X ψ j ((jᘁ : C) ◁ χ) =
      loops k M o base (loopAt p j)
        (mk k M o base X fun f => ψ f ≫ listMap (legAt o X d₀ χ) (walk M (base f))) := by
  have hθ : ((loopAtIso hv j).invᘁ ▷ leg M o X d₀) ≫ ((jᘁ : C) ◁ χ) ≫
      ((loopAtIso hv j).homᘁ ▷ leg M o X d₀) = ((loopAt p j (M.vert d₀))ᘁ : C) ◁ χ := by
    rw [← whisker_exchange_assoc, ← comp_whiskerRight, ← comp_rightAdjointMate,
      Iso.hom_inv_id, rightAdjointMate_id, id_whiskerRight, Category.comp_id]
  dsimp only [loopCoupon, loops]
  rw [hθ, cornerLoops_mk, couponAt_whiskerLeft]
  dsimp only [couponMk]
  congr 1
  funext f
  rw [cornerVertex_eq_cornerDress, ← Category.assoc]
  congr 1
  exact (dressWord_natural_leg (A := leg M o X) (B := leg M o X) (⇑(M.rot⁻¹ * M.flip)) _
    (legAt o X d₀ χ) _ (base f) _ _ (ψ f)).symm

end Single

end StringNet
