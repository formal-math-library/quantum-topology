import Canon.Lemmas.StringNet.CouponNest
import Canon.Lemmas.StringNet.ExtendedCouponSlide
import Canon.Lemmas.StringNet.ExtendedLoopCompose

/-!
# A loop added around a loop that is joined to a strand, on an extended surface

Adding loops coloured `a v` around the vertices of a cell decomposition of an extended surface
to a coloured graph that already carries loops coloured `b v`, joined to the strands that they
cross, gives the graph with loops coloured `b v ⊗ a v`: the new loops lie outside the old ones
and pass on the two sides of the endomorphisms that join the old loops to the strands. Around
the marked point of an embedded disc both loops cross the strand from the marked point, and
the half-braiding with a tensor product is the composite of the half-braidings. This is
`Canon/Lemmas/StringNet/CouponNest.lean` for an extended surface.

## Main results

* `StringNet.extendedLoops_extendedCouponMk`: loops added to a graph with loops joined to the
  strands.
* `StringNet.extendedCouponMk_congr_iso`: the class of a graph with loops joined to the
  strands, for isomorphic colours of the loops.
* `StringNet.extendedLoops_loopAt_extendedLoopCoupon`: a loop coloured `i` added around a loop
  coloured `A` that is joined to a strand is one loop coloured `A ⊗ i` joined to the strand.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

section Vertex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- The vertex of a graph on an extended surface with loops coloured `b v` joined to the
strands by endomorphisms `Θ d`, after loops coloured `a v` have been added, is the vertex with
loops coloured `b v ⊗ a v` joined to the strands by the endomorphisms `Θ d` with the new loops
on their two sides, up to the regrouping of the colours of the strands. -/
theorem extendedCornerVertex_discCornerDress (a b : V → C) (X : E → C) (f : F)
    (y : Option (Center C)) (ψ : discSource y ⟶ boundaryWord M o base X f)
    (Θ : ∀ d : D, ((b (M.vert d))ᘁ ⊗ leg M o X d) ⊗ b (M.vert ((M.rot⁻¹ * M.flip) d)) ⟶
      ((b (M.vert d))ᘁ ⊗ leg M o X d) ⊗ b (M.vert ((M.rot⁻¹ * M.flip) d))) :
    extendedCornerVertex o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _)
        (loopColour o b X) f y
        (discCornerDress o base b (fun d => η_ (b (M.vert ((M.rot⁻¹ * M.flip) d))) _) X f y ψ ≫
          listMap Θ (walk M (base f)) ≫ listMap (loopConv o b X) (walk M (base f))) =
      discCornerDress o base (fun v => b v ⊗ a v)
          (fun d => η_ (b (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
            a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X f y ψ ≫
        listMap (fun d => nestEndo (b (M.vert d)) (a (M.vert d)) (leg M o X d)
          (b (M.vert ((M.rot⁻¹ * M.flip) d))) (a (M.vert ((M.rot⁻¹ * M.flip) d))) (Θ d))
          (walk M (base f)) ≫
        listMap (loopConv o (fun v => b v ⊗ a v) X) (walk M (base f)) ≫
        listMap (fun d => signedHom (o.1 d) (loopColourNest o a b X (M.edge d)))
          (walk M (base f)) := by
  have hleg : ∀ d : D,
      (((rightDualTensorIso (b (M.vert d)) (a (M.vert d))).hom ▷ leg M o X d) ⊗ₘ
            𝟙 (b (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)))) ≫
          (flatten ((a (M.vert d))ᘁ) ((b (M.vert d))ᘁ) (leg M o X d)
            (b (M.vert ((M.rot⁻¹ * M.flip) d))) (a (M.vert ((M.rot⁻¹ * M.flip) d)))).inv ≫
          ((a (M.vert d))ᘁ ◁ loopConv o b X d) ▷ a (M.vert ((M.rot⁻¹ * M.flip) d)) ≫
          loopConv o a (loopColour o b X) d =
        loopConv o (fun v => b v ⊗ a v) X d ≫
          signedHom (o.1 d) (loopColourNest o a b X (M.edge d)) :=
    fun d => loopConvAux_nest o a b X d (o.1 d) rfl
  dsimp only [extendedCornerVertex]
  rw [discCornerDress_eq_crossClose, discCornerDress_eq_crossClose,
    discCornerDress_eq_crossClose, ← listMap_comp]
  rw [crossClose_natural_leg _ _ _
    (thread_natural_leg (A := fun d => ((b (M.vert d))ᘁ ⊗ leg M o X d) ⊗
        b (M.vert ((M.rot⁻¹ * M.flip) d))) (B := leg M o (loopColour o b X))
      (P := fun d => (a (M.vert d))ᘁ) (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d)))
      (⇑(M.rot⁻¹ * M.flip)) (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _)
      (fun d => Θ d ≫ loopConv o b X d) _ (base f)),
    crossClose_thread_stack (A := leg M o X) (P₁ := fun d => (b (M.vert d))ᘁ)
      (S₁ := fun d => b (M.vert ((M.rot⁻¹ * M.flip) d))) (P₂ := fun d => (a (M.vert d))ᘁ)
      (S₂ := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip))
      (fun d => η_ (b (M.vert ((M.rot⁻¹ * M.flip) d))) _)
      (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) _ (base f)]
  have key := crossClose_thread_tensor (A := leg M o X) (⇑(M.rot⁻¹ * M.flip))
    (fun d => b (M.vert d)) (fun d => a (M.vert d))
    (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f)) (base f)
    (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := base f)) y ψ
  rw [key]
  simp only [Category.assoc, ← listMap_comp]
  congr 2
  funext d
  have hN : (((rightDualTensorIso (b (M.vert d)) (a (M.vert d))).hom ▷ leg M o X d) ⊗ₘ
        𝟙 (b (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)))) ≫
      (flatten ((a (M.vert d))ᘁ) ((b (M.vert d))ᘁ) (leg M o X d)
        (b (M.vert ((M.rot⁻¹ * M.flip) d))) (a (M.vert ((M.rot⁻¹ * M.flip) d)))).inv =
      (nestLeg (b (M.vert d)) (a (M.vert d)) (leg M o X d)
        (b (M.vert ((M.rot⁻¹ * M.flip) d))) (a (M.vert ((M.rot⁻¹ * M.flip) d)))).hom := by
    rw [tensorHom_id]
    rfl
  rw [← hleg d, reassoc_of% hN, reassoc_of% hN]
  dsimp only [nestEndo]
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]

end Vertex

section Space

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))


/-- **Loops added to a graph with loops joined to the strands.** Adding loops coloured `a v`
around the vertices to the graph with loops coloured `b v`, in which the leg `d` together with
the loops next to it passes through the endomorphism `Θ d`, gives the graph with loops
coloured `b v ⊗ a v` in which the leg `d` passes through `Θ d` with the new loops on its two
sides. -/
theorem extendedLoops_extendedCouponMk (a b : V → C) (X : E → C)
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f)
    (Θ : ∀ d : D, ((b (M.vert d))ᘁ ⊗ leg M o X d) ⊗ b (M.vert ((M.rot⁻¹ * M.flip) d)) ⟶
      ((b (M.vert d))ᘁ ⊗ leg M o X d) ⊗ b (M.vert ((M.rot⁻¹ * M.flip) d))) :
    extendedLoops k M o base Y a (extendedCouponMk k o base Y b
        (fun d => η_ (b (M.vert ((M.rot⁻¹ * M.flip) d))) _) X ψ Θ) =
      extendedCouponMk k o base Y (fun v => b v ⊗ a v)
        (fun d => η_ (b (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
          a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X ψ
        (fun d => nestEndo (b (M.vert d)) (a (M.vert d)) (leg M o X d)
          (b (M.vert ((M.rot⁻¹ * M.flip) d))) (a (M.vert ((M.rot⁻¹ * M.flip) d))) (Θ d)) := by
  dsimp only [extendedCouponMk]
  rw [extendedLoops_mk, extendedMk_comp_signedHom k o base Y (loopColourNest o a b X)]
  congr 1
  funext f
  rw [extendedCornerVertex_discCornerDress]
  simp only [Category.assoc]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The class of a graph with loops joined to the strands, for isomorphic colours of the
loops.** Isomorphisms `g v : a v ≅ a' v` between the colours of the loops carry the
endomorphisms `Θ d` of the legs with the loops coloured `a` next to them to endomorphisms of
the legs with the loops coloured `a'`, and the two graphs have the same class. -/
theorem extendedCouponMk_congr_iso {a a' : V → C} (g : ∀ v, a v ≅ a' v) (X : E → C)
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f)
    (Θ : ∀ d : D, ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⟶
      ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d))) :
    extendedCouponMk k o base Y a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X ψ Θ =
      extendedCouponMk k o base Y a' (fun d => η_ (a' (M.vert ((M.rot⁻¹ * M.flip) d))) _) X ψ
        (fun d => ((((g (M.vert d)).hom)ᘁ ▷ leg M o X d) ⊗ₘ
            (g (M.vert ((M.rot⁻¹ * M.flip) d))).inv) ≫ Θ d ≫
          ((((g (M.vert d)).inv)ᘁ ▷ leg M o X d) ⊗ₘ
            (g (M.vert ((M.rot⁻¹ * M.flip) d))).hom)) := by
  have key := extendedCouponMk_slide (k := k) o base Y (a := a) (b := a') (fun v _ => (g v).inv)
    (fun v _ => (g v).hom)
    (fun d => η_ (a' (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
      (mixIn₂ (o.1 d) ((g (M.vert ((M.rot⁻¹ * M.flip) d))).inv) ⊗ₘ
        (mixOut₂ (o.1 ((M.rot⁻¹ * M.flip) d)) ((g (M.vert ((M.rot⁻¹ * M.flip) d))).hom))ᘁ)) X ψ
    (fun d => (((mixIn₁ (o.1 d) ((g (M.vert d)).hom))ᘁ ▷ leg M o X d) ⊗ₘ
          mixOut₁ (o.1 d) ((g (M.vert ((M.rot⁻¹ * M.flip) d))).inv)) ≫ Θ d ≫
        (((mixOut₁ (o.1 d) ((g (M.vert d)).inv))ᘁ ▷ leg M o X d) ⊗ₘ
          mixIn₁ (o.1 d) ((g (M.vert ((M.rot⁻¹ * M.flip) d))).hom)))
    Θ
    (fun d => ((((g (M.vert d)).hom)ᘁ ▷ leg M o X d) ⊗ₘ
            (g (M.vert ((M.rot⁻¹ * M.flip) d))).inv) ≫ Θ d ≫
          ((((g (M.vert d)).inv)ᘁ ▷ leg M o X d) ⊗ₘ
            (g (M.vert ((M.rot⁻¹ * M.flip) d))).hom))
    (fun d => by
      simp only [Category.assoc]
      rw [mixOut₁_tensor_comp_mixIn₁_tensor, Category.comp_id])
    (fun d => by
      simp only [Category.assoc]
      rw [mixOut₁_tensor_comp_mixIn₂_tensor, reassoc_of% mixIn₂_tensor_comp_iso])
  have hA : ∀ d : D, (η_ (a' (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
      (mixIn₂ (o.1 d) ((g (M.vert ((M.rot⁻¹ * M.flip) d))).inv) ⊗ₘ
        (mixOut₂ (o.1 ((M.rot⁻¹ * M.flip) d)) ((g (M.vert ((M.rot⁻¹ * M.flip) d))).hom))ᘁ)) ≫
      (mixOut₁ (o.1 d) ((g (M.vert ((M.rot⁻¹ * M.flip) d))).inv) ⊗ₘ
        (mixIn₁ (o.1 ((M.rot⁻¹ * M.flip) d)) ((g (M.vert ((M.rot⁻¹ * M.flip) d))).hom))ᘁ) =
      η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ := by
    intro d
    rw [Category.assoc, tensorHom_comp_tensorHom, ← comp_rightAdjointMate, mixIn₂_comp_mixOut₁,
      mixIn₁_comp_mixOut₂, Bool.cond_self, Bool.cond_self,
      coevaluation_comp_tensorHom_rightAdjointMate, Iso.hom_inv_id, id_whiskerRight,
      Category.comp_id]
  have hB : ∀ d : D, (η_ (a' (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
      (mixIn₂ (o.1 d) ((g (M.vert ((M.rot⁻¹ * M.flip) d))).inv) ⊗ₘ
        (mixOut₂ (o.1 ((M.rot⁻¹ * M.flip) d)) ((g (M.vert ((M.rot⁻¹ * M.flip) d))).hom))ᘁ)) ≫
      (mixOut₂ (o.1 d) ((g (M.vert ((M.rot⁻¹ * M.flip) d))).hom) ⊗ₘ
        (mixIn₂ (o.1 ((M.rot⁻¹ * M.flip) d)) ((g (M.vert ((M.rot⁻¹ * M.flip) d))).inv))ᘁ) =
      η_ (a' (M.vert ((M.rot⁻¹ * M.flip) d))) _ := by
    intro d
    rw [Category.assoc, tensorHom_comp_tensorHom, ← comp_rightAdjointMate, mixIn₂_comp_mixOut₂,
      mixIn₂_comp_mixOut₂, Iso.inv_hom_id, Bool.cond_self, Bool.cond_self, rightAdjointMate_id,
      id_tensorHom_id, Category.comp_id]
  simp only [hA, hB] at key
  exact key

end Space

section Cross

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

variable {p : V} {d₀ : D} (hv : M.vert d₀ = p) (X : E → C)
  (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f)


/-- **A loop added around a loop that is joined to a strand.** Adding a loop coloured `i`
around the vertex `p` to the graph with a loop coloured `A` around `p`, joined to the strand
across the dart `d₀` by the endomorphism `φ`, gives the graph with one loop coloured `A ⊗ i`
around `p`, joined to the strand by `φ` with the strand `iᘁ` passing on its left. -/
theorem extendedLoops_loopAt_extendedLoopCoupon (A i : C)
    (φ : (Aᘁ : C) ⊗ leg M o X d₀ ⟶ (Aᘁ : C) ⊗ leg M o X d₀) :
    extendedLoops k M o base Y (loopAt p i) (extendedLoopCoupon k o base Y hv X ψ A φ) =
      extendedLoopCoupon k o base Y hv X ψ (A ⊗ i) (nestCoupon A i (leg M o X d₀) φ) := by
  dsimp only [extendedLoopCoupon]
  rw [extendedLoops_extendedCouponMk, extendedCouponMk_congr_iso o base Y (loopAtTensorIso p A i)]
  congr 1
  funext d
  by_cases h : d = d₀
  · subst h
    rw [couponAt_self, couponAt_self, nestEndo_whiskerRight,
      tensorHom_inv_comp_whiskerRight_comp_tensorHom_hom]
    congr 1
    rw [loopAtTensorIso_of_eq hv]
    exact nestCoupon_cast (leg M o X d) (loopAt_of_eq hv A) (loopAt_of_eq hv i)
      (loopAt_of_eq hv (A ⊗ i))
      (by rw [loopAt_of_eq hv, loopAt_of_eq hv, loopAt_of_eq hv]) φ
  · rw [couponAt_of_ne o _ X h, couponAt_of_ne o _ X h, nestEndo_id, Category.id_comp,
      tensorHom_comp_tensorHom, ← comp_whiskerRight, ← comp_rightAdjointMate, Iso.inv_hom_id,
      Iso.inv_hom_id, rightAdjointMate_id, id_whiskerRight, id_tensorHom_id]

end Cross

end StringNet
