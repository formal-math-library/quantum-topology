import Canon.Lemmas.StringNet.ExtendedLoopThread
import Canon.Lemmas.StringNet.ExtendedLoops
import Canon.Lemmas.StringNet.LoopStrandSlide

/-!
# Morphisms on the loops of an extended surface slide through the edges

On an extended surface, as on a closed one (`StringNet.cornerLoops_slide`), a morphism between
two colours of the loop around a vertex, placed on the loop where it crosses an edge, may be
absorbed in the corner morphism on either side of the edge. The loop around the marked point
of an embedded disc crosses the strand from the marked point by the half-braiding, which is
natural in the colour of the loop, so the morphisms pass through this crossing as well.

## Main results

* `StringNet.extendedCornerLoops_slide`: morphisms between the colours of the loops slide
  through the edges.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Vertex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- The vertex in a 2-cell of an extended surface of the graph with loops whose colours are `a`
next to the positive darts and `b` next to the negative darts, with the morphism `κ d` in the
corner after the side `d`. In an embedded disc the loop around the marked point crosses the
strand from the marked point by the half-braiding. -/
noncomputable def extendedSlideVertex (a b : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶
      cond (o.1 d) (a (M.vert ((M.rot⁻¹ * M.flip) d))) (b (M.vert ((M.rot⁻¹ * M.flip) d))) ⊗
        (cond (o.1 ((M.rot⁻¹ * M.flip) d)) (a (M.vert ((M.rot⁻¹ * M.flip) d)))
          (b (M.vert ((M.rot⁻¹ * M.flip) d))))ᘁ)
    (Z : E → C) (f : F) (y : Option (Center C)) (ψ : discSource y ⟶ boundaryWord M o base Z f) :
    discSource y ⟶ listObj
      (fun d => mixed (o.1 d) (loopColour o a Z (M.edge d)) (loopColour o b Z (M.edge d)))
      (walk M (base f)) :=
  crossClose
      (discCross y ((cond (o.1 (base f)) (a (M.vert (base f))) (b (M.vert (base f))))ᘁ))
      (pivotalCoevaluation (cond (o.1 (base f)) (a (M.vert (base f))) (b (M.vert (base f)))))
      (eqToHom (congrArg (fun x => (cond (o.1 x) (a (M.vert x)) (b (M.vert x)))ᘁ ⊗
            cond (o.1 (base f)) (a (M.vert (base f))) (b (M.vert (base f))))
          (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := base f))) ≫
        ε_ (cond (o.1 (base f)) (a (M.vert (base f))) (b (M.vert (base f)))) _)
      (thread (A := leg M o Z)
        (P := fun d => (cond (o.1 d) (a (M.vert d)) (b (M.vert d)))ᘁ)
        (S := fun d => cond (o.1 d) (a (M.vert ((M.rot⁻¹ * M.flip) d)))
          (b (M.vert ((M.rot⁻¹ * M.flip) d)))) (⇑(M.rot⁻¹ * M.flip)) κ
        (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f)) (base f)) ψ ≫
    listMap (fun d => slideConv o a b Z d (o.1 d) rfl) (walk M (base f))

/-- The vertex with loops of mixed colours, followed by the morphisms towards the colours `a`,
is the vertex of the graph with loops coloured `a`. -/
theorem extendedSlideVertex_toSource {a b : V → C} (hp : ∀ v, D → (b v ⟶ a v))
    (hn : ∀ v, D → (a v ⟶ b v))
    (κ : ∀ d : D, 𝟙_ C ⟶
      cond (o.1 d) (a (M.vert ((M.rot⁻¹ * M.flip) d))) (b (M.vert ((M.rot⁻¹ * M.flip) d))) ⊗
        (cond (o.1 ((M.rot⁻¹ * M.flip) d)) (a (M.vert ((M.rot⁻¹ * M.flip) d)))
          (b (M.vert ((M.rot⁻¹ * M.flip) d))))ᘁ)
    (Z : E → C) (f : F) (y : Option (Center C)) (ψ : discSource y ⟶ boundaryWord M o base Z f) :
    extendedSlideVertex o base a b κ Z f y ψ ≫
        listMap (fun d => toSource (o.1 d) (slideMap o hp hn Z (M.edge d))) (walk M (base f)) =
      extendedCornerVertex o base a (fun d => κ d ≫
        (mixOut₁ (o.1 d) (hp (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d)) ⊗ₘ
          (mixIn₁ (o.1 ((M.rot⁻¹ * M.flip) d))
            (hn (M.vert ((M.rot⁻¹ * M.flip) d)) ((M.rot⁻¹ * M.flip) d)))ᘁ)) Z f y ψ := by
  have hn0 : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f) ≠ 0 :=
    (Function.minimalPeriod_pos_of_mem_periodicPts
      ((M.rot⁻¹ * M.flip).injective.mem_periodicPts _)).ne'
  dsimp only [extendedSlideVertex, extendedCornerVertex]
  rw [discCornerDress_eq_crossClose, Category.assoc, ← listMap_comp]
  have hleg : (fun d => slideConv o a b Z d (o.1 d) rfl ≫
      toSource (o.1 d) (slideMap o hp hn Z (M.edge d))) =
      fun d => (((mixIn₁ (o.1 d) (hn (M.vert d) d))ᘁ ▷ leg M o Z d) ⊗ₘ
          mixOut₁ (o.1 d) (hp (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d))) ≫
        loopConv o a Z d :=
    funext fun d => slideConv_toSource o hp hn Z d (o.1 d) rfl
  rw [hleg, listMap_comp, ← Category.assoc]
  congr 1
  exact crossClose_thread_natural_strand_closing (A := leg M o Z) (⇑(M.rot⁻¹ * M.flip)) κ
    (fun d => (mixIn₁ (o.1 d) (hn (M.vert d) d))ᘁ)
    (fun d => mixOut₁ (o.1 d) (hp (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d))) hn0 (base f)
    (mixIn₁ (o.1 (base f)) (hn (M.vert (base f)) (base f))) (discCross_natural y _) _ _ _ _
    (pivotalCoevaluation_dinatural _)
    (closing_cast_dinatural (X := fun d => cond (o.1 d) (a (M.vert d)) (b (M.vert d)))
      (Y := fun d => a (M.vert d)) (fun d => mixIn₁ (o.1 d) (hn (M.vert d) d))
      Function.iterate_minimalPeriod _ _) ψ

/-- The vertex with loops of mixed colours, followed by the morphisms towards the colours `b`,
is the vertex of the graph with loops coloured `b`. -/
theorem extendedSlideVertex_toTarget {a b : V → C} (hp : ∀ v, D → (b v ⟶ a v))
    (hn : ∀ v, D → (a v ⟶ b v))
    (κ : ∀ d : D, 𝟙_ C ⟶
      cond (o.1 d) (a (M.vert ((M.rot⁻¹ * M.flip) d))) (b (M.vert ((M.rot⁻¹ * M.flip) d))) ⊗
        (cond (o.1 ((M.rot⁻¹ * M.flip) d)) (a (M.vert ((M.rot⁻¹ * M.flip) d)))
          (b (M.vert ((M.rot⁻¹ * M.flip) d))))ᘁ)
    (Z : E → C) (f : F) (y : Option (Center C)) (ψ : discSource y ⟶ boundaryWord M o base Z f) :
    extendedSlideVertex o base a b κ Z f y ψ ≫
        listMap (fun d => toTarget (o.1 d) (slideMap o hp hn Z (M.edge d))) (walk M (base f)) =
      extendedCornerVertex o base b (fun d => κ d ≫
        (mixOut₂ (o.1 d) (hn (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d)) ⊗ₘ
          (mixIn₂ (o.1 ((M.rot⁻¹ * M.flip) d))
            (hp (M.vert ((M.rot⁻¹ * M.flip) d)) ((M.rot⁻¹ * M.flip) d)))ᘁ)) Z f y ψ := by
  have hn0 : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f) ≠ 0 :=
    (Function.minimalPeriod_pos_of_mem_periodicPts
      ((M.rot⁻¹ * M.flip).injective.mem_periodicPts _)).ne'
  dsimp only [extendedSlideVertex, extendedCornerVertex]
  rw [discCornerDress_eq_crossClose, Category.assoc, ← listMap_comp]
  have hleg : (fun d => slideConv o a b Z d (o.1 d) rfl ≫
      toTarget (o.1 d) (slideMap o hp hn Z (M.edge d))) =
      fun d => (((mixIn₂ (o.1 d) (hp (M.vert d) d))ᘁ ▷ leg M o Z d) ⊗ₘ
          mixOut₂ (o.1 d) (hn (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d))) ≫
        loopConv o b Z d :=
    funext fun d => slideConv_toTarget o hp hn Z d (o.1 d) rfl
  rw [hleg, listMap_comp, ← Category.assoc]
  congr 1
  exact crossClose_thread_natural_strand_closing (A := leg M o Z) (⇑(M.rot⁻¹ * M.flip)) κ
    (fun d => (mixIn₂ (o.1 d) (hp (M.vert d) d))ᘁ)
    (fun d => mixOut₂ (o.1 d) (hn (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d))) hn0 (base f)
    (mixIn₂ (o.1 (base f)) (hp (M.vert (base f)) (base f))) (discCross_natural y _) _ _ _ _
    (pivotalCoevaluation_dinatural _)
    (closing_cast_dinatural (X := fun d => cond (o.1 d) (a (M.vert d)) (b (M.vert d)))
      (Y := fun d => b (M.vert d)) (fun d => mixIn₂ (o.1 d) (hp (M.vert d) d))
      Function.iterate_minimalPeriod _ _) ψ

end Vertex

section Space

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

/-- On an extended surface, morphisms between the colours of the loops slide through the
edges. Let the loops around the vertices have the colours `a` where they meet a positive dart
and `b` where they meet a negative dart, with a morphism `κ d` in every corner. Composing the
corner morphisms with `hp : b v ⟶ a v` at their ends on negative darts (and with the dual of
`hn : a v ⟶ b v` on the dual strands) gives loops coloured `a`; composing them with `hn` at
their ends on positive darts (and with the dual of `hp`) gives loops coloured `b`; the two
operators on the string-net space are equal. The morphisms may depend on the dart at which the
loop crosses an edge. -/
theorem extendedCornerLoops_slide {a b : V → C} (hp : ∀ v, D → (b v ⟶ a v))
    (hn : ∀ v, D → (a v ⟶ b v))
    (κ : ∀ d : D, 𝟙_ C ⟶
      cond (o.1 d) (a (M.vert ((M.rot⁻¹ * M.flip) d))) (b (M.vert ((M.rot⁻¹ * M.flip) d))) ⊗
        (cond (o.1 ((M.rot⁻¹ * M.flip) d)) (a (M.vert ((M.rot⁻¹ * M.flip) d)))
          (b (M.vert ((M.rot⁻¹ * M.flip) d))))ᘁ) :
    extendedCornerLoops k M o base Y a (fun d => κ d ≫
        (mixOut₁ (o.1 d) (hp (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d)) ⊗ₘ
          (mixIn₁ (o.1 ((M.rot⁻¹ * M.flip) d))
            (hn (M.vert ((M.rot⁻¹ * M.flip) d)) ((M.rot⁻¹ * M.flip) d)))ᘁ)) =
      extendedCornerLoops k M o base Y b (fun d => κ d ≫
        (mixOut₂ (o.1 d) (hn (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d)) ⊗ₘ
          (mixIn₂ (o.1 ((M.rot⁻¹ * M.flip) d))
            (hp (M.vert ((M.rot⁻¹ * M.flip) d)) ((M.rot⁻¹ * M.flip) d)))ᘁ)) := by
  refine extendedHom_ext fun Z ψ => ?_
  rw [extendedCornerLoops_mk, extendedCornerLoops_mk]
  simp only [← extendedSlideVertex_toSource o base hp hn κ,
    ← extendedSlideVertex_toTarget o base hp hn κ]
  exact extendedMk_slide (slideMap o hp hn Z)
    (fun f => extendedSlideVertex o base a b κ Z f (Y f) (ψ f))

end Space

end StringNet
