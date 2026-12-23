/-
Loops around the vertices of a cell decomposition that are joined to the strands they cross.
-/
import Canon.Lemmas.StringNet.LoopAdditive

/-!
# Loops joined to the strands that they cross

A loop around a vertex of a cell decomposition, added to a coloured graph dual to the
decomposition, runs next to the strand of the graph across every edge at the vertex. This file
treats the coloured graphs in which the loop and the strand are joined, where they cross an
edge, by an endomorphism of the two strands together.

## Main results

* `StringNet.couponMk_slide`: morphisms between the colours of the loops slide through the
  edges, past endomorphisms that they intertwine.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Coupon

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The vertex of the graph with loops is the vertex with the loops next to the legs, followed
by the identification of the legs. -/
theorem cornerVertex_eq_cornerDress (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (f : F) (ψ : 𝟙_ C ⟶ boundaryWord M o base X f) :
    cornerVertex o base a κ X f ψ =
      cornerDress o base a κ X f ψ ≫ listMap (loopConv o a X) (walk M (base f)) :=
  rfl

/-- Without endomorphisms of the legs, the class is the value of the operator that adds loops
with the given corner morphisms. -/
theorem couponMk_id (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    couponMk k o base a κ X ψ (fun _ => 𝟙 _) = cornerLoops k M o base a κ (mk k M o base X ψ) := by
  rw [cornerLoops_mk]
  dsimp only [couponMk]
  congr 1
  funext f
  rw [listMap_id, Category.id_comp, cornerVertex_eq_cornerDress]

/-- **Morphisms between the colours of the loops slide through the edges, past endomorphisms
that they intertwine.** In the situation of `StringNet.cornerLoops_slide`, let the leg `d`
with the loops next to it pass through an endomorphism `Θm d` in the graph with loops of mixed
colours. If the morphisms towards the colours `a` intertwine `Θm` with `Θa`, and the morphisms
towards the colours `b` intertwine `Θm` with `Θb`, the class of the graph with loops coloured
`a` and the endomorphisms `Θa` is the class of the graph with loops coloured `b` and the
endomorphisms `Θb`. -/
theorem couponMk_slide {a b : V → C} (hp : ∀ v, D → (b v ⟶ a v))
    (hn : ∀ v, D → (a v ⟶ b v))
    (κ : ∀ d : D, 𝟙_ C ⟶
      cond (o.1 d) (a (M.vert ((M.rot⁻¹ * M.flip) d))) (b (M.vert ((M.rot⁻¹ * M.flip) d))) ⊗
        (cond (o.1 ((M.rot⁻¹ * M.flip) d)) (a (M.vert ((M.rot⁻¹ * M.flip) d)))
          (b (M.vert ((M.rot⁻¹ * M.flip) d))))ᘁ)
    (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f)
    (Θm : ∀ d : D, ((cond (o.1 d) (a (M.vert d)) (b (M.vert d)))ᘁ ⊗ leg M o X d) ⊗
        cond (o.1 d) (a (M.vert ((M.rot⁻¹ * M.flip) d))) (b (M.vert ((M.rot⁻¹ * M.flip) d))) ⟶
      ((cond (o.1 d) (a (M.vert d)) (b (M.vert d)))ᘁ ⊗ leg M o X d) ⊗
        cond (o.1 d) (a (M.vert ((M.rot⁻¹ * M.flip) d))) (b (M.vert ((M.rot⁻¹ * M.flip) d))))
    (Θa : ∀ d : D, ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⟶
      ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)))
    (Θb : ∀ d : D, ((b (M.vert d))ᘁ ⊗ leg M o X d) ⊗ b (M.vert ((M.rot⁻¹ * M.flip) d)) ⟶
      ((b (M.vert d))ᘁ ⊗ leg M o X d) ⊗ b (M.vert ((M.rot⁻¹ * M.flip) d)))
    (ha : ∀ d, Θm d ≫ (((mixIn₁ (o.1 d) (hn (M.vert d) d))ᘁ ▷ leg M o X d) ⊗ₘ
          mixOut₁ (o.1 d) (hp (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d))) =
        (((mixIn₁ (o.1 d) (hn (M.vert d) d))ᘁ ▷ leg M o X d) ⊗ₘ
          mixOut₁ (o.1 d) (hp (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d))) ≫ Θa d)
    (hb : ∀ d, Θm d ≫ (((mixIn₂ (o.1 d) (hp (M.vert d) d))ᘁ ▷ leg M o X d) ⊗ₘ
          mixOut₂ (o.1 d) (hn (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d))) =
        (((mixIn₂ (o.1 d) (hp (M.vert d) d))ᘁ ▷ leg M o X d) ⊗ₘ
          mixOut₂ (o.1 d) (hn (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d))) ≫ Θb d) :
    couponMk k o base a (fun d => κ d ≫
        (mixOut₁ (o.1 d) (hp (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d)) ⊗ₘ
          (mixIn₁ (o.1 ((M.rot⁻¹ * M.flip) d))
            (hn (M.vert ((M.rot⁻¹ * M.flip) d)) ((M.rot⁻¹ * M.flip) d)))ᘁ)) X ψ Θa =
      couponMk k o base b (fun d => κ d ≫
        (mixOut₂ (o.1 d) (hn (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d)) ⊗ₘ
          (mixIn₂ (o.1 ((M.rot⁻¹ * M.flip) d))
            (hp (M.vert ((M.rot⁻¹ * M.flip) d)) ((M.rot⁻¹ * M.flip) d)))ᘁ)) X ψ Θb := by
  have hn0 : ∀ f : F, Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f) ≠ 0 := fun f =>
    (Function.minimalPeriod_pos_of_mem_periodicPts
      ((M.rot⁻¹ * M.flip).injective.mem_periodicPts _)).ne'
  -- the vertex with loops of mixed colours and the endomorphisms `Θm`
  let Ψ : ∀ f : F, 𝟙_ C ⟶ listObj
      (fun d => mixed (o.1 d) (loopColour o a X (M.edge d)) (loopColour o b X (M.edge d)))
      (walk M (base f)) := fun f =>
    dressWord (A := leg M o X)
        (P := fun d => (cond (o.1 d) (a (M.vert d)) (b (M.vert d)))ᘁ)
        (S := fun d => cond (o.1 d) (a (M.vert ((M.rot⁻¹ * M.flip) d)))
          (b (M.vert ((M.rot⁻¹ * M.flip) d)))) (⇑(M.rot⁻¹ * M.flip)) κ
        (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f)) (base f)
        (pivotalCoevaluation (cond (o.1 (base f)) (a (M.vert (base f))) (b (M.vert (base f)))))
        (eqToHom (congrArg (fun x => (cond (o.1 x) (a (M.vert x)) (b (M.vert x)))ᘁ ⊗
              cond (o.1 (base f)) (a (M.vert (base f))) (b (M.vert (base f))))
            (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := base f))) ≫
          ε_ (cond (o.1 (base f)) (a (M.vert (base f))) (b (M.vert (base f)))) _) (ψ f) ≫
      listMap Θm (walk M (base f)) ≫
      listMap (fun d => slideConv o a b X d (o.1 d) rfl) (walk M (base f))
  have key := mk_slide (k := k) (base := base) (slideMap o hp hn X) Ψ
  have hA : ∀ f : F, Ψ f ≫
      listMap (fun d => toSource (o.1 d) (slideMap o hp hn X (M.edge d))) (walk M (base f)) =
      cornerDress o base a (fun d => κ d ≫
        (mixOut₁ (o.1 d) (hp (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d)) ⊗ₘ
          (mixIn₁ (o.1 ((M.rot⁻¹ * M.flip) d))
            (hn (M.vert ((M.rot⁻¹ * M.flip) d)) ((M.rot⁻¹ * M.flip) d)))ᘁ)) X f (ψ f) ≫
        listMap Θa (walk M (base f)) ≫ listMap (loopConv o a X) (walk M (base f)) := by
    intro f
    dsimp only [Ψ, cornerDress]
    rw [Category.assoc, Category.assoc, ← listMap_comp]
    have hleg : (fun d => slideConv o a b X d (o.1 d) rfl ≫
        toSource (o.1 d) (slideMap o hp hn X (M.edge d))) =
        fun d => (((mixIn₁ (o.1 d) (hn (M.vert d) d))ᘁ ▷ leg M o X d) ⊗ₘ
            mixOut₁ (o.1 d) (hp (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d))) ≫
          loopConv o a X d :=
      funext fun d => slideConv_toSource o hp hn X d (o.1 d) rfl
    rw [hleg, ← listMap_comp]
    have hΘ : (fun d => Θm d ≫ (((mixIn₁ (o.1 d) (hn (M.vert d) d))ᘁ ▷ leg M o X d) ⊗ₘ
            mixOut₁ (o.1 d) (hp (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d))) ≫
          loopConv o a X d) =
        fun d => (((mixIn₁ (o.1 d) (hn (M.vert d) d))ᘁ ▷ leg M o X d) ⊗ₘ
            mixOut₁ (o.1 d) (hp (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d))) ≫
          Θa d ≫ loopConv o a X d :=
      funext fun d => by rw [← Category.assoc, ha, Category.assoc]
    rw [hΘ, listMap_comp, listMap_comp, ← Category.assoc]
    congr 1
    exact dressWord_natural_strand_closing (A := leg M o X) (⇑(M.rot⁻¹ * M.flip)) κ
      (fun d => (mixIn₁ (o.1 d) (hn (M.vert d) d))ᘁ)
      (fun d => mixOut₁ (o.1 d) (hp (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d))) (hn0 f)
      (base f) (mixIn₁ (o.1 (base f)) (hn (M.vert (base f)) (base f))) _ _ _ _
      (pivotalCoevaluation_dinatural _)
      (closing_cast_dinatural (X := fun d => cond (o.1 d) (a (M.vert d)) (b (M.vert d)))
        (Y := fun d => a (M.vert d)) (fun d => mixIn₁ (o.1 d) (hn (M.vert d) d))
        Function.iterate_minimalPeriod _ _) (ψ f)
  have hB : ∀ f : F, Ψ f ≫
      listMap (fun d => toTarget (o.1 d) (slideMap o hp hn X (M.edge d))) (walk M (base f)) =
      cornerDress o base b (fun d => κ d ≫
        (mixOut₂ (o.1 d) (hn (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d)) ⊗ₘ
          (mixIn₂ (o.1 ((M.rot⁻¹ * M.flip) d))
            (hp (M.vert ((M.rot⁻¹ * M.flip) d)) ((M.rot⁻¹ * M.flip) d)))ᘁ)) X f (ψ f) ≫
        listMap Θb (walk M (base f)) ≫ listMap (loopConv o b X) (walk M (base f)) := by
    intro f
    dsimp only [Ψ, cornerDress]
    rw [Category.assoc, Category.assoc, ← listMap_comp]
    have hleg : (fun d => slideConv o a b X d (o.1 d) rfl ≫
        toTarget (o.1 d) (slideMap o hp hn X (M.edge d))) =
        fun d => (((mixIn₂ (o.1 d) (hp (M.vert d) d))ᘁ ▷ leg M o X d) ⊗ₘ
            mixOut₂ (o.1 d) (hn (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d))) ≫
          loopConv o b X d :=
      funext fun d => slideConv_toTarget o hp hn X d (o.1 d) rfl
    rw [hleg, ← listMap_comp]
    have hΘ : (fun d => Θm d ≫ (((mixIn₂ (o.1 d) (hp (M.vert d) d))ᘁ ▷ leg M o X d) ⊗ₘ
            mixOut₂ (o.1 d) (hn (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d))) ≫
          loopConv o b X d) =
        fun d => (((mixIn₂ (o.1 d) (hp (M.vert d) d))ᘁ ▷ leg M o X d) ⊗ₘ
            mixOut₂ (o.1 d) (hn (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d))) ≫
          Θb d ≫ loopConv o b X d :=
      funext fun d => by rw [← Category.assoc, hb, Category.assoc]
    rw [hΘ, listMap_comp, listMap_comp, ← Category.assoc]
    congr 1
    exact dressWord_natural_strand_closing (A := leg M o X) (⇑(M.rot⁻¹ * M.flip)) κ
      (fun d => (mixIn₂ (o.1 d) (hp (M.vert d) d))ᘁ)
      (fun d => mixOut₂ (o.1 d) (hn (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d))) (hn0 f)
      (base f) (mixIn₂ (o.1 (base f)) (hp (M.vert (base f)) (base f))) _ _ _ _
      (pivotalCoevaluation_dinatural _)
      (closing_cast_dinatural (X := fun d => cond (o.1 d) (a (M.vert d)) (b (M.vert d)))
        (Y := fun d => b (M.vert d)) (fun d => mixIn₂ (o.1 d) (hp (M.vert d) d))
        Function.iterate_minimalPeriod _ _) (ψ f)
  simp only [hA, hB] at key
  exact key

end Coupon

end StringNet
