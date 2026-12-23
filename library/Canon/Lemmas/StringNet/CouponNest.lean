/-
A loop added around a loop that is joined to a strand.
-/
import Canon.Lemmas.StringNet.CouponAt
import Canon.Lemmas.StringNet.CouponTrace
import Canon.Lemmas.StringNet.LoopCompose

/-!
# A loop added around a loop that is joined to a strand

Adding loops coloured `a v` around the vertices of a cell decomposition to a coloured graph
that already carries loops coloured `b v`, joined to the strands that they cross, gives the
graph with loops coloured `b v ⊗ a v`: the new loops lie outside the old ones and pass on the
two sides of the endomorphisms that join the old loops to the strands. For a single loop
around a vertex `p` this is the first step of the proof that the plaquette operator of `p`
absorbs a loop joined to a strand.

## Main results

* `StringNet.loops_couponMk`: loops added to a graph with loops joined to the strands.
* `StringNet.couponMk_congr_iso`: the class of a graph with loops joined to the strands, for
  isomorphic colours of the loops.
* `StringNet.loops_loopAt_loopCoupon`: a loop coloured `i` added around a loop coloured `A`
  that is joined to a strand is one loop coloured `A ⊗ i` joined to the strand.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An endomorphism of the first factor of a tensor product, between a tensor product of
morphisms whose second factor is the inverse of an isomorphism and one whose second factor is
that isomorphism. -/
theorem tensorHom_inv_comp_whiskerRight_comp_tensorHom_hom {P Q R R' : C} (f : Q ⟶ P)
    (ξ : P ⟶ P) (f' : P ⟶ Q) (g : R ≅ R') :
    (f ⊗ₘ g.inv) ≫ ξ ▷ R ≫ (f' ⊗ₘ g.hom) = (f ≫ ξ ≫ f') ▷ R' := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
    Iso.inv_hom_id, tensorHom_id]

end Monoidal

section NestLeg

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The endomorphism of a leg between two pairs of loops that acts as the endomorphism `θ` of
the leg between the first loops, the second loops passing on the two sides. -/
def nestEndo (Hb Ha Z Tb Ta : C) (θ : ((Hbᘁ : C) ⊗ Z) ⊗ Tb ⟶ ((Hbᘁ : C) ⊗ Z) ⊗ Tb) :
    (((Hb ⊗ Ha)ᘁ : C) ⊗ Z) ⊗ (Tb ⊗ Ta) ⟶ (((Hb ⊗ Ha)ᘁ : C) ⊗ Z) ⊗ (Tb ⊗ Ta) :=
  (nestLeg Hb Ha Z Tb Ta).hom ≫ ((Haᘁ : C) ◁ θ) ▷ Ta ≫ (nestLeg Hb Ha Z Tb Ta).inv

/-- The identity of the leg between the first loops gives the identity of the leg between the
pairs of loops. -/
theorem nestEndo_id (Hb Ha Z Tb Ta : C) : nestEndo Hb Ha Z Tb Ta (𝟙 _) = 𝟙 _ := by
  dsimp only [nestEndo]
  rw [MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp, Iso.hom_inv_id]

/-- An endomorphism that joins the strand to the first loop at the start of the leg only gives
the endomorphism that joins the strand to the pair of loops there, the second loop passing on
the left. -/
theorem nestEndo_whiskerRight (Hb Ha Z Tb Ta : C) (θ : (Hbᘁ : C) ⊗ Z ⟶ (Hbᘁ : C) ⊗ Z) :
    nestEndo Hb Ha Z Tb Ta (θ ▷ Tb) = nestCoupon Hb Ha Z θ ▷ (Tb ⊗ Ta) := by
  dsimp only [nestEndo, nestLeg, nestCoupon, flatten]
  monoidal

/-- The endomorphism `StringNet.nestCoupon` commutes with changes of the names of the colours
of the two loops. -/
theorem nestCoupon_cast {A i B I T : C} (Z : C) (hB : B = A) (hI : I = i) (hT : T = A ⊗ i)
    (hBI : B ⊗ I = T) (φ : (Aᘁ : C) ⊗ Z ⟶ (Aᘁ : C) ⊗ Z) :
    (eqToHom hBI)ᘁ ▷ Z ≫
        nestCoupon B I Z ((eqToHom hB.symm)ᘁ ▷ Z ≫ φ ≫ (eqToHom hB)ᘁ ▷ Z) ≫
        (eqToHom hBI.symm)ᘁ ▷ Z =
      (eqToHom hT.symm)ᘁ ▷ Z ≫ nestCoupon A i Z φ ≫ (eqToHom hT)ᘁ ▷ Z := by
  subst hB hI hT
  simp

/-- The morphisms of a leg with loops into and out of the leg with loops of mixed colours, for
isomorphic colours of the loops, are inverse to each other. -/
theorem mixOut₁_tensor_comp_mixIn₁_tensor (β : Bool) {A A' B B' : C} (L : C) (gA : A ≅ A')
    (gB : B ≅ B') :
    (((mixOut₁ β gA.inv)ᘁ ▷ L) ⊗ₘ mixIn₁ β gB.hom) ≫
        (((mixIn₁ β gA.hom)ᘁ ▷ L) ⊗ₘ mixOut₁ β gB.inv) = 𝟙 _ := by
  rw [tensorHom_comp_tensorHom, ← comp_whiskerRight, ← comp_rightAdjointMate,
    mixIn₁_comp_mixOut₁, mixIn₁_comp_mixOut₁, Iso.hom_inv_id, Iso.hom_inv_id, Bool.cond_self,
    Bool.cond_self, rightAdjointMate_id, id_whiskerRight, id_tensorHom_id]

/-- From the leg with loops coloured by the first colours into the leg with loops of mixed
colours and out of it towards the second colours: the isomorphisms of the colours. -/
theorem mixOut₁_tensor_comp_mixIn₂_tensor (β : Bool) {A A' B B' : C} (L : C) (gA : A ≅ A')
    (gB : B ≅ B') :
    (((mixOut₁ β gA.inv)ᘁ ▷ L) ⊗ₘ mixIn₁ β gB.hom) ≫
        (((mixIn₂ β gA.inv)ᘁ ▷ L) ⊗ₘ mixOut₂ β gB.hom) = (gA.invᘁ ▷ L) ⊗ₘ gB.hom := by
  rw [tensorHom_comp_tensorHom, ← comp_whiskerRight, ← comp_rightAdjointMate,
    mixIn₂_comp_mixOut₁, mixIn₁_comp_mixOut₂, Bool.cond_self, Bool.cond_self]

/-- Out of the leg with loops of mixed colours towards the second colours and back to the
first colours by the isomorphisms: out of it towards the first colours. -/
theorem mixIn₂_tensor_comp_iso (β : Bool) {A A' B B' : C} (L : C) (gA : A ≅ A')
    (gB : B ≅ B') :
    (((mixIn₂ β gA.inv)ᘁ ▷ L) ⊗ₘ mixOut₂ β gB.hom) ≫ ((gA.homᘁ ▷ L) ⊗ₘ gB.inv) =
      ((mixIn₁ β gA.hom)ᘁ ▷ L) ⊗ₘ mixOut₁ β gB.inv := by
  rw [tensorHom_comp_tensorHom, ← comp_whiskerRight, ← comp_rightAdjointMate]
  cases β
  · simp [mixIn₁, mixIn₂, mixOut₁, mixOut₂]
  · simp [mixIn₁, mixIn₂, mixOut₁, mixOut₂]

end NestLeg

section LoopAt

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {V : Type t}

/-- The colours of a loop coloured `Y` and a loop coloured `X` around the same vertex are the
colours of one loop coloured `Y ⊗ X`: equal at the vertex, and the unit object twice away from
it. -/
noncomputable def loopAtTensorIso (p : V) (Y X : C) (v : V) :
    loopAt p Y v ⊗ loopAt p X v ≅ loopAt p (Y ⊗ X) v :=
  open Classical in
  if h : v = p then
    eqToIso (by rw [loopAt_of_eq h, loopAt_of_eq h, loopAt_of_eq h])
  else
    eqToIso (by rw [loopAt_of_ne h, loopAt_of_ne h]) ≪≫ λ_ (𝟙_ C) ≪≫
      eqToIso (loopAt_of_ne h (Y ⊗ X)).symm

/-- At the vertex of the loops, the colours of two loops are the colour of one loop. -/
theorem loopAtTensorIso_of_eq {p v : V} (h : v = p) (Y X : C) :
    loopAtTensorIso p Y X v =
      eqToIso (by rw [loopAt_of_eq h, loopAt_of_eq h, loopAt_of_eq h]) := by
  unfold loopAtTensorIso
  exact dif_pos h

end LoopAt

section Vertex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- The vertex of a graph with loops coloured `b v` joined to the strands by endomorphisms
`Θ d`, after loops coloured `a v` have been added, is the vertex with loops coloured
`b v ⊗ a v` joined to the strands by the endomorphisms `Θ d` with the new loops on their two
sides, up to the regrouping of the colours of the strands. -/
theorem cornerVertex_cornerDress (a b : V → C) (X : E → C) (f : F)
    (ψ : 𝟙_ C ⟶ boundaryWord M o base X f)
    (Θ : ∀ d : D, ((b (M.vert d))ᘁ ⊗ leg M o X d) ⊗ b (M.vert ((M.rot⁻¹ * M.flip) d)) ⟶
      ((b (M.vert d))ᘁ ⊗ leg M o X d) ⊗ b (M.vert ((M.rot⁻¹ * M.flip) d))) :
    cornerVertex o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _)
        (loopColour o b X) f
        (cornerDress o base b (fun d => η_ (b (M.vert ((M.rot⁻¹ * M.flip) d))) _) X f ψ ≫
          listMap Θ (walk M (base f)) ≫ listMap (loopConv o b X) (walk M (base f))) =
      cornerDress o base (fun v => b v ⊗ a v)
          (fun d => η_ (b (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
            a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X f ψ ≫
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
  dsimp only [cornerVertex, cornerDress]
  rw [← listMap_comp, dressWord_natural_leg, dressWord_dressWord]
  have key := dressWord_tensor (A := leg M o X) (⇑(M.rot⁻¹ * M.flip)) (fun d => b (M.vert d))
    (fun d => a (M.vert d)) (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f)) (base f)
    (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := base f)) ψ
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
  (base : F → D)

/-- **Loops added to a graph with loops joined to the strands.** Adding loops coloured `a v`
around the vertices to the graph with loops coloured `b v`, in which the leg `d` together with
the loops next to it passes through the endomorphism `Θ d`, gives the graph with loops
coloured `b v ⊗ a v` in which the leg `d` passes through `Θ d` with the new loops on its two
sides. -/
theorem loops_couponMk (a b : V → C) (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f)
    (Θ : ∀ d : D, ((b (M.vert d))ᘁ ⊗ leg M o X d) ⊗ b (M.vert ((M.rot⁻¹ * M.flip) d)) ⟶
      ((b (M.vert d))ᘁ ⊗ leg M o X d) ⊗ b (M.vert ((M.rot⁻¹ * M.flip) d))) :
    loops k M o base a (couponMk k o base b
        (fun d => η_ (b (M.vert ((M.rot⁻¹ * M.flip) d))) _) X ψ Θ) =
      couponMk k o base (fun v => b v ⊗ a v)
        (fun d => η_ (b (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
          a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X ψ
        (fun d => nestEndo (b (M.vert d)) (a (M.vert d)) (leg M o X d)
          (b (M.vert ((M.rot⁻¹ * M.flip) d))) (a (M.vert ((M.rot⁻¹ * M.flip) d))) (Θ d)) := by
  dsimp only [couponMk, loops]
  rw [cornerLoops_mk, mk_comp_signedHom o base (loopColourNest o a b X)]
  congr 1
  funext f
  rw [cornerVertex_cornerDress]
  simp only [Category.assoc]

/-- **The class of a graph with loops joined to the strands, for isomorphic colours of the
loops.** Isomorphisms `g v : a v ≅ a' v` between the colours of the loops carry the
endomorphisms `Θ d` of the legs with the loops coloured `a` next to them to endomorphisms of
the legs with the loops coloured `a'`, and the two graphs have the same class. -/
theorem couponMk_congr_iso {a a' : V → C} (g : ∀ v, a v ≅ a' v) (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f)
    (Θ : ∀ d : D, ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⟶
      ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d))) :
    couponMk k o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X ψ Θ =
      couponMk k o base a' (fun d => η_ (a' (M.vert ((M.rot⁻¹ * M.flip) d))) _) X ψ
        (fun d => ((((g (M.vert d)).hom)ᘁ ▷ leg M o X d) ⊗ₘ
            (g (M.vert ((M.rot⁻¹ * M.flip) d))).inv) ≫ Θ d ≫
          ((((g (M.vert d)).inv)ᘁ ▷ leg M o X d) ⊗ₘ
            (g (M.vert ((M.rot⁻¹ * M.flip) d))).hom)) := by
  have key := couponMk_slide (k := k) o base (a := a) (b := a') (fun v _ => (g v).inv)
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
  (base : F → D)

variable {p : V} {d₀ : D} (hv : M.vert d₀ = p) (X : E → C)
  (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f)

/-- **A loop added around a loop that is joined to a strand.** Adding a loop coloured `i`
around the vertex `p` to the graph with a loop coloured `A` around `p`, joined to the strand
across the dart `d₀` by the endomorphism `φ`, gives the graph with one loop coloured `A ⊗ i`
around `p`, joined to the strand by `φ` with the strand `iᘁ` passing on its left. -/
theorem loops_loopAt_loopCoupon (A i : C)
    (φ : (Aᘁ : C) ⊗ leg M o X d₀ ⟶ (Aᘁ : C) ⊗ leg M o X d₀) :
    loops k M o base (loopAt p i) (loopCoupon k o base hv X ψ A φ) =
      loopCoupon k o base hv X ψ (A ⊗ i) (nestCoupon A i (leg M o X d₀) φ) := by
  dsimp only [loopCoupon]
  rw [loops_couponMk, couponMk_congr_iso o base (loopAtTensorIso p A i)]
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
