import Canon.Lemmas.Semisimple.Completeness
import Canon.Lemmas.StringNet.GraphBimodule
import Canon.Lemmas.StringNet.LoopStrandSlide

/-!
# The loop operators depend additively on the colours of the loops

The operator `StringNet.loops` that adds a loop around every vertex depends only on the
isomorphism classes of the colours of the loops (`StringNet.loops_congr_iso`), and the loop
around one vertex is additive in its colour: for a decomposition of an object into summands,
the loop coloured by the object is the sum of the loops coloured by the summands
(`StringNet.loops_loopAt_decomposition`).

Loops coloured by retracts of given objects are loops coloured by these objects with the
idempotents of the retracts in the corners (`StringNet.loops_eq_cornerLoops_of_retract`). The
operator `StringNet.cornerLoops` is additive in the morphism of each corner
(`StringNet.cornerLoops_sum_corner`), and an idempotent in one corner of the loop around a
vertex may be copied to all corners at that vertex, since endomorphisms of the colour of the
loop slide through the edges (`StringNet.cornerLoops_idempotent_collapse`).
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Mix

variable {C : Type u} [Category.{v} C]

/-- Entering a mixed object from the first and leaving it towards the first. -/
theorem mixIn₁_comp_mixOut₁ (β : Bool) {A B : C} (h : A ⟶ B) (h' : B ⟶ A) :
    mixIn₁ β h ≫ mixOut₁ β h' = bif β then 𝟙 A else h ≫ h' := by
  cases β
  · rfl
  · exact Category.comp_id _

/-- Entering a mixed object from the first and leaving it towards the second. -/
theorem mixIn₁_comp_mixOut₂ (β : Bool) {A B : C} (h h' : A ⟶ B) :
    mixIn₁ β h ≫ mixOut₂ β h' = bif β then h' else h := by
  cases β
  · exact Category.comp_id _
  · exact Category.id_comp _

/-- Entering a mixed object from the second and leaving it towards the first. -/
theorem mixIn₂_comp_mixOut₁ (β : Bool) {A B : C} (h h' : B ⟶ A) :
    mixIn₂ β h ≫ mixOut₁ β h' = bif β then h else h' := by
  cases β
  · exact Category.id_comp _
  · exact Category.comp_id _

/-- Entering a mixed object from the second and leaving it towards the second. -/
theorem mixIn₂_comp_mixOut₂ (β : Bool) {A B : C} (h : B ⟶ A) (h' : A ⟶ B) :
    mixIn₂ β h ≫ mixOut₂ β h' = bif β then h ≫ h' else 𝟙 B := by
  cases β
  · exact Category.comp_id _
  · rfl

end Mix

section Coevaluation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The coevaluation followed by a morphism and the dual of a morphism in the other
direction. -/
theorem coevaluation_comp_tensorHom_rightAdjointMate {X Y : C} (ι : Y ⟶ X) (π : X ⟶ Y) :
    η_ Y (Yᘁ : C) ≫ (ι ⊗ₘ πᘁ) = η_ X (Xᘁ : C) ≫ (π ≫ ι) ▷ (Xᘁ : C) := by
  rw [tensorHom_def', ← Category.assoc, coevaluation_comp_rightAdjointMate, Category.assoc,
    ← comp_whiskerRight]

/-- Endomorphisms on the two strands of a coevaluation may be collected on the first
strand. -/
theorem coevaluation_comp_whiskerRight_comp_tensorHom {X : C} (m s p : X ⟶ X) :
    η_ X (Xᘁ : C) ≫ m ▷ (Xᘁ : C) ≫ (s ⊗ₘ pᘁ) = η_ X (Xᘁ : C) ≫ (p ≫ m ≫ s) ▷ (Xᘁ : C) := by
  rw [tensorHom_def, ← comp_whiskerRight_assoc, ← whisker_exchange,
    coevaluation_comp_rightAdjointMate_assoc, ← comp_whiskerRight]

end Coevaluation

section Retract

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- Loops coloured by retracts: if every `b v` is a retract of `a v`, the loops coloured `b`
are the loops coloured `a` with the idempotent of the retract in every corner. -/
theorem loops_eq_cornerLoops_of_retract {a b : V → C} (ι : ∀ v, b v ⟶ a v)
    (π : ∀ v, a v ⟶ b v) (h : ∀ v, ι v ≫ π v = 𝟙 (b v)) :
    loops k M o base b = cornerLoops k M o base a (fun d =>
      η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        (π (M.vert ((M.rot⁻¹ * M.flip) d)) ≫ ι (M.vert ((M.rot⁻¹ * M.flip) d))) ▷ _) := by
  have key := cornerLoops_slide (k := k) o base (a := a) (b := b) (fun v _ => ι v)
    (fun v _ => π v) (fun d => η_ (b (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
      (mixIn₂ (o.1 d) (ι (M.vert ((M.rot⁻¹ * M.flip) d))) ⊗ₘ
        (mixOut₂ (o.1 ((M.rot⁻¹ * M.flip) d)) (π (M.vert ((M.rot⁻¹ * M.flip) d))))ᘁ))
  have hA : ∀ d : D, (η_ (b (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
      (mixIn₂ (o.1 d) (ι (M.vert ((M.rot⁻¹ * M.flip) d))) ⊗ₘ
        (mixOut₂ (o.1 ((M.rot⁻¹ * M.flip) d)) (π (M.vert ((M.rot⁻¹ * M.flip) d))))ᘁ)) ≫
      (mixOut₁ (o.1 d) (ι (M.vert ((M.rot⁻¹ * M.flip) d))) ⊗ₘ
        (mixIn₁ (o.1 ((M.rot⁻¹ * M.flip) d)) (π (M.vert ((M.rot⁻¹ * M.flip) d))))ᘁ) =
      η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        (π (M.vert ((M.rot⁻¹ * M.flip) d)) ≫ ι (M.vert ((M.rot⁻¹ * M.flip) d))) ▷ _ := by
    intro d
    rw [Category.assoc, tensorHom_comp_tensorHom, ← comp_rightAdjointMate, mixIn₂_comp_mixOut₁,
      mixIn₁_comp_mixOut₂, Bool.cond_self, Bool.cond_self,
      coevaluation_comp_tensorHom_rightAdjointMate]
  have hB : ∀ d : D, (η_ (b (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
      (mixIn₂ (o.1 d) (ι (M.vert ((M.rot⁻¹ * M.flip) d))) ⊗ₘ
        (mixOut₂ (o.1 ((M.rot⁻¹ * M.flip) d)) (π (M.vert ((M.rot⁻¹ * M.flip) d))))ᘁ)) ≫
      (mixOut₂ (o.1 d) (π (M.vert ((M.rot⁻¹ * M.flip) d))) ⊗ₘ
        (mixIn₂ (o.1 ((M.rot⁻¹ * M.flip) d)) (ι (M.vert ((M.rot⁻¹ * M.flip) d))))ᘁ) =
      η_ (b (M.vert ((M.rot⁻¹ * M.flip) d))) _ := by
    intro d
    rw [Category.assoc, tensorHom_comp_tensorHom, ← comp_rightAdjointMate, mixIn₂_comp_mixOut₂,
      mixIn₂_comp_mixOut₂, h, Bool.cond_self, Bool.cond_self, rightAdjointMate_id,
      id_tensorHom_id, Category.comp_id]
  simp only [hA, hB] at key
  exact key.symm

/-- The operator that adds loops depends only on the isomorphism classes of the colours of the
loops. -/
theorem loops_congr_iso (a a' : V → C) (φ : ∀ v, Nonempty (a v ≅ a' v)) :
    loops k M o base a = loops k M o base a' := by
  rw [loops_eq_cornerLoops_of_retract (k := k) o base (a := a) (b := a')
    (fun v => (Classical.choice (φ v)).inv) (fun v => (Classical.choice (φ v)).hom)
    (fun v => Iso.inv_hom_id _)]
  simp only [Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
  rfl

end Retract

section Corner

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- The class of a coloured graph is additive in the colour of one vertex, for finite sums. -/
theorem mk_sum {X : E → C} {T : Type*} (𝒯 : Finset T) (f : F)
    {ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f}
    {ψ' : T → ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f}
    (h : ∀ x ∈ 𝒯, ∀ f', f' ≠ f → ψ' x f' = ψ f') (hf : ψ f = ∑ x ∈ 𝒯, ψ' x f) :
    mk k M o base X ψ = ∑ x ∈ 𝒯, mk k M o base X (ψ' x) := by
  classical
  induction 𝒯 using Finset.induction_on generalizing ψ with
  | empty =>
    rw [Finset.sum_empty] at hf ⊢
    exact mk_eq_zero f hf
  | insert x 𝒯 hx ih =>
    rw [Finset.sum_insert hx] at hf ⊢
    rw [mk_add (ψ₁ := ψ' x) (ψ₂ := Function.update ψ f (∑ y ∈ 𝒯, ψ' y f)) f
      (fun f' hf' => ⟨h x (Finset.mem_insert_self x 𝒯) f' hf', Function.update_of_ne hf' _ _⟩)
      (by rw [hf, Function.update_self])]
    rw [ih (fun y hy f' hf' => by
      rw [h y (Finset.mem_insert_of_mem hy) f' hf', Function.update_of_ne hf'])
      (Function.update_self ..)]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A vertex of the graph with loops depends only on the corner morphisms of its face. -/
theorem cornerVertex_congr (a : V → C)
    {κ κ' : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ}
    (X : E → C) (f : F) (h : ∀ d ∈ walk M (base f), κ d = κ' d)
    (ψ : 𝟙_ C ⟶ boundaryWord M o base X f) :
    cornerVertex o base a κ X f ψ = cornerVertex o base a κ' X f ψ := by
  dsimp only [cornerVertex, cornerDress]
  rw [dressWord_congr (⇑(M.rot⁻¹ * M.flip)) _ _ h]

/-- A vertex of the graph with loops is additive in the morphism of one corner of its face. -/
theorem cornerVertex_sum_corner (a : V → C) {T : Type*} (𝒯 : Finset T)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (κ' : T → ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (d₀ : D) (h₀ : κ d₀ = ∑ x ∈ 𝒯, κ' x d₀) (h : ∀ x ∈ 𝒯, ∀ d, d ≠ d₀ → κ' x d = κ d)
    (X : E → C) (f : F) (hmem : d₀ ∈ walk M (base f)) (ψ : 𝟙_ C ⟶ boundaryWord M o base X f) :
    cornerVertex o base a κ X f ψ = ∑ x ∈ 𝒯, cornerVertex o base a (κ' x) X f ψ := by
  dsimp only [cornerVertex, cornerDress]
  refine (congrArg (· ≫ listMap (loopConv o a X) (walk M (base f)))
    (dressWord_sum_corner (⇑(M.rot⁻¹ * M.flip)) 𝒯 κ κ' d₀ h₀ h _ _ (nodup_walk M _) hmem
      _ _ ψ)).trans ?_
  exact Preadditive.sum_comp ..

/-- The operator that adds loops with given corner morphisms is additive in the morphism of
one corner, when `base f` is a side of the face `f` for every face `f`. -/
theorem cornerLoops_sum_corner (hbase : ∀ f, M.face (base f) = f) (a : V → C) {T : Type*}
    (𝒯 : Finset T)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (κ' : T → ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (d₀ : D) (h₀ : κ d₀ = ∑ x ∈ 𝒯, κ' x d₀) (h : ∀ x ∈ 𝒯, ∀ d, d ≠ d₀ → κ' x d = κ d) :
    cornerLoops k M o base a κ = ∑ x ∈ 𝒯, cornerLoops k M o base a (κ' x) := by
  refine hom_ext fun Z ψ => ?_
  rw [LinearMap.sum_apply]
  simp only [cornerLoops_mk]
  refine mk_sum o base 𝒯 (M.face d₀) (fun x hx f' hf' => ?_) ?_
  · exact cornerVertex_congr o base a Z f' (fun d hd => h x hx d fun hdd =>
      hf' (by rw [← hdd]; exact ((mem_walk_base_iff M hbase f' d).1 hd).symm)) _
  · exact cornerVertex_sum_corner o base a 𝒯 κ κ' d₀ h₀ h Z _
      ((mem_walk_base_iff M hbase _ _).2 rfl) _

end Corner

section LoopAt

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {V : Type t}

/-- The colour at the vertex of a single loop. -/
theorem loopAt_of_eq {p v : V} (h : v = p) (X : C) : loopAt p X v = X := by
  unfold loopAt
  exact if_pos h

/-- The colour away from the vertex of a single loop. -/
theorem loopAt_of_ne {p v : V} (h : v ≠ p) (X : C) : loopAt p X v = 𝟙_ C := by
  unfold loopAt
  exact if_neg h

/-- The morphism between the colourings of a single loop around `p` that a morphism between
the colours of the loop induces: the given morphism at `p` and the identity of the unit object
at all other vertices. -/
noncomputable def loopAtMap (p : V) {X Y : C} (f : X ⟶ Y) (v : V) :
    loopAt p X v ⟶ loopAt p Y v :=
  open Classical in
  if h : v = p then eqToHom (loopAt_of_eq h X) ≫ f ≫ eqToHom (loopAt_of_eq h Y).symm
  else eqToHom ((loopAt_of_ne h X).trans (loopAt_of_ne h Y).symm)

/-- The morphism of single loops induced by an identity is the identity. -/
@[simp]
theorem loopAtMap_id (p : V) (X : C) (v : V) : loopAtMap p (𝟙 X) v = 𝟙 (loopAt p X v) := by
  unfold loopAtMap
  split_ifs <;> simp

/-- The morphism of single loops induced by a composite. -/
@[simp]
theorem loopAtMap_comp (p : V) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (v : V) :
    loopAtMap p f v ≫ loopAtMap p g v = loopAtMap p (f ≫ g) v := by
  unfold loopAtMap
  split_ifs <;> simp

/-- Away from the vertex of the loop, the morphism of single loops induced by an endomorphism
is the identity. -/
theorem loopAtMap_of_ne {p v : V} (h : v ≠ p) {X : C} (f : X ⟶ X) :
    loopAtMap p f v = 𝟙 (loopAt p X v) := by
  unfold loopAtMap
  rw [dif_neg h]
  simp

/-- At the vertex of the loop, the morphism of single loops is additive. -/
theorem loopAtMap_sum [Preadditive C] {p v : V} (h : v = p) {X Y : C} {T : Type*}
    (𝒯 : Finset T) (f : T → (X ⟶ Y)) :
    ∑ x ∈ 𝒯, loopAtMap p (f x) v = loopAtMap p (∑ x ∈ 𝒯, f x) v := by
  unfold loopAtMap
  simp only [dif_pos h, Preadditive.sum_comp, Preadditive.comp_sum]

end LoopAt

section Cond

variable {α : Type*} (β : Bool) (q : Prop) [Decidable q] (x y : α)

/-- A choice that is only made for the sign `false`, under a condition that forces this sign. -/
theorem cond_ite_of_imp_false (h : q → β = false) :
    (bif β then y else if q then x else y) = if q then x else y := by
  by_cases hq : q
  · rw [h hq, if_pos hq, cond_false]
  · rw [if_neg hq, Bool.cond_self]

/-- A choice that is only made for the sign `true`, under a condition that forces this sign. -/
theorem cond_ite_of_imp_true (h : q → β = true) :
    (bif β then if q then x else y else y) = if q then x else y := by
  by_cases hq : q
  · rw [h hq, if_pos hq, cond_true]
  · rw [if_neg hq, Bool.cond_self]

/-- A choice that is only made for the sign `false`, under a condition that excludes this
sign. -/
theorem cond_ite_of_imp_true' (h : q → β = true) :
    (bif β then y else if q then x else y) = y := by
  by_cases hq : q
  · rw [h hq, cond_true]
  · rw [if_neg hq, Bool.cond_self]

/-- A choice that is only made for the sign `true`, under a condition that excludes this
sign. -/
theorem cond_ite_of_imp_false' (h : q → β = false) :
    (bif β then if q then x else y else y) = y := by
  by_cases hq : q
  · rw [h hq, cond_false]
  · rw [if_neg hq, Bool.cond_self]

end Cond

section Collapse

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- Endomorphisms of the colours of the loops slide through the edges: an endomorphism
`u v x` on the loop around `v` where it crosses the edge of the dart `x` may be absorbed in the
corner morphism on either side of the edge. -/
theorem cornerLoops_slide_endo (a : V → C) (u : ∀ v, D → (a v ⟶ a v))
    (m : ∀ d : D, a (M.vert ((M.rot⁻¹ * M.flip) d)) ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d))) :
    cornerLoops k M o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        ((bif o.1 ((M.rot⁻¹ * M.flip) d) then 𝟙 _
            else u (M.vert ((M.rot⁻¹ * M.flip) d)) ((M.rot⁻¹ * M.flip) d)) ≫ m d ≫
          (bif o.1 d then 𝟙 _ else u (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d))) ▷ _) =
      cornerLoops k M o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        ((bif o.1 ((M.rot⁻¹ * M.flip) d)
            then u (M.vert ((M.rot⁻¹ * M.flip) d)) ((M.rot⁻¹ * M.flip) d) else 𝟙 _) ≫ m d ≫
          (bif o.1 d then u (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d) else 𝟙 _)) ▷ _) := by
  have key := cornerLoops_slide (k := k) o base (a := a) (b := a) u u
    (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫ m d ▷ _ ≫
      (mixIn₁ (o.1 d) (𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) d)))) ⊗ₘ
        (mixOut₁ (o.1 ((M.rot⁻¹ * M.flip) d)) (𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) d)))))ᘁ))
  simp only [Category.assoc, tensorHom_comp_tensorHom, ← comp_rightAdjointMate,
    mixIn₁_comp_mixOut₁, mixIn₁_comp_mixOut₂, mixIn₂_comp_mixOut₁, Category.id_comp,
    Category.comp_id, coevaluation_comp_whiskerRight_comp_tensorHom] at key
  exact key

/-- An idempotent in the corners of the loops spreads to the next corner around the vertex:
if the corners at the darts of a set `R` carry the idempotents `ε`, and `c` is in `R`, the
corner at the next dart `rot c` at the same vertex may carry the idempotent as well. -/
theorem cornerLoops_idempotent_insert [DecidableEq D] (a : V → C) (ε : ∀ v, a v ⟶ a v)
    (hε : ∀ v, ε v ≫ ε v = ε v) (R : Finset D) (c : D) (hc : c ∈ R) :
    cornerLoops k M o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        (if (M.rot⁻¹ * M.flip) d ∈ R then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _) ▷ _) =
      cornerLoops k M o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        (if (M.rot⁻¹ * M.flip) d ∈ insert (M.rot c) R then ε (M.vert ((M.rot⁻¹ * M.flip) d))
          else 𝟙 _) ▷ _) := by
  have key := cornerLoops_slide_endo (k := k) o base a
    (fun v x => if x = M.rot c then ε v else 𝟙 (a v))
    (fun d => if (M.rot⁻¹ * M.flip) d ∈ R then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _)
  have hflip : ∀ d, M.flip d = M.rot c → (M.rot⁻¹ * M.flip) d = c := fun d hd => by
    rw [Equiv.Perm.mul_apply, hd]
    exact Equiv.Perm.inv_eq_iff_eq.2 rfl
  have ho : ∀ d, M.flip d = M.rot c → o.1 d = !o.1 (M.rot c) := fun d hd => by
    rw [← hd, o.2, Bool.not_not]
  have hins : ∀ d : D, (if (M.rot⁻¹ * M.flip) d = M.rot c
        then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _) ≫
      (if (M.rot⁻¹ * M.flip) d ∈ R then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _) ≫ 𝟙 _ =
      if (M.rot⁻¹ * M.flip) d ∈ insert (M.rot c) R then ε (M.vert ((M.rot⁻¹ * M.flip) d))
        else 𝟙 _ := fun d => by
    by_cases h1 : (M.rot⁻¹ * M.flip) d = M.rot c
    · rw [if_pos h1, if_pos (Finset.mem_insert.2 (Or.inl h1)), Category.comp_id]
      by_cases h2 : (M.rot⁻¹ * M.flip) d ∈ R
      · rw [if_pos h2, hε]
      · rw [if_neg h2, Category.comp_id]
    · rw [if_neg h1, Category.id_comp, Category.comp_id]
      by_cases h2 : (M.rot⁻¹ * M.flip) d ∈ R
      · rw [if_pos h2, if_pos (Finset.mem_insert_of_mem h2)]
      · rw [if_neg h2, if_neg fun h => (Finset.mem_insert.1 h).elim h1 h2]
  have hsame : ∀ d : D, 𝟙 _ ≫
      (if (M.rot⁻¹ * M.flip) d ∈ R then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _) ≫
      (if M.flip d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _) =
      if (M.rot⁻¹ * M.flip) d ∈ R then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _ := fun d => by
    by_cases h1 : M.flip d = M.rot c
    · have h2 : (M.rot⁻¹ * M.flip) d ∈ R := by rw [hflip d h1]; exact hc
      rw [if_pos h1, if_pos h2, Category.id_comp, hε]
    · rw [if_neg h1, Category.id_comp, Category.comp_id]
  cases hs : o.1 (M.rot c)
  · have hL : ∀ d : D, (bif o.1 ((M.rot⁻¹ * M.flip) d) then 𝟙 _
          else if (M.rot⁻¹ * M.flip) d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d))
            else 𝟙 _) =
        if (M.rot⁻¹ * M.flip) d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _ :=
      fun d => cond_ite_of_imp_false _ _ _ _ fun h => by rw [h, hs]
    have hL' : ∀ d : D, (bif o.1 d then 𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) d)))
          else if M.flip d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _) = 𝟙 _ :=
      fun d => cond_ite_of_imp_true' _ _ _ _ fun h => by rw [ho d h, hs]; rfl
    have hR : ∀ d : D, (bif o.1 ((M.rot⁻¹ * M.flip) d)
          then if (M.rot⁻¹ * M.flip) d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d))
            else 𝟙 _
          else 𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) d)))) = 𝟙 _ :=
      fun d => cond_ite_of_imp_false' _ _ _ _ fun h => by rw [h, hs]
    have hR' : ∀ d : D, (bif o.1 d
          then if M.flip d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _
          else 𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) d)))) =
        if M.flip d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _ :=
      fun d => cond_ite_of_imp_true _ _ _ _ fun h => by rw [ho d h, hs]; rfl
    simp only [hL, hL', hR, hR', hins, hsame] at key
    exact key.symm
  · have hL : ∀ d : D, (bif o.1 ((M.rot⁻¹ * M.flip) d) then 𝟙 _
          else if (M.rot⁻¹ * M.flip) d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d))
            else 𝟙 _) = 𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) d))) :=
      fun d => cond_ite_of_imp_true' _ _ _ _ fun h => by rw [h, hs]
    have hL' : ∀ d : D, (bif o.1 d then 𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) d)))
          else if M.flip d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _) =
        if M.flip d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _ :=
      fun d => cond_ite_of_imp_false _ _ _ _ fun h => by rw [ho d h, hs]; rfl
    have hR : ∀ d : D, (bif o.1 ((M.rot⁻¹ * M.flip) d)
          then if (M.rot⁻¹ * M.flip) d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d))
            else 𝟙 _
          else 𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) d)))) =
        if (M.rot⁻¹ * M.flip) d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _ :=
      fun d => cond_ite_of_imp_true _ _ _ _ fun h => by rw [h, hs]
    have hR' : ∀ d : D, (bif o.1 d
          then if M.flip d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _
          else 𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) d)))) = 𝟙 _ :=
      fun d => cond_ite_of_imp_false' _ _ _ _ fun h => by rw [ho d h, hs]; rfl
    simp only [hL, hL', hR, hR', hins, hsame] at key
    exact key

/-- An idempotent in one corner of the loop around a vertex `p` spreads to all corners at `p`:
the loops with the idempotents `ε` in all corners, where `ε v` is the identity for `v ≠ p`, are
the loops with `ε` in the corner at one dart `c₀` at `p` only. -/
theorem cornerLoops_idempotent_collapse [DecidableEq D] (a : V → C) (ε : ∀ v, a v ⟶ a v)
    (hε : ∀ v, ε v ≫ ε v = ε v) (p : V) (hp : ∀ v, v ≠ p → ε v = 𝟙 (a v)) (c₀ : D)
    (hc₀ : M.vert c₀ = p) :
    cornerLoops k M o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        ε (M.vert ((M.rot⁻¹ * M.flip) d)) ▷ _) =
      cornerLoops k M o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        (if (M.rot⁻¹ * M.flip) d = c₀ then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _) ▷ _) := by
  have hind : ∀ n : ℕ,
      cornerLoops k M o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        (if (M.rot⁻¹ * M.flip) d ∈ (Finset.range (n + 1)).image (fun i => (M.rot ^ i) c₀)
          then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _) ▷ _) =
      cornerLoops k M o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        (if (M.rot⁻¹ * M.flip) d = c₀ then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _) ▷ _) := by
    intro n
    induction n with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.image_singleton, pow_zero,
        Equiv.Perm.coe_one, id_eq, Finset.mem_singleton]
    | succ n ih =>
      rw [← ih, Finset.range_add_one (n := n + 1), Finset.image_insert, pow_succ',
        Equiv.Perm.mul_apply]
      exact (cornerLoops_idempotent_insert o base a ε hε _ ((M.rot ^ n) c₀)
        (Finset.mem_image.2 ⟨n, Finset.mem_range.2 (Nat.lt_succ_self n), rfl⟩)).symm
  rw [← hind (orderOf M.rot)]
  congr 1
  funext d
  by_cases h : (M.rot⁻¹ * M.flip) d ∈
      (Finset.range (orderOf M.rot + 1)).image (fun i => (M.rot ^ i) c₀)
  · rw [if_pos h]
  · rw [if_neg h, hp _ fun hv => h ?_]
    have hsc : M.rot.SameCycle c₀ ((M.rot⁻¹ * M.flip) d) :=
      (M.vert_eq_iff _ _).1 (hc₀.trans hv.symm)
    obtain ⟨i, hi, hie⟩ := hsc.exists_pow_eq'
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_lt hi), hie⟩

/-- The operator that adds a loop around a vertex `p` is additive in the colour of the loop:
for a decomposition of `X` into summands `S (idx t)`, the loop coloured `X` is the sum of the
loops coloured by the summands. Here `base f` is a side of the face `f` for every face `f`. -/
theorem loops_loopAt_decomposition (hbase : ∀ f, M.face (base f) = f) (p : V) {I : Type*}
    {S : I → C} {X : C} (dec : Semisimple.Decomposition S X) :
    loops k M o base (loopAt p X) = ∑ t, loops k M o base (loopAt p (S (dec.idx t))) := by
  classical
  obtain ⟨c₀, hc₀⟩ := M.vert_surjective p
  have h1 : ∀ t, loops k M o base (loopAt p (S (dec.idx t))) =
      cornerLoops k M o base (loopAt p X) (fun d =>
        η_ (loopAt p X (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
          (if (M.rot⁻¹ * M.flip) d = c₀
            then loopAtMap p (dec.π t ≫ dec.ι t) (M.vert ((M.rot⁻¹ * M.flip) d))
            else 𝟙 _) ▷ _) := by
    intro t
    rw [loops_eq_cornerLoops_of_retract (k := k) o base (a := loopAt p X)
      (b := loopAt p (S (dec.idx t))) (loopAtMap p (dec.ι t)) (loopAtMap p (dec.π t))
      (fun v => by rw [loopAtMap_comp, dec.ι_π, loopAtMap_id])]
    simp only [loopAtMap_comp]
    exact cornerLoops_idempotent_collapse o base (loopAt p X)
      (loopAtMap p (dec.π t ≫ dec.ι t))
      (fun v => by rw [loopAtMap_comp, Category.assoc, reassoc_of% (dec.ι_π t)]) p
      (fun v hv => loopAtMap_of_ne hv _) c₀ hc₀
  simp only [h1]
  have hσ : (M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip).symm c₀) = c₀ :=
    Equiv.apply_symm_apply _ _
  refine cornerLoops_sum_corner o base hbase (loopAt p X) Finset.univ
    (fun d => η_ (loopAt p X (M.vert ((M.rot⁻¹ * M.flip) d))) _) _
    ((M.rot⁻¹ * M.flip).symm c₀) ?_ fun t _ d hd => ?_
  · simp only [if_pos hσ]
    rw [← Preadditive.comp_sum, ← sum_whiskerRight,
      loopAtMap_sum (by rw [hσ]; exact hc₀), dec.total, loopAtMap_id, id_whiskerRight,
      Category.comp_id]
  · rw [if_neg fun h => hd ((Equiv.eq_symm_apply _).2 h), id_whiskerRight, Category.comp_id]

end Collapse

end StringNet
