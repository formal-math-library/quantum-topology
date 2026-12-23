import Canon.Lemmas.StringNet.ExtendedAdditive
import Canon.Lemmas.StringNet.ExtendedLoopStrandSlide
import Canon.Lemmas.StringNet.LoopAdditive

/-!
# The loop operators of an extended surface depend additively on the colours of the loops

On the string-net space of an extended surface, as on a closed surface
(`StringNet.loops_congr_iso`, `StringNet.loops_loopAt_decomposition`), the operator
`StringNet.extendedLoops` that adds a loop around every vertex depends only on the isomorphism
classes of the colours of the loops, and the loop around one vertex is additive in its colour:
for a decomposition of an object into summands, the loop coloured by the object is the sum of
the loops coloured by the summands.

## Main results

* `StringNet.extendedLoops_eq_extendedCornerLoops_of_retract`: loops coloured by retracts are
  loops with the idempotents of the retracts in the corners.
* `StringNet.extendedLoops_congr_iso`: the operator depends on the colours up to isomorphism.
* `StringNet.extendedCornerLoops_sum_corner`: the operator is additive in the morphism of each
  corner.
* `StringNet.extendedCornerLoops_idempotent_collapse`: an idempotent in one corner of the loop
  around a vertex may be copied to all corners at that vertex.
* `StringNet.extendedLoops_loopAt_decomposition`: the loop around a vertex is additive in its
  colour.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Retract

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

/-- Loops coloured by retracts on an extended surface: if every `b v` is a retract of `a v`,
the loops coloured `b` are the loops coloured `a` with the idempotent of the retract in every
corner. -/
theorem extendedLoops_eq_extendedCornerLoops_of_retract {a b : V → C} (ι : ∀ v, b v ⟶ a v)
    (π : ∀ v, a v ⟶ b v) (h : ∀ v, ι v ≫ π v = 𝟙 (b v)) :
    extendedLoops k M o base Y b = extendedCornerLoops k M o base Y a (fun d =>
      η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        (π (M.vert ((M.rot⁻¹ * M.flip) d)) ≫ ι (M.vert ((M.rot⁻¹ * M.flip) d))) ▷ _) := by
  have key := extendedCornerLoops_slide (k := k) o base Y (a := a) (b := b) (fun v _ => ι v)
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

/-- On an extended surface the operator that adds loops depends only on the isomorphism
classes of the colours of the loops. -/
theorem extendedLoops_congr_iso (a a' : V → C) (φ : ∀ v, Nonempty (a v ≅ a' v)) :
    extendedLoops k M o base Y a = extendedLoops k M o base Y a' := by
  rw [extendedLoops_eq_extendedCornerLoops_of_retract (k := k) o base Y (a := a) (b := a')
    (fun v => (Classical.choice (φ v)).inv) (fun v => (Classical.choice (φ v)).hom)
    (fun v => Iso.inv_hom_id _)]
  simp only [Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
  rfl

end Retract

section Cross

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

/-- A strand laid around a vertex with an incoming strand is additive in the morphism that
carries the strand through the legs. -/
theorem crossClose_sum_thread {T : Type*} (𝒯 : Finset T) {P H W L P' Q : C}
    (c : H ⊗ P ⟶ P ⊗ H) (cl : 𝟙_ C ⟶ P ⊗ Q) (ev : P' ⊗ Q ⟶ 𝟙_ C) (t : T → (P ⊗ W ⟶ L ⊗ P'))
    (ψ : H ⟶ W) :
    crossClose c cl ev (∑ x ∈ 𝒯, t x) ψ = ∑ x ∈ 𝒯, crossClose c cl ev (t x) ψ := by
  unfold crossClose
  simp only [sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]

end Cross

section Corner

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- The class of a coloured graph on an extended surface is additive in the colour of one
vertex, for finite sums. -/
theorem extendedMk_sum {X : E → C} {T : Type*} (𝒯 : Finset T) (f : F)
    {ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f}
    {ψ' : T → ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f}
    (h : ∀ x ∈ 𝒯, ∀ f', f' ≠ f → ψ' x f' = ψ f') (hf : ψ f = ∑ x ∈ 𝒯, ψ' x f) :
    extendedMk k M o base Y X ψ = ∑ x ∈ 𝒯, extendedMk k M o base Y X (ψ' x) := by
  classical
  induction 𝒯 using Finset.induction_on generalizing ψ with
  | empty =>
    rw [Finset.sum_empty] at hf ⊢
    exact extendedMk_eq_zero f hf
  | insert x 𝒯 hx ih =>
    rw [Finset.sum_insert hx] at hf ⊢
    rw [extendedMk_add (ψ₁ := ψ' x) (ψ₂ := Function.update ψ f (∑ y ∈ 𝒯, ψ' y f)) f
      (fun f' hf' => ⟨h x (Finset.mem_insert_self x 𝒯) f' hf', Function.update_of_ne hf' _ _⟩)
      (by rw [hf, Function.update_self])]
    rw [ih (fun y hy f' hf' => by
      rw [h y (Finset.mem_insert_of_mem hy) f' hf', Function.update_of_ne hf'])
      (Function.update_self ..)]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A vertex of the graph with loops on an extended surface depends only on the corner
morphisms of its 2-cell. -/
theorem extendedCornerVertex_congr (a : V → C)
    {κ κ' : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ}
    (X : E → C) (f : F) (h : ∀ d ∈ walk M (base f), κ d = κ' d) (y : Option (Center C))
    (ψ : discSource y ⟶ boundaryWord M o base X f) :
    extendedCornerVertex o base a κ X f y ψ = extendedCornerVertex o base a κ' X f y ψ := by
  dsimp only [extendedCornerVertex]
  rw [discCornerDress_eq_crossClose, discCornerDress_eq_crossClose,
    thread_congr (⇑(M.rot⁻¹ * M.flip)) _ _ h]

/-- A vertex of the graph with loops on an extended surface is additive in the morphism of one
corner of its 2-cell. -/
theorem extendedCornerVertex_sum_corner (a : V → C) {T : Type*} (𝒯 : Finset T)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (κ' : T → ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (d₀ : D) (h₀ : κ d₀ = ∑ x ∈ 𝒯, κ' x d₀) (h : ∀ x ∈ 𝒯, ∀ d, d ≠ d₀ → κ' x d = κ d)
    (X : E → C) (f : F) (hmem : d₀ ∈ walk M (base f)) (y : Option (Center C))
    (ψ : discSource y ⟶ boundaryWord M o base X f) :
    extendedCornerVertex o base a κ X f y ψ =
      ∑ x ∈ 𝒯, extendedCornerVertex o base a (κ' x) X f y ψ := by
  dsimp only [extendedCornerVertex]
  simp only [discCornerDress_eq_crossClose]
  rw [thread_sum_corner (A := leg M o X) (P := fun d => (a (M.vert d))ᘁ)
      (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip)) 𝒯 κ κ' d₀ h₀ h _ _
      (nodup_walk M _) hmem,
    crossClose_sum_thread, Preadditive.sum_comp]

/-- The operator on the string-net space of an extended surface that adds loops with given
corner morphisms is additive in the morphism of one corner, when `base f` is a side of the
face `f` for every face `f`. -/
theorem extendedCornerLoops_sum_corner (hbase : ∀ f, M.face (base f) = f) (a : V → C)
    {T : Type*} (𝒯 : Finset T)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (κ' : T → ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (d₀ : D) (h₀ : κ d₀ = ∑ x ∈ 𝒯, κ' x d₀) (h : ∀ x ∈ 𝒯, ∀ d, d ≠ d₀ → κ' x d = κ d) :
    extendedCornerLoops k M o base Y a κ =
      ∑ x ∈ 𝒯, extendedCornerLoops k M o base Y a (κ' x) := by
  refine extendedHom_ext fun Z ψ => ?_
  rw [LinearMap.sum_apply]
  simp only [extendedCornerLoops_mk]
  refine extendedMk_sum o base Y 𝒯 (M.face d₀) (fun x hx f' hf' => ?_) ?_
  · exact extendedCornerVertex_congr o base a Z f' (fun d hd => h x hx d fun hdd =>
      hf' (by rw [← hdd]; exact ((mem_walk_base_iff M hbase f' d).1 hd).symm)) _ _
  · exact extendedCornerVertex_sum_corner o base a 𝒯 κ κ' d₀ h₀ h Z _
      ((mem_walk_base_iff M hbase _ _).2 rfl) _ _

end Corner

section Collapse

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

/-- On an extended surface, endomorphisms of the colours of the loops slide through the edges:
an endomorphism `u v x` on the loop around `v` where it crosses the edge of the dart `x` may be
absorbed in the corner morphism on either side of the edge. -/
theorem extendedCornerLoops_slide_endo (a : V → C) (u : ∀ v, D → (a v ⟶ a v))
    (m : ∀ d : D, a (M.vert ((M.rot⁻¹ * M.flip) d)) ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d))) :
    extendedCornerLoops k M o base Y a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        ((bif o.1 ((M.rot⁻¹ * M.flip) d) then 𝟙 _
            else u (M.vert ((M.rot⁻¹ * M.flip) d)) ((M.rot⁻¹ * M.flip) d)) ≫ m d ≫
          (bif o.1 d then 𝟙 _ else u (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d))) ▷ _) =
      extendedCornerLoops k M o base Y a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        ((bif o.1 ((M.rot⁻¹ * M.flip) d)
            then u (M.vert ((M.rot⁻¹ * M.flip) d)) ((M.rot⁻¹ * M.flip) d) else 𝟙 _) ≫ m d ≫
          (bif o.1 d then u (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d) else 𝟙 _)) ▷ _) := by
  have key := extendedCornerLoops_slide (k := k) o base Y (a := a) (b := a) u u
    (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫ m d ▷ _ ≫
      (mixIn₁ (o.1 d) (𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) d)))) ⊗ₘ
        (mixOut₁ (o.1 ((M.rot⁻¹ * M.flip) d)) (𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) d)))))ᘁ))
  simp only [Category.assoc, tensorHom_comp_tensorHom, ← comp_rightAdjointMate,
    mixIn₁_comp_mixOut₁, mixIn₁_comp_mixOut₂, mixIn₂_comp_mixOut₁, Category.id_comp,
    Category.comp_id, coevaluation_comp_whiskerRight_comp_tensorHom] at key
  exact key

/-- On an extended surface, an idempotent in the corners of the loops spreads to the next
corner around the vertex: if the corners at the darts of a set `R` carry the idempotents `ε`,
and `c` is in `R`, the corner at the next dart `rot c` at the same vertex may carry the
idempotent as well. -/
theorem extendedCornerLoops_idempotent_insert [DecidableEq D] (a : V → C) (ε : ∀ v, a v ⟶ a v)
    (hε : ∀ v, ε v ≫ ε v = ε v) (R : Finset D) (c : D) (hc : c ∈ R) :
    extendedCornerLoops k M o base Y a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        (if (M.rot⁻¹ * M.flip) d ∈ R then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _) ▷ _) =
      extendedCornerLoops k M o base Y a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        (if (M.rot⁻¹ * M.flip) d ∈ insert (M.rot c) R then ε (M.vert ((M.rot⁻¹ * M.flip) d))
          else 𝟙 _) ▷ _) := by
  have key := extendedCornerLoops_slide_endo (k := k) o base Y a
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

/-- On an extended surface, an idempotent in one corner of the loop around a vertex `p` spreads
to all corners at `p`: the loops with the idempotents `ε` in all corners, where `ε v` is the
identity for `v ≠ p`, are the loops with `ε` in the corner at one dart `c₀` at `p` only. -/
theorem extendedCornerLoops_idempotent_collapse [DecidableEq D] (a : V → C) (ε : ∀ v, a v ⟶ a v)
    (hε : ∀ v, ε v ≫ ε v = ε v) (p : V) (hp : ∀ v, v ≠ p → ε v = 𝟙 (a v)) (c₀ : D)
    (hc₀ : M.vert c₀ = p) :
    extendedCornerLoops k M o base Y a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        ε (M.vert ((M.rot⁻¹ * M.flip) d)) ▷ _) =
      extendedCornerLoops k M o base Y a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        (if (M.rot⁻¹ * M.flip) d = c₀ then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _) ▷ _) := by
  have hind : ∀ n : ℕ,
      extendedCornerLoops k M o base Y a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        (if (M.rot⁻¹ * M.flip) d ∈ (Finset.range (n + 1)).image (fun i => (M.rot ^ i) c₀)
          then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _) ▷ _) =
      extendedCornerLoops k M o base Y a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        (if (M.rot⁻¹ * M.flip) d = c₀ then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _) ▷ _) := by
    intro n
    induction n with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.image_singleton, pow_zero,
        Equiv.Perm.coe_one, id_eq, Finset.mem_singleton]
    | succ n ih =>
      rw [← ih, Finset.range_add_one (n := n + 1), Finset.image_insert, pow_succ',
        Equiv.Perm.mul_apply]
      exact (extendedCornerLoops_idempotent_insert o base Y a ε hε _ ((M.rot ^ n) c₀)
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

/-- On an extended surface the operator that adds a loop around a vertex `p` is additive in
the colour of the loop: for a decomposition of `X` into summands `S (idx t)`, the loop coloured
`X` is the sum of the loops coloured by the summands. Here `base f` is a side of the face `f`
for every face `f`. -/
theorem extendedLoops_loopAt_decomposition (hbase : ∀ f, M.face (base f) = f) (p : V)
    {I : Type*} {S : I → C} {X : C} (dec : Semisimple.Decomposition S X) :
    extendedLoops k M o base Y (loopAt p X) =
      ∑ t, extendedLoops k M o base Y (loopAt p (S (dec.idx t))) := by
  classical
  obtain ⟨c₀, hc₀⟩ := M.vert_surjective p
  have h1 : ∀ t, extendedLoops k M o base Y (loopAt p (S (dec.idx t))) =
      extendedCornerLoops k M o base Y (loopAt p X) (fun d =>
        η_ (loopAt p X (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
          (if (M.rot⁻¹ * M.flip) d = c₀
            then loopAtMap p (dec.π t ≫ dec.ι t) (M.vert ((M.rot⁻¹ * M.flip) d))
            else 𝟙 _) ▷ _) := by
    intro t
    rw [extendedLoops_eq_extendedCornerLoops_of_retract (k := k) o base Y (a := loopAt p X)
      (b := loopAt p (S (dec.idx t))) (loopAtMap p (dec.ι t)) (loopAtMap p (dec.π t))
      (fun v => by rw [loopAtMap_comp, dec.ι_π, loopAtMap_id])]
    simp only [loopAtMap_comp]
    exact extendedCornerLoops_idempotent_collapse o base Y (loopAt p X)
      (loopAtMap p (dec.π t ≫ dec.ι t))
      (fun v => by rw [loopAtMap_comp, Category.assoc, reassoc_of% (dec.ι_π t)]) p
      (fun v hv => loopAtMap_of_ne hv _) c₀ hc₀
  simp only [h1]
  have hσ : (M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip).symm c₀) = c₀ :=
    Equiv.apply_symm_apply _ _
  refine extendedCornerLoops_sum_corner o base Y hbase (loopAt p X) Finset.univ
    (fun d => η_ (loopAt p X (M.vert ((M.rot⁻¹ * M.flip) d))) _) _
    ((M.rot⁻¹ * M.flip).symm c₀) ?_ fun t _ d hd => ?_
  · simp only [if_pos hσ]
    rw [← Preadditive.comp_sum, ← sum_whiskerRight,
      loopAtMap_sum (by rw [hσ]; exact hc₀), dec.total, loopAtMap_id, id_whiskerRight,
      Category.comp_id]
  · rw [if_neg fun h => hd ((Equiv.eq_symm_apply _).2 h), id_whiskerRight, Category.comp_id]

end Collapse

end StringNet
