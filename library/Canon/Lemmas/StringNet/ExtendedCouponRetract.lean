import Canon.Lemmas.StringNet.CouponRetract
import Canon.Lemmas.StringNet.ExtendedCouponCollapse

/-!
# Loops on an extended surface joined to a strand, coloured by retracts

If the colours `b v` of loops around the vertices of a cell decomposition of an extended
surface are retracts of colours `a v`, the loops coloured `b` are the loops coloured `a` with
the idempotents of the retracts in the corners, also when the loops are joined to the strands
they cross by endomorphisms which the morphisms of the retracts intertwine. Hence a split
monomorphism between the colours of a single loop joined to a strand moves once around the
loop, as on a closed surface (`StringNet.loopCoupon_splitMono`).

## Main results

* `StringNet.extendedCouponMk_retract`: the loops coloured `b`, joined to one strand, are the
  loops coloured `a` with the idempotents in the corners, joined to the same strand.
* `StringNet.extendedLoopCoupon_splitMono`: a split monomorphism between the colours of a loop
  around a vertex, joined to a strand, moves once around the loop.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

section Retract

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Loops coloured by retracts and joined to the strands: if every `b v` is a retract of `a v`,
the loops coloured `b` are the loops coloured `a` with the idempotent of the retract in every
corner, provided that the morphisms of the retracts intertwine the endomorphisms that join the
loops to the strands, from `a` to `b` at the darts of the sign `s` and from `b` to `a` at the
other darts. -/
theorem extendedCouponMk_retract_of_intertwine (s : Bool) {a b : V → C} (ι : ∀ v, b v ⟶ a v)
    (π : ∀ v, a v ⟶ b v) (h : ∀ v, ι v ≫ π v = 𝟙 (b v)) (X : E → C)
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f)
    (Θa : ∀ d : D, ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⟶
      ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)))
    (Θb : ∀ d : D, ((b (M.vert d))ᘁ ⊗ leg M o X d) ⊗ b (M.vert ((M.rot⁻¹ * M.flip) d)) ⟶
      ((b (M.vert d))ᘁ ⊗ leg M o X d) ⊗ b (M.vert ((M.rot⁻¹ * M.flip) d)))
    (hab : ∀ d, o.1 d = s → Θa d ≫ (((ι (M.vert d))ᘁ ▷ leg M o X d) ⊗ₘ
          π (M.vert ((M.rot⁻¹ * M.flip) d))) =
        (((ι (M.vert d))ᘁ ▷ leg M o X d) ⊗ₘ π (M.vert ((M.rot⁻¹ * M.flip) d))) ≫ Θb d)
    (hba : ∀ d, o.1 d = !s → Θb d ≫ (((π (M.vert d))ᘁ ▷ leg M o X d) ⊗ₘ
          ι (M.vert ((M.rot⁻¹ * M.flip) d))) =
        (((π (M.vert d))ᘁ ▷ leg M o X d) ⊗ₘ ι (M.vert ((M.rot⁻¹ * M.flip) d))) ≫ Θa d) :
    extendedCouponMk k o base Y b (fun d => η_ (b (M.vert ((M.rot⁻¹ * M.flip) d))) _) X ψ Θb =
      extendedCouponMk k o base Y a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        (π (M.vert ((M.rot⁻¹ * M.flip) d)) ≫ ι (M.vert ((M.rot⁻¹ * M.flip) d))) ▷ _) X ψ Θa := by
  cases s
  · -- the mixed graph has the colours `b` at the positive darts
    have key := extendedCouponMk_slide (k := k) o base Y (a := b) (b := a) (fun v _ => π v)
      (fun v _ => ι v) (fun d => η_ (b (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        (mixIn₁ (o.1 d) (ι (M.vert ((M.rot⁻¹ * M.flip) d))) ⊗ₘ
          (mixOut₁ (o.1 ((M.rot⁻¹ * M.flip) d)) (π (M.vert ((M.rot⁻¹ * M.flip) d))))ᘁ)) X ψ
      (fun d => mixEnd (o.1 d) (leg M o X d) (Θb d) (Θa d)) Θb Θa
      (fun d => mixEnd_comp_mixIn₁ (o.1 d) _ _ _ _ _ (hab d))
      (fun d => mixEnd_comp_mixIn₂ (o.1 d) _ _ _ _ _ (hba d))
    have hB : ∀ d : D, (η_ (b (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        (mixIn₁ (o.1 d) (ι (M.vert ((M.rot⁻¹ * M.flip) d))) ⊗ₘ
          (mixOut₁ (o.1 ((M.rot⁻¹ * M.flip) d)) (π (M.vert ((M.rot⁻¹ * M.flip) d))))ᘁ)) ≫
        (mixOut₁ (o.1 d) (π (M.vert ((M.rot⁻¹ * M.flip) d))) ⊗ₘ
          (mixIn₁ (o.1 ((M.rot⁻¹ * M.flip) d)) (ι (M.vert ((M.rot⁻¹ * M.flip) d))))ᘁ) =
        η_ (b (M.vert ((M.rot⁻¹ * M.flip) d))) _ := by
      intro d
      rw [Category.assoc, tensorHom_comp_tensorHom, ← comp_rightAdjointMate, mixIn₁_comp_mixOut₁,
        mixIn₁_comp_mixOut₁, h, Bool.cond_self, Bool.cond_self, rightAdjointMate_id,
        id_tensorHom_id, Category.comp_id]
    have hA : ∀ d : D, (η_ (b (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        (mixIn₁ (o.1 d) (ι (M.vert ((M.rot⁻¹ * M.flip) d))) ⊗ₘ
          (mixOut₁ (o.1 ((M.rot⁻¹ * M.flip) d)) (π (M.vert ((M.rot⁻¹ * M.flip) d))))ᘁ)) ≫
        (mixOut₂ (o.1 d) (ι (M.vert ((M.rot⁻¹ * M.flip) d))) ⊗ₘ
          (mixIn₂ (o.1 ((M.rot⁻¹ * M.flip) d)) (π (M.vert ((M.rot⁻¹ * M.flip) d))))ᘁ) =
        η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
          (π (M.vert ((M.rot⁻¹ * M.flip) d)) ≫ ι (M.vert ((M.rot⁻¹ * M.flip) d))) ▷ _ := by
      intro d
      rw [Category.assoc, tensorHom_comp_tensorHom, ← comp_rightAdjointMate, mixIn₁_comp_mixOut₂,
        mixIn₂_comp_mixOut₁, Bool.cond_self, Bool.cond_self,
        coevaluation_comp_tensorHom_rightAdjointMate]
    simp only [hA, hB] at key
    exact key
  · -- the mixed graph has the colours `a` at the positive darts
    have key := extendedCouponMk_slide (k := k) o base Y (a := a) (b := b) (fun v _ => ι v)
      (fun v _ => π v) (fun d => η_ (b (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        (mixIn₂ (o.1 d) (ι (M.vert ((M.rot⁻¹ * M.flip) d))) ⊗ₘ
          (mixOut₂ (o.1 ((M.rot⁻¹ * M.flip) d)) (π (M.vert ((M.rot⁻¹ * M.flip) d))))ᘁ)) X ψ
      (fun d => mixEnd (o.1 d) (leg M o X d) (Θa d) (Θb d)) Θa Θb
      (fun d => mixEnd_comp_mixIn₁ (o.1 d) _ _ _ _ _ (hba d))
      (fun d => mixEnd_comp_mixIn₂ (o.1 d) _ _ _ _ _ (hab d))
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

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **Loops coloured by retracts, joined to a strand.** If every `b v` is a retract of `a v`, the
loops coloured `b` are the loops coloured `a` with the idempotent of the retract in every corner;
an endomorphism that joins the loop around the vertex of the dart `d₀` to the strand across
`d₀`, written as a morphism `θ` from the colour `b` to the colour `a` and the morphism of the
retract, becomes the morphism of the retract and then `θ`. -/
theorem extendedCouponMk_retract {a b : V → C} (ι : ∀ v, b v ⟶ a v) (π : ∀ v, a v ⟶ b v)
    (h : ∀ v, ι v ≫ π v = 𝟙 (b v)) (X : E → C) (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f)
    (d₀ : D) (θ : (b (M.vert d₀))ᘁ ⊗ leg M o X d₀ ⟶ (a (M.vert d₀))ᘁ ⊗ leg M o X d₀) :
    extendedCouponMk k o base Y b (fun d => η_ (b (M.vert ((M.rot⁻¹ * M.flip) d))) _) X ψ
        (couponAt o b X d₀ (θ ≫ (ι (M.vert d₀))ᘁ ▷ leg M o X d₀)) =
      extendedCouponMk k o base Y a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
          (π (M.vert ((M.rot⁻¹ * M.flip) d)) ≫ ι (M.vert ((M.rot⁻¹ * M.flip) d))) ▷ _) X ψ
        (couponAt o a X d₀ ((ι (M.vert d₀))ᘁ ▷ leg M o X d₀ ≫ θ)) := by
  refine extendedCouponMk_retract_of_intertwine o base Y (o.1 d₀) ι π h X ψ _ _ (fun d hd => ?_)
    (fun d hd => ?_)
  · by_cases hdd : d = d₀
    · subst hdd
      rw [couponAt_self, couponAt_self, whiskerRight_comp_tensorHom, tensorHom_comp_whiskerRight,
        Category.assoc]
    · rw [couponAt_of_ne o a X hdd, couponAt_of_ne o b X hdd, Category.id_comp, Category.comp_id]
  · have hdd : d ≠ d₀ := by
      rintro rfl
      cases h' : o.1 d <;> simp [h'] at hd
    rw [couponAt_of_ne o a X hdd, couponAt_of_ne o b X hdd, Category.id_comp, Category.comp_id]

end Retract

section Single

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C)) {p : V} {d₀ : D} (hv : M.vert d₀ = p) (X : E → C)
  (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **A split monomorphism moves once around a loop joined to a strand.** Let the loop around
`p` be joined to the strand across the dart `d₀` by an endomorphism that is the dual of a split
monomorphism `ι : S ⟶ T` followed by a morphism `θ`. The class of the graph with the loop
coloured `T` is the class of the graph with the loop coloured `S` that is joined to the strand
by `θ` followed by the dual of `ι`. -/
theorem extendedLoopCoupon_splitMono {S T : C} (ι : S ⟶ T) (π : T ⟶ S) (h : ι ≫ π = 𝟙 S)
    (θ : (Sᘁ : C) ⊗ leg M o X d₀ ⟶ (Tᘁ : C) ⊗ leg M o X d₀) :
    extendedLoopCoupon k o base Y hv X ψ T (ιᘁ ▷ leg M o X d₀ ≫ θ) =
      extendedLoopCoupon k o base Y hv X ψ S (θ ≫ ιᘁ ▷ leg M o X d₀) := by
  classical
  have hι : loopAtMap p ι (M.vert d₀) ≫ loopAtMap p (π ≫ ι) (M.vert d₀) =
      loopAtMap p ι (M.vert d₀) := by
    rw [loopAtMap_comp, ← Category.assoc, h, Category.id_comp]
  have hS : ((loopAtIso hv S).invᘁ ▷ leg M o X d₀) ≫ (θ ≫ ιᘁ ▷ leg M o X d₀) ≫
      ((loopAtIso hv S).homᘁ ▷ leg M o X d₀) =
      (((loopAtIso hv S).invᘁ ▷ leg M o X d₀) ≫ θ ≫ ((loopAtIso hv T).homᘁ ▷ leg M o X d₀)) ≫
        (loopAtMap p ι (M.vert d₀))ᘁ ▷ leg M o X d₀ := by
    rw [loopAtMap_eq_loopAtIso hv]
    simp only [comp_rightAdjointMate, comp_whiskerRight, Category.assoc]
    rw [← comp_whiskerRight_assoc ((loopAtIso hv T).homᘁ), ← comp_rightAdjointMate,
      Iso.inv_hom_id, rightAdjointMate_id, id_whiskerRight, Category.id_comp]
  have hT : (loopAtMap p (π ≫ ι) (M.vert d₀))ᘁ ▷ leg M o X d₀ ≫
      (loopAtMap p ι (M.vert d₀))ᘁ ▷ leg M o X d₀ ≫
        ((loopAtIso hv S).invᘁ ▷ leg M o X d₀) ≫ θ ≫ ((loopAtIso hv T).homᘁ ▷ leg M o X d₀) =
      ((loopAtIso hv T).invᘁ ▷ leg M o X d₀) ≫ (ιᘁ ▷ leg M o X d₀ ≫ θ) ≫
        ((loopAtIso hv T).homᘁ ▷ leg M o X d₀) := by
    rw [← comp_whiskerRight_assoc ((loopAtMap p (π ≫ ι) (M.vert d₀))ᘁ), ← comp_rightAdjointMate,
      hι, loopAtMap_eq_loopAtIso hv]
    simp only [comp_rightAdjointMate, comp_whiskerRight, Category.assoc]
    rw [← comp_whiskerRight_assoc ((loopAtIso hv S).homᘁ), ← comp_rightAdjointMate,
      Iso.inv_hom_id, rightAdjointMate_id, id_whiskerRight, Category.id_comp]
  dsimp only [extendedLoopCoupon]
  rw [hS, ← hT, extendedCouponMk_retract (k := k) o base Y (loopAtMap p ι) (loopAtMap p π)
    (fun v => by rw [loopAtMap_comp, h, loopAtMap_id])]
  simp only [loopAtMap_comp]
  rw [extendedCouponMk_idempotent_collapse o base Y (loopAt p T) (loopAtMap p (π ≫ ι))
      (fun v => by rw [loopAtMap_comp, Category.assoc, reassoc_of% h]) p
      (fun v hv' => loopAtMap_of_ne hv' _) X ψ d₀ hv,
    extendedCouponMk_absorb o base Y (loopAt p T) (loopAtMap p (π ≫ ι)) X ψ d₀]

end Single

end StringNet
