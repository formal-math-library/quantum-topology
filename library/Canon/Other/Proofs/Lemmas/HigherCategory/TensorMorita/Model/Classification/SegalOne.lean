import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.DiscreteMapping
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Square

/-!
# Segal spaces from their squares with a last edge

A simplicial object in Kan complexes whose last vertex of edges is a Kan fibration and whose maps
splitting off the last edge are trivial fibrations is a Segal space.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

universe u

namespace Canon.SimplicialSpace

variable {X : SimplicialSpace.{u}} {m l : ℕ}

/-- Splitting off a last edge twice gives the splitting in three parts. -/
theorem frontIncl_succ (m l : ℕ) :
    frontIncl m l ≫ frontIncl (m + l) 1 = frontIncl m (l + 1) ∧
      backIncl m l ≫ frontIncl (m + l) 1 = frontIncl l 1 ≫ backIncl m (l + 1) ∧
      backIncl (m + l) 1 = backIncl l 1 ≫ backIncl m (l + 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ Fin.ext ?_))
  · rfl
  · rfl
  · exact Nat.add_assoc m l i

/-- If the last vertex of edges is a Kan fibration and splitting off a last edge is a trivial
fibration, every last vertex is a Kan fibration. -/
theorem fibration_last (hv : Fibration ((X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op)))
    (hs : ∀ m, (MorphismProperty.monomorphisms SSet.{u}).rlp (spineMap X m 1)) :
    ∀ m, Fibration ((X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)) := by
  intro m
  induction m with
  | zero =>
    have e : SimplexCategory.const ⦋0⦌ ⦋0⦌ (Fin.last 0) = 𝟙 _ := Subsingleton.elim _ _
    rw [e, op_id, X.map_id]
    infer_instance
  | succ m ih =>
    have : Fibration (spineMap X m 1) :=
      (fibration_iff _).2 fun _ _ i hi ↦ hs m i (J_le_monomorphisms _ hi)
    have := fibration_pullback_snd ((X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op))
        (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    have e : ((X.map (SimplexCategory.const ⦋0⦌ ⦋(m + 1)⦌ (Fin.last (m + 1))).op)) = (spineMap X m 1
        ≫ pullback.snd _ _) ≫ ((X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op)) := by
      simp only [spineMap, pairMap, pullback.lift_snd]
      rw [← X.map_comp, ← op_comp]
      refine congrArg (fun f ↦ X.map (Quiver.Hom.op f)) ?_
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ Fin.ext ?_))
      rfl
    rw [e]
    infer_instance

/-- If the last vertex of edges is a Kan fibration and splitting off a last edge is a trivial
fibration, every map onto composable pairs is a weak equivalence. -/
theorem isWeakEquivalence_spineMap (hK : ∀ a, SSet.KanComplex (X.obj a))
    (hv : Fibration ((X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op)))
    (hs : ∀ m, (MorphismProperty.monomorphisms SSet.{u}).rlp (spineMap X m 1)) :
    ∀ l m, IsWeakEquivalence (spineMap X m l) := by
  have := hK
  have hl := fibration_last hv hs
  intro l
  induction l with
  | zero =>
    intro m
    have e : SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 _ := Subsingleton.elim _ _
    have : IsIso (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1)).op) := by
      rw [e, op_id, X.map_id]; infer_instance
    have h : spineMap X m 0 ≫ pullback.fst _ _ = 𝟙 _ :=
      (pullback.lift_fst _ _ _).trans (X.map_id _)
    exact (IsWeakEquivalence.comp_iff_left (.of_isIso (pullback.fst _ _))).1
      (h ▸ IsWeakEquivalence.of_isIso (𝟙 _))
  | succ l ih =>
    intro m
    let f := (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
    let g := X.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op
    let g' := X.map (SimplexCategory.const ⦋0⦌ ⦋l + 1⦌ 0).op
    let g₁ := X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
    have := hl m
    have := hl l
    have := hl (m + l)
    have : Fibration (pullback.snd f g ≫
        (X.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ (Fin.last l)).op)) := by
      have := fibration_pullback_snd f g
      infer_instance
    have eb : spineMap X m l ≫ pullback.snd f g ≫ (X.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ (Fin.last
        l)).op) = (X.map (SimplexCategory.const ⦋0⦌ ⦋(m + l)⦌ (Fin.last (m + l))).op) := by
      simp only [f, g, spineMap, pairMap, pullback.lift_snd_assoc]
      rw [← X.map_comp, ← op_comp]
      refine congrArg (fun f ↦ X.map (Quiver.Hom.op f)) ?_
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ Fin.ext ?_))
      rfl
    have hA : IsWeakEquivalence (pullback.map ((X.map (SimplexCategory.const ⦋0⦌ ⦋(m + l)⦌
        (Fin.last (m + l))).op)) g₁ (pullback.snd f g ≫ (X.map
        (SimplexCategory.const ⦋0⦌ ⦋l⦌ (Fin.last l)).op)) g₁
        (spineMap X m l) (𝟙 _) (𝟙 _) (by rw [Category.comp_id, eb]) (by simp)) :=
      IsWeakEquivalence.pullback_map_left (ih m) eb g₁
    obtain ⟨e₁, e₂, e₃⟩ := frontIncl_succ m l
    have eg : X.map (frontIncl l 1).op ≫ g = g' := by
      rw [← X.map_comp, ← op_comp]
      rfl
    let θ : pullback f g' ⟶ pullback (pullback.snd f g ≫
        (X.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ (Fin.last l)).op)) g₁ :=
      pullback.lift (pullback.lift (pullback.fst f g')
        (pullback.snd f g' ≫ X.map (frontIncl l 1).op)
        (by rw [pullback.condition, Category.assoc, eg]))
        (pullback.snd f g' ≫ X.map (backIncl l 1).op)
        (by simp only [g₁, pullback.lift_snd_assoc, Category.assoc, map_frontIncl_last])
    have hθ : (MorphismProperty.monomorphisms SSet.{u}).rlp θ := by
      let t : pullback (pullback.snd f g ≫ (X.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ (Fin.last l)).op))
          g₁ ⟶ pullback ((X.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ (Fin.last l)).op)) g₁ :=
        pullback.lift (pullback.fst _ _ ≫ pullback.snd _ _) (pullback.snd _ _)
          (by rw [Category.assoc, pullback.condition])
      refine MorphismProperty.of_isPullback
        (IsPullback.mk' (fst := pullback.snd f g') (snd := θ) (f := spineMap X l 1) (g := t)
          ?_ ?_ ?_) (hs l)
      · apply pullback.hom_ext <;> simp [θ, t, spineMap, pairMap, g₁]
      · intro C u u' h₁ h₂
        refine pullback.hom_ext ?_ h₁
        simpa [θ] using (h₂ =≫ pullback.fst _ _) =≫ pullback.fst _ _
      · intro C u v h
        have h₁ := h =≫ pullback.fst _ _
        have h₂ := h =≫ pullback.snd _ _
        simp only [t, g₁, spineMap, pairMap, Category.assoc, pullback.lift_fst, pullback.lift_snd]
          at h₁ h₂ ⊢
        refine ⟨pullback.lift (v ≫ pullback.fst _ _ ≫ pullback.fst _ _) u ?_,
          pullback.lift_snd _ _ _, ?_⟩
        · rw [Category.assoc, Category.assoc, pullback.condition, ← eg,
            ← Category.assoc u, h₁, Category.assoc, Category.assoc]
        · apply pullback.hom_ext
          · apply pullback.hom_ext <;> simp [θ, h₁, f, g, g', g₁]
          · simp [θ, h₂, f, g, g', g₁]
    refine (IsWeakEquivalence.comp_iff_left (.of_rlp hθ)).1 ?_
    refine (congrArg IsWeakEquivalence ?_).mp ((IsWeakEquivalence.of_rlp (hs (m + l))).comp hA)
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [f, g, g', g₁, θ, pullback.map, spineMap, pairMap, Category.assoc,
          pullback.lift_fst,
          pullback.lift_fst_assoc]
        rw [← X.map_comp, ← op_comp]
        exact congrArg (fun f ↦ X.map (Quiver.Hom.op f)) e₁
      · simp only [f, g, g', g₁, θ, pullback.map, spineMap, pairMap, Category.assoc,
          pullback.lift_fst,
          pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
        rw [← X.map_comp, ← op_comp, ← X.map_comp, ← op_comp]
        exact congrArg (fun f ↦ X.map (Quiver.Hom.op f)) e₂
    · simp only [f, g, g', g₁, θ, pullback.map, spineMap, pairMap, Category.assoc,
        pullback.lift_snd,
        pullback.lift_snd_assoc, Category.comp_id]
      rw [← X.map_comp, ← op_comp]
      exact congrArg (fun f ↦ X.map (Quiver.Hom.op f)) e₃

/-- A simplicial object in Kan complexes whose last vertex of edges is a Kan fibration and whose
maps splitting off a last edge are trivial fibrations is a Segal space. -/
theorem isSegalSpace_of_rlp_spineMap_one (hK : ∀ a, SSet.KanComplex (X.obj a))
    (hv : Fibration ((X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op)))
    (hs : ∀ m, (MorphismProperty.monomorphisms SSet.{u}).rlp (spineMap X m 1)) :
    X.IsSegalSpace := by
  refine ⟨hK, fun m l ↦ ?_⟩
  have := hK
  have := fibration_last hv hs m
  exact isHomotopyPullback_of_lift _ (IsPullback.of_hasPullback _ _)
    ((congrArg IsWeakEquivalence (pullback.hom_ext (by simp [pairMap]) (by simp [pairMap]))).mp
      (isWeakEquivalence_spineMap hK hv hs l m))

end Canon.SimplicialSpace
