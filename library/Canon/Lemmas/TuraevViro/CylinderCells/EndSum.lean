/-
The labels of the ends of a combinatorial cobordism as sums over simple labels.
-/
import Canon.Lemmas.StringNet.SummandActions
import Canon.Lemmas.TuraevViro.CylinderCells.EndAction

/-!
# The labels of the ends of a cobordism

The linear map of a labelled combinatorial cobordism is a function of the labels of the edges on its
two surfaces and in its interior. The labels on one of the surfaces may be replaced by simple ones:
the linear map is the sum, over these simple labels, of the linear maps followed or preceded by the
change of colours.

## Main results

* `TuraevViro.CombinatorialCobordism.bijective_mEdge`: the edges of a cobordism.
* `TuraevViro.CombinatorialCobordism.exists_labelMap`: the linear map as a function of the labels,
  with the two sums.
-/

universe w v u

namespace TuraevViro.CombinatorialCobordism

open CategoryTheory MonoidalCategory TensorCat StringNet
open scoped TensorProduct

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}

/-- The edges of a cobordism are those of its two surfaces and those in its interior. -/
theorem bijective_mEdge (W : CombinatorialCobordism N₁ N₂) :
    Function.Bijective (Sum.elim (fun e => (W.source.edge e).1)
      (Sum.elim (Subtype.val : {e // ¬ W.manifold.toCellGluing.IsBoundaryEdge e} → _)
        fun e => (W.target.edge e).1)) := by
  refine ⟨?_, fun e => ?_⟩
  · have hs := fun e (a : {e // ¬ W.manifold.toCellGluing.IsBoundaryEdge e})
      (h : (W.source.edge e).1 = a.1) => a.2 (h ▸ (W.source.edge e).2)
    have ht := fun e (a : {e // ¬ W.manifold.toCellGluing.IsBoundaryEdge e})
      (h : (W.target.edge e).1 = a.1) => a.2 (h ▸ (W.target.edge e).2)
    have hi : ∀ {x y : E₁ ⊕ E₂}, (Sum.elim W.source.edge W.target.edge x).1 =
        (Sum.elim W.source.edge W.target.edge y).1 → x = y := fun h =>
      W.bijective_edge.1 (Subtype.ext h)
    rintro (a | a | a) (b | b | b) hab
    · exact congrArg _ (Sum.inl_injective (hi (x := .inl a) (y := .inl b) hab))
    · exact (hs a b hab).elim
    · exact (Sum.inl_ne_inr (hi (x := .inl a) (y := .inr b) hab)).elim
    · exact (hs b a hab.symm).elim
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext hab)
    · exact (ht b a hab.symm).elim
    · exact (Sum.inr_ne_inl (hi (x := .inr a) (y := .inl b) hab)).elim
    · exact (ht a b hab).elim
    · exact congrArg (Sum.inr ∘ Sum.inr) (Sum.inr_injective (hi (x := .inr a) (y := .inr b) hab))
  · by_cases he : W.manifold.toCellGluing.IsBoundaryEdge e
    · obtain ⟨a | a, ha⟩ := W.bijective_edge.2 ⟨e, he⟩
      · exact ⟨.inl a, congrArg Subtype.val ha⟩
      · exact ⟨.inr (.inr a), congrArg Subtype.val ha⟩
    · exact ⟨.inr (.inl ⟨e, he⟩), rfl⟩

variable {W : CombinatorialCobordism N₁ N₂}
  {o : W.manifold.EdgeOrientation} {b : W.manifold.FirstSides}
  {o₁ : Orientation N₁} {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}}
  {o₂ : Orientation N₂} {b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}}
  (hW : W.Restricts o b o₁ b₁ o₂ b₂)
  (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- **The linear map of a labelled cobordism as a function of the labels** on the first surface, in
the interior and on the second surface. It is the sum over the simple labels of the second surface
of the maps followed by the change of colours, and the sum over the simple labels of the first
surface of the change of colours followed by the maps. -/
theorem exists_labelMap [Fintype E₁] [Fintype E₂] [Fintype (SimpleClass C)] [DecidableEq E₁]
    [DecidableEq E₂] :
    ∃ L : ∀ (X₁ : E₁ → C) (_ : {e // ¬ W.manifold.toCellGluing.IsBoundaryEdge e} → C)
        (X₂ : E₂ → C), (⨂[k] f : F₁, (𝟙_ C ⟶ boundaryWord N₁ o₁ b₁.1 X₁ f)) →ₗ[k]
          ⨂[k] f : F₂, (𝟙_ C ⟶ boundaryWord N₂ o₂ b₂.1 X₂ f),
      (∀ (X : W.manifold.toCellGluing.MEdge → C) {X₁ a X₂}
        (h₁ : (fun e => X (W.source.edge e).1) = X₁) (_ : (fun e => X e.1) = a)
        (h₂ : (fun e => X (W.target.edge e).1) = X₂),
        labelHom hW k h₁ h₂ (W.manifold.labelledInvariant k o b X) = L X₁ a X₂) ∧
      (∀ X₁ a X₂, L X₁ a X₂ = ∑ l : E₂ → SimpleClass C,
        (∏ e, PivotalCategoryB.scalarDim k (l e).out) •
          (project k N₂ o₂ b₂.1 (fun e => (l e).out) X₂ ∘ₗ L X₁ a fun e => (l e).out)) ∧
      ∀ X₁ a X₂, L X₁ a X₂ = ∑ l : E₁ → SimpleClass C,
        (∏ e, PivotalCategoryB.scalarDim k (l e).out) •
          (L (fun e => (l e).out) a X₂ ∘ₗ project k N₁ o₁ b₁.1 X₁ fun e => (l e).out) := by
  classical
  -- a labelling from its three parts
  have hG : ∀ (X₁ : E₁ → C) (a : {e // ¬ W.manifold.toCellGluing.IsBoundaryEdge e} → C)
      (X₂ : E₂ → C), ∃ X : W.manifold.toCellGluing.MEdge → C,
        (fun e => X (W.source.edge e).1) = X₁ ∧ (fun e => X e.1) = a ∧
          (fun e => X (W.target.edge e).1) = X₂ := fun X₁ a X₂ => by
    let ε := Equiv.ofBijective _ W.bijective_edge
    refine ⟨fun e => if h : W.manifold.toCellGluing.IsBoundaryEdge e then
      Sum.elim X₁ X₂ (ε.symm ⟨e, h⟩) else a ⟨e, h⟩, funext fun e => ?_, funext fun e => ?_,
        funext fun e => ?_⟩
    · exact (dif_pos (W.source.edge e).2).trans (congrArg (Sum.elim X₁ X₂)
        (ε.symm_apply_apply (.inl e)))
    · exact dif_neg e.2
    · exact (dif_pos (W.target.edge e).2).trans (congrArg (Sum.elim X₁ X₂)
        (ε.symm_apply_apply (.inr e)))
  choose G hG₁ hG₀ hG₂ using hG
  have hL : ∀ (X : W.manifold.toCellGluing.MEdge → C) {X₁ a X₂}
      (h₁ : (fun e => X (W.source.edge e).1) = X₁) (_ : (fun e => X e.1) = a)
      (h₂ : (fun e => X (W.target.edge e).1) = X₂),
      labelHom hW k h₁ h₂ (W.manifold.labelledInvariant k o b X) =
        labelHom hW k (hG₁ X₁ a X₂) (hG₂ X₁ a X₂)
          (W.manifold.labelledInvariant k o b (G X₁ a X₂)) := fun X X₁ a X₂ h₁ h₀ h₂ => by
    obtain rfl : X = G X₁ a X₂ := funext fun e => by
      by_cases he : W.manifold.toCellGluing.IsBoundaryEdge e
      · obtain ⟨e | e, he⟩ := W.bijective_edge.2 ⟨e, he⟩
        · obtain rfl := congrArg Subtype.val he
          exact congrFun (h₁.trans (hG₁ X₁ a X₂).symm) e
        · obtain rfl := congrArg Subtype.val he
          exact congrFun (h₂.trans (hG₂ X₁ a X₂).symm) e
      · exact congrFun (h₀.trans (hG₀ X₁ a X₂).symm) ⟨e, he⟩
    rfl
  let L : ∀ (X₁ : E₁ → C) (_ : {e // ¬ W.manifold.toCellGluing.IsBoundaryEdge e} → C)
      (X₂ : E₂ → C), (⨂[k] f : F₁, (𝟙_ C ⟶ boundaryWord N₁ o₁ b₁.1 X₁ f)) →ₗ[k]
        ⨂[k] f : F₂, (𝟙_ C ⟶ boundaryWord N₂ o₂ b₂.1 X₂ f) := fun X₁ a X₂ =>
    labelHom hW k (hG₁ X₁ a X₂) (hG₂ X₁ a X₂) (W.manifold.labelledInvariant k o b (G X₁ a X₂))
  have hXY : ∀ {X₁ Y₁ : E₁ → C} {a} {X₂ Y₂ : E₂ → C} (e),
      ¬ W.manifold.toCellGluing.IsBoundaryEdge e → G X₁ a X₂ e = G Y₁ a Y₂ e := fun e he =>
    congrFun ((hG₀ _ _ _).trans (hG₀ _ _ _).symm) ⟨e, he⟩
  have hid : ∀ {D V E F : Type} [Finite D] (N : CombinatorialMapB D V E F) (o : Orientation N)
      (b : F → D) (X : E → C), PiTensorProduct.map (fun i => Linear.rightComp k (𝟙_ C)
        (actWord N o b (fun _ e => 𝟙 (X e)) (fun _ e => 𝟙 (X e)) i)) = LinearMap.id :=
    fun N o b X => by
      rw [← PiTensorProduct.map_id]
      exact congrArg PiTensorProduct.map (funext fun i => LinearMap.ext fun u =>
        (congrArg (u ≫ ·) (actWord_id N o b i)).trans (Category.comp_id u))
  refine ⟨L, hL, fun X₁ a X₂ => ?_, fun X₁ a X₂ => ?_⟩
  · obtain ⟨inc, prj, h, h', h''⟩ := exists_inc_prj_actWord k N₂ o₂ b₂.2 X₂
    refine LinearMap.ext fun x => ?_
    have hx := LinearMap.congr_fun h' (L X₁ a X₂ x)
    simp only [LinearMap.sum_apply, LinearMap.id_apply] at hx
    refine hx.symm.trans ?_
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Eq.trans ?_ (LinearMap.congr_fun (h'' l).1 (L X₁ a (fun e => (l e).out) x))
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    have key := labelHom_retract hW k (hG₁ X₁ a X₂) (hG₂ X₁ a X₂) (hG₁ X₁ a fun e => (l e).out)
      (hG₂ X₁ a fun e => (l e).out) hXY (f₁ := fun e => 𝟙 (X₁ e)) (g₁ := fun e => 𝟙 (X₁ e))
      (fun e => Category.comp_id _) fun e => h e (l e) (α e)
    simp only [Category.comp_id, hid] at key
    exact (LinearMap.congr_fun key x).symm
  · obtain ⟨inc, prj, h, h', h''⟩ := exists_inc_prj_actWord k N₁ o₁ b₁.2 X₁
    refine LinearMap.ext fun x => ?_
    have hx := congrArg (L X₁ a X₂) (LinearMap.congr_fun h' x)
    simp only [LinearMap.sum_apply, LinearMap.id_apply, map_sum] at hx
    refine hx.symm.trans ?_
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Eq.trans ?_ ((congrArg (L (fun e => (l e).out) a X₂) (LinearMap.congr_fun (h'' l).2
      x)).trans (map_smul (L (fun e => (l e).out) a X₂) _ (project k N₁ o₁ b₁.1 X₁ _ x)))
    rw [LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have key := labelHom_retract hW k (hG₁ X₁ a X₂) (hG₂ X₁ a X₂) (hG₁ (fun e => (l e).out) a X₂)
      (hG₂ (fun e => (l e).out) a X₂) hXY (fun e => h e (l e) (α e)) (f₂ := fun e => 𝟙 (X₂ e))
      (g₂ := fun e => 𝟙 (X₂ e)) (fun e => Category.comp_id _)
    simp only [Category.comp_id, hid] at key
    exact (LinearMap.congr_fun key x).symm

end TuraevViro.CombinatorialCobordism
