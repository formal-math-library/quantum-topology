/-
The vectors and coordinates of the states of a disjoint union of surfaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Closure

/-!
# States on a disjoint union of triangulated surfaces

The vector of a state on a disjoint union is the product of the vectors of its restrictions, and
its coordinate the product of their coordinates, up to the identification of the discs.

## Main definitions

* `ShortProofs.TuraevViro.IsDisjointUnion.discsUnion`: vectors on the discs of the two parts.

## Main results

* `ShortProofs.TuraevViro.IsDisjointUnion.stateInsert_union`: the vector of a state.
* `ShortProofs.TuraevViro.IsDisjointUnion.stateExtract_union`: the coordinate of a state.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViro

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex StringNet
open _root_.TuraevViro
open StateSum (inverseOrZero)
open scoped TensorProduct

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n n₁ n₂ : ℕ} {ι ι₁ ι₂ : Type}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {S : DiscClosure K P v} {S₁ : DiscClosure K₁ P₁ v₁} {S₂ : DiscClosure K₂ P₂ v₂}
  {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι} {j₂ : ι₂ → ι}

namespace IsPart

variable (h : IsPart S S₁ i₁ j₁) (l : K.OrdEdge → SimpleClass C)

omit [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C] in
/-- A triangle of a part has the word of its image. -/
theorem boundaryWord_triangle (t : K₁.OrdTriangle) :
    boundaryWord S₁.toMap S₁.orientation S₁.base.1 (fun e => ((l ∘ h.mapEdge) e).out) (Sum.inl t) =
      boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out)
        (Sum.inl (h.mapTriangle t)) :=
  h.embedding.boundaryWord_eq (X := fun e => (l e).out) (fun _ => rfl) (Sum.inl t)

open Classical in
/-- The vector of a state of a triangle of a part is that of its image. -/
theorem triangleStateVector_map (t : K₁.OrdTriangle) (a : DiscClosure.State k (l ∘ h.mapEdge) t) :
    S₁.triangleStateVector k (l ∘ h.mapEdge) t a ≫ eqToHom (h.boundaryWord_triangle l t) =
      S.triangleStateVector k l (h.mapTriangle t) a := by
  unfold DiscClosure.triangleStateVector
  by_cases ht : ![t.1.1, t.1.2.1, t.1.2.2] ∈ P₁
  · refine (congrArg (· ≫ _) (dif_pos ht)).trans
      (Eq.trans ?_ (dif_pos ((h.orientation t).2 ht)).symm)
    rw [Category.assoc, eqToHom_trans]
    rfl
  · refine (congrArg (· ≫ _) (dif_neg ht)).trans
      (Eq.trans ?_ (dif_neg fun ht' => ht ((h.orientation t).1 ht')).symm)
    rw [Category.assoc, eqToHom_trans]
    rfl

open Classical in
/-- The coordinates of a vector of a triangle of a part are those of its image. -/
theorem triangleCoordinates_map (t : K₁.OrdTriangle)
    (x : 𝟙_ C ⟶ boundaryWord S₁.toMap S₁.orientation S₁.base.1
      (fun e => ((l ∘ h.mapEdge) e).out) (Sum.inl t)) :
    S.triangleCoordinates k l (h.mapTriangle t) (x ≫ eqToHom (h.boundaryWord_triangle l t)) =
      S₁.triangleCoordinates k (l ∘ h.mapEdge) t x := by
  obtain ⟨c, rfl⟩ := (S₁.bijective_linearCombination_triangleStateVector k (l ∘ h.mapEdge) t).2 x
  have hc : Fintype.linearCombination k (S₁.triangleStateVector k (l ∘ h.mapEdge) t) c ≫
      eqToHom (h.boundaryWord_triangle l t) =
        Fintype.linearCombination k (S.triangleStateVector k l (h.mapTriangle t)) c := by
    simp only [Fintype.linearCombination_apply, Preadditive.sum_comp, Linear.smul_comp,
      h.triangleStateVector_map k l t]
    exact (Fintype.linearCombination_apply k _ c).symm
  rw [hc]
  simp only [DiscClosure.triangleCoordinates, inverseOrZero,
    dif_pos (S.bijective_linearCombination_triangleStateVector k l (h.mapTriangle t)),
    dif_pos (S₁.bijective_linearCombination_triangleStateVector k (l ∘ h.mapEdge) t)]
  exact ((LinearEquiv.ofBijective _ (S.bijective_linearCombination_triangleStateVector k l
    (h.mapTriangle t))).symm_apply_apply c).trans
      ((LinearEquiv.ofBijective _ (S₁.bijective_linearCombination_triangleStateVector k
        (l ∘ h.mapEdge) t)).symm_apply_apply c).symm

variable {l} (Y : ι → Center C) {l₁ : K₁.OrdEdge → SimpleClass C}
  (h₁ : ∀ e, l₁ e = l (h.mapEdge e))

include h h₁ in
omit [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C] in
/-- A disc of a part has the word of its image, colour included. -/
theorem discSides_eq (a : ι₁) : S₁.discSides (Y ∘ j₁) l₁ a = S.discSides Y l (j₁ a) :=
  h.embedding.discWord_eq (X := fun e => (l e).out) (Y := S.colours Y)
    (fun e => congrArg (fun i : SimpleClass C => i.out) (h₁ e)) (h.colours_eq Y) (Sum.inr a)

end IsPart

namespace DiscClosureStates

variable (S) (Y : ι → Center C) (l : K.OrdEdge → SimpleClass C)
  (σ : ∀ t : K.OrdTriangle, DiscClosure.State k l t)

open Classical in
/-- The coordinate of a state of a pure vector. -/
theorem labelledExtract_tprod [Fintype K.OrdTriangle]
    (x : ∀ f, 𝟙_ C ⟶ discWord (S.colours Y f)
      (boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) f)) :
    S.labelledExtract k Y l σ (PiTensorProduct.tprod k x) =
      (∏ t, S.triangleCoordinates k l t (x (Sum.inl t)) (σ t)) •
        PiTensorProduct.tprod k fun a => x (Sum.inr a) := by
  obtain rfl : (‹Fintype K.OrdTriangle›) = @Fintype.ofFinite _ Subtype.finite :=
    Subsingleton.elim _ _
  let _ : Fintype K.OrdTriangle := @Fintype.ofFinite _ Subtype.finite
  let c : (⨂[k] t : K.OrdTriangle, (𝟙_ C ⟶ boundaryWord S.toMap S.orientation S.base.1
      (fun e => (l e).out) (Sum.inl t))) →ₗ[k] k :=
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k K.OrdTriangle k).compLinearMap
      fun t => LinearMap.proj (σ t) ∘ₗ S.triangleCoordinates k l t)
  refine (congrArg (fun z => TensorProduct.lid k _ (TensorProduct.map c LinearMap.id z))
    (PiTensorProduct.tmulEquivDep_symm_apply k (fun f : K.OrdTriangle ⊕ ι =>
      (𝟙_ C ⟶ discWord (S.colours Y f)
        (boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) f))) x)).trans ?_
  show c (PiTensorProduct.tprod k fun t => x (Sum.inl t)) •
    (PiTensorProduct.tprod k fun a => x (Sum.inr a) : S.discsSpace k Y l) = _
  exact congrArg (fun a : k => a • (PiTensorProduct.tprod k fun a => x (Sum.inr a) :
    S.discsSpace k Y l)) (PiTensorProduct.lift.tprod _)

open Classical in
/-- The vector of a state and pure vectors of the discs. -/
theorem labelledInsert_tprod (y : ∀ a, 𝟙_ C ⟶ S.discSides Y l a)
    (x : ∀ f, 𝟙_ C ⟶ discWord (S.colours Y f)
      (boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) f))
    (hx : ∀ t, x (Sum.inl t) = S.triangleStateVector k l t (σ t))
    (hy : ∀ a, x (Sum.inr a) = y a) :
    S.labelledInsert k Y l σ (PiTensorProduct.tprod k y) = PiTensorProduct.tprod k x := by
  refine (PiTensorProduct.tmulEquivDep_apply k _ _ _).trans (congrArg _ (funext fun f => ?_))
  rcases f with t | a
  exacts [(hx t).symm, (hy a).symm]

open Classical in
/-- The coordinate of a state on the summand of its labelling. -/
theorem stateExtract_incl (x : S.labelledSpace k Y l) :
    S.stateExtract k Y l σ (S.include_ k Y l x) = S.labelledExtract k Y l σ x :=
  congrArg (S.labelledExtract k Y l σ) (DirectSum.component.lof_self k
    (M := fun l : K.OrdEdge → SimpleClass C => S.labelledSpace k Y l) l x)

open Classical in
/-- The coordinate of a state on the summand of another labelling is zero. -/
theorem stateExtract_incl_of_ne {m : K.OrdEdge → SimpleClass C} (hm : m ≠ l)
    (x : S.labelledSpace k Y m) : S.stateExtract k Y l σ (S.include_ k Y m x) = 0 :=
  (congrArg (S.labelledExtract k Y l σ)
    ((DirectSum.component.of (R := k) (M := fun l : K.OrdEdge → SimpleClass C =>
      S.labelledSpace k Y l) l m x).trans (dif_neg hm))).trans (map_zero _)

end DiscClosureStates

namespace IsDisjointUnion

variable (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂) (Y : ι → Center C)
  {l : K.OrdEdge → SimpleClass C} {l₁ : K₁.OrdEdge → SimpleClass C}
  {l₂ : K₂.OrdEdge → SimpleClass C} (h₁ : ∀ e, l₁ e = l (h.left.mapEdge e))
  (h₂ : ∀ e, l₂ e = l (h.right.mapEdge e))

/-- Vectors on the discs of the two parts as a vector on the discs of the union. -/
def discsUnion :
    S₁.discsSpace k (Y ∘ j₁) l₁ ⊗[k] S₂.discsSpace k (Y ∘ j₂) l₂ →ₗ[k] S.discsSpace k Y l :=
  tensorUnion h.discs
    (fun a => Linear.rightComp k (𝟙_ C) (eqToHom (h.left.discSides_eq Y h₁ a)))
    (fun a => Linear.rightComp k (𝟙_ C) (eqToHom (h.right.discSides_eq Y h₂ a)))

variable {σ : ∀ t : K.OrdTriangle, DiscClosure.State k l t}
  {σ₁ : ∀ t : K₁.OrdTriangle, DiscClosure.State k l₁ t}
  {σ₂ : ∀ t : K₂.OrdTriangle, DiscClosure.State k l₂ t}
  (hσ₁ : ∀ t, (σ₁ t).val = (σ (h.left.mapTriangle t)).val)
  (hσ₂ : ∀ t, (σ₂ t).val = (σ (h.right.mapTriangle t)).val)

include hσ₁ hσ₂ in
/-- **The vector of a state of a union is the product of those of its restrictions.** -/
theorem stateInsert_union (y₁ : S₁.discsSpace k (Y ∘ j₁) l₁) (y₂ : S₂.discsSpace k (Y ∘ j₂) l₂) :
    h.spaceUnion k Y
        (S₁.stateInsert k (Y ∘ j₁) l₁ σ₁ y₁ ⊗ₜ S₂.stateInsert k (Y ∘ j₂) l₂ σ₂ y₂) =
      S.stateInsert k Y l σ (h.discsUnion k Y h₁ h₂ (y₁ ⊗ₜ y₂)) := by
  classical
  obtain rfl : l₁ = l ∘ h.left.mapEdge := funext h₁
  obtain rfl : l₂ = l ∘ h.right.mapEdge := funext h₂
  obtain rfl : σ₁ = fun t => σ (h.left.mapTriangle t) := funext fun t => Fin.ext (hσ₁ t)
  obtain rfl : σ₂ = fun t => σ (h.right.mapTriangle t) := funext fun t => Fin.ext (hσ₂ t)
  refine (CellEmbedding.spaceUnion_incl h.isUnion_embedding k _ _ (l := l) h₁ h₂ _ _).trans
    (congrArg (S.include_ k Y l) ?_)
  let U := CellEmbedding.labelledUnion h.isUnion_embedding k (X := fun e => (l e).out)
    (Y := S.colours Y) (fun e => congrArg (fun i : SimpleClass C => i.out) (h₁ e))
    (fun e => congrArg (fun i : SimpleClass C => i.out) (h₂ e)) (h.left.colours_eq Y)
    (h.right.colours_eq Y)
  refine LinearMap.congr_fun (tprod_hom_ext (φ := U ∘ₗ TensorProduct.map
      (S₁.labelledInsert k (Y ∘ j₁) (l ∘ h.left.mapEdge) fun t => σ (h.left.mapTriangle t))
      (S₂.labelledInsert k (Y ∘ j₂) (l ∘ h.right.mapEdge) fun t => σ (h.right.mapTriangle t)))
    (ψ := S.labelledInsert k Y l σ ∘ₗ h.discsUnion k Y h₁ h₂) fun y₁ y₂ => ?_) (y₁ ⊗ₜ y₂)
  obtain ⟨y, hy₁, hy₂⟩ := exists_eq_of_bijective_elim h.discs
    (N := fun a => 𝟙_ C ⟶ S.discSides Y l a)
    (fun a => y₁ a ≫ eqToHom (h.left.discSides_eq Y h₁ a))
    (fun a => y₂ a ≫ eqToHom (h.right.discSides_eq Y h₂ a))
  refine (congrArg U ((TensorProduct.map_tmul _ _ _ _).trans (congrArg₂ (· ⊗ₜ[k] ·)
      (DiscClosureStates.labelledInsert_tprod k S₁ (Y ∘ j₁) (l ∘ h.left.mapEdge) _ y₁
        (fun f => Sum.rec (fun t => S₁.triangleStateVector k _ t (σ (h.left.mapTriangle t))) y₁ f)
        (fun _ => rfl) (fun _ => rfl))
      (DiscClosureStates.labelledInsert_tprod k S₂ (Y ∘ j₂) (l ∘ h.right.mapEdge) _ y₂
        (fun f => Sum.rec (fun t => S₂.triangleStateVector k _ t (σ (h.right.mapTriangle t))) y₂ f)
        (fun _ => rfl) (fun _ => rfl))))).trans ?_
  refine Eq.trans ?_ ((congrArg (S.labelledInsert k Y l σ)
    (tensorUnion_tprod h.discs _ _ y₁ y₂ y hy₁ hy₂)).trans
      (DiscClosureStates.labelledInsert_tprod k S Y l σ y
        (fun f => Sum.rec (fun t => S.triangleStateVector k l t (σ t)) y f)
        (fun _ => rfl) (fun _ => rfl))).symm
  refine tensorUnion_tprod h.isUnion_embedding.face _ _ _ _ _ (fun f => ?_) fun f => ?_
  · rcases f with t | a
    exacts [(h.left.triangleStateVector_map k l t _).symm, hy₁ a]
  · rcases f with t | a
    exacts [(h.right.triangleStateVector_map k l t _).symm, hy₂ a]

include hσ₁ hσ₂ in
/-- **The coordinate of a state of a union is the product of those of its restrictions.** -/
theorem stateExtract_union :
    S.stateExtract k Y l σ ∘ₗ h.spaceUnion k Y =
      h.discsUnion k Y h₁ h₂ ∘ₗ TensorProduct.map (S₁.stateExtract k (Y ∘ j₁) l₁ σ₁)
        (S₂.stateExtract k (Y ∘ j₂) l₂ σ₂) := by
  classical
  obtain rfl : l₁ = l ∘ h.left.mapEdge := funext h₁
  obtain rfl : l₂ = l ∘ h.right.mapEdge := funext h₂
  obtain rfl : σ₁ = fun t => σ (h.left.mapTriangle t) := funext fun t => Fin.ext (hσ₁ t)
  obtain rfl : σ₂ = fun t => σ (h.right.mapTriangle t) := funext fun t => Fin.ext (hσ₂ t)
  refine CellEmbedding.spaceUnion_hom_ext k fun m₁ x₁ m₂ x₂ => ?_
  obtain ⟨m, hm₁, hm₂⟩ : ∃ m : K.OrdEdge → SimpleClass C,
      (∀ e, m₁ e = m (h.left.mapEdge e)) ∧ ∀ e, m₂ e = m (h.right.mapEdge e) :=
    ⟨(CellEmbedding.splitEdges h.isUnion_embedding (SimpleClass C)).symm (m₁, m₂),
      fun e => (CellEmbedding.splitEdges_symm_fst h.isUnion_embedding (m₁, m₂) e).symm,
      fun e => (CellEmbedding.splitEdges_symm_snd h.isUnion_embedding (m₁, m₂) e).symm⟩
  have hU := CellEmbedding.spaceUnion_incl h.isUnion_embedding k (h.left.colours_eq Y)
    (h.right.colours_eq Y) (l := m) hm₁ hm₂ x₁ x₂
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul]
  refine (congrArg (S.stateExtract k Y l σ) hU).trans ?_
  by_cases hm : m₁ = l ∘ h.left.mapEdge ∧ m₂ = l ∘ h.right.mapEdge
  · obtain ⟨rfl, rfl⟩ := hm
    obtain rfl : l = m := funext fun e => by
      obtain ⟨e | e, rfl⟩ := h.bijective_edge.2 e
      exacts [hm₁ e, hm₂ e]
    refine (DiscClosureStates.stateExtract_incl k S Y l σ _).trans
      (Eq.trans ?_ (congrArg (h.discsUnion k Y h₁ h₂) (congrArg₂ (· ⊗ₜ[k] ·)
        (DiscClosureStates.stateExtract_incl k S₁ (Y ∘ j₁) _ _ x₁)
        (DiscClosureStates.stateExtract_incl k S₂ (Y ∘ j₂) _ _ x₂))).symm)
    let _ : Fintype K.OrdTriangle := @Fintype.ofFinite _ Subtype.finite
    let _ : Fintype K₁.OrdTriangle := @Fintype.ofFinite _ Subtype.finite
    let _ : Fintype K₂.OrdTriangle := @Fintype.ofFinite _ Subtype.finite
    let U := CellEmbedding.labelledUnion h.isUnion_embedding k (X := fun e => (l e).out)
      (Y := S.colours Y) (fun e => congrArg (fun i : SimpleClass C => i.out) (hm₁ e))
      (fun e => congrArg (fun i : SimpleClass C => i.out) (hm₂ e)) (h.left.colours_eq Y)
      (h.right.colours_eq Y)
    refine LinearMap.congr_fun (tprod_hom_ext (φ := S.labelledExtract k Y l σ ∘ₗ U)
      (ψ := h.discsUnion k Y h₁ h₂ ∘ₗ TensorProduct.map
        (S₁.labelledExtract k (Y ∘ j₁) (l ∘ h.left.mapEdge) fun t => σ (h.left.mapTriangle t))
        (S₂.labelledExtract k (Y ∘ j₂) (l ∘ h.right.mapEdge) fun t => σ (h.right.mapTriangle t)))
      fun x₁ x₂ => ?_) (x₁ ⊗ₜ x₂)
    obtain ⟨x, hx₁, hx₂⟩ := exists_eq_of_bijective_elim h.isUnion_embedding.face
      (N := fun f => 𝟙_ C ⟶ discWord (S.colours Y f)
        (boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) f))
      (fun f => h.left.embedding.factorMap (X := fun e => (l e).out) (Y := S.colours Y)
        (fun _ => rfl) (h.left.colours_eq Y) k f (x₁ f))
      (fun f => h.right.embedding.factorMap (X := fun e => (l e).out) (Y := S.colours Y)
        (fun _ => rfl) (h.right.colours_eq Y) k f (x₂ f))
    refine ((congrArg (S.labelledExtract k Y l σ) (tensorUnion_tprod
      h.isUnion_embedding.face _ _ x₁ x₂ x hx₁ hx₂)).trans
        (DiscClosureStates.labelledExtract_tprod k S Y l σ x)).trans (Eq.trans ?_
      (congrArg (h.discsUnion k Y h₁ h₂) ((TensorProduct.map_tmul _ _ _ _).trans
        (congrArg₂ (· ⊗ₜ[k] ·) (DiscClosureStates.labelledExtract_tprod k S₁ _ _ _ x₁)
          (DiscClosureStates.labelledExtract_tprod k S₂ _ _ _ x₂)))).symm)
    rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul, map_smul, smul_smul]
    refine congrArg₂ (fun (c : k) (z : S.discsSpace k Y l) => c • z) ?_
      (tensorUnion_tprod h.discs _ _ _ _ (fun a => x (Sum.inr a))
        (fun a => hx₁ (Sum.inr a)) (fun a => hx₂ (Sum.inr a))).symm
    rw [← (Equiv.ofBijective _ h.bijective_triangle).prod_comp, Fintype.prod_sum_type,
      mul_comm]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun t _ => ?_)
      (Finset.prod_congr rfl fun t _ => ?_)
    · exact congrFun ((congrArg (S.triangleCoordinates k l _) (hx₂ (Sum.inl t))).trans
        (h.right.triangleCoordinates_map k l t _)) _
    · exact congrFun ((congrArg (S.triangleCoordinates k l _) (hx₁ (Sum.inl t))).trans
        (h.left.triangleCoordinates_map k l t _)) _
  · have hne : l ≠ m := by
      rintro rfl
      exact hm ⟨funext hm₁, funext hm₂⟩
    refine (DiscClosureStates.stateExtract_incl_of_ne k S Y l σ (Ne.symm hne) _).trans ?_
    symm
    by_cases hl : m₁ = l ∘ h.left.mapEdge
    · have hr : m₂ ≠ l ∘ h.right.mapEdge := fun e => hm ⟨hl, e⟩
      refine (congrArg (h.discsUnion k Y h₁ h₂) (congrArg₂ (· ⊗ₜ[k] ·) rfl
        (DiscClosureStates.stateExtract_incl_of_ne k S₂ (Y ∘ j₂) _ _ hr x₂))).trans ?_
      simp
    · refine (congrArg (h.discsUnion k Y h₁ h₂) (congrArg₂ (· ⊗ₜ[k] ·)
        (DiscClosureStates.stateExtract_incl_of_ne k S₁ (Y ∘ j₁) _ _ hl x₁) rfl)).trans ?_
      simp

end IsDisjointUnion

end ShortProofs.TuraevViro
