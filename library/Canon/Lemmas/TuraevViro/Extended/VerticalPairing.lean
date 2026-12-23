/-
The two sides of a vertical 2-cell of the cylinder over an extended surface.
-/
import Canon.Lemmas.StringNet.Project
import Canon.Lemmas.StringNet.ThetaRotation
import Canon.Lemmas.StringNet.VertexLoops
import Canon.Lemmas.TuraevViro.Extended.VerticalPicture

/-!
# The pairing of the two sides of a vertical 2-cell

The spaces of vectors on the two sides of a vertical 2-cell of the cylinder over an extended surface
are paired by the value of a graph with two vertices on the sphere.  Up to the loops around the ends
of the edge, the vectors are the morphisms between the colours of the edge at the bottom and at the
top, in the two directions, and this pairing is the trace pairing.

## Main definitions and results

* `TuraevViro.Cylinder.verticalPairing`: the pairing of the two sides.
* `TuraevViro.Cylinder.exists_isDualPair_of_verticalPairing`: dual bases on the vertical 2-cells are
  dual bases for the trace pairings.
* `TuraevViro.Cylinder.exists_dualBases_verticalGraph`: there are such dual bases.
-/

universe w v u t

namespace TuraevViro.Cylinder

open CategoryTheory MonoidalCategory PivotalCategoryB StringDiagram Autonomous
open TensorNetwork StateSum StringNet

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

private theorem joined_linear {x x' s s' z z' t t' : C} (e : x ⊗ x' ⟶ 𝟙_ C) (e' : t' ⊗ t ⟶ 𝟙_ C)
    (f : z ⊗ z' ⟶ 𝟙_ C) (f' : s ⊗ s' ⟶ 𝟙_ C) {φ : (𝟙_ C ⟶ x' ⊗ s ⊗ z ⊗ t') →
      (𝟙_ C ⟶ x ⊗ t ⊗ z' ⊗ s') → (𝟙_ C ⟶ 𝟙_ C)}
    (hφ : ∀ v w, φ v w = w ⊗≫ x ◁ v ▷ (t ⊗ z' ⊗ s') ⊗≫ e ▷ (s ⊗ z ⊗ t' ⊗ t ⊗ z' ⊗ s') ⊗≫
      (s ⊗ z) ◁ e' ▷ (z' ⊗ s') ⊗≫ s ◁ f ▷ s' ⊗≫ f') (c : k) (v v' : 𝟙_ C ⟶ x' ⊗ s ⊗ z ⊗ t')
    (w w' : 𝟙_ C ⟶ x ⊗ t ⊗ z' ⊗ s') :
    φ (v + v') w = φ v w + φ v' w ∧ φ (c • v) w = c • φ v w ∧
      φ v (w + w') = φ v w + φ v w' ∧ φ v (c • w) = c • φ v w := by
  simp [hφ, monoidalComp]

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The value of the graph that joins the vectors of the two sides of a vertical 2-cell is linear in
both. -/
theorem denote_pairAux_linear (b : Bool) (x s x' t : C) {l : List (End C)}
    (hl : l = [(.inl x, b), (.inl t, true), (.inl x', !b), (.inl s, false)]) (c : k)
    (v v' : VertexSpace (C := C) [(.inl x, !b), (.inl s, true), (.inl x', b), (.inl t, false)])
    (w w' : VertexSpace l) :
    (denote (crossingCoupons C)).map (pairAux b x s x' t hl (v + v') w) =
        (denote (crossingCoupons C)).map (pairAux b x s x' t hl v w) +
          (denote (crossingCoupons C)).map (pairAux b x s x' t hl v' w) ∧
      (denote (crossingCoupons C)).map (pairAux b x s x' t hl (c • v) w) =
        c • (denote (crossingCoupons C)).map (pairAux b x s x' t hl v w) ∧
      (denote (crossingCoupons C)).map (pairAux b x s x' t hl v (w + w')) =
        (denote (crossingCoupons C)).map (pairAux b x s x' t hl v w) +
          (denote (crossingCoupons C)).map (pairAux b x s x' t hl v w') ∧
      (denote (crossingCoupons C)).map (pairAux b x s x' t hl v (c • w)) =
        c • (denote (crossingCoupons C)).map (pairAux b x s x' t hl v w) := by
  subst hl
  exact joined_linear k _ _ _ _ (fun v w => denote_map_verticals (crossingCoupons C) (.inl s)
    (.inl x) (.inl x') (.inl t) b rfl rfl v w) c v v' w w'

variable {X S Z T : C}

/-- The strand between two loops, as a linear equivalence. -/
noncomputable def strandUpEquiv : (𝟙_ C ⟶ (Xᘁ : C) ⊗ (S ⊗ (Z ⊗ (Tᘁ : C)))) ≃ₗ[k]
    (((Sᘁ : C) ⊗ X) ⊗ T ⟶ Z) :=
  LinearEquiv.ofBijective
    { toFun := strandUp
      map_add' := fun v v' => by
        simp [strandUp, across, monoidalComp]
      map_smul' := fun c v => by
        simp [strandUp, across, monoidalComp] } bijective_strandUp

/-- The strand back between two loops, as a linear equivalence. -/
noncomputable def strandDownEquiv : (𝟙_ C ⟶ X ⊗ (T ⊗ ((Zᘁ : C) ⊗ (Sᘁ : C)))) ≃ₗ[k]
    (Z ⟶ ((Sᘁ : C) ⊗ X) ⊗ T) :=
  LinearEquiv.ofBijective
    { toFun := strandDown
      map_add' := fun v v' => by
        simp [strandDown, acrossBack, monoidalComp]
      map_smul' := fun c v => by
        simp [strandDown, acrossBack, monoidalComp] } bijective_strandDown

end Linear

section Dual

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [TensorCat.IsSphericalFusion k C]

/-- The pairing of the vectors of the two sides of a vertical 2-cell, for either direction of the
strand. -/
noncomputable def pairForm (b : Bool) (x s x' t : C) {l : List (End C)}
    (hl : l = [(.inl x, b), (.inl t, true), (.inl x', !b), (.inl s, false)]) :
    VertexSpace (C := C) [(.inl x, !b), (.inl s, true), (.inl x', b), (.inl t, false)] →ₗ[k]
      VertexSpace l →ₗ[k] k :=
  have h := denote_pairAux_linear k b x s x' t hl
  have hk : Function.Bijective (algebraMap k (CategoryTheory.End (𝟙_ C))) :=
    TensorCat.IsFusion.unit_end
  LinearMap.mk₂ k
    (fun v w => TensorCat.endScalar k
      ((denote (crossingCoupons C)).map (pairAux b x s x' t hl v w)))
    (fun v v' w => (congrArg (TensorCat.endScalar k) (h 0 v v' w w).1).trans
      (TensorCat.endScalar_add hk _ _))
    (fun c v w => (congrArg (TensorCat.endScalar k) (h c v v w w).2.1).trans
      (TensorCat.endScalar_smul hk _ _))
    (fun v w w' => (congrArg (TensorCat.endScalar k) (h 0 v v w w').2.2.1).trans
      (TensorCat.endScalar_add hk _ _))
    fun c v w => (congrArg (TensorCat.endScalar k) (h c v v w w).2.2.2).trans
      (TensorCat.endScalar_smul hk _ _)

/-- The value of the graph that joins the vectors of the two sides is the trace of the strand up and
back. -/
theorem endScalar_pairAux_true {X S Z T : C} (v : 𝟙_ C ⟶ (Xᘁ : C) ⊗ (S ⊗ (Z ⊗ (Tᘁ : C))))
    (w : 𝟙_ C ⟶ X ⊗ (T ⊗ ((Zᘁ : C) ⊗ (Sᘁ : C)))) :
    TensorCat.endScalar k ((denote (crossingCoupons C)).map (pairAux true X S Z T rfl v w)) =
      scalarTraceForm k _ (strandUp v ≫ strandDown w) := by
  rw [denote_map_pairAux_true, ← rightTrace_strandDown_comp_strandUp, scalarTraceForm_comp_comm,
    scalarTraceForm_apply k TensorCat.IsFusion.unit_end, scalarTrace,
    IsSpherical.leftTrace_eq_rightTrace]
  rfl

private theorem exists_strandEquiv_aux {b b₁ : Bool} {x x₁ s s₁ x' x₁' t t₁ L L₁ : C}
    (hb : b = true) (hb₁ : b₁ = false) (hx : x₁ = x) (hs : s₁ = t) (hx' : x₁' = x') (ht : t₁ = s)
    (hL : L = ((sᘁ : C) ⊗ x) ⊗ t) (hL₁ : L₁ = L)
    (hl : [(.inl x₁, !b₁), (.inl s₁, true), (.inl x₁', b₁), (.inl t₁, false)] =
      ([(.inl x, b), (.inl t, true), (.inl x', !b), (.inl s, false)] : List (End C)))
    {c : ((sᘁ : C) ⊗ signed b x) ⊗ t ⟶ signed b L} (hc : ∃ p, c = eqToHom p)
    {c₁ : ((s₁ᘁ : C) ⊗ signed b₁ x₁) ⊗ t₁ ⟶ signed b₁ L₁}
    (hc₁ : ∃ p q, c₁ = eqToHom p ≫ negConv s₁ x₁ t₁ ≫ eqToHom q) :
    ∃ (f : VertexSpace [(.inl x, !b), (.inl s, true), (.inl x', b), (.inl t, false)] ≃ₗ[k]
          (L ⟶ x'))
      (g : VertexSpace [(.inl x₁, !b₁), (.inl s₁, true), (.inl x₁', b₁), (.inl t₁, false)] ≃ₗ[k]
          (x' ⟶ L)),
      (∀ v w, TensorCat.endScalar k ((denote (crossingCoupons C)).map (pairAux b x s x' t hl v w)) =
        tracePairing (scalarTraceForm k) L x' (f v) (g w)) ∧
      (∀ v (β' : x' ⟶ L), strandAux b x s x' t v = c ≫ signedMap b (f v) β') ∧
      ∀ w (β : L₁ ⟶ x₁') (β' : x₁' ⟶ L₁), HEq β' (g w) →
        strandAux b₁ x₁ s₁ x₁' t₁ w = c₁ ≫ signedMap b₁ β β' := by
  subst hb hb₁ hx hs hx' ht hL₁ hL
  obtain ⟨p, rfl⟩ := hc
  obtain ⟨p', q', rfl⟩ := hc₁
  refine ⟨strandUpEquiv k, strandDownEquiv k, fun v w => endScalar_pairAux_true k v w,
    fun v β' => ?_, fun w β β' h => ?_⟩
  · exact (strandAux_true v).trans (Category.id_comp _).symm
  · obtain rfl := eq_of_heq h
    refine (strandAux_false w).trans ((strandFlip_eq w).trans ?_)
    exact ((congrArg (· ≫ _) ((Category.id_comp _).trans (Category.comp_id _))).symm)

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
  (o : StringNet.Orientation M) (X : E → C) (a : V → C) (X' : E → C)

/-- The pairing of the vectors of the two sides of a vertical 2-cell. -/
noncomputable def verticalPairing (d : D) :
    VertexSpace (verticalEnds M o X a X' d) →ₗ[k]
      VertexSpace (verticalEnds M o X a X' (M.flip d)) →ₗ[k] k :=
  pairForm k (o.1 d) (X (M.edge d)) (a (M.vert d)) (X' (M.edge d))
    (a (M.vert ((M.rot⁻¹ * M.flip) d))) (verticalEnds_flip M o X a X' d)

theorem verticalPairing_apply (d : D) (v : VertexSpace (verticalEnds M o X a X' d))
    (w : VertexSpace (verticalEnds M o X a X' (M.flip d))) :
    verticalPairing k M o X a X' d v w =
      reshetikhinTuraevWithArcs k (verticalGraph M o X a X' d v w) :=
  rfl

/-- The vectors on the two sides of a vertical 2-cell are the morphisms between the colour of the
edge at the bottom, with the loops around its ends, and its colour at the top, in the two
directions, and their pairing is the trace pairing. -/
theorem exists_strandEquiv {d : D} (hd : o.1 d = true) :
    ∃ (f : VertexSpace (verticalEnds M o X a X' d) ≃ₗ[k]
          (loopColour o a X (M.edge d) ⟶ X' (M.edge d)))
      (g : VertexSpace (verticalEnds M o X a X' (M.flip d)) ≃ₗ[k]
          (X' (M.edge d) ⟶ loopColour o a X (M.edge d))),
      (∀ v w, verticalPairing k M o X a X' d v w =
        tracePairing (scalarTraceForm k) (loopColour o a X (M.edge d)) (X' (M.edge d)) (f v)
          (g w)) ∧
      (∀ v β', strandMap M o X a X' d v = loopConv o a X d ≫ signedMap (o.1 d) (f v) β') ∧
      ∀ w β β', HEq β' (g w) → strandMap M o X a X' (M.flip d) w =
        loopConv o a X (M.flip d) ≫ signedMap (o.1 (M.flip d)) β β' := by
  have hd' : o.1 (M.flip d) = false := by rw [o.2, hd]; rfl
  exact exists_strandEquiv_aux k hd hd' (congrArg X (M.edge_flip_eq d))
    (congrArg a (vert_flip_eq_vert_next M d)) (congrArg X' (M.edge_flip_eq d))
    (congrArg a (vert_next_flip M d)) (by rw [loopColour, posDart_edge_of_pos M o hd])
    (congrArg (loopColour o a X) (M.edge_flip_eq d)) (verticalEnds_flip M o X a X' d)
    (exists_loopConv_eq_of_pos a X hd) (exists_loopConv_eq_of_neg a X hd')

/-- Dual bases on the vertical 2-cells are dual bases for the trace pairings of the
strands between loops. -/
theorem exists_isDualPair_of_verticalPairing {ι : E → Type*} [∀ e, Fintype (ι e)]
    (v : ∀ e, ι e → ∀ d, VertexSpace (verticalEnds M o X a X' d))
    (hv : ∀ d, o.1 d = true → IsDualPair (verticalPairing k M o X a X' d)
      (fun i => v (M.edge d) i d) fun i => v (M.edge d) i (M.flip d)) :
    ∃ (b : ∀ e, ι e → (loopColour o a X e ⟶ X' e)) (b' : ∀ e, ι e → (X' e ⟶ loopColour o a X e)),
      (∀ e, IsDualPair (tracePairing (scalarTraceForm k) (loopColour o a X e) (X' e))
        (b e) (b' e)) ∧
      ∀ (d : D) (i : ι (M.edge d)), strandMap M o X a X' d (v (M.edge d) i d) =
        loopConv o a X d ≫ signedMap (o.1 d) (b (M.edge d) i) (b' (M.edge d) i) := by
  have key : ∀ e, ∃ (b : ι e → (loopColour o a X e ⟶ X' e))
      (b' : ι e → (X' e ⟶ loopColour o a X e)),
      IsDualPair (tracePairing (scalarTraceForm k) (loopColour o a X e) (X' e)) b b' ∧
      ∀ (d : D) (_ : M.edge d = e) (i : ι e) (β : loopColour o a X (M.edge d) ⟶ X' (M.edge d))
        (β' : X' (M.edge d) ⟶ loopColour o a X (M.edge d)), HEq β (b i) → HEq β' (b' i) →
          strandMap M o X a X' d (v e i d) = loopConv o a X d ≫ signedMap (o.1 d) β β' := by
    intro e
    obtain ⟨d, rfl, hd⟩ := exists_edge_eq_and_sign M o e true
    obtain ⟨f, g, h, hf, hg⟩ := exists_strandEquiv k M o X a X' hd
    refine ⟨fun i => f (v _ i d), fun i => g (v _ i (M.flip d)), ?_, fun d' hd' i β β' hβ hβ' => ?_⟩
    · exact ((hv d hd).map_flip (q := (tracePairing (scalarTraceForm k) _ _).flip) f.toLinearMap
        g.toLinearMap f.surjective g.surjective fun x y => (h x y).symm).symm
    · rcases (M.edge_eq_iff d d').1 hd'.symm with rfl | rfl
      · obtain rfl := eq_of_heq hβ
        exact hf _ _
      · exact hg _ _ _ hβ'
  choose b b' hb h using key
  exact ⟨b, b', hb, fun d i => h _ d rfl i _ _ HEq.rfl HEq.rfl⟩

end Dual

section Existence

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [TensorCat.IsSphericalFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : StringNet.Orientation M)
  (X : E → C) (a : V → C) (X' : E → C)

open Classical in
/-- **There are dual bases** of the spaces of the two sides of every vertical 2-cell. -/
theorem exists_dualBases_verticalGraph :
    ∃ v : ∀ e, Fin (Module.finrank k (loopColour o a X e ⟶ X' e)) →
        ∀ d, VertexSpace (verticalEnds M o X a X' d),
      ∀ d, o.1 d = true →
        (∀ x, ∑ i, reshetikhinTuraevWithArcs k
          (verticalGraph M o X a X' d x (v (M.edge d) i (M.flip d))) • v (M.edge d) i d = x) ∧
        ∀ y, ∑ i, reshetikhinTuraevWithArcs k
          (verticalGraph M o X a X' d (v (M.edge d) i d) y) • v (M.edge d) i (M.flip d) = y := by
  have key : ∀ e, ∃ v : Fin (Module.finrank k (loopColour o a X e ⟶ X' e)) →
        ∀ d, VertexSpace (verticalEnds M o X a X' d),
      ∀ d, M.edge d = e → o.1 d = true → IsDualPair (verticalPairing k M o X a X' d)
        (fun i => v i d) fun i => v i (M.flip d) := by
    intro e
    obtain ⟨d, rfl, hd⟩ := exists_edge_eq_and_sign M o e true
    obtain ⟨f, g, h, -, -⟩ := exists_strandEquiv k M o X a X' hd
    have hne : d ≠ M.flip d := fun h' => by
      have h₁ := o.2 d
      rw [← h', hd] at h₁
      exact absurd h₁ (by decide)
    refine ⟨fun i => Function.update (Function.update 0 d (f.symm (traceBasis k _ _ i))) (M.flip d)
      (g.symm (traceDualBasis k _ _ i)), fun d' hd' hs => ?_⟩
    rcases (M.edge_eq_iff d d').1 hd'.symm with rfl | rfl
    · simp only [Function.update_of_ne hne, Function.update_self]
      exact ((isDualPair_traceBasis k _ _).map_flip (q := (verticalPairing k M o X a X' d').flip)
        f.symm.toLinearMap g.symm.toLinearMap f.symm.surjective g.symm.surjective
        fun x y => by simp [h]).symm
    · rw [o.2, hd] at hs
      exact absurd hs (by decide)
  choose v hv using key
  exact ⟨v, fun d hd => hv _ d rfl hd⟩

end Existence

end TuraevViro.Cylinder
