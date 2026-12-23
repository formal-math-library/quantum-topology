import Canon.Lemmas.StringNet.ExtendedCylinder
import Canon.Lemmas.StringNet.VertexAdd

/-!
# The vertical 2-cells of the cylinder over an extended surface: any dual pairs

The vertical 2-cells of the cylinder over an extended surface change the colours of the strands
by the canonical elements of the trace pairings (`StringNet.discProject`), which are written
with chosen dual pairs of families of morphisms. This file proves that every dual pair gives
the same map, also in the presence of embedded discs, and writes the cylinder operator of the
extended surface on the summand of a labelling with arbitrary dual pairs.

## Main definitions and statements

* `StringNet.discSignedMultilinear`: the composition of the vertex colours of the 2-cells of an
  extended surface with a family of pairs of morphisms on the strands, as a map that is
  multilinear in the two families.
* `StringNet.discProject_eq_sum`: the vertical 2-cells may be computed with any dual pairs of
  families for the trace pairings.
* `StringNet.cylinderOperator_comp_discLabelIncl_eq_sum`: the cylinder operator
  on the summand of a labelling, with any dual pairs.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Function Autonomous TensorCat TensorNetwork StateSum
open scoped TensorProduct

section Disc

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

/-- A morphism acting behind the leg of an embedded disc is additive in the morphism. -/
theorem discMap_add : ∀ (y : Option (Center C)) {W W' : C} (g g' : W ⟶ W'),
    discMap y (g + g') = discMap y g + discMap y g'
  | none, _, _, _, _ => rfl
  | some y, _, _, g, g' => MonoidalPreadditive.whiskerLeft_add (X := y.1) g g'

/-- A morphism acting behind the leg of an embedded disc is homogeneous in the morphism. -/
theorem discMap_smul (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C] :
    ∀ (y : Option (Center C)) {W W' : C} (c : k) (g : W ⟶ W'),
      discMap y (c • g) = c • discMap y g
  | none, _, _, _, _ => rfl
  | some y, _, _, c, g => MonoidalLinear.whiskerLeft_smul y.1 c g

end Disc

section Strands

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {D F : Type t} (Y : F → Option (Center C))

omit [MonoidalLinear k C] in
/-- The tensor product over the 2-cells of an extended surface of the compositions with the
tensor products of a family of morphisms on the darts, behind the legs of the embedded discs,
is additive in the morphism at a dart that occurs in the word of exactly one 2-cell, and there
once. -/
theorem map_rightComp_discMap_listMap_add (word : F → List D) {A B : D → C}
    {G G₁ G₂ : ∀ d, A d ⟶ B d} (d₀ : D) (f₀ : F)
    (hd : ∀ d, d ≠ d₀ → G₁ d = G d ∧ G₂ d = G d) (h₀ : G d₀ = G₁ d₀ + G₂ d₀)
    (hnd : (word f₀).Nodup) (hmem : d₀ ∈ word f₀) (hnot : ∀ f, f ≠ f₀ → d₀ ∉ word f) :
    PiTensorProduct.map (fun f => Linear.rightComp k (𝟙_ C)
        (discMap (Y f) (listMap G (word f)))) =
      PiTensorProduct.map (fun f => Linear.rightComp k (𝟙_ C)
          (discMap (Y f) (listMap G₁ (word f)))) +
        PiTensorProduct.map (fun f => Linear.rightComp k (𝟙_ C)
          (discMap (Y f) (listMap G₂ (word f)))) := by
  classical
  have e0 : (fun f => Linear.rightComp k (𝟙_ C) (discMap (Y f) (listMap G (word f)))) =
      update (fun f => Linear.rightComp k (𝟙_ C) (discMap (Y f) (listMap G₁ (word f)))) f₀
        (Linear.rightComp k (𝟙_ C) (discMap (Y f₀) (listMap G₁ (word f₀))) +
          Linear.rightComp k (𝟙_ C) (discMap (Y f₀) (listMap G₂ (word f₀)))) := by
    funext f
    by_cases hf : f = f₀
    · subst hf
      rw [update_self, listMap_add_of_mem d₀ hd h₀ hnd hmem, discMap_add]
      ext x
      simp
    · rw [update_of_ne hf]
      congr 2
      exact (listMap_congr fun d hd' => (hd d fun e => hnot f hf (e ▸ hd')).1).symm
  have e1 : (fun f => Linear.rightComp k (𝟙_ C) (discMap (Y f) (listMap G₁ (word f)))) =
      update (fun f => Linear.rightComp k (𝟙_ C) (discMap (Y f) (listMap G₁ (word f)))) f₀
        (Linear.rightComp k (𝟙_ C) (discMap (Y f₀) (listMap G₁ (word f₀)))) :=
    (update_eq_self f₀ _).symm
  have e2 : (fun f => Linear.rightComp k (𝟙_ C) (discMap (Y f) (listMap G₂ (word f)))) =
      update (fun f => Linear.rightComp k (𝟙_ C) (discMap (Y f) (listMap G₁ (word f)))) f₀
        (Linear.rightComp k (𝟙_ C) (discMap (Y f₀) (listMap G₂ (word f₀)))) := by
    funext f
    by_cases hf : f = f₀
    · subst hf
      rw [update_self]
    · rw [update_of_ne hf]
      congr 2
      exact listMap_congr fun d hd' =>
        (hd d fun e => hnot f hf (e ▸ hd')).2.trans (hd d fun e => hnot f hf (e ▸ hd')).1.symm
  rw [e0, PiTensorProduct.map_update_add, ← e1, ← e2]

/-- The tensor product over the 2-cells of an extended surface of the compositions with the
tensor products of a family of morphisms on the darts, behind the legs of the embedded discs,
is homogeneous in the morphism at a dart that occurs in the word of exactly one 2-cell, and
there once. -/
theorem map_rightComp_discMap_listMap_smul (word : F → List D) {A B : D → C}
    {G G₁ : ∀ d, A d ⟶ B d} (d₀ : D) (f₀ : F) (c : k) (hd : ∀ d, d ≠ d₀ → G₁ d = G d)
    (h₀ : G d₀ = c • G₁ d₀) (hnd : (word f₀).Nodup) (hmem : d₀ ∈ word f₀)
    (hnot : ∀ f, f ≠ f₀ → d₀ ∉ word f) :
    PiTensorProduct.map (fun f => Linear.rightComp k (𝟙_ C)
        (discMap (Y f) (listMap G (word f)))) =
      c • PiTensorProduct.map (fun f => Linear.rightComp k (𝟙_ C)
        (discMap (Y f) (listMap G₁ (word f)))) := by
  classical
  have e0 : (fun f => Linear.rightComp k (𝟙_ C) (discMap (Y f) (listMap G (word f)))) =
      update (fun f => Linear.rightComp k (𝟙_ C) (discMap (Y f) (listMap G₁ (word f)))) f₀
        (c • Linear.rightComp k (𝟙_ C) (discMap (Y f₀) (listMap G₁ (word f₀)))) := by
    funext f
    by_cases hf : f = f₀
    · subst hf
      rw [update_self, listMap_smul_of_mem d₀ c hd h₀ hnd hmem, discMap_smul]
      ext x
      simp
    · rw [update_of_ne hf]
      congr 2
      exact (listMap_congr fun d hd' => hd d fun e => hnot f hf (e ▸ hd')).symm
  have e1 : (fun f => Linear.rightComp k (𝟙_ C) (discMap (Y f) (listMap G₁ (word f)))) =
      update (fun f => Linear.rightComp k (𝟙_ C) (discMap (Y f) (listMap G₁ (word f)))) f₀
        (Linear.rightComp k (𝟙_ C) (discMap (Y f₀) (listMap G₁ (word f₀)))) :=
    (update_eq_self f₀ _).symm
  rw [e0, PiTensorProduct.map_update_smul, ← e1]

end Strands

section Signed

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

/-- The composition of the vertex colours of the 2-cells of an extended surface with a family
of pairs of morphisms `β e : X e ⟶ X' e`, `γ e : X' e ⟶ X e` on the strands, behind the legs of
the embedded discs: `β e` acts at the end of the strand across `e` where it leaves a 2-cell
with the colour `X e`, and the dual of `γ e` at the end where it leaves a 2-cell with the dual
colour. -/
noncomputable def discSignedMap {X X' : E → C} (β : ∀ e, X e ⟶ X' e) (γ : ∀ e, X' e ⟶ X e) :
    (⨂[k] f : F, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base X f))) →ₗ[k]
      ⨂[k] f : F, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base X' f)) :=
  PiTensorProduct.map fun f => Linear.rightComp k (𝟙_ C)
    (discMap (Y f) (listMap (fun d => signedMap (o.1 d) (β (M.edge d)) (γ (M.edge d)))
      (walk M (base f))))

variable (hbase : ∀ f, M.face (base f) = f)
include hbase

omit [MonoidalLinear k C] in
/-- The action of a family of pairs of morphisms on the strands is additive in the first
morphism on each edge. -/
theorem discSignedMap_add_left {X X' : E → C} {β β₁ β₂ : ∀ e, X e ⟶ X' e}
    (γ : ∀ e, X' e ⟶ X e) (e₀ : E) (hne : ∀ e, e ≠ e₀ → β₁ e = β e ∧ β₂ e = β e)
    (h₀ : β e₀ = β₁ e₀ + β₂ e₀) :
    discSignedMap k M o base Y β γ =
      discSignedMap k M o base Y β₁ γ + discSignedMap k M o base Y β₂ γ := by
  obtain ⟨d₀, rfl, hs⟩ := exists_edge_eq_and_sign M o e₀ true
  refine map_rightComp_discMap_listMap_add k Y (fun f => walk M (base f)) d₀ (M.face d₀)
    (fun d hd => ?_) ?_ (nodup_walk M _) ((mem_walk_base_iff M hbase _ _).2 rfl)
    fun f hf hmem => hf ((mem_walk_base_iff M hbase f d₀).1 hmem).symm
  · by_cases he : M.edge d = M.edge d₀
    · have hsd : o.1 d = false := by rw [sign_eq_not_of_edge_eq M o he hd, hs]; rfl
      exact ⟨signedMap_congr_left hsd _ _ _, signedMap_congr_left hsd _ _ _⟩
    · rw [(hne _ he).1, (hne _ he).2]
      exact ⟨rfl, rfl⟩
  · rw [h₀]
    exact signedMap_add_left hs _ _ _

/-- The action of a family of pairs of morphisms on the strands is homogeneous in the first
morphism on each edge. -/
theorem discSignedMap_smul_left {X X' : E → C} {β β₁ : ∀ e, X e ⟶ X' e}
    (γ : ∀ e, X' e ⟶ X e) (e₀ : E) (c : k) (hne : ∀ e, e ≠ e₀ → β₁ e = β e)
    (h₀ : β e₀ = c • β₁ e₀) :
    discSignedMap k M o base Y β γ = c • discSignedMap k M o base Y β₁ γ := by
  obtain ⟨d₀, rfl, hs⟩ := exists_edge_eq_and_sign M o e₀ true
  refine map_rightComp_discMap_listMap_smul k Y (fun f => walk M (base f)) d₀ (M.face d₀) c
    (fun d hd => ?_) ?_ (nodup_walk M _) ((mem_walk_base_iff M hbase _ _).2 rfl)
    fun f hf hmem => hf ((mem_walk_base_iff M hbase f d₀).1 hmem).symm
  · by_cases he : M.edge d = M.edge d₀
    · have hsd : o.1 d = false := by rw [sign_eq_not_of_edge_eq M o he hd, hs]; rfl
      exact signedMap_congr_left hsd _ _ _
    · rw [hne _ he]
  · rw [h₀]
    exact signedMap_smul_left hs _ _ _

omit [MonoidalLinear k C] in
/-- The action of a family of pairs of morphisms on the strands is additive in the second
morphism on each edge. -/
theorem discSignedMap_add_right {X X' : E → C} (β : ∀ e, X e ⟶ X' e)
    {γ γ₁ γ₂ : ∀ e, X' e ⟶ X e} (e₀ : E) (hne : ∀ e, e ≠ e₀ → γ₁ e = γ e ∧ γ₂ e = γ e)
    (h₀ : γ e₀ = γ₁ e₀ + γ₂ e₀) :
    discSignedMap k M o base Y β γ =
      discSignedMap k M o base Y β γ₁ + discSignedMap k M o base Y β γ₂ := by
  obtain ⟨d₀, rfl, hs⟩ := exists_edge_eq_and_sign M o e₀ false
  refine map_rightComp_discMap_listMap_add k Y (fun f => walk M (base f)) d₀ (M.face d₀)
    (fun d hd => ?_) ?_ (nodup_walk M _) ((mem_walk_base_iff M hbase _ _).2 rfl)
    fun f hf hmem => hf ((mem_walk_base_iff M hbase f d₀).1 hmem).symm
  · by_cases he : M.edge d = M.edge d₀
    · have hsd : o.1 d = true := by rw [sign_eq_not_of_edge_eq M o he hd, hs]; rfl
      exact ⟨signedMap_congr_right hsd _ _ _, signedMap_congr_right hsd _ _ _⟩
    · rw [(hne _ he).1, (hne _ he).2]
      exact ⟨rfl, rfl⟩
  · rw [h₀]
    exact signedMap_add_right hs _ _ _

/-- The action of a family of pairs of morphisms on the strands is homogeneous in the second
morphism on each edge. -/
theorem discSignedMap_smul_right {X X' : E → C} (β : ∀ e, X e ⟶ X' e)
    {γ γ₁ : ∀ e, X' e ⟶ X e} (e₀ : E) (c : k) (hne : ∀ e, e ≠ e₀ → γ₁ e = γ e)
    (h₀ : γ e₀ = c • γ₁ e₀) :
    discSignedMap k M o base Y β γ = c • discSignedMap k M o base Y β γ₁ := by
  obtain ⟨d₀, rfl, hs⟩ := exists_edge_eq_and_sign M o e₀ false
  refine map_rightComp_discMap_listMap_smul k Y (fun f => walk M (base f)) d₀ (M.face d₀) c
    (fun d hd => ?_) ?_ (nodup_walk M _) ((mem_walk_base_iff M hbase _ _).2 rfl)
    fun f hf hmem => hf ((mem_walk_base_iff M hbase f d₀).1 hmem).symm
  · by_cases he : M.edge d = M.edge d₀
    · have hsd : o.1 d = true := by rw [sign_eq_not_of_edge_eq M o he hd, hs]; rfl
      exact signedMap_congr_right hsd _ _ _
    · rw [hne _ he]
  · rw [h₀]
    exact signedMap_smul_right hs _ _ _

/-- The action of a family of pairs of morphisms on the strands of the 2-cells of an extended
surface, as a map that is multilinear in the family of the first morphisms and in the family
of the second morphisms. -/
noncomputable def discSignedMultilinear (X X' : E → C) :
    MultilinearMap k (fun e => (X e ⟶ X' e))
      (MultilinearMap k (fun e => (X' e ⟶ X e))
        ((⨂[k] f : F, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base X f))) →ₗ[k]
          ⨂[k] f : F, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base X' f)))) where
  toFun β :=
    { toFun := fun γ => discSignedMap k M o base Y β γ
      map_update_add' := by
        intro _ γ e x y
        exact discSignedMap_add_right k M o base Y hbase _ e
          (fun e' he' => ⟨by rw [update_of_ne he', update_of_ne he'],
            by rw [update_of_ne he', update_of_ne he']⟩)
          (by rw [update_self, update_self, update_self])
      map_update_smul' := by
        intro _ γ e c x
        exact discSignedMap_smul_right k M o base Y hbase _ e c
          (fun e' he' => by rw [update_of_ne he', update_of_ne he'])
          (by rw [update_self, update_self]) }
  map_update_add' := by
    intro _ β e x y
    refine MultilinearMap.ext fun γ => ?_
    exact discSignedMap_add_left k M o base Y hbase _ e
      (fun e' he' => ⟨by rw [update_of_ne he', update_of_ne he'],
        by rw [update_of_ne he', update_of_ne he']⟩)
      (by rw [update_self, update_self, update_self])
  map_update_smul' := by
    intro _ β e c x
    refine MultilinearMap.ext fun γ => ?_
    exact discSignedMap_smul_left k M o base Y hbase _ e c
      (fun e' he' => by rw [update_of_ne he', update_of_ne he'])
      (by rw [update_self, update_self])

end Signed

section Project

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (hbase : ∀ f, M.face (base f) = f)

include hbase in
/-- The vertical 2-cells of the cylinder over an extended surface, `StringNet.discProject`, may
be computed with any dual pairs of families for the trace pairings of the morphisms
`X e ⟶ X' e` with the morphisms `X' e ⟶ X e`. -/
theorem discProject_eq_sum [Fintype E] [DecidableEq E] (Y : F → Option (Center C))
    (X X' : E → C) {ι : E → Type*} [∀ e, Fintype (ι e)] (b : ∀ e, ι e → (X e ⟶ X' e))
    (b' : ∀ e, ι e → (X' e ⟶ X e))
    (hb : ∀ e, IsDualPair (tracePairing (scalarTraceForm k) (X e) (X' e)) (b e) (b' e)) :
    discProject k M o base Y X X' = ∑ s : ∀ e, ι e,
      PiTensorProduct.map fun f => Linear.rightComp k (𝟙_ C)
        (discMap (Y f) (listMap (fun d => signedMap (o.1 d) (b (M.edge d) (s (M.edge d)))
            (b' (M.edge d) (s (M.edge d))))
          (walk M (base f)))) := by
  have h := sum_dualPair_adjoint (fun e => tracePairing (scalarTraceForm k) (X e) (X' e))
    (fun e => tracePairing (scalarTraceForm k) (X e) (X' e))
    (discSignedMultilinear k M o base Y hbase X X')
    (fun e => traceBasis k (X e) (X' e)) (fun e => traceDualBasis k (X e) (X' e)) b b'
    (fun e => isDualPair_traceBasis k (X e) (X' e)) hb (fun _ => LinearMap.id)
    (fun _ => LinearMap.id) (fun _ _ _ => rfl)
  unfold discProject
  rw [finsum_eq_sum_of_fintype]
  exact h

end Project

section Operator

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- **The cylinder operator does not depend on the dual pairs.**  The cylinder operator of an
extended surface on the summand of a labelling `l`, written with any dual pairs `b X X'`,
`b' X X'` of families of morphisms `X ⟶ X'` and `X' ⟶ X` for the trace pairings: the weight of
the vertices times the sum, over the labellings `l'` of the top edges and the labellings `κ` of
the vertical edges, of the prisms and the tubes followed by the sum, over the choices of a
member of the dual pair on every strand, of the compositions with the members, with the weights
of the vertical edges and of the boundary edges. -/
theorem cylinderOperator_comp_discLabelIncl_eq_sum (Y : F → Option (Center C))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    {ι : C → C → Type*} [∀ X X', Fintype (ι X X')] (b : ∀ X X' : C, ι X X' → (X ⟶ X'))
    (b' : ∀ X X' : C, ι X X' → (X' ⟶ X))
    (hb : ∀ X X', IsDualPair (tracePairing (scalarTraceForm k) X X') (b X X') (b' X X'))
    (l : E → SimpleClass C) :
    TuraevViro.cylinderOperator k M o base Y r ∘ₗ discLabelIncl k M o base Y l =
      (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V •
        ∑ᶠ l' : E → SimpleClass C, ∑ᶠ κ : V → SimpleClass C,
          ((∏ᶠ v, PivotalCategoryB.scalarDim k (κ v).out) * ∏ᶠ e, r.1 (l e) * r.1 (l' e)) •
            (discLabelIncl k M o base Y l' ∘ₗ
              (∑ᶠ s : ∀ e, ι (loopColour o (fun v => (κ v).out) (fun e => (l e).out) e)
                  (l' e).out,
                PiTensorProduct.map fun f => Linear.rightComp k (𝟙_ C)
                  (discMap (Y f) (listMap (fun d => signedMap (o.1 d) (b _ _ (s (M.edge d)))
                    (b' _ _ (s (M.edge d)))) (walk M (base.1 f))))) ∘ₗ
              discLoopsTensor k M o base.1 Y (fun v => (κ v).out) fun e => (l e).out) := by
  classical
  have hfinE : Finite E := Finite.of_surjective M.edge M.edge_surjective
  let _ : Fintype E := Fintype.ofFinite E
  have key : ∀ (l' : E → SimpleClass C) (κ : V → SimpleClass C),
      discProject k M o base.1 Y (loopColour o (fun v => (κ v).out) fun e => (l e).out)
          (fun e => (l' e).out) =
        ∑ᶠ s : ∀ e, ι (loopColour o (fun v => (κ v).out) (fun e => (l e).out) e) (l' e).out,
          PiTensorProduct.map fun f => Linear.rightComp k (𝟙_ C)
            (discMap (Y f) (listMap (fun d => signedMap (o.1 d) (b _ _ (s (M.edge d)))
              (b' _ _ (s (M.edge d)))) (walk M (base.1 f)))) := fun l' κ => by
    rw [finsum_eq_sum_of_fintype]
    exact discProject_eq_sum k M o base.1 base.2 Y _ _ (fun e => b _ _) (fun e => b' _ _)
      fun e => hb _ _
  refine LinearMap.ext fun y => ?_
  rw [LinearMap.comp_apply, cylinderOperator_discLabelIncl]
  simp only [key]
  rfl

end Operator

end StringNet
