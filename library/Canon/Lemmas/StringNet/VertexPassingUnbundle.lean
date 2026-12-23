/-
A loop around the erased vertex on the unbundled graph of a graph with the vertex erased.
-/
import Canon.Lemmas.StringNet.VertexHalves

/-!
# A loop around the erased vertex on an unbundled graph

When a vertex of valency two is erased from a cell decomposition, a coloured graph dual to the
old decomposition gives a graph dual to the new one, and unbundling that graph gives a graph
dual to the old decomposition again: the strand across the first half of the merged edge now
carries both colours, and the strand across the second half is coloured by the unit object.
This file writes the class of the unbundled graph with a loop around the erased vertex as a
value of `StringNet.halvesMk`, the bilinear map of the graphs with given colours on the two
halves of the merged edge.

## Main results

* `StringNet.loops_loopAt_unbundleNet_eq_halvesMk`: the unbundled graph with a loop around the
  erased vertex.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section MergeUnit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- On merged colours the inverse of `StringNet.mergeUnitIso` is the inverse of the right
unitor. -/
theorem exists_mergeUnitIso_inv_eq_of_true : ∀ (a b₁ b₂ : Bool) (P Q : C) (h₁ : b₁ = false)
    (h₂ : a = true → b₂ = true), a = true →
    ∃ q : P ⊗ 𝟙_ C = mergeColour a (unitOr b₁ P) (unitOr b₂ Q),
      (mergeUnitIso a b₁ b₂ P Q h₁ h₂).inv = (ρ_ P).inv ≫ eqToHom q
  | true, false, true, _, _, _, _, _ => ⟨rfl, (Category.comp_id _).symm⟩

/-- On merged colours `StringNet.mergeUnitIso` is the right unitor. -/
theorem exists_mergeUnitIso_hom_eq_of_true : ∀ (a b₁ b₂ : Bool) (P Q : C) (h₁ : b₁ = false)
    (h₂ : a = true → b₂ = true), a = true →
    ∃ q : mergeColour a (unitOr b₁ P) (unitOr b₂ Q) = P ⊗ 𝟙_ C,
      (mergeUnitIso a b₁ b₂ P Q h₁ h₂).hom = eqToHom q ≫ (ρ_ P).hom
  | true, false, true, _, _, _, _, _ => ⟨rfl, (Category.id_comp _).symm⟩

/-- On a colour that is not merged the inverse of `StringNet.mergeUnitIso` is a transport. -/
theorem exists_mergeUnitIso_inv_eq_of_false : ∀ (a b₁ b₂ : Bool) (P Q : C) (h₁ : b₁ = false)
    (h₂ : a = true → b₂ = true), a = false →
    ∃ q : P = mergeColour a (unitOr b₁ P) (unitOr b₂ Q),
      (mergeUnitIso a b₁ b₂ P Q h₁ h₂).inv = eqToHom q
  | false, false, _, _, _, _, _, _ => ⟨rfl, rfl⟩

/-- On a colour that is not merged `StringNet.mergeUnitIso` is a transport. -/
theorem exists_mergeUnitIso_hom_eq_of_false : ∀ (a b₁ b₂ : Bool) (P Q : C) (h₁ : b₁ = false)
    (h₂ : a = true → b₂ = true), a = false →
    ∃ q : mergeColour a (unitOr b₁ P) (unitOr b₂ Q) = P,
      (mergeUnitIso a b₁ b₂ P Q h₁ h₂).hom = eqToHom q
  | false, false, _, _, _, _, _, _ => ⟨rfl, rfl⟩

end MergeUnit

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

omit [PivotalCategoryB C] in
/-- The morphism into the merged strand of the unbundled graph with a loop, in terms of
transports: the unit strand of the unbundled graph is made by the right unitor. -/
theorem passIn_unbundle_of_true {A Z₀ P U₁ U₂ B₀ B₁ B₂ W Ze R R' : C} (ν : Z₀ ⟶ Ze)
    (hP : Z₀ = P) (e₁ : P ⊗ 𝟙_ C = Ze) (hν : ν = eqToHom hP ≫ (ρ_ P).inv ≫ eqToHom e₁)
    (hU₁ : U₁ = P) (hU₂ : U₂ = 𝟙_ C) (hB₀ : B₀ = 𝟙_ C) (hB₁ : B₁ = A) (hB₂ : B₂ = 𝟙_ C)
    (hW : Z₀ = W)
    (p : (unitDual C ⊗ Ze) ⊗ 𝟙_ C = ((B₀ᘁ : C) ⊗ (U₁ ⊗ U₂)) ⊗ B₂)
    (q : (((B₀ᘁ : C) ⊗ U₁) ⊗ B₁) ⊗ (((B₁ᘁ : C) ⊗ U₂) ⊗ B₂) = R') (q' : R' = R)
    (r₁ : (unitDual C ⊗ Z₀) ⊗ 𝟙_ C = (unitDual C ⊗ W) ⊗ 𝟙_ C)
    (r₂ : ((unitDual C ⊗ W) ⊗ A) ⊗ (((Aᘁ : C) ⊗ 𝟙_ C) ⊗ 𝟙_ C) = R) :
    (ν ≫ (unitLegIso C Ze).hom ≫ eqToHom p ≫
        splitLeg (η_ B₁ (B₁ᘁ : C)) (B₀ᘁ : C) U₁ U₂ B₂ ≫ eqToHom q) ≫ eqToHom q' =
      (unitLegIso C Z₀).hom ≫ eqToHom r₁ ≫
        ((unitDual C ◁ (ρ_ W).inv) ▷ 𝟙_ C ≫
          splitLeg (η_ A (Aᘁ : C)) (unitDual C) W (𝟙_ C) (𝟙_ C)) ≫ eqToHom r₂ := by
  subst hν hW hP hU₁ hU₂ hB₀ hB₁ hB₂ e₁ q q'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [← Category.assoc, unitLegIso_hom_naturality, Category.assoc]

omit [PivotalCategoryB C] in
/-- The morphism into a strand of the unbundled graph with a loop away from the merged edge is
a transport after the strand is put between two unit strands. -/
theorem passIn_unbundle_of_false {Z₀ Ze T R R' : C} (ν : Z₀ ⟶ Ze) (hP : Z₀ = Ze)
    (hν : ν = eqToHom hP) (p : (unitDual C ⊗ Ze) ⊗ 𝟙_ C = T) (q : T = R') (q' : R' = R)
    (r : (unitDual C ⊗ Z₀) ⊗ 𝟙_ C = R) :
    (ν ≫ (unitLegIso C Ze).hom ≫ eqToHom p ≫ 𝟙 T ≫ eqToHom q) ≫ eqToHom q' =
      (unitLegIso C Z₀).hom ≫ eqToHom r := by
  subst hν hP p q q'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The morphism out of the merged strand of the unbundled graph with a loop, in terms of
transports: the unit strand of the unbundled graph is removed by the right unitor. -/
theorem passOut_unbundle_of_true {A Z₀ P U₁ U₂ B₀ B₁ B₂ W Ze R R' : C} (ν : Ze ⟶ Z₀)
    (hP : P = Z₀) (e₁ : Ze = P ⊗ 𝟙_ C) (hν : ν = eqToHom e₁ ≫ (ρ_ P).hom ≫ eqToHom hP)
    (hU₁ : U₁ = P) (hU₂ : U₂ = 𝟙_ C) (hB₀ : B₀ = 𝟙_ C) (hB₁ : B₁ = A) (hB₂ : B₂ = 𝟙_ C)
    (hW : Z₀ = W) (q' : R = R')
    (p : R' = (((B₀ᘁ : C) ⊗ U₁) ⊗ B₁) ⊗ (((B₁ᘁ : C) ⊗ U₂) ⊗ B₂))
    (q : ((B₀ᘁ : C) ⊗ (U₁ ⊗ U₂)) ⊗ B₂ = (unitDual C ⊗ Ze) ⊗ 𝟙_ C)
    (r₂ : R = ((unitDual C ⊗ W) ⊗ A) ⊗ (((Aᘁ : C) ⊗ 𝟙_ C) ⊗ 𝟙_ C))
    (r₁ : (unitDual C ⊗ W) ⊗ 𝟙_ C = (unitDual C ⊗ Z₀) ⊗ 𝟙_ C) :
    eqToHom q' ≫ ((eqToHom p ≫ joinLeg (pivotalEvaluation B₁) (B₀ᘁ : C) U₁ U₂ B₂ ≫
        eqToHom q) ≫ (unitLegIso C Ze).inv) ≫ ν =
      (eqToHom r₂ ≫ (joinLeg (pivotalEvaluation A) (unitDual C) W (𝟙_ C) (𝟙_ C) ≫
        (unitDual C ◁ (ρ_ W).hom) ▷ 𝟙_ C) ≫ eqToHom r₁) ≫ (unitLegIso C Z₀).inv := by
  subst hν hW hP hU₁ hU₂ hB₀ hB₁ hB₂ e₁ q' p
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]
  rw [unitLegIso_inv_naturality]

omit [PivotalCategoryB C] in
/-- The morphism out of a strand of the unbundled graph with a loop away from the merged edge
is a transport before the two unit strands are removed. -/
theorem passOut_unbundle_of_false {Z₀ Ze T R R' : C} (ν : Ze ⟶ Z₀) (hP : Ze = Z₀)
    (hν : ν = eqToHom hP) (q' : R = R') (p : R' = T) (q : T = (unitDual C ⊗ Ze) ⊗ 𝟙_ C)
    (r : R = (unitDual C ⊗ Z₀) ⊗ 𝟙_ C) :
    eqToHom q' ≫ ((eqToHom p ≫ 𝟙 T ≫ eqToHom q) ≫ (unitLegIso C Ze).inv) ≫ ν =
      eqToHom r ≫ (unitLegIso C Z₀).inv := by
  subst hν hP q' p q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

end Generic

section Concrete

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}

/-- On the merged edge the inverse of `StringNet.unbundleIso` is the inverse of the right
unitor, up to transports. -/
theorem exists_unbundleIso_inv_eq_of_isMerged (h : M.IsVertexErasure M' ι d)
    (o' : Orientation M') (X : E' → C) {e : E'}
    (he : isMerged M ι d (posDart M' o' e) = true) :
    ∃ (p : X e = X (h.edgeMap (M.edge (ι (posDart M' o' e)))))
      (q : X (h.edgeMap (M.edge (ι (posDart M' o' e)))) ⊗ 𝟙_ C =
        eraseVertexColour M ι d o' (unbundleColour h o' X) e),
      (unbundleIso h o' X e).inv = eqToHom p ≫ (ρ_ _).inv ≫ eqToHom q := by
  obtain ⟨q, hq⟩ := exists_mergeUnitIso_inv_eq_of_true (isMerged M ι d (posDart M' o' e))
    (isSecondHalf h o' (M.edge (ι (posDart M' o' e))))
    (isSecondHalf h o' (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e)))))
    (X (h.edgeMap (M.edge (ι (posDart M' o' e)))))
    (X (h.edgeMap (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e))))))
    (isSecondHalf_edge_posDart h o' e) (isSecondHalf_edge_faceStep h o') he
  exact ⟨(congrArg X (edgeMap_edge_posDart h o' e)).symm, q, congrArg (eqToHom _ ≫ ·) hq⟩

/-- On the merged edge `StringNet.unbundleIso` is the right unitor, up to transports. -/
theorem exists_unbundleIso_hom_eq_of_isMerged (h : M.IsVertexErasure M' ι d)
    (o' : Orientation M') (X : E' → C) {e : E'}
    (he : isMerged M ι d (posDart M' o' e) = true) :
    ∃ (p : X (h.edgeMap (M.edge (ι (posDart M' o' e)))) = X e)
      (q : eraseVertexColour M ι d o' (unbundleColour h o' X) e =
        X (h.edgeMap (M.edge (ι (posDart M' o' e)))) ⊗ 𝟙_ C),
      (unbundleIso h o' X e).hom = eqToHom q ≫ (ρ_ _).hom ≫ eqToHom p := by
  obtain ⟨q, hq⟩ := exists_mergeUnitIso_hom_eq_of_true (isMerged M ι d (posDart M' o' e))
    (isSecondHalf h o' (M.edge (ι (posDart M' o' e))))
    (isSecondHalf h o' (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e)))))
    (X (h.edgeMap (M.edge (ι (posDart M' o' e)))))
    (X (h.edgeMap (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e))))))
    (isSecondHalf_edge_posDart h o' e) (isSecondHalf_edge_faceStep h o') he
  exact ⟨congrArg X (edgeMap_edge_posDart h o' e), q,
    (congrArg (· ≫ eqToHom _) hq).trans (Category.assoc _ _ _)⟩

/-- Away from the merged edge the inverse of `StringNet.unbundleIso` is a transport. -/
theorem exists_unbundleIso_inv_eq_of_isMerged_eq_false (h : M.IsVertexErasure M' ι d)
    (o' : Orientation M') (X : E' → C) {e : E'}
    (he : isMerged M ι d (posDart M' o' e) = false) :
    ∃ p : X e = eraseVertexColour M ι d o' (unbundleColour h o' X) e,
      (unbundleIso h o' X e).inv = eqToHom p := by
  obtain ⟨q, hq⟩ := exists_mergeUnitIso_inv_eq_of_false (isMerged M ι d (posDart M' o' e))
    (isSecondHalf h o' (M.edge (ι (posDart M' o' e))))
    (isSecondHalf h o' (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e)))))
    (X (h.edgeMap (M.edge (ι (posDart M' o' e)))))
    (X (h.edgeMap (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e))))))
    (isSecondHalf_edge_posDart h o' e) (isSecondHalf_edge_faceStep h o') he
  exact ⟨_, (congrArg (eqToHom (congrArg X (edgeMap_edge_posDart h o' e)).symm ≫ ·) hq).trans
    (eqToHom_trans _ _)⟩

/-- Away from the merged edge `StringNet.unbundleIso` is a transport. -/
theorem exists_unbundleIso_hom_eq_of_isMerged_eq_false (h : M.IsVertexErasure M' ι d)
    (o' : Orientation M') (X : E' → C) {e : E'}
    (he : isMerged M ι d (posDart M' o' e) = false) :
    ∃ p : eraseVertexColour M ι d o' (unbundleColour h o' X) e = X e,
      (unbundleIso h o' X e).hom = eqToHom p := by
  obtain ⟨q, hq⟩ := exists_mergeUnitIso_hom_eq_of_false (isMerged M ι d (posDart M' o' e))
    (isSecondHalf h o' (M.edge (ι (posDart M' o' e))))
    (isSecondHalf h o' (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e)))))
    (X (h.edgeMap (M.edge (ι (posDart M' o' e)))))
    (X (h.edgeMap (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e))))))
    (isSecondHalf_edge_posDart h o' e) (isSecondHalf_edge_faceStep h o') he
  exact ⟨_, (congrArg (· ≫ eqToHom (congrArg X (edgeMap_edge_posDart h o' e))) hq).trans
    (eqToHom_trans _ _)⟩

end Concrete

section Colour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'}

/-- The strand across the first half of the merged edge of the unbundled graph of a graph with
the vertex erased carries the colours of both halves. -/
theorem unbundleColour_eraseVertexColour_firstHalf (h : M.IsVertexErasure M' ι d)
    (o' : Orientation M') (X : E → C) :
    unbundleColour h o' (eraseVertexColour M ι d o' X) (firstHalf h o') =
      X (firstHalf h o') ⊗ X (secondHalf h o') := by
  have h1 : isSecondHalf h o' (firstHalf h o') = false := isSecondHalf_edge_posDart h o' _
  have h2 : h.edgeMap (firstHalf h o') = h.edgeMap (M.edge d) := edgeMap_edge_posDart h o' _
  unfold unbundleColour
  rw [h1, h2]
  exact eraseVertexColour_of_isMerged_posDart h o' X (isMerged_posDart_edgeMap h o')

/-- The strand across the second half of the merged edge of an unbundled graph is coloured by
the unit object. -/
theorem unbundleColour_secondHalf (h : M.IsVertexErasure M' ι d) (o' : Orientation M')
    (X : E' → C) : unbundleColour h o' X (secondHalf h o') = 𝟙_ C := by
  have h1 : isSecondHalf h o' (secondHalf h o') = true :=
    isSecondHalf_edge_faceStep h o' (isMerged_posDart_edgeMap h o')
  unfold unbundleColour
  rw [h1]
  rfl

/-- A strand of the unbundled graph of a graph with the vertex erased across an edge that is
not a half of the merged edge keeps its colour. -/
theorem unbundleColour_eraseVertexColour_of_isFirstHalf_eq_false (h : M.IsVertexErasure M' ι d)
    (o' : Orientation M') (X : E → C) {e : E} (h1 : isFirstHalf h o' e = false)
    (h2 : isSecondHalf h o' e = false) :
    unbundleColour h o' (eraseVertexColour M ι d o' X) e = X e := by
  obtain ⟨h3, h4⟩ := ne_edge_of_isFirstHalf_eq_false h o' h1 h2
  obtain ⟨x, rfl⟩ := h.exists_edge_eq e
  have hx : isMerged M ι d x = false := by
    cases hb : isMerged M ι d x with
    | false => rfl
    | true =>
      rcases (isMerged_eq_true_iff x).1 hb with h5 | h5
      · exact absurd (by rw [h5, M.edge_flip_eq]) h3
      · exact absurd (by rw [h5, M.edge_flip_eq]) h4
  unfold unbundleColour
  rw [h2, h.edgeMap_edge]
  exact eraseVertexColour_edge_of_isMerged_eq_false h X hx

/-- The colours of the unbundled graph of a graph with the vertex erased, after a loop coloured
`A` has been added around the erased vertex, are the colours `StringNet.halvesColour` with both
colours of the merged strand on the first half, next to the loop, and the loop alone on the
second half. -/
theorem loopColour_loopAt_unbundleColour_eq_halvesColour [RightRigidCategory C]
    (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (A : C) (X : E → C) (e : E) :
    loopColour o (loopAt (M.vert d) A)
        (unbundleColour h o' (eraseVertexColour M ι d o' X)) e =
      halvesColour h o' X ((unitDual C ⊗ (X (firstHalf h o') ⊗ X (secondHalf h o'))) ⊗ A)
        (((Aᘁ : C) ⊗ 𝟙_ C) ⊗ 𝟙_ C) e := by
  rw [loopColour_loopAt_eq_halvesColour h ho A, unbundleColour_eraseVertexColour_firstHalf,
    unbundleColour_secondHalf]
  unfold halvesColour
  cases h2 : isSecondHalf h o' e with
  | true => cases isFirstHalf h o' e <;> rfl
  | false =>
    cases h1 : isFirstHalf h o' e with
    | true => rfl
    | false =>
      show (unitDual C ⊗ unbundleColour h o' (eraseVertexColour M ι d o' X) e) ⊗ 𝟙_ C =
        (unitDual C ⊗ X e) ⊗ 𝟙_ C
      rw [unbundleColour_eraseVertexColour_of_isFirstHalf_eq_false h o' X h1 h2]

end Colour

section Loops

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

section Morphisms

variable (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (A : C)
  (ha : ∀ x : D', 𝟙_ C = loopAt (M.vert d) A (M.vert (ι x))) (X : E → C) (e : E')

omit [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] in
/-- The morphism that unbundles the merged strand and puts a loop around the erased vertex next
to it is `StringNet.passIn` of the coevaluation of the colour of the loop beside a unit
strand. -/
theorem unbundle_eraseVertexLoopSplit_eq_passIn :
    ((unbundleIso h o' (eraseVertexColour M ι d o' X) e).inv ≫
        (unitLoopIso o' (eraseVertexColour M ι d o'
          (unbundleColour h o' (eraseVertexColour M ι d o' X))) e).hom ≫
        eraseVertexLoopSplit h ho (loopAt (M.vert d) A) (fun _ => 𝟙_ C) ha
          (unbundleColour h o' (eraseVertexColour M ι d o' X)) e) ≫
      eqToHom (congrArg (fun Z => eraseVertexColour M ι d o' Z e)
        (funext (loopColour_loopAt_unbundleColour_eq_halvesColour h ho A X))) =
      passIn h o' X
        ((unitDual C ◁ (ρ_ (X (firstHalf h o') ⊗ X (secondHalf h o'))).inv) ▷ 𝟙_ C ≫
          splitLeg (η_ A (Aᘁ : C)) (unitDual C) (X (firstHalf h o') ⊗ X (secondHalf h o'))
            (𝟙_ C) (𝟙_ C)) e := by
  cases he : isMerged M ι d (posDart M' o' e) with
  | true =>
    obtain ⟨p, q, hsplit⟩ := exists_eraseVertexLoopSplit_eq h ho (loopAt (M.vert d) A)
      (fun _ => 𝟙_ C) ha (unbundleColour h o' (eraseVertexColour M ι d o' X)) e _ rfl true he
    obtain ⟨p', q', hν⟩ := exists_unbundleIso_inv_eq_of_isMerged h o'
      (eraseVertexColour M ι d o' X) he
    rw [hsplit, passIn_of_isMerged h o' X _ he]
    exact passIn_unbundle_of_true _ p' q' hν
      (by unfold unbundleColour; rw [isSecondHalf_edge_posDart h o' e]; rfl)
      (by unfold unbundleColour; rw [isSecondHalf_edge_faceStep h o' he]; rfl)
      (loopAt_of_ne (vert_ne_vert_of_isVertexErasure h _) A)
      (loopAt_of_eq (vert_faceStep_of_isMerged he) A)
      (loopAt_of_ne (vert_faceStep_faceStep_ne h he) A)
      (eraseVertexColour_of_isMerged_posDart h o' X he) p q _ _ _
  | false =>
    obtain ⟨p, q, hsplit⟩ := exists_eraseVertexLoopSplit_eq h ho (loopAt (M.vert d) A)
      (fun _ => 𝟙_ C) ha (unbundleColour h o' (eraseVertexColour M ι d o' X)) e _ rfl false he
    obtain ⟨p', hν⟩ := exists_unbundleIso_inv_eq_of_isMerged_eq_false h o'
      (eraseVertexColour M ι d o' X) he
    rw [hsplit, passIn_of_isMerged_eq_false h o' X _ he]
    exact passIn_unbundle_of_false _ p' hν p q _ _

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The morphism that contracts a loop around the erased vertex next to a unit strand and
bundles is `StringNet.passOut` of the pivotal evaluation of its colour. -/
theorem unbundle_eraseVertexLoopJoin_eq_passOut :
    eqToHom (congrArg (fun Z => eraseVertexColour M ι d o' Z e)
        (funext (loopColour_loopAt_unbundleColour_eq_halvesColour h ho A X))).symm ≫
      (eraseVertexLoopJoin h ho (loopAt (M.vert d) A) (fun _ => 𝟙_ C) ha
          (unbundleColour h o' (eraseVertexColour M ι d o' X)) e ≫
        (unitLoopIso o' (eraseVertexColour M ι d o'
          (unbundleColour h o' (eraseVertexColour M ι d o' X))) e).inv) ≫
        (unbundleIso h o' (eraseVertexColour M ι d o' X) e).hom =
      passOut h o' X
        (joinLeg (pivotalEvaluation A) (unitDual C) (X (firstHalf h o') ⊗ X (secondHalf h o'))
            (𝟙_ C) (𝟙_ C) ≫
          (unitDual C ◁ (ρ_ (X (firstHalf h o') ⊗ X (secondHalf h o'))).hom) ▷ 𝟙_ C) e := by
  cases he : isMerged M ι d (posDart M' o' e) with
  | true =>
    obtain ⟨p, q, hjoin⟩ := exists_eraseVertexLoopJoin_eq h ho (loopAt (M.vert d) A)
      (fun _ => 𝟙_ C) ha (unbundleColour h o' (eraseVertexColour M ι d o' X)) e _ rfl true he
    obtain ⟨p', q', hν⟩ := exists_unbundleIso_hom_eq_of_isMerged h o'
      (eraseVertexColour M ι d o' X) he
    rw [hjoin, passOut_of_isMerged h o' X _ he]
    exact passOut_unbundle_of_true _ p' q' hν
      (by unfold unbundleColour; rw [isSecondHalf_edge_posDart h o' e]; rfl)
      (by unfold unbundleColour; rw [isSecondHalf_edge_faceStep h o' he]; rfl)
      (loopAt_of_ne (vert_ne_vert_of_isVertexErasure h _) A)
      (loopAt_of_eq (vert_faceStep_of_isMerged he) A)
      (loopAt_of_ne (vert_faceStep_faceStep_ne h he) A)
      (eraseVertexColour_of_isMerged_posDart h o' X he) _ p q _ _
  | false =>
    obtain ⟨p, q, hjoin⟩ := exists_eraseVertexLoopJoin_eq h ho (loopAt (M.vert d) A)
      (fun _ => 𝟙_ C) ha (unbundleColour h o' (eraseVertexColour M ι d o' X)) e _ rfl false he
    obtain ⟨p', hν⟩ := exists_unbundleIso_hom_eq_of_isMerged_eq_false h o'
      (eraseVertexColour M ι d o' X) he
    rw [hjoin, passOut_of_isMerged_eq_false h o' X _ he]
    exact passOut_unbundle_of_false _ p' hν _ p q _

end Morphisms

/-- **The unbundled graph with a loop around the erased vertex.** For a coloured graph dual to
the old map, the class of the unbundled graph of the graph with the vertex erased, with a loop
coloured `A` added around the erased vertex, is the value of `StringNet.halvesMk` at the
morphisms that put the loop between the merged strand and a strand coloured by the unit
object, and that contract it again. -/
theorem loops_loopAt_unbundleNet_eq_halvesMk (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (A : C) (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    loops k M o base (loopAt (M.vert d) A)
        (unbundleNet k h ho hbase hbase'
          (eraseVertexNetOfCompatible k h ho hbase hbase' (mk k M o base X ψ))) =
      halvesMk k h ho hbase hbase' X
        (fun f => ψ (M.face (ι (base' f))) ≫ (wordIso h ho hbase X f).hom)
        ((unitDual C ⊗ (X (firstHalf h o') ⊗ X (secondHalf h o'))) ⊗ A)
        (((Aᘁ : C) ⊗ 𝟙_ C) ⊗ 𝟙_ C)
        ((unitDual C ◁ (ρ_ (X (firstHalf h o') ⊗ X (secondHalf h o'))).inv) ▷ 𝟙_ C ≫
          splitLeg (η_ A (Aᘁ : C)) (unitDual C) (X (firstHalf h o') ⊗ X (secondHalf h o'))
            (𝟙_ C) (𝟙_ C))
        (joinLeg (pivotalEvaluation A) (unitDual C) (X (firstHalf h o') ⊗ X (secondHalf h o'))
            (𝟙_ C) (𝟙_ C) ≫
          (unitDual C ◁ (ρ_ (X (firstHalf h o') ⊗ X (secondHalf h o'))).hom) ▷ 𝟙_ C) := by
  have ha : ∀ x : D', 𝟙_ C = loopAt (M.vert d) A (M.vert (ι x)) := fun x =>
    (loopAt_of_ne (vert_ne_vert_of_isVertexErasure h x) A).symm
  rw [unbundleNet_eraseVertexNetOfCompatible_mk, loops_mk_unbundle k h ho hbase hbase' _ ha,
      halvesMk_apply]
  refine (addVertexMk_congr_colour k h ho hbase hbase'
    (loopColour_loopAt_unbundleColour_eq_halvesColour h ho A X)
    (fun e => (unbundleIso h o' (eraseVertexColour M ι d o' X) e).inv ≫
      (unitLoopIso o' (eraseVertexColour M ι d o'
        (unbundleColour h o' (eraseVertexColour M ι d o' X))) e).hom ≫
      eraseVertexLoopSplit h ho (loopAt (M.vert d) A) (fun _ => 𝟙_ C) ha
        (unbundleColour h o' (eraseVertexColour M ι d o' X)) e)
    (fun e => (eraseVertexLoopJoin h ho (loopAt (M.vert d) A) (fun _ => 𝟙_ C) ha
        (unbundleColour h o' (eraseVertexColour M ι d o' X)) e ≫
      (unitLoopIso o' (eraseVertexColour M ι d o'
        (unbundleColour h o' (eraseVertexColour M ι d o' X))) e).inv) ≫
      (unbundleIso h o' (eraseVertexColour M ι d o' X) e).hom)
    (fun f => ψ (M.face (ι (base' f))) ≫ (wordIso h ho hbase X f).hom)).trans ?_
  congr 1
  · funext e
    exact unbundle_eraseVertexLoopSplit_eq_passIn h ho A ha X e
  · funext e
    exact unbundle_eraseVertexLoopJoin_eq_passOut h ho A ha X e

end Loops

end StringNet
