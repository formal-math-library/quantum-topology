/-
A strand passes through the erased vertex on an extended surface.
-/
import Canon.Lemmas.StringNet.ExtendedVertexNetLoop
import Canon.Lemmas.StringNet.LoopPassing
import Canon.Lemmas.StringNet.VertexPassingMorphisms
import Canon.Lemmas.StringNet.VertexPassingUnbundle

/-!
# A strand passes through the erased vertex on an extended surface

As on a closed surface (`StringNet.ker_eraseVertexNetOfCompatible_le_ker_plaquette`), the
operator `B_p` of a vertex `p` of valency two that is no marked point takes the same value on a
coloured graph of an extended surface and on the unbundled graph of its erasure: the loop of
`B_p` between the two strands across the merged edge passes to the other side of the second
strand.

## Main definitions and results

* `StringNet.extendedAddVertexMk`, `StringNet.extendedHalvesMk`: the graphs made from a graph
  with the vertex erased, with given morphisms on its strands.
* `StringNet.extendedHalvesMk_comp_tensorHom`: morphisms slide through the added vertex.
* `StringNet.ker_extendedEraseVertexNet_le_ker_extendedPlaquette`: the operator of the erased
  vertex kills the kernel of the map that erases it.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

section Add

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)}
  (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f)) (hbase' : ∀ f, M'.face (base' f) = f)
  (hY : ∀ f', Y (M.face (ι (base' f'))) = Y' f')

/-- The vertices, on the extended surface of the old decomposition, made from vertices `Ψ` of a
graph with the vertex erased by morphisms `u` on its legs. -/
noncomputable def extendedAddVertexWord (X : E → C) {W : E' → C}
    (u : ∀ x : D', leg M' o' W x ⟶ leg M' o' (eraseVertexColour M ι d o' X) x)
    (Ψ : ∀ f', discSource (Y' f') ⟶ boundaryWord M' o' base' W f') :
    ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f :=
  extendVertices h hbase' hY fun f' =>
    Ψ f' ≫ listMap u (walk M' (base' f')) ≫ (wordIso h ho hbase X f').inv

/-- The class of the coloured graph on the extended surface of the old decomposition made from
vertices `Ψ` of a graph with the vertex erased, with the pair of families of morphisms `β`, `γ`
on its strands. -/
noncomputable def extendedAddVertexMk (X : E → C) {W : E' → C}
    (β : ∀ e, W e ⟶ eraseVertexColour M ι d o' X e)
    (γ : ∀ e, eraseVertexColour M ι d o' X e ⟶ W e)
    (Ψ : ∀ f', discSource (Y' f') ⟶ boundaryWord M' o' base' W f') :
    extendedSpace k C M o base Y :=
  extendedMk k M o base Y X (extendedAddVertexWord h ho hbase hbase' hY X
    (fun x => signedMap (o'.1 x) (β (M'.edge x)) (γ (M'.edge x))) Ψ)

omit [MonoidalLinear k C] in
/-- The class of the graph with the vertices of `StringNet.extendedAddVertexWord` is additive in
the morphism on the leg across each dart. -/
theorem extendedMk_addVertexWord_add (X : E → C) {W : E' → C}
    {u u₁ u₂ : ∀ x : D', leg M' o' W x ⟶ leg M' o' (eraseVertexColour M ι d o' X) x}
    (Ψ : ∀ f', discSource (Y' f') ⟶ boundaryWord M' o' base' W f') (x₀ : D')
    (hne : ∀ x, x ≠ x₀ → u₁ x = u x ∧ u₂ x = u x) (h₀ : u x₀ = u₁ x₀ + u₂ x₀) :
    extendedMk k M o base Y X (extendedAddVertexWord h ho hbase hbase' hY X u Ψ) =
      extendedMk k M o base Y X (extendedAddVertexWord h ho hbase hbase' hY X u₁ Ψ) +
        extendedMk k M o base Y X (extendedAddVertexWord h ho hbase hbase' hY X u₂ Ψ) := by
  refine extendedMk_extendVertices_add k h hbase' hY (M'.face x₀) (fun f hf => ?_) ?_
  · have hx : ∀ x ∈ walk M' (base' f), x ≠ x₀ := fun x hx hxx => hf (by
      rw [← hxx, (mem_walk_base_iff M' hbase' f x).1 hx])
    rw [listMap_congr fun x hxm => (hne x (hx x hxm)).1,
      listMap_congr fun x hxm => (hne x (hx x hxm)).2]
    exact ⟨rfl, rfl⟩
  · rw [listMap_add_of_mem x₀ hne h₀ (nodup_walk M' _) ((mem_walk_base_iff M' hbase' _ _).2 rfl),
      Preadditive.add_comp, Preadditive.comp_add]

/-- The class of the graph with the vertices of `StringNet.extendedAddVertexWord` is homogeneous
in the morphism on the leg across each dart. -/
theorem extendedMk_addVertexWord_smul (X : E → C) {W : E' → C}
    {u u₁ : ∀ x : D', leg M' o' W x ⟶ leg M' o' (eraseVertexColour M ι d o' X) x}
    (Ψ : ∀ f', discSource (Y' f') ⟶ boundaryWord M' o' base' W f') (x₀ : D') (c : k)
    (hne : ∀ x, x ≠ x₀ → u₁ x = u x) (h₀ : u x₀ = c • u₁ x₀) :
    extendedMk k M o base Y X (extendedAddVertexWord h ho hbase hbase' hY X u Ψ) =
      c • extendedMk k M o base Y X (extendedAddVertexWord h ho hbase hbase' hY X u₁ Ψ) := by
  refine extendedMk_extendVertices_smul k h hbase' hY (M'.face x₀) c (fun f hf => ?_) ?_
  · have hx : ∀ x ∈ walk M' (base' f), x ≠ x₀ := fun x hx hxx => hf (by
      rw [← hxx, (mem_walk_base_iff M' hbase' f x).1 hx])
    rw [listMap_congr fun x hxm => hne x (hx x hxm)]
  · rw [listMap_smul_of_mem x₀ c hne h₀ (nodup_walk M' _)
        ((mem_walk_base_iff M' hbase' _ _).2 rfl),
      Linear.smul_comp, Linear.comp_smul]

omit [MonoidalLinear k C] in
/-- The graph of `StringNet.extendedAddVertexMk` is additive in the first morphism on each
strand. -/
theorem extendedAddVertexMk_add_left (X : E → C) {W : E' → C}
    {β β₁ β₂ : ∀ e, W e ⟶ eraseVertexColour M ι d o' X e}
    (γ : ∀ e, eraseVertexColour M ι d o' X e ⟶ W e)
    (Ψ : ∀ f', discSource (Y' f') ⟶ boundaryWord M' o' base' W f') (e₀ : E')
    (hne : ∀ e, e ≠ e₀ → β₁ e = β e ∧ β₂ e = β e) (h₀ : β e₀ = β₁ e₀ + β₂ e₀) :
    extendedAddVertexMk k h ho hbase hbase' hY X β γ Ψ =
      extendedAddVertexMk k h ho hbase hbase' hY X β₁ γ Ψ +
        extendedAddVertexMk k h ho hbase hbase' hY X β₂ γ Ψ := by
  obtain ⟨x₀, rfl, hs⟩ := exists_edge_eq_and_sign M' o' e₀ true
  refine extendedMk_addVertexWord_add k h ho hbase hbase' hY X Ψ x₀ (fun x hx => ?_) ?_
  · by_cases he : M'.edge x = M'.edge x₀
    · have hsx : o'.1 x = false := by rw [sign_eq_not_of_edge_eq M' o' he hx, hs]; rfl
      exact ⟨signedMap_congr_left hsx _ _ _, signedMap_congr_left hsx _ _ _⟩
    · rw [(hne _ he).1, (hne _ he).2]
      exact ⟨rfl, rfl⟩
  · rw [h₀]
    exact signedMap_add_left hs _ _ _

/-- The graph of `StringNet.extendedAddVertexMk` is homogeneous in the first morphism on each
strand. -/
theorem extendedAddVertexMk_smul_left (X : E → C) {W : E' → C}
    {β β₁ : ∀ e, W e ⟶ eraseVertexColour M ι d o' X e}
    (γ : ∀ e, eraseVertexColour M ι d o' X e ⟶ W e)
    (Ψ : ∀ f', discSource (Y' f') ⟶ boundaryWord M' o' base' W f') (e₀ : E') (c : k)
    (hne : ∀ e, e ≠ e₀ → β₁ e = β e) (h₀ : β e₀ = c • β₁ e₀) :
    extendedAddVertexMk k h ho hbase hbase' hY X β γ Ψ =
      c • extendedAddVertexMk k h ho hbase hbase' hY X β₁ γ Ψ := by
  obtain ⟨x₀, rfl, hs⟩ := exists_edge_eq_and_sign M' o' e₀ true
  refine extendedMk_addVertexWord_smul k h ho hbase hbase' hY X Ψ x₀ c (fun x hx => ?_) ?_
  · by_cases he : M'.edge x = M'.edge x₀
    · have hsx : o'.1 x = false := by rw [sign_eq_not_of_edge_eq M' o' he hx, hs]; rfl
      exact signedMap_congr_left hsx _ _ _
    · rw [hne _ he]
  · rw [h₀]
    exact signedMap_smul_left hs c _ _

omit [MonoidalLinear k C] in
/-- The graph of `StringNet.extendedAddVertexMk` is additive in the second morphism on each
strand. -/
theorem extendedAddVertexMk_add_right (X : E → C) {W : E' → C}
    (β : ∀ e, W e ⟶ eraseVertexColour M ι d o' X e)
    {γ γ₁ γ₂ : ∀ e, eraseVertexColour M ι d o' X e ⟶ W e}
    (Ψ : ∀ f', discSource (Y' f') ⟶ boundaryWord M' o' base' W f') (e₀ : E')
    (hne : ∀ e, e ≠ e₀ → γ₁ e = γ e ∧ γ₂ e = γ e) (h₀ : γ e₀ = γ₁ e₀ + γ₂ e₀) :
    extendedAddVertexMk k h ho hbase hbase' hY X β γ Ψ =
      extendedAddVertexMk k h ho hbase hbase' hY X β γ₁ Ψ +
        extendedAddVertexMk k h ho hbase hbase' hY X β γ₂ Ψ := by
  obtain ⟨x₀, rfl, hs⟩ := exists_edge_eq_and_sign M' o' e₀ false
  refine extendedMk_addVertexWord_add k h ho hbase hbase' hY X Ψ x₀ (fun x hx => ?_) ?_
  · by_cases he : M'.edge x = M'.edge x₀
    · have hsx : o'.1 x = true := by rw [sign_eq_not_of_edge_eq M' o' he hx, hs]; rfl
      exact ⟨signedMap_congr_right hsx _ _ _, signedMap_congr_right hsx _ _ _⟩
    · rw [(hne _ he).1, (hne _ he).2]
      exact ⟨rfl, rfl⟩
  · rw [h₀]
    exact signedMap_add_right hs _ _ _

/-- The graph of `StringNet.extendedAddVertexMk` is homogeneous in the second morphism on each
strand. -/
theorem extendedAddVertexMk_smul_right (X : E → C) {W : E' → C}
    (β : ∀ e, W e ⟶ eraseVertexColour M ι d o' X e)
    {γ γ₁ : ∀ e, eraseVertexColour M ι d o' X e ⟶ W e}
    (Ψ : ∀ f', discSource (Y' f') ⟶ boundaryWord M' o' base' W f') (e₀ : E') (c : k)
    (hne : ∀ e, e ≠ e₀ → γ₁ e = γ e) (h₀ : γ e₀ = c • γ₁ e₀) :
    extendedAddVertexMk k h ho hbase hbase' hY X β γ Ψ =
      c • extendedAddVertexMk k h ho hbase hbase' hY X β γ₁ Ψ := by
  obtain ⟨x₀, rfl, hs⟩ := exists_edge_eq_and_sign M' o' e₀ false
  refine extendedMk_addVertexWord_smul k h ho hbase hbase' hY X Ψ x₀ c (fun x hx => ?_) ?_
  · by_cases he : M'.edge x = M'.edge x₀
    · have hsx : o'.1 x = true := by rw [sign_eq_not_of_edge_eq M' o' he hx, hs]; rfl
      exact signedMap_congr_right hsx _ _ _
    · rw [hne _ he]
  · rw [h₀]
    exact signedMap_smul_right hs c _ _

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The graph of `StringNet.extendedAddVertexMk` for two families of colours that are equal. -/
theorem extendedAddVertexMk_congr_colour {X X₂ : E → C} (hX : ∀ e, X e = X₂ e) {W : E' → C}
    (β : ∀ e, W e ⟶ eraseVertexColour M ι d o' X e)
    (γ : ∀ e, eraseVertexColour M ι d o' X e ⟶ W e)
    (Ψ : ∀ f', discSource (Y' f') ⟶ boundaryWord M' o' base' W f') :
    extendedAddVertexMk k h ho hbase hbase' hY X β γ Ψ =
      extendedAddVertexMk k h ho hbase hbase' hY X₂
        (fun e => β e ≫
          eqToHom (congrArg (fun Z => eraseVertexColour M ι d o' Z e) (funext hX)))
        (fun e => eqToHom (congrArg (fun Z => eraseVertexColour M ι d o' Z e) (funext hX)).symm ≫
          γ e) Ψ := by
  obtain rfl : X = X₂ := funext hX
  simp

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **Morphisms on the strands slide through the added vertex.** -/
theorem extendedAddVertexMk_slide {X X₂ : E → C} (g : ∀ e, X e ⟶ X₂ e) {W : E' → C}
    (β : ∀ e, W e ⟶ eraseVertexColour M ι d o' X e)
    (γ : ∀ e, eraseVertexColour M ι d o' X₂ e ⟶ W e)
    (Ψ : ∀ f', discSource (Y' f') ⟶ boundaryWord M' o' base' W f') :
    extendedAddVertexMk k h ho hbase hbase' hY X β
        (fun e => eraseVertexHom M ι d o' g e ≫ γ e) Ψ =
      extendedAddVertexMk k h ho hbase hbase' hY X₂
        (fun e => β e ≫ eraseVertexHom M ι d o' g e) γ Ψ := by
  have key := extendedMk_addVertex_slide k h ho hbase hbase' hY g (fun e => 𝟙 (W e)) β
    (fun e => eraseVertexHom M ι d o' g e ≫ γ e) (fun e => β e ≫ eraseVertexHom M ι d o' g e) γ
    (fun e => (Category.id_comp _).symm) (fun e => Category.comp_id _)
    (fun f' => Ψ f' ≫ listMap (fun x => signedToMixed (o'.1 x) (W (M'.edge x)))
      (walk M' (base' f')))
  have hs : ∀ (s : Bool) (A : C), signedToMixed s A ≫ toSource s (𝟙 A) = 𝟙 (signed s A) := by
    intro s A
    cases s
    · exact (Category.id_comp _).trans rightAdjointMate_id
    · exact Category.id_comp _
  have ht : ∀ (s : Bool) (A : C), signedToMixed s A ≫ toTarget s (𝟙 A) = 𝟙 (signed s A) := by
    intro s A
    cases s
    · exact Category.id_comp _
    · exact Category.id_comp _
  simp only [Category.assoc, ← Category.assoc (listMap _ _) (listMap _ _), ← listMap_comp, hs, ht,
    Category.id_comp] at key
  exact key

/-- The class of the coloured graph with given colours on the two halves of the merged edge on
an extended surface, as a bilinear map of the morphisms on the merged strand. -/
noncomputable def extendedHalvesMk (X : E → C)
    (Ψ : ∀ f', discSource (Y' f') ⟶ boundaryWord M' o' base' (eraseVertexColour M ι d o' X) f')
    (Y₁ Y₂ : C) :
    ((unitDual C ⊗ (X (firstHalf h o') ⊗ X (secondHalf h o'))) ⊗ 𝟙_ C ⟶ Y₁ ⊗ Y₂) →ₗ[k]
      (Y₁ ⊗ Y₂ ⟶ (unitDual C ⊗ (X (firstHalf h o') ⊗ X (secondHalf h o'))) ⊗ 𝟙_ C) →ₗ[k]
        extendedSpace k C M o base Y :=
  LinearMap.mk₂ k
    (fun ex co => extendedAddVertexMk k h ho hbase hbase' hY (halvesColour h o' X Y₁ Y₂)
      (passIn h o' X ex) (passOut h o' X co) Ψ)
    (fun ex ex' co => extendedAddVertexMk_add_left k h ho hbase hbase' hY _ _ Ψ
      (h.edgeMap (M.edge d))
      (fun e he => ⟨passIn_eq_of_ne h o' X _ _ he, passIn_eq_of_ne h o' X _ _ he⟩) (by
        rw [passIn_of_isMerged h o' X _ (isMerged_posDart_edgeMap h o'),
          passIn_of_isMerged h o' X ex (isMerged_posDart_edgeMap h o'),
          passIn_of_isMerged h o' X ex' (isMerged_posDart_edgeMap h o')]
        simp only [Preadditive.add_comp, Preadditive.comp_add]))
    (fun c ex co => extendedAddVertexMk_smul_left k h ho hbase hbase' hY _ _ Ψ
      (h.edgeMap (M.edge d)) c
      (fun e he => passIn_eq_of_ne h o' X _ _ he) (by
        rw [passIn_of_isMerged h o' X _ (isMerged_posDart_edgeMap h o'),
          passIn_of_isMerged h o' X ex (isMerged_posDart_edgeMap h o')]
        simp only [Linear.smul_comp, Linear.comp_smul]))
    (fun ex co co' => extendedAddVertexMk_add_right k h ho hbase hbase' hY _ _ Ψ
      (h.edgeMap (M.edge d))
      (fun e he => ⟨passOut_eq_of_ne h o' X _ _ he, passOut_eq_of_ne h o' X _ _ he⟩) (by
        rw [passOut_of_isMerged h o' X _ (isMerged_posDart_edgeMap h o'),
          passOut_of_isMerged h o' X co (isMerged_posDart_edgeMap h o'),
          passOut_of_isMerged h o' X co' (isMerged_posDart_edgeMap h o')]
        simp only [Preadditive.add_comp, Preadditive.comp_add]))
    (fun c ex co => extendedAddVertexMk_smul_right k h ho hbase hbase' hY _ _ Ψ
      (h.edgeMap (M.edge d)) c
      (fun e he => passOut_eq_of_ne h o' X _ _ he) (by
        rw [passOut_of_isMerged h o' X _ (isMerged_posDart_edgeMap h o'),
          passOut_of_isMerged h o' X co (isMerged_posDart_edgeMap h o')]
        simp only [Linear.smul_comp, Linear.comp_smul]))

/-- Tensor products of two morphisms on the two halves of the merged edge move from the first
argument of `StringNet.extendedHalvesMk` to the second. -/
theorem extendedHalvesMk_comp_tensorHom (X : E → C)
    (Ψ : ∀ f', discSource (Y' f') ⟶ boundaryWord M' o' base' (eraseVertexColour M ι d o' X) f')
    {Y₁ Y₂ Y₁' Y₂' : C} (g₁ : Y₁' ⟶ Y₁) (g₂ : Y₂' ⟶ Y₂)
    (ex : (unitDual C ⊗ (X (firstHalf h o') ⊗ X (secondHalf h o'))) ⊗ 𝟙_ C ⟶ Y₁' ⊗ Y₂')
    (co : Y₁ ⊗ Y₂ ⟶ (unitDual C ⊗ (X (firstHalf h o') ⊗ X (secondHalf h o'))) ⊗ 𝟙_ C) :
    extendedHalvesMk k h ho hbase hbase' hY X Ψ Y₁ Y₂ (ex ≫ (g₁ ⊗ₘ g₂)) co =
      extendedHalvesMk k h ho hbase hbase' hY X Ψ Y₁' Y₂' ex ((g₁ ⊗ₘ g₂) ≫ co) := by
  have key := extendedAddVertexMk_slide k h ho hbase hbase' hY (halvesHom h o' X g₁ g₂)
    (passIn h o' X ex) (passOut h o' X co) Ψ
  have e1 : (fun e => passIn h o' X ex e ≫
      eraseVertexHom M ι d o' (halvesHom h o' X g₁ g₂) e) = passIn h o' X (ex ≫ (g₁ ⊗ₘ g₂)) :=
    funext fun e => passIn_comp_eraseVertexHom_halvesHom h o' X g₁ g₂ ex e
  have e2 : (fun e => eraseVertexHom M ι d o' (halvesHom h o' X g₁ g₂) e ≫
      passOut h o' X co e) = passOut h o' X ((g₁ ⊗ₘ g₂) ≫ co) :=
    funext fun e => eraseVertexHom_halvesHom_comp_passOut h o' X g₁ g₂ co e
  rw [e1, e2] at key
  exact key.symm

end Add

section Loops

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)}
  (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f)) (hbase' : ∀ f, M'.face (base' f) = f)
  (hY : ∀ f', Y (M.face (ι (base' f'))) = Y' f')

/-- **Loops on a graph of an extended surface, in terms of the graph with a vertex erased**,
for loops coloured by the unit object away from the erased vertex. -/
theorem extendedLoops_mk_eq_extendedAddVertexMk (a : V → C)
    (ha : ∀ x : D', 𝟙_ C = a (M.vert (ι x))) (X : E → C)
    (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f) :
    extendedLoops k M o base Y a (extendedMk k M o base Y X ψ) =
      extendedAddVertexMk k h ho hbase hbase' hY (loopColour o a X)
        (fun e => (unitLoopIso o' (eraseVertexColour M ι d o' X) e).hom ≫
          eraseVertexLoopSplit h ho a (fun _ => 𝟙_ C) ha X e)
        (fun e => eraseVertexLoopJoin h ho a (fun _ => 𝟙_ C) ha X e ≫
          (unitLoopIso o' (eraseVertexColour M ι d o' X) e).inv)
        (fun f' => restrictVertices hY ψ f' ≫ (wordIso h ho hbase X f').hom) := by
  rw [extendedLoops_mk]
  refine congrArg (extendedMk k M o base Y (loopColour o a X))
    (restrictVertices_injective h hbase' hY (funext fun f' => ?_))
  rw [extendedAddVertexWord, restrictVertices_extendVertices, ← Category.assoc, Iso.eq_comp_inv]
  simp only [restrictVertices, eqToHom_comp_extendedCornerVertex _ _ _ _ _ _ (hY f').symm,
    extendedCornerVertex_comp_wordIso h ho hbase a (fun _ => 𝟙_ C) ha,
    extendedCornerVertex_unit_eq, Category.assoc, ← listMap_comp, signedMap_comp]

/-- **A loop around the erased vertex runs between the two halves of the merged strand.** -/
theorem extendedLoops_loopAt_mk_eq_extendedHalvesMk (A : C) (X : E → C)
    (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f) :
    extendedLoops k M o base Y (loopAt (M.vert d) A) (extendedMk k M o base Y X ψ) =
      extendedHalvesMk k h ho hbase hbase' hY X
        (fun f' => restrictVertices hY ψ f' ≫ (wordIso h ho hbase X f').hom)
        ((unitDual C ⊗ X (firstHalf h o')) ⊗ A) (((Aᘁ : C) ⊗ X (secondHalf h o')) ⊗ 𝟙_ C)
        (splitLeg (η_ A (Aᘁ : C)) (unitDual C) (X (firstHalf h o')) (X (secondHalf h o'))
          (𝟙_ C))
        (joinLeg (pivotalEvaluation A) (unitDual C) (X (firstHalf h o')) (X (secondHalf h o'))
          (𝟙_ C)) := by
  have ha : ∀ x : D', 𝟙_ C = loopAt (M.vert d) A (M.vert (ι x)) :=
    fun x => (loopAt_of_ne (vert_ne_vert_of_isVertexErasure h x) A).symm
  rw [extendedLoops_mk_eq_extendedAddVertexMk k h ho hbase hbase' hY _ ha X ψ,
    extendedAddVertexMk_congr_colour k h ho hbase hbase' hY
      (loopColour_loopAt_eq_halvesColour h ho A X)]
  simp only [eraseVertexLoopSplit_loopAt_eq_passIn, eraseVertexLoopJoin_loopAt_eq_passOut]
  rfl

/-- **The unbundled graph with a loop around the erased vertex on an extended surface.** -/
theorem extendedLoops_loopAt_unbundleNet_eq_extendedHalvesMk (A : C) (X : E → C)
    (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f) :
    extendedLoops k M o base Y (loopAt (M.vert d) A)
        (extendedUnbundleNet k h ho hbase hbase' hY
          (extendedEraseVertexNet k h ho hbase hbase' hY (extendedMk k M o base Y X ψ))) =
      extendedHalvesMk k h ho hbase hbase' hY X
        (fun f' => restrictVertices hY ψ f' ≫ (wordIso h ho hbase X f').hom)
        ((unitDual C ⊗ (X (firstHalf h o') ⊗ X (secondHalf h o'))) ⊗ A)
        (((Aᘁ : C) ⊗ 𝟙_ C) ⊗ 𝟙_ C)
        ((unitDual C ◁ (ρ_ (X (firstHalf h o') ⊗ X (secondHalf h o'))).inv) ▷ 𝟙_ C ≫
          splitLeg (η_ A (Aᘁ : C)) (unitDual C) (X (firstHalf h o') ⊗ X (secondHalf h o'))
            (𝟙_ C) (𝟙_ C))
        (joinLeg (pivotalEvaluation A) (unitDual C) (X (firstHalf h o') ⊗ X (secondHalf h o'))
            (𝟙_ C) (𝟙_ C) ≫
          (unitDual C ◁ (ρ_ (X (firstHalf h o') ⊗ X (secondHalf h o'))).hom) ▷ 𝟙_ C) := by
  have ha : ∀ x : D', 𝟙_ C = loopAt (M.vert d) A (M.vert (ι x)) :=
    fun x => (loopAt_of_ne (vert_ne_vert_of_isVertexErasure h x) A).symm
  rw [extendedEraseVertexNet_mk, extendedUnbundleNet_mk,
    extendedLoops_mk_eq_extendedAddVertexMk k h ho hbase hbase' hY _ ha]
  let U := eraseVertexColour M ι d o' X
  have hmove : extendedAddVertexMk k h ho hbase hbase' hY
        (loopColour o (loopAt (M.vert d) A) (unbundleColour h o' U))
        (fun e => (unitLoopIso o' (eraseVertexColour M ι d o' (unbundleColour h o' U)) e).hom ≫
          eraseVertexLoopSplit h ho (loopAt (M.vert d) A) (fun _ => 𝟙_ C) ha
            (unbundleColour h o' U) e)
        (fun e => eraseVertexLoopJoin h ho (loopAt (M.vert d) A) (fun _ => 𝟙_ C) ha
            (unbundleColour h o' U) e ≫
          (unitLoopIso o' (eraseVertexColour M ι d o' (unbundleColour h o' U)) e).inv)
        (fun f' => restrictVertices hY (extendedUnbundleVertex h ho hbase hbase' hY U
            fun f' => restrictVertices hY ψ f' ≫ (wordIso h ho hbase X f').hom) f' ≫
          (wordIso h ho hbase (unbundleColour h o' U) f').hom) =
      extendedAddVertexMk k h ho hbase hbase' hY
        (loopColour o (loopAt (M.vert d) A) (unbundleColour h o' U))
        (fun e => (unbundleIso h o' U e).inv ≫
          (unitLoopIso o' (eraseVertexColour M ι d o' (unbundleColour h o' U)) e).hom ≫
          eraseVertexLoopSplit h ho (loopAt (M.vert d) A) (fun _ => 𝟙_ C) ha
            (unbundleColour h o' U) e)
        (fun e => (eraseVertexLoopJoin h ho (loopAt (M.vert d) A) (fun _ => 𝟙_ C) ha
            (unbundleColour h o' U) e ≫
          (unitLoopIso o' (eraseVertexColour M ι d o' (unbundleColour h o' U)) e).inv) ≫
          (unbundleIso h o' U e).hom)
        (fun f' => restrictVertices hY ψ f' ≫ (wordIso h ho hbase X f').hom) := by
    refine congrArg (extendedMk k M o base Y _)
      (congrArg (extendVertices h hbase' hY) (funext fun f' => ?_))
    simp only [extendedUnbundleVertex, restrictVertices_extendVertices, Category.assoc,
      Iso.inv_hom_id_assoc, ← Category.assoc (listMap _ _) (listMap _ _), ← listMap_comp,
      signedMap_comp]
  refine hmove.trans ?_
  rw [extendedAddVertexMk_congr_colour k h ho hbase hbase' hY
    (loopColour_loopAt_unbundleColour_eq_halvesColour h ho A X)]
  simp only [U, unbundle_eraseVertexLoopSplit_eq_passIn, unbundle_eraseVertexLoopJoin_eq_passOut]
  rfl

end Loops

section Plaquette

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)}

/-- **A strand passes through the erased vertex on an extended surface.** The operator `B_p` of
the erased vertex `p` kills the kernel of the map that bundles the strands at it. -/
theorem ker_extendedEraseVertexNet_le_ker_extendedPlaquette (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (hY : ∀ f', Y (M.face (ι (base' f'))) = Y' f') :
    LinearMap.ker (extendedEraseVertexNet (C := C) k h ho hbase hbase' hY) ≤
      LinearMap.ker (extendedPlaquette k M o base Y (M.vert d)) := by
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hB : extendedPlaquette k (C := C) M o base Y (M.vert d) =
      (extendedPlaquette k M o base Y (M.vert d) ∘ₗ
          extendedUnbundleNet k h ho hbase hbase' hY) ∘ₗ
        extendedEraseVertexNet k h ho hbase hbase' hY := by
    refine extendedHom_ext fun X ψ => ?_
    have key := sum_scalarDim_smul_splitLeg_eq_sum_splitLeg_unit_right k ‹IsFusion k C›
      (unitDual C) (X (firstHalf h o')) (X (secondHalf h o')) (𝟙_ C)
      (extendedHalvesMk k h ho hbase hbase' hY X
        (fun f' => restrictVertices hY ψ f' ≫ (wordIso h ho hbase X f').hom))
      (fun g₁ g₂ ex co => extendedHalvesMk_comp_tensorHom k h ho hbase hbase' hY X _ g₁ g₂ ex co)
    simp only [extendedPlaquette, LinearMap.comp_apply, LinearMap.smul_apply,
      finsum_eq_sum_of_fintype, LinearMap.sum_apply]
    congr 1
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      (key.trans (Finset.sum_congr rfl fun j _ => ?_))
    · rw [extendedLoops_loopAt_mk_eq_extendedHalvesMk k h ho hbase hbase' hY i.out X ψ]
    · rw [extendedLoops_loopAt_unbundleNet_eq_extendedHalvesMk k h ho hbase hbase' hY j.out X ψ]
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [hB, LinearMap.comp_apply, hx, map_zero]

end Plaquette

end StringNet
