import Canon.Lemmas.StringNet.Project
import Canon.Lemmas.StringNet.VertexNet

/-!
# Coloured graphs of a cell decomposition from those of the decomposition with a vertex erased

A coloured graph dual to a cell decomposition `M` is determined by its colours and by the
vertices of the graph dual to the decomposition `M'` with a vertex of valency two erased: the
legs of the vertices of the two graphs correspond under `StringNet.wordIso`. This file writes
the classes of coloured graphs dual to `M` in this form, with a pair of families of morphisms
on the strands of the graph dual to `M'`, and proves that morphisms on the strands of the graph
dual to `M` slide from the first family to the second.

## Main definitions and results

* `StringNet.addVertexMk`: the class of the coloured graph dual to `M` with given colours whose
  vertices are those of a coloured graph dual to `M'`, with a pair of families of morphisms on
  its strands.
* `StringNet.addVertexMk_slide`: the slide of a family of morphisms on the strands.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Sign

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A pair of morphisms `β : W ⟶ X` and `γ : Y ⟶ W` acting on a signed strand of colour `W`
towards a strand on which morphisms `X ⟶ Y` act from either end, read at the end with colour
`X`, is the action of the pair `β`, `g ≫ γ`. -/
theorem signedToMixed_mixedMap_toSource (s : Bool) {W X Y : C} (β : W ⟶ X)
    (γ : Y ⟶ W) (g : X ⟶ Y) :
    signedToMixed s W ≫ mixedMap s β γ ≫ toSource s g = signedMap s β (g ≫ γ) := by
  cases s
  · exact (Category.id_comp _).trans comp_rightAdjointMate.symm
  · exact (Category.id_comp _).trans (Category.comp_id _)

/-- A pair of morphisms `β : W ⟶ X` and `γ : Y ⟶ W` acting on a signed strand of colour `W`
towards a strand on which morphisms `X ⟶ Y` act from either end, read at the end with colour
`Y`, is the action of the pair `β ≫ g`, `γ`. -/
theorem signedToMixed_mixedMap_toTarget (s : Bool) {W X Y : C} (β : W ⟶ X)
    (γ : Y ⟶ W) (g : X ⟶ Y) :
    signedToMixed s W ≫ mixedMap s β γ ≫ toTarget s g = signedMap s (β ≫ g) γ := by
  cases s
  · exact (Category.id_comp _).trans (Category.comp_id _)
  · exact Category.id_comp _

/-- On a strand of sign `false` the action of a pair of morphisms does not depend on the
first morphism. -/
theorem signedMap_congr_left {s : Bool} (hs : s = false) {X Y : C} (β β' : X ⟶ Y) (γ : Y ⟶ X) :
    signedMap s β γ = signedMap s β' γ := by
  subst hs
  rfl

/-- On a strand of sign `true` the action of a pair of morphisms does not depend on the
second morphism. -/
theorem signedMap_congr_right {s : Bool} (hs : s = true) {X Y : C} (β : X ⟶ Y) (γ γ' : Y ⟶ X) :
    signedMap s β γ = signedMap s β γ' := by
  subst hs
  rfl

variable [Preadditive C]

/-- On a strand of sign `true` the action of a pair of morphisms is additive in the first
morphism. -/
theorem signedMap_add_left {s : Bool} (hs : s = true) {X Y : C} (β β' : X ⟶ Y) (γ : Y ⟶ X) :
    signedMap s (β + β') γ = signedMap s β γ + signedMap s β' γ := by
  subst hs
  rfl

/-- On a strand of sign `false` the action of a pair of morphisms is additive in the second
morphism. -/
theorem signedMap_add_right [MonoidalPreadditive C] {s : Bool} (hs : s = false) {X Y : C}
    (β : X ⟶ Y) (γ γ' : Y ⟶ X) :
    signedMap s β (γ + γ') = signedMap s β γ + signedMap s β γ' := by
  subst hs
  exact rightAdjointMate_add γ γ'

variable {k : Type w} [Semiring k] [Linear k C]

/-- On a strand of sign `true` the action of a pair of morphisms is homogeneous in the first
morphism. -/
theorem signedMap_smul_left {s : Bool} (hs : s = true) {X Y : C} (c : k) (β : X ⟶ Y)
    (γ : Y ⟶ X) : signedMap s (c • β) γ = c • signedMap s β γ := by
  subst hs
  rfl

/-- On a strand of sign `false` the action of a pair of morphisms is homogeneous in the second
morphism. -/
theorem signedMap_smul_right [MonoidalPreadditive C] [MonoidalLinear k C] {s : Bool}
    (hs : s = false) {X Y : C} (c : k) (β : X ⟶ Y) (γ : Y ⟶ X) :
    signedMap s β (c • γ) = c • signedMap s β γ := by
  subst hs
  exact rightAdjointMate_smul k c γ

end Sign

section Add

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f)) (hbase' : ∀ f, M'.face (base' f) = f)

omit [Preadditive C] [Linear k C] in
/-- The vertices of the coloured graph dual to `M` with the colours `X` whose erasure has the
vertices `Ψ` composed with the morphisms `u` on their legs. -/
noncomputable def addVertexWord (X : E → C) {W : E' → C}
    (u : ∀ x : D', leg M' o' W x ⟶ leg M' o' (eraseVertexColour M ι d o' X) x)
    (Ψ : ∀ f : F', 𝟙_ C ⟶ boundaryWord M' o' base' W f) :
    ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f :=
  Equiv.piCongrLeft (fun f : F => (𝟙_ C ⟶ boundaryWord M o base X f)) (firstSideFace h hbase')
    (fun f => Ψ f ≫ listMap u (walk M' (base' f)) ≫ (wordIso h ho hbase X f).inv)

omit [Preadditive C] [Linear k C] in
omit [PivotalCategoryB C] in
/-- The vertex of `StringNet.addVertexWord` in the face of a first side of the new map. -/
theorem addVertexWord_apply (X : E → C) {W : E' → C}
    (u : ∀ x : D', leg M' o' W x ⟶ leg M' o' (eraseVertexColour M ι d o' X) x)
    (Ψ : ∀ f : F', 𝟙_ C ⟶ boundaryWord M' o' base' W f) (f : F') :
    addVertexWord h ho hbase hbase' X u Ψ (M.face (ι (base' f))) =
      Ψ f ≫ listMap u (walk M' (base' f)) ≫ (wordIso h ho hbase X f).inv :=
  Equiv.piCongrLeft_apply_apply (fun f : F => (𝟙_ C ⟶ boundaryWord M o base X f))
    (firstSideFace h hbase') _ f

/-- The class of the coloured graph dual to `M` with the colours `X` whose erasure has the
vertices `Ψ`, with the pair of families of morphisms `β`, `γ` on its strands: `β` at the
positive ends and the duals of `γ` at the negative ends. -/
noncomputable def addVertexMk (X : E → C) {W : E' → C}
    (β : ∀ e, W e ⟶ eraseVertexColour M ι d o' X e)
    (γ : ∀ e, eraseVertexColour M ι d o' X e ⟶ W e)
    (Ψ : ∀ f : F', 𝟙_ C ⟶ boundaryWord M' o' base' W f) : space k C M o base :=
  mk k M o base X (addVertexWord h ho hbase hbase' X
    (fun x => signedMap (o'.1 x) (β (M'.edge x)) (γ (M'.edge x))) Ψ)

/-- **Morphisms on the strands slide through the added vertex.** A family of morphisms
`g e : X e ⟶ Y e` on the strands of the graphs dual to `M` may be taken from the second family
of morphisms of `StringNet.addVertexMk` to the first: on the strand across the merged edge it
acts by the tensor product of the morphisms on the two strands. -/
theorem addVertexMk_slide {X Y : E → C} (g : ∀ e, X e ⟶ Y e) {W : E' → C}
    (β : ∀ e, W e ⟶ eraseVertexColour M ι d o' X e)
    (γ : ∀ e, eraseVertexColour M ι d o' Y e ⟶ W e)
    (Ψ : ∀ f : F', 𝟙_ C ⟶ boundaryWord M' o' base' W f) :
    addVertexMk k h ho hbase hbase' X β (fun e => eraseVertexHom M ι d o' g e ≫ γ e) Ψ =
      addVertexMk k h ho hbase hbase' Y (fun e => β e ≫ eraseVertexHom M ι d o' g e) γ Ψ := by
  let ψ : ∀ f : F, 𝟙_ C ⟶
      listObj (fun y => mixed (o.1 y) (X (M.edge y)) (Y (M.edge y))) (walk M (base f)) :=
    Equiv.piCongrLeft (fun f : F => (𝟙_ C ⟶
        listObj (fun y => mixed (o.1 y) (X (M.edge y)) (Y (M.edge y))) (walk M (base f))))
      (firstSideFace h hbase')
      (fun f => Ψ f ≫ listMap (fun x => signedToMixed (o'.1 x) (W (M'.edge x)) ≫
          mixedMap (o'.1 x) (β (M'.edge x)) (γ (M'.edge x))) (walk M' (base' f)) ≫
        (mixedWordIso X Y h ho hbase f).inv)
  have hψ : ∀ f : F', ψ (M.face (ι (base' f))) =
      Ψ f ≫ listMap (fun x => signedToMixed (o'.1 x) (W (M'.edge x)) ≫
          mixedMap (o'.1 x) (β (M'.edge x)) (γ (M'.edge x))) (walk M' (base' f)) ≫
        (mixedWordIso X Y h ho hbase f).inv := fun f =>
    Equiv.piCongrLeft_apply_apply (fun f : F => (𝟙_ C ⟶
        listObj (fun y => mixed (o.1 y) (X (M.edge y)) (Y (M.edge y))) (walk M (base f))))
      (firstSideFace h hbase') _ f
  have key := mk_slide (k := k) (M := M) (o := o) (base := base) g ψ
  have e1 : (fun f => ψ f ≫ listMap (fun y => toSource (o.1 y) (g (M.edge y)))
        (walk M (base f))) =
      addVertexWord h ho hbase hbase' X (fun x => signedMap (o'.1 x) (β (M'.edge x))
        (eraseVertexHom M ι d o' g (M'.edge x) ≫ γ (M'.edge x))) Ψ := by
    funext f
    obtain ⟨f, rfl⟩ := (firstSideFace h hbase').surjective f
    refine Eq.trans ?_ (addVertexWord_apply h ho hbase hbase' X _ Ψ f).symm
    have h1 : (mixedWordIso X Y h ho hbase f).inv ≫
        listMap (fun y => toSource (o.1 y) (g (M.edge y)))
          (walk M (base (M.face (ι (base' f))))) =
        listMap (fun x => toSource (o'.1 x) (eraseVertexHom M ι d o' g (M'.edge x)))
          (walk M' (base' f)) ≫ (wordIso h ho hbase X f).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact listMap_toSource_comp_wordIso g h ho hbase f
    refine (congrArg (fun t => t ≫ listMap (fun y => toSource (o.1 y) (g (M.edge y)))
      (walk M (base (M.face (ι (base' f)))))) (hψ f)).trans ?_
    simp only [Category.assoc]
    rw [h1, ← Category.assoc (listMap _ _), ← listMap_comp]
    simp only [Category.assoc, signedToMixed_mixedMap_toSource]
  have e2 : (fun f => ψ f ≫ listMap (fun y => toTarget (o.1 y) (g (M.edge y)))
        (walk M (base f))) =
      addVertexWord h ho hbase hbase' Y (fun x => signedMap (o'.1 x)
        (β (M'.edge x) ≫ eraseVertexHom M ι d o' g (M'.edge x)) (γ (M'.edge x))) Ψ := by
    funext f
    obtain ⟨f, rfl⟩ := (firstSideFace h hbase').surjective f
    refine Eq.trans ?_ (addVertexWord_apply h ho hbase hbase' Y _ Ψ f).symm
    have h1 : (mixedWordIso X Y h ho hbase f).inv ≫
        listMap (fun y => toTarget (o.1 y) (g (M.edge y)))
          (walk M (base (M.face (ι (base' f))))) =
        listMap (fun x => toTarget (o'.1 x) (eraseVertexHom M ι d o' g (M'.edge x)))
          (walk M' (base' f)) ≫ (wordIso h ho hbase Y f).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact listMap_toTarget_comp_wordIso g h ho hbase f
    refine (congrArg (fun t => t ≫ listMap (fun y => toTarget (o.1 y) (g (M.edge y)))
      (walk M (base (M.face (ι (base' f)))))) (hψ f)).trans ?_
    simp only [Category.assoc]
    rw [h1, ← Category.assoc (listMap _ _), ← listMap_comp]
    simp only [Category.assoc, signedToMixed_mixedMap_toTarget]
  rw [e1, e2] at key
  exact key

end Add

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f)) (hbase' : ∀ f, M'.face (base' f) = f)

/-- The class of the graph with the vertices of `StringNet.addVertexWord` is additive in the
morphism on the leg across each dart. -/
theorem mk_addVertexWord_add (X : E → C) {W : E' → C}
    {u u₁ u₂ : ∀ x : D', leg M' o' W x ⟶ leg M' o' (eraseVertexColour M ι d o' X) x}
    (Ψ : ∀ f : F', 𝟙_ C ⟶ boundaryWord M' o' base' W f) (x₀ : D')
    (hne : ∀ x, x ≠ x₀ → u₁ x = u x ∧ u₂ x = u x) (h₀ : u x₀ = u₁ x₀ + u₂ x₀) :
    mk k M o base X (addVertexWord h ho hbase hbase' X u Ψ) =
      mk k M o base X (addVertexWord h ho hbase hbase' X u₁ Ψ) +
        mk k M o base X (addVertexWord h ho hbase hbase' X u₂ Ψ) := by
  refine mk_add (M.face (ι (base' (M'.face x₀)))) (fun f hf => ?_) ?_
  · obtain ⟨f, rfl⟩ := (firstSideFace h hbase').surjective f
    have hx : ∀ x ∈ walk M' (base' f), x ≠ x₀ := fun x hx hxx => hf (by
      rw [← hxx, (mem_walk_base_iff M' hbase' f x).1 hx]
      rfl)
    constructor
    · refine (addVertexWord_apply h ho hbase hbase' X u₁ Ψ f).trans
        (Eq.trans ?_ (addVertexWord_apply h ho hbase hbase' X u Ψ f).symm)
      rw [listMap_congr fun x hxm => (hne x (hx x hxm)).1]
    · refine (addVertexWord_apply h ho hbase hbase' X u₂ Ψ f).trans
        (Eq.trans ?_ (addVertexWord_apply h ho hbase hbase' X u Ψ f).symm)
      rw [listMap_congr fun x hxm => (hne x (hx x hxm)).2]
  · rw [addVertexWord_apply, addVertexWord_apply, addVertexWord_apply,
      listMap_add_of_mem x₀ hne h₀ (nodup_walk M' _) ((mem_walk_base_iff M' hbase' _ _).2 rfl),
      Preadditive.add_comp, Preadditive.comp_add]

/-- The class of the graph with the vertices of `StringNet.addVertexWord` is homogeneous in the
morphism on the leg across each dart. -/
theorem mk_addVertexWord_smul (X : E → C) {W : E' → C}
    {u u₁ : ∀ x : D', leg M' o' W x ⟶ leg M' o' (eraseVertexColour M ι d o' X) x}
    (Ψ : ∀ f : F', 𝟙_ C ⟶ boundaryWord M' o' base' W f) (x₀ : D') (c : k)
    (hne : ∀ x, x ≠ x₀ → u₁ x = u x) (h₀ : u x₀ = c • u₁ x₀) :
    mk k M o base X (addVertexWord h ho hbase hbase' X u Ψ) =
      c • mk k M o base X (addVertexWord h ho hbase hbase' X u₁ Ψ) := by
  refine mk_smul (M.face (ι (base' (M'.face x₀)))) c (fun f hf => ?_) ?_
  · obtain ⟨f, rfl⟩ := (firstSideFace h hbase').surjective f
    have hx : ∀ x ∈ walk M' (base' f), x ≠ x₀ := fun x hx hxx => hf (by
      rw [← hxx, (mem_walk_base_iff M' hbase' f x).1 hx]
      rfl)
    refine (addVertexWord_apply h ho hbase hbase' X u₁ Ψ f).trans
      (Eq.trans ?_ (addVertexWord_apply h ho hbase hbase' X u Ψ f).symm)
    rw [listMap_congr fun x hxm => hne x (hx x hxm)]
  · rw [addVertexWord_apply, addVertexWord_apply,
      listMap_smul_of_mem x₀ c hne h₀ (nodup_walk M' _) ((mem_walk_base_iff M' hbase' _ _).2 rfl),
      Linear.smul_comp, Linear.comp_smul]

/-- The graph of `StringNet.addVertexMk` is additive in the first morphism on each strand. -/
theorem addVertexMk_add_left (X : E → C) {W : E' → C}
    {β β₁ β₂ : ∀ e, W e ⟶ eraseVertexColour M ι d o' X e}
    (γ : ∀ e, eraseVertexColour M ι d o' X e ⟶ W e)
    (Ψ : ∀ f : F', 𝟙_ C ⟶ boundaryWord M' o' base' W f) (e₀ : E')
    (hne : ∀ e, e ≠ e₀ → β₁ e = β e ∧ β₂ e = β e) (h₀ : β e₀ = β₁ e₀ + β₂ e₀) :
    addVertexMk k h ho hbase hbase' X β γ Ψ =
      addVertexMk k h ho hbase hbase' X β₁ γ Ψ + addVertexMk k h ho hbase hbase' X β₂ γ Ψ := by
  obtain ⟨x₀, rfl, hs⟩ := exists_edge_eq_and_sign M' o' e₀ true
  refine mk_addVertexWord_add k h ho hbase hbase' X Ψ x₀ (fun x hx => ?_) ?_
  · by_cases he : M'.edge x = M'.edge x₀
    · have hsx : o'.1 x = false := by rw [sign_eq_not_of_edge_eq M' o' he hx, hs]; rfl
      exact ⟨signedMap_congr_left hsx _ _ _, signedMap_congr_left hsx _ _ _⟩
    · rw [(hne _ he).1, (hne _ he).2]
      exact ⟨rfl, rfl⟩
  · rw [h₀]
    exact signedMap_add_left hs _ _ _

/-- The graph of `StringNet.addVertexMk` is homogeneous in the first morphism on each
strand. -/
theorem addVertexMk_smul_left (X : E → C) {W : E' → C}
    {β β₁ : ∀ e, W e ⟶ eraseVertexColour M ι d o' X e}
    (γ : ∀ e, eraseVertexColour M ι d o' X e ⟶ W e)
    (Ψ : ∀ f : F', 𝟙_ C ⟶ boundaryWord M' o' base' W f) (e₀ : E') (c : k)
    (hne : ∀ e, e ≠ e₀ → β₁ e = β e) (h₀ : β e₀ = c • β₁ e₀) :
    addVertexMk k h ho hbase hbase' X β γ Ψ = c • addVertexMk k h ho hbase hbase' X β₁ γ Ψ := by
  obtain ⟨x₀, rfl, hs⟩ := exists_edge_eq_and_sign M' o' e₀ true
  refine mk_addVertexWord_smul k h ho hbase hbase' X Ψ x₀ c (fun x hx => ?_) ?_
  · by_cases he : M'.edge x = M'.edge x₀
    · have hsx : o'.1 x = false := by rw [sign_eq_not_of_edge_eq M' o' he hx, hs]; rfl
      exact signedMap_congr_left hsx _ _ _
    · rw [hne _ he]
  · rw [h₀]
    exact signedMap_smul_left hs c _ _

/-- The graph of `StringNet.addVertexMk` is additive in the second morphism on each strand. -/
theorem addVertexMk_add_right (X : E → C) {W : E' → C}
    (β : ∀ e, W e ⟶ eraseVertexColour M ι d o' X e)
    {γ γ₁ γ₂ : ∀ e, eraseVertexColour M ι d o' X e ⟶ W e}
    (Ψ : ∀ f : F', 𝟙_ C ⟶ boundaryWord M' o' base' W f) (e₀ : E')
    (hne : ∀ e, e ≠ e₀ → γ₁ e = γ e ∧ γ₂ e = γ e) (h₀ : γ e₀ = γ₁ e₀ + γ₂ e₀) :
    addVertexMk k h ho hbase hbase' X β γ Ψ =
      addVertexMk k h ho hbase hbase' X β γ₁ Ψ + addVertexMk k h ho hbase hbase' X β γ₂ Ψ := by
  obtain ⟨x₀, rfl, hs⟩ := exists_edge_eq_and_sign M' o' e₀ false
  refine mk_addVertexWord_add k h ho hbase hbase' X Ψ x₀ (fun x hx => ?_) ?_
  · by_cases he : M'.edge x = M'.edge x₀
    · have hsx : o'.1 x = true := by rw [sign_eq_not_of_edge_eq M' o' he hx, hs]; rfl
      exact ⟨signedMap_congr_right hsx _ _ _, signedMap_congr_right hsx _ _ _⟩
    · rw [(hne _ he).1, (hne _ he).2]
      exact ⟨rfl, rfl⟩
  · rw [h₀]
    exact signedMap_add_right hs _ _ _

/-- The graph of `StringNet.addVertexMk` is homogeneous in the second morphism on each
strand. -/
theorem addVertexMk_smul_right (X : E → C) {W : E' → C}
    (β : ∀ e, W e ⟶ eraseVertexColour M ι d o' X e)
    {γ γ₁ : ∀ e, eraseVertexColour M ι d o' X e ⟶ W e}
    (Ψ : ∀ f : F', 𝟙_ C ⟶ boundaryWord M' o' base' W f) (e₀ : E') (c : k)
    (hne : ∀ e, e ≠ e₀ → γ₁ e = γ e) (h₀ : γ e₀ = c • γ₁ e₀) :
    addVertexMk k h ho hbase hbase' X β γ Ψ = c • addVertexMk k h ho hbase hbase' X β γ₁ Ψ := by
  obtain ⟨x₀, rfl, hs⟩ := exists_edge_eq_and_sign M' o' e₀ false
  refine mk_addVertexWord_smul k h ho hbase hbase' X Ψ x₀ c (fun x hx => ?_) ?_
  · by_cases he : M'.edge x = M'.edge x₀
    · have hsx : o'.1 x = true := by rw [sign_eq_not_of_edge_eq M' o' he hx, hs]; rfl
      exact signedMap_congr_right hsx _ _ _
    · rw [hne _ he]
  · rw [h₀]
    exact signedMap_smul_right hs c _ _

end Linear

end StringNet
