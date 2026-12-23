/-
The section of the map that fills in an erased vertex: one strand across the merged edge is
taken as a strand across one of the two edges and a unit strand across the other.
-/
import Canon.Lemmas.StringNet.LoopCompose
import Canon.Lemmas.StringNet.VertexMoveState
import Canon.Lemmas.StringNet.VertexNet

/-!
# Unbundling the strand across the merged edge

When a vertex of valency two is erased from a cell decomposition, the two edges at the vertex
become one edge. A coloured graph dual to the new decomposition gives a coloured graph dual to
the old one: the strand across the merged edge runs across the first of the two edges, and a
strand coloured by the unit object across the second. This is compatible with the relations of
string nets and gives a linear map `StringNet.unbundleNet` of string-net spaces, a section of
the map `StringNet.eraseVertexNetOfCompatible` that fills in the erased vertex. A linear map on the
string-net space of the old decomposition that does not see the difference between a graph and
the unbundled graph of its image kills the kernel of `StringNet.eraseVertexNetOfCompatible`
(`StringNet.ker_eraseVertexNetOfCompatible_le_ker`).

## Main definitions

* `StringNet.unbundleColour`: the colours of the unbundled graph.
* `StringNet.unbundleNet`: the linear map of string-net spaces.

## Main results

* `StringNet.mk_addVertex_slide`: the class of a graph dual to the old decomposition whose
  vertices are made from those of a graph dual to the new one, when morphisms are moved along
  the strands of both.
* `StringNet.ker_eraseVertexNetOfCompatible_le_ker`: the criterion for a linear map to kill the
  kernel of
  the map that fills in the vertex.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Colour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The unit object for `true`, the given object for `false`. -/
def unitOr : Bool → C → C
  | true, _ => 𝟙_ C
  | false, X => X

/-- The identity of the unit object for `true`, the given morphism for `false`. -/
def unitOrHom : ∀ (b : Bool) {X Y : C}, (X ⟶ Y) → (unitOr b X ⟶ unitOr b Y)
  | true, _, _, _ => 𝟙 (𝟙_ C)
  | false, _, _, g => g

/-- The colour of `StringNet.mergeColour` made from an object and, when two colours are merged,
a unit object, is isomorphic to the object. -/
def mergeUnitIso : ∀ (a b₁ b₂ : Bool) (P Q : C), b₁ = false → (a = true → b₂ = true) →
    (mergeColour a (unitOr b₁ P) (unitOr b₂ Q) ≅ P)
  | true, false, true, P, _, _, _ => ρ_ P
  | false, false, _, P, _, _, _ => Iso.refl P
  | true, false, false, _, _, _, h => absurd (h rfl) Bool.false_ne_true
  | _, true, _, _, _, h, _ => nomatch h

/-- The isomorphism `StringNet.mergeUnitIso` is natural. -/
theorem mergeUnitIso_hom_naturality : ∀ (a b₁ b₂ : Bool) {P P₂ Q Q₂ : C} (p : P ⟶ P₂) (q : Q ⟶ Q₂)
    (h₁ : b₁ = false) (h₂ : a = true → b₂ = true),
    (mergeUnitIso a b₁ b₂ P Q h₁ h₂).hom ≫ p =
      mergeHom a (unitOrHom b₁ p) (unitOrHom b₂ q) ≫ (mergeUnitIso a b₁ b₂ P₂ Q₂ h₁ h₂).hom
  | true, false, true, _, _, _, _, p, _, _, _ => by
    change (ρ_ _).hom ≫ p = (p ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ _).hom
    rw [tensorHom_id, rightUnitor_naturality]
  | false, false, _, _, _, _, _, p, _, _, _ => (Category.id_comp p).trans (Category.comp_id p).symm
  | true, false, false, _, _, _, _, _, _, _, h => absurd (h rfl) Bool.false_ne_true
  | _, true, _, _, _, _, _, _, _, h, _ => nomatch h

end Colour

section Half

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}

/-- The two edges of the old map at an end of the merged edge are different. -/
theorem edge_ne_edge_faceStep_of_isMerged (h : M.IsVertexErasure M' ι d) {y : D'}
    (hy : isMerged M ι d y = true) : M.edge (ι y) ≠ M.edge ((M.rot⁻¹ * M.flip) (ι y)) := by
  rcases (isMerged_eq_true_iff y).1 hy with h1 | h1
  · rw [h1, h.faceStep_flip, M.edge_flip_eq]
    exact h.edge_ne
  · rw [h1, CombinatorialMapB.faceStep_flip_rot, M.edge_flip_eq]
    exact h.edge_ne.symm

/-- The edge of the side after an end of the merged edge is a half of the merged edge. -/
theorem edgeMap_edge_faceStep_of_isMerged (h : M.IsVertexErasure M' ι d) {y : D'}
    (hy : isMerged M ι d y = true) :
    h.edgeMap (M.edge ((M.rot⁻¹ * M.flip) (ι y))) = M'.edge y := by
  rw [h.faceStep_eq_flip y ((isMerged_eq_true_iff y).1 hy), M.edge_flip_eq, h.edgeMap_edge,
    M'.edge_flip_eq]

/-- The edge of the old map of the positive dart of an edge of the new map is that edge. -/
theorem edgeMap_edge_posDart (h : M.IsVertexErasure M' ι d) (o' : Orientation M') (e : E') :
    h.edgeMap (M.edge (ι (posDart M' o' e))) = e := by
  rw [h.edgeMap_edge, edge_posDart]

/-- The positive dart of the edge of the new map made of the two edges at the erased vertex is
an end of the merged edge. -/
theorem isMerged_posDart_edgeMap (h : M.IsVertexErasure M' ι d) (o' : Orientation M') :
    isMerged M ι d (posDart M' o' (h.edgeMap (M.edge d))) = true := by
  obtain ⟨x₀, hx₀⟩ := h.exists_eq_flip
  have h1 : h.edgeMap (M.edge d) = M'.edge x₀ := by
    rw [← M.edge_flip_eq d, ← hx₀, h.edgeMap_edge]
  have h2 : isMerged M ι d x₀ = true := (isMerged_eq_true_iff x₀).2 (Or.inl hx₀)
  rw [h1]
  cases hb : o'.1 x₀ with
  | true => rw [posDart_edge_of_pos M' o' hb]; exact h2
  | false => rw [posDart_edge_of_neg M' o' hb, isMerged_flip h]; exact h2

/-- An edge of the new map whose positive dart is an end of the merged edge is the edge made of
the two edges at the erased vertex. -/
theorem eq_edgeMap_of_isMerged_posDart (h : M.IsVertexErasure M' ι d) (o' : Orientation M')
    {e : E'} (he : isMerged M ι d (posDart M' o' e) = true) : e = h.edgeMap (M.edge d) := by
  have h1 : e = h.edgeMap (M.edge (ι (posDart M' o' e))) := (edgeMap_edge_posDart h o' e).symm
  rcases (isMerged_eq_true_iff _).1 he with h2 | h2
  · rw [h1, h2, M.edge_flip_eq]
  · rw [h1, h2, M.edge_flip_eq]
    exact (h.edgeMap_eq_iff _ _).2 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)

/-- Whether an edge of the old map is the second half of the merged edge: the one of the two
edges at the erased vertex that the strand across the merged edge, from the left of its positive
dart to the right, meets last. -/
noncomputable def isSecondHalf (h : M.IsVertexErasure M' ι d) (o' : Orientation M') (e : E) :
    Bool :=
  open Classical in
  decide (e = M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' (h.edgeMap (M.edge d))))))

/-- The edge of the old map of the positive dart of an edge of the new map is not the second
half of the merged edge. -/
theorem isSecondHalf_edge_posDart (h : M.IsVertexErasure M' ι d) (o' : Orientation M') (e : E') :
    isSecondHalf h o' (M.edge (ι (posDart M' o' e))) = false := by
  classical
  unfold isSecondHalf
  rw [decide_eq_false_iff_not]
  intro hc
  have h1 : e = h.edgeMap (M.edge d) := by
    have h2 := congrArg h.edgeMap hc
    rwa [edgeMap_edge_posDart,
      edgeMap_edge_faceStep_of_isMerged h (isMerged_posDart_edgeMap h o'), edge_posDart] at h2
  subst h1
  exact edge_ne_edge_faceStep_of_isMerged h (isMerged_posDart_edgeMap h o') hc

/-- The edge of the side after the positive dart of the merged edge is the second half of the
merged edge. -/
theorem isSecondHalf_edge_faceStep (h : M.IsVertexErasure M' ι d) (o' : Orientation M') {e : E'}
    (he : isMerged M ι d (posDart M' o' e) = true) :
    isSecondHalf h o' (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e)))) = true := by
  classical
  obtain rfl := eq_edgeMap_of_isMerged_posDart h o' he
  exact decide_eq_true rfl

/-- The colours of the unbundled graph: the strand across the second half of the merged edge
is coloured by the unit object, and the strand across every other edge of the old map by the
colour of the strand across that edge in the new map. -/
noncomputable def unbundleColour (h : M.IsVertexErasure M' ι d) (o' : Orientation M')
    (X : E' → C) (e : E) : C :=
  unitOr (isSecondHalf h o' e) (X (h.edgeMap e))

/-- A family of morphisms on the strands of a graph dual to the new map, on the strands of the
unbundled graph: the identity on the unit strand. -/
noncomputable def unbundleHom (h : M.IsVertexErasure M' ι d) (o' : Orientation M')
    {X Y : E' → C} (g : ∀ e, X e ⟶ Y e) (e : E) :
    unbundleColour h o' X e ⟶ unbundleColour h o' Y e :=
  unitOrHom (isSecondHalf h o' e) (g (h.edgeMap e))

/-- Bundling the strands of the unbundled graph again gives the colours of the graph dual to
the new map, up to the unit object on the merged edge. -/
noncomputable def unbundleIso (h : M.IsVertexErasure M' ι d) (o' : Orientation M') (X : E' → C)
    (e : E') : eraseVertexColour M ι d o' (unbundleColour h o' X) e ≅ X e :=
  mergeUnitIso (isMerged M ι d (posDart M' o' e))
      (isSecondHalf h o' (M.edge (ι (posDart M' o' e))))
      (isSecondHalf h o' (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e)))))
      (X (h.edgeMap (M.edge (ι (posDart M' o' e)))))
      (X (h.edgeMap (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e))))))
      (isSecondHalf_edge_posDart h o' e) (isSecondHalf_edge_faceStep h o') ≪≫
    eqToIso (congrArg X (edgeMap_edge_posDart h o' e))

/-- The isomorphism `StringNet.unbundleIso` is natural in the colours. -/
theorem unbundleIso_hom_naturality (h : M.IsVertexErasure M' ι d) (o' : Orientation M')
    {X Y : E' → C} (g : ∀ e, X e ⟶ Y e) (e : E') :
    (unbundleIso h o' X e).hom ≫ g e =
      eraseVertexHom M ι d o' (unbundleHom h o' g) e ≫ (unbundleIso h o' Y e).hom := by
  have h1 : ∀ {e₁ e₂ : E'} (he : e₁ = e₂),
      eqToHom (congrArg X he) ≫ g e₂ = g e₁ ≫ eqToHom (congrArg Y he) := by
    intro e₁ e₂ he
    subst he
    simp
  change (mergeUnitIso (isMerged M ι d (posDart M' o' e))
        (isSecondHalf h o' (M.edge (ι (posDart M' o' e))))
        (isSecondHalf h o' (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e)))))
        (X (h.edgeMap (M.edge (ι (posDart M' o' e)))))
        (X (h.edgeMap (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e))))))
        (isSecondHalf_edge_posDart h o' e) (isSecondHalf_edge_faceStep h o') ≪≫
      eqToIso (congrArg X (edgeMap_edge_posDart h o' e))).hom ≫ g e =
    mergeHom (isMerged M ι d (posDart M' o' e))
        (unitOrHom (isSecondHalf h o' (M.edge (ι (posDart M' o' e))))
          (g (h.edgeMap (M.edge (ι (posDart M' o' e))))))
        (unitOrHom (isSecondHalf h o' (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e)))))
          (g (h.edgeMap (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e))))))) ≫
      (mergeUnitIso (isMerged M ι d (posDart M' o' e))
        (isSecondHalf h o' (M.edge (ι (posDart M' o' e))))
        (isSecondHalf h o' (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e)))))
        (Y (h.edgeMap (M.edge (ι (posDart M' o' e)))))
        (Y (h.edgeMap (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e))))))
        (isSecondHalf_edge_posDart h o' e) (isSecondHalf_edge_faceStep h o') ≪≫
      eqToIso (congrArg Y (edgeMap_edge_posDart h o' e))).hom
  rw [Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom, Category.assoc,
    h1 (edgeMap_edge_posDart h o' e), ← Category.assoc, mergeUnitIso_hom_naturality _ _ _ _
      (g (h.edgeMap (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e)))))), Category.assoc]

/-- The inverse of `StringNet.unbundleIso` is natural in the colours. -/
theorem unbundleIso_inv_naturality (h : M.IsVertexErasure M' ι d) (o' : Orientation M')
    {X Y : E' → C} (g : ∀ e, X e ⟶ Y e) (e : E') :
    (unbundleIso h o' X e).inv ≫ eraseVertexHom M ι d o' (unbundleHom h o' g) e =
      g e ≫ (unbundleIso h o' Y e).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, unbundleIso_hom_naturality]

end Half

section Sign

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A pair of morphisms on a strand on which morphisms may act from either end, followed by
the action of a morphism towards its source, is the action of another morphism towards its
source followed by the pair on the signed strand, when the second morphisms of the pairs
intertwine the two morphisms. -/
theorem mixedMap_comp_toSource_eq : ∀ (b : Bool) {X X₂ W W₂ : C} (β : X ⟶ W) (γ : W ⟶ X)
    (γ₂ : W₂ ⟶ X₂) (g : X ⟶ X₂) (G : W ⟶ W₂), γ ≫ g = G ≫ γ₂ →
    mixedMap b β γ₂ ≫ toSource b G = toSource b g ≫ signedMap b β γ
  | true, _, _, _, _, β, _, _, _, _, _ => (Category.comp_id β).trans (Category.id_comp β).symm
  | false, _, _, _, _, _, γ, γ₂, g, G, h => by
    change γ₂ᘁ ≫ Gᘁ = gᘁ ≫ γᘁ
    rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, h]

/-- A pair of morphisms on a strand on which morphisms may act from either end, followed by
the action of a morphism towards its target, is the action of another morphism towards its
target followed by a pair on the signed strand, when the first morphisms of the pairs
intertwine the two morphisms. -/
theorem mixedMap_comp_toTarget_eq : ∀ (b : Bool) {X X₂ W W₂ : C} (β : X ⟶ W) (β₂ : X₂ ⟶ W₂)
    (γ₂ : W₂ ⟶ X₂) (g : X ⟶ X₂) (G : W ⟶ W₂), β ≫ G = g ≫ β₂ →
    mixedMap b β γ₂ ≫ toTarget b G = toTarget b g ≫ signedMap b β₂ γ₂
  | true, _, _, _, _, _, _, _, _, _, h => h
  | false, _, _, _, _, _, _, γ₂, _, _, _ =>
    (Category.comp_id (γ₂ᘁ)).trans (Category.id_comp (γ₂ᘁ)).symm

end Sign

section Slide

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- **Moving morphisms along the strands of a graph made from a graph dual to the map with a
vertex erased.**  A graph dual to the old map with colours `Y` is made from a graph dual to
the new map with colours `X'` and a family of pairs of morphisms `β e : X' e ⟶ Y' e`,
`γ e : Y' e ⟶ X' e` to and from the colours `Y'` of `Y` with the vertex erased: the pairs act on
the strands and the legs across the merged edge are made two legs again. If morphisms
`g' e : X' e ⟶ X₂' e` on the strands of the new map and `g e : Y e ⟶ Y₂ e` on the strands of
the old map are intertwined by two such families, the graph made from a graph with `g'`
absorbed at the sources of the strands and the graph made from the graph with `g'` absorbed at
the targets have the same class. -/
theorem mk_addVertex_slide (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) {Y Y₂ : E → C} {X' X₂' : E' → C}
    (g : ∀ e, Y e ⟶ Y₂ e) (g' : ∀ e, X' e ⟶ X₂' e)
    (β : ∀ e, X' e ⟶ eraseVertexColour M ι d o' Y e)
    (γ : ∀ e, eraseVertexColour M ι d o' Y e ⟶ X' e)
    (β₂ : ∀ e, X₂' e ⟶ eraseVertexColour M ι d o' Y₂ e)
    (γ₂ : ∀ e, eraseVertexColour M ι d o' Y₂ e ⟶ X₂' e)
    (h1 : ∀ e, β e ≫ eraseVertexHom M ι d o' g e = g' e ≫ β₂ e)
    (h2 : ∀ e, γ e ≫ g' e = eraseVertexHom M ι d o' g e ≫ γ₂ e)
    (ψ' : ∀ f : F', 𝟙_ C ⟶
      listObj (fun x => mixed (o'.1 x) (X' (M'.edge x)) (X₂' (M'.edge x))) (walk M' (base' f))) :
    mk k M o base Y
        (Equiv.piCongrLeft (fun f : F => (𝟙_ C ⟶ boundaryWord M o base Y f))
          (firstSideFace h hbase') fun f =>
            (ψ' f ≫ listMap (fun x => toSource (o'.1 x) (g' (M'.edge x))) (walk M' (base' f))) ≫
              listMap (fun x => signedMap (o'.1 x) (β (M'.edge x)) (γ (M'.edge x)))
                (walk M' (base' f)) ≫ (wordIso h ho hbase Y f).inv) =
      mk k M o base Y₂
        (Equiv.piCongrLeft (fun f : F => (𝟙_ C ⟶ boundaryWord M o base Y₂ f))
          (firstSideFace h hbase') fun f =>
            (ψ' f ≫ listMap (fun x => toTarget (o'.1 x) (g' (M'.edge x))) (walk M' (base' f))) ≫
              listMap (fun x => signedMap (o'.1 x) (β₂ (M'.edge x)) (γ₂ (M'.edge x)))
                (walk M' (base' f)) ≫ (wordIso h ho hbase Y₂ f).inv) := by
  have key := mk_slide (k := k) (M := M) (o := o) (base := base) g
    (Equiv.piCongrLeft (fun f : F => (𝟙_ C ⟶
        listObj (fun y => mixed (o.1 y) (Y (M.edge y)) (Y₂ (M.edge y))) (walk M (base f))))
      (firstSideFace h hbase') fun f =>
        ψ' f ≫ listMap (fun x => mixedMap (o'.1 x) (β (M'.edge x)) (γ₂ (M'.edge x)))
          (walk M' (base' f)) ≫ (mixedWordIso Y Y₂ h ho hbase f).inv)
  have e1 : (fun f : F => Equiv.piCongrLeft (fun f : F => (𝟙_ C ⟶
          listObj (fun y => mixed (o.1 y) (Y (M.edge y)) (Y₂ (M.edge y))) (walk M (base f))))
        (firstSideFace h hbase') (fun f =>
          ψ' f ≫ listMap (fun x => mixedMap (o'.1 x) (β (M'.edge x)) (γ₂ (M'.edge x)))
            (walk M' (base' f)) ≫ (mixedWordIso Y Y₂ h ho hbase f).inv) f ≫
        listMap (fun y => toSource (o.1 y) (g (M.edge y))) (walk M (base f))) =
      Equiv.piCongrLeft (fun f : F => (𝟙_ C ⟶ boundaryWord M o base Y f))
        (firstSideFace h hbase') fun f =>
          (ψ' f ≫ listMap (fun x => toSource (o'.1 x) (g' (M'.edge x))) (walk M' (base' f))) ≫
            listMap (fun x => signedMap (o'.1 x) (β (M'.edge x)) (γ (M'.edge x)))
              (walk M' (base' f)) ≫ (wordIso h ho hbase Y f).inv := by
    funext f
    obtain ⟨f', rfl⟩ := (firstSideFace h hbase').surjective f
    rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
    have h3 : (mixedWordIso Y Y₂ h ho hbase f').inv ≫
        listMap (fun y => toSource (o.1 y) (g (M.edge y)))
          (walk M (base (M.face (ι (base' f'))))) =
        listMap (fun x => toSource (o'.1 x) (eraseVertexHom M ι d o' g (M'.edge x)))
          (walk M' (base' f')) ≫ (wordIso h ho hbase Y f').inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, listMap_toSource_comp_wordIso]
    have h4 : (fun x => mixedMap (o'.1 x) (β (M'.edge x)) (γ₂ (M'.edge x)) ≫
          toSource (o'.1 x) (eraseVertexHom M ι d o' g (M'.edge x))) =
        fun x => toSource (o'.1 x) (g' (M'.edge x)) ≫
          signedMap (o'.1 x) (β (M'.edge x)) (γ (M'.edge x)) :=
      funext fun x => mixedMap_comp_toSource_eq _ _ _ _ _ _ (h2 _)
    calc (ψ' f' ≫ listMap (fun x => mixedMap (o'.1 x) (β (M'.edge x)) (γ₂ (M'.edge x)))
            (walk M' (base' f')) ≫ (mixedWordIso Y Y₂ h ho hbase f').inv) ≫
          listMap (fun y => toSource (o.1 y) (g (M.edge y)))
            (walk M (base (M.face (ι (base' f')))))
        = ψ' f' ≫ listMap (fun x => mixedMap (o'.1 x) (β (M'.edge x)) (γ₂ (M'.edge x)))
            (walk M' (base' f')) ≫
          listMap (fun x => toSource (o'.1 x) (eraseVertexHom M ι d o' g (M'.edge x)))
            (walk M' (base' f')) ≫ (wordIso h ho hbase Y f').inv := by
          rw [Category.assoc, Category.assoc, h3]
      _ = _ := by
          rw [← Category.assoc (listMap _ _) (listMap _ _), ← listMap_comp, h4, listMap_comp,
            Category.assoc, Category.assoc]
          rfl
  have e2 : (fun f : F => Equiv.piCongrLeft (fun f : F => (𝟙_ C ⟶
          listObj (fun y => mixed (o.1 y) (Y (M.edge y)) (Y₂ (M.edge y))) (walk M (base f))))
        (firstSideFace h hbase') (fun f =>
          ψ' f ≫ listMap (fun x => mixedMap (o'.1 x) (β (M'.edge x)) (γ₂ (M'.edge x)))
            (walk M' (base' f)) ≫ (mixedWordIso Y Y₂ h ho hbase f).inv) f ≫
        listMap (fun y => toTarget (o.1 y) (g (M.edge y))) (walk M (base f))) =
      Equiv.piCongrLeft (fun f : F => (𝟙_ C ⟶ boundaryWord M o base Y₂ f))
        (firstSideFace h hbase') fun f =>
          (ψ' f ≫ listMap (fun x => toTarget (o'.1 x) (g' (M'.edge x))) (walk M' (base' f))) ≫
            listMap (fun x => signedMap (o'.1 x) (β₂ (M'.edge x)) (γ₂ (M'.edge x)))
              (walk M' (base' f)) ≫ (wordIso h ho hbase Y₂ f).inv := by
    funext f
    obtain ⟨f', rfl⟩ := (firstSideFace h hbase').surjective f
    rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
    have h3 : (mixedWordIso Y Y₂ h ho hbase f').inv ≫
        listMap (fun y => toTarget (o.1 y) (g (M.edge y)))
          (walk M (base (M.face (ι (base' f'))))) =
        listMap (fun x => toTarget (o'.1 x) (eraseVertexHom M ι d o' g (M'.edge x)))
          (walk M' (base' f')) ≫ (wordIso h ho hbase Y₂ f').inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, listMap_toTarget_comp_wordIso]
    have h4 : (fun x => mixedMap (o'.1 x) (β (M'.edge x)) (γ₂ (M'.edge x)) ≫
          toTarget (o'.1 x) (eraseVertexHom M ι d o' g (M'.edge x))) =
        fun x => toTarget (o'.1 x) (g' (M'.edge x)) ≫
          signedMap (o'.1 x) (β₂ (M'.edge x)) (γ₂ (M'.edge x)) :=
      funext fun x => mixedMap_comp_toTarget_eq _ _ _ _ _ _ (h1 _)
    calc (ψ' f' ≫ listMap (fun x => mixedMap (o'.1 x) (β (M'.edge x)) (γ₂ (M'.edge x)))
            (walk M' (base' f')) ≫ (mixedWordIso Y Y₂ h ho hbase f').inv) ≫
          listMap (fun y => toTarget (o.1 y) (g (M.edge y)))
            (walk M (base (M.face (ι (base' f')))))
        = ψ' f' ≫ listMap (fun x => mixedMap (o'.1 x) (β (M'.edge x)) (γ₂ (M'.edge x)))
            (walk M' (base' f')) ≫
          listMap (fun x => toTarget (o'.1 x) (eraseVertexHom M ι d o' g (M'.edge x)))
            (walk M' (base' f')) ≫ (wordIso h ho hbase Y₂ f').inv := by
          rw [Category.assoc, Category.assoc, h3]
      _ = _ := by
          rw [← Category.assoc (listMap _ _) (listMap _ _), ← listMap_comp, h4, listMap_comp,
            Category.assoc, Category.assoc]
          rfl
  rw [e1, e2] at key
  exact key

end Slide

section Net

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The vertices of the unbundled graph: the vertices of the graph dual to the new map, with
the leg across the merged edge made the leg across its first half and a unit leg across its
second half. -/
noncomputable def unbundleVertex (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (X : E' → C)
    (ψ : ∀ f : F', 𝟙_ C ⟶ boundaryWord M' o' base' X f) :
    ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base (unbundleColour h o' X) f :=
  Equiv.piCongrLeft (fun f : F => (𝟙_ C ⟶ boundaryWord M o base (unbundleColour h o' X) f))
    (firstSideFace h hbase') fun f =>
      ψ f ≫ listMap (fun x => signedMap (o'.1 x) (unbundleIso h o' X (M'.edge x)).inv
          (unbundleIso h o' X (M'.edge x)).hom) (walk M' (base' f)) ≫
        (wordIso h ho hbase (unbundleColour h o' X) f).inv

omit [PivotalCategoryB C] in
omit [Preadditive C] in
/-- The vertex of the unbundled graph in the face of the old map that a face of the new map
is. -/
theorem unbundleVertex_apply (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (X : E' → C)
    (ψ : ∀ f : F', 𝟙_ C ⟶ boundaryWord M' o' base' X f) (f : F') :
    unbundleVertex h ho hbase hbase' X ψ (M.face (ι (base' f))) =
      ψ f ≫ listMap (fun x => signedMap (o'.1 x) (unbundleIso h o' X (M'.edge x)).inv
          (unbundleIso h o' X (M'.edge x)).hom) (walk M' (base' f)) ≫
        (wordIso h ho hbase (unbundleColour h o' X) f).inv :=
  Equiv.piCongrLeft_apply_apply
    (fun f : F => (𝟙_ C ⟶ boundaryWord M o base (unbundleColour h o' X) f))
    (firstSideFace h hbase') _ f

/-- **Unbundling the strand across the merged edge.**  The linear map from the string-net space
of the map `M'`, which is `M` with a vertex of valency two erased, to the string-net space of
`M`: the class of a coloured graph dual to `M'` goes to the class of the graph dual to `M`
whose strand across the first half of the merged edge is the strand across the merged edge and
whose strand across the second half is coloured by the unit object. -/
noncomputable def unbundleNet (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) :
    space k C M' o' base' →ₗ[k] space k C M o base :=
  lift
    (fun X ψ => mk k M o base (unbundleColour h o' X) (unbundleVertex h ho hbase hbase' X ψ))
    (by
      intro X ψ ψ₁ ψ₂ f hf' hf
      refine mk_add (M.face (ι (base' f))) (fun f₁ hne => ?_) ?_
      · obtain ⟨f₁', rfl⟩ := (firstSideFace h hbase').surjective f₁
        have hne' : f₁' ≠ f := fun hc => hne (by rw [hc]; rfl)
        have e1 : ∀ φ, unbundleVertex h ho hbase hbase' X φ (firstSideFace h hbase' f₁') =
            φ f₁' ≫ listMap (fun x => signedMap (o'.1 x) (unbundleIso h o' X (M'.edge x)).inv
              (unbundleIso h o' X (M'.edge x)).hom) (walk M' (base' f₁')) ≫
            (wordIso h ho hbase (unbundleColour h o' X) f₁').inv :=
          fun φ => unbundleVertex_apply h ho hbase hbase' X φ f₁'
        rw [e1, e1, e1, (hf' _ hne').1, (hf' _ hne').2]
        exact ⟨rfl, rfl⟩
      · rw [unbundleVertex_apply, unbundleVertex_apply, unbundleVertex_apply, hf,
          Preadditive.add_comp])
    (by
      intro X ψ ψ₁ f c hf' hf
      refine mk_smul (M.face (ι (base' f))) c (fun f₁ hne => ?_) ?_
      · obtain ⟨f₁', rfl⟩ := (firstSideFace h hbase').surjective f₁
        have hne' : f₁' ≠ f := fun hc => hne (by rw [hc]; rfl)
        have e1 : ∀ φ, unbundleVertex h ho hbase hbase' X φ (firstSideFace h hbase' f₁') =
            φ f₁' ≫ listMap (fun x => signedMap (o'.1 x) (unbundleIso h o' X (M'.edge x)).inv
              (unbundleIso h o' X (M'.edge x)).hom) (walk M' (base' f₁')) ≫
            (wordIso h ho hbase (unbundleColour h o' X) f₁').inv :=
          fun φ => unbundleVertex_apply h ho hbase hbase' X φ f₁'
        rw [e1, e1, hf' _ hne']
      · rw [unbundleVertex_apply, unbundleVertex_apply, hf, Linear.smul_comp])
    (fun X Y g ψ => mk_addVertex_slide k h ho hbase hbase' (unbundleHom h o' g) g
      (fun e => (unbundleIso h o' X e).inv) (fun e => (unbundleIso h o' X e).hom)
      (fun e => (unbundleIso h o' Y e).inv) (fun e => (unbundleIso h o' Y e).hom)
      (fun e => unbundleIso_inv_naturality h o' g e)
      (fun e => unbundleIso_hom_naturality h o' g e) ψ)

/-- The unbundling map on the class of a coloured graph. -/
theorem unbundleNet_mk (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (X : E' → C)
    (ψ : ∀ f : F', 𝟙_ C ⟶ boundaryWord M' o' base' X f) :
    unbundleNet k h ho hbase hbase' (mk k M' o' base' X ψ) =
      mk k M o base (unbundleColour h o' X) (unbundleVertex h ho hbase hbase' X ψ) :=
  lift_mk ..

/-- The unbundled graph of the graph with the vertex erased, for a coloured graph dual to the
old map. -/
theorem unbundleNet_eraseVertexNetOfCompatible_mk (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    unbundleNet k h ho hbase hbase' (eraseVertexNetOfCompatible k h ho hbase hbase' (mk k M o base
        X ψ)) =
      mk k M o base (unbundleColour h o' (eraseVertexColour M ι d o' X))
        (unbundleVertex h ho hbase hbase' (eraseVertexColour M ι d o' X)
          fun f => ψ (M.face (ι (base' f))) ≫ (wordIso h ho hbase X f).hom) := by
  rw [eraseVertexNetOfCompatible_mk, unbundleNet_mk]

/-- **A criterion for a linear map to kill the kernel of the map that fills in the erased
vertex.**  A linear map on the string-net space of the old map that takes the same value on the
class of every coloured graph and on the class of the unbundled graph of that graph with the
vertex erased kills the kernel of the map that fills in the erased vertex. -/
theorem ker_eraseVertexNetOfCompatible_le_ker (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) {W : Type*} [AddCommGroup W] [Module k W]
    (B : space k C M o base →ₗ[k] W)
    (hB : ∀ (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f),
      B (mk k M o base X ψ) =
        B (unbundleNet k h ho hbase hbase'
          (eraseVertexNetOfCompatible k h ho hbase hbase' (mk k M o base X ψ)))) :
    LinearMap.ker (eraseVertexNetOfCompatible (C := C) k h ho hbase hbase') ≤ LinearMap.ker B := by
  have hB' : B = (B ∘ₗ unbundleNet k h ho hbase hbase') ∘ₗ eraseVertexNetOfCompatible k h ho hbase
      hbase' :=
    hom_ext fun X ψ => hB X ψ
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [hB', LinearMap.comp_apply, hx, map_zero]

end Net

end StringNet
