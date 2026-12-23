/-
The tree value of a part glued at the left leaf of a part.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlatSlide
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PantsGlue

/-!
# A part glued at the left leaf

A part read from its outer circle has a left leaf and then any branches.  A second part glued at
the left leaf gives the grafted tree, with the value of the first followed at this leaf by the
bent value of the second.  With `IsBandIn.exists_value_tube_pants_right` this reads the two trees
of three parts glued along two circles.

## Main results

* `TreeShape.graft_eq_self`, `TreeShape.blockMap_eq_eqToHom`: trees away from the grafted leaf.
* `IsBandIn.exists_leftLeaf_of_pants_right`: pants glued at the right leg have a left leaf.
* `IsBandIn.exists_value_tube_leftLeaf`: **a part glued at the left leaf.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

/-- Products of identifications are identifications. -/
private theorem tensorHom_eqToHom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {a b c d : C} (p : a = c) (q : b = d) :
    (eqToHom p ⊗ₘ eqToHom q) = eqToHom (congrArg₂ (· ⊗ ·) p q) := by
  subst p q
  simp

namespace TreeShape

variable {ι : Type t} {s : ι → ι}

/-- Grafting at a leaf that is not in the tree changes nothing. -/
theorem graft_eq_self [DecidableEq ι] {a : ι} {P : TreeShape} :
    ∀ (T : TreeShape) {i : ι}, a ∉ T.leaves s i → T.graft s a P i = T
  | nil, _, _ => rfl
  | leaf r, i, h => by
    rw [leaves, List.mem_cons, not_or] at h
    rw [graft, if_neg (Ne.symm h.1), graft_eq_self r h.2]
  | spike a' r, i, h => by
    rw [leaves, List.mem_append, not_or] at h
    rw [graft, graft_eq_self a' h.1, graft_eq_self r h.2]

/-- Identifications at all leaves are an identification of the blocks. -/
theorem blockMap_eq_eqToHom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {z z' : ι → Center C} (η : ∀ i, z i ⟶ z' i) :
    ∀ (T : TreeShape) {i : ι}, (∀ x ∈ T.leaves s i, ∃ e : z x = z' x, η x = eqToHom e) →
      ∃ e : T.block s z i = T.block s z' i, T.blockMap s η i = eqToHom e
  | nil, _, _ => ⟨rfl, rfl⟩
  | leaf r, i, h => by
    obtain ⟨e₁, h₁⟩ := h i List.mem_cons_self
    obtain ⟨e₂, h₂⟩ := blockMap_eq_eqToHom η r (i := s i) fun x hx =>
      h x (List.mem_cons_of_mem _ hx)
    refine ⟨congrArg₂ (· ⊗ ·) e₁ e₂, ?_⟩
    show η i ⊗ₘ r.blockMap s η (s i) = _
    rw [h₁, h₂]
    exact tensorHom_eqToHom e₁ e₂
  | spike a r, i, h => by
    obtain ⟨e₁, h₁⟩ := blockMap_eq_eqToHom η a (i := s i) fun x hx =>
      h x (List.mem_append_left _ hx)
    obtain ⟨e₂, h₂⟩ := blockMap_eq_eqToHom η r (i := s (a.last s (s i))) fun x hx =>
      h x (List.mem_append_right _ hx)
    refine ⟨congrArg₂ (· ⊗ ·) e₁ e₂, ?_⟩
    show a.blockMap s η (s i) ⊗ₘ r.blockMap s η (s (a.last s (s i))) = _
    rw [h₁, h₂]
    exact tensorHom_eqToHom e₁ e₂

end TreeShape

section Value

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

omit [Preadditive C] [IsAlgClosed k] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C] in
/-- Legs after morphisms moved along equal objects. -/
private theorem mate_leftLeaf_comp {A A' Z P P' X X' A'' V W : DrinfeldCenter C}
    (e₀ : A' = A) (e₂ : P' = P) (e₃ : X = X') (g : Z ⟶ P) (j₀ : A ⟶ A'') (u : P ⟶ V)
    (jX : X ⟶ W)
    (E : A' ⊗ ((P' ⊗ 𝟙_ (DrinfeldCenter C)) ⊗ X') = A ⊗ ((P ⊗ 𝟙_ _) ⊗ X)) :
    (eqToHom e₀.symm ⊗ₘ (((g ≫ eqToHom e₂.symm) ⊗ₘ 𝟙 (𝟙_ (DrinfeldCenter C))) ⊗ₘ eqToHom e₃)) ≫
        eqToHom E ≫ (j₀ ⊗ₘ (((ρ_ P).hom ≫ u) ⊗ₘ jX)) =
      j₀ ⊗ₘ (((ρ_ Z).hom ≫ g ≫ u) ⊗ₘ jX) := by
  subst e₀ e₂ e₃
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.id_comp,
    tensorHom_id, rightUnitor_naturality_assoc]

omit [IsAlgClosed k] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] in
/-- A mate at the left leaf, with every colour renamed. -/
private theorem glued_leftLeaf {ι : Type t} (s : ι → ι) {wt zt : ι → DrinfeldCenter C}
    (η : ∀ y, wt y ⟶ zt y) (i : ι) {rest : TreeShape}
    {P P₀ c c₀ x A₀ Z₀ X₀ : DrinfeldCenter C}
    (eA : wt i = A₀) (eZ : wt (s (s i)) = Z₀) (eP : P = P₀) (ec : c = c₀)
    (eX : (rest.block s wt (s (s (s (s i)))) : DrinfeldCenter C) = X₀)
    (φ₀ : 𝟙_ (DrinfeldCenter C) ⟶ c₀ ⊗ P₀) (b₀ : c₀ ⟶ x)
    (a₀ : Z₀ ⟶ (xᘁ : DrinfeldCenter C))
    (e₀ : zt i = wt i) (h₀ : η i = eqToHom e₀.symm) (e₂ : zt (s (s i)) = P)
    (h₂ : η (s (s i)) = contractLeg (((eqToHom eZ ≫ a₀) ⊗ₘ (eqToHom ec ≫ b₀)) ≫
      ε_ x (xᘁ : DrinfeldCenter C)) (φ₀ ≫ eqToHom (congrArg₂ (· ⊗ ·) ec eP).symm) ≫
        eqToHom e₂.symm)
    (hrest : ∀ y ∈ rest.leaves s (s (s (s (s i)))), ∃ e : wt y = zt y, η y = eqToHom e) :
    ∃ (F : A₀ ⊗ ((Z₀ ⊗ 𝟙_ (DrinfeldCenter C)) ⊗ X₀) =
        (TreeShape.leaf (.spike (.leaf .nil) rest)).block s wt i)
      (E : (TreeShape.block s zt (.leaf (.spike (.leaf .nil) rest)) i : DrinfeldCenter C) =
        A₀ ⊗ ((P₀ ⊗ 𝟙_ _) ⊗ X₀)),
      ∀ (f : 𝟙_ (DrinfeldCenter C) ⟶ A₀ ⊗ ((Z₀ ⊗ 𝟙_ _) ⊗ X₀))
        {A W V : DrinfeldCenter C} (j₀ : A₀ ⟶ A) (u : P₀ ⟶ V) (jX : X₀ ⟶ W),
        (f ≫ eqToHom F) ≫
            TreeShape.blockMap s (η : ∀ y, wt y ⟶ zt y) (.leaf (.spike (.leaf .nil) rest)) i ≫
              eqToHom E ≫ (j₀ ⊗ₘ (((ρ_ P₀).hom ≫ u) ⊗ₘ jX)) =
          (f ≫ (j₀ ⊗ₘ (((ρ_ Z₀).hom ≫ a₀) ⊗ₘ jX))) ≫
            A ◁ (Pieces.bendEquiv k x V (φ₀ ≫ (b₀ ⊗ₘ u)) ▷ W) := by
  obtain ⟨e₃, h₃⟩ := TreeShape.blockMap_eq_eqToHom η rest hrest
  subst eA eZ eP ec eX
  refine ⟨rfl, congrArg₂ (· ⊗ ·) e₀ (congrArg₂ (· ⊗ ·) (congrArg (· ⊗ 𝟙_ _) e₂) e₃.symm),
    fun f A W V j₀ u jX => ?_⟩
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h₂
  refine (congrArg (· ≫ _) (Category.comp_id f)).trans ?_
  show f ≫ (η i ⊗ₘ ((η (s (s i)) ⊗ₘ 𝟙 _) ⊗ₘ rest.blockMap s η (s (s (s (s i)))))) ≫ _ = _
  rw [h₀, h₂, h₃]
  refine (congrArg (f ≫ ·) (mate_leftLeaf_comp e₀ e₂ e₃ _ j₀ u jX _)).trans ?_
  rw [Category.assoc, ← comp_bendEquiv (k := k)]
  refine congrArg (f ≫ ·) ?_
  simp only [← id_tensorHom, ← tensorHom_id]
  erw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  simp only [Category.comp_id, Category.assoc]
  erw [Category.comp_id jX]

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {Rm Rm₁ Rm₂ κ κ₁ κ₂ : Type t} [Finite Rm] [Finite Rm₁] [Finite Rm₂] [Fintype κ] [Fintype κ₁]
  [Fintype κ₂] {S : BandShape C Rm κ} {S₁ : BandShape C Rm₁ κ₁} {S₂ : BandShape C Rm₂ κ₂}
  {pair₁ : Rm₁ → Rm₁} {pair₂ : Rm₂ → Rm₂} {b₁ : Rm₁} {b₂ : Rm₂}
  {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {o₁ : Orientation M₁} {o₂ : Orientation M₂}
  {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
  {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)} {Γ₁ : Set E₁} {Γ₂ : Set E₂}
  {j₁ : Rm₁ → D₁} {j₂ : Rm₂ → D₂} {disc₁ : κ₁ → F₁} {disc₂ : κ₂ → F₂}
  {sgn₁ : Rm₁ → Bool} {sgn₂ : Rm₂ → Bool} {TP rest : TreeShape}
  {arcs₁ segs₁ PU₁ PT₁ : List (List Rm₁)} {arcs₂ segs₂ PU₂ PT₂ : List (List Rm₂)}
  {cs₁ : List κ₁} {σ₁ p₁ : Rm₁ → Rm₁}
  {σ₂ p₂ : Rm₂ → Rm₂}
  {d₁ : Rm₁ → κ₁} {d₂ : Rm₂ → κ₂} {cs₂ : List κ₂} {i₁ : κ₁} {i₀ i₂ : κ₂}

variable [Nonempty κ]
  (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) {w : k} (hw : w ≠ 0)
  (h₁ : IsBandIn S₁ M₁ o₁ base₁ Y₁ Γ₁ j₁ disc₁) (hs₁ : h₁.cutRim.IsCutSphere k C o₁ base₁)
  (hf₁ : IsFullSpine M₁ {f | Y₁ f = none} Γ₁)
  (hconn₁ : ∀ x y, M₁.component x = M₁.component y)
  (hχ₁ : ∀ x, M₁.componentEulerChar (M₁.component x) = 2)
  (hjoin₁ : ∀ u v, OnSpine M₁ Γ₁ u → OnSpine M₁ Γ₁ v → Relation.ReflTransGen
    (fun a b => ∃ d, M₁.edge d ∈ Γ₁ ∧ M₁.vert d = a ∧ M₁.vert (M₁.flip d) = b) u v)
  (hv₁ : M₁.vert (j₁ b₁) ≠ M₁.vert (M₁.flip (j₁ b₁)))
  (hpair₁ : ∀ b, pair₁ b ≠ b → M₁.flip (j₁ b) = j₁ (pair₁ b))
  (hpair₁' : ∀ b, pair₁ b = b → Y₁ (M₁.face (M₁.flip (j₁ b))) ≠ none)
  (hrim₁ : IsSubdividedRim S₁ pair₁ b₁ (.leaf TP) arcs₁ (i₁ :: cs₁) segs₁)
  (hPs₁ : (PU₁ ++ (S₁.side i₁).reverse :: PT₁).Perm (rimPaths S₁ arcs₁ (i₁ :: cs₁)))
  (hS₁ : IsTreePathShape { S₁ with sign := sgn₁ } pair₁
    (pathSides (PU₁ ++ (S₁.side i₁).reverse :: PT₁)) b₁ (.leaf TP) σ₁ p₁ d₁)
  (hleaves₁ : ((TreeShape.leaf TP).leaves σ₁ b₁).map d₁ = i₁ :: cs₁) (hTP : TP ≠ .nil)
  (hsgn₁ : ∀ b, pair₁ b ≠ b → sgn₁ (pair₁ b) = !sgn₁ b) {P : DrinfeldCenter C}
  (hP : (TP.block σ₁ (fun b => treeColour (leftDualColours (fun i => some (S₁.colour i)) (d₁ b)))
    (σ₁ b₁) : DrinfeldCenter C) = P)
  (h₂ : IsBandIn S₂ M₂ o₂ base₂ Y₂ Γ₂ j₂ disc₂) (hs₂ : h₂.cutRim.IsCutSphere k C o₂ base₂)
  (hf₂ : IsFullSpine M₂ {f | Y₂ f = none} Γ₂)
  (hconn₂ : ∀ x y, M₂.component x = M₂.component y)
  (hχ₂ : ∀ x, M₂.componentEulerChar (M₂.component x) = 2)
  (hjoin₂ : ∀ u v, OnSpine M₂ Γ₂ u → OnSpine M₂ Γ₂ v → Relation.ReflTransGen
    (fun a b => ∃ d, M₂.edge d ∈ Γ₂ ∧ M₂.vert d = a ∧ M₂.vert (M₂.flip d) = b) u v)
  (hv₂ : M₂.vert (j₂ b₂) ≠ M₂.vert (M₂.flip (j₂ b₂)))
  (hpair₂ : ∀ b, pair₂ b ≠ b → M₂.flip (j₂ b) = j₂ (pair₂ b))
  (hpair₂' : ∀ b, pair₂ b = b → Y₂ (M₂.face (M₂.flip (j₂ b))) ≠ none)
  (hrim₂ : IsSubdividedRim S₂ pair₂ b₂ (.leaf (.spike (.leaf .nil) rest)) arcs₂
    (i₀ :: i₂ :: cs₂) segs₂)
  (hPs₂ : (PU₂ ++ (S₂.side i₂).reverse :: PT₂).Perm (rimPaths S₂ arcs₂ (i₀ :: i₂ :: cs₂)))
  (hS₂ : IsTreePathShape { S₂ with sign := sgn₂ } pair₂
    (pathSides (PU₂ ++ (S₂.side i₂).reverse :: PT₂)) b₂ (.leaf (.spike (.leaf .nil) rest)) σ₂ p₂ d₂)
  (hleaves₂ : ((TreeShape.leaf (.spike (.leaf .nil) rest)).leaves σ₂ b₂).map d₂ = i₀ :: i₂ :: cs₂)
  (hsgn₂ : ∀ b, pair₂ b ≠ b → sgn₂ (pair₂ b) = !sgn₂ b) (hT₂ : pathSides PT₂ ≠ [])
  {X₀ : DrinfeldCenter C}
  (hX : (rest.block σ₂ (fun b => treeColour (leftDualColours (fun i => some (S₂.colour i)) (d₂ b)))
    (σ₂ (σ₂ (σ₂ (σ₂ b₂)))) : DrinfeldCenter C) = X₀)

include hdim hr hw hf₁ hconn₁ hχ₁ hjoin₁ hv₁ hpair₁ hpair₁' hrim₁ hPs₁ hS₁ hleaves₁ hTP hsgn₁
  hP hf₂ hconn₂ hχ₂ hjoin₂ hv₂ hpair₂ hpair₂' hrim₂ hPs₂ hS₂ hleaves₂ hsgn₂ hT₂ hX

open Classical in
/-- **A part glued at the left leaf.** -/
theorem IsBandIn.exists_value_tube_leftLeaf
    (π : S₂.colour i₂ ⊗ S₁.colour i₁ ⟶ 𝟙_ (Center C)) {x : DrinfeldCenter C}
    (c₂ : S₂.colour i₂ ⟶ (xᘁ : DrinfeldCenter C)) (c₁ : S₁.colour i₁ ⟶ x)
    (hπ : π = (c₂ ⊗ₘ c₁) ≫ ε_ x (xᘁ : DrinfeldCenter C))
    {Γ : Set ((E₁ ⊕ E₂) ⊕ PUnit.{t + 1})} {j : Rm → (D₁ ⊕ D₂) ⊕ Bool}
    {disc : κ → {a : F₁ ⊕ F₂ // a ≠ Sum.inr (disc₂ i₂)}}
    (h : IsBandIn S (tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1,
        face_sumBase base₁.2 base₂.2⟩ (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂)))
      (tubeOrientation _ (sumOrientation o₁ o₂) Sum.inl_ne_inr) (tubeBase _ _ Sum.inl_ne_inr)
      (tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂)) (Sum.elim Y₁ Y₂)) Γ j disc)
    (hs : h.cutRim.IsCutSphere k C _ _)
    (hΓ₁ : ∀ x, Sum.inl (Sum.inl (M₁.edge x)) ∈ Γ ↔ M₁.edge x ∈ Γ₁ ∧
      ¬(M₁.face x = disc₁ i₁ ∨ M₁.face (M₁.flip x) = disc₁ i₁))
    (hΓ₂ : ∀ x, Sum.inl (Sum.inr (M₂.edge x)) ∈ Γ ↔ M₂.edge x ∈ Γ₂ ∧
      ¬(M₂.face x = disc₂ i₂ ∨ M₂.face (M₂.flip x) = disc₂ i₂))
    (hΓt : Sum.inr PUnit.unit ∈ Γ) :
    let z : κ₂ → DrinfeldCenter C := fun i =>
      treeColour (leftDualColours (fun i => some (S₂.colour i)) i)
    let z₁ : DrinfeldCenter C := treeColour (leftDualColours (fun i => some (S₁.colour i)) i₁)
    ∃ (pair : Rm → Rm) (b₀ : Rm) (arcs segs Ps : List (List Rm)) (cs : List κ) (σ p : Rm → Rm)
      (d : Rm → κ) (sgn : Rm → Bool) (q₁ : Orientation M₁) (q₂ : Orientation M₂),
      IsSubdividedRim S pair b₀ (.leaf (.spike (.spike TP .nil) rest))
        arcs cs segs ∧
      Ps.Perm (rimPaths S arcs cs) ∧
      Ps.map (·.map j) = (PU₁ ++ PT₁).map (·.map fun b => Sum.inl (Sum.inl (j₁ b))) ++
        (PU₂ ++ PT₂).map (·.map fun b => Sum.inl (Sum.inr (j₂ b))) ++ [[Sum.inr true]] ∧
      cs.map (fun c => (disc c).1) =
        Sum.inr (disc₂ i₀) :: (cs₁.map (fun c => Sum.inl (disc₁ c)) ++
          cs₂.map (fun c => Sum.inr (disc₂ c))) ∧
      IsTreePathShape { S with sign := sgn } pair (pathSides Ps) b₀
        (.leaf (.spike (.spike TP .nil) rest)) σ p d ∧
      ((TreeShape.leaf (.spike (.spike TP .nil) rest)).leaves σ b₀).map d =
        cs ∧
      (∀ b, q₁.1 (M₁.flip (j₁ b)) = sgn₁ b) ∧
      (∀ b, q₂.1 (M₂.flip (j₂ b)) = sgn₂ b) ∧
      (∀ b, (tubeOrientation ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
        (sumOrientation q₁ q₂) (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))).1
          ((tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
            (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))).flip (j b)) = sgn b) ∧
      j b₀ = Sum.inl (Sum.inr (j₂ b₂)) ∧
      (∀ b, pair b ≠ b → Sum.map (Sum.map M₁.flip M₂.flip) not (j b) = j (pair b)) ∧
      (∀ b, pair b = b → tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂)) (Sum.elim Y₁ Y₂)
        ((tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
          (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))).face
            (Sum.map (Sum.map M₁.flip M₂.flip) not (j b))) ≠ none) ∧
      ∀ x₁ ∈ fixedNets k M₁ o₁ base₁.1 (leftDualColours Y₁),
      ∀ x₂ ∈ fixedNets k M₂ o₂ base₂.1 (leftDualColours Y₂),
      ∀ (φ : 𝟙_ (DrinfeldCenter C) ⟶ z₁ ⊗ P),
        IsBandTreeValue k r w S₁ pair₁ b₁ sgn₁
          (pathSides (PU₁ ++ (S₁.side i₁).reverse :: PT₁)) (TreeShape.leaf TP)
          (fun g θ => h₁.bandNet hs₁ g θ r w x₁) (z₁ ⊗ P)
          ((DrinfeldCenter.forget C).map φ) →
      ∀ (f : 𝟙_ (DrinfeldCenter C) ⟶
          z i₀ ⊗ ((z i₂ ⊗ 𝟙_ _) ⊗ X₀)),
        IsBandTreeValue k r w S₂ pair₂ b₂ sgn₂
          (pathSides (PU₂ ++ (S₂.side i₂).reverse :: PT₂)) (.leaf (.spike (.leaf .nil) rest))
          (fun g θ => h₂.bandNet hs₂ g θ r w x₂)
          (z i₀ ⊗ ((z i₂ ⊗ 𝟙_ _) ⊗ X₀) : DrinfeldCenter C)
          ((DrinfeldCenter.forget C).map f) →
      ∃ G : 𝟙_ (DrinfeldCenter C) ⟶ z i₀ ⊗ ((P ⊗ 𝟙_ _) ⊗ X₀),
        IsBandTreeValue k r w S pair b₀ sgn (pathSides Ps)
          (.leaf (.spike (.spike TP .nil) rest))
          (fun g θ => h.bandNet hs g θ r w
            (tubeNet (sumOrientation o₁ o₂) Sum.inl_ne_inr (Sum.elim Y₁ Y₂) k
              (f := Sum.inl (disc₁ i₁)) (g := Sum.inr (disc₂ i₂)) (h₁.colour_eq i₁)
              (h₂.colour_eq i₂) π r
              (netUnion (isUnion_sumMap o₁ o₂ base₁.1 base₂.1)
                (Y := leftDualColours (Sum.elim Y₁ Y₂)) (fun _ => rfl) (fun _ => rfl) k x₁ x₂)))
          (z i₀ ⊗ ((P ⊗ 𝟙_ _) ⊗ X₀) : DrinfeldCenter C)
          ((DrinfeldCenter.forget C).map G) ∧
        ∀ {A W V : DrinfeldCenter C} (j₀ : z i₀ ⟶ A) (u : P ⟶ V) (jX : X₀ ⟶ W),
          G ≫ (j₀ ⊗ₘ (((ρ_ P).hom ≫ u) ⊗ₘ jX)) =
            (w ^ ((S₂.side i₂).length - 1 + ((S₁.side i₁).length - 1)) *
              PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) •
            ((f ≫ (j₀ ⊗ₘ (((ρ_ _).hom ≫ (leafColourIso (S₂.colour i₂)).hom ≫ c₂) ⊗ₘ jX))) ≫
              A ◁ (Pieces.bendEquiv k x V
                (φ ≫ (((leafColourIso (S₁.colour i₁)).hom ≫ c₁) ⊗ₘ u)) ▷ W)) := by
  intro z z₁
  have : Nonempty κ₂ := ⟨i₀⟩
  have hn := hrim₂.nodup_discs
  rw [List.nodup_cons, List.nodup_cons, List.mem_cons, not_or] at hn
  obtain ⟨q₁, hq₁⟩ := h₁.exists_orientation_signs hpair₁ hpair₁' hsgn₁
  obtain ⟨q₂, hq₂⟩ := h₂.exists_orientation_signs hpair₂ hpair₂' hsgn₂
  have hC : (S₂.side i₂).reverse ∈ segs₂ := hrim₂.mem_segs.1 _
    (List.mem_append_right _ (List.mem_map.2 ⟨i₂, hrim₂.covered i₂, rfl⟩))
  obtain ⟨a₂, ha₂⟩ : ∃ a₂, (S₂.side i₂).reverse.head? = some a₂ :=
    ⟨_, List.head?_eq_some_head (hrim₂.ne_nil _ hC)⟩
  obtain ⟨ha₂', hd₂⟩ := hrim₂.disc_head hPs₂ hS₂ hleaves₂ ha₂
  have hdl := hleaves₂
  simp only [TreeShape.leaves, TreeShape.last, List.map_cons, List.cons_append,
    List.nil_append, List.cons.injEq] at hdl ha₂'
  obtain ⟨hd0, hd2, hdR⟩ := hdl
  have hU' : b₂ ≠ a₂ := fun e => hn.1.1 (by rw [← hd0, e, hd₂])
  have hrest : a₂ ∉ rest.leaves σ₂ (σ₂ (σ₂ (σ₂ (σ₂ b₂)))) := fun e =>
    hn.2.1 (by rw [← hdR, ← hd₂]; exact List.mem_map_of_mem e)
  have hR' : σ₂ (σ₂ b₂) = a₂ := by
    rcases List.mem_cons.1 ha₂' with e | e
    · exact absurd e.symm hU'
    · exact ((List.mem_cons.1 e).resolve_right hrest).symm
  have hgraft : TreeShape.graft σ₂ a₂ (.leaf (.spike (.leaf .nil) rest)) TP b₂ =
      .leaf (.spike (.spike TP .nil) rest) := by
    rw [← hR'] at hU' hrest ⊢
    simp [TreeShape.graft, TreeShape.last, hU', TreeShape.graft_eq_self rest hrest]
  have hhead₂ : segs₂.head? ≠ some (S₂.side i₂).reverse := by
    have hw := hrim₂.segWord
    rw [List.map_cons] at hw
    cases hw with
    | leaf hr =>
      intro e
      have := List.inj_on_of_nodup_map hrim₂.nodup_circles (x := i₀) (by simp) (y := i₂)
        (by simp) (Option.some.inj e)
      exact hn.1.1 this
  obtain ⟨pair, b₀, arcs, segs, Ps, cs, σ, p, d, sgn, hrim, hPs, hPsj, hcs, hS, hl, hp, hj₀,
      hpair, hpair', hd₁, hd₂', hb, hval⟩ :=
    h₁.exists_bandTreeValue_tube_rims hdim r hr hw hs₁ hf₁ hconn₁ hχ₁ hjoin₁ hv₁ hpair₁ hpair₁'
      hrim₁ hPs₁ hS₁ hleaves₁ hTP hq₁ h₂ hs₂ hf₂ hconn₂ hχ₂ hjoin₂ hv₂ hpair₂ hpair₂' hrim₂ hPs₂
      hS₂ hleaves₂ hhead₂ ha₂ hT₂ hq₂ π c₂ c₁ hπ h hs hΓ₁ hΓ₂ hΓt
  simp only [hgraft] at hrim hS hl
  rw [if_neg hU'] at hj₀
  refine ⟨pair, b₀, arcs, segs, Ps, cs, σ, p, d, sgn, q₁, q₂, hrim, hPs, hPsj, ?_, hS, hl, hq₁,
    hq₂, hp, hj₀, hpair, hpair', fun x₁ hx₁ x₂ hx₂ φ hφ f hf => ?_⟩
  · rw [hcs, List.flatMap_cons, if_neg hn.1.1, List.flatMap_cons, if_pos rfl]
    exact congrArg (Sum.inr (disc₂ i₀) :: ·) (congrArg (cs₁.map _ ++ ·) ((List.flatMap_congr
      fun c hc => if_neg fun e => hn.2.1 (by rwa [← e])).trans List.map_eq_flatMap.symm))
  set w₁ : Rm₁ → DrinfeldCenter C := fun b =>
    treeColour (leftDualColours (fun i => some (S₁.colour i)) (d₁ b))
  set w₂ : Rm₂ → DrinfeldCenter C := fun b =>
    treeColour (leftDualColours (fun i => some (S₂.colour i)) (d₂ b))
  have ec : w₁ b₁ = z₁ := congrArg (fun i => treeColour (leftDualColours
    (fun i => some (S₁.colour i)) i)) hd₁
  have eA : w₂ b₂ = z i₀ := congrArg z hd0
  have eZ : w₂ (σ₂ (σ₂ b₂)) = z i₂ := congrArg z hd2
  have eF : z i₀ ⊗ ((z i₂ ⊗ 𝟙_ (DrinfeldCenter C)) ⊗ X₀) =
      TreeShape.block σ₂ w₂ (.leaf (.spike (.leaf .nil) rest)) b₂ := by
    rw [← eA, ← eZ, ← hX]; rfl
  obtain ⟨η, hη, hη', hG⟩ := hval x₁ hx₁ x₂ hx₂ (φ ≫ eqToHom (congrArg₂ (· ⊗ ·) ec hP).symm)
    (hφ.cast _) (f ≫ eqToHom eF) (hf.cast eF)
  subst hR'
  obtain ⟨F, E, hlegs⟩ := glued_leftLeaf (k := k) σ₂ η b₂ eA eZ hP ec hX φ
    ((leafColourIso (S₁.colour i₁)).hom ≫ c₁) ((leafColourIso (S₂.colour i₂)).hom ≫ c₂)
    (Function.update_of_ne hU' _ _) (hη' _ hU') (Function.update_self _ _ _) hη
    (fun y hy => ⟨_, hη' y fun e => hrest (e ▸ hy)⟩)
  have hG' := hG.cast (hb.symm.trans E)
  refine ⟨_, Eq.mp (congrArg (fun T => IsBandTreeValue k r w S pair b₀ sgn (pathSides Ps) T _ _ _)
    hgraft) hG', fun {A W V} j₀ u jX => ?_⟩
  rw [← hlegs f j₀ u jX]
  exact smul_comp_eqToHom_comp _ _ _ hb (hb.symm.trans E) _

end Value

section Inputs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {Rm Rm₁ Rm₂ κ κ₁ κ₂ : Type t} {S : BandShape C Rm κ} {S₁ : BandShape C Rm₁ κ₁}
  {S₂ : BandShape C Rm₂ κ₂}
  {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {o₁ : Orientation M₁} {o₂ : Orientation M₂}
  {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
  {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)} {Γ₁ : Set E₁} {Γ₂ : Set E₂}
  {j₁ : Rm₁ → D₁} {j₂ : Rm₂ → D₂} {disc₁ : κ₁ → F₁} {disc₂ : κ₂ → F₂}

/-- Signs that are an orientation along paired sides change at the partner. -/
theorem sgn_pair_of_orientation {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
    (q : Orientation M) {j : Rm → D} {pair : Rm → Rm} {sgn : Rm → Bool}
    (hp : ∀ b, q.1 (M.flip (j b)) = sgn b) {b : Rm} (hb : M.flip (j b) = j (pair b)) :
    sgn (pair b) = !sgn b := by
  rw [← hp, ← hp, ← hb]
  exact q.2 _

/-- **Pants glued at the right leg have a left leaf**: the circle and the colours of the other
leg, its place among the paths and the block of the branches behind it. -/
theorem IsBandIn.exists_leftLeaf_of_pants_right [RigidCategory C]
    (h₁ : IsBandIn S₁ M₁ o₁ base₁ Y₁ Γ₁ j₁ disc₁)
    (h₂ : IsBandIn S₂ M₂ o₂ base₂ Y₂ Γ₂ j₂ disc₂) {i₁ : κ₁} {cR cL cU : κ₂}
    {cs₁ : List κ₁} {σ₁ : Rm₁ → Rm₁} {d₁ : Rm₁ → κ₁} {b₁ : Rm₁} {TP : TreeShape}
    (hleaves₁ : ((TreeShape.leaf TP).leaves σ₁ b₁).map d₁ = i₁ :: cs₁) {P : DrinfeldCenter C}
    (hP : (TP.block σ₁ (fun b => treeColour (leftDualColours (fun i => some (S₁.colour i)) (d₁ b)))
      (σ₁ b₁) : DrinfeldCenter C) = P)
    {A₁ A₂ CL CU : List Rm₂} (hsideL : S₂.side cL = CL.reverse) (hCU : CU.tail ≠ [])
    {PU₁ PT₁ : List (List Rm₁)}
    {Γ : Set ((E₁ ⊕ E₂) ⊕ PUnit.{t + 1})} {j : Rm → (D₁ ⊕ D₂) ⊕ Bool}
    {disc : κ → {a : F₁ ⊕ F₂ // a ≠ Sum.inr (disc₂ cR)}}
    (h : IsBandIn S (tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1,
        face_sumBase base₁.2 base₂.2⟩ (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ cR)))
      (tubeOrientation _ (sumOrientation o₁ o₂) Sum.inl_ne_inr) (tubeBase _ _ Sum.inl_ne_inr)
      (tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ cR)) (Sum.elim Y₁ Y₂)) Γ j disc)
    {b₀ : Rm} {Ps : List (List Rm)} {cs : List κ} {σ : Rm → Rm} {d : Rm → κ}
    (hPsj : Ps.map (·.map j) = (PU₁ ++ PT₁).map (·.map fun b => Sum.inl (Sum.inl (j₁ b))) ++
      [A₁, A₂, CL, CU].map (·.map fun b => Sum.inl (Sum.inr (j₂ b))) ++ [[Sum.inr true]])
    (hcs : cs.map (fun c => (disc c).1) =
      Sum.inr (disc₂ cU) :: Sum.inr (disc₂ cL) :: cs₁.map (fun c => Sum.inl (disc₁ c)))
    (hl : ((TreeShape.leaf (.spike (.leaf .nil) (.spike (.spike TP .nil) .nil))).leaves σ b₀).map d
      = cs) :
    ∃ (iU iL : κ) (cs' : List κ) (PU PT : List (List Rm)),
      cs = iU :: iL :: cs' ∧ Ps = PU ++ (S.side iL).reverse :: PT ∧ pathSides PT ≠ [] ∧
      (disc iU).1 = Sum.inr (disc₂ cU) ∧ (disc iL).1 = Sum.inr (disc₂ cL) ∧
      S.colour iU = S₂.colour cU ∧ S.colour iL = S₂.colour cL ∧
      (S.side iL).length = (S₂.side cL).length ∧
      ((TreeShape.spike (.spike TP .nil) .nil).block σ
        (fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d b)))
          (σ (σ (σ (σ b₀)))) : DrinfeldCenter C) =
        (P ⊗ 𝟙_ (DrinfeldCenter C)) ⊗ 𝟙_ (DrinfeldCenter C) := by
  obtain ⟨iU, cs₀, rfl, hU, hcs⟩ := List.map_eq_cons_iff.1 hcs
  obtain ⟨iL, cs', rfl, hL, hcs⟩ := List.map_eq_cons_iff.1 hcs
  have hcol₂ : ∀ (i : κ) (c : κ₂), (disc i).1 = Sum.inr (disc₂ c) → S.colour i = S₂.colour c := by
    intro i c e
    have e' := (h.disc_tube i).2.2
    rw [e, Sum.elim_inr, h₂.colour_eq] at e'
    exact (Option.some_injective _ e').symm
  have hside : (S.side iL).map j =
      (S₂.side cL).map fun b => Sum.inl (Sum.inr (j₂ b)) := by
    rw [h.map_side_tube iL, hL]
    exact map_walk_sum_inr h₂ o₁ cL
  have hinj := List.map_injective_iff.2 h.cutRim.injective
  obtain ⟨Q, Q', rfl, -, hQ'⟩ := List.map_eq_append_iff.1
    (hPsj.trans (List.append_assoc _ _ _))
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hQ'
  obtain ⟨a₁, Q₁, rfl, -, hQ₁⟩ := List.map_eq_cons_iff.1 hQ'
  obtain ⟨a₂, Q₂, rfl, -, hQ₂⟩ := List.map_eq_cons_iff.1 hQ₁
  obtain ⟨cl, Q₃, rfl, hcl, hQ₃⟩ := List.map_eq_cons_iff.1 hQ₂
  obtain rfl : cl = (S.side iL).reverse := by
    refine hinj (hcl.trans ?_)
    rw [List.map_reverse, hside, hsideL, ← List.map_reverse, List.reverse_reverse]
  obtain ⟨cu, Q₄, rfl, hcu, -⟩ := List.map_eq_cons_iff.1 hQ₃
  refine ⟨iU, iL, cs', Q ++ [a₁, a₂], cu :: Q₄, rfl, by simp, fun e => hCU ?_, hU, hL,
    hcol₂ _ _ hU, hcol₂ _ _ hL, by simpa using congrArg List.length hside, ?_⟩
  · have e' := congrArg List.length hcu
    have e'' := (List.flatten_eq_nil_iff.1 e) _ (List.mem_map_of_mem List.mem_cons_self)
    simp only [List.reverse_eq_nil_iff] at e''
    simp only [List.length_map] at e'
    rw [← List.length_eq_zero_iff, List.length_tail] at e'' ⊢
    omega
  -- the branches behind the leaf have the colours of the glued part
  simp only [TreeShape.leaves, TreeShape.last, List.map_cons, List.cons_append, List.nil_append,
    List.append_nil, List.cons.injEq] at hl hleaves₁
  have hrow : (TP.leaves σ (σ (σ (σ (σ (σ (σ b₀))))))).map
      (fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d b))) =
      (TP.leaves σ₁ (σ₁ b₁)).map
        (fun b => treeColour (leftDualColours (fun i => some (S₁.colour i)) (d₁ b))) := by
    have e : cs'.map S.colour = cs₁.map S₁.colour := by
      refine List.map_injective_iff.2 (Option.some_injective _) ?_
      have e₁ := congrArg (List.map (Sum.elim Y₁ Y₂)) hcs
      simp only [List.map_map] at e₁ ⊢
      refine ((List.map_congr_left fun i _ => ?_).trans e₁).trans
        (List.map_congr_left fun c _ => ?_)
      · exact (h.disc_tube i).2.2.symm
      · exact h₁.colour_eq c
    have e' := congrArg (List.map fun Z : Center C =>
      treeColour (Option.map (fun W => (ᘁW : DrinfeldCenter C)) (some (Z : DrinfeldCenter C)))) e
    rw [← hl.2.2, ← hleaves₁.2, List.map_map, List.map_map, List.map_map, List.map_map] at e'
    exact e'
  obtain ⟨e, -⟩ := TreeShape.flatIso_of_row TP _ _ hrow
  simp only [TreeShape.block]
  rw [e.trans hP]
  rfl

end Inputs

end ShortProofs.TuraevViroExtended

end
