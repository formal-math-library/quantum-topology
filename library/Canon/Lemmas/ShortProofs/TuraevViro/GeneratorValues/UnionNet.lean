/-
Coloured graphs of two parts as coloured graphs of the union.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Operator
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.NetRelabel
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.StateNets
import Canon.Lemmas.StringNet.ExtendedEdgeLoops
import Canon.Lemmas.StringNet.ExtendedReorient

/-!
# The coloured graphs of a union

Two coloured graphs on the parts of a union are side by side one coloured graph on the whole.
This is bilinear, agrees with the union of states, and carries fixed graphs to fixed graphs.

## Main definitions

* `partVertex`, `unionVertices`: vertices of the parts as vertices of the whole.
* `netUnion`: two coloured graphs side by side.

## Main results

* `netUnion_mk`: its value on the classes of graphs.
* `netUnion_comm`: the order of the parts does not matter.
* `stateNetEquiv_spaceUnion`: it is the union of states.
* `netUnion_mem_fixedNets`: fixed graphs side by side are fixed.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open ShortProofs.TuraevViro (CellEmbedding)
open TuraevViro.Excision (leftDualColours)
open scoped TensorProduct

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D V E F : Type t} [Finite D₁] [Finite D₂] [Finite D]
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {o₁ : Orientation M₁} {b₁ : F₁ → D₁}
  {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {o₂ : Orientation M₂} {b₂ : F₂ → D₂}
  {M : CombinatorialMapB D V E F} {o : Orientation M} {b : F → D}

section Vertices

variable (ι : CellEmbedding M₁ o₁ b₁ M o b) {A₁ : D₁ → C} {A : D → C}
  (hA : ∀ d, A₁ d = A (ι.dart d)) {Y₁ : F₁ → Option (Center C)} {Y : F → Option (Center C)}
  (hY : ∀ f, Y₁ f = Y (ι.face f))

/-- The vertex in a 2-cell of a part as one in its image. -/
def partVertex (f : F₁) (ψ : discSource (Y₁ f) ⟶ listObj A₁ (walk M₁ (b₁ f))) :
    discSource (Y (ι.face f)) ⟶ listObj A (walk M (b (ι.face f))) :=
  eqToHom (congrArg discSource (hY f).symm) ≫ ψ ≫
    eqToHom (listObj_eq_of_map hA (ι.walk_map f))

/-- Morphisms of the legs act in the part as in the whole. -/
theorem partVertex_comp_listMap {B₁ : D₁ → C} {B : D → C} (hB : ∀ d, B₁ d = B (ι.dart d))
    (u₁ : ∀ d, A₁ d ⟶ B₁ d) (u : ∀ d, A d ⟶ B d)
    (hu : ∀ d, u₁ d ≫ eqToHom (hB d) = eqToHom (hA d) ≫ u (ι.dart d)) (f : F₁)
    (ψ : discSource (Y₁ f) ⟶ listObj A₁ (walk M₁ (b₁ f))) :
    partVertex ι hB hY f (ψ ≫ listMap u₁ (walk M₁ (b₁ f))) =
      partVertex ι hA hY f ψ ≫ listMap u (walk M (b (ι.face f))) := by
  simp only [partVertex, Category.assoc]
  exact congrArg (_ ≫ ψ ≫ ·)
    (listMap_eqToHom_map ι.dart u₁ u (fun d => ⟨_, _, hu d⟩) (ι.walk_map f) _ _)

end Vertices

section Union

variable {ι₁ : CellEmbedding M₁ o₁ b₁ M o b} {ι₂ : CellEmbedding M₂ o₂ b₂ M o b}
  (h : CellEmbedding.IsUnion ι₁ ι₂)

include h in
/-- The parts in the other order make up the whole. -/
theorem isUnion_symm : CellEmbedding.IsUnion ι₂ ι₁ := by
  have key : ∀ {α β γ : Type t} {f : α → γ} {g : β → γ}, Function.Bijective (Sum.elim f g) →
      Function.Bijective (Sum.elim g f) := fun {α β γ f g} hb => by
    rw [show Sum.elim g f = Sum.elim f g ∘ Equiv.sumComm β α from
      funext fun x => by cases x <;> rfl]
    exact hb.comp (Equiv.sumComm β α).bijective
  exact ⟨key h.vert, key h.edge, key h.face⟩

variable {A₁ : D₁ → C} {A₂ : D₂ → C} {A : D → C} (hA₁ : ∀ d, A₁ d = A (ι₁.dart d))
  (hA₂ : ∀ d, A₂ d = A (ι₂.dart d)) {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)}
  {Y : F → Option (Center C)} (hY₁ : ∀ f, Y₁ f = Y (ι₁.face f))
  (hY₂ : ∀ f, Y₂ f = Y (ι₂.face f))
  (ψ₁ : ∀ f, discSource (Y₁ f) ⟶ listObj A₁ (walk M₁ (b₁ f)))
  (ψ₂ : ∀ f, discSource (Y₂ f) ⟶ listObj A₂ (walk M₂ (b₂ f)))

/-- The vertices of both parts as vertices of the whole. -/
def unionVertices : ∀ f, discSource (Y f) ⟶ listObj A (walk M (b f)) :=
  Equiv.piCongrLeft (fun f => discSource (Y f) ⟶ listObj A (walk M (b f)))
    (Equiv.ofBijective _ h.face) fun z =>
      Sum.rec (motive := fun z => discSource (Y (Sum.elim ι₁.face ι₂.face z)) ⟶
          listObj A (walk M (b (Sum.elim ι₁.face ι₂.face z))))
        (fun f => partVertex ι₁ hA₁ hY₁ f (ψ₁ f)) (fun f => partVertex ι₂ hA₂ hY₂ f (ψ₂ f)) z

/-- The vertices of the whole over the first part. -/
theorem unionVertices_left (f : F₁) :
    unionVertices h hA₁ hA₂ hY₁ hY₂ ψ₁ ψ₂ (ι₁.face f) = partVertex ι₁ hA₁ hY₁ f (ψ₁ f) :=
  Equiv.piCongrLeft_apply_apply (fun f => discSource (Y f) ⟶ listObj A (walk M (b f)))
    (Equiv.ofBijective _ h.face) _ (Sum.inl f)

/-- The vertices of the whole over the second part. -/
theorem unionVertices_right (f : F₂) :
    unionVertices h hA₁ hA₂ hY₁ hY₂ ψ₁ ψ₂ (ι₂.face f) = partVertex ι₂ hA₂ hY₂ f (ψ₂ f) :=
  Equiv.piCongrLeft_apply_apply (fun f => discSource (Y f) ⟶ listObj A (walk M (b f)))
    (Equiv.ofBijective _ h.face) _ (Sum.inr f)

/-- Morphisms of the legs act part by part. -/
theorem unionVertices_comp_listMap {B₁ : D₁ → C} {B₂ : D₂ → C} {B : D → C}
    (hB₁ : ∀ d, B₁ d = B (ι₁.dart d)) (hB₂ : ∀ d, B₂ d = B (ι₂.dart d))
    (u₁ : ∀ d, A₁ d ⟶ B₁ d) (u₂ : ∀ d, A₂ d ⟶ B₂ d) (u : ∀ d, A d ⟶ B d)
    (hu₁ : ∀ d, u₁ d ≫ eqToHom (hB₁ d) = eqToHom (hA₁ d) ≫ u (ι₁.dart d))
    (hu₂ : ∀ d, u₂ d ≫ eqToHom (hB₂ d) = eqToHom (hA₂ d) ≫ u (ι₂.dart d)) :
    unionVertices h hB₁ hB₂ hY₁ hY₂ (fun f => ψ₁ f ≫ listMap u₁ (walk M₁ (b₁ f)))
        (fun f => ψ₂ f ≫ listMap u₂ (walk M₂ (b₂ f))) =
      fun f => unionVertices h hA₁ hA₂ hY₁ hY₂ ψ₁ ψ₂ f ≫ listMap u (walk M (b f)) := by
  funext f
  obtain ⟨f | f, rfl⟩ := h.face.surjective f
  · simp only [Sum.elim_inl, unionVertices_left]
    exact partVertex_comp_listMap ι₁ hA₁ hY₁ hB₁ u₁ u hu₁ f (ψ₁ f)
  · simp only [Sum.elim_inr, unionVertices_right]
    exact partVertex_comp_listMap ι₂ hA₂ hY₂ hB₂ u₂ u hu₂ f (ψ₂ f)

/-- Colours of the edges of both parts as colours of those of the whole. -/
def unionColour (X₁ : E₁ → C) (X₂ : E₂ → C) (e : E) : C :=
  Sum.elim X₁ X₂ ((Equiv.ofBijective _ h.edge).symm e)

omit [Category.{v} C] [MonoidalCategory C] in
/-- The colours of the whole over the first part. -/
theorem unionColour_left (X₁ : E₁ → C) (X₂ : E₂ → C) (e : E₁) :
    X₁ e = unionColour h X₁ X₂ (ι₁.edge e) :=
  congrArg (Sum.elim X₁ X₂) ((Equiv.ofBijective _ h.edge).symm_apply_apply (Sum.inl e)).symm

omit [Category.{v} C] [MonoidalCategory C] in
/-- The colours of the whole over the second part. -/
theorem unionColour_right (X₁ : E₁ → C) (X₂ : E₂ → C) (e : E₂) :
    X₂ e = unionColour h X₁ X₂ (ι₂.edge e) :=
  congrArg (Sum.elim X₁ X₂) ((Equiv.ofBijective _ h.edge).symm_apply_apply (Sum.inr e)).symm

variable [RightRigidCategory C] (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- The class of two coloured graphs side by side. -/
def unionMk (X₁ : E₁ → C) (X₂ : E₂ → C)
    (ψ₁ : ∀ f, discSource (Y₁ f) ⟶ boundaryWord M₁ o₁ b₁ X₁ f)
    (ψ₂ : ∀ f, discSource (Y₂ f) ⟶ boundaryWord M₂ o₂ b₂ X₂ f) : extendedSpace k C M o b Y :=
  extendedMk k M o b Y (unionColour h X₁ X₂)
    (unionVertices h (A := leg M o (unionColour h X₁ X₂))
      (ι₁.leg_eq (unionColour_left h X₁ X₂)) (ι₂.leg_eq (unionColour_right h X₁ X₂)) hY₁ hY₂ ψ₁ ψ₂)

/-- A coloured graph that restricts to two graphs is the two side by side. -/
theorem extendedMk_eq_unionMk {X₁ : E₁ → C} {X₂ : E₂ → C}
    (ψ₁ : ∀ f, discSource (Y₁ f) ⟶ boundaryWord M₁ o₁ b₁ X₁ f)
    (ψ₂ : ∀ f, discSource (Y₂ f) ⟶ boundaryWord M₂ o₂ b₂ X₂ f) {X : E → C}
    (hX₁ : ∀ e, X₁ e = X (ι₁.edge e)) (hX₂ : ∀ e, X₂ e = X (ι₂.edge e))
    (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o b X f)
    (hψ₁ : ∀ f, ψ (ι₁.face f) = partVertex ι₁ (ι₁.leg_eq hX₁) hY₁ f (ψ₁ f))
    (hψ₂ : ∀ f, ψ (ι₂.face f) = partVertex ι₂ (ι₂.leg_eq hX₂) hY₂ f (ψ₂ f)) :
    extendedMk k M o b Y X ψ = unionMk h hY₁ hY₂ k X₁ X₂ ψ₁ ψ₂ := by
  have hX : X = unionColour h X₁ X₂ := funext fun e => by
    obtain ⟨e | e, rfl⟩ := h.edge.surjective e
    exacts [(hX₁ e).symm.trans (unionColour_left h X₁ X₂ e),
      (hX₂ e).symm.trans (unionColour_right h X₁ X₂ e)]
  refine extendedMk_eq_extendedMk_of_eqToHom k Y hX _ _ fun f e => ?_
  obtain ⟨f | f, rfl⟩ := h.face.surjective f
  · simp only [Sum.elim_inl, unionVertices_left, hψ₁, partVertex, Category.assoc]
    exact congrArg (_ ≫ _ ≫ ·) (eqToHom_trans _ _)
  · simp only [Sum.elim_inr, unionVertices_right, hψ₂, partVertex, Category.assoc]
    exact congrArg (_ ≫ _ ≫ ·) (eqToHom_trans _ _)

/-- Two coloured graphs side by side are additive in each vertex of the first. -/
theorem unionMk_add_left {X₁ : E₁ → C} {X₂ : E₂ → C}
    (ψ ψ' ψ'' : ∀ f, discSource (Y₁ f) ⟶ boundaryWord M₁ o₁ b₁ X₁ f)
    (φ : ∀ f, discSource (Y₂ f) ⟶ boundaryWord M₂ o₂ b₂ X₂ f) (g : F₁)
    (hne : ∀ f, f ≠ g → ψ' f = ψ f ∧ ψ'' f = ψ f) (hg : ψ g = ψ' g + ψ'' g) :
    unionMk h hY₁ hY₂ k X₁ X₂ ψ φ =
      unionMk h hY₁ hY₂ k X₁ X₂ ψ' φ + unionMk h hY₁ hY₂ k X₁ X₂ ψ'' φ := by
  refine extendedMk_add (ι₁.face g) (fun f hf => ?_) ?_
  · obtain ⟨f | f, rfl⟩ := h.face.surjective f
    · obtain ⟨h', h''⟩ := hne f fun e => hf (congrArg ι₁.face e)
      simp only [Sum.elim_inl, unionVertices_left, h', h'', and_self]
    · simp only [Sum.elim_inr, unionVertices_right, and_self]
  · simp only [unionVertices_left, partVertex, hg, Preadditive.comp_add, Preadditive.add_comp]

/-- Two coloured graphs side by side are homogeneous in each vertex of the first. -/
theorem unionMk_smul_left {X₁ : E₁ → C} {X₂ : E₂ → C}
    (ψ ψ' : ∀ f, discSource (Y₁ f) ⟶ boundaryWord M₁ o₁ b₁ X₁ f)
    (φ : ∀ f, discSource (Y₂ f) ⟶ boundaryWord M₂ o₂ b₂ X₂ f) (g : F₁) (c : k)
    (hne : ∀ f, f ≠ g → ψ' f = ψ f) (hg : ψ g = c • ψ' g) :
    unionMk h hY₁ hY₂ k X₁ X₂ ψ φ = c • unionMk h hY₁ hY₂ k X₁ X₂ ψ' φ := by
  refine extendedMk_smul (ι₁.face g) c (fun f hf => ?_) ?_
  · obtain ⟨f | f, rfl⟩ := h.face.surjective f
    · simp only [Sum.elim_inl, unionVertices_left, hne f fun e => hf (congrArg ι₁.face e)]
    · simp only [Sum.elim_inr, unionVertices_right]
  · simp only [unionVertices_left, partVertex, hg, Linear.comp_smul, Linear.smul_comp]

/-- Two coloured graphs side by side in the other order. -/
theorem unionMk_comm (X₁ : E₁ → C) (X₂ : E₂ → C)
    (ψ₁ : ∀ f, discSource (Y₁ f) ⟶ boundaryWord M₁ o₁ b₁ X₁ f)
    (ψ₂ : ∀ f, discSource (Y₂ f) ⟶ boundaryWord M₂ o₂ b₂ X₂ f) :
    unionMk (isUnion_symm h) hY₂ hY₁ k X₂ X₁ ψ₂ ψ₁ = unionMk h hY₁ hY₂ k X₁ X₂ ψ₁ ψ₂ :=
  extendedMk_eq_unionMk h hY₁ hY₂ k ψ₁ ψ₂ (unionColour_right (isUnion_symm h) X₂ X₁)
    (unionColour_left (isUnion_symm h) X₂ X₁) _ (fun f => unionVertices_right _ _ _ _ _ _ _ f)
    fun f => unionVertices_left _ _ _ _ _ _ _ f

/-- Morphisms slide along the strands of two graphs side by side. -/
theorem unionMk_slide (a : E → Arrow C)
    (μ₁ : ∀ f, discSource (Y₁ f) ⟶ listObj (fun d => mixed (o₁.1 d)
      (a (ι₁.edge (M₁.edge d))).left (a (ι₁.edge (M₁.edge d))).right) (walk M₁ (b₁ f)))
    (μ₂ : ∀ f, discSource (Y₂ f) ⟶ listObj (fun d => mixed (o₂.1 d)
      (a (ι₂.edge (M₂.edge d))).left (a (ι₂.edge (M₂.edge d))).right) (walk M₂ (b₂ f))) :
    unionMk h hY₁ hY₂ k (fun e => (a (ι₁.edge e)).left) (fun e => (a (ι₂.edge e)).left)
        (fun f => μ₁ f ≫
          listMap (fun d => toSource (o₁.1 d) (a (ι₁.edge (M₁.edge d))).hom) _)
        (fun f => μ₂ f ≫
          listMap (fun d => toSource (o₂.1 d) (a (ι₂.edge (M₂.edge d))).hom) _) =
      unionMk h hY₁ hY₂ k (fun e => (a (ι₁.edge e)).right) (fun e => (a (ι₂.edge e)).right)
        (fun f => μ₁ f ≫
          listMap (fun d => toTarget (o₁.1 d) (a (ι₁.edge (M₁.edge d))).hom) _)
        (fun f => μ₂ f ≫
          listMap (fun d => toTarget (o₂.1 d) (a (ι₂.edge (M₂.edge d))).hom) _) := by
  have hm₁ : ∀ d, mixed (o₁.1 d) (a (ι₁.edge (M₁.edge d))).left
      (a (ι₁.edge (M₁.edge d))).right = mixed (o.1 (ι₁.dart d))
        (a (M.edge (ι₁.dart d))).left (a (M.edge (ι₁.dart d))).right := fun d => by
    rw [ι₁.map_orientation, ι₁.map_edge]
  have hm₂ : ∀ d, mixed (o₂.1 d) (a (ι₂.edge (M₂.edge d))).left
      (a (ι₂.edge (M₂.edge d))).right = mixed (o.1 (ι₂.dart d))
        (a (M.edge (ι₂.dart d))).left (a (M.edge (ι₂.dart d))).right := fun d => by
    rw [ι₂.map_orientation, ι₂.map_edge]
  have hs : ∀ (s s' : Bool) (e e' : E) (_ : s' = s) (_ : e' = e) (p) (q),
      toSource s (a e).hom ≫ eqToHom q = eqToHom p ≫ toSource s' (a e').hom := by
    rintro s _ e _ rfl rfl p q
    simp
  have ht : ∀ (s s' : Bool) (e e' : E) (_ : s' = s) (_ : e' = e) (p) (q),
      toTarget s (a e).hom ≫ eqToHom q = eqToHom p ≫ toTarget s' (a e').hom := by
    rintro s _ e _ rfl rfl p q
    simp
  let μ := unionVertices h (A := fun d => mixed (o.1 d) (a (M.edge d)).left (a (M.edge d)).right)
    hm₁ hm₂ hY₁ hY₂ μ₁ μ₂
  refine ((extendedMk_eq_unionMk h hY₁ hY₂ k _ _ (X := fun e => (a e).left) (fun _ => rfl)
    (fun _ => rfl) (fun f => μ f ≫ listMap (fun d => toSource (o.1 d) (a (M.edge d)).hom) _)
    (fun f => ?_) fun f => ?_).symm.trans (extendedMk_slide (fun e => (a e).hom) μ)).trans
    (extendedMk_eq_unionMk h hY₁ hY₂ k _ _ (X := fun e => (a e).right) (fun _ => rfl)
      (fun _ => rfl) _ (fun f => ?_) fun f => ?_)
  · simp only [μ, unionVertices_left]
    exact (partVertex_comp_listMap ι₁ _ hY₁ _ _ _ (fun d => hs _ _ _ _
      (ι₁.map_orientation d).symm (ι₁.map_edge d).symm _ _) f (μ₁ f)).symm
  · simp only [μ, unionVertices_right]
    exact (partVertex_comp_listMap ι₂ _ hY₂ _ _ _ (fun d => hs _ _ _ _
      (ι₂.map_orientation d).symm (ι₂.map_edge d).symm _ _) f (μ₂ f)).symm
  · simp only [μ, unionVertices_left]
    exact (partVertex_comp_listMap ι₁ _ hY₁ _ _ _ (fun d => ht _ _ _ _
      (ι₁.map_orientation d).symm (ι₁.map_edge d).symm _ _) f (μ₁ f)).symm
  · simp only [μ, unionVertices_right]
    exact (partVertex_comp_listMap ι₂ _ hY₂ _ _ _ (fun d => ht _ _ _ _
      (ι₂.map_orientation d).symm (ι₂.map_edge d).symm _ _) f (μ₂ f)).symm

/-- Morphisms slide along the strands of the first of two graphs side by side. -/
theorem unionMk_slide_left {X₁ X₁' : E₁ → C} (g : ∀ e, X₁ e ⟶ X₁' e) {X₂ : E₂ → C}
    (μ : ∀ f, discSource (Y₁ f) ⟶ listObj (fun d => mixed (o₁.1 d) (X₁ (M₁.edge d))
      (X₁' (M₁.edge d))) (walk M₁ (b₁ f)))
    (φ : ∀ f, discSource (Y₂ f) ⟶ boundaryWord M₂ o₂ b₂ X₂ f) :
    unionMk h hY₁ hY₂ k X₁ X₂
        (fun f => μ f ≫ listMap (fun d => toSource (o₁.1 d) (g (M₁.edge d))) _) φ =
      unionMk h hY₁ hY₂ k X₁' X₂
        (fun f => μ f ≫ listMap (fun d => toTarget (o₁.1 d) (g (M₁.edge d))) _) φ := by
  have H : ∀ (a₁ : E₁ → Arrow C) (a₂ : E₂ → Arrow C)
      (μ₁ : ∀ f, discSource (Y₁ f) ⟶ listObj (fun d => mixed (o₁.1 d) (a₁ (M₁.edge d)).left
        (a₁ (M₁.edge d)).right) (walk M₁ (b₁ f)))
      (μ₂ : ∀ f, discSource (Y₂ f) ⟶ listObj (fun d => mixed (o₂.1 d) (a₂ (M₂.edge d)).left
        (a₂ (M₂.edge d)).right) (walk M₂ (b₂ f))),
      unionMk h hY₁ hY₂ k (fun e => (a₁ e).left) (fun e => (a₂ e).left)
          (fun f => μ₁ f ≫ listMap (fun d => toSource (o₁.1 d) (a₁ (M₁.edge d)).hom) _)
          (fun f => μ₂ f ≫ listMap (fun d => toSource (o₂.1 d) (a₂ (M₂.edge d)).hom) _) =
        unionMk h hY₁ hY₂ k (fun e => (a₁ e).right) (fun e => (a₂ e).right)
          (fun f => μ₁ f ≫ listMap (fun d => toTarget (o₁.1 d) (a₁ (M₁.edge d)).hom) _)
          (fun f => μ₂ f ≫ listMap (fun d => toTarget (o₂.1 d) (a₂ (M₂.edge d)).hom) _) := by
    intro a₁ a₂
    obtain ⟨a, rfl, rfl⟩ : ∃ a : E → Arrow C,
        (fun e => a (ι₁.edge e)) = a₁ ∧ (fun e => a (ι₂.edge e)) = a₂ :=
      ⟨fun e => Sum.elim a₁ a₂ ((Equiv.ofBijective _ h.edge).symm e),
        funext fun e => congrArg (Sum.elim a₁ a₂)
          ((Equiv.ofBijective _ h.edge).symm_apply_apply (Sum.inl e)),
        funext fun e => congrArg (Sum.elim a₁ a₂)
          ((Equiv.ofBijective _ h.edge).symm_apply_apply (Sum.inr e))⟩
    exact unionMk_slide h hY₁ hY₂ k a
  have hφ : ∀ f, φ f = φ f ≫ listMap (fun d => 𝟙 (leg M₂ o₂ X₂ d)) (walk M₂ (b₂ f)) := fun f =>
    by rw [listMap_id, Category.comp_id]
  have hone : ∀ (s : Bool) (Z : C),
      signedHom s (Iso.refl Z) = 𝟙 (signed s Z) := fun s Z => by
    cases s
    exacts [rightAdjointMate_id, rfl]
  have := H (fun e => Arrow.mk (g e)) (fun e => Arrow.mk (Iso.refl (X₂ e)).hom) μ fun f => φ f ≫
    listMap (fun d => signedToMixedIso (o₂.1 d) (Iso.refl (X₂ (M₂.edge d)))) (walk M₂ (b₂ f))
  simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, Category.assoc, ← listMap_comp,
    signedToMixedIso_comp_toSource, signedToMixedIso_comp_toTarget, hone] at this
  simpa only [← hφ] using this

/-- **Two coloured graphs side by side**, as a bilinear map of the spaces. -/
def netUnion :
    extendedSpace k C M₁ o₁ b₁ Y₁ →ₗ[k] extendedSpace k C M₂ o₂ b₂ Y₂ →ₗ[k]
      extendedSpace k C M o b Y :=
  extendedLift
    (fun X₁ ψ => extendedLift (fun X₂ φ => unionMk h hY₁ hY₂ k X₁ X₂ ψ φ)
      (fun X₂ φ φ' φ'' g hne hg => by
        simp only [← unionMk_comm h hY₁ hY₂ k]
        exact unionMk_add_left (isUnion_symm h) hY₂ hY₁ k φ φ' φ'' ψ g hne hg)
      (fun X₂ φ φ' g c hne hg => by
        simp only [← unionMk_comm h hY₁ hY₂ k]
        exact unionMk_smul_left (isUnion_symm h) hY₂ hY₁ k φ φ' ψ g c hne hg)
      fun X₂ X₂' g μ => by
        simp only [← unionMk_comm h hY₁ hY₂ k]
        exact unionMk_slide_left (isUnion_symm h) hY₂ hY₁ k g μ ψ)
    (fun X₁ ψ ψ' ψ'' g hne hg => extendedHom_ext fun X₂ φ => by
      simp only [LinearMap.add_apply, extendedLift_mk]
      exact unionMk_add_left h hY₁ hY₂ k ψ ψ' ψ'' φ g hne hg)
    (fun X₁ ψ ψ' g c hne hg => extendedHom_ext fun X₂ φ => by
      simp only [LinearMap.smul_apply, extendedLift_mk]
      exact unionMk_smul_left h hY₁ hY₂ k ψ ψ' φ g c hne hg)
    fun X₁ X₁' g μ => extendedHom_ext fun X₂ φ => by
      simp only [extendedLift_mk]
      exact unionMk_slide_left h hY₁ hY₂ k g μ φ

/-- Two classes of graphs side by side. -/
theorem netUnion_mk (X₁ : E₁ → C) (X₂ : E₂ → C)
    (ψ₁ : ∀ f, discSource (Y₁ f) ⟶ boundaryWord M₁ o₁ b₁ X₁ f)
    (ψ₂ : ∀ f, discSource (Y₂ f) ⟶ boundaryWord M₂ o₂ b₂ X₂ f) :
    netUnion h hY₁ hY₂ k (extendedMk k M₁ o₁ b₁ Y₁ X₁ ψ₁) (extendedMk k M₂ o₂ b₂ Y₂ X₂ ψ₂) =
      unionMk h hY₁ hY₂ k X₁ X₂ ψ₁ ψ₂ := by
  rw [netUnion, extendedLift_mk, extendedLift_mk]

/-- Bilinear maps of two spaces of coloured graphs agree when they do on graphs. -/
theorem netUnion_hom_ext {N : Type*} [AddCommGroup N] [Module k N]
    {φ φ' : extendedSpace k C M₁ o₁ b₁ Y₁ →ₗ[k] extendedSpace k C M₂ o₂ b₂ Y₂ →ₗ[k] N}
    (H : ∀ X₁ ψ₁ X₂ ψ₂, φ (extendedMk k M₁ o₁ b₁ Y₁ X₁ ψ₁) (extendedMk k M₂ o₂ b₂ Y₂ X₂ ψ₂) =
      φ' (extendedMk k M₁ o₁ b₁ Y₁ X₁ ψ₁) (extendedMk k M₂ o₂ b₂ Y₂ X₂ ψ₂)) : φ = φ' :=
  extendedHom_ext fun X₁ ψ₁ => extendedHom_ext fun X₂ ψ₂ => H X₁ ψ₁ X₂ ψ₂

/-- The order of the parts does not matter. -/
theorem netUnion_comm (x : extendedSpace k C M₁ o₁ b₁ Y₁)
    (y : extendedSpace k C M₂ o₂ b₂ Y₂) :
    netUnion (isUnion_symm h) hY₂ hY₁ k y x = netUnion h hY₁ hY₂ k x y := by
  suffices key : (netUnion (isUnion_symm h) hY₂ hY₁ k).flip = netUnion h hY₁ hY₂ k from
    LinearMap.congr_fun (LinearMap.congr_fun key x) y
  refine netUnion_hom_ext k fun X₁ ψ₁ X₂ ψ₂ => ?_
  rw [LinearMap.flip_apply, netUnion_mk, netUnion_mk, unionMk_comm]

end Union

section States

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {ι₁ : CellEmbedding M₁ o₁ base₁.1 M o base.1} {ι₂ : CellEmbedding M₂ o₂ base₂.1 M o base.1}
  (h : CellEmbedding.IsUnion ι₁ ι₂) {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)}
  {Y : F → Option (Center C)} (hY₁ : ∀ f, Y₁ f = Y (ι₁.face f))
  (hY₂ : ∀ f, Y₂ f = Y (ι₂.face f))

include hY₁ in
omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] [IsFusion k C]
  [Preadditive C] [Linear k C] [PivotalCategoryB C] [Finite D₂] in
/-- The left dual colours of a part are those of its image. -/
theorem leftDualColours_part (f : F₁) :
    leftDualColours Y₁ f = leftDualColours Y (ι₁.face f) :=
  congrArg (fun y : Option (Center C) => (show Option (DrinfeldCenter C) from y).map
    fun Z => (ᘁZ : DrinfeldCenter C)) (hY₁ f)

variable (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

omit [IsSpherical C] in
/-- **States side by side are graphs side by side.** -/
theorem stateNetEquiv_spaceUnion (x : extendedStateSpace k C M₁ o₁ base₁ Y₁)
    (y : extendedStateSpace k C M₂ o₂ base₂ Y₂) :
    stateNetEquiv k M o base Y r (CellEmbedding.spaceUnion h k hY₁ hY₂ (x ⊗ₜ y)) =
      netUnion h (leftDualColours_part hY₁) (leftDualColours_part hY₂) k
        (stateNetEquiv k M₁ o₁ base₁ Y₁ r x) (stateNetEquiv k M₂ o₂ base₂ Y₂ r y) := by
  suffices key : (stateNetEquiv k M o base Y r).toLinearMap ∘ₗ
      CellEmbedding.spaceUnion h k hY₁ hY₂ = TensorProduct.lift
        ((netUnion h (leftDualColours_part hY₁) (leftDualColours_part hY₂) k).compl₁₂
          (stateNetEquiv k M₁ o₁ base₁ Y₁ r).toLinearMap
          (stateNetEquiv k M₂ o₂ base₂ Y₂ r).toLinearMap) from
    LinearMap.congr_fun key (x ⊗ₜ y)
  refine CellEmbedding.spaceUnion_hom_ext k fun l₁ u l₂ w => ?_
  induction u using PiTensorProduct.induction_on with
  | smul_tprod c u =>
    induction w using PiTensorProduct.induction_on with
    | smul_tprod c' w =>
      simp only [map_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
      refine congrArg (c' • ·) (congrArg (c • ·) ?_)
      classical
      set l := (CellEmbedding.splitEdges h (SimpleClass C)).symm (l₁, l₂) with hl
      have h₁ : ∀ e, l₁ e = l (ι₁.edge e) := fun e =>
        (CellEmbedding.splitEdges_symm_fst h (l₁, l₂) e).symm
      have h₂ : ∀ e, l₂ e = l (ι₂.edge e) := fun e =>
        (CellEmbedding.splitEdges_symm_snd h (l₁, l₂) e).symm
      obtain ⟨z, hz₁, hz₂⟩ := ShortProofs.TuraevViro.exists_eq_of_bijective_elim h.face
        (N := fun f => (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)))
        (fun f => ι₁.factorMap (fun e => congrArg (fun i : SimpleClass C => i.out) (h₁ e))
          hY₁ k f (u f))
        (fun f => ι₂.factorMap (fun e => congrArg (fun i : SimpleClass C => i.out) (h₂ e))
          hY₂ k f (w f))
      rw [LinearMap.comp_apply, CellEmbedding.spaceUnion_incl h k hY₁ hY₂ h₁ h₂,
        CellEmbedding.labelledUnion, ShortProofs.TuraevViro.tensorUnion_tprod h.face _ _ u w z
          hz₁ hz₂, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply]
      simp only [LinearEquiv.coe_coe, stateNetEquiv, LinearEquiv.trans_apply,
        TuraevViro.Excision.dualColourEquiv_tprod, TuraevViro.Excision.graphMapEquiv_apply,
        extendedWeightedDualGraphMap_discLabelIncl, discGraphClass_tprod, map_smul,
        LinearMap.smul_apply, smul_smul]
      have hprod : (∏ᶠ e, r.1 (l e)) = (∏ᶠ e, r.1 (l₁ e)) * ∏ᶠ e, r.1 (l₂ e) := by
        let _ : Fintype E := @Fintype.ofFinite _ (Finite.of_surjective M.edge M.edge_surjective)
        let _ : Fintype E₁ :=
          @Fintype.ofFinite _ (Finite.of_surjective M₁.edge M₁.edge_surjective)
        let _ : Fintype E₂ :=
          @Fintype.ofFinite _ (Finite.of_surjective M₂.edge M₂.edge_surjective)
        simp only [finprod_eq_prod_of_fintype, h₁, h₂]
        rw [← (Equiv.ofBijective _ h.edge).prod_comp fun e => r.1 (l e), Fintype.prod_sum_type]
        rfl
      rw [hprod]
      have key : ∀ (y y' : Option (Center C)) (hy : y' = y) {W W' : C} (hW : W' = W)
          (φ : 𝟙_ C ⟶ discWord y' W')
          (p : discSource ((show Option (DrinfeldCenter C) from y).map
              fun Z => (ᘁZ : DrinfeldCenter C)) =
            discSource ((show Option (DrinfeldCenter C) from y').map
              fun Z => (ᘁZ : DrinfeldCenter C))),
          discAdjunct ((show Option (DrinfeldCenter C) from y).map
              fun Z => (ᘁZ : DrinfeldCenter C))
              ((φ ≫ eqToHom (congrArg₂ discWord hy hW)) ≫ discWordMap
                (TuraevViro.Excision.exists_discHom_rightDual_leftDual
                  (show Option (DrinfeldCenter C) from y)).choose W) =
            eqToHom p ≫ discAdjunct ((show Option (DrinfeldCenter C) from y').map
                fun Z => (ᘁZ : DrinfeldCenter C))
              (φ ≫ discWordMap (TuraevViro.Excision.exists_discHom_rightDual_leftDual
                  (show Option (DrinfeldCenter C) from y')).choose W') ≫ eqToHom hW := by
        rintro y _ rfl W _ rfl φ p
        simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
        exact (Category.comp_id _).symm
      rw [mul_comm]
      refine congrArg (_ • ·) ((extendedMk_eq_unionMk h (leftDualColours_part hY₁)
        (leftDualColours_part hY₂) k _ _
        (fun e => congrArg (fun i : SimpleClass C => i.out) (h₁ e))
        (fun e => congrArg (fun i : SimpleClass C => i.out) (h₂ e)) _ (fun f => ?_)
          fun f => ?_).trans (netUnion_mk h _ _ k _ _ _ _).symm)
      · rw [hz₁ f]
        exact key (Y (ι₁.face f)) (Y₁ f) (hY₁ f) (ι₁.boundaryWord_eq
          (fun e => congrArg (fun i : SimpleClass C => i.out) (h₁ e)) f) (u f) _
      · rw [hz₂ f]
        exact key (Y (ι₂.face f)) (Y₂ f) (hY₂ f) (ι₂.boundaryWord_eq
          (fun e => congrArg (fun i : SimpleClass C => i.out) (h₂ e)) f) (w f) _
    | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
  | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]

include r in
/-- **Fixed graphs side by side are fixed.** -/
theorem netUnion_mem_fixedNets
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    {x : extendedSpace k C M₁ o₁ base₁.1 (leftDualColours Y₁)}
    {y : extendedSpace k C M₂ o₂ base₂.1 (leftDualColours Y₂)}
    (hx : x ∈ fixedNets k M₁ o₁ base₁.1 (leftDualColours Y₁))
    (hy : y ∈ fixedNets k M₂ o₂ base₂.1 (leftDualColours Y₂)) :
    netUnion h (leftDualColours_part hY₁) (leftDualColours_part hY₂) k x y ∈
      fixedNets k M o base.1 (leftDualColours Y) := by
  rw [← map_range_cylinder_stateNetEquiv k M₁ o₁ base₁ Y₁ r hdim] at hx
  rw [← map_range_cylinder_stateNetEquiv k M₂ o₂ base₂ Y₂ r hdim] at hy
  obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := hx
  obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := hy
  rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, ← stateNetEquiv_spaceUnion h hY₁ hY₂ r]
  exact stateNetEquiv_mem_fixedNets k M o base Y r hdim ⟨CellEmbedding.spaceUnion h k hY₁ hY₂
    (u ⊗ₜ w), LinearMap.congr_fun (CellEmbedding.cylinderOperator_union h k hY₁ hY₂ r) (u ⊗ₜ w)⟩

end States

end ShortProofs.TuraevViroExtended

end
