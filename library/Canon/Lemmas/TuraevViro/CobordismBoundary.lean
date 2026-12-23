import Canon.Lemmas.TuraevViro.Choices
import Canon.Lemmas.PiTensorProduct.SplitHom
import Canon.Lemmas.TuraevViro.BoundaryPiece
import Canon.StringNet.FaceDuality
import Canon.StringNet.SurfaceStateSpace
import Canon.TuraevViro.Cobordism
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The boundary of a combinatorial cobordism

The edges on the boundary of a cobordism are the edges of its two surfaces, and the state space of
the boundary is the space of linear maps between their state spaces.

## Main definitions

* `TuraevViro.CombinatorialCobordism.source`, `target`: the two surfaces as parts of the boundary.
* `TuraevViro.CombinatorialCobordism.boundaryHom`: a vector of the boundary as a linear map.

## Main results

* `TuraevViro.CombinatorialThreeManifold.freeDart_eq_of_eqvGen`: an oriented edge has at most one
  free side.
* `TuraevViro.CombinatorialCobordism.bijective_edge`: the edges of the surfaces are the edges on
  the boundary.
* `TuraevViro.CombinatorialCobordism.summandHom_tprod`, `bijective_summandHom`,
  `boundaryHom_lof`: the identification of the state space of the boundary with linear maps.
-/

universe w v u

namespace TuraevViro

open Function Relation CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct DirectSum

section Boundary

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]

namespace CombinatorialCobordism

variable {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  (M : CombinatorialCobordism N₁ N₂)

/-- The reversed first surface as a part of the boundary. -/
def source : BoundaryPiece M.manifold N₁.mirror :=
  ⟨fun d => M.side (.inl d), M.side.injective.comp Sum.inl_injective, M.step_inl,
    fun d => M.flip_class (.inl d)⟩

/-- The second surface as a part of the boundary. -/
def target : BoundaryPiece M.manifold N₂ :=
  ⟨fun d => M.side (.inr d), M.side.injective.comp Sum.inr_injective, M.step_inr,
    fun d => M.flip_class (.inr d)⟩

/-- The free 2-cells are the faces of the two surfaces. -/
theorem bijective_face :
    Function.Bijective (Sum.elim M.source.face M.target.face : F₁ ⊕ F₂ → _) := by
  have hno : ∀ d e, M.manifold.toCellGluing.faceOf (M.side (.inl d)).1 ≠
      M.manifold.toCellGluing.faceOf (M.side (.inr e)).1 := fun d e h => by
    obtain ⟨j, hj⟩ := M.manifold.exists_step_iterate_of_faceOf_eq h
    have hj' := (M.source.step_iterate j d).symm.trans hj
    exact Sum.inl_ne_inr (M.side.injective (Subtype.ext hj'))
  refine ⟨?_, fun t => ?_⟩
  · rintro (f | f) (g | g) h
    · exact congrArg _ (M.source.face_injective h)
    · exact absurd (congrArg Subtype.val h) (hno _ _)
    · exact absurd (congrArg Subtype.val h).symm (hno _ _)
    · exact congrArg _ (M.target.face_injective h)
  · obtain ⟨x, hx⟩ := M.manifold.exists_base_dart t
    obtain ⟨d, hd⟩ | ⟨d, hd⟩ : (∃ d, M.side (.inl d) = x) ∨ ∃ d, M.side (.inr d) = x := by
      obtain ⟨y, rfl⟩ := M.side.surjective x
      exact y.rec (fun d => .inl ⟨d, rfl⟩) fun d => .inr ⟨d, rfl⟩
    · refine ⟨.inl (N₁.mirror.face d), Subtype.ext ?_⟩
      rw [← hx, ← hd]
      exact M.source.face_apply d
    · refine ⟨.inr (N₂.face d), Subtype.ext ?_⟩
      rw [← hx, ← hd]
      exact M.target.face_apply d

/-- The first side of every face of the first surface: the one whose mirror image is the first
side of the free 2-cell. -/
noncomputable def sourceBase (b : M.manifold.FirstSides) :
    {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f} :=
  ⟨fun f => N₁.rot⁻¹ ((M.source.base b).1 f), fun f => by
    refine Eq.trans ((N₁.face_eq_iff _ _).2 ⟨-1, ?_⟩) ((M.source.base b).2 f)
    rw [zpow_neg, zpow_one, Equiv.Perm.inv_eq_iff_eq]
    change N₁.rot⁻¹ ((M.source.base b).1 f) = N₁.rot⁻¹ (N₁.flip (N₁.flip ((M.source.base b).1 f)))
    rw [N₁.flip_flip]⟩

/-- The mirror image of the first sides. -/
theorem mirrorBase_sourceBase (b : M.manifold.FirstSides) :
    (mirrorBase N₁ (M.sourceBase b)).1 = (M.source.base b).1 :=
  funext fun _ => N₁.rot.apply_symm_apply _

/-- The orientation of the edges of the first surface. -/
def sourceOrientation (o : M.manifold.EdgeOrientation) : Orientation N₁ :=
  ⟨(M.source.orientation o).1, (M.source.orientation o).2⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The word of a face of the reversed first surface. -/
theorem sourceWord_eq [Limits.HasZeroMorphisms C] [PivotalCategoryB C]
    (o : M.manifold.EdgeOrientation) (b : M.manifold.FirstSides)
    (l : M.manifold.BoundaryEdge → SimpleClass C) (f : F₁) :
    listObj (M.manifold.freeLabel o l) (M.manifold.freeSides b (M.source.face f)) =
      boundaryWord N₁.mirror (mirrorOrientation N₁ (M.sourceOrientation o))
        (mirrorBase N₁ (M.sourceBase b)).1 (fun e => (l (M.source.edge e)).out) f := by
  rw [M.mirrorBase_sourceBase]
  exact M.source.word_eq o b l f

end CombinatorialCobordism

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}

open Classical in
/-- The identification of one summand of the state space of the boundary with linear maps from a
summand of the state space of the first surface to one of the second: on every face of the first
the factor is read in the dual space. -/
noncomputable def CombinatorialCobordism.summandHom (M : CombinatorialCobordism N₁ N₂)
    (o : M.manifold.EdgeOrientation) (b : M.manifold.FirstSides)
    (l : M.manifold.BoundaryEdge → SimpleClass C) :
    (⨂[k] t : M.manifold.BoundaryFace,
        (𝟙_ C ⟶ listObj (M.manifold.freeLabel o l) (M.manifold.freeSides b t))) →ₗ[k]
      (labelledStateSpace k N₁ (M.sourceOrientation o) (M.sourceBase b)
          (fun e => (l (M.source.edge e)).out) →ₗ[k]
        labelledStateSpace k N₂ (M.target.orientation o) (M.target.base b)
          (fun e => (l (M.target.edge e)).out)) :=
  haveI : Finite F₁ := Finite.of_surjective _ N₁.face_surjective
  PiTensorProduct.splitHom (Equiv.ofBijective _ M.bijective_face)
    (V := fun t => 𝟙_ C ⟶ listObj (M.manifold.freeLabel o l) (M.manifold.freeSides b t))
    (fun f => (faceDuality N₁ (M.sourceOrientation o) k (fun e => (l (M.source.edge e)).out)
        (M.sourceBase b) f).toLinearMap ∘ₗ
      Linear.rightComp k (𝟙_ C) (eqToHom (M.sourceWord_eq o b l f)))
    fun f => Linear.rightComp k (𝟙_ C) (eqToHom (M.target.word_eq o b l f))

open Classical in
/-- The identification of the state space of the boundary of a cobordism with the linear maps
between the state spaces of its two surfaces, summand by summand. -/
noncomputable def CombinatorialCobordism.boundaryHom (M : CombinatorialCobordism N₁ N₂)
    (o : M.manifold.EdgeOrientation) (b : M.manifold.FirstSides) :
    M.manifold.boundarySpace k (C := C) o b →ₗ[k]
      (surfaceStateSpace k C N₁ (M.sourceOrientation o) (M.sourceBase b) →ₗ[k]
        surfaceStateSpace k C N₂ (M.target.orientation o) (M.target.base b)) :=
  DirectSum.toModule k _ _ fun l =>
    DirectSum.entryHom k
        (fun l₁ : E₁ → SimpleClass C =>
          labelledStateSpace k N₁ (M.sourceOrientation o) (M.sourceBase b) fun e => (l₁ e).out)
        (fun l₂ : E₂ → SimpleClass C =>
          labelledStateSpace k N₂ (M.target.orientation o) (M.target.base b) fun e => (l₂ e).out)
        (fun e => l (M.source.edge e)) (fun e => l (M.target.edge e)) ∘ₗ
      M.summandHom k o b l

end Boundary

namespace CombinatorialThreeManifold

variable (M : CombinatorialThreeManifold)

/-- An oriented edge of the manifold has at most one free side. -/
theorem freeDart_eq_of_eqvGen {x y : M.FreeDart}
    (h : EqvGen M.toCellGluing.SameDirection x.1 y.1) : x = y := by
  let r := M.toCellGluing.SameDirection
  have he : Equivalence (Join (ReflTransGen r)) :=
    equivalence_join_reflTransGen fun a b c hab hac => ⟨b, .refl, by rw [hab.2, ← hac.2]⟩
  have hj : ∀ {a c}, EqvGen r a c → Join (ReflTransGen r) a c := fun {a c} h => by
    induction h with
    | rel a b h => exact ⟨b, .single h, .refl⟩
    | refl a => exact he.refl a
    | symm _ _ _ ih => exact he.symm ih
    | trans _ _ _ _ _ ih ih' => exact he.trans ih ih'
  have hjoin := hj h
  obtain ⟨z, hx, hy⟩ := hjoin
  have hfree : ∀ (w : M.FreeDart) {z}, ReflTransGen r w.1 z → z = w.1 := fun w z hz => by
    rcases hz.cases_head with h | ⟨c, hc, -⟩
    · exact h.symm
    · exact absurd hc.1 w.2
  exact Subtype.ext ((hfree x hx).symm.trans (hfree y hy))

/-- Opposite oriented edges go to opposite oriented edges. -/
theorem eqvGen_flip {x y : Σ p, M.Dart p} (h : EqvGen M.toCellGluing.SameDirection x y) :
    EqvGen M.toCellGluing.SameDirection (M.toCellGluing.flip x) (M.toCellGluing.flip y) := by
  induction h with
  | rel x y h =>
    obtain ⟨hx, rfl⟩ := h
    refine .symm _ _ (.rel _ _ ⟨?_, ?_⟩)
    · rw [M.flip_flip', CellGluing.IsInterior, M.glue_glue]
      exact Ne.symm hx
    · rw [M.flip_flip', M.glue_glue]
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- Two sides along one edge of the manifold lie on one oriented edge or on opposite ones. -/
theorem eqvGen_or_of_edgeOf_eq {x y : Σ p, M.Dart p}
    (h : M.toCellGluing.edgeOf x = M.toCellGluing.edgeOf y) :
    EqvGen M.toCellGluing.SameDirection x y ∨
      EqvGen M.toCellGluing.SameDirection x (M.toCellGluing.flip y) := by
  let e : (Σ p, M.Dart p) → Σ p, M.Edge p := fun d => ⟨d.1, (M.sphere d.1).edge d.2⟩
  let Q : (Σ p, M.Dart p) → (Σ p, M.Dart p) → Prop := fun x y =>
    EqvGen M.toCellGluing.SameDirection x y ∨
      EqvGen M.toCellGluing.SameDirection x (M.toCellGluing.flip y)
  have hflip : ∀ {x y}, Q x y → Q x (M.toCellGluing.flip y) := fun {x y} h => h.symm.imp id fun h =>
    by rwa [M.flip_flip']
  have hsymm : ∀ {x y}, Q x y → Q y x := fun {x y} h => h.imp (.symm _ _) fun h => by
    have := M.eqvGen_flip h
    rw [M.flip_flip'] at this
    exact this.symm
  have htrans : ∀ {x y z}, Q x y → Q y z → Q x z := fun {x y z} h h' => by
    rcases h with h | h <;> rcases h' with h' | h'
    · exact .inl (h.trans _ _ _ h')
    · exact .inr (h.trans _ _ _ h')
    · exact .inr (h.trans _ _ _ (M.eqvGen_flip h'))
    · exact .inl (h.trans _ _ _ (by have := M.eqvGen_flip h'; rwa [M.flip_flip'] at this))
  have hfib : ∀ {x y}, e x = e y → Q x y := by
    rintro ⟨p, x⟩ ⟨q, y⟩ h
    obtain rfl : p = q := congrArg Sigma.fst h
    rcases ((M.sphere p).edge_eq_iff x y).1 (eq_of_heq (Sigma.mk.injEq .. ▸ h).2) with h | h
    · exact .inl (h ▸ .refl _)
    · refine .inr ?_
      subst h
      change EqvGen _ _ (⟨p, (M.sphere p).flip _⟩ : Σ p, M.Dart p)
      rw [(M.sphere p).flip_flip]
      exact .refl _
  have key : ∀ {a c : Σ p, M.Edge p}, EqvGen M.toCellGluing.SameEdge a c →
      ∀ x y, e x = a → e y = c → Q x y := by
    intro a c h
    induction h with
    | rel a c h =>
      obtain ⟨d, hd, rfl, rfl⟩ := h
      intro x y hx hy
      refine htrans (hfib hx) (htrans ?_ (hfib hy.symm))
      exact .inr (.rel _ _ ⟨hd, rfl⟩)
    | refl a => exact fun x y hx hy => hfib (hx.trans hy.symm)
    | symm _ _ _ ih => exact fun x y hx hy => hsymm (ih y x hy hx)
    | trans a b c _ _ ih ih' =>
      intro x y hx hy
      obtain ⟨z, hz⟩ := (M.sphere b.1).edge_surjective b.2
      exact htrans (ih x ⟨b.1, z⟩ hx (congrArg (Sigma.mk b.1) hz))
        (ih' ⟨b.1, z⟩ y (congrArg (Sigma.mk b.1) hz) hy)
  exact key (Quot.eqvGen_exact h) x y rfl rfl

end CombinatorialThreeManifold

namespace CombinatorialCobordism

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  (M : CombinatorialCobordism N₁ N₂)

/-- The edges of the two surfaces are the edges on the boundary. -/
theorem bijective_edge :
    Bijective (Sum.elim M.source.edge M.target.edge : E₁ ⊕ E₂ → M.manifold.BoundaryEdge) := by
  let ι : D₁ ⊕ D₂ → E₁ ⊕ E₂ := Sum.map N₁.edge N₂.edge
  have hι : Surjective ι := by
    rintro (e | e)
    · exact ⟨.inl _, congrArg Sum.inl (surjInv_eq N₁.edge_surjective e)⟩
    · exact ⟨.inr _, congrArg Sum.inr (surjInv_eq N₂.edge_surjective e)⟩
  have hedge : ∀ z, Sum.elim M.source.edge M.target.edge (ι z) =
      M.manifold.boundaryEdgeOf (M.side z) := by
    rintro (d | d)
    · exact M.source.edge_apply d
    · exact M.target.edge_apply d
  refine ⟨fun a b hab => ?_, fun e => ?_⟩
  · obtain ⟨x, rfl⟩ := hι a
    obtain ⟨y, rfl⟩ := hι b
    rw [hedge, hedge] at hab
    rcases M.manifold.eqvGen_or_of_edgeOf_eq (congrArg Subtype.val hab) with h | h
    · rw [M.side.injective (M.manifold.freeDart_eq_of_eqvGen h)]
    · rw [M.side.injective (M.manifold.freeDart_eq_of_eqvGen
        (h.trans _ _ _ (.symm _ _ (M.flip_class y))))]
      rcases y with y | y
      · exact congrArg Sum.inl (N₁.edge_flip_eq y)
      · exact congrArg Sum.inr (N₂.edge_flip_eq y)
  · obtain ⟨d, hd, he⟩ := e.2
    obtain ⟨z, hz⟩ := M.side.surjective ⟨d, hd⟩
    refine ⟨ι z, ?_⟩
    rw [hedge, hz]
    exact Subtype.ext he

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (o : M.manifold.EdgeOrientation) (b : M.manifold.FirstSides)

open Classical in
/-- On a product of colours of the free 2-cells the map pairs the colours of the faces of the
first surface with the given ones and keeps those of the faces of the second. -/
theorem summandHom_tprod (l : M.manifold.BoundaryEdge → SimpleClass C) [Fintype F₁]
    (u : ∀ t, 𝟙_ C ⟶ listObj (M.manifold.freeLabel o l) (M.manifold.freeSides b t))
    (v : ∀ f, 𝟙_ C ⟶ boundaryWord N₁ (M.sourceOrientation o) (M.sourceBase b).1
      (fun e => (l (M.source.edge e)).out) f) :
    M.summandHom k o b l (⨂ₜ[k] t, u t) (⨂ₜ[k] f, v f) =
      (∏ f, faceDuality N₁ (M.sourceOrientation o) k (fun e => (l (M.source.edge e)).out)
          (M.sourceBase b) f (u (M.source.face f) ≫ eqToHom (M.sourceWord_eq o b l f)) (v f)) •
        ⨂ₜ[k] f, u (M.target.face f) ≫ eqToHom (M.target.word_eq o b l f) := by
  have h := PiTensorProduct.splitHom_tprod (Equiv.ofBijective _ M.bijective_face)
    (V := fun t => 𝟙_ C ⟶ listObj (M.manifold.freeLabel o l) (M.manifold.freeSides b t))
    (A := fun f => (faceDuality N₁ (M.sourceOrientation o) k
        (fun e => (l (M.source.edge e)).out) (M.sourceBase b) f).toLinearMap ∘ₗ
      Linear.rightComp k (𝟙_ C) (eqToHom (M.sourceWord_eq o b l f)))
    (B := fun f => Linear.rightComp k (𝟙_ C) (eqToHom (M.target.word_eq o b l f))) u v
  exact h

open Classical in
/-- The map of a summand is an isomorphism. -/
theorem bijective_summandHom (l : M.manifold.BoundaryEdge → SimpleClass C) :
    Bijective (M.summandHom k o b l) := by
  have : Finite F₁ := Finite.of_surjective _ N₁.face_surjective
  have : ∀ f, FiniteDimensional k (𝟙_ C ⟶ boundaryWord N₁ (M.sourceOrientation o)
      (M.sourceBase b).1 (fun e => (l (M.source.edge e)).out) f) :=
    fun f => IsLocallyFinite.finite_hom _ _
  have hcast : ∀ {A A' : C} (h : A = A'),
      Bijective (Linear.rightComp k (𝟙_ C) (eqToHom h)) := by
    rintro A _ rfl
    exact ⟨fun x y h => by simpa using h, fun x => ⟨x, by simp⟩⟩
  have : Finite F₂ := Finite.of_surjective _ N₂.face_surjective
  have h := PiTensorProduct.bijective_splitHom (Equiv.ofBijective _ M.bijective_face)
    (V := fun t => 𝟙_ C ⟶ listObj (M.manifold.freeLabel o l) (M.manifold.freeSides b t))
    (fun f => (faceDuality N₁ (M.sourceOrientation o) k (fun e => (l (M.source.edge e)).out)
        (M.sourceBase b) f).toLinearMap ∘ₗ
      Linear.rightComp k (𝟙_ C) (eqToHom (M.sourceWord_eq o b l f)))
    (fun f => Linear.rightComp k (𝟙_ C) (eqToHom (M.target.word_eq o b l f)))
    (fun f => (faceDuality N₁ (M.sourceOrientation o) k _ (M.sourceBase b) f).bijective.comp
      (hcast _)) fun f => hcast _
  exact h

open Classical in
/-- The map on one summand of the state space of the boundary: it is zero outside the summand of
the labels on the edges of the first surface and lands in the summand of those of the second. -/
theorem boundaryHom_lof (l : M.manifold.BoundaryEdge → SimpleClass C) (x) (y) :
    M.boundaryHom k o b (DirectSum.lof k (M.manifold.BoundaryEdge → SimpleClass C)
        (fun l => ⨂[k] t : M.manifold.BoundaryFace,
          (𝟙_ C ⟶ listObj (M.manifold.freeLabel o l) (M.manifold.freeSides b t))) l x) y =
      DirectSum.lof k (E₂ → SimpleClass C)
        (fun l₂ => labelledStateSpace k N₂ (M.target.orientation o) (M.target.base b)
          fun e => (l₂ e).out) (fun e => l (M.target.edge e))
        (M.summandHom k o b l x (DirectSum.component k (E₁ → SimpleClass C)
          (fun l₁ => labelledStateSpace k N₁ (M.sourceOrientation o) (M.sourceBase b)
            fun e => (l₁ e).out) (fun e => l (M.source.edge e)) y)) := by
  unfold boundaryHom
  erw [DirectSum.toModule_lof]
  rfl

open Classical in
/-- The component of the linear map between the summands of the labels on the edges of the two
surfaces. -/
theorem component_boundaryHom (l : M.manifold.BoundaryEdge → SimpleClass C)
    (x : M.manifold.boundarySpace k (C := C) o b) (y) :
    DirectSum.component k (E₂ → SimpleClass C)
        (fun l₂ => labelledStateSpace k N₂ (M.target.orientation o) (M.target.base b)
          fun e => (l₂ e).out) (fun e => l (M.target.edge e))
        (M.boundaryHom k o b x (DirectSum.lof k (E₁ → SimpleClass C)
          (fun l₁ => labelledStateSpace k N₁ (M.sourceOrientation o) (M.sourceBase b)
            fun e => (l₁ e).out) (fun e => l (M.source.edge e)) y)) =
      M.summandHom k o b l (DirectSum.component k (M.manifold.BoundaryEdge → SimpleClass C)
        (fun l => ⨂[k] t : M.manifold.BoundaryFace,
          (𝟙_ C ⟶ listObj (M.manifold.freeLabel o l) (M.manifold.freeSides b t))) l x) y := by
  refine LinearMap.congr_fun (f := ((DirectSum.component k (E₂ → SimpleClass C)
      (fun l₂ => labelledStateSpace k N₂ (M.target.orientation o) (M.target.base b)
        fun e => (l₂ e).out) (fun e => l (M.target.edge e))) ∘ₗ
      LinearMap.applyₗ (DirectSum.lof k (E₁ → SimpleClass C)
        (fun l₁ => labelledStateSpace k N₁ (M.sourceOrientation o) (M.sourceBase b)
          fun e => (l₁ e).out) (fun e => l (M.source.edge e)) y)) ∘ₗ M.boundaryHom k o b)
    (g := LinearMap.applyₗ y ∘ₗ M.summandHom k o b l ∘ₗ
      DirectSum.component k (M.manifold.BoundaryEdge → SimpleClass C)
        (fun l => ⨂[k] t : M.manifold.BoundaryFace,
          (𝟙_ C ⟶ listObj (M.manifold.freeLabel o l) (M.manifold.freeSides b t))) l) ?_ x
  refine DirectSum.linearMap_ext k fun l' => LinearMap.ext fun z => ?_
  change DirectSum.component k (E₂ → SimpleClass C)
        (fun l₂ => labelledStateSpace k N₂ (M.target.orientation o) (M.target.base b)
          fun e => (l₂ e).out) (fun e => l (M.target.edge e))
        (M.boundaryHom k o b (DirectSum.lof k (M.manifold.BoundaryEdge → SimpleClass C)
          (fun l => ⨂[k] t : M.manifold.BoundaryFace,
            (𝟙_ C ⟶ listObj (M.manifold.freeLabel o l) (M.manifold.freeSides b t))) l' z)
          (DirectSum.lof k (E₁ → SimpleClass C)
            (fun l₁ => labelledStateSpace k N₁ (M.sourceOrientation o) (M.sourceBase b)
              fun e => (l₁ e).out) (fun e => l (M.source.edge e)) y)) =
      M.summandHom k o b l (DirectSum.component k (M.manifold.BoundaryEdge → SimpleClass C)
        (fun l => ⨂[k] t : M.manifold.BoundaryFace,
          (𝟙_ C ⟶ listObj (M.manifold.freeLabel o l) (M.manifold.freeSides b t))) l
        (DirectSum.lof k (M.manifold.BoundaryEdge → SimpleClass C)
          (fun l => ⨂[k] t : M.manifold.BoundaryFace,
            (𝟙_ C ⟶ listObj (M.manifold.freeLabel o l) (M.manifold.freeSides b t))) l' z)) y
  refine (congrArg _ (M.boundaryHom_lof k o b l' z _)).trans ?_
  by_cases hl : l' = l
  · subst hl
    erw [DirectSum.component.lof_self, DirectSum.component.lof_self, DirectSum.component.lof_self]
  · erw [DirectSum.component.of (R := k) (i := l) (j := l'), dif_neg hl, map_zero,
      LinearMap.zero_apply]
    by_cases hs : (fun e => l' (M.source.edge e)) = fun e => l (M.source.edge e)
    · have ht : (fun e => l' (M.target.edge e)) ≠ fun e => l (M.target.edge e) := fun ht => hl <|
        funext fun e => by
          obtain ⟨e | e, rfl⟩ := M.bijective_edge.2 e
          · exact congrFun hs e
          · exact congrFun ht e
      erw [DirectSum.component.of (R := k), dif_neg ht]
    · erw [DirectSum.component.of (R := k) (i := fun e => l' (M.source.edge e)),
        dif_neg (Ne.symm hs), map_zero, map_zero, map_zero]

open Classical in
/-- The state space of the boundary is the space of the linear maps between the state spaces of
the two surfaces. -/
theorem bijective_boundaryHom : Bijective (M.boundaryHom k (C := C) o b) := by
  have hpair : ∀ (l₁ : E₁ → SimpleClass C) (l₂ : E₂ → SimpleClass C),
      ∃ l : M.manifold.BoundaryEdge → SimpleClass C,
        (fun e => l (M.source.edge e)) = l₁ ∧ (fun e => l (M.target.edge e)) = l₂ := by
    intro l₁ l₂
    let e := Equiv.ofBijective _ M.bijective_edge
    refine ⟨fun i => Sum.elim l₁ l₂ (e.symm i), funext fun i => ?_, funext fun i => ?_⟩
    · exact congrArg (Sum.elim l₁ l₂) (e.symm_apply_apply (.inl i))
    · exact congrArg (Sum.elim l₁ l₂) (e.symm_apply_apply (.inr i))
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite M.manifold.BoundaryEdge := Finite.of_injective _ Subtype.val_injective
  have := Fintype.ofFinite (M.manifold.BoundaryEdge → SimpleClass C)
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    refine DFinsupp.ext fun l => (M.bijective_summandHom k o b l).1 ?_
    refine Eq.trans ?_ (map_zero (M.summandHom k o b l)).symm
    refine LinearMap.ext fun y => ?_
    refine (M.component_boundaryHom k o b l x y).symm.trans ?_
    refine (congrArg (DirectSum.component k (E₂ → SimpleClass C) _ _)
      (LinearMap.congr_fun hx _)).trans ?_
    exact map_zero _
  · intro f
    choose c hc using fun l => (M.bijective_summandHom k o b l).2
      ((DirectSum.component k (E₂ → SimpleClass C)
          (fun l₂ => labelledStateSpace k N₂ (M.target.orientation o) (M.target.base b)
            fun e => (l₂ e).out) (fun e => l (M.target.edge e))) ∘ₗ f ∘ₗ
        DirectSum.lof k (E₁ → SimpleClass C)
          (fun l₁ => labelledStateSpace k N₁ (M.sourceOrientation o) (M.sourceBase b)
            fun e => (l₁ e).out) (fun e => l (M.source.edge e)))
    refine ⟨∑ l, DirectSum.lof k (M.manifold.BoundaryEdge → SimpleClass C)
      (fun l => ⨂[k] t : M.manifold.BoundaryFace,
        (𝟙_ C ⟶ listObj (M.manifold.freeLabel o l) (M.manifold.freeSides b t))) l (c l),
      DirectSum.linearMap_ext k fun l₁ => LinearMap.ext fun y => DFinsupp.ext fun l₂ => ?_⟩
    obtain ⟨l, rfl, rfl⟩ := hpair l₁ l₂
    refine (M.component_boundaryHom k o b l _ y).trans ?_
    erw [map_sum, Finset.sum_eq_single l (fun l' _ h => ?_) (fun h => absurd (Finset.mem_univ l) h),
      DirectSum.component.lof_self, hc]
    · rfl
    · erw [DirectSum.component.of (R := k), dif_neg h]

end CombinatorialCobordism

end TuraevViro
