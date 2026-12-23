/-
Morphisms between the labels of the ends of a combinatorial cobordism.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.InteriorEdge
import Canon.Lemmas.TuraevViro.CylinderCells.OperatorCongr
import Canon.Lemmas.TuraevViro.CylinderCells.RecolourEnds

/-!
# Morphisms between the labels of the ends of a cobordism

Let the labels of the edges on the two surfaces of a combinatorial cobordism be direct summands of
other labels. The inclusions of the summands and the projections to them act on the state spaces of
the surfaces, and the linear maps of the two labelled cobordisms correspond under these actions.

## Main results

* `TuraevViro.heq_actOuter_face`: the action on a free 2-cell is the action on its face.
* `TuraevViro.CombinatorialThreeManifold.dualDistrib_labelledInvariant_free`: the pairings of the
  vectors of the two labelled manifolds.
* `TuraevViro.CombinatorialCobordism.labelHom_retract`: the linear maps of the two labelled
  cobordisms.
-/

universe w v u

namespace TuraevViro

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

section Piece

variable {M : CombinatorialThreeManifold} {D V E F : Type} [Finite D]
  {N N' : CombinatorialMapB D V E F} {P : BoundaryPiece M N} {o : M.EdgeOrientation}
  {b : M.FirstSides} {p : Orientation N'} {s : {b : F → D // ∀ f, N'.face (b f) = f}}
  (hw : ∀ f, walk N' (s.1 f) = (walk N ((P.base b).1 f)).reverse.map N.flip)
  (he : ∀ d, N'.edge d = N.edge d) (hp : ∀ d, p.1 d = (P.orientation o).1 d)
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : M.toCellGluing.MEdge → C}

include hw he hp in
/-- Morphisms on the sides of a free 2-cell, seen from outside, act like those on the sides of its
face. -/
theorem heq_actOuter_face (α : (Σ p, M.Dart p) → ∀ e, X e ⟶ Y e)
    (γ : (Σ p, M.Dart p) → ∀ e, Y e ⟶ X e) {f : F} {x : M.outerColours o b X (P.face f).1}
    {u : 𝟙_ C ⟶ boundaryWord N' p s.1 (fun e => X (P.edge e).1) f} (hx : HEq x u) :
    HEq (M.actOuter o b α γ (P.face f).1 x)
      (u ≫ actWord N' p s.1 (X := fun e => X (P.edge e).1) (Y := fun e => Y (P.edge e).1)
        (fun d e => α (M.toCellGluing.flip (P.side (N.flip d)).1) (P.edge e).1)
        (fun d e => γ (M.toCellGluing.flip (P.side (N.flip d)).1) (P.edge e).1) f) := by
  have hl : (walk (M.sphere (P.face f).1.1).mirror ((mirrorBase _ (b.1 _)).1 (P.face f).1.2)).map
        (fun d => ((mirrorOrientation _ (o.onCell (P.face f).1.1)).1 d,
          M.toCellGluing.edgeOf ⟨_, d⟩, (⟨(P.face f).1.1, d⟩ : Σ p, M.Dart p))) =
      (walk N' (s.1 f)).map fun d =>
        (p.1 d, (P.edge (N'.edge d)).1, M.toCellGluing.flip (P.side (N.flip d)).1) := by
    have h := congrArg (List.map fun y => (!o.1 y, M.toCellGluing.edgeOf y, M.toCellGluing.flip y))
      (map_outerWalk_eq hw f)
    rw [List.map_map, List.map_map] at h
    refine (List.map_congr_left fun d _ => ?_).trans (h.trans (List.map_congr_left fun d _ => ?_))
    · refine Prod.ext ((Bool.not_not _).symm.trans (congrArg (!·) (o.2.1 ⟨_, d⟩).symm))
        (Prod.ext (M.edgeOf_flip ⟨_, d⟩).symm (M.flip_flip' ⟨_, d⟩).symm)
    · refine Prod.ext ((congrArg (!·) ((P.orientation o).2 d)).trans
        ((Bool.not_not _).trans (hp d).symm)) (Prod.ext ?_ rfl)
      change _ = (P.edge (N'.edge d)).1
      rw [he, ← N.edge_flip_eq, P.edge_apply]
      rfl
  have hcomp : ∀ {A B A' B' : C} (_ : A = A') (_ : B = B') {x : 𝟙_ C ⟶ A} {x' : 𝟙_ C ⟶ A'}
      (_ : HEq x x') {T : A ⟶ B} {T' : A' ⟶ B'} (_ : HEq T T'), HEq (x ≫ T) (x' ≫ T') := by
    rintro A B _ _ rfl rfl x x' hx T T' hT
    rw [eq_of_heq hx, eq_of_heq hT]
  have hobj : ∀ Z : M.toCellGluing.MEdge → C,
      boundaryWord (M.sphere (P.face f).1.1).mirror (mirrorOrientation _ (o.onCell (P.face f).1.1))
        (mirrorBase _ (b.1 _)).1 (M.cellLabel Z _) (P.face f).1.2 =
      boundaryWord N' p s.1 (fun e => Z (P.edge e).1) f := fun Z => by
    have h := congrArg (listObj fun x : Bool × M.toCellGluing.MEdge × Σ p, M.Dart p =>
      signed x.1 (Z x.2.1)) hl
    rw [listObj_map, listObj_map] at h
    exact h
  refine hcomp (hobj X) (hobj Y) hx ?_
  refine (M.heq_actWord _ _ _ (fun e => Quot.mk _ ⟨(P.face f).1.1, e⟩) (Sigma.mk _) α γ _).trans
    ((congr_arg_heq _ hl).trans (M.heq_actWord N' p s.1 (fun e => (P.edge e).1)
      (fun d => M.toCellGluing.flip (P.side (N.flip d)).1) α γ f).symm)

end Piece

/-- Direct summands of some labels as direct summands of all labels: the other labels do not
change. -/
theorem exists_retract {A B C : Type*} [Category C] {ε : A → B} (hε : Function.Injective ε)
    {X Y : B → C} (hXY : ∀ e ∉ Set.range ε, X e = Y e) {f : ∀ a, Y (ε a) ⟶ X (ε a)}
    {g : ∀ a, X (ε a) ⟶ Y (ε a)} (hfg : ∀ a, f a ≫ g a = 𝟙 (Y (ε a))) :
    ∃ (ι : ∀ e, Y e ⟶ X e) (π : ∀ e, X e ⟶ Y e), (∀ e, ι e ≫ π e = 𝟙 (Y e)) ∧
      (∀ a, ι (ε a) = f a ∧ π (ε a) = g a) ∧
      ∀ e ∉ Set.range ε, HEq (ι e) (𝟙 (X e)) ∧ HEq (π e) (𝟙 (X e)) ∧ π e ≫ ι e = 𝟙 (X e) := by
  have key : ∀ e, ∃ (i : Y e ⟶ X e) (p : X e ⟶ Y e), i ≫ p = 𝟙 (Y e) ∧
      (∀ a, ε a = e → HEq i (f a) ∧ HEq p (g a)) ∧
      (e ∉ Set.range ε → HEq i (𝟙 (X e)) ∧ HEq p (𝟙 (X e)) ∧ p ≫ i = 𝟙 (X e)) := by
    intro e
    by_cases he : e ∈ Set.range ε
    · obtain ⟨a, rfl⟩ := he
      refine ⟨f a, g a, hfg a, fun a' ha' => ?_, fun h => absurd ⟨a, rfl⟩ h⟩
      obtain rfl := hε ha'
      exact ⟨.rfl, .rfl⟩
    · have h : ∀ {P Q : C} (_ : P = Q), ∃ (i : Q ⟶ P) (p : P ⟶ Q), i ≫ p = 𝟙 Q ∧
          HEq i (𝟙 P) ∧ HEq p (𝟙 P) ∧ p ≫ i = 𝟙 P := by
        rintro P _ rfl
        exact ⟨𝟙 P, 𝟙 P, Category.comp_id _, .rfl, .rfl, Category.comp_id _⟩
      obtain ⟨i, p, hip, h₁, h₂, h₃⟩ := h (hXY e he)
      exact ⟨i, p, hip, fun a ha => absurd ⟨a, ha⟩ he, fun _ => ⟨h₁, h₂, h₃⟩⟩
  choose ι π h₁ h₂ h₃ using key
  exact ⟨ι, π, h₁, fun a => ⟨eq_of_heq (h₂ _ a rfl).1, eq_of_heq (h₂ _ a rfl).2⟩, h₃⟩

namespace CombinatorialThreeManifold

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (M : CombinatorialThreeManifold) (o : M.EdgeOrientation) (b : M.FirstSides)
  {X : M.toCellGluing.MEdge → C}

/-- The vector of a manifold whose labels on the boundary are direct summands of other labels: the
projections to the summands act on free sides. -/
theorem dualDistrib_labelledInvariant_free {Y : M.toCellGluing.MEdge → C}
    (ι : ∀ e, Y e ⟶ X e) (π : ∀ e, X e ⟶ Y e) (hιπ : ∀ e, ι e ≫ π e = 𝟙 (Y e))
    {S : Set (Σ p, M.Dart p)} (hS' : ∀ d ∈ S, ¬ M.toCellGluing.IsInterior d)
    (hS : ∀ e, π e ≫ ι e ≠ 𝟙 (X e) → ∃ x ∈ S, M.toCellGluing.edgeOf x = e)
    (ψ : ∀ t : M.BoundaryFace, M.outerColours o b X t.1) :
    PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b Y t.1.1 t.1.2
          (M.actOuter o b (fun _ => π) (fun _ => ι) t.1 (ψ t)))
        (M.labelledInvariant k o b Y) =
      PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b X t.1.1 t.1.2
          (M.actOuter o b (fun d => actOn (fun e => π e ≫ ι e) S (M.toCellGluing.flip d))
            (fun d => actOn (fun e => π e ≫ ι e) S (M.toCellGluing.flip d)) t.1 (ψ t)))
        (M.labelledInvariant k o b X) := by
  let _ := Fintype.ofFinite M.Cell
  have := fun i : Σ p, M.Face p => IsLocallyFinite.finite_hom (k := k) (𝟙_ C)
    (boundaryWord (M.sphere i.1) (o.onCell i.1) (b.1 i.1).1 (M.cellLabel X i.1) i.2)
  have h₂ : PiTensorProduct.map (M.actColour o b k (X := X) (fun _ _ => 𝟙 _) (fun _ _ => 𝟙 _))
      (PiTensorProduct.sigmaProd (V := fun i => M.faceColours o b X i)
        fun p => M.cellVector k o b X p) =
      PiTensorProduct.sigmaProd (V := fun i => M.faceColours o b X i)
        fun p => M.cellVector k o b X p := by
    rw [show M.actColour o b k (X := X) (fun _ _ => 𝟙 _) (fun _ _ => 𝟙 _) = fun _ => LinearMap.id
      from funext fun i => M.actColour_id o b k i, PiTensorProduct.map_id, LinearMap.id_apply]
  refine (M.dualDistrib_labelledInvariant_retract k o b ι π hιπ hS ψ).trans (Eq.trans ?_
    (congrArg (fun z => PiTensorProduct.dualDistrib _ (M.contractInterior b k o X z)) h₂))
  refine M.dualDistrib_contractInterior_act o b k (fun d hd => ?_) (fun t =>
    (M.actOuter_id o b t.1 _).symm) _
  have h : ∀ d, M.toCellGluing.IsInterior d → ∀ e,
      actOn (fun e => π e ≫ ι e) S d e = 𝟙 (X e) := fun d hd e => if_neg fun h => hS' d h hd
  rw [h d hd, h (M.glue d) (by rw [CellGluing.IsInterior, M.glue_glue]; exact Ne.symm hd)]

end CombinatorialThreeManifold

namespace CombinatorialCobordism

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {W : CombinatorialCobordism N₁ N₂} {o : W.manifold.EdgeOrientation} {b : W.manifold.FirstSides}
  {o₁ : Orientation N₁} {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}}
  {o₂ : Orientation N₂} {b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}}
  (hW : W.Restricts o b o₁ b₁ o₂ b₂)
  (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {X Y : W.manifold.toCellGluing.MEdge → C}

/-- **Labels of the two surfaces that are direct summands of other labels.**  The linear map of the
labelled cobordism, between the inclusions of the summands and the projections to them, is that for
the other labels between the projections to the summands on one end of every strand. -/
theorem labelHom_retract {X₁ Y₁ : E₁ → C} {X₂ Y₂ : E₂ → C}
    (h₁ : (fun e => X (W.source.edge e).1) = X₁) (h₂ : (fun e => X (W.target.edge e).1) = X₂)
    (h₁' : (fun e => Y (W.source.edge e).1) = Y₁) (h₂' : (fun e => Y (W.target.edge e).1) = Y₂)
    (hXY : ∀ e, ¬ W.manifold.toCellGluing.IsBoundaryEdge e → X e = Y e)
    {f₁ : ∀ a, Y₁ a ⟶ X₁ a} {g₁ : ∀ a, X₁ a ⟶ Y₁ a} (hfg₁ : ∀ a, f₁ a ≫ g₁ a = 𝟙 (Y₁ a))
    {f₂ : ∀ a, Y₂ a ⟶ X₂ a} {g₂ : ∀ a, X₂ a ⟶ Y₂ a} (hfg₂ : ∀ a, f₂ a ≫ g₂ a = 𝟙 (Y₂ a)) :
    PiTensorProduct.map (fun i => Linear.rightComp k (𝟙_ C)
          (actWord N₂ o₂ b₂.1 (fun _ => f₂) (fun _ => g₂) i)) ∘ₗ
        labelHom hW k h₁' h₂' (W.manifold.labelledInvariant k o b Y) ∘ₗ
          PiTensorProduct.map (fun i => Linear.rightComp k (𝟙_ C)
            (actWord N₁ o₁ b₁.1 (fun _ => g₁) (fun _ => f₁) i)) =
      PiTensorProduct.map (fun i => Linear.rightComp k (𝟙_ C)
          (actWord N₂ o₂ b₂.1 (fun _ a => g₂ a ≫ f₂ a) (fun _ a => 𝟙 (X₂ a)) i)) ∘ₗ
        labelHom hW k h₁ h₂ (W.manifold.labelledInvariant k o b X) ∘ₗ
          PiTensorProduct.map (fun i => Linear.rightComp k (𝟙_ C)
            (actWord N₁ o₁ b₁.1 (fun _ a => g₁ a ≫ f₁ a) (fun _ a => 𝟙 (X₁ a)) i)) := by
  classical
  subst h₁ h₂ h₁' h₂'
  let ε : E₁ ⊕ E₂ → W.manifold.toCellGluing.MEdge := fun a =>
    (Sum.elim W.source.edge W.target.edge a).1
  have hε : Function.Injective ε := Subtype.val_injective.comp W.bijective_edge.1
  have hε' : ∀ e, e ∉ Set.range ε → X e = Y e := fun e he => hXY e fun h => he <| by
    obtain ⟨a, ha⟩ := W.bijective_edge.2 ⟨e, h⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  obtain ⟨ι, π, hιπ, hε₁, hε₂⟩ := exists_retract hε hε'
    (f := fun a => a.rec f₁ f₂) (g := fun a => a.rec g₁ g₂) (fun a => a.rec hfg₁ hfg₂)
  have hs₁ : ∀ a, ι (W.source.edge a).1 = f₁ a ∧ π (W.source.edge a).1 = g₁ a := fun a =>
    hε₁ (.inl a)
  have hs₂ : ∀ a, ι (W.target.edge a).1 = f₂ a ∧ π (W.target.edge a).1 = g₂ a := fun a =>
    hε₁ (.inr a)
  -- the sides on which the projections act
  let σ : D₁ ⊕ D₂ → Bool := Sum.elim (fun x => !o₁.1 x) o₂.1
  let S : Set (Σ p, W.manifold.Dart p) := {d | ∃ x, σ x = true ∧ (W.side x).1 = d}
  have hS : ∀ x, (W.side x).1 ∈ S ↔ σ x = true := fun x =>
    ⟨fun ⟨y, hy, hxy⟩ => W.side.injective (Subtype.ext hxy) ▸ hy, fun h => ⟨x, h, rfl⟩⟩
  let q := CombinatorialThreeManifold.actOn (fun e => π e ≫ ι e) S
  have hq : ∀ x e, q (W.manifold.toCellGluing.flip (W.manifold.toCellGluing.flip (W.side x).1)) e =
      if σ x then π e ≫ ι e else 𝟙 (X e) := fun x e => by
    rw [W.manifold.flip_flip']
    exact if_congr (hS x) rfl rfl
  have hr₁ : ∀ (s : Bool) {A : C} (r : A ⟶ A),
      signedMap s (if s then r else 𝟙 A) (if s then r else 𝟙 A) = signedMap s r (𝟙 A) := by
    rintro (_ | _) A r <;> rfl
  have hr₂ : ∀ (s : Bool) {A : C} (r : A ⟶ A),
      signedMap s (if !s then r else 𝟙 A) (if !s then r else 𝟙 A) = signedMap s (𝟙 A) r := by
    rintro (_ | _) A r <;> rfl
  have hp₁ : ∀ d, o₁.1 d = (W.source.orientation o).1 d := fun d =>
    congrFun (congrArg Subtype.val hW.sourceOrientation_eq.symm) d
  have hp₂ : ∀ d, (mirrorOrientation N₂ o₂).1 d = (W.target.orientation o).1 d := fun d =>
    congrFun (congrArg Subtype.val hW.targetOrientation_eq.symm) d
  have : Finite F₂ := Finite.of_surjective _ N₂.face_surjective
  refine ext_of_faceDuality k fun u φ => ?_
  obtain ⟨ψ, hψ₁, hψ₂⟩ := exists_outerColours hW rfl rfl u φ
  have hP : ∀ {Z : E₂ → C} (α : ∀ a, Z a ⟶ X (W.target.edge a).1)
      (γ : ∀ a, X (W.target.edge a).1 ⟶ Z a) (z : labelledStateSpace k N₂ o₂ b₂ Z),
      PiTensorProduct.dualDistrib
          (⨂ₜ[k] f, faceDuality N₂ o₂ k (fun a => X (W.target.edge a).1) b₂ f (φ f))
          (PiTensorProduct.map (fun i => Linear.rightComp k (𝟙_ C)
            (actWord N₂ o₂ b₂.1 (fun _ => α) (fun _ => γ) i)) z) =
        PiTensorProduct.dualDistrib (⨂ₜ[k] f, faceDuality N₂ o₂ k Z b₂ f
          (φ f ≫ actWord N₂.mirror (mirrorOrientation N₂ o₂) (mirrorBase N₂ b₂).1 (fun _ => γ)
            (fun _ => α) f)) z := fun α γ z => by
    refine (PiTensorProduct.dualDistrib_map _ _ z).trans (congrArg (fun φ =>
      PiTensorProduct.dualDistrib (PiTensorProduct.tprod k φ) z) (funext fun f =>
        LinearMap.ext fun y => ?_))
    exact faceDuality_actWord N₂ o₂ b₂ k (fun _ => α) (fun _ => γ) f (φ f) y
  have key := W.manifold.dualDistrib_labelledInvariant_free k o b ι π hιπ (S := S)
    (fun d ⟨x, _, hx⟩ => hx ▸ (W.side x).2) (fun e he => ?_) ψ
  · refine (hP f₂ g₂ _).trans (Eq.trans ?_ (key.trans (Eq.trans ?_
      (hP (fun a => g₂ a ≫ f₂ a) (fun a => 𝟙 _) _).symm)))
    · refine (congrArg (fun z => PiTensorProduct.dualDistrib _ (labelHom hW k rfl rfl
        (W.manifold.labelledInvariant k o b Y) z)) (PiTensorProduct.map_tprod _ u)).trans
          (dualDistrib_labelHom k hW rfl rfl _ _ _ _ (fun i => ?_) fun i => ?_)
      · refine (heq_actOuter_face hW.walk_source (fun _ => rfl) hp₁ (fun _ => π) (fun _ => ι)
          (hψ₁ i)).trans (heq_of_eq ?_)
        simp only [hs₁]
        rfl
      · refine (heq_actOuter_face hW.walk_target (fun _ => rfl) hp₂ (fun _ => π) (fun _ => ι)
          (hψ₂ i)).trans (heq_of_eq ?_)
        simp only [hs₂]
    · refine ((congrArg (fun z => PiTensorProduct.dualDistrib _ (labelHom hW k rfl rfl
        (W.manifold.labelledInvariant k o b X) z)) (PiTensorProduct.map_tprod _ u)).trans
          (dualDistrib_labelHom k hW rfl rfl _ _ _ _ (fun i => ?_) fun i => ?_)).symm
      · refine (heq_actOuter_face hW.walk_source (fun _ => rfl) hp₁ _ _ (hψ₁ i)).trans
          (heq_of_eq (congrArg (u i ≫ ·) (listMap_congr fun d _ => ?_)))
        have hσ : σ (.inl (N₁.flip d)) = o₁.1 d :=
          (congrArg (!·) (o₁.2 d)).trans (Bool.not_not _)
        have h := hq (.inl (N₁.flip d)) (W.source.edge (N₁.edge d)).1
        rw [hσ, (hs₁ _).1, (hs₁ _).2] at h
        exact (congrArg (fun r => signedMap (o₁.1 d) r r) h).trans (hr₁ _ _)
      · refine (heq_actOuter_face hW.walk_target (fun _ => rfl) hp₂ _ _ (hψ₂ i)).trans
          (heq_of_eq (congrArg (φ i ≫ ·) (listMap_congr fun d _ => ?_)))
        have h := hq (.inr (N₂.flip d)) (W.target.edge (N₂.edge d)).1
        rw [show σ (.inr (N₂.flip d)) = !o₂.1 d from o₂.2 d, (hs₂ _).1, (hs₂ _).2] at h
        exact (congrArg (fun r => signedMap (o₂.1 d) r r) h).trans (hr₂ _ _)
  · by_contra h
    refine he (hε₂ e fun ⟨a, ha⟩ => h ?_).2.2
    have hd : ∀ x, W.manifold.toCellGluing.edgeOf (W.side x).1 = ε (Sum.map N₁.edge N₂.edge x) := by
      rintro (x | x)
      · exact (congrArg Subtype.val (W.source.edge_apply x)).symm
      · exact (congrArg Subtype.val (W.target.edge_apply x)).symm
    obtain ⟨x, hx, rfl⟩ : ∃ x, σ x = true ∧ Sum.map N₁.edge N₂.edge x = a := by
      rcases a with a | a
      · obtain ⟨x, rfl⟩ := N₁.edge_surjective a
        cases hx : o₁.1 x
        · exact ⟨.inl x, congrArg (!·) hx, rfl⟩
        · exact ⟨.inl (N₁.flip x), congrArg (!·) ((o₁.2 x).trans (congrArg (!·) hx)),
            congrArg Sum.inl (N₁.edge_flip_eq x)⟩
      · obtain ⟨x, rfl⟩ := N₂.edge_surjective a
        cases hx : o₂.1 x
        · exact ⟨.inr (N₂.flip x), (o₂.2 x).trans (congrArg (!·) hx),
            congrArg Sum.inr (N₂.edge_flip_eq x)⟩
        · exact ⟨.inr x, hx, rfl⟩
    exact ⟨_, (hS x).2 hx, (hd x).trans ha⟩

end CombinatorialCobordism

end TuraevViro
