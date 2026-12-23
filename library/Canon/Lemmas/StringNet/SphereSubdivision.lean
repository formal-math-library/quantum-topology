import Canon.Lemmas.CombinatorialMap.Subdivision
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.EraseWords
import Canon.Lemmas.StringNet.Bundle
import Canon.Lemmas.StringNet.SphereMerge
import Canon.Lemmas.StringNet.SphereRenaming

/-!
# The evaluation on the sphere and cut edges

When edges of a cell decomposition of the sphere are cut in two by new vertices, a strand across
such an edge becomes two parallel strands.  The evaluation of a coloured graph is that of the graph
in which the parallel strands are taken as one.

## Main definitions

* `StringNet.isCutSide`: whether a side runs along a cut edge.

## Main results

* `StringNet.walk_eq_flatMap_subdivision`: the sides of a face.
* `StringNet.sides_mirror`: the sides along an edge, seen from its other side.
* `StringNet.graphEvaluation_subdivision`: the evaluation.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat
open ShortProofs.TuraevViroExtended (blockMap_cons_single exists_blockMap_legIso_eq_eqToHom)

section Blocks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L L' : Type t} {A : L → C}
  {B : L' → C} (s : L' → List L) (g : ∀ x, listObj A (s x) ⟶ B x)

/-- A product over blocks of one letter each is an equality. -/
theorem exists_blockMap_eq_eqToHom : ∀ l : List L',
    (∀ x ∈ l, ∃ y, s x = [y] ∧ A y = B x ∧ HEq (g x) (ρ_ (A y)).hom) →
      ∃ e, blockMap s g l = eqToHom e
  | [], _ => ⟨rfl, rfl⟩
  | x :: l, hl => by
    obtain ⟨e, he⟩ := exists_blockMap_eq_eqToHom l fun y hy => hl y (List.mem_cons_of_mem x hy)
    obtain ⟨y, hs, hA, hg⟩ := hl x List.mem_cons_self
    have key : ∀ {S : List L} {Z : C} (hs : S = [y]) (hA : A y = Z) (γ : listObj A S ⟶ Z),
        HEq γ (ρ_ (A y)).hom → (ρ_ (A y)).inv ≫ (castIso A hs.symm).hom ≫ γ = eqToHom hA := by
      rintro _ _ rfl rfl γ hγ
      rw [eq_of_heq hγ, castIso_refl]
      simp
    have h := blockMap_cons_single s g x l hs
    rw [key hs hA (g x) hg, he, ← eqToHom_tensorObj hA e] at h
    have hw : (x :: l).flatMap s = y :: l.flatMap s := by rw [List.flatMap_cons, hs]; rfl
    exact ⟨(congrArg (listObj A) hw).trans (congrArg₂ (fun P Q : C => P ⊗ Q) hA e),
      h.trans (by simp [castIso])⟩

/-- One block, followed by a unitor. -/
theorem heq_blockMap_single_comp {S : List L'} {x : L'} (hS : S = [x]) {Z : C} (hZ : Z = B x)
    {γ : listObj B S ⟶ Z} (hγ : HEq γ (ρ_ (B x)).hom) : HEq (blockMap s g S ≫ γ) (g x) := by
  subst hS hZ
  obtain rfl := eq_of_heq hγ
  have h : blockMap s g [x] ≫ (ρ_ (B x)).hom = (castIso A (List.append_nil (s x))).hom ≫ g x := by
    change ((appIso A (s x) []).hom ≫ (g x ⊗ₘ 𝟙 (𝟙_ C))) ≫ (ρ_ (B x)).hom = _
    rw [appIso_nil_right, tensorHom_id, Category.assoc, Category.assoc, rightUnitor_naturality,
      Iso.inv_hom_id_assoc]
  have key : ∀ {S T : List L} (e : S = T) {Z : C} (γ : listObj A T ⟶ Z),
      HEq ((castIso A e).hom ≫ γ) γ := by
    rintro _ _ rfl Z γ
    simp
  exact (heq_of_eq h).trans (key _ _)

/-- Products over equal blocks. -/
theorem castIso_blockMap_congr {s' : L' → List L} (hs : ∀ x, s x = s' x)
    {g' : ∀ x, listObj A (s' x) ⟶ B x} (hg : ∀ x, HEq (g x) (g' x)) (l : List L') {S : List L}
    (e : S = l.flatMap s) (e' : S = l.flatMap s') :
    (castIso A e).hom ≫ blockMap s g l = (castIso A e').hom ≫ blockMap s' g' l := by
  obtain rfl : s = s' := funext hs
  obtain rfl : g = g' := funext fun x => eq_of_heq (hg x)
  rfl

end Blocks

section Map

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] (M : CombinatorialMapB D V E F)
  {M' : CombinatorialMapB D' V' E' F'} (ι : D' → D)

/-- Whether a side of a face runs along an edge that is cut in two. -/
noncomputable def isCutSide (x : D') : Bool :=
  open Classical in decide (M.flip (ι x) ∉ Set.range ι)

variable {M ι}

omit [Finite D'] in
theorem isCutSide_eq_true_iff (x : D') :
    isCutSide M ι x = true ↔ M.flip (ι x) ∉ Set.range ι := by
  classical
  exact decide_eq_true_iff

omit [Finite D'] in
theorem isCutSide_eq_false_iff (x : D') :
    isCutSide M ι x = false ↔ M.flip (ι x) ∈ Set.range ι := by
  rw [← Bool.not_eq_true, isCutSide_eq_true_iff, not_not]

/-- The sides of a face when edges are cut. -/
theorem walk_eq_flatMap_subdivision (h : M.IsSubdivision M' ι) (x : D') :
    walk M (ι x) = (walk M' x).flatMap fun y => sides M (isCutSide M ι y) (ι y) := by
  rw [walk, h.iterate_faceStep_eq_flatMap (isCutSide M ι) isCutSide_eq_true_iff x]
  exact congrArg (fun s => List.flatMap s (walk M' x)) (funext fun y => (sides_eq _ _).symm)

/-- The sides along an edge, seen from its other side, are met in the opposite order. -/
theorem sides_mirror (h : M.IsSubdivision M' ι) (x : D') :
    sides M.mirror (isCutSide M.mirror ι (M'.flip x)) (ι (M'.flip x)) =
      (sides M (isCutSide M ι x) (ι x)).reverse.map M.flip := by
  have hm : isCutSide M.mirror ι (M'.flip x) = isCutSide M ι x := by
    rw [Bool.eq_iff_iff, isCutSide_eq_true_iff, isCutSide_eq_true_iff]
    exact not_congr (h.flip_mem_range_iff x)
  rw [hm]
  cases hc : isCutSide M ι x with
  | false => exact congrArg (fun y => [y]) (h.flip_apply x ((isCutSide_eq_false_iff x).1 hc))
  | true =>
    have hs := h.faceStep_eq ((isCutSide_eq_true_iff x).1 hc)
    refine congrArg₂ (fun y z => [y, z]) ?_ ?_
    · rw [hs, M.flip_flip]
    · change M.rot (M.flip (ι (M'.flip x))) = M.flip (ι x)
      rw [← hs]
      exact M.rot.apply_symm_apply _

end Map

section Leg

variable {C : Type u}

/-- A bundle of one strand. -/
theorem Bundle.eq_single {β : Bundle C} {b : Bool} {A : C} (h : β.strands = [(b, A)]) :
    β = .single b A :=
  Bundle.strands_injective h

/-- A bundle of two strands. -/
theorem Bundle.eq_double {β : Bundle C} {b b' : Bool} {A B : C}
    (h : β.strands = [(b, A), (b', B)]) : b' = b ∧ β = .double b (cond b A B) (cond b B A) := by
  obtain ⟨c, Z⟩ | ⟨_ | _, Z, Z'⟩ := β <;> simp_all [Bundle.strands]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D} {o : Orientation M}
  {o' : Orientation M'} {X : E → C}

/-- The two legs across the two edges at an erased vertex are bundled. -/
theorem heq_legIso_bundle (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) {x : D'}
    (hx : isMerged M ι d x = true) {β : Bundle C}
    (hβ : β.strands = [(o.1 (ι x), X (M.edge (ι x))),
      (o.1 ((M.rot⁻¹ * M.flip) (ι x)), X (M.edge ((M.rot⁻¹ * M.flip) (ι x))))]) :
    β.strand = (o'.1 x, eraseVertexColour M ι d o' X (M'.edge x)) ∧
      HEq (legIso h ho X x).hom β.iso.hom := by
  rw [← ho] at hβ
  obtain ⟨hb, rfl⟩ := Bundle.eq_double hβ
  have key : ∀ (a b : Bool) (ha : isMerged M ι d x = a) (hb : o'.1 x = b), a = true →
      (Bundle.double b (cond b (X (M.edge (ι x))) (X (M.edge ((M.rot⁻¹ * M.flip) (ι x)))))
        (cond b (X (M.edge ((M.rot⁻¹ * M.flip) (ι x)))) (X (M.edge (ι x))))).strand =
          (b, eraseVertexColour M ι d o' X (M'.edge x)) ∧
      HEq (legIsoAux h ho X x a b ha hb).hom
        (Bundle.double b (cond b (X (M.edge (ι x))) (X (M.edge ((M.rot⁻¹ * M.flip) (ι x)))))
          (cond b (X (M.edge ((M.rot⁻¹ * M.flip) (ι x)))) (X (M.edge (ι x))))).iso.hom := by
    rintro a b ha hb rfl
    have h₁ : leg M o X (ι x) = signed b (X (M.edge (ι x))) := by rw [leg, ← ho, hb]
    have h₂ : leg M o X ((M.rot⁻¹ * M.flip) (ι x)) =
        signed b (X (M.edge ((M.rot⁻¹ * M.flip) (ι x)))) := by
      rw [leg, apply_faceStep_of_isMerged h ho ha, hb]
    cases b with
    | true =>
      have e := eraseVertexColour_edge_of_pos X ha hb
      refine ⟨Prod.ext rfl e.symm, ?_⟩
      have k : ∀ {A A' B B' W : C} (_ : A = A') (_ : B = B') (c : A ⊗ B = W),
          HEq (A ◁ (ρ_ B).hom ≫ eqToHom c) (A' ◁ (ρ_ B').hom) := by
        rintro A _ B _ _ rfl rfl rfl
        simp
      exact k h₁ h₂ (by rw [h₁, h₂, e]; rfl)
    | false =>
      have e := eraseVertexColour_edge_of_neg h X ha hb
      refine ⟨Prod.ext rfl e.symm, ?_⟩
      have k : ∀ {A B U S W : C} (_ : A = (Sᘁ : C)) (_ : B = (Uᘁ : C))
          (c : A ⊗ B = (Sᘁ : C) ⊗ (Uᘁ : C)) (f : ((U ⊗ S)ᘁ : C) = W),
          HEq (A ◁ (ρ_ B).hom ≫ eqToHom c ≫ (rightDualTensorIso U S).inv ≫ eqToHom f)
            ((Sᘁ : C) ◁ (ρ_ (Uᘁ : C)).hom ≫ (rightDualTensorIso U S).inv) := by
        rintro _ _ U S _ rfl rfl c rfl
        simp
      exact k h₁ h₂ (by rw [h₁, h₂]; rfl) (by rw [e]; rfl)
  exact key _ _ rfl rfl hx

end Leg

section Evaluation

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- **The evaluation of a coloured graph on the sphere, for a decomposition with cut edges**: the
two strands across a cut edge may be taken as one. -/
theorem graphEvaluation_subdivision {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D}
    {o : Orientation M} {o' : Orientation M'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} (hM : M.HasGenus 0) (hM' : M'.HasGenus 0)
    (h : M.IsSubdivision M' ι) (hb : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f))
    {X : E → C} {X' : E' → C} (β : D' → Bundle C)
    (hβ : ∀ x, (β x).strands =
      (sides M (isCutSide M ι x) (ι x)).map fun d => (o.1 d, X (M.edge d)))
    (hβ' : ∀ x, (β x).strand = (o'.1 x, X' (M'.edge x)))
    (g : ∀ x, listObj (leg M o X) (sides M (isCutSide M ι x) (ι x)) ⟶ leg M' o' X' x)
    (hg : ∀ x, HEq (g x) (β x).iso.hom) (φ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    graphEvaluation k M' hM' o' base' X' (fun f => φ (M.face (ι (base'.1 f))) ≫
        (castIso (leg M o X) ((congrArg (walk M) (hb f)).trans
          (walk_eq_flatMap_subdivision h (base'.1 f)))).hom ≫ blockMap _ g (walk M' (base'.1 f))) =
      graphEvaluation k M hM o base X φ := by
  have key : ∀ {A A' Z : C} (e : A = A') (f : Z ⟶ A), HEq (f ≫ eqToHom e) f := by
    rintro A A' Z rfl f
    simp
  have hcast : ∀ {S T : List D} (e : S = T) (f : 𝟙_ C ⟶ listObj (leg M o X) S),
      HEq (f ≫ (castIso (leg M o X) e).hom) f := fun e f => by
    subst e
    exact heq_of_eq (Category.comp_id f)
  by_cases hs : Function.Surjective ι
  · have hc : ∀ x, isCutSide M ι x = false := fun x => (isCutSide_eq_false_iff x).2 (hs _)
    have hβ₁ : ∀ x, β x = .single (o.1 (ι x)) (X (M.edge (ι x))) := fun x =>
      Bundle.eq_single ((hβ x).trans (by rw [hc]; rfl))
    have hl : ∀ x, (o.1 (ι x), X (M.edge (ι x))) = (o'.1 x, X' (M'.edge x)) := fun x => by
      rw [← hβ', hβ₁]
      rfl
    refine graphEvaluation_renaming k hM hM' (h.isRenaming hs)
      (fun x => (congrArg Prod.fst (hl x)).symm) hb (fun x => (congrArg Prod.snd (hl x)).symm)
      fun f => ?_
    obtain ⟨e, he⟩ := exists_blockMap_eq_eqToHom _ g (walk M' (base'.1 f)) fun x _ =>
      ⟨ι x, by rw [hc]; rfl, congrArg (fun p : Bool × C => signed p.1 p.2) (hl x),
        (hg x).trans (by rw [hβ₁]; rfl)⟩
    rw [he]
    exact (heq_of_eq (Category.assoc _ _ _).symm).trans ((key _ _).trans (hcast _ _))
  · obtain ⟨d, hd⟩ : ∃ d, d ∉ Set.range ι := not_forall.1 hs
    obtain ⟨D₁, V₁, E₁, F₁, _, M₁, κ, ι₁, hκ, h₁, hι₁, hcard⟩ := h.exists_isVertexErasure hd
    have hcut : ∀ x, isCutSide M ι x = true → (β x).strands = [(o.1 (ι x), X (M.edge (ι x))),
        (o.1 ((M.rot⁻¹ * M.flip) (ι x)), X (M.edge ((M.rot⁻¹ * M.flip) (ι x))))] := fun x hx => by
      rw [hβ, hx]
      rfl
    have hr : M.rot d ∉ Set.range ι := fun h' => hd (h.rot_mem_range.1 h')
    have hsign : o.1 (M.rot d) = o.1 (M.flip d) := by
      obtain ⟨x, hx⟩ := h.flip_mem d hd
      have := (Bundle.eq_double (hcut x ((isCutSide_eq_true_iff x).2 (by
        rwa [hx, M.flip_flip])))).1
      rw [hx] at this
      refine Eq.trans (congrArg o.1 ?_) this
      change _ = M.rot.symm (M.flip (M.flip d))
      rw [M.flip_flip, h.rot_symm_of_notMem hd]
    let o₁ : Orientation M₁ := ⟨fun y => o.1 (κ y), fun y => by
      change o.1 (κ (M₁.flip y)) = !o.1 (κ y)
      by_cases e₁ : κ y = M.flip d
      · rw [hκ.flip_apply_flip y e₁, e₁, o.2, hsign]
      by_cases e₂ : κ y = M.flip (M.rot d)
      · rw [hκ.flip_apply_flip_rot y e₂, e₂, ← hsign, o.2, Bool.not_not]
      · rw [hκ.flip_apply y e₁ e₂, o.2]⟩
    have hbase : ∀ f₁ : F₁, ∃ y, M₁.face y = f₁ ∧ κ y = base.1 (M.face (κ y)) := fun f₁ => by
      obtain ⟨z, rfl⟩ := M₁.face_surjective f₁
      obtain ⟨x, hx⟩ := h.exists_face_eq (M.face (κ z))
      have hx' : M.face (ι (base'.1 (M'.face x))) = M.face (κ z) := by
        rw [← hx, ← h.face_eq_iff, base'.2]
      exact ⟨ι₁ (base'.1 (M'.face x)), by rw [hκ.face_eq_iff, hι₁, hx'], by rw [hι₁, hb]⟩
    choose b₁ hb₁ hb₁' using hbase
    have hb₂ : ∀ f, b₁ (M₁.face (ι₁ (base'.1 f))) = ι₁ (base'.1 f) := fun f => hκ.injective (by
      have h' := hb₁ (M₁.face (ι₁ (base'.1 f)))
      rw [hκ.face_eq_iff] at h'
      rw [hb₁', h', hι₁, hb])
    have hmem : ∀ y, κ y ∈ Set.range ι ↔ y ∈ Set.range ι₁ := fun y => by
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨x, hκ.injective ((hι₁ x).trans hx)⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x, (hι₁ x).symm⟩
    have hm : ∀ x, isMerged M κ d (ι₁ x) = true →
        isCutSide M ι x = true ∧ isCutSide M₁ ι₁ x = false := fun x hx => by
      rw [isMerged_eq_true_iff] at hx
      rw [isCutSide_eq_true_iff, isCutSide_eq_false_iff, ← hmem, ← hι₁]
      rcases hx with e | e
      · rw [hκ.flip_apply_flip _ e, e, M.flip_flip]
        exact ⟨hd, h.flip_mem _ hr⟩
      · rw [hκ.flip_apply_flip_rot _ e, e, M.flip_flip]
        exact ⟨hr, h.flip_mem _ hd⟩
    have hm' : ∀ x, isMerged M κ d (ι₁ x) = false →
        isCutSide M₁ ι₁ x = isCutSide M ι x := fun x hx => by
      rw [← Bool.not_eq_true, isMerged_eq_true_iff, not_or] at hx
      rw [Bool.eq_iff_iff, isCutSide_eq_true_iff, isCutSide_eq_true_iff, ← hmem,
        hκ.flip_apply _ hx.1 hx.2, hι₁]
    have hstep : ∀ x, isMerged M κ d (ι₁ x) = false → isCutSide M ι x = true →
        isMerged M κ d ((M₁.rot⁻¹ * M₁.flip) (ι₁ x)) = false ∧
          κ ((M₁.rot⁻¹ * M₁.flip) (ι₁ x)) = (M.rot⁻¹ * M.flip) (ι x) := fun x hx hc => by
      rw [← Bool.not_eq_true, isMerged_eq_true_iff] at hx
      have hs := hκ.faceStep_of_ne _ hx
      have hn := h.faceStep_notMem ((isCutSide_eq_true_iff x).1 hc)
      rw [← Bool.not_eq_true, isMerged_eq_true_iff, hs, hι₁]
      refine ⟨?_, rfl⟩
      rintro (e | e) <;> rw [e] at hn
      exacts [hn (h.flip_mem _ hd), hn (h.flip_mem _ hr)]
    let X₁ : E₁ → C := eraseVertexColour M κ d o₁ X
    have hleg := fun x (hx : isMerged M κ d (ι₁ x) = true) =>
      heq_legIso_bundle (o := o) (o' := o₁) (X := X) hκ (fun y => rfl) hx (β := β x) (by
        rw [hι₁]
        exact hcut x (hm x hx).1)
    let β₁ : D' → Bundle C := fun x =>
      cond (isMerged M κ d (ι₁ x)) (.single (β x).strand.1 (β x).strand.2) (β x)
    have hβt : ∀ x, isMerged M κ d (ι₁ x) = true →
        β₁ x = .single (o₁.1 (ι₁ x)) (X₁ (M₁.edge (ι₁ x))) := fun x hx => by
      simp only [β₁, hx, cond_true, (hleg x hx).1, X₁]
    have hβf : ∀ x, isMerged M κ d (ι₁ x) = false → β₁ x = β x := fun x hx => by
      simp only [β₁, hx, cond_false]
    have hβ₁ : ∀ x, (β₁ x).strands =
        (sides M₁ (isCutSide M₁ ι₁ x) (ι₁ x)).map fun y => (o₁.1 y, X₁ (M₁.edge y)) := fun x => by
      cases hx : isMerged M κ d (ι₁ x) with
      | true =>
        rw [hβt x hx, (hm x hx).2]
        rfl
      | false =>
        have hX : ∀ y, isMerged M κ d y = false → (o₁.1 y, X₁ (M₁.edge y)) =
            (o.1 (κ y), X (M.edge (κ y))) := fun y hy =>
          Prod.ext rfl (eraseVertexColour_edge_of_isMerged_eq_false hκ X hy)
        rw [hβf x hx, hβ, hm' x hx]
        cases hc : isCutSide M ι x with
        | false =>
          change [(o.1 (ι x), X (M.edge (ι x)))] = [(o₁.1 (ι₁ x), X₁ (M₁.edge (ι₁ x)))]
          rw [hX _ hx, hι₁]
        | true =>
          change [(o.1 (ι x), X (M.edge (ι x))),
              (o.1 ((M.rot⁻¹ * M.flip) (ι x)), X (M.edge ((M.rot⁻¹ * M.flip) (ι x))))] =
            [(o₁.1 (ι₁ x), X₁ (M₁.edge (ι₁ x))), (o₁.1 ((M₁.rot⁻¹ * M₁.flip) (ι₁ x)),
              X₁ (M₁.edge ((M₁.rot⁻¹ * M₁.flip) (ι₁ x))))]
          rw [hX _ hx, hX _ (hstep x hx hc).1, (hstep x hx hc).2, hι₁]
    have hβ₁' : ∀ x, (β₁ x).strand = (o'.1 x, X' (M'.edge x)) := fun x => by
      rw [← hβ']
      simp only [β₁]
      cases isMerged M κ d (ι₁ x) <;> rfl
    have hA : ∀ x, listObj (leg M₁ o₁ X₁) (sides M₁ (isCutSide M₁ ι₁ x) (ι₁ x)) =
        listObj (fun p : Bool × C => signed p.1 p.2) (β₁ x).strands := fun x => by
      rw [hβ₁, listObj_map]
    have hB : ∀ x, signed (β₁ x).strand.1 (β₁ x).strand.2 = leg M' o' X' x := fun x => by
      rw [hβ₁']
    let g₁ : ∀ x, listObj (leg M₁ o₁ X₁) (sides M₁ (isCutSide M₁ ι₁ x) (ι₁ x)) ⟶ leg M' o' X' x :=
      fun x => eqToHom (hA x) ≫ (β₁ x).iso.hom ≫ eqToHom (hB x)
    have hg₁ : ∀ x, HEq (g₁ x) (β₁ x).iso.hom := fun x => by
      have k : ∀ {A A' B B' : C} (e : A = A') (f : A' ⟶ B) (e' : B = B'),
          HEq (eqToHom e ≫ f ≫ eqToHom e') f := by
        rintro A _ B _ rfl f rfl
        simp
      exact k _ _ _
    have hM₁ := (hκ.hasGenus_iff 0).2 hM
    have e₁ := graphEvaluation_eraseVertex k hM hM₁ hκ (o := o) (o' := o₁) (base := base)
      (base' := ⟨b₁, hb₁⟩) (fun y => rfl) (fun f => (hb₁' f).symm) X φ
    have e₂ := graphEvaluation_subdivision hM₁ hM' h₁ (base := ⟨b₁, hb₁⟩) hb₂ β₁ hβ₁ hβ₁' g₁ hg₁
      fun f => φ (M.face (κ (b₁ f))) ≫ (wordIso hκ (fun y => rfl) (fun f => (hb₁' f).symm) X f).hom
    refine Eq.trans (congrArg (graphEvaluation k M' hM' o' base' X') (funext fun f => ?_))
      (e₂.trans e₁)
    have hw : ∀ x, (sides M₁ (isCutSide M₁ ι₁ x) (ι₁ x)).flatMap
        (fun y => sides M (isMerged M κ d y) (κ y)) = sides M (isCutSide M ι x) (ι x) := fun x => by
      cases hx : isMerged M κ d (ι₁ x) with
      | true =>
        rw [(hm x hx).1, (hm x hx).2]
        change sides M (isMerged M κ d (ι₁ x)) (κ (ι₁ x)) ++ [] = _
        rw [hx, hι₁, List.append_nil]
      | false =>
        rw [hm' x hx]
        cases hc : isCutSide M ι x with
        | false =>
          change sides M (isMerged M κ d (ι₁ x)) (κ (ι₁ x)) ++ [] = _
          rw [hx, hι₁, List.append_nil]
        | true =>
          change sides M (isMerged M κ d (ι₁ x)) (κ (ι₁ x)) ++
            (sides M (isMerged M κ d ((M₁.rot⁻¹ * M₁.flip) (ι₁ x)))
              (κ ((M₁.rot⁻¹ * M₁.flip) (ι₁ x))) ++ []) = _
          rw [hx, (hstep x hx hc).1, (hstep x hx hc).2, hι₁]
          rfl
    have hG : ∀ x, HEq (blockMap (fun y => sides M (isMerged M κ d y) (κ y))
        (fun y => (legIso (o := o) (o' := o₁) hκ (fun y => rfl) X y).hom)
          (sides M₁ (isCutSide M₁ ι₁ x) (ι₁ x)) ≫ g₁ x) (g x) := fun x => by
      cases hx : isMerged M κ d (ι₁ x) with
      | true =>
        have hl := (hβ' x).symm.trans (hleg x hx).1
        refine (heq_blockMap_single_comp _ _ (x := ι₁ x) (by rw [(hm x hx).2]; rfl)
          (congrArg (fun p : Bool × C => signed p.1 p.2) hl) ((hg₁ x).trans ?_)).trans
            ((hleg x hx).2.trans (hg x).symm)
        rw [hβt x hx]
        rfl
      | false =>
        obtain ⟨e, he⟩ := exists_blockMap_legIso_eq_eqToHom (o := o) (o' := o₁) hκ (fun y => rfl) X
          (sides M₁ (isCutSide M₁ ι₁ x) (ι₁ x)) fun z hz => by
            rw [hm' x hx] at hz
            cases hc : isCutSide M ι x with
            | false =>
              rw [hc] at hz
              rwa [List.mem_singleton.1 hz]
            | true =>
              rw [hc] at hz
              rcases List.mem_cons.1 hz with rfl | hz
              · exact hx
              · rw [List.mem_singleton.1 hz]
                exact (hstep x hx hc).1
        have k : ∀ {A A' B : C} (e : A = A') (f : A' ⟶ B), HEq (eqToHom e ≫ f) f := by
          rintro A _ B rfl f
          simp
        rw [he]
        refine (k _ _).trans ((hg₁ x).trans (HEq.trans ?_ (hg x).symm))
        rw [hβf x hx]
    have hfin : ∀ f' (_ : f' = M.face (ι (base'.1 f))) {Z : C} {w : List D}
        (T : listObj (leg M o X) w ⟶ Z) (e : walk M (base.1 f') = w)
        (e' : walk M (base.1 (M.face (ι (base'.1 f)))) = w),
        φ (M.face (ι (base'.1 f))) ≫ (castIso (leg M o X) e').hom ≫ T =
          φ f' ≫ (castIso (leg M o X) e).hom ≫ T := by
      rintro _ rfl Z w T e e'
      rfl
    rw [wordIso, Iso.trans_hom, blockIso_hom]
    simp only [Category.assoc]
    rw [← Category.assoc (blockMap _ _ _), blockMap_castIso, Category.assoc, blockMap_blockMap,
      castIso_hom_trans_assoc, castIso_hom_trans_assoc]
    have hf : M.face (κ (b₁ (M₁.face (ι₁ (base'.1 f))))) = M.face (ι (base'.1 f)) := by
      rw [hb₂, hι₁]
    have hwf : walk M (base.1 (M.face (κ (b₁ (M₁.face (ι₁ (base'.1 f))))))) =
        (walk M' (base'.1 f)).flatMap fun x => sides M (isCutSide M ι x) (ι x) := by
      rw [hf, hb]
      exact walk_eq_flatMap_subdivision h _
    rw [castIso_blockMap_congr _ _ hw hG _ _ hwf]
    exact hfin _ hf _ hwf _
termination_by Nat.card D

end Evaluation

end StringNet
