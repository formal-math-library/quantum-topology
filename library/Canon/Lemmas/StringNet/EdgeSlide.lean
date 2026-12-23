import Canon.Lemmas.StringNet.EdgeAddErase
import Canon.Lemmas.CategoryTheory.DualityFunctor

/-!
# Sliding a vertex across one edge

Tools for the slide relation of coloured graphs along a family of morphisms on the strands
that is the identity away from one edge. A vertex is determined by its mate under the pairing
of its first leg (`StringNet.contractLeg_signedPairing_injective`), so a vertex whose first leg
crosses the edge is made from any cap by a morphism on the colour of the edge
(`StringNet.exists_mixed_of_false`, `StringNet.exists_mixed_of_true`); the other vertices are
not changed (`StringNet.exists_comp_listMap_eq`).
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous Function

section Mate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A vertex is recovered from its mate under a pairing of its first leg, when the pairing has
a copairing that satisfies a zigzag identity with it. -/
theorem comp_whiskerLeft_contractLeg {A B W : C} (e : B ⊗ A ⟶ 𝟙_ C) (u : 𝟙_ C ⟶ A ⊗ B)
    (hu : u ▷ A ≫ (α_ A B A).hom ≫ A ◁ e = (λ_ A).hom ≫ (ρ_ A).inv) (φ : 𝟙_ C ⟶ A ⊗ W) :
    u ≫ A ◁ contractLeg e φ = φ := by
  calc
    _ = 𝟙 _ ⊗≫ (u ▷ 𝟙_ C ≫ (A ⊗ B) ◁ φ) ⊗≫ A ◁ e ▷ W ⊗≫ 𝟙 _ := by
      dsimp only [contractLeg]
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ φ ≫ u ▷ (A ⊗ W)) ⊗≫ A ◁ e ▷ W ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = φ ≫ ((λ_ A).inv ≫ (u ▷ A ≫ (α_ A B A).hom ≫ A ◁ e) ≫ (ρ_ A).hom) ▷ W := by
      monoidal
    _ = φ := by
      rw [hu]
      simp

/-- A pairing of the first leg of a vertex after an equality of objects: its mate is the mate
under the pairing after the morphism of the equality. -/
theorem contractLeg_eqToHom_comp {A B B' W : C} (h : B' = B) (h' : B' ⊗ A = B ⊗ A)
    (e : B ⊗ A ⟶ 𝟙_ C) (φ : 𝟙_ C ⟶ A ⊗ W) :
    contractLeg (eqToHom h' ≫ e) φ = eqToHom h ≫ contractLeg e φ := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp]

end Mate

section Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- A vertex is determined by its mate under the pairing of its first leg with the same strand
in the other direction. -/
theorem contractLeg_signedPairing_injective (b : Bool) (Z : C) {W : C} :
    Function.Injective
      (contractLeg (signedPairing b Z) : (𝟙_ C ⟶ signed b Z ⊗ W) → (signed (!b) Z ⟶ W)) := by
  intro φ φ' h
  cases b
  · have key := comp_whiskerLeft_contractLeg (W := W) (pivotalEvaluation Z)
      (pivotalCoevaluation Z)
      (@ExactPairing.evaluation_coevaluation' _ _ _ _ _ (PivotalCategoryB.leftDualPairing Z))
    have h' : contractLeg (pivotalEvaluation Z) φ = contractLeg (pivotalEvaluation Z) φ' := h
    exact (key φ).symm.trans ((congrArg (fun t => pivotalCoevaluation Z ≫ (Zᘁ : C) ◁ t) h').trans
      (key φ'))
  · have key := comp_whiskerLeft_contractLeg (W := W) (ε_ Z (Zᘁ : C)) (η_ Z (Zᘁ : C))
      (ExactPairing.evaluation_coevaluation' (X := Z) (Y := (Zᘁ : C)))
    have h' : contractLeg (ε_ Z (Zᘁ : C)) φ = contractLeg (ε_ Z (Zᘁ : C)) φ' := h
    exact (key φ).symm.trans ((congrArg (fun t => η_ Z (Zᘁ : C) ≫ Z ◁ t) h').trans (key φ'))

/-- A vertex whose first leg is a strand against its direction is made from a cap by a
morphism on the colour of that strand, which goes to the colour of the cap. -/
theorem exists_mixed_of_false {b : Bool} (hb : b = false) {A B W W' : C} (hW : W' = W)
    (ψ₁ : 𝟙_ C ⟶ signed b A ⊗ W) (c : 𝟙_ C ⟶ signed b B ⊗ W') (m : W' ⟶ signed (!b) B)
    (hmc : m ≫ contractLeg (signedPairing b B) c = 𝟙 W') :
    ∃ (g₀ : A ⟶ B) (ν : 𝟙_ C ⟶ mixed b A B ⊗ W) (hh : signed b B ⊗ W = signed b B ⊗ W'),
      ψ₁ = ν ≫ toSource b g₀ ▷ W ∧ c = (ν ≫ toTarget b g₀ ▷ W) ≫ eqToHom hh := by
  subst hb hW
  have key : ∀ (ψ₀ : 𝟙_ C ⟶ (Aᘁ : C) ⊗ W') (c₀ : 𝟙_ C ⟶ (Bᘁ : C) ⊗ W') (m₀ : W' ⟶ B),
      m₀ ≫ contractLeg (pivotalEvaluation B) c₀ = 𝟙 W' →
      ψ₀ = c₀ ≫ (contractLeg (pivotalEvaluation A) ψ₀ ≫ m₀)ᘁ ▷ W' := by
    intro ψ₀ c₀ m₀ h
    apply contractLeg_signedPairing_injective false A
    change contractLeg (pivotalEvaluation A) ψ₀ = contractLeg (pivotalEvaluation A) _
    rw [contractLeg_comp_whiskerRight, ← pivotalEvaluation_dinatural,
      contractLeg_whiskerRight_comp, Category.assoc, h, Category.comp_id]
  have key' : ∀ c₀ : 𝟙_ C ⟶ (Bᘁ : C) ⊗ W', c₀ = (c₀ ≫ 𝟙 (Bᘁ : C) ▷ W') ≫ 𝟙 _ := fun c₀ => by
    rw [id_whiskerRight, Category.comp_id, Category.comp_id]
  exact ⟨contractLeg (pivotalEvaluation A) ψ₁ ≫ m, c, rfl, key ψ₁ c m hmc, key' c⟩

/-- A vertex whose first leg is a strand in its direction is made from a cap by a morphism on
the colour of that strand, which comes from the colour of the cap. -/
theorem exists_mixed_of_true {b : Bool} (hb : b = true) {A B W W' : C} (hW : W' = W)
    (ψ₁ : 𝟙_ C ⟶ signed b A ⊗ W) (c : 𝟙_ C ⟶ signed b B ⊗ W') (m : W' ⟶ signed (!b) B)
    (hmc : m ≫ contractLeg (signedPairing b B) c = 𝟙 W') :
    ∃ (g₀ : B ⟶ A) (ν : 𝟙_ C ⟶ mixed b B A ⊗ W) (hh : signed b B ⊗ W = signed b B ⊗ W'),
      ψ₁ = ν ≫ toTarget b g₀ ▷ W ∧ c = (ν ≫ toSource b g₀ ▷ W) ≫ eqToHom hh := by
  subst hb hW
  have key : ∀ (ψ₀ : 𝟙_ C ⟶ A ⊗ W') (c₀ : 𝟙_ C ⟶ B ⊗ W') (m₀ : W' ⟶ (Bᘁ : C)),
      m₀ ≫ contractLeg (ε_ B (Bᘁ : C)) c₀ = 𝟙 W' →
      ∃ g₀ : B ⟶ A, ψ₀ = c₀ ≫ g₀ ▷ W' := by
    intro ψ₀ c₀ m₀ h
    obtain ⟨g₀, hg₀⟩ := rightAdjointMate_surjective (contractLeg (ε_ A (Aᘁ : C)) ψ₀ ≫ m₀)
    refine ⟨g₀, ?_⟩
    apply contractLeg_signedPairing_injective true A
    change contractLeg (ε_ A (Aᘁ : C)) ψ₀ = contractLeg (ε_ A (Aᘁ : C)) _
    rw [contractLeg_comp_whiskerRight, ← rightAdjointMate_comp_evaluation,
      contractLeg_whiskerRight_comp, hg₀, Category.assoc, h, Category.comp_id]
  obtain ⟨g₀, hg₀⟩ := key ψ₁ c m hmc
  have key' : ∀ c₀ : 𝟙_ C ⟶ B ⊗ W', c₀ = (c₀ ≫ 𝟙 B ▷ W') ≫ 𝟙 _ := fun c₀ => by
    rw [id_whiskerRight, Category.comp_id, Category.comp_id]
  exact ⟨g₀, c, rfl, hg₀, key' c⟩

end Pivotal

section EqToHom

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor product along a list of a family of morphisms of equalities of objects is the
morphism of an equality. -/
theorem exists_listMap_eq_eqToHom {L : Type*} {P Q : L → C} (G : ∀ y, P y ⟶ Q y) (l : List L)
    (hG : ∀ y ∈ l, ∃ h : P y = Q y, G y = eqToHom h) :
    ∃ h : listObj P l = listObj Q l, listMap G l = eqToHom h := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a l ih =>
    obtain ⟨h₁, e₁⟩ := hG a List.mem_cons_self
    obtain ⟨h₂, e₂⟩ := ih fun y hy => hG y (List.mem_cons_of_mem a hy)
    exact ⟨congrArg₂ (fun A B : C => A ⊗ B) h₁ h₂,
      by rw [listMap_cons, e₁, e₂, eqToHom_tensorObj]⟩

/-- The tensor product of a family of objects along a list only depends on the objects at the
members of the list. -/
theorem listObj_congr {L : Type*} {P Q : L → C} {l : List L} (h : ∀ y ∈ l, P y = Q y) :
    listObj P l = listObj Q l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    exact congrArg₂ (fun A B : C => A ⊗ B) (h a List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem a hy))

omit [MonoidalCategory C] in
/-- A family of morphisms between two families of objects that agree away from one index:
a given morphism at that index, and the morphisms of the equalities at the other indices. -/
theorem exists_hom_extend {L : Type*} {X Z : L → C} (e₀ : L) (hXZ : ∀ e, e ≠ e₀ → X e = Z e)
    (g₀ : X e₀ ⟶ Z e₀) :
    ∃ g : ∀ e, X e ⟶ Z e, g e₀ = g₀ ∧ ∀ e, e ≠ e₀ → ∃ h : X e = Z e, g e = eqToHom h := by
  classical
  refine ⟨fun e => if h : e = e₀ then eqToHom (by rw [h]) ≫ g₀ ≫ eqToHom (by rw [h])
    else eqToHom (hXZ e h), ?_, fun e he => ⟨hXZ e he, dif_neg he⟩⟩
  simp

end EqToHom

section Signed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The morphism of an equality of colours acts on a signed strand, towards its source, by
the morphism of an equality. -/
theorem exists_toSource_eq_eqToHom (b : Bool) {A B : C} (h : A = B) :
    ∃ h' : mixed b A B = signed b A, toSource b (eqToHom h) = eqToHom h' := by
  subst h
  cases b
  · exact ⟨rfl, rightAdjointMate_id⟩
  · exact ⟨rfl, rfl⟩

/-- The morphism of an equality of colours acts on a signed strand, towards its target, by
the morphism of an equality. -/
theorem exists_toTarget_eq_eqToHom (b : Bool) {A B : C} (h : A = B) :
    ∃ h' : mixed b A B = signed b B, toTarget b (eqToHom h) = eqToHom h' := by
  subst h
  cases b
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- A morphism of colours acts on a strand in its direction, towards its source, by the
identity. -/
theorem exists_toSource_eq_eqToHom_of_true {b : Bool} (hb : b = true) {A B : C} (g : A ⟶ B) :
    ∃ h' : mixed b A B = signed b A, toSource b g = eqToHom h' := by
  subst hb
  exact ⟨rfl, rfl⟩

/-- A morphism of colours acts on a strand against its direction, towards its target, by the
identity. -/
theorem exists_toTarget_eq_eqToHom_of_false {b : Bool} (hb : b = false) {A B : C}
    (g : A ⟶ B) : ∃ h' : mixed b A B = signed b B, toTarget b g = eqToHom h' := by
  subst hb
  exact ⟨rfl, rfl⟩

end Signed

section Face

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {base : F → D} {d : D}

/-- Vertices with legs `P₁` are made from vertices with legs `P` by a family of morphisms
`G₁` on the legs that are morphisms of equalities except on the first leg of the face of `d`,
when the vertex in the face of `d` is made from a vertex `ν` by the morphism on its first leg.
A second family `G₂` of morphisms on the legs `P`, morphisms of equalities on the other legs of
that face, then makes from them a vertex in the face of `d` that is made from `ν` by the
morphism on its first leg. -/
theorem exists_comp_listMap_eq {P P₁ P₂ : D → C} (G₁ : ∀ y, P y ⟶ P₁ y)
    (G₂ : ∀ y, P y ⟶ P₂ y) (hw : walk M (base (M.face d)) = d :: (walk M d).tail)
    (hG₁ : ∀ f, f ≠ M.face d → ∀ y ∈ walk M (base f), ∃ h : P y = P₁ y, G₁ y = eqToHom h)
    (hG₁' : ∀ y ∈ (walk M d).tail, ∃ h : P y = P₁ y, G₁ y = eqToHom h)
    (hG₂' : ∀ y ∈ (walk M d).tail, ∃ h : P y = P₂ y, G₂ y = eqToHom h)
    (ψ : ∀ f, 𝟙_ C ⟶ listObj P₁ (walk M (base f)))
    (ν : 𝟙_ C ⟶ P d ⊗ listObj P₁ (walk M d).tail)
    (hν : ψ (M.face d) ≫ (castIso P₁ hw).hom = ν ≫ G₁ d ▷ listObj P₁ (walk M d).tail) :
    ∃ μ : ∀ f, 𝟙_ C ⟶ listObj P (walk M (base f)),
      (fun f => μ f ≫ listMap G₁ (walk M (base f))) = ψ ∧
      ∃ hh : P₂ d ⊗ listObj P₁ (walk M d).tail = P₂ d ⊗ listObj P₂ (walk M d).tail,
        (μ (M.face d) ≫ listMap G₂ (walk M (base (M.face d)))) ≫ (castIso P₂ hw).hom =
          (ν ≫ G₂ d ▷ listObj P₁ (walk M d).tail) ≫ eqToHom hh := by
  classical
  obtain ⟨hS, eS⟩ := exists_listMap_eq_eqToHom G₁ _ hG₁'
  obtain ⟨hT, eT⟩ := exists_listMap_eq_eqToHom G₂ _ hG₂'
  have h1 : ((ν ≫ P d ◁ eqToHom hS.symm) ≫ (castIso P hw).inv) ≫
      listMap G₁ (walk M (base (M.face d))) = ψ (M.face d) := by
    have e : (castIso P hw).inv ≫ listMap G₁ (walk M (base (M.face d))) =
        listMap G₁ (d :: (walk M d).tail) ≫ (castIso P₁ hw).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, castIso_hom_listMap, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have e2 : P d ◁ eqToHom hS.symm ≫ (G₁ d ⊗ₘ eqToHom hS) =
        G₁ d ▷ listObj P₁ (walk M d).tail := by
      rw [tensorHom_def', ← whiskerLeft_comp_assoc, eqToHom_trans, eqToHom_refl,
        whiskerLeft_id, Category.id_comp]
    rw [Category.assoc, e, listMap_cons, eS, Category.assoc, reassoc_of% e2,
      ← Category.assoc, ← hν, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h2 : (((ν ≫ P d ◁ eqToHom hS.symm) ≫ (castIso P hw).inv) ≫
      listMap G₂ (walk M (base (M.face d)))) ≫ (castIso P₂ hw).hom =
      (ν ≫ G₂ d ▷ listObj P₁ (walk M d).tail) ≫
        eqToHom (congrArg (fun W => P₂ d ⊗ W) (hS.symm.trans hT)) := by
    have e : (castIso P hw).inv ≫ listMap G₂ (walk M (base (M.face d))) ≫
        (castIso P₂ hw).hom = listMap G₂ (d :: (walk M d).tail) := by
      rw [← castIso_hom_listMap, Iso.inv_hom_id_assoc]
    have e3 : P d ◁ eqToHom hS.symm ≫ (G₂ d ⊗ₘ eqToHom hT) =
        G₂ d ▷ listObj P₁ (walk M d).tail ≫
          eqToHom (congrArg (fun W => P₂ d ⊗ W) (hS.symm.trans hT)) := by
      rw [tensorHom_def', ← whiskerLeft_comp_assoc, eqToHom_trans, whisker_exchange,
        whiskerLeft_eqToHom]
    simp only [Category.assoc]
    rw [e, listMap_cons, eT, e3]
  have hall : ∀ f, ∃ μf : 𝟙_ C ⟶ listObj P (walk M (base f)),
      μf ≫ listMap G₁ (walk M (base f)) = ψ f := by
    intro f
    by_cases hf : f = M.face d
    · subst hf
      exact ⟨_, h1⟩
    · obtain ⟨h, e⟩ := exists_listMap_eq_eqToHom G₁ _ (hG₁ f hf)
      exact ⟨ψ f ≫ eqToHom h.symm,
        by rw [e, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]⟩
  choose μ₀ hμ₀ using hall
  refine ⟨update μ₀ (M.face d) ((ν ≫ P d ◁ eqToHom hS.symm) ≫ (castIso P hw).inv), ?_,
    congrArg (fun W => P₂ d ⊗ W) (hS.symm.trans hT), ?_⟩
  · funext f
    by_cases hf : f = M.face d
    · subst hf
      rw [update_self, h1]
    · rw [update_of_ne hf, hμ₀]
  · rw [update_self, h2]

end Face

end StringNet
