import Canon.Lemmas.Links3.StringNet.PlanarGraphValue

/-!
# The value of a circle in a spherical category

A vector with the word of a circle is the coevaluation followed by an endomorphism of the colour.
Its two evaluations, before and after a rotation, are the right and the left trace of that
endomorphism.  So in a spherical category a circle with one vertex has only one value.

## Main results

* `Published3.PlanarGraph.rotateLine_turnOff`: the evaluation does not change under a rotation.
* `Published3.PlanarGraph.hasValue_circle_iff`: the value of a circle with one vertex.
-/

namespace Published3.PlanarGraph

open CategoryTheory MonoidalCategory BordismPresentation.StringNet Autonomous

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A vector of `X ⊗ Xᘁ` is the coevaluation followed by an endomorphism of `X`. -/
theorem exists_coevaluation_whiskerRight (X : C) (c : 𝟙_ C ⟶ X ⊗ Xᘁ) :
    ∃ f : X ⟶ X, η_ X Xᘁ ≫ f ▷ Xᘁ = c := by
  refine ⟨𝟙 X ⊗≫ c ▷ X ⊗≫ X ◁ ε_ X Xᘁ ⊗≫ 𝟙 X, ?_⟩
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ X Xᘁ ≫ c ▷ (X ⊗ Xᘁ)) ⊗≫ (X ◁ ε_ X Xᘁ) ▷ Xᘁ ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (c ▷ 𝟙_ C ≫ _ ◁ η_ X Xᘁ) ⊗≫ (X ◁ ε_ X Xᘁ) ▷ Xᘁ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = c ⊗≫ X ◁ (Xᘁ ◁ η_ X Xᘁ ≫ (α_ Xᘁ X Xᘁ).inv ≫ ε_ X Xᘁ ▷ Xᘁ) ⊗≫ 𝟙 _ := by monoidal
    _ = c ⊗≫ X ◁ ((ρ_ Xᘁ).hom ≫ (λ_ Xᘁ).inv) ⊗≫ 𝟙 _ := by
      rw [ExactPairing.coevaluation_evaluation]
    _ = _ := by monoidal

variable [PivotalCategoryB C]

/-- A vector of `Xᘁ ⊗ X` is the other coevaluation followed by an endomorphism of `X`. -/
theorem exists_coevaluation_whiskerLeft (X : C) (c : 𝟙_ C ⟶ (Xᘁ : C) ⊗ X) :
    ∃ f : X ⟶ X, η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
      (Xᘁ : C) ◁ ((PivotalCategoryB.pivotalIso X).inv ≫ f) = c := by
  let p := PivotalCategoryB.pivotalIso X
  let D : C := (Xᘁ : C)
  let E : C := (Dᘁ : C)
  refine ⟨𝟙 X ⊗≫ X ◁ c ⊗≫ (p.hom ▷ D ≫ ε_ D E) ▷ X ⊗≫ 𝟙 X, ?_⟩
  calc _ = η_ D E ⊗≫ D ◁ (p.inv ▷ 𝟙_ C ≫ X ◁ c) ⊗≫ D ◁ (p.hom ▷ (D ⊗ X)) ⊗≫
          (D ◁ ε_ D E) ▷ X ⊗≫ 𝟙 _ := by monoidal
    _ = η_ D E ⊗≫ D ◁ (E ◁ c ≫ p.inv ▷ (D ⊗ X)) ⊗≫ D ◁ (p.hom ▷ (D ⊗ X)) ⊗≫
          (D ◁ ε_ D E) ▷ X ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = η_ D E ⊗≫ D ◁ (E ◁ c) ⊗≫ D ◁ ((p.inv ≫ p.hom) ▷ (D ⊗ X)) ⊗≫
          (D ◁ ε_ D E) ▷ X ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (η_ D E ▷ 𝟙_ C ≫ _ ◁ c) ⊗≫ (D ◁ ε_ D E) ▷ X ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ c ≫ η_ D E ▷ _) ⊗≫ (D ◁ ε_ D E) ▷ X ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = c ⊗≫ (η_ D E ▷ D ≫ (α_ _ _ _).hom ≫ D ◁ ε_ D E) ▷ X ⊗≫ 𝟙 _ := by monoidal
    _ = c ⊗≫ ((λ_ D).hom ≫ (ρ_ D).inv) ▷ X ⊗≫ 𝟙 _ := by
      rw [ExactPairing.evaluation_coevaluation]
    _ = _ := by monoidal

/-- The vector of an endomorphism of `X`, with the word of a circle. -/
abbrev endoTurn {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ lineObj [(X, true), (X, false)] :=
  (η_ X Xᘁ ≫ f ▷ Xᘁ) ≫ X ◁ (ρ_ Xᘁ).inv

/-- The vector of an endomorphism of `X`, with the word of a circle that runs the other way. -/
abbrev endoTurnRev {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ lineObj [(X, false), (X, true)] :=
  (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ((PivotalCategoryB.pivotalIso X).inv ≫ f)) ≫
    (Xᘁ : C) ◁ (ρ_ X).inv

/-- The evaluation of the vector of an endomorphism is its right trace. -/
theorem endoTurn_turnOff {X : C} (f : X ⟶ X) :
    endoTurn f ≫ turnOff (X, true) = PivotalCategoryB.rightTrace f := by
  simp only [endoTurn, turnOff, PivotalCategoryB.rightTrace]
  dsimp [_root_.StringNet.signed]
  monoidal

/-- The evaluation of the other vector of an endomorphism is its left trace. -/
theorem endoTurnRev_turnOff {X : C} (f : X ⟶ X) :
    endoTurnRev f ≫ turnOff (X, false) = PivotalCategoryB.leftTrace f := by
  simp only [endoTurnRev, turnOff, PivotalCategoryB.leftTrace]
  dsimp [_root_.StringNet.signed]
  monoidal

/-- After a rotation the evaluation of the vector of an endomorphism is its left trace. -/
theorem rotateLine_endoTurn_turnOff {X : C} (f : X ⟶ X) :
    rotateLine (X, true) [(X, false)] (endoTurn f) ≫ turnOff (X, false) =
      PivotalCategoryB.leftTrace f := by
  change (turnOn (X, false) ≫ _ ≫ _ ≫ _ ≫ removeLine [] ([(X, false)] ++ [(X, true)])
    (turnOff (X, false))) ≫ _ = _
  simp only [insertLine, removeLine, turnOn, turnOff, castLine, endoTurn]
  dsimp only [opposite, lineObj, List.map, List.cons_append, List.nil_append, listObj,
    _root_.StringNet.signed, appIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp [_root_.StringNet.signed]
  simp only [Category.assoc]
  repeat erw [eqToHom_refl]
  dsimp [whiskerLeftIso, Iso.trans, Iso.symm]
  simp only [PivotalCategoryB.leftTrace]
  set p := PivotalCategoryB.pivotalIso X
  let D : C := (Xᘁ : C)
  let E : C := (Dᘁ : C)
  calc _ = η_ D E ⊗≫ D ◁ p.inv ⊗≫ D ◁ ((η_ X D ≫ f ▷ D) ▷ X) ⊗≫
        (ε_ X D ▷ (D ⊗ X) ≫ 𝟙_ C ◁ ε_ X D) ⊗≫ 𝟙 _ := by monoidal
    _ = η_ D E ⊗≫ D ◁ p.inv ⊗≫ D ◁ ((η_ X D ≫ f ▷ D) ▷ X) ⊗≫
        ((D ⊗ X) ◁ ε_ X D ≫ ε_ X D ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = η_ D E ⊗≫ D ◁ p.inv ⊗≫ D ◁ (η_ X D ▷ X ⊗≫ (f ▷ (D ⊗ X) ≫ X ◁ ε_ X D)) ⊗≫
        ε_ X D ⊗≫ 𝟙 _ := by monoidal
    _ = η_ D E ⊗≫ D ◁ p.inv ⊗≫ D ◁ (η_ X D ▷ X ⊗≫ (X ◁ ε_ X D ≫ f ▷ 𝟙_ C)) ⊗≫
        ε_ X D ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = η_ D E ⊗≫ D ◁ p.inv ⊗≫ D ◁ ((η_ X D ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X D) ⊗≫ f) ⊗≫
        ε_ X D ⊗≫ 𝟙 _ := by monoidal
    _ = η_ D E ⊗≫ D ◁ p.inv ⊗≫ D ◁ (((λ_ X).hom ≫ (ρ_ X).inv) ⊗≫ f) ⊗≫ ε_ X D ⊗≫ 𝟙 _ := by
      rw [ExactPairing.evaluation_coevaluation]
    _ = _ := by monoidal

/-- After a rotation the evaluation of the other vector of an endomorphism is its right trace. -/
theorem rotateLine_endoTurnRev_turnOff {X : C} (f : X ⟶ X) :
    rotateLine (X, false) [(X, true)] (endoTurnRev f) ≫ turnOff (X, true) =
      PivotalCategoryB.rightTrace f := by
  change (turnOn (X, true) ≫ _ ≫ _ ≫ _ ≫ removeLine [] ([(X, true)] ++ [(X, false)])
    (turnOff (X, true))) ≫ _ = _
  simp only [insertLine, removeLine, turnOn, turnOff, castLine, endoTurnRev]
  dsimp only [opposite, lineObj, List.map, List.cons_append, List.nil_append, listObj,
    _root_.StringNet.signed, appIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp [_root_.StringNet.signed]
  simp only [Category.assoc]
  repeat erw [eqToHom_refl]
  dsimp [whiskerLeftIso, Iso.trans, Iso.symm]
  simp only [PivotalCategoryB.rightTrace]
  set p := PivotalCategoryB.pivotalIso X
  let D : C := (Xᘁ : C)
  let E : C := (Dᘁ : C)
  calc _ = η_ X D ⊗≫ X ◁ η_ D E ▷ D ⊗≫ ((X ⊗ D) ◁ (p.inv ≫ f) ≫
        (p.hom ▷ D ≫ ε_ D E) ▷ X) ▷ D ⊗≫ p.hom ▷ D ⊗≫ ε_ D E := by monoidal
    _ = η_ X D ⊗≫ X ◁ η_ D E ▷ D ⊗≫
        ((p.hom ▷ D ≫ ε_ D E) ▷ E ≫ 𝟙_ C ◁ (p.inv ≫ f)) ▷ D ⊗≫ p.hom ▷ D ⊗≫ ε_ D E := by
      rw [whisker_exchange]
    _ = η_ X D ⊗≫ (X ◁ η_ D E ≫ p.hom ▷ (D ⊗ E)) ▷ D ⊗≫
        (ε_ D E ▷ E ⊗≫ p.inv ≫ f) ▷ D ⊗≫ p.hom ▷ D ⊗≫ ε_ D E := by monoidal
    _ = η_ X D ⊗≫ (p.hom ▷ 𝟙_ C ≫ E ◁ η_ D E) ▷ D ⊗≫
        (ε_ D E ▷ E ⊗≫ p.inv ≫ f) ▷ D ⊗≫ p.hom ▷ D ⊗≫ ε_ D E := by
      rw [whisker_exchange]
    _ = η_ X D ⊗≫ (p.hom ⊗≫ (E ◁ η_ D E ≫ (α_ E D E).inv ≫ ε_ D E ▷ E) ⊗≫ p.inv ≫ f) ▷ D ⊗≫
        p.hom ▷ D ⊗≫ ε_ D E := by monoidal
    _ = η_ X D ⊗≫ (p.hom ⊗≫ ((ρ_ E).hom ≫ (λ_ E).inv) ⊗≫ p.inv ≫ f) ▷ D ⊗≫
        p.hom ▷ D ⊗≫ ε_ D E := by
      rw [ExactPairing.coevaluation_evaluation]
    _ = η_ X D ⊗≫ ((p.hom ≫ p.inv) ≫ f) ▷ D ⊗≫ p.hom ▷ D ⊗≫ ε_ D E := by monoidal
    _ = _ := by
      rw [Iso.hom_inv_id]
      monoidal

/-- In a spherical category a vector with the word of a circle has the same evaluation after a
rotation. -/
theorem rotateLine_turnOff [IsSpherical C] :
    ∀ (a : C × Bool) (c : 𝟙_ C ⟶ lineObj [a, opposite a]),
      rotateLine a [opposite a] c ≫ castLine (by simp [opposite]) ≫ turnOff (opposite a) =
        c ≫ turnOff a
  | (X, true), c => by
    obtain ⟨f, hf⟩ := exists_coevaluation_whiskerRight X (c ≫ X ◁ (ρ_ Xᘁ).hom)
    obtain rfl : endoTurn f = c := (Iso.comp_inv_eq (whiskerLeftIso X (ρ_ (Xᘁ : C)))).2 hf
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (rotateLine_endoTurn_turnOff f)).trans
      ((IsSpherical.leftTrace_eq_rightTrace f).trans (endoTurn_turnOff f).symm)
  | (X, false), c => by
    obtain ⟨f, hf⟩ := exists_coevaluation_whiskerLeft X (c ≫ (Xᘁ : C) ◁ (ρ_ X).hom)
    obtain rfl : endoTurnRev f = c := (Iso.comp_inv_eq (whiskerLeftIso (Xᘁ : C) (ρ_ X))).2 hf
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (rotateLine_endoTurnRev_turnOff f)).trans
      ((IsSpherical.leftTrace_eq_rightTrace f).symm.trans (endoTurnRev_turnOff f).symm)

/-- A loop alone is left out by its evaluation. -/
theorem removeLine_nil : ∀ a : C × Bool,
    removeLine [] [] (m := [a, opposite a]) (turnOff a) = turnOff a
  | (X, true) => by
    simp only [removeLine, turnOff]
    dsimp only [opposite, lineObj, List.cons_append, List.nil_append, listObj,
      _root_.StringNet.signed, appIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      whiskerLeftIso_hom, whiskerLeftIso_inv]
    dsimp [_root_.StringNet.signed, whiskerLeftIso, Iso.trans, Iso.symm]
    monoidal
  | (X, false) => by
    simp only [removeLine, turnOff]
    dsimp only [opposite, lineObj, List.cons_append, List.nil_append, listObj,
      _root_.StringNet.signed, appIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      whiskerLeftIso_hom, whiskerLeftIso_inv]
    dsimp [_root_.StringNet.signed, whiskerLeftIso, Iso.trans, Iso.symm]
    monoidal

variable {κ : Type w} {F : κ → C}

/-- The colour of a circle without its edge is the evaluation. -/
theorem eraseLoop_nil (a : κ × Bool)
    (c : 𝟙_ C ⟶ lineObj ([a, otherHalf a].map (outgoing F))) :
    (Vertex.eraseLoop [] a [] c).2 = c ≫ turnOff (outgoing F a) :=
  congrArg (c ≫ ·) ((Category.id_comp _).trans
    ((Category.comp_id _).trans (removeLine_nil (outgoing F a))))

/-- In a spherical category a circle with one vertex has only one value, the evaluation of the
colour of the vertex. -/
theorem hasValue_circle_iff [IsSpherical C] (a : κ × Bool)
    (c : 𝟙_ C ⟶ lineObj ([a, otherHalf a].map (outgoing F))) (z : 𝟙_ C ⟶ 𝟙_ C) :
    HasValue [(⟨[a, otherHalf a], c⟩ : Vertex F)] ⟨[], z⟩ ↔ z = c ≫ turnOff (outgoing F a) := by
  let P (S : List (Vertex F)) (z : 𝟙_ C ⟶ 𝟙_ C) : Prop :=
    (S = [] → z = 𝟙 _) ∧ (∀ c, S = [⟨[], c⟩] → z = c) ∧
      ∀ (a : κ × Bool) (c : 𝟙_ C ⟶ lineObj ([a, otherHalf a].map (outgoing F))),
        S = [⟨[a, otherHalf a], c⟩] → z = c ≫ turnOff (outgoing F a)
  have h {S : List (Vertex F)} {z : 𝟙_ C ⟶ 𝟙_ C} (hS : HasValue S ⟨[], z⟩) : P S z := by
    refine HasValue.induction_closed (P := P) (by simp [P]) (fun d _ ih => ?_) (fun h _ ih => ?_)
      (fun b L d _ ih => ?_) (fun U b W c d _ _ => by simp [P]) (fun U b W d _ ih => ?_) hS
    · refine ⟨by simp, fun c hc => ?_, fun a c hc => ?_⟩
      · obtain ⟨h1, rfl⟩ := List.cons_eq_cons.1 hc
        rw [ih.1 rfl, Category.comp_id]
        simpa using h1
      · simpa using congrArg (List.map Sigma.fst) hc
    · refine ⟨fun hT => ih.1 ?_, fun c hT => ih.2.1 c ?_, fun a c hT => ih.2.2 a c ?_⟩
      · subst hT
        exact List.perm_nil.1 h
      · subst hT
        exact List.perm_singleton.1 h
      · subst hT
        exact List.perm_singleton.1 h
    · refine ⟨by simp, by simp, fun a c hc => ?_⟩
      obtain ⟨h1, rfl⟩ := List.cons_eq_cons.1 hc
      obtain ⟨h2, h3⟩ := List.cons_eq_cons.1 (congrArg Sigma.fst h1)
      subst h2 h3
      obtain rfl : d = c := by simpa using h1
      have h4 := rotateLine_turnOff (outgoing F b) d
      obtain ⟨x, _ | _⟩ := b
      · exact (ih.2.2 (x, true) _ rfl).trans ((Category.assoc _ _ _).trans h4)
      · exact (ih.2.2 (x, false) _ rfl).trans ((Category.assoc _ _ _).trans h4)
    · refine ⟨by simp, by simp, fun a c hc => ?_⟩
      obtain ⟨h1, rfl⟩ := List.cons_eq_cons.1 hc
      have h2 : U ++ b :: otherHalf b :: W = [a, otherHalf a] := congrArg Sigma.fst h1
      have h3 : U.length + (W.length + 2) = 2 := by simpa using congrArg List.length h2
      obtain rfl : U = [] := List.length_eq_zero_iff.1 (by omega)
      obtain rfl : W = [] := List.length_eq_zero_iff.1 (by omega)
      obtain ⟨rfl, -⟩ := List.cons_eq_cons.1 h2
      obtain rfl : d = c := by simpa using h1
      exact (ih.2.1 _ rfl).trans (eraseLoop_nil b d)
  refine ⟨fun h1 => (h h1).2.2 a c rfl, ?_⟩
  rintro rfl
  refine HasValue.loop [] a [] c ?_
  exact ((Category.comp_id _).trans (eraseLoop_nil a c)) ▸
    HasValue.isolated (F := F) (Vertex.eraseLoop [] a [] c).2 .empty

end Published3.PlanarGraph
