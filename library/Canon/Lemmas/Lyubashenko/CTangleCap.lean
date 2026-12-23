import Canon.Lyubashenko.CTangle
import Canon.Lemmas.Tangle.Coloured.ValueCup
import Canon.Lemmas.Tangle.CapCupPlanar
import Canon.Lemmas.Tangle.CircleNumbering

/-!
# The cap as the tangle of a planar circle

* `Lyubashenko.exists_isCutTangle`: a tangle of the right shape is a tangle of the framed link
  that closes it, numbered by the cuts.
* `Lyubashenko.exists_isCutTangle_cap`: the cap is a tangle of a planar circle with the blackboard
  framing.
* `Lyubashenko.cTangleMorphism_cap`: it represents the evaluation `X ⊗ X∨ ⟶ 𝟙`.
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous

namespace Lyubashenko

/-- The little arc under one cut is the cup `∅ ⟶ ↑↓`. -/
theorem cutCups_one :
    cutCups 1 = (TangleB.FramedHom.cup false :
      TangleB.FT.of [] ⟶ TangleB.FT.of (cutWord 1)) := by
  show (λ_ (TangleB.FT.of [])).inv ≫
      ((TangleB.FramedHom.cup false : TangleB.FT.of [] ⟶ TangleB.FT.of [false, true]) ⊗ₘ
        𝟙 (𝟙_ TangleB.FT)) = _
  refine (congrArg ((λ_ (TangleB.FT.of [])).inv ≫ ·) (tensorHom_id _ _)).trans ?_
  refine (congrArg (fun k => k ≫ _) unitors_inv_equal).trans ?_
  refine (rightUnitor_inv_naturality _).symm.trans ?_
  exact Category.comp_id _

/-- The little arcs admit one colour for each of them. -/
theorem admits_cutCups {S : Type*} [Nonempty S] : ∀ (m : ℕ) (x : Fin m → S),
    TangleB.FramedHom.Admits (cutCups m) ([] : List S) ((endLabels m).map x)
  | 0, _ => (TangleB.FramedHom.admits_strands_iff _).2 ⟨by simp [endLabels], rfl⟩
  | m + 1, x => by
    have h := admits_cutCups m fun i => x i.succ
    have e : (endLabels (m + 1)).map x =
        [x 0, x 0] ++ (endLabels m).map fun i => x i.succ := by
      simp [endLabels, List.finRange_succ, List.flatMap_map, List.map_flatMap]
    rw [e]
    exact (TangleB.FramedHom.stacking.admits_comp_iff _ _).2 ⟨[],
      (TangleB.FramedHom.admits_strands_iff _).2 ⟨rfl, rfl⟩,
      (TangleB.FramedHom.stacking.admits_tensor_iff _ _).2 ⟨[], [], [x 0, x 0], _, rfl, rfl,
        (TangleB.FramedHom.isClassOf_mk _ _).admits_iff.2
          ((TangleB.admits_cup_iff false).2 ⟨x 0, rfl, rfl⟩), h⟩⟩

/-- A tangle whose strings join the two ends of each pair, and which the little arcs close to `m`
curves, is a tangle of the framed link of these curves, numbered by the cuts. -/
theorem exists_isCutTangle {m : ℕ} {f : TangleB.FT.of (cutWord m) ⟶ TangleB.FT.of []}
    (hn : TangleB.FramedHom.NoCircles f)
    (hA : TangleB.FramedHom.Admits f ((endLabels m).map Fin.val) ([] : List ℕ))
    {W : FramedTangleB 0 m} (hW : TangleB.FT.IsMember (cutCups m ≫ f) W) :
    ∃ L, IsCutTangle f L := by
  obtain ⟨a, b, c, d, a', c', S, T, P, hS, hT, hP', hP⟩ :=
    (TangleB.FramedHom.isComp_iff (cutCups m) f (cutCups m ≫ f)).2 rfl
  obtain ⟨rfl, rfl⟩ := TangleB.FramedHom.IsClassOf.components hP' hW
  suffices h : ∃ τ : Equiv.Perm (Fin c'), List.Forall₂
      (fun e i => S.endPoint e ∈ Set.range ((P.renumberCircles τ).circle i))
      (S.faceEnds true) (endLabels c') by
    obtain ⟨τ, hτ⟩ := h
    exact ⟨_, hn, hA, a, b, c, d, S, T, P.renumberCircles τ, hS, hT, hP.renumberCircles τ, hτ,
      Knot.FramedLink.IsotopicB.refl _⟩
  rcases c' with _ | n
  · refine ⟨1, ?_⟩
    rw [show S.faceEnds true = [] from List.eq_nil_iff_forall_not_mem.2 fun e _ =>
      (hP.1.exists_endPoint_mem_circle e).choose.elim0]
    exact List.Forall₂.nil
  · refine hP.exists_numbered (β := []) (γ := []) (hS.admits_iff.1 (by simpa using admits_cutCups (n + 1) id))
      (hT.admits_iff.1 (?_ : TangleB.FramedHom.Admits f _ _)) fun i => by simp [endLabels]
    have h := hA.map (Fin.ofNat (n + 1))
    simpa [List.map_map, Function.comp_def] using h

/-- The little arcs close a tangle of a framed link to a member whose closed curves form the same
framed link, up to the numbering of the components. -/
theorem IsCutTangle.exists_isMember_equivalent {m : ℕ}
    {f : TangleB.FT.of (cutWord m) ⟶ TangleB.FT.of []} {L : Knot.FramedLink (ℝ × ℝ × ℝ) m}
    (h : IsCutTangle f L) :
    ∃ T : FramedTangleB 0 m, TangleB.FT.IsMember (cutCups m ≫ f) T ∧
      T.circleFramedLink.Equivalent L := by
  obtain ⟨-, -, a, b, c, d, S, T, P, hS, hT, hP, -, hL⟩ := h
  exact ⟨P, TangleB.FT.isClassOf_comp_of_isProduct hS hT hP, hL.equivalent⟩

/-- The cap is a tangle of the knot that closes it in any product of a cap and a cup. -/
theorem isCutTangle_cap_of_isProduct {U : FramedTangleB 0 1}
    (hU : (FramedTangleB.cap true).IsProduct (FramedTangleB.cup false) U) :
    IsCutTangle (m := 1) (TangleB.FramedHom.cap true) U.circleFramedLink := by
  refine ⟨⟨1, FramedTangleB.cap true, TangleB.FramedHom.isClassOf_mk _ _⟩,
    (TangleB.FramedHom.isClassOf_mk _ _).admits_iff.2
      ((TangleB.admits_cap_iff true).2 ⟨0, rfl, rfl⟩),
    1, 0, 1, 0, FramedTangleB.cup false, FramedTangleB.cap true, U, ?_,
    TangleB.FramedHom.isClassOf_mk _ _, hU, hU.1.forall₂_endPoint_mem_circle ?_,
    Knot.FramedLink.IsotopicB.refl _⟩
  · rw [cutCups_one]
    exact TangleB.FramedHom.isClassOf_mk _ _
  · have h : (FramedTangleB.cup false).topWord = cutWord 1 :=
      (TangleB.FramedHom.isClassOf_mk (FramedTangleB.cup false) _ :
        TangleB.FramedHom.IsClassOf (TangleB.FramedHom.cup false) _).1.2
    exact (congrArg List.length h).symm

/-- The unknot: the cap `↑↓ ⟶ ∅` is a tangle `T_L` of a planar circle with the blackboard
framing, the unknot with framing `0`. -/
theorem exists_isCutTangle_cap :
    ∃ L : Knot.FramedLink (ℝ × ℝ × ℝ) 1,
      IsCutTangle (m := 1) (TangleB.FramedHom.cap true) L ∧
        ∀ t, (L.toFun 0 t).2.1 = 0 ∧ L.framing 0 t = (0, -1, 0) := by
  obtain ⟨U, hU, hp⟩ := FramedTangleB.exists_isProduct_cap_cup_planar
  exact ⟨U.circleFramedLink, isCutTangle_cap_of_isProduct hU, fun t => hp _⟩

/-- The morphism of a tangle of a framed link is the value of its coloured class. -/
theorem cTangleMorphism_eq_cval {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {m : ℕ}
    {f : TangleB.FT.of (cutWord m) ⟶ TangleB.FT.of []} {L : Knot.FramedLink (ℝ × ℝ × ℝ) m}
    (h : IsCutTangle f L) (X : Fin m → C) :
    cTangleMorphism hθ h X =
      (cutObjIso m X).hom ≫ TangleB.FramedHom.cval hθ f (cutColours m X) [] :=
  congrArg ((cutObjIso m X).hom ≫ ·)
    ((TangleB.FramedHom.existsUnique_hasValue (vb := cutColours m X) (vt := []) hθ h.1
      (h.admits_cutColours X) (cutColours_map_snd m X) rfl).exists.choose_spec.eq_cval hθ h.1)

/-- The unknot represents the evaluation: its morphism at the colour `X` is
`X ⊗ X∨ ⟶ 𝟙`, `ev_X`. -/
theorem cTangleMorphism_cap {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
    [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ) {L : Knot.FramedLink (ℝ × ℝ × ℝ) 1}
    (h : IsCutTangle (m := 1) (TangleB.FramedHom.cap true) L) (X : Fin 1 → C) :
    cTangleMorphism hθ h X = (ρ_ (X 0 ⊗ (ᘁ(X 0) : C))).hom ≫ ε_ (ᘁ(X 0) : C) (X 0) := by
  refine (cTangleMorphism_eq_cval hθ h X).trans ?_
  refine (congrArg ((cutObjIso 1 X).hom ≫ ·)
    (TangleB.FramedHom.cval_cap hθ true (ᘁ(X 0) : C))).trans ?_
  show (((_ ▷ (ᘁ(X 0) : C)) ⊗ₘ 𝟙 (𝟙_ C)) ≫ (α_ _ _ _).hom) ≫ _ = _
  generalize X 0 = Y
  let : HasRightDual (ᘁY : C) := RightRigidCategory.rightDual _
  have key : (rightDualIso (X := (ᘁY : C)) (Y₁ := Y) inferInstance
      (RightRigidCategory.rightDual (ᘁY : C)).exact).hom ▷ (ᘁY : C) ≫
        ε_ (ᘁY : C) ((ᘁY : C)ᘁ : C) = ε_ (ᘁY : C) Y := by
    have := @rightAdjointMate_comp_evaluation C _ _ (ᘁY : C) (ᘁY : C)
      (RightRigidCategory.rightDual _) ⟨Y⟩ (𝟙 _)
    simpa [rightDualIso] using this
  rw [← key]
  let A : C := ((ᘁY : C)ᘁ : C)
  change ((_ ▷ (ᘁY : C) ⊗ₘ 𝟙 (𝟙_ C)) ≫ (α_ A (ᘁY : C) (𝟙_ C)).hom) ≫
    A ◁ (ρ_ (ᘁY : C)).hom ≫ ε_ (ᘁY : C) A = _
  rw [Category.assoc, tensorHom_id]
  monoidal

end Lyubashenko
