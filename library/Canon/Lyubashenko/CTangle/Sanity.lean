import Canon.Lyubashenko.CTangle
import Canon.Lemmas.Tangle.Coloured.ValueCup
import Canon.Lemmas.Tangle.Coloured.ValueSlab
import Canon.Lemmas.Tangle.Coloured.ValueBasic
import Canon.Lemmas.Tangle.CapCupPlanar
import Canon.Lemmas.Lyubashenko.CTangleCap
import Canon.Lemmas.Lyubashenko.CutNumbering
import Canon.Tangle.FramedIsotopy.Sanity
import Canon.Tangle.Category.Sanity
import Canon.Lemmas.Tangle.FramedLinking
import Canon.Lemmas.Analysis.GaussLinking.VerticalTranslate
import Canon.Lemmas.Tangle.TwistedCapClosure
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PointedClasses
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.Lemmas.DrinfeldCenter.PointedCenter

/-!
# Tests for the coloured tangle of a framed link

The cap is a tangle of a round planar circle with the blackboard framing, and it represents the
evaluation `X ⊗ X∨ ⟶ 𝟙`; the same cap with a full twist of the ribbon is a tangle of a knot and represents
the twist followed by the evaluation, which is another morphism; the framed link is determined by
the tangle, and a circle with framing other than `0` is not cut to a cap.  The cuts stand in the order
of the components.
-/

namespace Lyubashenko.CTangleSanity

open CategoryTheory MonoidalCategory Autonomous Set Filter GaussLinking
open scoped Topology

universe v u

/-- The little arc under one cut is the cup `∅ ⟶ ↑↓`. -/
theorem cutCups_one :
    cutCups 1 = (TangleB.FramedHom.cup false :
      TangleB.FT.of [] ⟶ TangleB.FT.of (cutWord 1)) :=
  Lyubashenko.cutCups_one

/-- The unknot: the cap `↑↓ ⟶ ∅` is a tangle `T_L` of a planar circle with the blackboard
framing, the unknot with framing `0`. -/
theorem exists_isCutTangle_cap :
    ∃ L : Knot.FramedLink (ℝ × ℝ × ℝ) 1,
      IsCutTangle (m := 1) (TangleB.FramedHom.cap true) L ∧
        ∀ t, (L.toFun 0 t).2.1 = 0 ∧ L.framing 0 t = (0, -1, 0) :=
  Lyubashenko.exists_isCutTangle_cap

/-- The empty link is cut to the empty tangle. -/
theorem exists_isCutTangle_empty :
    ∃ L : Knot.FramedLink (ℝ × ℝ × ℝ) 0, IsCutTangle (m := 0) (𝟙 _) L :=
  Lyubashenko.exists_isCutTangle (m := 0)
    ⟨_, FramedTangleB.strands [], TangleB.FramedHom.isClassOf_mk _ _⟩
    ((TangleB.FramedHom.admits_strands_iff _).2 ⟨rfl, rfl⟩) (W := FramedTangleB.strands [])
    ((congrArg (fun g => TangleB.FT.IsMember g (FramedTangleB.strands []))
      (Category.comp_id (cutCups 0))).mpr (TangleB.FramedHom.isClassOf_mk _ _))

/-- A tangle of a framed link is one of every isotopic link with the same numbers. -/
theorem isCutTangle_of_isotopicB {m : ℕ} {f : TangleB.FT.of (cutWord m) ⟶ TangleB.FT.of []}
    {L L' : Knot.FramedLink (ℝ × ℝ × ℝ) m} (h : IsCutTangle f L) (h' : L.IsotopicB L') :
    IsCutTangle f L' := by
  obtain ⟨h₁, h₂, a, b, c, d, S, T, P, hS, hT, hP, hn, hL⟩ := h
  exact ⟨h₁, h₂, a, b, c, d, S, T, P, hS, hT, hP, hn, hL.trans h'⟩

/-- A tangle is a tangle of one framed link only: two framed links that it is a tangle of are
the same up to isotopy and the numbering of the components. -/
theorem equivalent_of_isCutTangle {m : ℕ} {f : TangleB.FT.of (cutWord m) ⟶ TangleB.FT.of []}
    {L L' : Knot.FramedLink (ℝ × ℝ × ℝ) m} (h : IsCutTangle f L) (h' : IsCutTangle f L') :
    L.Equivalent L' := by
  obtain ⟨T, ⟨hT, eT⟩, hL⟩ := h.exists_isMember_equivalent
  obtain ⟨T', ⟨hT', eT'⟩, hL'⟩ := h'.exists_isMember_equivalent
  have hiso : T.FreeEndIsotopic T' :=
    (TangleB.CategorySanity.mk_eq_mk_iff hT hT').1 (eT.symm.trans eT')
  exact hL.symm.trans (hiso.equivalent_circleFramedLink.trans hL')

/-- A planar circle with the blackboard framing has self-linking number `0`. -/
theorem selfLinking_eq_zero_of_planar {a c : ℕ} (T : FramedTangleB a c) (j : Fin c)
    (h : ∀ t, (T.circle j t).2.1 = 0 ∧ T.circleFrame j t = (0, -1, 0)) :
    T.selfLinking j = 0 := by
  have hne : ∀ ε : ℝ, 0 < ε → ∀ s t, T.circle j s ≠ T.circle j t + ε • T.circleFrame j t := by
    intro ε hε s t e
    have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
    simp [(h s).1, (h t).1, (h t).2] at e2
    exact hε.ne' e2
  rw [T.selfLinking_eq_pushOffLinking j one_pos fun ε hε => hne ε hε.1]
  have h2 := contDiff_infty.1 (T.circle_contDiff j) 2
  have hk : ∀ t, T.circle j (t + 1) = T.circle j t := T.circle_periodic j
  have hν : (fun t => T.circle j t + (1 : ℝ) • T.circleFrame j t) =
      fun t => T.circle j t + (0, -1, 0) := by
    funext t
    rw [one_smul, (h t).2]
  unfold FramedTangleB.pushOffLinking
  rw [hν]
  suffices gaussLinking 1 (T.circle j) (fun t => T.circle j t + (0, -1, 0)) = 0 by simp [this]
  have hne' : ∀ s t, T.circle j s ≠ T.circle j t + (0, -1, 0) := fun s t e =>
    hne 1 one_pos s t (e.trans (by rw [one_smul, (h t).2]))
  rw [← FramedTangleB.gaussLinking_quarterTurn h2 (h2.add contDiff_const) hk
    (fun t => by rw [hk]) hne']
  let γ : ℝ → ℝ × ℝ × ℝ := fun t => FramedTangleB.quarterTurn (T.circle j t)
  have hγ : ContDiff ℝ 2 γ :=
    h2.fst.prodMk (h2.snd.snd.neg.prodMk h2.snd.fst)
  have hz : ∀ t, (γ t).2.2 = 0 := fun t => (h t).1
  have h0 := GaussLinking.gaussLinking_add_vertical_eq_zero (u := 1) (M := 0) one_pos hγ hγ
    (fun t => congrArg FramedTangleB.quarterTurn (hk t))
    (fun t => congrArg FramedTangleB.quarterTurn (hk t))
    (fun s t => by rw [hz, hz, sub_zero]) one_pos
  have e : (fun t => FramedTangleB.quarterTurn (T.circle j t + (0, -1, 0))) =
      fun t => γ t + (0, 0, -1) := by
    funext t
    simp [γ, FramedTangleB.quarterTurn, (h t).1]
  rw [e, ← GaussLinking.gaussLinking_add_const 1 _ _ (0, 0, 1)]
  have e' : (fun t => γ t + (0, 0, -1) + (0, 0, 1)) = γ := by
    funext t
    simp [add_assoc]
  rw [e', GaussLinking.gaussLinking_symm zero_le_one
    ((hγ.of_le (by norm_num)).add contDiff_const) (hγ.of_le (by norm_num))
    (fun s t e => by
      have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
      simp [hz] at e3)]
  exact h0

/-- A circle with framing `k` other than `0` is not cut to a cap: the framing counts. -/
theorem not_isCutTangle_cap_twistedRing {k : ℤ} (hk : k ≠ 0) :
    ¬ IsCutTangle (m := 1) (TangleB.FramedHom.cap true)
      (FramedTangleB.twistedRing k).circleFramedLink := by
  intro h
  obtain ⟨U, hU, hp⟩ := FramedTangleB.exists_isProduct_cap_cup_planar
  have hc := isCutTangle_cap_of_isProduct hU
  have e := FramedTangleB.selfLinking_eq_of_isotopicB
    (Knot.FramedLink.equivalent_iff_isotopic.1 (equivalent_of_isCutTangle h hc)) 0
  rw [FramedTangleB.selfLinking_twistedRing, selfLinking_eq_zero_of_planar U 0 hp] at e
  exact hk (by exact_mod_cast e)

open TangleB FurtherTheory in
/-- **The cuts stand in the order of the components**: a cap beside a cap with a full twist is cut
out of a framed link whose components have the framings `0` and `1`, and not out of the same link
with its two components exchanged. -/
theorem exists_isCutTangle_cap_twistedCap : ∃ P : FramedTangleB 0 2,
    IsCutTangle (m := 2) (FramedHom.stacking.tensor (FramedHom.cap true) FT.twistedCap)
        P.circleFramedLink ∧ P.selfLinking 0 = 0 ∧ P.selfLinking 1 = 1 ∧
      ¬ IsCutTangle (m := 2) (FramedHom.stacking.tensor (FramedHom.cap true) FT.twistedCap)
        (P.circleFramedLink.reindex (Equiv.swap 0 1)) := by
  have h₀ : turnedCap 0 = FramedHom.cap true := by
    have e : turnedStrands 0 = FramedHom.strands [false, true] :=
      (congrArg (fun f => FramedHom.stacking.tensor f (FramedHom.strands [true]))
        (FramedHom.stacking.real_id _)).trans (FramedHom.stacking.tensor_strands _ _)
    exact (congrArg (fun f => FramedHom.stacking.comp f (FramedHom.cap true)) e).trans
      (FramedHom.stacking.strands_comp _)
  have h₁ : turnedCap 1 = FT.twistedCap := by
    rw [turnedCap, turnedStrands, zpow_one]
    rfl
  obtain ⟨P, h, e₀, e₁, hn⟩ := exists_isCutTangle_turnedCaps 0 1
  rw [turnedCaps, h₀, h₁] at h hn
  exact ⟨P, h, by exact_mod_cast e₀, by exact_mod_cast e₁, hn zero_ne_one⟩

/-- A tangle of a framed link with `m` components admits a colour for each component, at both
ends of its cut. -/
theorem admits_cutColours {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
    {m : ℕ} {f : TangleB.FT.of (cutWord m) ⟶ TangleB.FT.of []}
    {L : Knot.FramedLink (ℝ × ℝ × ℝ) m} (h : IsCutTangle f L) (X : Fin m → C) :
    TangleB.FramedHom.Admits f ((cutColours m X).map Prod.fst) ([] : List C) :=
  h.admits_cutColours X

/-- The unknot represents the evaluation: its morphism at the colour `X` is
`X ⊗ X∨ ⟶ 𝟙`, `ev_X`. -/
theorem cTangleMorphism_cap {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
    [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ) {L : Knot.FramedLink (ℝ × ℝ × ℝ) 1}
    (h : IsCutTangle (m := 1) (TangleB.FramedHom.cap true) L) (X : Fin 1 → C) :
    cTangleMorphism hθ h X = (ρ_ (X 0 ⊗ (ᘁ(X 0) : C))).hom ≫ ε_ (ᘁ(X 0) : C) (X 0) :=
  Lyubashenko.cTangleMorphism_cap hθ h X

open TangleB TangleB.RibbonCat in
/-- A cap whose first strand makes a full twist represents the twist followed by the evaluation:
a full twist of the ribbon is valued by the ribbon structure. -/
theorem cTangleMorphism_twist_cap {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {L : Knot.FramedLink (ℝ × ℝ × ℝ) 1}
    (h : IsCutTangle (m := 1) (FramedHom.stacking.comp (FramedHom.stacking.tensor
      (FramedHom.stacking.real
        ((twistPt false).hom : RibbonCat.ofList [false] ⟶ RibbonCat.ofList [false]) :
          FramedHom [false] [false]) (FramedHom.strands [true])) (FramedHom.cap true)) L)
    (X : Fin 1 → C) :
    cTangleMorphism hθ h X =
      (ρ_ (X 0 ⊗ (ᘁ(X 0) : C))).hom ≫ θ.hom.app (X 0) ▷ (ᘁ(X 0) : C) ≫
        ε_ (ᘁ(X 0) : C) (X 0) := by
  have hn : Nonempty C := ⟨𝟙_ C⟩
  have hc := h.1
  let Y : C := (ᘁ(X 0) : C)
  have hA : (FramedHom.stacking.tensor (FramedHom.stacking.real
      ((twistPt false).hom : RibbonCat.ofList [false] ⟶ RibbonCat.ofList [false]) :
        FramedHom [false] [false]) (FramedHom.strands [true])).Admits [Y, Y] [Y, Y] :=
    (FramedHom.stacking.admits_tensor_iff _ _).2 ⟨[Y], [Y], [Y], [Y], rfl, rfl,
      (FramedHom.admits_real_twistPt false).2 ⟨rfl, rfl⟩,
      FramedHom.admits_strands_map [(Y, true)]⟩
  have hg : (FramedHom.cap true).Admits [Y, Y] ([] : List C) :=
    (FramedHom.isClassOf_mk _ _).admits_iff.2 ((TangleB.admits_cap_iff true).2 ⟨Y, rfl, rfl⟩)
  have e1 : FramedHom.cval hθ _ (cutColours 1 X) [] =
      FramedHom.cval hθ _ ([(Y, false)] ++ [(Y, true)]) ([(Y, false)] ++ [(Y, true)]) ≫
        FramedHom.cval hθ _ [(Y, false), (Y, true)] [] :=
    FramedHom.cval_comp hθ hc hA hg rfl rfl rfl
  have hct := (FramedHom.stacking.noCircles_comp hc).1
  refine (Lyubashenko.cTangleMorphism_eq_cval hθ h X).trans ?_
  have e2 := FramedHom.cval_tensor_strands hθ [(Y, true)] hct
    (vb := [(Y, false)]) (vt := [(Y, false)])
    ((FramedHom.admits_real_twistPt false).2 ⟨rfl, rfl⟩) rfl rfl
  rw [FramedHom.cval_real_twistPt hθ Y false] at e2
  refine ((congrArg ((cutObjIso 1 X).hom ≫ ·) e1).trans (congrArg ((cutObjIso 1 X).hom ≫ ·)
    (congrArg₂ (· ≫ ·) e2 (FramedHom.cval_cap hθ true Y)))).trans ?_
  let : HasRightDual (ᘁ(X 0) : C) := RightRigidCategory.rightDual _
  let A : C := ((ᘁ(X 0) : C)ᘁ : C)
  let r : X 0 ⟶ A := (rightDualIso (X := (ᘁ(X 0) : C)) (Y₁ := X 0) inferInstance
      (RightRigidCategory.rightDual (ᘁ(X 0) : C)).exact).hom
  have key : r ▷ (ᘁ(X 0) : C) ≫ ε_ (ᘁ(X 0) : C) A = ε_ (ᘁ(X 0) : C) (X 0) := by
    have := @rightAdjointMate_comp_evaluation C _ _ (ᘁ(X 0) : C) (ᘁ(X 0) : C)
      (RightRigidCategory.rightDual _) ⟨X 0⟩ (𝟙 _)
    simpa [r, A, rightDualIso] using this
  have nat : θ.hom.app (A ⊗ 𝟙_ C) = (ρ_ A).hom ≫ θ.hom.app A ≫ (ρ_ A).inv := by
    have := θ.hom.naturality (ρ_ A).hom
    simp only [Functor.id_obj, Functor.id_map] at this
    rw [← Category.assoc, this]
    simp
  change ((r ▷ (ᘁ(X 0) : C) ⊗ₘ 𝟙 (𝟙_ C)) ≫ (α_ A (ᘁ(X 0) : C) (𝟙_ C)).hom) ≫
    ((A ◁ (λ_ ((ᘁ(X 0) : C) ⊗ 𝟙_ C)).inv ≫ (α_ A (𝟙_ C) ((ᘁ(X 0) : C) ⊗ 𝟙_ C)).inv) ≫
      θ.hom.app (A ⊗ 𝟙_ C) ▷ ((ᘁ(X 0) : C) ⊗ 𝟙_ C) ≫
        (α_ A (𝟙_ C) ((ᘁ(X 0) : C) ⊗ 𝟙_ C)).hom ≫ A ◁ (λ_ ((ᘁ(X 0) : C) ⊗ 𝟙_ C)).hom) ≫
      A ◁ (ρ_ (ᘁ(X 0) : C)).hom ≫ ε_ (ᘁ(X 0) : C) A = _
  rw [nat]
  have slide : θ.hom.app (X 0) ≫ r = r ≫ θ.hom.app A := (θ.hom.naturality r).symm
  rw [← key, ← comp_whiskerRight_assoc, slide, comp_whiskerRight, tensorHom_id]
  simp only [comp_whiskerRight, Category.assoc]
  monoidal


open TangleB TangleB.RibbonCat in
/-- The unknot with framing `0` exists as a cut tangle, and its morphism is the evaluation. -/
theorem exists_cTangleMorphism_cap {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) :
    ∃ (L : Knot.FramedLink (ℝ × ℝ × ℝ) 1) (h : IsCutTangle (m := 1) (FramedHom.cap true) L),
      (∀ t, (L.toFun 0 t).2.1 = 0 ∧ L.framing 0 t = (0, -1, 0)) ∧
      ∀ X : Fin 1 → C,
        cTangleMorphism hθ h X = (ρ_ (X 0 ⊗ (ᘁ(X 0) : C))).hom ≫ ε_ (ᘁ(X 0) : C) (X 0) := by
  obtain ⟨L, h, hp⟩ := exists_isCutTangle_cap
  exact ⟨L, h, hp, cTangleMorphism_cap hθ h⟩

open TangleB TangleB.RibbonCat in
/-- The cap whose first strand makes a full twist is a tangle of a knot, and the morphism of this
knot is the twist followed by the evaluation. -/
theorem exists_cTangleMorphism_twist_cap {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) :
    ∃ (L : Knot.FramedLink (ℝ × ℝ × ℝ) 1)
      (h : IsCutTangle (m := 1) (FramedHom.stacking.comp (FramedHom.stacking.tensor
        (FramedHom.stacking.real
          ((twistPt false).hom : RibbonCat.ofList [false] ⟶ RibbonCat.ofList [false]) :
            FramedHom [false] [false]) (FramedHom.strands [true])) (FramedHom.cap true)) L),
      ∀ X : Fin 1 → C, cTangleMorphism hθ h X =
        (ρ_ (X 0 ⊗ (ᘁ(X 0) : C))).hom ≫ θ.hom.app (X 0) ▷ (ᘁ(X 0) : C) ≫
          ε_ (ᘁ(X 0) : C) (X 0) := by
  obtain ⟨hc, hA, U, hU⟩ := TangleB.FT.exists_twistedCap
  obtain ⟨L, hL⟩ := Lyubashenko.exists_isCutTangle (m := 1) hc (hA 0) (W := U)
    (by rw [cutCups_one]; exact hU)
  exact ⟨L, hL, cTangleMorphism_twist_cap hθ _⟩

open TangleB TangleB.RibbonCat in
/-- Two caps side by side are a tangle of a link with two components, and the morphism of this
link at the colours `(X₁, X₂)` is the evaluation of `X₁` beside that of `X₂`: the first cut has
the first colour. -/
theorem exists_cTangleMorphism_cap_cap {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) :
    ∃ (L : Knot.FramedLink (ℝ × ℝ × ℝ) 2)
      (h : IsCutTangle (m := 2)
        (FramedHom.stacking.tensor (FramedHom.cap true) (FramedHom.cap true)) L),
      ∀ X : Fin 2 → C, cTangleMorphism hθ h X =
        ((ε_ (ᘁ(X 0) : C) (X 0)) ⊗ₘ
          ((ρ_ (X 1 ⊗ (ᘁ(X 1) : C))).hom ≫ ε_ (ᘁ(X 1) : C) (X 1))) ≫ (ρ_ (𝟙_ C)).hom := by
  have hn : Nonempty C := ⟨𝟙_ C⟩
  obtain ⟨L₁, h₁, -⟩ := Lyubashenko.exists_isCutTangle_cap
  obtain ⟨U, hU, -⟩ := h₁.exists_isMember_equivalent
  have hcap : (FramedHom.cap true).IsClassOf (FramedTangleB.cap true) :=
    FramedHom.isClassOf_mk _ _
  have tens : ∀ {u v w z : List Bool} {a b c d : ℕ} {f : FramedHom u v} {g : FramedHom w z}
      {S : FramedTangleB a b} {T : FramedTangleB c d}, f.IsClassOf S → g.IsClassOf T →
      ∃ P : FramedTangleB (a + c) (b + d), (FramedHom.stacking.tensor f g).IsClassOf P := by
    intro u v w z a b c d f g S T hS hT
    obtain ⟨S', iS, -, hS1, -⟩ := S.exists_isotopic_height_eq_one
    obtain ⟨T', iT, -, hT1, -⟩ := T.exists_isotopic_height_eq_one
    exact ⟨_, FramedHom.stacking.isClassOf_tensor (hS.of_freeEndIsotopic iS.freeEndIsotopic)
      (hT.of_freeEndIsotopic iT.freeEndIsotopic)
      (FramedTangleB.isTensor_tensor S' T' (hS1.trans hT1.symm))⟩
  obtain ⟨P, hP⟩ := tens hcap hcap
  obtain ⟨W, hW⟩ := tens hU hU
  have hA : ∀ {S : Type} (x : S), (FramedHom.cap true).Admits [x, x] ([] : List S) := fun x =>
    hcap.admits_iff.2 ((TangleB.admits_cap_iff true).2 ⟨x, rfl, rfl⟩)
  obtain ⟨L, hL⟩ : ∃ L, IsCutTangle (m := 2)
      (FramedHom.stacking.tensor (FramedHom.cap true) (FramedHom.cap true)) L := by
    refine Lyubashenko.exists_isCutTangle (m := 2) ⟨_, P, hP⟩
      ((FramedHom.stacking.admits_tensor_iff _ _).2
        ⟨[0, 0], [1, 1], [], [], rfl, rfl, hA 0, hA 1⟩) (W := W) ?_
    let c : TangleB.FT.of [] ⟶ TangleB.FT.of [false, true] := FramedHom.cup false
    let d : TangleB.FT.of [false, true] ⟶ TangleB.FT.of [] := FramedHom.cap true
    have e : cutCups 2 ≫ (FramedHom.stacking.tensor (FramedHom.cap true) (FramedHom.cap true) :
        TangleB.FT.of (cutWord 2) ⟶ TangleB.FT.of []) =
        (c ≫ d) ⊗ₘ (cutCups 1 ≫ d) := by
      show ((λ_ (TangleB.FT.of [])).inv ≫ (c ⊗ₘ cutCups 1)) ≫ (d ⊗ₘ d) = _
      refine (Category.assoc _ _ _).trans ?_
      refine (Category.id_comp _).trans ?_
      exact tensorHom_comp_tensorHom _ _ _ _
    rw [e, cutCups_one]
    rw [cutCups_one] at hW
    exact hW
  refine ⟨_, hL, fun X => ?_⟩
  refine (Lyubashenko.cTangleMorphism_eq_cval hθ hL X).trans ?_
  have e2 := congrArg ((cutObjIso 2 X).hom ≫ ·)
    (FramedHom.cval_tensor hθ hL.1 (vb := [((ᘁ(X 0) : C), false), ((ᘁ(X 0) : C), true)])
      (vt := []) (vb' := [((ᘁ(X 1) : C), false), ((ᘁ(X 1) : C), true)]) (vt' := [])
      ((hA ()).map fun _ => (ᘁ(X 0) : C)) ((hA ()).map fun _ => (ᘁ(X 1) : C)) rfl rfl rfl rfl)
  refine e2.trans ?_
  erw [FramedHom.cval_cap hθ true (ᘁ(X 0) : C), FramedHom.cval_cap hθ true (ᘁ(X 1) : C)]
  let : ∀ Y : C, HasRightDual (ᘁY : C) := fun Y => RightRigidCategory.rightDual _
  have key : ∀ Y : C, (rightDualIso (X := (ᘁY : C)) (Y₁ := Y) inferInstance
      (RightRigidCategory.rightDual (ᘁY : C)).exact).hom ▷ (ᘁY : C) ≫
        ε_ (ᘁY : C) ((ᘁY : C)ᘁ : C) = ε_ (ᘁY : C) Y := by
    intro Y
    have := @rightAdjointMate_comp_evaluation C _ _ (ᘁY : C) (ᘁY : C)
      (RightRigidCategory.rightDual _) ⟨Y⟩ (𝟙 _)
    simpa [rightDualIso] using this
  rw [← key (X 0), ← key (X 1)]
  let A : C := ((ᘁ(X 0) : C)ᘁ : C)
  let B : C := ((ᘁ(X 1) : C)ᘁ : C)
  let r₀ : X 0 ⟶ A := (rightDualIso (X := (ᘁ(X 0) : C)) (Y₁ := X 0) inferInstance
      (RightRigidCategory.rightDual (ᘁ(X 0) : C)).exact).hom
  let r₁ : X 1 ⟶ B := (rightDualIso (X := (ᘁ(X 1) : C)) (Y₁ := X 1) inferInstance
      (RightRigidCategory.rightDual (ᘁ(X 1) : C)).exact).hom
  change ((r₀ ▷ (ᘁ(X 0) : C) ⊗ₘ ((r₁ ▷ (ᘁ(X 1) : C) ⊗ₘ 𝟙 (𝟙_ C)) ≫
      (α_ B (ᘁ(X 1) : C) (𝟙_ C)).hom)) ≫ (α_ A (ᘁ(X 0) : C) _).hom) ≫
    (A ◁ ((ᘁ(X 0) : C) ◁ (λ_ (B ⊗ (ᘁ(X 1) : C) ⊗ 𝟙_ C)).inv ≫
      (α_ (ᘁ(X 0) : C) (𝟙_ C) (B ⊗ (ᘁ(X 1) : C) ⊗ 𝟙_ C)).inv) ≫
        (α_ A ((ᘁ(X 0) : C) ⊗ 𝟙_ C) (B ⊗ (ᘁ(X 1) : C) ⊗ 𝟙_ C)).inv) ≫
    ((A ◁ (ρ_ (ᘁ(X 0) : C)).hom ≫ ε_ (ᘁ(X 0) : C) A) ⊗ₘ
      (B ◁ (ρ_ (ᘁ(X 1) : C)).hom ≫ ε_ (ᘁ(X 1) : C) B)) ≫ (λ_ (𝟙_ C)).hom =
    ((r₀ ▷ (ᘁ(X 0) : C) ≫ ε_ (ᘁ(X 0) : C) A) ⊗ₘ
      ((ρ_ (X 1 ⊗ (ᘁ(X 1) : C))).hom ≫ r₁ ▷ (ᘁ(X 1) : C) ≫ ε_ (ᘁ(X 1) : C) B)) ≫
      (ρ_ (𝟙_ C)).hom
  rw [tensorHom_id]
  monoidal

attribute [local instance] TensorCat.Pointed.rigidCategory

open TangleB TangleB.RibbonCat TensorCat TensorCat.Pointed in
/-- The morphism sees the framing: in the pointed category of `ℤ/3` over `ℤ/7` with the twist
that takes the value `2` at `1`, there is a knot cut to a twisted cap whose morphism at the
object of degree `1` is not the evaluation. -/
theorem exists_cTangleMorphism_ne_evaluation :
    ∃ (hθ : IsRibbon twistThree) (L : Knot.FramedLink (ℝ × ℝ × ℝ) 1) (f : TangleB.FT.of (cutWord 1) ⟶ TangleB.FT.of [])
      (h : IsCutTangle f L) (X : Fin 1 → Pointed bicharThree),
      cTangleMorphism hθ h X ≠
        (ρ_ (X 0 ⊗ (ᘁ(X 0) : Pointed bicharThree))).hom ≫
          ε_ (ᘁ(X 0) : Pointed bicharThree) (X 0) := by
  have hθ : IsRibbon twistThree := by
    refine (isRibbon_autOfUnits_iff _).2 ⟨(isTwist_autOfUnits_iff _).2 ?_, ?_⟩ <;>
    decide
  obtain ⟨L, h, hv⟩ := exists_cTangleMorphism_twist_cap hθ
  refine ⟨hθ, L, _, h, fun _ => ⟨1⟩, fun e => ?_⟩
  have e' := congrArg Pointed.scalar ((hv _).symm.trans e)
  simp at e'
  revert e'
  decide

end Lyubashenko.CTangleSanity
