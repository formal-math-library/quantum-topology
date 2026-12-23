/-
The tree value of a pair of pants read from the outer circle.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorCentre
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandTreeTurn
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidConfiguration
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainRebase
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.GluedAlgebra
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeTurn
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistBandSteps

/-!
# The tree value of pants read from the outer circle

The tree value of a pair of pants read from the arc to the left circle gives the value read from
the outer circle: the colour of this circle is turned around to the front.

## Main results

* `IsPantsRim.head?_eq_of_leaf`: the leaf of the outer disc is the first side of its circle.
* `IsPantsRim.exists_turnedValue`: **the value read from the outer circle.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours base_eq_of_leftDualColours_ne_none)

section Legs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L R U L' R' U' : C}
  (a : U ⟶ U') (b : L ⟶ L') (c : R ⟶ R')

/-- The legs after the split behind the first factor. -/
theorem pantsLegs_eq_split : pantsLegs a b c =
    (U ◁ (λ_ ((L ⊗ 𝟙_ C) ⊗ ((R ⊗ 𝟙_ C) ⊗ 𝟙_ C))).inv ≫ (α_ U _ _).inv) ≫
      (((ρ_ U).hom ≫ a) ⊗ₘ
        (((ρ_ L).hom ≫ b) ⊗ₘ ((ρ_ (R ⊗ 𝟙_ C)).hom ≫ (ρ_ R).hom ≫ c))) := by
  simp only [pantsLegs, MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp]
  monoidal

/-- Three legs bracketed to the left, after the split before the last factor. -/
theorem straightLegs_eq_split :
    (((ρ_ L).hom ≫ b) ⊗ₘ (((ρ_ R).hom ≫ c) ⊗ₘ ((ρ_ U).hom ≫ a))) ≫ (α_ L' R' U').inv =
      ((L ⊗ 𝟙_ C) ◁ ((R ⊗ 𝟙_ C) ◁ (λ_ (U ⊗ 𝟙_ C)).inv ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv) ≫
        ((((ρ_ L).hom ≫ b) ⊗ₘ ((ρ_ (R ⊗ 𝟙_ C)).hom ≫ (ρ_ R).hom ≫ c)) ⊗ₘ
          ((ρ_ U).hom ≫ a)) := by
  simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp]
  monoidal

end Legs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Rm κ : Type t} [Finite Rm]
  {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm} {A₁ A₂ CL CR CU : List Rm} {cL cR cU : κ}
  (hP : IsPantsRim S pair b₀ A₁ A₂ CL CR CU cL cR cU)

include hP

omit [Finite Rm] in
/-- The leaf of the outer disc is the first side of its circle. -/
theorem IsPantsRim.head?_eq_of_leaf {b₁ : Rm} {T : TreeShape} {σ p : Rm → Rm} {d : Rm → κ}
    (hS : IsTreePathShape { S with sign := rimSign pair [A₁, A₂] } pair
      (rimSides S [A₁, A₂] [cL, cR, cU]) b₁ T σ p d) {b : Rm} (hb : b ∈ T.leaves σ b₁)
    (hd : d b = cU) : CU.head? = some b := by
  classical
  obtain ⟨h₀, rest, hside, -, n, hn, hmin⟩ := hS.leaf b hb
  obtain ⟨-, -, -, hne⟩ := hP.ne_nil
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hkx := hP.subdivided.isKeptSide_head (x := x) (t := t) (by simp)
  obtain ⟨n', hn', hmin'⟩ := hP.subdivided.exists_path (x := x) (t := t) (by simp)
  have hh : h₀ = (x :: t).getLast (List.cons_ne_nil _ _) := by
    have e := congrArg List.head? ((hP.side.2.2).symm.trans (hd ▸ hside))
    rw [List.head?_cons, List.head?_reverse,
      List.getLast?_eq_some_getLast (List.cons_ne_nil x t), Option.some.injEq] at e
    exact e.symm
  have hkb : IsKeptSide S pair (rimSides S [A₁, A₂] [cL, cR, cU]) b := by
    have hw := (T.word_perm (s := σ) (fl := p) 0 b₁ hS.paired).mem_iff.2
      (List.mem_append_left _ hb)
    rw [← hS.word] at hw
    exact of_decide_eq_true (List.mem_filter.1 hw).2
  rw [hh] at hn hmin
  rcases lt_trichotomy n n' with h | rfl | h
  · exact absurd (hn ▸ hkb) (hmin' n h)
  · rw [List.head?_cons, ← hn, hn']
  · refine absurd (show IsKeptSide S pair _ ((⇑S.next)^[n'] _) from ?_) (hmin n' h)
    rw [hn']
    exact hkx

variable {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C] [Fintype κ]

omit [IsSpherical C] in
/-- **The value read from the outer circle**, whose path has an inner point. -/
theorem IsPantsRim.exists_turnedValue
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) (w : k)
    {Φ : (∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) →
      (∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k) → k}
    {b₁ : Rm} (hb₁ : CU.head? = some b₁) (hlen : 2 ≤ CU.length) :
    let z : κ → Center C := fun i => treeColour (leftDualColours (fun i => some (S.colour i)) i)
    let B := (z cL ⊗ 𝟙_ (Center C)) ⊗ ((z cR ⊗ 𝟙_ (Center C)) ⊗ (z cU ⊗ 𝟙_ (Center C)))
    let B' := z cU ⊗ ((z cL ⊗ 𝟙_ (Center C)) ⊗ ((z cR ⊗ 𝟙_ (Center C)) ⊗ 𝟙_ (Center C)))
    ∀ f : 𝟙_ C ⟶ B.1,
      IsBandTreeValue k r w S pair b₀ (rimSign pair [A₁, A₂]) (rimSides S [A₁, A₂] [cL, cR, cU])
        (.spike (.leaf .nil) (.spike (.leaf .nil) (.leaf .nil))) Φ B f →
      ∃ f' : 𝟙_ C ⟶ B'.1,
        IsBandTreeValue k r w S pair b₁ (rimSign pair [A₁, A₂])
          (rimSides S [A₁, A₂] [cL, cR, cU])
          (.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))) Φ B' f' ∧
        ∀ {Y L R : Center C} (a : z cU ⟶ Y) (b : z cL ⟶ L) (c : z cR ⟶ R),
          f' ≫ (pantsLegs a b c).f = turnEquiv (L ⊗ R).1 Y.1 (f ≫
            ((((ρ_ _).hom ≫ b) ⊗ₘ (((ρ_ _).hom ≫ c) ⊗ₘ ((ρ_ _).hom ≫ a))) ≫
              (α_ L R Y).inv).f) := by
  classical
  intro z B B' f hf
  obtain ⟨D, V, E, F, _, M, o, base, Y₀, Γ, j, disc, h, p, hp, x, hx, D₁, V₁, E₁, F₁, _, M₁, o₁,
    base₁, Z₁, ι, L₁, f₀, hT, e, P, rfl⟩ := hf
  obtain ⟨σ, q, d, hS, hd, -⟩ := hP.exists_treePathShape
  obtain ⟨g₀, hT', hword, hcol, -⟩ := hS.isTreeSphere_of_chain (h.reorient hp) P
  have hnone : ∀ {g}, Z₁ g = none → Y₀ (M.face (ι (base₁ g))) = none := fun {g} hg =>
    Option.map_eq_none_iff.1 ((P.colour_eq k base.2 g).trans hg)
  obtain rfl : g₀ = f₀ := by
    rw [← hT'.face_base g₀, ← hT'.face_base f₀, P.face_eq_iff k]
    exact h.eq_of_none _ _ (hnone hT'.ordinary) (hnone hT.ordinary)
  set s := ⇑(M₁.rot⁻¹ * M₁.flip)
  set i₀ := base₁ g₀
  -- the leaves
  simp only [TreeShape.leaves, TreeShape.last, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.cons.injEq, and_true] at hd
  obtain ⟨hdL, hdR, hdU⟩ := hd
  have hb6 : σ^[6] b₀ = b₁ := by
    have := hP.head?_eq_of_leaf hS (b := σ^[6] b₀) (by simp [TreeShape.leaves, TreeShape.last]) hdU
    rw [hb₁] at this
    exact (Option.some_injective _ this).symm
  let zz : D₁ → Center C := fun i => treeColour (Z₁ (M₁.face (M₁.flip i)))
  have hz : ∀ m c, m < 7 → σ^[m] b₀ ∈
      (TreeShape.spike (.leaf .nil) (.spike (.leaf .nil) (.leaf .nil))).leaves σ b₀ →
      d (σ^[m] b₀) = c → zz (s^[m] i₀) = z c := by
    rintro m c hm hmem rfl
    exact congrArg treeColour (hcol m hm hmem)
  have hz₁ : zz (s i₀) = z cL := hz 1 cL (by omega) (by simp [TreeShape.leaves]) hdL
  have hz₄ : zz (s^[4] i₀) = z cR :=
    hz 4 cR (by omega) (by simp [TreeShape.leaves, TreeShape.last]) hdR
  have hz₆ : zz (s^[6] i₀) = z cU :=
    hz 6 cU (by omega) (by simp [TreeShape.leaves, TreeShape.last]) hdU
  have hι : ι (s^[6] i₀) = j b₁ := hb6 ▸ hword 6 (by simp [TreeShape.len])
  -- the other first side
  have hside : ∀ b ∈ CU, pair b = b := fun b hb => hP.pair_circle b (by simp [hb])
  obtain ⟨a₁, t, hCU⟩ : ∃ a t, CU = b₁ :: a :: t := by
    rcases CU with _ | ⟨y, _ | ⟨a, t⟩⟩
    · simp at hb₁
    · simp at hlen
    · exact ⟨a, t, by rw [List.head?_cons, Option.some.injEq] at hb₁; rw [hb₁]⟩
  have hnext : S.next a₁ = b₁ :=
    hP.subdivided.next_eq (A := CU) (u := []) (v := t) (by simp) (by rw [hCU]; rfl)
  have hv : M.vert (j b₁) ≠ M.vert (M.flip (j b₁)) := by
    have hmem : M.flip (j b₁) ∈ walk M (base.1 (disc cU)) := by
      rw [← h.band.side_eq, hP.side.2.2]
      exact List.mem_map.2 ⟨b₁, by simp [hCU], rfl⟩
    have hr : M.rot (j a₁) = M.flip (j b₁) := hnext ▸ h.rot_rim a₁
    have hr' : M.rot (M.flip (j b₁)) = j a₁ := by
      -- the two sides of the inner point follow each other around the disc
      have hs := h.band.side_eq cU
      rw [hP.side.2.2, hCU, List.reverse_cons, List.reverse_cons, List.append_assoc,
        List.map_append] at hs
      simp only [List.map_cons, List.map_nil, List.singleton_append] at hs
      have e₁ := List.getElem_of_eq hs.symm (i := t.reverse.length) (by rw [← hs]; simp)
      have e₂ := List.getElem_of_eq hs.symm (i := t.reverse.length + 1) (by rw [← hs]; simp)
      simp only [walk, List.getElem_iterate, List.map_reverse, List.length_reverse,
        Function.iterate_succ_apply'] at e₁ e₂
      simp only [List.getElem_append_right, List.length_map, List.length_reverse, le_refl,
        Nat.sub_self, List.getElem_cons_zero, Nat.le_add_right, Nat.add_sub_cancel_left,
        List.getElem_cons_succ] at e₁ e₂
      rw [e₁, Equiv.Perm.mul_apply, M.flip_flip] at e₂
      exact ((Equiv.Perm.eq_inv_iff_eq.1 e₂.symm))
    intro hve
    have := mem_of_sameCycle (π := M.rot) (S := ({M.flip (j b₁), j a₁} : Set D))
      (by rintro z (rfl | rfl) <;> simp [hr, hr']) ((M.vert_eq_iff _ _).1 hve.symm) (by simp)
    rcases this with e | e
    · exact M.flip_ne _ e.symm
    · have : b₁ = a₁ := h.band.cutRim.injective e
      have hn := hP.subdivided.nodup_seg (A := CU) (by simp)
      rw [hCU, this] at hn
      simp at hn
  let base₂ : {b : F → D // ∀ f, M.face (b f) = f} :=
    ⟨fun g => if Y₀ g = none then j b₁ else base.1 g, fun g => by
      dsimp only
      split_ifs with hg
      exacts [h.eq_of_none _ _ (h.band.cutRim.face_rim b₁) hg, base.2 g]⟩
  have hbY : ∀ g, Y₀ g ≠ none → base.1 g = base₂.1 g := fun g hg => (if_neg hg).symm
  have h₂ : IsOneCellBand k S pair b₁ M o base₂ Y₀ Γ j disc :=
    ⟨h.band.rebase hbY, h.band.cutRim.isCutSphere_rebase h.sphere, h.eq_of_none, h.cover,
      h.flip_pair, h.flip_self, if_pos (h.band.cutRim.face_rim b₁), hv, h.root_cycle,
      h.component_eq, h.eulerChar⟩
  have hb : ∀ g, M.face (base.1 g) = M.face (base₂.1 g) := fun g =>
    (base.2 g).trans (base₂.2 g).symm
  have hbY' := base_eq_of_leftDualColours_ne_none (base := base) (base' := base₂) Y₀ hbY
  have hk : ∀ g, base₂.1 g ∈ Set.range ι := fun g => by
    by_cases hg : Y₀ g = none
    · exact ⟨_, hι.trans (if_pos hg).symm⟩
    · rw [← hbY g hg, P.mem_range_iff k]
      exact hS.base_ne (h.reorient hp) g
  obtain ⟨c₁, L₂, hc, hcY, P₂, hL⟩ := P.exists_rebase base₂.2 hb hbY' hk
  have hc₁ : c₁ g₀ = s^[6] i₀ := by
    refine VertexChain.injective k P (Eq.trans ?_ hι.symm)
    rw [← P₂.base_eq k base₂.2 g₀]
    refine if_pos ?_
    rw [(P.face_eq_iff k _ _).1 ((P₂.face_base' k base₂.2 g₀).trans (hT.face_base g₀).symm)]
    exact hnone hT.ordinary
  -- the turned tree sphere
  have hT₁ : IsTreeSphere M₁ base₁ Z₁ g₀ ((TreeShape.spike (.leaf .nil) (.spike (.leaf .nil)
      .nil)).append (.leaf .nil)) := hT
  have hT₂ : IsTreeSphere M₁ c₁ Z₁ g₀ ((TreeShape.leaf .nil).append (.spike (.leaf .nil)
      (.spike (.leaf .nil) .nil))) := hT₁.turn (P₂.face_base' k base₂.2) hc₁
  have h7 : s^[7] i₀ = i₀ := hT₁.last_last
  have hz₂ : zz (c₁ g₀) = z cU := hc₁ ▸ hz₆
  have hz₂' : zz (s (s (c₁ g₀))) = z cL := by
    rw [hc₁]
    exact (congrArg (fun i => zz (s i)) h7).trans hz₁
  have hz₅ : zz (s (s (s (s (s (c₁ g₀)))))) = z cR := by
    rw [hc₁]
    exact (congrArg (fun i => zz (s (s (s (s i))))) h7).trans hz₄
  have e' : treeBlock M₁ c₁ Z₁ g₀ (.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))) = B' := by
    show (TreeShape.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))).block s zz (c₁ g₀) = _
    simp only [TreeShape.block, TreeShape.last, hz₂, hz₂', hz₅]
    rfl
  set y := L₁ (extendedReorient k M o p base.1 (leftDualColours Y₀) x.1)
  refine ⟨evalTree k o₁ hT₂ (extendedRebase k o₁ hc hcY y) ≫ eqToHom (congrArg (·.1) e'),
    ⟨D, V, E, F, ‹_›, M, o, base₂, Y₀, Γ, j, disc, h₂, p, hp,
      ⟨_, extendedRebase_mem_fixedNets k hb hbY' x.2⟩,
      fun g θ => (h.band.bandNet_rebase r hbY h₂.band h.sphere h₂.sphere g θ w x.1).trans (hx g θ),
      D₁, V₁, E₁, F₁, ‹_›, M₁, o₁, c₁, Z₁, ι, L₂, g₀, hT₂, e', P₂, ?_⟩, ?_⟩
  · rw [hL, ← extendedReorient_extendedRebase hb hbY']
    rfl
  intro Y L R a b c
  have key := evalTree_turn k hT₁ hT₂ hc hcY hc₁ Nat.one_ne_zero
    ((congrArg s hc₁).trans h7) y
  -- the six colours are those of the three discs
  have gen : ∀ {L' R' U' U'' L'' R'' : Center C}, L' = z cL → R' = z cR → U' = z cU →
      U'' = z cU → L'' = z cL → R'' = z cR →
      ∀ (u : 𝟙_ C ⟶ ((L' ⊗ 𝟙_ (Center C)) ⊗ ((R' ⊗ 𝟙_ (Center C)) ⊗ (U' ⊗ 𝟙_ (Center C)))).1)
        (u' : 𝟙_ C ⟶ (U'' ⊗ ((L'' ⊗ 𝟙_ (Center C)) ⊗ ((R'' ⊗ 𝟙_ (Center C)) ⊗ 𝟙_ (Center C)))).1)
        (e₁ : ((L' ⊗ 𝟙_ (Center C)) ⊗ ((R' ⊗ 𝟙_ (Center C)) ⊗ (U' ⊗ 𝟙_ (Center C)))) = B)
        (e₂ : U'' ⊗ ((L'' ⊗ 𝟙_ (Center C)) ⊗ ((R'' ⊗ 𝟙_ (Center C)) ⊗ 𝟙_ (Center C))) = B')
        (h₁ : ((L' ⊗ 𝟙_ (Center C)) ⊗ ((R' ⊗ 𝟙_ (Center C)) ⊗ 𝟙_ (Center C))).1 ⊗
            (U' ⊗ 𝟙_ (Center C)).1 =
          ((L' ⊗ 𝟙_ (Center C)) ⊗ ((R' ⊗ 𝟙_ (Center C)) ⊗ 𝟙_ (Center C))).1 ⊗
            (U'' ⊗ 𝟙_ (Center C)).1)
        (h₂ : (U'' ⊗ 𝟙_ (Center C)).1 ⊗
            ((L'' ⊗ 𝟙_ (Center C)) ⊗ ((R'' ⊗ 𝟙_ (Center C)) ⊗ 𝟙_ (Center C))).1 =
          (U'' ⊗ 𝟙_ (Center C)).1 ⊗
            ((L' ⊗ 𝟙_ (Center C)) ⊗ ((R' ⊗ 𝟙_ (Center C)) ⊗ 𝟙_ (Center C))).1),
        u' ≫ (U'' ◁ (λ_ _).inv ≫ (α_ U'' _ _).inv).f ≫ eqToHom h₂ =
            turnEquiv _ _ (u ≫ ((L' ⊗ 𝟙_ (Center C)) ◁ ((R' ⊗ 𝟙_ (Center C)) ◁
              (λ_ (U' ⊗ 𝟙_ (Center C))).inv ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv).f ≫
              eqToHom h₁) →
          (u' ≫ eqToHom (congrArg (·.1) e₂)) ≫ (pantsLegs a b c).f =
            turnEquiv (L ⊗ R).1 Y.1 ((u ≫ eqToHom (congrArg (·.1) e₁)) ≫
              ((((ρ_ _).hom ≫ b) ⊗ₘ (((ρ_ _).hom ≫ c) ⊗ₘ ((ρ_ _).hom ≫ a))) ≫
                (α_ L R Y).inv).f) := by
    rintro _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl u u' e₁ e₂ h₁ h₂ hu
    simp only [eqToHom_refl, Category.comp_id] at hu ⊢
    have split : ∀ {W X X' : Center C} (m₀ : 𝟙_ C ⟶ W.1) (m : W ⟶ X) (n : X ⟶ X'),
        m₀ ≫ (m ≫ n).f = (m₀ ≫ m.f) ≫ n.f := fun m₀ m n => (Category.assoc _ _ _).symm
    rw [pantsLegs_eq_split, straightLegs_eq_split]
    refine (split u' _ _).trans (Eq.trans ?_ (congrArg _ (split u _ _)).symm)
    refine (congrArg (· ≫ _) ?_).trans (turnEquiv_comp_tensorHom _ _ _).symm
    exact ((congrArg (u' ≫ ·) (Category.comp_id _)).symm.trans
      (hu.trans (congrArg _ (congrArg (u ≫ ·) (Category.comp_id _)))))
  exact gen hz₁ hz₄ hz₆ hz₂ hz₂' hz₅ _ _ e e' _ _ key

end ShortProofs.TuraevViroExtended

end
