import Canon.Lyubashenko.Proofs.Bichrome.CutContraction
import Canon.Lyubashenko.Proofs.Bichrome.NoClose
import Canon.Lyubashenko.Proofs.Bichrome.Value

/-!
# The value of the closure of a cut word

A word that closes minima of red colours under one strand of a blue colour in the ideal has, when
the word above the minima is the legs of the coend followed by a morphism, the trace of that
morphism at the power of the element put in as its value.

## Main results

* `Lyubashenko.Bichrome.value_cup_cons`: the value of a word above a blue minimum.
* `Lyubashenko.Bichrome.value_closeUp_pairCups`: the value of the closure of a cut word.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

section Shapes

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {red : κ → Prop}

/-- The minima of the pairs beside further ends. -/
theorem map_whisker_pairCups (S R : List (TangleEnd κ)) : ∀ cs : List κ,
    (pairCups (Coupon := Coupon) cs S).map (Slice.whisker · [] R) = pairCups cs (S ++ R)
  | [] => rfl
  | c :: cs => by
    rw [pairCups, List.map_append, map_whisker_pairCups S R cs]
    simp [pairCups, Slice.whisker]

/-- The slices of the minima of pairs. -/
theorem mem_pairCups {S : List (TangleEnd κ)} : ∀ {cs : List κ} {y : Slice κ Coupon},
    y ∈ pairCups cs S → ∃ c ∈ cs, y.gen = .cup (c, false)
  | c :: cs, y, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨b, hb, e⟩ := mem_pairCups h
      exact ⟨b, List.mem_cons_of_mem c hb, e⟩
    · obtain rfl := List.mem_singleton.1 h
      exact ⟨c, List.mem_cons_self, rfl⟩

/-- Minima of pairs of red colours stay in the normal form. -/
theorem nf_pairCups_append (S : List (TangleEnd κ)) : ∀ (cs : List κ), (∀ c ∈ cs, red c) →
    ∀ u : List (Slice κ Coupon), (nf red (pairCups cs S ++ u)).ends = (nf red u).ends ∧
      (nf red (pairCups cs S ++ u)).vec = (nf red u).vec ∧
      evs (nf red (pairCups cs S ++ u)).word =
        List.replicate cs.length (.cup 0 false) ++ evs (nf red u).word
  | [], _, u => ⟨rfl, rfl, rfl⟩
  | c :: cs, h, u => by
    obtain ⟨e₁, e₂, e₃⟩ := nf_pairCups_append S cs (fun b hb => h b (List.mem_cons_of_mem c hb))
      ((⟨[], .cup (c, false), redPairs cs ++ S⟩ : Slice κ Coupon) :: u)
    have hk : keep red (Generator.cup (c, false) : Generator κ Coupon) = some (.cup (c, false)) :=
      by simp [keep, h c List.mem_cons_self]
    rw [show pairCups (c :: cs) S ++ u =
      pairCups cs S ++ (⟨[], .cup (c, false), redPairs cs ++ S⟩ :: u) by simp [pairCups]]
    refine ⟨e₁.trans ?_, e₂.trans ?_, e₃.trans ?_⟩
    all_goals
      simp [nf, Normal.below, low_of_keep (x := ⟨[], .cup (c, false), redPairs cs ++ S⟩) hk]
    simp [List.replicate_succ', evs, evOf, Slice.whisker]

/-- An end of a pair has one of the colours. -/
theorem mem_of_mem_redPairs : ∀ {cs : List κ} {a : TangleEnd κ}, a ∈ redPairs cs → a.1 ∈ cs
  | c :: cs, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_self
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem c (mem_of_mem_redPairs h)

theorem getElem?_redPairs : ∀ (cs : List κ), cs.Nodup → ∀ (L : List (TangleEnd κ)),
    (∀ b ∈ L, b.1 ∉ cs) → ∀ a c, cs[a]? = some c →
      (redPairs cs ++ L)[2 * a]?.map Prod.fst = some c ∧
      (redPairs cs ++ L)[2 * a + 1]?.map Prod.fst = some c ∧
      ∀ n, (redPairs cs ++ L)[n]?.map Prod.fst = some c → n = 2 * a ∨ n = 2 * a + 1
  | [], _, _, _, a, c, h => by simp at h
  | b :: cs, hnd, L, hL, a, c, h => by
    obtain ⟨hb, hnd⟩ := List.nodup_cons.1 hnd
    have hL' : ∀ e ∈ L, e.1 ∉ cs := fun e he h' => hL e he (List.mem_cons_of_mem b h')
    cases a with
    | zero =>
      obtain rfl : b = c := by simpa using h
      refine ⟨rfl, rfl, fun n hn => ?_⟩
      match n, hn with
      | 0, _ => exact Or.inl rfl
      | 1, _ => exact Or.inr rfl
      | n + 2, hn =>
        simp only [redPairs, List.cons_append, List.getElem?_cons_succ, Option.map_eq_some_iff]
          at hn
        obtain ⟨e, he, rfl⟩ := hn
        rcases List.mem_append.1 (List.mem_of_getElem? he) with he | he
        · exact absurd (mem_of_mem_redPairs he) hb
        · exact absurd List.mem_cons_self (hL e he)
    | succ a =>
      have h' : cs[a]? = some c := by simpa using h
      obtain ⟨e₁, e₂, e₃⟩ := getElem?_redPairs cs hnd L hL' a c h'
      refine ⟨by simpa [redPairs, Nat.mul_succ] using e₁,
        by simpa [redPairs, Nat.mul_succ] using e₂, fun n hn => ?_⟩
      have hbc : b ≠ c := fun e => hb (e ▸ List.mem_of_getElem? h')
      match n, hn with
      | 0, hn => exact absurd (by simpa [redPairs] using hn) hbc
      | 1, hn => exact absurd (by simpa [redPairs] using hn) hbc
      | n + 2, hn =>
        have := e₃ n (by simpa [redPairs] using hn)
        omega

/-- On a fitting line the pairs of different colours are closed. -/
theorem mate_redPairs {cs : List κ} (hnd : cs.Nodup) {L : List (TangleEnd κ)}
    (hL : ∀ b ∈ L, b.1 ∉ cs) {w : List Ev} (hV : Valid w ((redPairs cs ++ L).map Prod.snd))
    (hf : Fit (mate w) (redPairs cs ++ L)) : ∀ a < cs.length, mate w (2 * a) = 2 * a + 1 := by
  intro a ha
  obtain ⟨e₁, e₂, e₃⟩ := getElem?_redPairs cs hnd L hL a cs[a] (List.getElem?_eq_getElem ha)
  obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.1 e₁
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 he
  rcases e₃ (mate w (2 * a)) ((hf _ hlt).trans e₁) with h | h
  · exact absurd h (hV.mate.ne (n := 2 * a) (by simpa using hlt))
  · exact h

end Shapes

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [Preadditive C]
  [BraidedCategory C] [Canon.RibbonCategory C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {red : C → Prop}
  {I : ObjectProperty C} {k : Type w} [Zero k] {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}

omit [Preadditive C] in
/-- A minimum alone. -/
theorem evalPath_cup (a : TangleEnd C)
    (h : IsPath [] [(⟨[], .cup a, []⟩ : Sl C)] [a, a.flip]) :
    evalPath id boxMap _ h = (Generator.cup (Coupon := Box C) a).eval id boxMap := by
  change 𝟙 (lineObj ([] : List (TangleEnd C))) ≫
    padEnds id ([] : List (TangleEnd C)) [] (s := []) (t := [a, a.flip])
      ((Generator.cup (Coupon := Box C) a).eval id boxMap) ≫ 𝟙 (lineObj [a, a.flip]) = _
  simp [padEnds]
  dsimp [endObject, signedObject, Generator.src, Generator.tgt]
  monoidal

omit [Preadditive C] in
/-- A maximum alone. -/
theorem evalPath_cap (a : TangleEnd C)
    (h : IsPath [a, a.flip] [(⟨[], .cap a, []⟩ : Sl C)] []) :
    evalPath id boxMap _ h = (Generator.cap (Coupon := Box C) a).eval id boxMap := by
  change 𝟙 (lineObj [a, a.flip]) ≫
    padEnds id ([] : List (TangleEnd C)) [] (s := [a, a.flip]) (t := [])
      ((Generator.cap (Coupon := Box C) a).eval id boxMap) ≫
        𝟙 (lineObj ([] : List (TangleEnd C))) = _
  simp [padEnds]
  dsimp [endObject, signedObject, Generator.src, Generator.tgt]
  monoidal

/-- **The value of a word above a blue minimum** is read on the two ends of the minimum. -/
theorem value_cup_cons (hI : ModifiedTrace.IsIdeal I)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    {a : TangleEnd C} (ha : ¬ red a.1) (haI : I a.1) {u : List (Sl C)}
    (hu : IsPath [a, a.flip] u []) (su : IsSeparated red u)
    {h : lineObj [a, a.flip] ⟶ 𝟙_ C}
    (hh : pullW ((nf red u).vec.map (Slice.whisker · [a, a.flip] []))
      (zv j α (evs (nf red u).word)) [a, a.flip] = h) :
    value j α red t (⟨[], .cup a, []⟩ :: u) =
      t ⟨lineObj [a, a.flip], prop_lineObj hI List.mem_cons_self haI⟩
        (h ≫ (Generator.cup (Coupon := Box C) a).eval id boxMap) := by
  let x : Sl C := ⟨[], .cup a, []⟩
  let P : List (TangleEnd C) := [a, a.flip]
  set N := nf red u with hN
  have rU := reads_nf hu su
  have hlow : low red x = ⟨P, [x], []⟩ := by
    rw [low_of_keep_none (x := x) (by simp [x, keep, ha])]
    simp [x, P, block, blockWord, carryWord, dualEnds, cupsWord, capsWord, Generator.src,
      Generator.tgt, braidWord]
  have hends : (nf red (x :: u)).ends = P ++ N.ends := by simp [nf, Normal.below, hlow, N]
  have hvec : (nf red (x :: u)).vec = N.vec ++ [x.whisker [] N.ends] := by
    simp [nf, Normal.below, hlow, N]
  have hword : (nf red (x :: u)).word = N.word := by simp [nf, Normal.below, hlow, N]
  have hx : IsPath [] [x] P := ⟨rfl, rfl⟩
  have pΦ : IsPath P (N.vec.map (Slice.whisker · P [])) (P ++ N.ends) := by
    simpa using rU.vec.whisker P []
  have iso : WordIsotopic [] (P ++ N.ends) (N.vec ++ [x.whisker [] N.ends])
      ([x] ++ N.vec.map (Slice.whisker · P [])) := by
    simpa using (wordIsotopic_comm hx rU.vec []).symm
  have hp : IsPath [] (nf red (x :: u)).vec (nf red (x :: u)).ends := by
    rw [hends, hvec]; exact iso.isPath_left
  have hPI : I (lineObj P) := prop_lineObj hI List.mem_cons_self haI
  have hEI : I (lineObj (P ++ N.ends)) :=
    prop_lineObj hI (List.mem_append_left _ List.mem_cons_self) haI
  have gen : ∀ (E : List (TangleEnd C)) (V : List (Sl C)) (p : IsPath [] V E) (q : I (lineObj E)),
      E = P ++ N.ends → V = N.vec ++ [x.whisker [] N.ends] →
      t ⟨lineObj E, q⟩ (zv j α (evs N.word) E ≫ evalPath id boxMap V p) =
        t ⟨lineObj P, hPI⟩ (h ≫ (Generator.cup (Coupon := Box C) a).eval id boxMap) := by
    rintro _ _ p q rfl rfl
    obtain ⟨p', p'', e⟩ := iso
    have e' : evalPath id boxMap _ p' = evalPath id boxMap _ p'' :=
      eval_eq_of_equivalent (respectsCouponMoves (id : C → C) boxMap) e
    rw [show evalPath id boxMap _ p = evalPath id boxMap _ p' from rfl, e',
      evalPath_append id boxMap hx pΦ p'', ← hh, pullW_of_isPath pΦ]
    refine Eq.trans (congrArg (t _) (Category.assoc _ _ _).symm) ?_
    refine (ht ⟨_, q⟩ ⟨_, hPI⟩ _ _).trans ?_
    rw [evalPath_cup a hx]
    exact congrArg (t _) (Category.assoc _ _ _).symm
  have hd : IsPath [] (nf red (x :: u)).vec (nf red (x :: u)).ends ∧
      I (lineObj (nf red (x :: u)).ends) := ⟨hp, hends ▸ hEI⟩
  rw [value, dif_pos hd, hword]
  exact gen _ _ hd.1 hd.2 hends hvec

omit [Preadditive C] [BraidedCategory C] [Canon.RibbonCategory C] in
/-- Identities on the right alone. -/
theorem padEnds_nil_left (r : List (TangleEnd C)) {l m : List (TangleEnd C)}
    (g : lineObj l ⟶ lineObj m) :
    padEnds id [] r g = (tensorListAppendIso (endObject id) l r).hom ≫ g ▷ lineObj r ≫
      (tensorListAppendIso (endObject id) m r).inv := by
  change (λ_ (lineObj (l ++ r))).inv ≫ 𝟙_ C ◁ _ ≫ (λ_ (lineObj (m ++ r))).hom = _
  simp

omit [Preadditive C] in
/-- A map on a strand passes the closing of its dual. -/
theorem rightPartialTrace_whiskerRight_comp {V : C} (g : V ⟶ V) (f : V ⊗ (Vᘁ : C) ⟶ V ⊗ (Vᘁ : C)) :
    rightPartialTrace (Vᘁ : C) (g ▷ (Vᘁ : C) ≫ f) = g ≫ rightPartialTrace (Vᘁ : C) f := by
  have h := rightPartialTrace_naturality (W := (Vᘁ : C)) g f (𝟙 V)
  simpa using h

/-- The endomorphism of a strand that is closed: a morphism of the line with one end. -/
def strandEnd {V : C}
    (g : lineObj [((V, true) : TangleEnd C)] ⟶ lineObj [((V, true) : TangleEnd C)]) : V ⟶ V :=
  (ρ_ V).inv ≫ g ≫ (ρ_ V).hom

omit [RigidCategory C] [Preadditive C] [BraidedCategory C] [Canon.RibbonCategory C] in
/-- The rebracketing round an endomorphism of a closed strand with the unit. -/
theorem closing_coherence {V W T : C} (P : 𝟙_ C ⟶ T) (f : T ⊗ (V ⊗ 𝟙_ C) ⟶ V ⊗ 𝟙_ C)
    (e : V ⊗ W ⟶ 𝟙_ C) (n : 𝟙_ C ⟶ V ⊗ W) :
    (((λ_ (V ⊗ (W ⊗ 𝟙_ C))).inv ≫ P ▷ (V ⊗ (W ⊗ 𝟙_ C))) ≫
        T ◁ (V ◁ (λ_ (W ⊗ 𝟙_ C)).inv ≫ (α_ V (𝟙_ C) (W ⊗ 𝟙_ C)).inv) ≫
          (α_ T (V ⊗ 𝟙_ C) (W ⊗ 𝟙_ C)).inv ≫ f ▷ (W ⊗ 𝟙_ C) ≫
            ((α_ V (𝟙_ C) (W ⊗ 𝟙_ C)).hom ≫ V ◁ (λ_ (W ⊗ 𝟙_ C)).hom) ≫
              V ◁ (ρ_ W).hom ≫ e) ≫ n ≫ V ◁ (ρ_ W).inv =
      V ◁ (ρ_ W).hom ≫
        (((ρ_ V).inv ≫ (((λ_ (V ⊗ 𝟙_ C)).inv ≫ P ▷ (V ⊗ 𝟙_ C)) ≫ f) ≫ (ρ_ V).hom) ▷ W ≫ e ≫ n) ≫
          V ◁ (ρ_ W).inv := by
  monoidal

/-- A morphism to a strand, which is closed on the right. -/
def capStrand {V T : C}
    (f : T ⊗ lineObj [((V, true) : TangleEnd C)] ⟶ lineObj [((V, true) : TangleEnd C)]) :
    T ⊗ lineObj [((V, true) : TangleEnd C), (V, false)] ⟶ 𝟙_ C :=
  T ◁ (tensorListAppendIso (endObject id) [(V, true)] [(V, false)]).hom ≫ (α_ _ _ _).inv ≫
    f ▷ lineObj [(V, false)] ≫
      (tensorListAppendIso (endObject id) [(V, true)] [(V, false)]).inv ≫
        (Generator.cap (Coupon := Box C) (V, true)).eval id boxMap

omit [Preadditive C] in
/-- The value of a cut word that is closed on the right. -/
theorem evalPath_whisker_cap {V : C} {cs : List C} {W : List (Sl C)}
    (hW : IsPath (redPairs cs ++ [(V, true)]) W [(V, true)])
    {f : BraidRep.tensorPow F cs.length ⊗ lineObj [((V, true) : TangleEnd C)] ⟶
      lineObj [((V, true) : TangleEnd C)]}
    (hf : evalPath id boxMap W hW = legsLine j cs [(V, true)] ≫ f)
    (h : IsPath (redPairs cs ++ [(V, true), (V, false)])
      (W.map (Slice.whisker · [] [((V, false) : TangleEnd C)]) ++ [⟨[], .cap (V, true), []⟩]) []) :
    evalPath id boxMap _ h = legsLine j cs [(V, true), (V, false)] ≫ capStrand f := by
  let a : TangleEnd C := (V, true)
  let cap : Sl C := ⟨[], .cap a, []⟩
  let L : List (TangleEnd C) := redPairs cs ++ [a, a.flip]
  have hW' : IsPath L (W.map (Slice.whisker · [] [a.flip])) [a, a.flip] := by
    simpa [L, a] using hW.whisker [] [a.flip]
  have hcap : IsPath [a, a.flip] [cap] [] := ⟨rfl, rfl⟩
  let app := tensorListAppendIso (endObject (id : C → C)) [a] [a.flip]
  have e₁ : ∀ (s : List (TangleEnd C)) (es : s = (redPairs cs ++ [a]) ++ [a.flip])
      (p : IsPath s (W.map (Slice.whisker · [] [a.flip])) [a, a.flip]),
      evalPath id boxMap _ p = eqToHom (congrArg lineObj es) ≫
        (tensorListAppendIso (endObject id) (redPairs cs ++ [a]) [a.flip]).hom ≫
          evalPath id boxMap W hW ▷ lineObj [a.flip] ≫ app.inv := by
    rintro _ rfl p
    exact ((evalPath_whisker id boxMap [] [a.flip] hW p).trans
      (padEnds_nil_left [a.flip] _)).trans (Category.id_comp _).symm
  refine (evalPath_append id boxMap hW' hcap h).trans ?_
  rw [evalPath_cap a hcap, e₁ L (List.append_assoc (redPairs cs) [a] [a.flip]).symm hW', hf]
  refine Eq.trans ?_ (congrArg (· ≫ capStrand f) ((CategoryTheory.eqToHom_comp_iff _ _ _).1
    (legsLine_append (j := j) [a] [a.flip] cs)).symm)
  simp only [capStrand, app, Category.assoc, comp_whiskerRight]
  repeat erw [Category.assoc]
  erw [whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc]
  rfl

omit [Preadditive C] [Zero k] in
/-- The trace of a strand that is closed on the right and below. -/
theorem trace_capStrand (hI : ModifiedTrace.IsIdeal I)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    {V T : C} (hV : I V)
    (hpartial : ∀ (h : I (V ⊗ (Vᘁ : C))) (f : V ⊗ (Vᘁ : C) ⟶ V ⊗ (Vᘁ : C)),
      t ⟨_, h⟩ f = t ⟨V, hV⟩ (rightPartialTrace (Vᘁ : C) f))
    (P : 𝟙_ C ⟶ T)
    (f : T ⊗ lineObj [((V, true) : TangleEnd C)] ⟶ lineObj [((V, true) : TangleEnd C)])
    (h : I (lineObj [((V, true) : TangleEnd C), (V, false)])) :
    t ⟨_, h⟩ ((((λ_ _).inv ≫ P ▷ lineObj [((V, true) : TangleEnd C), (V, false)]) ≫
        capStrand f) ≫ (Generator.cup (Coupon := Box C) (V, true)).eval id boxMap) =
      t ⟨V, hV⟩ (strandEnd (((λ_ _).inv ≫ P ▷ lineObj [((V, true) : TangleEnd C)]) ≫ f)) := by
  set g₁ := ((λ_ (lineObj [((V, true) : TangleEnd C)])).inv ≫ P ▷ lineObj [(V, true)]) ≫ f with hg₁
  have hVV : I (V ⊗ (Vᘁ : C)) := (hI.2 _ _ hV).1
  let u₀ : V ⊗ (Vᘁ : C) ⟶ V ⊗ (Vᘁ : C) :=
    strandEnd g₁ ▷ (Vᘁ : C) ≫ (pivotalEvaluation V ≫ η_ V (Vᘁ : C))
  have key : (((λ_ _).inv ≫ P ▷ lineObj [((V, true) : TangleEnd C), (V, false)]) ≫ capStrand f) ≫
      (Generator.cup (Coupon := Box C) (V, true)).eval id boxMap =
      (V ◁ (ρ_ (Vᘁ : C)).hom : V ⊗ ((Vᘁ : C) ⊗ 𝟙_ C) ⟶ V ⊗ (Vᘁ : C)) ≫ u₀ ≫
        V ◁ (ρ_ (Vᘁ : C)).inv := by
    simp only [capStrand, u₀, strandEnd, hg₁, pivotalEvaluation_eq_leftEvaluation]
    exact closing_coherence P f (leftEvaluation V) (η_ V (Vᘁ : C))
  refine (congrArg (t _) key).trans ?_
  refine Eq.trans (ht ⟨_, h⟩ ⟨_, hVV⟩ _ _) ?_
  change t ⟨_, hVV⟩ ((u₀ ≫ V ◁ (ρ_ (Vᘁ : C)).inv) ≫ V ◁ (ρ_ (Vᘁ : C)).hom) = _
  rw [Category.assoc u₀, whiskerLeft_inv_hom, Category.comp_id, hpartial hVV,
    rightPartialTrace_whiskerRight_comp, rightPartialTrace_evaluation_coevaluation,
    Category.comp_id]

/-- **The value of the closure of a cut word.** -/
theorem value_closeUp_pairCups (hj : IsRightDualCoend F j) (hI : ModifiedTrace.IsIdeal I)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    {V : C} (hV : I V)
    (hpartial : ∀ (h : I (V ⊗ (Vᘁ : C))) (f : V ⊗ (Vᘁ : C) ⟶ V ⊗ (Vᘁ : C)),
      t ⟨_, h⟩ f = t ⟨V, hV⟩ (rightPartialTrace (Vᘁ : C) f))
    (hblue : ¬ red V) {cs : List C} (hnd : cs.Nodup) (hred : ∀ c ∈ cs, red c)
    (he : ∀ c ∈ cs, ∀ Z : C, Epi (j c ▷ Z)) {W : List (Sl C)}
    (hW : IsPath (redPairs cs ++ [(V, true)]) W [(V, true)]) (sW : IsSeparated red W)
    (hc : NoClose red (W.map (Slice.whisker · [] [((V, false) : TangleEnd C)]) ++
      [⟨[], .cap (V, true), []⟩]))
    {f : BraidRep.tensorPow F cs.length ⊗ lineObj [((V, true) : TangleEnd C)] ⟶
      lineObj [((V, true) : TangleEnd C)]}
    (hf : evalPath id boxMap W hW = legsLine j cs [(V, true)] ≫ f) :
    value j α red t (SlicedTangle.closeUp
        ⟨pairCups cs [(V, true)] ++ W, (isPath_pairCups cs _).append hW⟩).slices =
      t ⟨V, hV⟩ (strandEnd (((λ_ _).inv ≫
        powPoint α cs.length ▷ lineObj [((V, true) : TangleEnd C)]) ≫ f)) := by
  let a : TangleEnd C := (V, true)
  let P : List (TangleEnd C) := [a, a.flip]
  let cap : Sl C := ⟨[], .cap a, []⟩
  let U : List (Sl C) := W.map (Slice.whisker · [] [a.flip]) ++ [cap]
  let L : List (TangleEnd C) := redPairs cs ++ P
  have hW' : IsPath L (W.map (Slice.whisker · [] [a.flip])) P := by
    simpa [L, P, a] using hW.whisker [] [a.flip]
  have hU : IsPath L U [] := hW'.append (t := P) ⟨rfl, rfl⟩
  have sU : IsSeparated red U := by
    refine isSeparated_append.2 ⟨fun y hy hk => ?_, fun y hy hk => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact sW z hz hk
    · obtain rfl := List.mem_singleton.1 hy
      simp [cap, keep] at hk
  have scups : IsSeparated red (pairCups (Coupon := Box C) cs P) := by
    intro y hy hk
    obtain ⟨c, hcm, hg⟩ := mem_pairCups hy
    simp [hg, keep, hred c hcm] at hk
  have hu : IsPath P (pairCups cs P ++ U) [] := (isPath_pairCups cs P).append hU
  -- the word of the closure
  have hslices : (SlicedTangle.closeUp
        ⟨pairCups cs [(V, true)] ++ W, (isPath_pairCups cs _).append hW⟩).slices =
      ⟨[], .cup a, []⟩ :: (pairCups cs P ++ U) := by
    simp [SlicedTangle.closeUp, SlicedTangle.comp, SlicedTangle.whiskerRight, ofGenerator, U, P,
      cap, a, map_whisker_pairCups]
  obtain ⟨eE, eV, eW⟩ := nf_pairCups_append P cs hred U
  have rU := reads_nf hU sU
  -- the family above the minima
  have hfam : pullW ((nf red U).vec.map (Slice.whisker · L [])) (zv j α (evs (nf red U).word)) L =
      legsLine j cs P ≫ capStrand f := by
    rw [zv_nf_of_noClose hU sU hc, pullW_of_isPath hU]
    refine Eq.trans ((congrArg (_ ≫ ·) (single_self ([] : List (TangleEnd C)) (𝟙 (𝟙_ C)))).trans
      (Category.comp_id _)) (evalPath_whisker_cap hW hf hU)
  have hm := mate_redPairs (cs := cs) hnd (L := P ++ (nf red U).ends) (w := evs (nf red U).word)
    (fun b hb hcs => by
      refine (?_ : ¬ red b.1) (hred _ hcs)
      rcases List.mem_append.1 hb with h | h
      · simp only [P, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> simpa [a, TangleEnd.flip] using hblue
      · exact rU.blue b h)
    (by simpa [L] using valid_evs rU.word)
    (by simpa [L] using fit_evs rU.word)
  have hcut := zv_pairCups (α := α) hj rU.vec cs he (S := P)
    (by simpa [L] using valid_evs rU.word) hm hfam
  rw [hslices, value_cup_cons hI ht (a := a) hblue hV hu (isSeparated_append.2 ⟨scups, sU⟩)
    (h := ((λ_ (lineObj P)).inv ≫ powPoint α cs.length ▷ lineObj P) ≫ capStrand f)
    (by rw [eV, eW]; exact hcut)]
  exact trace_capStrand hI ht hV hpartial _ f _

omit [Preadditive C] in
/-- The partial trace through the twist is the partial trace of the pivotal structure. -/
theorem rightPartialTrace_eq_twisted {θ : 𝟭 C ≅ 𝟭 C} (hθ : ∀ X, θ.hom.app X = (twist X).hom)
    {X Y : C} (W : C) (f : X ⊗ W ⟶ Y ⊗ W) :
    ModifiedTrace.rightPartialTrace θ W f = rightPartialTrace W f := by
  rw [ModifiedTrace.rightPartialTrace, rightPartialTrace, pivotalEvaluation_eq_leftEvaluation,
    leftEvaluation, ModifiedTrace.twistedEvaluation, hθ]

end Lyubashenko.Bichrome

end
