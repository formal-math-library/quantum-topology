/-
The plug of a coupon below nested caps is the colour of the coupon.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CutPlug
import Canon.Lemmas.Tangle.Coloured.ValueBlock

/-!
# Plugs below nested caps

Let `V` be a ribbon category. The plug of a coupon turns the source of its colour to the left by
the pairing of a word with its opposite. Nested caps turn it back: the plug, put in to the right
of the source and followed by the value of the word of the nested caps, is the colour again.

* `RibbonGraphB.capsWord`: the word of slabs of the nested caps of a word, between passive
  strands.
* `RibbonGraphB.capsMap`: the evaluation of the pairing of a word, with passive factors on the
  right; it is computed one letter at a time (`RibbonGraphB.capsMap_cons`).
* `RibbonGraphB.cval_wordClass_capsWord`: it is the value of the nested caps.
* `RibbonGraphB.plug_comp_cval_capsWord`: the plug of a morphism below nested caps is the
  morphism.
-/

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB TangleB.RibbonCat TangleB.FramedHom

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

/-- The nested caps of a word between the passive strands `L` and `R`: the inner caps first, the
cap of the first letter last. -/
def capsWord : List (V × Bool) → List Bool → List Bool → List (Slab sig)
  | [], _, _ => []
  | x :: w, L, R => capsWord w (L ++ [!x.2]) (x.2 :: R) ++ [⟨L, Gen.cap x.2, R⟩]

/-- The evaluation of the pairing of a reversed word with the opposite word, with the factors of
the list `Rc` on the right. -/
def capsMap (θ : 𝟭 V ≅ 𝟭 V) (w Rc : List (V × Bool)) :
    listObj signedObj (flipWord w ++ (w.reverse ++ Rc)) ⟶ listObj signedObj Rc :=
  (appIso signedObj (flipWord w) (w.reverse ++ Rc)).hom ≫
    listObj signedObj (flipWord w) ◁ (appIso signedObj w.reverse Rc).hom ≫ (α_ _ _ _).inv ≫
      (wordPairing θ w).evaluation' ▷ listObj signedObj Rc ≫ (λ_ _).hom

omit [Preadditive V] [MonoidalPreadditive V] in
/-- The evaluation of the empty word does nothing. -/
theorem capsMap_nil (θ : 𝟭 V ≅ 𝟭 V) (Rc : List (V × Bool)) : capsMap θ [] Rc = 𝟙 _ := by
  change (λ_ (listObj signedObj Rc)).inv ≫ 𝟙_ V ◁ (λ_ (listObj signedObj Rc)).inv ≫
    (α_ _ _ _).inv ≫ (ρ_ (𝟙_ V)).hom ▷ listObj signedObj Rc ≫ (λ_ _).hom = 𝟙 _
  monoidal

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The product of a word with a last letter followed by a list, regrouped. -/
theorem appIso_append_singleton {Z R : List (V × Bool)} {x : V × Bool} (eZ : Z = R ++ [x])
    (Rc : List (V × Bool)) (e : Z ++ Rc = R ++ x :: Rc) :
    (appIso signedObj Z Rc).hom ≫
        ((castIso signedObj eZ).hom ≫ (appIso signedObj R [x]).hom ≫
          listObj signedObj R ◁ (ρ_ (signedObj x)).hom) ▷ listObj signedObj Rc =
      (castIso signedObj e).hom ≫ (appIso signedObj R (x :: Rc)).hom ≫ (α_ _ _ _).inv := by
  subst eZ
  have h := appIso_assoc (o := (signedObj : V × Bool → V)) R [x] Rc
  rw [castIso_refl, Iso.refl_hom, Category.id_comp, comp_whiskerRight]
  rw [← cancel_mono (α_ (listObj signedObj R) (signedObj x) (listObj signedObj Rc)).hom,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, associator_naturality_middle, reassoc_of% h]
  change _ ≫ _ ≫ listObj signedObj R ◁ (signedObj x ◁ (λ_ (listObj signedObj Rc)).inv ≫
    (α_ _ _ _).inv) ≫ _ = _
  rw [← MonoidalCategory.whiskerLeft_comp,
    show (signedObj x ◁ (λ_ (listObj signedObj Rc)).inv ≫ (α_ _ _ _).inv) ≫
      (ρ_ (signedObj x)).hom ▷ listObj signedObj Rc = 𝟙 _ by monoidal,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rfl

omit [Preadditive V] [MonoidalPreadditive V] in
/-- **The evaluation of a word, one letter at a time**: the evaluation of the rest inside, then
the cap of the first letter. -/
theorem capsMap_cons (θ : 𝟭 V ≅ 𝟭 V) (x : V × Bool) (w Rc : List (V × Bool))
    (e : flipWord (x :: w) ++ ((x :: w).reverse ++ Rc) =
      (x.1, !x.2) :: (flipWord w ++ (w.reverse ++ x :: Rc))) :
    capsMap θ (x :: w) Rc = (castIso signedObj e).hom ≫
      signedObj (x.1, !x.2) ◁ capsMap θ w (x :: Rc) ≫
        (appIso signedObj [(x.1, !x.2), x] Rc).hom ≫
          (signedObj (x.1, !x.2) ◁ (ρ_ (signedObj x)).hom ≫ (letterPairing θ x).evaluation') ▷
              listObj signedObj Rc ≫ (λ_ _).hom := by
  -- the pairing of the longer word
  have hε : (wordPairing θ (x :: w)).evaluation' =
      listObj signedObj (flipWord (x :: w)) ◁ (listObjReverseCons x w).hom ≫
        (𝟙 ((signedObj (x.1, !x.2) ⊗ listObj signedObj (flipWord w)) ⊗
            (listObj signedObj w.reverse ⊗ signedObj x)) ⊗≫
          signedObj (x.1, !x.2) ◁ ((wordPairing θ w).evaluation' ▷ signedObj x) ⊗≫
          (letterPairing θ x).evaluation') := rfl
  have ez : (x :: w).reverse ++ Rc = w.reverse ++ x :: Rc := by simp
  have hz := appIso_append_singleton (List.reverse_cons (a := x) (as := w)) Rc ez
  -- the comparison is natural in the second word
  have hnat : ∀ {Z Z' : List (V × Bool)} (h : Z = Z'),
      (appIso signedObj (flipWord (x :: w)) Z).hom ≫
          listObj signedObj (flipWord (x :: w)) ◁ (castIso signedObj h).hom =
        (castIso signedObj (congrArg (flipWord (x :: w) ++ ·) h)).hom ≫
          (appIso signedObj (flipWord (x :: w)) Z').hom := by
    intro Z Z' h
    subst h
    simp
  rw [capsMap, hε, comp_whiskerRight, Category.assoc,
    ← associator_inv_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    show (appIso signedObj (x :: w).reverse Rc).hom ≫
      (listObjReverseCons x w).hom ▷ listObj signedObj Rc = _ from hz,
    MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% (hnat ez)]
  refine congrArg ((castIso signedObj e).hom ≫ ·) ?_
  simp only [capsMap]
  generalize (wordPairing θ w).evaluation' = eF
  generalize (letterPairing θ x).evaluation' = eb
  generalize (appIso signedObj w.reverse (x :: Rc)).hom = g
  change (signedObj (x.1, !x.2) ◁ (appIso signedObj (flipWord w) (w.reverse ++ x :: Rc)).hom ≫
      (α_ _ _ _).inv) ≫ (signedObj (x.1, !x.2) ⊗ listObj signedObj (flipWord w)) ◁ _ ≫ _ =
    _ ≫ (signedObj (x.1, !x.2) ◁ (signedObj x ◁ (λ_ (listObj signedObj Rc)).inv ≫
      (α_ _ _ _).inv) ≫ (α_ _ _ _).inv) ≫ _
  generalize (appIso signedObj (flipWord w) (w.reverse ++ x :: Rc)).hom = f
  monoidal

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] in
/-- **The colours of nested caps**: they admit the colours of the word on the lower line, with
the passive colours kept. -/
theorem admits_wordClass_capsWord (w Lc Rc : List (V × Bool)) {L R v v' : List Bool}
    (hL : Lc.map Prod.snd = L) (hR : Rc.map Prod.snd = R)
    (h : IsPath v (capsWord w L R) v')
    (hv : (Lc ++ (flipWord w ++ (w.reverse ++ Rc))).map Prod.snd = v) :
    (FramedHom.stacking.wordClass _ h).Admits
        ((Lc ++ (flipWord w ++ (w.reverse ++ Rc))).map Prod.fst) ((Lc ++ Rc).map Prod.fst) ∧
      (Lc ++ Rc).map Prod.snd = v' := by
  have : Nonempty V := ⟨𝟙_ V⟩
  induction w generalizing Lc Rc L R v v' with
  | nil =>
    obtain rfl : v = v' := h
    exact ⟨(FramedHom.admits_strands_iff v).2 ⟨rfl, by rw [← hv]; simp [flipWord]⟩, hv⟩
  | cons x w ih =>
    obtain ⟨m, h₁, h₂⟩ := isPath_append_iff.1 h
    obtain ⟨hA, hm⟩ := ih (Lc ++ [(x.1, !x.2)]) (x :: Rc) (by simp [← hL]) (by simp [← hR]) h₁
      (by rw [← hv]; simp [flipWord])
    change (FramedHom.stacking.wordClass (capsWord w _ _ ++ [_]) h).Admits _ _ ∧ _
    rw [wordClass_append_eq h h₁ h₂]
    obtain ⟨rfl, rfl⟩ := h₂
    change (FramedHom.stacking.comp _ (FramedHom.stacking.comp
      (FramedHom.stacking.slabClass (⟨L, Gen.cap x.2, R⟩ : Slab sig))
      (FramedHom.strands (⟨L, Gen.cap x.2, R⟩ : Slab sig).tgt))).Admits _ _ ∧ _
    refine ⟨(FramedHom.stacking.admits_comp_iff _ _).2 ⟨_, ?_,
      (FramedHom.stacking.admits_comp_iff _ _).2 ⟨(Lc ++ Rc).map Prod.fst,
        (admits_slabClass_iff _ _).2 ⟨Lc.map Prod.fst, [x.1, x.1], [], Rc.map Prod.fst, rfl,
          by simp, by simp [← hL], by simp [← hR], x.1, rfl, rfl⟩,
        (FramedHom.admits_strands_iff _).2 ⟨rfl, ?_⟩⟩⟩, ?_⟩
    · convert hA using 1 <;> simp [flipWord]
    · simp [Slab.tgt, Gen.cod, ← hL, ← hR]
    · simp [Slab.tgt, Gen.cod, ← hL, ← hR]

variable {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **The value of nested caps** is the evaluation of the pairing of their word, with the
passive factors on both sides. -/
theorem cval_wordClass_capsWord (w Lc Rc : List (V × Bool)) {L R v v' : List Bool}
    (hL : Lc.map Prod.snd = L) (hR : Rc.map Prod.snd = R)
    (h : IsPath v (capsWord w L R) v')
    (hv : (Lc ++ (flipWord w ++ (w.reverse ++ Rc))).map Prod.snd = v)
    (hc : (FramedHom.stacking.wordClass _ h).NoCircles) :
    (FramedHom.stacking.wordClass _ h).cval hθ (Lc ++ (flipWord w ++ (w.reverse ++ Rc)))
        (Lc ++ Rc) = listWhiskerLeft signedObj Lc (capsMap θ w Rc) := by
  induction w generalizing Lc Rc L R v v' with
  | nil =>
    obtain rfl : v = v' := h
    subst hv
    exact (cval_strands hθ (Lc ++ Rc)).trans
      ((congrArg (listWhiskerLeft signedObj Lc) (capsMap_nil θ Rc)).trans
        (listWhiskerLeft_id signedObj Lc Rc)).symm
  | cons x w ih =>
    obtain ⟨m, h₁, h₂⟩ := isPath_append_iff.1 h
    have hL' : (Lc ++ [(x.1, !x.2)]).map Prod.snd = L ++ [!x.2] := by simp [← hL]
    have hR' : (x :: Rc).map Prod.snd = x.2 :: R := by simp [← hR]
    have eb : Lc ++ (flipWord (x :: w) ++ ((x :: w).reverse ++ Rc)) =
        (Lc ++ [(x.1, !x.2)]) ++ (flipWord w ++ (w.reverse ++ x :: Rc)) := by simp [flipWord]
    have hv₁ : ((Lc ++ [(x.1, !x.2)]) ++ (flipWord w ++ (w.reverse ++ x :: Rc))).map Prod.snd =
        v := by rw [← eb]; exact hv
    obtain ⟨hA₁, hm⟩ := admits_wordClass_capsWord w _ _ hL' hR' h₁ hv₁
    obtain ⟨hA₂, -⟩ := admits_wordClass_capsWord [x] Lc Rc hL hR (v := m) (v' := v')
      (show IsPath m ([] ++ [_]) v' from h₂) (by rw [← hm]; simp [flipWord])
    have em : (Lc ++ [(x.1, !x.2)]) ++ x :: Rc = Lc ++ ([(x.1, !x.2), x] ++ Rc) := by simp
    change (FramedHom.stacking.wordClass (capsWord w _ _ ++ [_]) h).NoCircles at hc
    change (FramedHom.stacking.wordClass (capsWord w _ _ ++ [_]) h).cval hθ _ _ = _
    rw [wordClass_append_eq h h₁ h₂] at hc ⊢
    obtain ⟨hc₁, hc₂⟩ := FramedHom.stacking.noCircles_comp hc
    obtain ⟨rfl, rfl⟩ := h₂
    have hA₂' : (FramedHom.stacking.wordClass [(⟨L, Gen.cap x.2, R⟩ : Slab sig)] ⟨rfl, rfl⟩).Admits
        (((Lc ++ [(x.1, !x.2)]) ++ x :: Rc).map Prod.fst) ((Lc ++ Rc).map Prod.fst) := by
      rw [show Lc ++ (flipWord [x] ++ ([x].reverse ++ Rc)) = (Lc ++ [(x.1, !x.2)]) ++ x :: Rc by
        simp [flipWord]] at hA₂
      exact hA₂
    rw [FramedHom.cval_comp hθ hc (by rw [eb]; exact hA₁) hA₂' hv hm
      (by simp [Slab.tgt, Gen.cod, ← hL, ← hR])]
    -- the inner caps
    rw [FramedHom.cval_castIso hθ (FramedHom.stacking.wordClass _ h₁) eb rfl,
      ih _ _ hL' hR' h₁ hv₁ hc₁, listWhiskerLeft_append]
    -- the last cap
    obtain ⟨hs, -⟩ := FramedHom.stacking.noCircles_comp hc₂
    have hgen : (genClass (Gen.cap x.2)).Admits (([(x.1, !x.2), x] : List (V × Bool)).map Prod.fst)
        (([] : List (V × Bool)).map Prod.fst) := (admits_genClass_iff _).2 ⟨x.1, rfl, rfl⟩
    have hvt : (Lc ++ Rc).map Prod.snd = L ++ ([] ++ R) := by simp [← hL, ← hR]
    have : Nonempty V := ⟨𝟙_ V⟩
    rw [FramedHom.cval_wordClass_cons hθ ⟨L, Gen.cap x.2, R⟩ [] ⟨rfl, rfl⟩ hc₂
      (vm := Lc ++ Rc) ((admits_slabClass_iff _ _).2 ⟨Lc.map Prod.fst, [x.1, x.1], [],
        Rc.map Prod.fst, by simp, by simp, by simp [← hL], by simp [← hR], x.1, rfl, rfl⟩)
      ((FramedHom.admits_strands_iff _).2 ⟨rfl, by simp [Slab.tgt, Gen.cod, ← hL, ← hR]⟩)
      hm hvt hvt,
      FramedHom.cval_castIso hθ (FramedHom.stacking.slabClass _) em rfl]
    have hst : (FramedHom.strands ((⟨L, Gen.cap x.2, R⟩ : Slab sig).tgt)).cval hθ
        (Lc ++ Rc) (Lc ++ Rc) = 𝟙 _ := by
      rw [show (⟨L, Gen.cap x.2, R⟩ : Slab sig).tgt = (Lc ++ Rc).map Prod.snd from hvt.symm]
      exact cval_strands hθ _
    have hslab : (FramedHom.stacking.slabClass ⟨L, Gen.cap x.2, R⟩).cval hθ
        (Lc ++ ([(x.1, !x.2), x] ++ Rc)) (Lc ++ Rc) =
          listWhiskerLeft signedObj Lc ((appIso signedObj [(x.1, !x.2), x] Rc).hom ≫
            (genClass (Gen.cap x.2)).cval hθ [(x.1, !x.2), x] [] ▷ listObj signedObj Rc ≫
              (λ_ (listObj signedObj Rc)).hom) :=
      FramedHom.cval_slabClass hθ ⟨L, Gen.cap x.2, R⟩ hs Lc [(x.1, !x.2), x] [] Rc hL hR rfl rfl
        hgen
    have hcap : (genClass (Gen.cap x.2)).cval hθ [(x.1, !x.2), x] [] =
        signedObj (x.1, !x.2) ◁ (ρ_ (signedObj x)).hom ≫ (letterPairing θ x).evaluation' :=
      FramedHom.cval_cap hθ x.2 x.1
    rw [FramedHom.Stacking.wordClass_nil, hst, Category.comp_id, hslab, hcap,
      capsMap_cons θ x w Rc (by simp [flipWord]), listWhiskerLeft_comp]
    erw [listWhiskerLeft_castIso]
    simp only [Category.assoc, castIso_hom_trans_assoc, castIso_refl,
      Iso.refl_hom, Category.id_comp, Category.comp_id]
    refine congrArg ((castIso signedObj _).hom ≫ ·) ?_
    exact (listWhiskerLeft_comp signedObj Lc _ _).symm

/-- **The plug below nested caps.** A morphism from the product of the opposite of a word `w` to
the product of a word `t` is recovered from its plug, put in to the right of the opposite word,
by the value of the nested caps of `w`. -/
theorem plug_comp_cval_capsWord (w t : List (V × Bool))
    (g : listObj signedObj (flipWord w) ⟶ listObj signedObj t)
    (hp : IsPath ((flipWord w ++ (w.reverse ++ t)).map Prod.snd) (capsWord w [] (t.map Prod.snd))
      (t.map Prod.snd))
    (hc : (FramedHom.stacking.wordClass _ hp).NoCircles) :
    (ρ_ _).inv ≫ listObj signedObj (flipWord w) ◁ ((wordPairing θ w).coevaluation' ≫
        listObj signedObj w.reverse ◁ g ≫ (appIso signedObj w.reverse t).inv) ≫
      (appIso signedObj (flipWord w) (w.reverse ++ t)).inv ≫
        (FramedHom.stacking.wordClass _ hp).cval hθ (flipWord w ++ (w.reverse ++ t)) t = g := by
  have hval := cval_wordClass_capsWord hθ w [] t rfl rfl hp rfl hc
  rw [show (FramedHom.stacking.wordClass _ hp).cval hθ (flipWord w ++ (w.reverse ++ t)) t =
    capsMap θ w t from hval, capsMap]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc,
    MonoidalCategory.whiskerLeft_inv_hom_assoc, associator_inv_naturality_right_assoc]
  rw [whisker_exchange_assoc, leftUnitor_naturality]
  have hz := (wordPairing θ w).coevaluation_evaluation'
  rw [reassoc_of% hz]
  simp

end RibbonGraphB

end
