import Canon.Lemmas.Tangle.Coloured.Entry
import Canon.Lemmas.Tangle.Ribbon.FTFunctor

/-!
# The value of a coloured class of framed tangles in a ribbon category

Let `C` be a ribbon category: a braided monoidal preadditive category with duals and a ribbon
structure `θ`. A class of framed tangles without closed components, with the end points of its
strings coloured by objects of `C` so that the two ends of every string have the same colour, has
a value in `C`: a morphism from the tensor product of the colours on the lower line to the tensor
product of the colours on the upper line, where a string directed upwards contributes the dual of
its colour.

* `TangleB.RibbonCat.signedObj`: the object of a colour with a sign, and the coloured words of
  the two lines are lists of such pairs; the objects are their list tensor products.
* `TangleB.FramedHom.ColourSystem f vb vt`: a finite family of objects of `C` and two members of
  the images of the sign words of `f` in the additive envelope that realise the coloured words
  `vb` and `vt` and are admitted as colours by `f`.
* `TangleB.FramedHom.cval hθ f vb vt`: the value of the class `f` at the coloured words `vb` and
  `vt`: the entry, at the two members of a colour system, of the matrix of the morphism of the
  presented ribbon category whose class is `f`. It does not depend on the colour system
  (`cval_eq_entry`), and a colour system exists as soon as `f` admits the colours
  (`nonempty_colourSystem`, `nonempty_colourSystem_of_colWord`).
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat
attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon

namespace TangleB

namespace RibbonCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C]

/-- The object of a colour with a sign: the colour itself for the sign `true`, its dual for the
sign `false`. -/
def signedObj (q : C × Bool) : C :=
  valuationObj q.1 q.2

variable (U : Mat_ C)

/-- The coloured word of a member of the image of a sign word: the objects of the chosen members
of `U`, with the signs of the letters. -/
noncomputable def memberWord (w : List Bool) (i : (listObj (valuationObj U) w).ι) :
    List (C × Bool) :=
  (Mat_.lab (valuationObj U) w i).map fun p => (U.X (letterColour U p), p.1)

/-- The colours of the coloured word of a member are the objects of the chosen members. -/
theorem memberWord_map_fst (w : List Bool) (i : (listObj (valuationObj U) w).ι) :
    (memberWord U w i).map Prod.fst = (memberColours U w i).map U.X := by
  rw [memberWord, memberColours, List.map_map, List.map_map]
  rfl

/-- The signs of the coloured word of a member are the letters of the sign word. -/
theorem memberWord_map_snd (w : List Bool) (i : (listObj (valuationObj U) w).ι) :
    (memberWord U w i).map Prod.snd = w := by
  rw [memberWord, List.map_map]
  exact Mat_.map_fst_lab (valuationObj U) w i

/-- The coloured word of a member is determined by the objects of the chosen members and by the
sign word. -/
theorem memberWord_eq_iff {w : List Bool} {i : (listObj (valuationObj U) w).ι}
    {vb : List (C × Bool)} :
    memberWord U w i = vb ↔ (memberColours U w i).map U.X = vb.map Prod.fst ∧
      w = vb.map Prod.snd := by
  constructor
  · rintro rfl
    exact ⟨(memberWord_map_fst U w i).symm, (memberWord_map_snd U w i).symm⟩
  · rintro ⟨h₁, h₂⟩
    rw [List.zip_of_prod (memberWord_map_fst U w i) (memberWord_map_snd U w i),
      List.zip_of_prod (l := vb.map Prod.fst) (l' := vb.map Prod.snd) (xs := vb) rfl rfl, h₁,
      ← h₂]

/-- The objects of the letters of a member are the objects of its coloured word. -/
theorem map_signedObj_memberWord (w : List Bool) (i : (listObj (valuationObj U) w).ι) :
    (memberWord U w i).map signedObj =
      (Mat_.lab (valuationObj U) w i).map (Mat_.letterObj (valuationObj U)) := by
  rw [memberWord, List.map_map]
  exact List.map_congr_left fun p _ => (letterObj_valuationObj U p).symm

/-- A member of the image of a sign word is the list tensor product of its coloured word. -/
theorem listObj_X_eq_listObj_memberWord (w : List Bool) (i : (listObj (valuationObj U) w).ι) :
    (listObj (valuationObj U) w).X i = listObj signedObj (memberWord U w i) :=
  (Mat_.listObj_X (valuationObj U) w i).trans
    (listObj_eq_of_map_eq (map_signedObj_memberWord U w i).symm)

/-- The coloured word of a joined member is the concatenation of the coloured words. -/
theorem memberWord_join (a r : List Bool)
    (p : (listObj (valuationObj U) a).ι × (listObj (valuationObj U) r).ι) :
    memberWord U (a ++ r) (Mat_.join (valuationObj U) a r p) =
      memberWord U a p.1 ++ memberWord U r p.2 :=
  Mat_.map_lab_join (valuationObj U) _ a r p

end RibbonCat

namespace FramedHom

open RibbonCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {v w : List Bool}

/-- A colour system of a class of framed tangles for two coloured words: a finite family of
objects and two members of the images of the sign words of the class whose coloured words are the
given ones and whose chosen members the class admits as colours. -/
structure ColourSystem (f : FramedHom v w) (vb vt : List (C × Bool)) where
  /-- the family of objects -/
  U : Mat_ C
  /-- the family is not empty -/
  nonempty : Nonempty U.ι
  /-- the member for the lower line -/
  i : (listObj (valuationObj U) v).ι
  /-- the member for the upper line -/
  k : (listObj (valuationObj U) w).ι
  /-- the coloured word of the lower line -/
  word_i : memberWord U v i = vb
  /-- the coloured word of the upper line -/
  word_k : memberWord U w k = vt
  /-- the class admits the chosen members as colours -/
  admits : f.Admits (memberColours U v i) (memberColours U w k)

/-- The entry of a colour system: the entry at its two members of the matrix of the morphism of
the presented ribbon category whose class is `f`, as a morphism between the list tensor products
of the coloured words. -/
noncomputable def ColourSystem.entry (hθ : TensorCat.IsRibbon θ) {f : FramedHom v w}
    {vb vt : List (C × Bool)} (s : ColourSystem f vb vt) :
    listObj signedObj vb ⟶ listObj signedObj vt :=
  eqToHom ((congrArg (listObj signedObj) s.word_i.symm).trans
      (listObj_X_eq_listObj_memberWord s.U v s.i).symm) ≫
    evalMat hθ s.U (FT.wordHom (v := ofList v) (w := ofList w) f) s.i s.k ≫
    eqToHom ((listObj_X_eq_listObj_memberWord s.U w s.k).trans
      (congrArg (listObj signedObj) s.word_k))

/-- The entry of a colour system is the entry of the matrix, up to the identification of the
objects. -/
theorem ColourSystem.entry_heq (hθ : TensorCat.IsRibbon θ) {f : FramedHom v w}
    {vb vt : List (C × Bool)} (s : ColourSystem f vb vt) :
    HEq (s.entry hθ)
      (evalMat hθ s.U (FT.wordHom (v := ofList v) (w := ofList w) f) s.i s.k) :=
  (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- The morphism of the presented ribbon category with the class `f` has the class `f`. -/
theorem real_wordHom (f : FramedHom v w) :
    FramedHom.stacking.real (FT.wordHom (v := ofList v) (w := ofList w) f) = f :=
  FT.classFunctor_map_wordHom (v := ofList v) (w := ofList w) f

/-- Two colour systems of a class without closed components have the same entry. -/
theorem ColourSystem.entry_eq (hθ : TensorCat.IsRibbon θ) {f : FramedHom v w}
    (hc : f.NoCircles) {vb vt : List (C × Bool)} (s s' : ColourSystem f vb vt) :
    s.entry hθ = s'.entry hθ := by
  have _ := s.nonempty
  have _ := s'.nonempty
  refine eq_of_heq ((s.entry_heq hθ).trans (HEq.trans ?_ (s'.entry_heq hθ).symm))
  have e := real_wordHom f
  refine evalMat_apply_heq FramedHom.stacking hθ _ (by rw [e]; exact hc)
    (by rw [e]; exact s.admits) (by rw [e]; exact s'.admits) ?_ ?_
  · rw [← memberWord_map_fst, ← memberWord_map_fst, s.word_i, s'.word_i]
  · rw [← memberWord_map_fst, ← memberWord_map_fst, s.word_k, s'.word_k]

open Classical in
/-- The value of a class of framed tangles at two coloured words, in a ribbon category: the
entry of a colour system of the class for the two words; it is zero when there is no colour
system, that is, when the class does not admit the colours. -/
noncomputable def cval (hθ : TensorCat.IsRibbon θ) (f : FramedHom v w)
    (vb vt : List (C × Bool)) : listObj signedObj vb ⟶ listObj signedObj vt :=
  if h : Nonempty (ColourSystem f vb vt) then (Classical.choice h).entry hθ else 0

/-- The value of a class without closed components is the entry of any of its colour systems. -/
theorem cval_eq_entry (hθ : TensorCat.IsRibbon θ) {f : FramedHom v w} (hc : f.NoCircles)
    {vb vt : List (C × Bool)} (s : ColourSystem f vb vt) : f.cval hθ vb vt = s.entry hθ := by
  rw [cval, dif_pos ⟨s⟩]
  exact ColourSystem.entry_eq hθ hc _ s

/-! ### Existence of colour systems -/

/-- Two lists of pairs with the same first entries and the same second entries are equal. -/
private theorem eq_of_map_fst_of_map_snd {α β : Type*} {l l' : List (α × β)}
    (h₁ : l.map Prod.fst = l'.map Prod.fst) (h₂ : l.map Prod.snd = l'.map Prod.snd) : l = l' :=
  (List.zip_of_prod rfl rfl).trans
    ((congrArg₂ List.zip h₁ h₂).trans (List.zip_of_prod rfl rfl).symm)

omit [BraidedCategory C] in
/-- A member of a class with colours on its arcs gives a colour system for the coloured words of
its two lines: the family of the colours of the arcs, together with the unit object. -/
theorem nonempty_colourSystem_of_colWord {f : FramedHom v w} {a c : ℕ} {T : FramedTangleB a c}
    (hT : f.IsClassOf T) (col : Fin a → C) :
    Nonempty (ColourSystem f (T.toTangleB.colWord col false) (T.toTangleB.colWord col true)) := by
  let U : Mat_ C := ⟨Option (Fin a), fun o => o.elim (𝟙_ C) col⟩
  have hU : Nonempty U.ι := ⟨none⟩
  have hA : f.Admits ((T.toTangleB.colWord (some : Fin a → Option (Fin a)) false).map Prod.fst)
      ((T.toTangleB.colWord (some : Fin a → Option (Fin a)) true).map Prod.fst) :=
    ⟨a, c, T, hT, T.toTangleB.admits_colWord some⟩
  obtain ⟨i, hi⟩ := exists_memberColours_eq U hA.length_eq.1
  obtain ⟨k, hk⟩ := exists_memberColours_eq U hA.length_eq.2
  have key : ∀ top, ((T.toTangleB.colWord (some : Fin a → Option (Fin a)) top).map
      Prod.fst).map U.X = (T.toTangleB.colWord col top).map Prod.fst := by
    intro top
    have h := T.toTangleB.colWord_comp (some : Fin a → Option (Fin a)) U.X top
    have h' : U.X ∘ some = col := rfl
    rw [h'] at h
    rw [h, List.map_map, List.map_map]
    rfl
  refine ⟨⟨U, hU, i, k, (memberWord_eq_iff U).2 ⟨?_, ?_⟩, (memberWord_eq_iff U).2 ⟨?_, ?_⟩, ?_⟩⟩
  · rw [hi]
    exact key false
  · rw [TangleB.colWord_map_snd]
    exact hT.1.1.symm
  · rw [hk]
    exact key true
  · rw [TangleB.colWord_map_snd]
    exact hT.1.2.symm
  · rw [hi, hk]
    exact hA

omit [BraidedCategory C] in
/-- A class that admits the colours of two coloured words with its own sign words has a colour
system for them. -/
theorem nonempty_colourSystem {f : FramedHom v w} {vb vt : List (C × Bool)}
    (hf : f.Admits (vb.map Prod.fst) (vt.map Prod.fst)) (hv : vb.map Prod.snd = v)
    (hw : vt.map Prod.snd = w) : Nonempty (ColourSystem f vb vt) := by
  obtain ⟨a, c, T, hT, hA⟩ := hf
  obtain ⟨col, h₁, h₂⟩ := hA.exists_colWord
  have e₁ : T.toTangleB.colWord col false = vb :=
    eq_of_map_fst_of_map_snd h₁ ((T.toTangleB.colWord_map_snd col false).trans
      (hT.1.1.trans hv.symm))
  have e₂ : T.toTangleB.colWord col true = vt :=
    eq_of_map_fst_of_map_snd h₂ ((T.toTangleB.colWord_map_snd col true).trans
      (hT.1.2.trans hw.symm))
  rw [← e₁, ← e₂]
  exact nonempty_colourSystem_of_colWord hT col

/-! ### The value of a composite -/

/-- The morphism of the presented ribbon category with the class of a composite is the
composite of the morphisms with the classes of the factors. -/
theorem wordHom_comp {u : List Bool} (f : FramedHom u v) (g : FramedHom v w) :
    FT.wordHom (v := ofList u) (w := ofList w) (FramedHom.stacking.comp f g) =
      FT.wordHom (v := ofList u) (w := ofList v) f ≫
        FT.wordHom (v := ofList v) (w := ofList w) g :=
  FT.classFunctor_map_injective ((real_wordHom _).trans
    ((congrArg₂ (fun a b => FramedHom.stacking.comp a b) (real_wordHom f).symm
      (real_wordHom g).symm).trans (FramedHom.stacking.real_comp _ _).symm))

/-- The value of a composite of classes without closed components is the composite of the values
of the factors: the colours of the strings on the middle line are given by the coloured word in
the middle. -/
theorem cval_comp (hθ : TensorCat.IsRibbon θ) {u : List Bool} {f : FramedHom u v}
    {g : FramedHom v w} (hc : (FramedHom.stacking.comp f g).NoCircles)
    {vb vm vt : List (C × Bool)} (hf : f.Admits (vb.map Prod.fst) (vm.map Prod.fst))
    (hg : g.Admits (vm.map Prod.fst) (vt.map Prod.fst)) (hu : vb.map Prod.snd = u)
    (hv : vm.map Prod.snd = v) (hw : vt.map Prod.snd = w) :
    (FramedHom.stacking.comp f g).cval hθ vb vt = f.cval hθ vb vm ≫ g.cval hθ vm vt := by
  obtain ⟨hcf, hcg⟩ := FramedHom.stacking.noCircles_comp hc
  obtain ⟨⟨U, hU, i, k, hi, hk, hadm⟩⟩ :=
    nonempty_colourSystem ((FramedHom.stacking.admits_comp_iff f g).2 ⟨_, hf, hg⟩) hu hw
  obtain ⟨β, hβ₁, hβ₂⟩ := (FramedHom.stacking.admits_comp_iff f g).1 hadm
  obtain ⟨j, rfl⟩ := exists_memberColours_eq U (w := v) hβ₁.length_eq.2
  have hj : memberWord U v j = vm := by
    refine (memberWord_eq_iff U).2 ⟨?_, hv.symm⟩
    have a₁ := hβ₁.map U.X
    have a₂ := hβ₂.map U.X
    rw [← memberWord_map_fst, ← memberWord_map_fst, hi] at a₁
    rw [← memberWord_map_fst, ← memberWord_map_fst, hk] at a₂
    rw [← memberWord_map_fst]
    exact FramedHom.stacking.admits_comp_mid_unique hc a₁ a₂ hf hg
  rw [cval_eq_entry hθ hc ⟨U, hU, i, k, hi, hk, hadm⟩,
    cval_eq_entry hθ hcf ⟨U, hU, i, j, hi, hj, hβ₁⟩,
    cval_eq_entry hθ hcg ⟨U, hU, j, k, hj, hk, hβ₂⟩]
  have key : evalMat hθ U (FT.wordHom (v := ofList u) (w := ofList w)
        (FramedHom.stacking.comp f g)) i k =
      evalMat hθ U (FT.wordHom (v := ofList u) (w := ofList v) f) i j ≫
        evalMat hθ U (FT.wordHom (v := ofList v) (w := ofList w) g) j k := by
    rw [wordHom_comp]
    exact evalMat_comp_apply FramedHom.stacking hθ U _ _
      (by rw [real_wordHom, real_wordHom]; exact hc) (by rw [real_wordHom]; exact hβ₁)
      (by rw [real_wordHom]; exact hβ₂)
  refine (congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _) key).trans ?_
  simp only [ColourSystem.entry, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

/-- The value of a class that is a composite of two classes, without closed components, is the
composite of the values of the two classes. -/
theorem cval_of_isComp (hθ : TensorCat.IsRibbon θ) {u : List Bool} {f : FramedHom u v}
    {g : FramedHom v w} {h : FramedHom u w} (hfg : f.IsComp g h) (hc : h.NoCircles)
    {vb vm vt : List (C × Bool)} (hf : f.Admits (vb.map Prod.fst) (vm.map Prod.fst))
    (hg : g.Admits (vm.map Prod.fst) (vt.map Prod.fst)) (hu : vb.map Prod.snd = u)
    (hv : vm.map Prod.snd = v) (hw : vt.map Prod.snd = w) :
    h.cval hθ vb vt = f.cval hθ vb vm ≫ g.cval hθ vm vt := by
  obtain rfl := (FramedHom.stacking.isComp_iff f g h).1 hfg
  exact cval_comp hθ hc hf hg hu hv hw

end FramedHom

end TangleB
