import Canon.Lemmas.Tangle.Coloured.ValueBasic
import Canon.Lemmas.Tangle.Coloured.ValueCup
import Canon.Lemmas.Tangle.Coloured.ValueSlab

/-!
# The rules that fix the value of a coloured class of framed tangles

The values in a ribbon category of the coloured vertical strands, crossings, cups and caps, with
the rules for stacking and juxtaposition, fix the value of every coloured class of framed tangles
without closed components.  This says what the functor from coloured framed tangles does without
the presentation of the category of framed tangles by which it is constructed.

* `TangleB.FramedHom.IsValueRule`: a relation between coloured classes and morphisms is closed
  under the rules.
* `TangleB.FramedHom.HasValue`: a morphism is obtained by the rules.
* `TangleB.FramedHom.existsUnique_hasValue`: the morphism so obtained exists and is unique; it is
  `TangleB.FramedHom.cval`.
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat

namespace TangleB

namespace FramedHom

open RibbonCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] [RightRigidCategory C] [BraidedCategory C]

/-- The relation `P` between coloured classes of framed tangles and morphisms is closed under
the rules of the functor from coloured framed tangles: vertical strands give the identity, a
crossing whose first strand is in front the braiding and the opposite crossing the inverse
braiding, cups and caps the coevaluation and evaluation of the dual pair of their colour, twisted
by `θ` in the backward direction, stacking the composite and juxtaposition the tensor product. -/
def IsValueRule (θ : 𝟭 C ≅ 𝟭 C)
    (P : ∀ {v w : List Bool}, FramedHom v w → ∀ vb vt : List (C × Bool),
      (listObj signedObj vb ⟶ listObj signedObj vt) → Prop) : Prop :=
  (∀ vb : List (C × Bool), P (strands (vb.map Prod.snd)) vb vb (𝟙 _)) ∧
  (∀ (s t : Bool) (X Y : C), P (crossing true s t) [(X, s), (Y, t)] [(Y, t), (X, s)]
    (signedObj (X, s) ◁ (ρ_ (signedObj (Y, t))).hom ≫
      (β_ (signedObj (X, s)) (signedObj (Y, t))).hom ≫
        signedObj (Y, t) ◁ (ρ_ (signedObj (X, s))).inv)) ∧
  (∀ (s t : Bool) (X Y : C), P (crossing false s t) [(X, s), (Y, t)] [(Y, t), (X, s)]
    (signedObj (X, s) ◁ (ρ_ (signedObj (Y, t))).hom ≫
      (β_ (signedObj (Y, t)) (signedObj (X, s))).inv ≫
        signedObj (Y, t) ◁ (ρ_ (signedObj (X, s))).inv)) ∧
  (∀ X : C, P (cup true) [] [(X, true), (X, false)]
    (η_ X (Xᘁ : C) ≫ X ◁ (ρ_ (Xᘁ : C)).inv)) ∧
  (∀ X : C, P (cup false) [] [(X, false), (X, true)]
    ((TensorCat.twistedPairing θ X).coevaluation' ≫ (Xᘁ : C) ◁ (ρ_ X).inv)) ∧
  (∀ X : C, P (cap true) [(X, false), (X, true)] []
    ((Xᘁ : C) ◁ (ρ_ X).hom ≫ ε_ X (Xᘁ : C))) ∧
  (∀ X : C, P (cap false) [(X, true), (X, false)] []
    (X ◁ (ρ_ (Xᘁ : C)).hom ≫ (TensorCat.twistedPairing θ X).evaluation')) ∧
  (∀ {u v w : List Bool} (f : FramedHom u v) (g : FramedHom v w) (h : FramedHom u w)
    (vb vm vt : List (C × Bool)) (a : listObj signedObj vb ⟶ listObj signedObj vm)
    (b : listObj signedObj vm ⟶ listObj signedObj vt),
    f.IsComp g h → P f vb vm a → P g vm vt b → P h vb vt (a ≫ b)) ∧
  ∀ {u v w z : List Bool} (f : FramedHom u v) (g : FramedHom w z)
    (h : FramedHom (u ++ w) (v ++ z)) (vb vt vb' vt' : List (C × Bool))
    (a : listObj signedObj vb ⟶ listObj signedObj vt)
    (b : listObj signedObj vb' ⟶ listObj signedObj vt'),
    f.IsTensor g h → P f vb vt a → P g vb' vt' b →
      P h (vb ++ vb') (vt ++ vt')
        ((appIso signedObj vb vb').hom ≫ (a ⊗ₘ b) ≫ (appIso signedObj vt vt').inv)

/-- The morphism `φ` is obtained from the rules as a value of the class `f` at the coloured
words `vb` and `vt`. -/
def HasValue (θ : 𝟭 C ≅ 𝟭 C) {v w : List Bool} (f : FramedHom v w)
    (vb vt : List (C × Bool)) (φ : listObj signedObj vb ⟶ listObj signedObj vt) : Prop :=
  ∀ P : (∀ {v w : List Bool}, FramedHom v w → ∀ vb vt : List (C × Bool),
      (listObj signedObj vb ⟶ listObj signedObj vt) → Prop),
    IsValueRule θ P → P f vb vt φ

variable {θ : 𝟭 C ≅ 𝟭 C}

/-- A coloured word is determined by its colours and its signs. -/
theorem eq_of_map_fst_snd {α β : Type*} {l l' : List (α × β)} {a : List α} {b : List β}
    (h₁ : l.map Prod.fst = a) (h₂ : l.map Prod.snd = b) (h₁' : l'.map Prod.fst = a)
    (h₂' : l'.map Prod.snd = b) : l = l' :=
  (List.zip_of_prod h₁ h₂).trans (List.zip_of_prod h₁' h₂').symm

/-- Colours and signs of equal number form a coloured word. -/
theorem exists_coloured {α β : Type*} (a : List α) (b : List β) (h : a.length = b.length) :
    ∃ l : List (α × β), l.map Prod.fst = a ∧ l.map Prod.snd = b :=
  ⟨a.zip b, List.map_fst_zip h.le, List.map_snd_zip h.ge⟩

/-- The colours that a generator admits are as many as the letters of its words. -/
theorem length_eq_of_genAdmits {S : Type*} {g : Gen sig} {α β : List S} (h : GenAdmits g α β) :
    α.length = g.dom.length ∧ β.length = g.cod.length := by
  rcases g with g | s | s
  · obtain ⟨x, y, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  · obtain ⟨x, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  · obtain ⟨x, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩

/-- What is obtained by the rules is admitted and, without closed components, is the value. -/
theorem HasValue.eq_cval (hθ : TensorCat.IsRibbon θ) {v w : List Bool} {f : FramedHom v w}
    (hc : f.NoCircles) {vb vt : List (C × Bool)}
    {φ : listObj signedObj vb ⟶ listObj signedObj vt} (h : HasValue θ f vb vt φ) :
    φ = f.cval hθ vb vt := by
  have hn : Nonempty C := ⟨𝟙_ C⟩
  refine (h (fun {v w} f vb vt φ => (vb.map Prod.snd = v ∧ vt.map Prod.snd = w ∧
    f.Admits (vb.map Prod.fst) (vt.map Prod.fst)) ∧ (f.NoCircles → φ = f.cval hθ vb vt))
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩).2 hc
  · exact fun vb => ⟨⟨rfl, rfl, admits_strands_map vb⟩, fun _ => (cval_strands hθ vb).symm⟩
  · exact fun s t X Y => ⟨⟨rfl, rfl, (isClassOf_mk _ _).admits_iff.trans
      (TangleB.admits_crossing_iff true (!s) (!t)) |>.2 ⟨X, Y, rfl, rfl⟩⟩,
      fun _ => (cval_of_isClassOf_crossing_true hθ (isClassOf_mk _ _) X Y).symm⟩
  · exact fun s t X Y => ⟨⟨rfl, rfl, (isClassOf_mk _ _).admits_iff.trans
      (TangleB.admits_crossing_iff false (!s) (!t)) |>.2 ⟨X, Y, rfl, rfl⟩⟩,
      fun _ => (cval_of_isClassOf_crossing_false hθ (isClassOf_mk _ _) X Y).symm⟩
  · exact fun X => ⟨⟨rfl, rfl, (admits_genClass_iff (.cup true)).2 ⟨X, rfl, rfl⟩⟩,
      fun _ => (cval_cup hθ true X).symm⟩
  · exact fun X => ⟨⟨rfl, rfl, (admits_genClass_iff (.cup false)).2 ⟨X, rfl, rfl⟩⟩,
      fun _ => (cval_cup hθ false X).symm⟩
  · exact fun X => ⟨⟨rfl, rfl, (admits_genClass_iff (.cap true)).2 ⟨X, rfl, rfl⟩⟩,
      fun _ => (cval_cap hθ true X).symm⟩
  · exact fun X => ⟨⟨rfl, rfl, (admits_genClass_iff (.cap false)).2 ⟨X, rfl, rfl⟩⟩,
      fun _ => (cval_cap hθ false X).symm⟩
  · intro u v w f g h vb vm vt a b hh ha hb
    obtain rfl := (FramedHom.stacking.isComp_iff f g h).1 hh
    refine ⟨⟨ha.1.1, hb.1.2.1, (FramedHom.stacking.admits_comp_iff f g).2
      ⟨_, ha.1.2.2, hb.1.2.2⟩⟩, fun hc => ?_⟩
    obtain ⟨h1, h2⟩ := FramedHom.stacking.noCircles_comp hc
    rw [cval_comp hθ hc ha.1.2.2 hb.1.2.2 ha.1.1 ha.1.2.1 hb.1.2.1, ← ha.2 h1, ← hb.2 h2]
  · intro u v w z f g h vb vt vb' vt' a b hh ha hb
    obtain rfl := (FramedHom.stacking.isTensor_iff f g h).1 hh
    refine ⟨⟨?_, ?_, ?_⟩, fun hc => ?_⟩
    · rw [List.map_append, ha.1.1, hb.1.1]
    · rw [List.map_append, ha.1.2.1, hb.1.2.1]
    · rw [List.map_append, List.map_append]
      exact (FramedHom.stacking.admits_tensor_iff f g).2
        ⟨_, _, _, _, rfl, rfl, ha.1.2.2, hb.1.2.2⟩
    · obtain ⟨h1, h2⟩ := FramedHom.stacking.noCircles_tensor hc
      rw [cval_tensor hθ hc ha.1.2.2 hb.1.2.2 ha.1.1 ha.1.2.1 hb.1.1 hb.1.2.1, ← ha.2 h1,
        ← hb.2 h2]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Vertical strands have the identity as a value by the rules. -/
theorem hasValue_strands (θ : 𝟭 C ≅ 𝟭 C) {w : List Bool} (vb : List (C × Bool))
    (hw : vb.map Prod.snd = w) : HasValue θ (strands w) vb vb (𝟙 _) := by
  subst hw
  exact fun P hP => hP.1 vb

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The values by the rules of two classes compose. -/
theorem HasValue.comp {u v w : List Bool} {f : FramedHom u v} {g : FramedHom v w}
    {vb vm vt : List (C × Bool)} {a : listObj signedObj vb ⟶ listObj signedObj vm}
    {b : listObj signedObj vm ⟶ listObj signedObj vt} (ha : HasValue θ f vb vm a)
    (hb : HasValue θ g vm vt b) : HasValue θ (FramedHom.stacking.comp f g) vb vt (a ≫ b) :=
  fun P hP => hP.2.2.2.2.2.2.2.1 f g _ vb vm vt a b ((FramedHom.stacking.isComp_iff f g _).2 rfl)
    (ha P hP) (hb P hP)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The values by the rules of two classes side by side. -/
theorem HasValue.tensor {u v w z : List Bool} {f : FramedHom u v} {g : FramedHom w z}
    {vb vt vb' vt' : List (C × Bool)} {a : listObj signedObj vb ⟶ listObj signedObj vt}
    {b : listObj signedObj vb' ⟶ listObj signedObj vt'} (ha : HasValue θ f vb vt a)
    (hb : HasValue θ g vb' vt' b) :
    HasValue θ (FramedHom.stacking.tensor f g) (vb ++ vb') (vt ++ vt')
      ((appIso signedObj vb vb').hom ≫ (a ⊗ₘ b) ≫ (appIso signedObj vt vt').inv) :=
  fun P hP => hP.2.2.2.2.2.2.2.2 f g _ vb vt vb' vt' a b
    ((FramedHom.stacking.isTensor_iff f g _).2 rfl) (ha P hP) (hb P hP)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The class of a generator has a value by the rules at the colours that it admits. -/
theorem exists_hasValue_genClass (θ : 𝟭 C ≅ 𝟭 C) (g : Gen sig) {vb vt : List (C × Bool)}
    (hA : GenAdmits g (vb.map Prod.fst) (vt.map Prod.fst)) (hb : vb.map Prod.snd = g.dom)
    (ht : vt.map Prod.snd = g.cod) : ∃ φ, HasValue θ (genClass g) vb vt φ := by
  rcases g with ⟨p, s, t⟩ | s | s
  · obtain ⟨X, Y, hX, hY⟩ := hA
    obtain rfl : vb = [(X, s), (Y, t)] := eq_of_map_fst_snd hX hb rfl rfl
    obtain rfl : vt = [(Y, t), (X, s)] := eq_of_map_fst_snd hY ht rfl rfl
    cases p
    · exact ⟨_, fun P hP => hP.2.2.1 s t X Y⟩
    · exact ⟨_, fun P hP => hP.2.1 s t X Y⟩
  · obtain ⟨X, hX, hY⟩ := hA
    obtain rfl : vb = [] := eq_of_map_fst_snd hX hb rfl rfl
    obtain rfl : vt = [(X, s), (X, !s)] := eq_of_map_fst_snd hY ht rfl rfl
    cases s
    · exact ⟨_, fun P hP => hP.2.2.2.2.1 X⟩
    · exact ⟨_, fun P hP => hP.2.2.2.1 X⟩
  · obtain ⟨X, hX, hY⟩ := hA
    obtain rfl : vb = [(X, !s), (X, s)] := eq_of_map_fst_snd hX hb rfl rfl
    obtain rfl : vt = [] := eq_of_map_fst_snd hY ht rfl rfl
    cases s
    · exact ⟨_, fun P hP => hP.2.2.2.2.2.2.1 X⟩
    · exact ⟨_, fun P hP => hP.2.2.2.2.2.1 X⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Every class has a value by the rules at the colours that it admits. -/
theorem exists_hasValue (θ : 𝟭 C ≅ 𝟭 C) {v w : List Bool} (f : FramedHom v w)
    {vb vt : List (C × Bool)} (hA : f.Admits (vb.map Prod.fst) (vt.map Prod.fst))
    (hv : vb.map Prod.snd = v) (hw : vt.map Prod.snd = w) :
    ∃ φ, HasValue θ f vb vt φ := by
  have hn : Nonempty C := ⟨𝟙_ C⟩
  obtain ⟨W, h, rfl⟩ := FramedHom.stacking.exists_wordClass_eq f
  induction W generalizing v vb with
  | nil =>
    obtain rfl : v = w := h
    obtain ⟨e, -⟩ := (admits_strands_iff v).1 hA
    obtain rfl : vt = vb := eq_of_map_fst_snd e.symm (hw.trans hv.symm) rfl rfl
    subst hv
    exact ⟨_, fun P hP => hP.1 vt⟩
  | cons s W ih =>
    obtain ⟨rfl, h'⟩ := h
    obtain ⟨β, hs, hW⟩ := (FramedHom.stacking.admits_comp_iff _ _).1 hA
    obtain ⟨l, m, m', r, e1, e2, hl, hr, hg⟩ :=
      (admits_slabClass_iff FramedHom.stacking s).1
        (show (FramedHom.stacking.slabClass s).Admits _ _ from hs)
    subst e2
    obtain ⟨Lc, hLf, hLs⟩ := exists_coloured l s.left hl
    obtain ⟨Rc, hRf, hRs⟩ := exists_coloured r s.right hr
    obtain ⟨Mc, hMf, hMs⟩ := exists_coloured m s.gen.dom (length_eq_of_genAdmits hg).1
    obtain ⟨Mc', hMf', hMs'⟩ := exists_coloured m' s.gen.cod (length_eq_of_genAdmits hg).2
    obtain rfl : vb = Lc ++ (Mc ++ Rc) := eq_of_map_fst_snd e1 hv
      (by simp only [List.map_append, hLf, hRf, hMf])
      (by simp only [List.map_append, hLs, hRs, hMs]; rfl)
    obtain ⟨a, ha⟩ := ih (v := s.tgt) (vb := Lc ++ (Mc' ++ Rc))
      (by simp only [List.map_append, hLs, hRs, hMs']; rfl) h'
      (by simp only [List.map_append, hLf, hRf, hMf']; exact hW)
    obtain ⟨q, hq⟩ := exists_hasValue_genClass θ s.gen (vb := Mc) (vt := Mc')
      (by rw [hMf, hMf']; exact hg) hMs hMs'
    exact ⟨_, HasValue.comp ((hasValue_strands θ Lc hLs).tensor
      (hq.tensor (hasValue_strands θ Rc hRs))) ha⟩

/-- A class without closed components has, at colours that it admits, one and only one value by
the rules. -/
theorem existsUnique_hasValue (hθ : TensorCat.IsRibbon θ) {v w : List Bool} {f : FramedHom v w}
    (hc : f.NoCircles) {vb vt : List (C × Bool)}
    (hA : f.Admits (vb.map Prod.fst) (vt.map Prod.fst))
    (hv : vb.map Prod.snd = v) (hw : vt.map Prod.snd = w) :
    ∃! φ, HasValue θ f vb vt φ := by
  obtain ⟨φ, hφ⟩ := exists_hasValue θ f hA hv hw
  exact ⟨φ, hφ, fun ψ hψ => (hψ.eq_cval hθ hc).trans (hφ.eq_cval hθ hc).symm⟩

/-- The value by the rules is the value of the class. -/
theorem hasValue_cval (hθ : TensorCat.IsRibbon θ) {v w : List Bool} {f : FramedHom v w}
    (hc : f.NoCircles) {vb vt : List (C × Bool)}
    (hA : f.Admits (vb.map Prod.fst) (vt.map Prod.fst))
    (hv : vb.map Prod.snd = v) (hw : vt.map Prod.snd = w) :
    HasValue θ f vb vt (f.cval hθ vb vt) := by
  obtain ⟨φ, hφ⟩ := exists_hasValue θ f hA hv hw
  rwa [← hφ.eq_cval hθ hc]

end FramedHom

end TangleB
