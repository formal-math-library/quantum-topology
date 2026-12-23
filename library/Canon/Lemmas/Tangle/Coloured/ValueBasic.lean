import Canon.Lemmas.Tangle.Coloured.Value
import Canon.Lemmas.Tangle.Ribbon.TwistClass

/-!
# The values of vertical strands, of a twisted strand and of a crossing

Let `C` be a ribbon category. The value `TangleB.FramedHom.cval` of a coloured class of framed
tangles is computed here for the classes of three kinds of tangles:

* `TangleB.FramedHom.cval_of_isClassOf_strands`: the class of vertical strands has the identity
  as value;
* `TangleB.FramedHom.cval_of_isClassOf_twistPt`: the class of the twist of a strand, a vertical
  strand whose framing makes one full turn, has the component of the ribbon structure as value;
* `TangleB.FramedHom.cval_of_isClassOf_crossing_true`,
  `TangleB.FramedHom.cval_of_isClassOf_crossing_false`: the class of a crossing of two strands has
  the braiding, or its inverse, between the right unitors as value.

The classes are given by one of their members, so that the statements apply to the class of any
tangle that is isotopic to the standard one.
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat
attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon

namespace TangleB

namespace FramedHom

open RibbonCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {v w : List Bool}

/-- The entry of a colour system of the class of a morphism of the presented ribbon category is
the entry of the matrix of that morphism, up to the identification of the objects. -/
theorem ColourSystem.entry_heq_evalMat (hθ : TensorCat.IsRibbon θ) {f : FramedHom v w}
    {vb vt : List (C × Bool)} (s : ColourSystem f vb vt) (m : ofList v ⟶ ofList w)
    (hm : FramedHom.stacking.real m = f) : HEq (s.entry hθ) (evalMat hθ s.U m s.i s.k) := by
  subst hm
  have e : FT.wordHom (v := ofList v) (w := ofList w) (FramedHom.stacking.real m) = m :=
    FT.wordHom_classFunctor_map m
  exact (s.entry_heq hθ).trans (heq_of_eq (congrArg (fun m' => evalMat hθ s.U m' s.i s.k) e))

/-! ### Vertical strands -/

/-- The value of the class of vertical strands, with the same colours on the two lines, is the
identity. -/
theorem cval_strands (hθ : TensorCat.IsRibbon θ) (vb : List (C × Bool)) :
    (strands (vb.map Prod.snd)).cval hθ vb vb = 𝟙 _ := by
  have hn : Nonempty C := ⟨𝟙_ C⟩
  have hc : (strands (vb.map Prod.snd)).NoCircles := ⟨_, _, isClassOf_mk _ _⟩
  have hadm : (strands (vb.map Prod.snd)).Admits (vb.map Prod.fst) (vb.map Prod.fst) :=
    (admits_strands_iff _).2 ⟨rfl, by simp⟩
  obtain ⟨s⟩ := nonempty_colourSystem hadm rfl rfl
  have _ := s.nonempty
  rw [cval_eq_entry hθ hc s]
  refine eq_of_heq ((s.entry_heq_evalMat hθ (𝟙 _) (FramedHom.stacking.real_id _)).trans ?_)
  have hik : s.i = s.k := memberColours_injective s.U _ ((admits_strands_iff _).1 s.admits).1
  rw [evalMat_id, ← hik, Mat_.id_apply_self]
  exact congr_arg_heq (fun A : C => 𝟙 A) ((listObj_X_eq_listObj_memberWord s.U _ s.i).trans
    (congrArg (listObj signedObj) s.word_i))

/-- **The value of vertical strands.** A class of framed tangles that has a member in common
with the class of vertical strands has the identity as value, for the same colours on the two
lines. -/
theorem cval_of_isClassOf_strands (hθ : TensorCat.IsRibbon θ) {f : FramedHom v w} {a c : ℕ}
    {T : FramedTangleB a c} (hf : f.IsClassOf T) {u : List Bool}
    (hT : (strands u).IsClassOf T) (vb : List (C × Bool)) (hvb : vb.map Prod.snd = u) :
    f.cval hθ vb vb = 𝟙 _ := by
  obtain rfl : v = u := hf.1.1.symm.trans hT.1.1
  obtain rfl : w = v := hf.1.2.symm.trans hT.1.2
  obtain rfl := hf.eq hT
  subst hvb
  exact cval_strands hθ vb

/-! ### The twist of a strand -/

/-- The class of the twist of a strand admits exactly one colour, the same on the two lines. -/
theorem admits_real_twistPt {S : Type*} [Nonempty S] (d : Bool) {α β : List S} :
    (FramedHom.stacking.real ((twistPt d).hom : ofList [d] ⟶ ofList [d]) :
        FramedHom [d] [d]).Admits α β ↔ α = β ∧ α.length = 1 := by
  obtain ⟨V, hV, hF⟩ := FramedTangleB.exists_turningFrame d (if true = d then 1 else -1)
  have h : (FramedHom.stacking.real ((twistPt d).hom : ofList [d] ⟶ ofList [d]) :
      FramedHom [d] [d]).IsClassOf V := FramedHom.stacking.isClassOf_real_curlR true d hV hF
  refine h.admits_iff.trans ?_
  rw [hV]
  exact TangleB.admits_strands_iff [d]

/-- The class of the twist of a strand has no closed component. -/
theorem noCircles_real_twistPt (d : Bool) :
    (FramedHom.stacking.real ((twistPt d).hom : ofList [d] ⟶ ofList [d]) :
        FramedHom [d] [d]).NoCircles := by
  obtain ⟨V, hV, hF⟩ := FramedTangleB.exists_turningFrame d (if true = d then 1 else -1)
  exact ⟨1, V, FramedHom.stacking.isClassOf_real_curlR true d hV hF⟩

/-- The diagonal entries of the matrix of the twist of a strand are the components of the
ribbon structure. -/
theorem evalMat_twistPt_apply_self (hθ : TensorCat.IsRibbon θ) (U : Mat_ C) (d : Bool)
    (i : (listObj (valuationObj U) [d]).ι) :
    evalMat hθ U ((twistPt d).hom : ofList [d] ⟶ ofList [d]) i i =
      θ.hom.app ((listObj (valuationObj U) [d]).X i) := by
  rw [evalMat_twistPt, Mat_.twist_hom_app]
  exact Mat_.mono_apply_self (M := listObj (valuationObj U) [d])
    (N := listObj (valuationObj U) [d]) id _ i

/-- The value of the class of the twist of a strand of sign `d` and colour `X` is the component
of the ribbon structure at the object of the coloured word. -/
theorem cval_real_twistPt (hθ : TensorCat.IsRibbon θ) (X : C) (d : Bool) :
    (FramedHom.stacking.real ((twistPt d).hom : ofList [d] ⟶ ofList [d]) :
        FramedHom [d] [d]).cval hθ [(X, d)] [(X, d)] = θ.hom.app (listObj signedObj [(X, d)]) := by
  have hn : Nonempty C := ⟨𝟙_ C⟩
  obtain ⟨s⟩ := nonempty_colourSystem (vb := [(X, d)]) (vt := [(X, d)])
    ((admits_real_twistPt d).2 ⟨rfl, rfl⟩) rfl rfl
  have _ := s.nonempty
  rw [cval_eq_entry hθ (noCircles_real_twistPt d) s]
  refine eq_of_heq ((s.entry_heq_evalMat hθ _ rfl).trans ?_)
  have hik : s.i = s.k := memberColours_injective s.U _ ((admits_real_twistPt d).1 s.admits).1
  have key : HEq (evalMat hθ s.U ((twistPt d).hom : ofList [d] ⟶ ofList [d]) s.i s.k)
      (evalMat hθ s.U ((twistPt d).hom : ofList [d] ⟶ ofList [d]) s.i s.i) := by
    rw [← hik]
  refine key.trans ((heq_of_eq (evalMat_twistPt_apply_self hθ s.U d s.i)).trans ?_)
  exact congr_arg_heq (fun A : C => θ.hom.app A) ((listObj_X_eq_listObj_memberWord s.U _ s.i).trans
    (congrArg (listObj signedObj) s.word_i))

/-- **The value of a twisted strand.** A class of framed tangles that has a member in common
with the class of the twist of a strand of sign `d` has the component of the ribbon structure as
value, at the colour `X` on the two lines. -/
theorem cval_of_isClassOf_twistPt (hθ : TensorCat.IsRibbon θ) {f : FramedHom v w} {a c : ℕ}
    {T : FramedTangleB a c} (hf : f.IsClassOf T) {d : Bool}
    (hT : (FramedHom.stacking.real ((twistPt d).hom : ofList [d] ⟶ ofList [d]) :
      FramedHom [d] [d]).IsClassOf T)
    (X : C) : f.cval hθ [(X, d)] [(X, d)] = θ.hom.app (listObj signedObj [(X, d)]) := by
  obtain rfl : v = [d] := hf.1.1.symm.trans hT.1.1
  obtain rfl : w = [d] := hf.1.2.symm.trans hT.1.2
  obtain rfl := hf.eq hT
  exact cval_real_twistPt hθ X d

/-! ### Crossings -/

omit [BraidedCategory C] in
/-- The object of a letter with a chosen member whose coloured letter is `(X, s)` is the object
of the colour `X` with the sign `s`. -/
theorem valuationObj_X_eq_signedObj (U : Mat_ C) {s : Bool} {x : (valuationObj U s).ι} {X : C}
    (h : U.X (letterColour U ⟨s, x⟩) = X) : (valuationObj U s).X x = signedObj (X, s) := by
  subst h
  exact letterObj_valuationObj U ⟨s, x⟩

/-- The value of the class of a crossing of a strand of sign `s` and colour `X` with a strand of
sign `t` and colour `Y`, as a heterogeneous equality for the two kinds of crossings. -/
theorem cval_crossing_heq (hθ : TensorCat.IsRibbon θ) (p s t : Bool) (X Y : C) :
    HEq ((crossing p s t).cval hθ [(X, s), (Y, t)] [(Y, t), (X, s)])
      (if p then signedObj (X, s) ◁ (ρ_ (signedObj (Y, t))).hom ≫
          (β_ (signedObj (X, s)) (signedObj (Y, t))).hom ≫
            signedObj (Y, t) ◁ (ρ_ (signedObj (X, s))).inv
        else signedObj (X, s) ◁ (ρ_ (signedObj (Y, t))).hom ≫
          (β_ (signedObj (Y, t)) (signedObj (X, s))).inv ≫
            signedObj (Y, t) ◁ (ρ_ (signedObj (X, s))).inv) := by
  have hn : Nonempty C := ⟨𝟙_ C⟩
  have hc : (crossing p s t).NoCircles := ⟨_, _, isClassOf_mk _ _⟩
  have hadm : (crossing p s t).Admits ([(X, s), (Y, t)].map Prod.fst)
      ([(Y, t), (X, s)].map Prod.fst) :=
    (admits_genClass_iff (Gen.box (S := sig) (p, s, t))).2 ⟨X, Y, rfl, rfl⟩
  obtain ⟨σ⟩ := nonempty_colourSystem hadm rfl rfl
  rw [cval_eq_entry hθ hc σ]
  obtain ⟨U, hU, i, k, hi, hk, hA⟩ := σ
  refine (ColourSystem.entry_heq_evalMat hθ ⟨U, hU, i, k, hi, hk, hA⟩
    (RibbonCat.proj.map (genHom (Gen.box (S := sig) (p, s, t))))
    (FramedHom.stacking.eval_cross p s t)).trans ?_
  show HEq (evalMat hθ U (RibbonCat.proj.map (genHom (Gen.box (S := sig) (p, s, t))) :
    ofList [s, t] ⟶ ofList [t, s]) i k) _
  have hg := (admits_genClass_iff (Gen.box (S := sig) (p, s, t))).1 hA
  obtain ⟨x, y, ⟨⟩⟩ := i
  obtain ⟨y₂, x₂, ⟨⟩⟩ := k
  obtain ⟨a, b, h₁, h₂⟩ := hg
  have hx : x = x₂ := letterColour_injective U s
    ((List.cons.inj h₁).1.trans (List.cons.inj (List.cons.inj h₂).2).1.symm)
  have hy : y = y₂ := letterColour_injective U t
    ((List.cons.inj (List.cons.inj h₁).2).1.trans (List.cons.inj h₂).1.symm)
  subst hx hy
  have eA : (valuationObj U s).X x = signedObj (X, s) :=
    valuationObj_X_eq_signedObj U (congrArg Prod.fst (List.cons.inj hi).1)
  have eB : (valuationObj U t).X y = signedObj (Y, t) :=
    valuationObj_X_eq_signedObj U (congrArg Prod.fst (List.cons.inj (List.cons.inj hi).2).1)
  have e := congrFun (congrFun (evalMat_genHom U hθ (Gen.box (S := sig) (p, s, t)))
    (x, y, PUnit.unit)) (y, x, PUnit.unit)
  refine (heq_of_eq e).trans ?_
  cases p
  · exact (heq_of_eq (Mat_.crossing_inv_apply_self (valuationObj U s) (valuationObj U t)
      x y)).trans (crossing_inv_heq eA eB)
  · exact (heq_of_eq (Mat_.crossing_hom_apply_self (valuationObj U s) (valuationObj U t)
      x y)).trans (crossing_hom_heq eA eB)

/-- A class of framed tangles with the standard crossing as a member is the class of the
crossing. -/
theorem heq_crossing_of_isClassOf {f : FramedHom v w} {p s t : Bool}
    (hf : f.IsClassOf (FramedTangleB.crossing p (!s) (!t))) :
    v = [s, t] ∧ w = [t, s] ∧ HEq f (crossing p s t) := by
  have hcl : (crossing p s t).IsClassOf (FramedTangleB.crossing p (!s) (!t)) := isClassOf_mk _ _
  obtain rfl : v = [s, t] := hf.1.1.symm.trans hcl.1.1
  obtain rfl : w = [t, s] := hf.1.2.symm.trans hcl.1.2
  exact ⟨rfl, rfl, heq_of_eq (hf.eq hcl)⟩

/-- **The value of a positive crossing.** A class of framed tangles that has as a member the
crossing of a strand of sign `s` with a strand of sign `t` in which the strand from the bottom
left is in front has the braiding as value, between the right unitors, at the colours `X` of the
first strand and `Y` of the second. -/
theorem cval_of_isClassOf_crossing_true (hθ : TensorCat.IsRibbon θ) {f : FramedHom v w}
    {s t : Bool} (hf : f.IsClassOf (FramedTangleB.crossing true (!s) (!t))) (X Y : C) :
    f.cval hθ [(X, s), (Y, t)] [(Y, t), (X, s)] =
      signedObj (X, s) ◁ (ρ_ (signedObj (Y, t))).hom ≫
        (β_ (signedObj (X, s)) (signedObj (Y, t))).hom ≫
          signedObj (Y, t) ◁ (ρ_ (signedObj (X, s))).inv := by
  obtain ⟨rfl, rfl, h⟩ := heq_crossing_of_isClassOf hf
  obtain rfl := eq_of_heq h
  exact eq_of_heq (cval_crossing_heq hθ true s t X Y)

/-- **The value of a negative crossing.** A class of framed tangles that has as a member the
crossing of a strand of sign `s` with a strand of sign `t` in which the strand from the bottom
left is behind has the inverse braiding as value, between the right unitors, at the colours `X`
of the first strand and `Y` of the second. -/
theorem cval_of_isClassOf_crossing_false (hθ : TensorCat.IsRibbon θ) {f : FramedHom v w}
    {s t : Bool} (hf : f.IsClassOf (FramedTangleB.crossing false (!s) (!t))) (X Y : C) :
    f.cval hθ [(X, s), (Y, t)] [(Y, t), (X, s)] =
      signedObj (X, s) ◁ (ρ_ (signedObj (Y, t))).hom ≫
        (β_ (signedObj (Y, t)) (signedObj (X, s))).inv ≫
          signedObj (Y, t) ◁ (ρ_ (signedObj (X, s))).inv := by
  obtain ⟨rfl, rfl, h⟩ := heq_crossing_of_isClassOf hf
  obtain rfl := eq_of_heq h
  exact eq_of_heq (cval_crossing_heq hθ false s t X Y)

end FramedHom

end TangleB
