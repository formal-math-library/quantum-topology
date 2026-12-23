import Canon.Lemmas.Tangle.Coloured.Value

/-!
# The value of a tensor product of coloured classes of framed tangles

The value of a tensor product of two classes of framed tangles without closed components, at the
concatenations of the coloured words of the two classes, is the tensor product of the values of
the two classes, between the comparison isomorphisms of the list tensor products
(`TangleB.FramedHom.cval_tensor`, `TangleB.FramedHom.cval_of_isTensor`).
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
  {u v x y : List Bool}

/-- The morphism of the presented ribbon category with the class of a tensor product is the
tensor product of the morphisms with the classes of the factors. -/
theorem wordHom_tensor (f : FramedHom u v) (g : FramedHom x y) :
    FT.wordHom (v := ofList (u ++ x)) (w := ofList (v ++ y)) (FramedHom.stacking.tensor f g) =
      (FT.wordHom (v := ofList u) (w := ofList v) f ⊗ₘ
        FT.wordHom (v := ofList x) (w := ofList y) g : ofList (u ++ x) ⟶ ofList (v ++ y)) :=
  FT.classFunctor_map_injective ((real_wordHom _).trans
    ((congrArg₂ (fun a b => FramedHom.stacking.tensor a b) (real_wordHom f).symm
      (real_wordHom g).symm).trans (FramedHom.stacking.real_tensorHom _ _).symm))

omit [BraidedCategory C] in
/-- Two coloured words with the same sign words have the same length. -/
private theorem length_eq_of_map_snd {U : Mat_ C} {w : List Bool}
    (i : (listObj (valuationObj U) w).ι) {vb : List (C × Bool)} (h : vb.map Prod.snd = w) :
    (memberWord U w i).length = vb.length := by
  have e := congrArg List.length ((memberWord_map_snd U w i).trans h.symm)
  rwa [List.length_map, List.length_map] at e

/-- The value of a tensor product of classes without closed components, at the concatenations of
the coloured words of the factors, is the tensor product of the values of the factors, between
the comparison isomorphisms of the list tensor products. -/
theorem cval_tensor (hθ : TensorCat.IsRibbon θ) {f : FramedHom u v} {g : FramedHom x y}
    (hc : (FramedHom.stacking.tensor f g).NoCircles) {vb vt vb' vt' : List (C × Bool)}
    (hf : f.Admits (vb.map Prod.fst) (vt.map Prod.fst))
    (hg : g.Admits (vb'.map Prod.fst) (vt'.map Prod.fst)) (hu : vb.map Prod.snd = u)
    (hv : vt.map Prod.snd = v) (hx : vb'.map Prod.snd = x) (hy : vt'.map Prod.snd = y) :
    (FramedHom.stacking.tensor f g).cval hθ (vb ++ vb') (vt ++ vt') =
      (appIso signedObj vb vb').hom ≫ (f.cval hθ vb vt ⊗ₘ g.cval hθ vb' vt') ≫
        (appIso signedObj vt vt').inv := by
  obtain ⟨hcf, hcg⟩ := FramedHom.stacking.noCircles_tensor hc
  have hA : (FramedHom.stacking.tensor f g).Admits ((vb ++ vb').map Prod.fst)
      ((vt ++ vt').map Prod.fst) := by
    rw [List.map_append, List.map_append]
    exact (FramedHom.stacking.admits_tensor_iff f g).2 ⟨_, _, _, _, rfl, rfl, hf, hg⟩
  obtain ⟨⟨U, hU, i, k, hi, hk, hadm⟩⟩ := nonempty_colourSystem hA
    (by rw [List.map_append, hu, hx]) (by rw [List.map_append, hv, hy])
  obtain ⟨p, rfl⟩ : ∃ p, Mat_.join (valuationObj U) u x p = i :=
    ⟨_, Mat_.join_split (valuationObj U) u x i⟩
  obtain ⟨q, rfl⟩ : ∃ q, Mat_.join (valuationObj U) v y q = k :=
    ⟨_, Mat_.join_split (valuationObj U) v y k⟩
  have hi' := hi
  have hk' := hk
  rw [memberWord_join] at hi' hk'
  obtain ⟨hp₁, hp₂⟩ := List.append_inj hi' (length_eq_of_map_snd p.1 hu)
  obtain ⟨hq₁, hq₂⟩ := List.append_inj hk' (length_eq_of_map_snd q.1 hv)
  have hadm' := hadm
  rw [memberColours_join, memberColours_join] at hadm'
  obtain ⟨α₁, α₂, β₁, β₂, e₁, e₂, h₁, h₂⟩ := (FramedHom.stacking.admits_tensor_iff f g).1 hadm'
  obtain ⟨rfl, rfl⟩ := List.append_inj e₁ (by rw [length_memberColours, h₁.length_eq.1])
  obtain ⟨rfl, rfl⟩ := List.append_inj e₂ (by rw [length_memberColours, h₁.length_eq.2])
  rw [cval_eq_entry hθ hc ⟨U, hU, _, _, hi, hk, hadm⟩,
    cval_eq_entry hθ hcf ⟨U, hU, p.1, q.1, hp₁, hq₁, h₁⟩,
    cval_eq_entry hθ hcg ⟨U, hU, p.2, q.2, hp₂, hq₂, h₂⟩]
  have key : evalMat hθ U (FT.wordHom (v := ofList (u ++ x)) (w := ofList (v ++ y))
        (FramedHom.stacking.tensor f g)) (Mat_.join (valuationObj U) u x p)
        (Mat_.join (valuationObj U) v y q) =
      (appIso (valuationObj U) u x).hom (Mat_.join (valuationObj U) u x p) p ≫
        (evalMat hθ U (FT.wordHom (v := ofList u) (w := ofList v) f) p.1 q.1 ⊗ₘ
          evalMat hθ U (FT.wordHom (v := ofList x) (w := ofList y) g) p.2 q.2) ≫
        (appIso (valuationObj U) v y).inv q (Mat_.join (valuationObj U) v y q) := by
    rw [wordHom_tensor]
    exact (congrFun (congrFun (evalMat_tensorHom U hθ
      (FT.wordHom (v := ofList u) (w := ofList v) f)
      (FT.wordHom (v := ofList x) (w := ofList y) g)) _) _).trans
      (Mat_.appIso_conj_apply_join (valuationObj U) u x v y _ p q)
  refine eq_of_heq ((ColourSystem.entry_heq hθ _).trans ?_)
  rw [key]
  have ob₁ := listObj_X_eq_listObj_memberWord U u p.1
  have ob₂ := listObj_X_eq_listObj_memberWord U x p.2
  have ot₁ := listObj_X_eq_listObj_memberWord U v q.1
  have ot₂ := listObj_X_eq_listObj_memberWord U y q.2
  rw [hp₁] at ob₁
  rw [hp₂] at ob₂
  rw [hq₁] at ot₁
  rw [hq₂] at ot₂
  have ob : (listObj (valuationObj U) (u ++ x)).X (Mat_.join (valuationObj U) u x p) =
      listObj signedObj (vb ++ vb') := by
    rw [listObj_X_eq_listObj_memberWord, hi]
  have ot : (listObj (valuationObj U) (v ++ y)).X (Mat_.join (valuationObj U) v y q) =
      listObj signedObj (vt ++ vt') := by
    rw [listObj_X_eq_listObj_memberWord, hk]
  refine heq_comp ob (congrArg₂ (· ⊗ ·) ob₁ ob₂) ot ?_
    (heq_comp (congrArg₂ (· ⊗ ·) ob₁ ob₂) (congrArg₂ (· ⊗ ·) ot₁ ot₂) ot ?_ ?_)
  · refine (Mat_.appIso_hom_apply_join (valuationObj U) u x p).trans (appIso_hom_heq ?_ ?_)
    · rw [← map_signedObj_memberWord, hp₁]
    · rw [← map_signedObj_memberWord, hp₂]
  · exact tensorHom_heq ob₁ ot₁ ob₂ ot₂
      (ColourSystem.entry_heq hθ (⟨U, hU, p.1, q.1, hp₁, hq₁, h₁⟩ : ColourSystem f vb vt)).symm
      (ColourSystem.entry_heq hθ (⟨U, hU, p.2, q.2, hp₂, hq₂, h₂⟩ : ColourSystem g vb' vt')).symm
  · refine (Mat_.appIso_inv_apply_join (valuationObj U) v y q).trans (appIso_inv_heq ?_ ?_)
    · rw [← map_signedObj_memberWord, hq₁]
    · rw [← map_signedObj_memberWord, hq₂]

/-- The value of a class that is a tensor product of two classes, without closed components, at
the concatenations of the coloured words of the two classes, is the tensor product of the values
of the two classes, between the comparison isomorphisms of the list tensor products. -/
theorem cval_of_isTensor (hθ : TensorCat.IsRibbon θ) {f : FramedHom u v} {g : FramedHom x y}
    {a b : List Bool} {h : FramedHom a b} (hfg : f.IsTensor g h) (hc : h.NoCircles)
    {vb vt vb' vt' : List (C × Bool)} (hf : f.Admits (vb.map Prod.fst) (vt.map Prod.fst))
    (hg : g.Admits (vb'.map Prod.fst) (vt'.map Prod.fst)) (hu : vb.map Prod.snd = u)
    (hv : vt.map Prod.snd = v) (hx : vb'.map Prod.snd = x) (hy : vt'.map Prod.snd = y) :
    h.cval hθ (vb ++ vb') (vt ++ vt') =
      (appIso signedObj vb vb').hom ≫ (f.cval hθ vb vt ⊗ₘ g.cval hθ vb' vt') ≫
        (appIso signedObj vt vt').inv := by
  obtain ⟨a₁, c₁, a₂, c₂, a₀, c₀, S, T, V, hS, hT, hV, hP⟩ := hfg
  have hV' := FramedHom.stacking.isClassOf_tensor hS hT hP
  obtain ⟨ea, eb⟩ : a = u ++ x ∧ b = v ++ y :=
    ⟨hV.1.1.symm.trans hV'.1.1, hV.1.2.symm.trans hV'.1.2⟩
  subst ea eb
  obtain rfl : h = FramedHom.stacking.tensor f g := hV.2.trans hV'.2.symm
  exact cval_tensor hθ hc hf hg hu hv hx hy

end FramedHom

end TangleB
