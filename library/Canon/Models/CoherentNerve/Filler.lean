import Canon.Models.CoherentNerve.HornMaps
import Canon.Models.CoherentNerve.Thickening
import Canon.Models.CoherentNerve.CompRange

universe v u

namespace Canon.Models.CoherentNerve

open CategoryTheory Simplicial SSet SimplicialCategory EnrichedCategory MonoidalCategory

/-- A simplex of `Map(a, b)` is a chain of paths from `a` to `b`, so `a ≤ b`. -/
lemma le_of_simplex {m : ℕ} {a b : Fin (m + 1)} {d : SimplexCategoryᵒᵖ}
    (x : (sHom (vx.{v} a) (vx b)).obj d) : a ≤ b :=
  SimplicialThickening.Path.le (J := ULift.{v} (Fin (m + 1))) (i := ULift.up a) (j := ULift.up b)
    ((show ComposableArrows (vx.{v} a ⟶ vx b) d.unop.len from x).obj 0)

/-- There are no paths from `a` to `b` when `b < a`: the map out of the empty `Map(a, b)`. -/
def emptyMap {m : ℕ} {a b : Fin (m + 1)} (h : ¬ a ≤ b) (Z : SSet.{v}) :
    sHom (vx.{v} a) (vx b) ⟶ Z where
  app _ := ↾fun x => False.elim (h (le_of_simplex x))
  naturality _ _ _ := by
    ext x
    exact False.elim (h (le_of_simplex x))

/-- Maps out of `Map(a, b) ⊗ W` agree when `b < a`. -/
lemma hom_ext_tensor_left {m : ℕ} {a b : Fin (m + 1)} (h : ¬ a ≤ b) {W Z : SSet.{v}}
    (f g : sHom (vx.{v} a) (vx b) ⊗ W ⟶ Z) : f = g := by
  ext _ x
  exact False.elim (h (le_of_simplex x.1))

/-- Maps out of `W ⊗ Map(a, b)` agree when `b < a`. -/
lemma hom_ext_tensor_right {m : ℕ} {a b : Fin (m + 1)} (h : ¬ a ≤ b) {W Z : SSet.{v}}
    (f g : W ⊗ sHom (vx.{v} a) (vx b) ⟶ Z) : f = g := by
  ext _ x
  exact False.elim (h (le_of_simplex x.2))

/-- `Map(a, a)` in a thickening is a point: its identity `𝟙_ ⟶ Map(a, a)` is an isomorphism. -/
lemma isIso_eId {m : ℕ} (a : Fin (m + 1)) : IsIso (eId SSet (vx.{v} a)) := by
  refine ⟨⟨CartesianMonoidalCategory.toUnit _, CartesianMonoidalCategory.toUnit_unique _ _, ?_⟩⟩
  ext d x
  refine CategoryTheory.Functor.ext (fun k => SimplicialThickening.Path.ext ?_)
    (fun _ _ _ => pathHom_ext _ _)
  ext t
  constructor
  · rintro rfl
    exact (x.obj k).left
  · intro ht
    exact le_antisymm ((x.obj k).le_right t ht) ((x.obj k).left_le t ht)

section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The identity of `X` moved along `X = X'`. -/
lemma eId_eqToHom {X X' : C} (h : X = X') :
    eId SSet X ≫ eqToHom (by rw [h]) = eId SSet X' := by
  subst h
  simp

/-- Composition commutes with the casts along equalities of objects. -/
lemma tensor_eqToHom_eComp {X X' Y Y' Z Z' : C} (hX : X = X') (hY : Y = Y') (hZ : Z = Z') :
    (eqToHom (by rw [hX, hY]) ⊗ₘ eqToHom (by rw [hY, hZ])) ≫ eComp SSet X' Y' Z' =
      eComp SSet X Y Z ≫ eqToHom (by rw [hX, hZ]) := by
  subst hX hY hZ
  simp

variable {n : ℕ} {i : Fin (n + 3)} (F : ∀ j : Fin (n + 3), j ≠ i → (SimplicialNerve C) _⦋n + 1⦌)
  (hF : horn.IsCompatible (fun j hj => yonedaEquiv.symm (F j hj))) (o : Fin (n + 3) → C)
  (ho : ∀ (j : Fin (n + 3)) (hj : j ≠ i) (k : Fin (n + 2)),
    (F j hj).obj (vx k) = o (j.succAbove k))
  (h0 : 0 < i) (hn : i < Fin.last (n + 2))

/-- `0 ≠ n + 2` in `[n + 2]`. -/
lemma not_zero_and_last (a : Fin (n + 3)) : ¬ (a = 0 ∧ a = Fin.last (n + 2)) := by
  rintro ⟨rfl, h⟩
  exact absurd (congrArg Fin.val h) (by simp)

include hF in
/-- `hornMap` respects identities. -/
theorem hornMap_id (a : Fin (n + 3)) :
    eId SSet (vx.{v} a) ≫ hornMap F o ho h0 hn a a le_rfl (not_zero_and_last a) =
      eId SSet (o a) := by
  obtain ⟨j, hj, hja⟩ := exists_ne_ne i a
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hja.symm
  refine (congrArg (· ≫ _) ((thickδ j).map_id (vx k)).symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun x => eId SSet (vx k) ≫ x)
    (hornMap_spec F o ho hF h0 hn j hj k k le_rfl (not_zero_and_last _))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) ((F j hj).map_id (vx k))).trans ?_
  exact eId_eqToHom (ho j hj k)

/-- If `(a, c) ≠ (0, n + 2)` and `b ≤ c`, then `(a, b) ≠ (0, n + 2)`. -/
lemma hornNe_left {a b c : Fin (n + 3)} (hbc : b ≤ c) (hac : ¬ (a = 0 ∧ c = Fin.last (n + 2))) :
    ¬ (a = 0 ∧ b = Fin.last (n + 2)) := fun ⟨ha, hb⟩ =>
  hac ⟨ha, le_antisymm (Fin.le_last c) (hb ▸ hbc)⟩

/-- If `(a, c) ≠ (0, n + 2)` and `a ≤ b`, then `(b, c) ≠ (0, n + 2)`. -/
lemma hornNe_right {a b c : Fin (n + 3)} (hab : a ≤ b) (hac : ¬ (a = 0 ∧ c = Fin.last (n + 2))) :
    ¬ (b = 0 ∧ c = Fin.last (n + 2)) := fun ⟨hb, hc⟩ =>
  hac ⟨le_antisymm (hb ▸ hab) (Fin.zero_le a), hc⟩

include hF in
/-- `hornMap` respects composition `Map(a, b) ⊗ Map(b, c) ⟶ Map(a, c)` when
`(a, c) ≠ (0, n + 2)`: the three vertices lie in one face `δ j`, where it is `F j`'s. -/
theorem hornMap_comp (a b c : Fin (n + 3)) (hab : a ≤ b) (hbc : b ≤ c)
    (hac : ¬ (a = 0 ∧ c = Fin.last (n + 2))) :
    eComp SSet (vx.{v} a) (vx b) (vx c) ≫ hornMap F o ho h0 hn a c (hab.trans hbc) hac =
      (hornMap F o ho h0 hn a b hab (hornNe_left hbc hac) ⊗ₘ
        hornMap F o ho h0 hn b c hbc (hornNe_right hab hac)) ≫ eComp SSet (o a) (o b) (o c) := by
  obtain ⟨j, hj, hI⟩ := exists_face_of_ne h0 hn hac
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (hI a le_rfl (hab.trans hbc))
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq (hI b hab hbc)
  obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq (hI _ (hab.trans hbc) le_rfl)
  have hkl : ∀ t, j.succAbove k ≤ t → t ≤ j.succAbove l → t ≠ j :=
    fun t h₁ h₂ => hI t h₁ (h₂.trans hbc)
  have hlm : ∀ t, j.succAbove l ≤ t → t ≤ j.succAbove m → t ≠ j :=
    fun t h₁ h₂ => hI t (hab.trans h₁) h₂
  have hE : Epi (((thickδ j).map (vx k) (vx l) :
      sHom (vx k) (vx l) ⟶ sHom (vx (j.succAbove k)) (vx (j.succAbove l))) ⊗ₘ
      ((thickδ j).map (vx l) (vx m) :
      sHom (vx l) (vx m) ⟶ sHom (vx (j.succAbove l)) (vx (j.succAbove m)))) := by
    change Epi ((thickeningFaceIso (faceEmb j) (vx k) (vx l) (range_faceEmb j k l hkl)).hom ⊗ₘ
      (thickeningFaceIso (faceEmb j) (vx l) (vx m) (range_faceEmb j l m hlm)).hom)
    infer_instance
  refine (cancel_epi (((thickδ j).map (vx k) (vx l) :
      sHom (vx k) (vx l) ⟶ sHom (vx (j.succAbove k)) (vx (j.succAbove l))) ⊗ₘ
      ((thickδ j).map (vx l) (vx m) :
      sHom (vx l) (vx m) ⟶ sHom (vx (j.succAbove l)) (vx (j.succAbove m))))).1 ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) ((thickδ j).map_comp (vx k) (vx l) (vx m)).symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun x => eComp SSet (vx k) (vx l) (vx m) ≫ x)
    (hornMap_spec F o ho hF h0 hn j hj k m _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) ((F j hj).map_comp (vx k) (vx l) (vx m))).trans ?_
  symm
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ eComp SSet (o (j.succAbove k)) (o (j.succAbove l)) (o (j.succAbove m)))
    (tensorHom_comp_tensorHom _ _ _ _)).trans ?_
  refine (congrArg (· ≫ eComp SSet (o (j.succAbove k)) (o (j.succAbove l)) (o (j.succAbove m)))
    (congrArg₂ (· ⊗ₘ ·) (hornMap_spec F o ho hF h0 hn j hj k l _ _)
      (hornMap_spec F o ho hF h0 hn j hj l m _ _))).trans ?_
  refine (congrArg (· ≫ eComp SSet (o (j.succAbove k)) (o (j.succAbove l)) (o (j.succAbove m)))
    (tensorHom_comp_tensorHom _ _ _ _).symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun x => ((F j hj).map (vx k) (vx l) ⊗ₘ (F j hj).map (vx l) (vx m)) ≫ x)
    (tensor_eqToHom_eComp (ho j hj k) (ho j hj l) (ho j hj m))).trans ?_
  exact (Category.assoc _ _ _).symm

/-- The gluing datum of the open-box map used for the faces of the filler: on the
face `{j ∉ S}` (`j ≠ i` inner), the image of `Map(0, n + 1)` of the face `δ j`, the map on the
open box is that of `F j`. Any lift `φ` of `δ j` into the open box is sent to `F j`'s map. -/
def BoxFaceSpec (box : (thickeningOpenBox.{v} i h0 hn : SSet) ⟶
    sHom (o 0) (o (Fin.last (n + 2)))) : Prop :=
  ∀ (j : Fin (n + 3)) (hj : j ≠ i) (h₀ : j.succAbove 0 = 0)
    (hₗ : j.succAbove (Fin.last (n + 1)) = Fin.last (n + 2))
    (φ : sHom (vx.{v} (0 : Fin (n + 2))) (vx (Fin.last (n + 1))) ⟶
      (thickeningOpenBox.{v} i h0 hn : SSet)),
    φ ≫ (thickeningOpenBox i h0 hn).ι =
        (thickδ j).map (vx 0) (vx (Fin.last (n + 1))) ≫ thickCast h₀ hₗ →
      φ ≫ box = (F j hj).map (vx 0) (vx (Fin.last (n + 1))) ≫
        eqToHom (by rw [ho j hj, ho j hj, h₀, hₗ])

/-- The gluing datum of the open-box map used for composition: on the face `{b ∈ S}`
(composites through an inner vertex `b`), the map is the composite of the `hornMap`s. Any lift
`ψ` of composition through `b` into the open box is sent to that composite. -/
def BoxCompSpec (box : (thickeningOpenBox.{v} i h0 hn : SSet) ⟶
    sHom (o 0) (o (Fin.last (n + 2)))) : Prop :=
  ∀ (b : Fin (n + 3)) (hb0 : 0 < b) (hbn : b < Fin.last (n + 2))
    (ψ : sHom (vx.{v} 0) (vx b) ⊗ sHom (vx b) (vx (Fin.last (n + 2))) ⟶
      (thickeningOpenBox.{v} i h0 hn : SSet)),
    ψ ≫ (thickeningOpenBox i h0 hn).ι = eComp SSet (vx 0) (vx b) (vx (Fin.last (n + 2))) →
      ψ ≫ box = (hornMap F o ho h0 hn 0 b (Fin.zero_le b) (fun h => hbn.ne h.2) ⊗ₘ
        hornMap F o ho h0 hn b (Fin.last (n + 2)) (Fin.le_last b) (fun h => hb0.ne' h.1)) ≫
          eComp SSet (o 0) (o b) (o (Fin.last (n + 2)))

/-- Composition through an inner vertex `b` lands in the open box at `i`. -/
lemma range_eComp_le_box (b : Fin (n + 3)) (hb0 : 0 < b) (hbn : b < Fin.last (n + 2)) :
    Subcomplex.range (eComp SSet (vx.{v} 0) (vx b) (vx (Fin.last (n + 2)))) ≤
      thickeningOpenBox.{v} i h0 hn := by
  rw [range_eComp]
  intro d x hx
  induction d using Opposite.rec with | op d => ?_
  induction d using SimplexCategory.rec with | _ m => ?_
  rw [mem_thickeningOpenBox_iff]
  by_cases hbi : b = i
  · subst hbi
    exact Or.inl hx
  · refine Or.inr ⟨⟨ULift.up b, hb0, hbn⟩, fun h => hbi ?_, Or.inr hx⟩
    exact congrArg ULift.down (congrArg Subtype.val h)

/-- The map of the filler on `Map(a, b)`: the extension `g` on `Map(0, n + 2)`, `hornMap`
elsewhere when `a ≤ b`, and the map out of the empty `Map(a, b)` when `b < a`. -/
noncomputable def fillerMap (g : sHom (vx.{v} 0) (vx (Fin.last (n + 2))) ⟶
    sHom (o 0) (o (Fin.last (n + 2)))) (a b : Fin (n + 3)) :
    sHom (vx.{v} a) (vx b) ⟶ sHom (o a) (o b) :=
  if hab : a ≤ b then
    if hne : a = 0 ∧ b = Fin.last (n + 2) then
      thickCast hne.1 hne.2 ≫ g ≫ eqToHom (by rw [hne.1, hne.2])
    else hornMap F o ho h0 hn a b hab hne
  else emptyMap hab _

variable (g : sHom (vx.{v} 0) (vx (Fin.last (n + 2))) ⟶ sHom (o 0) (o (Fin.last (n + 2))))

/-- Off `Map(0, n + 2)`, for `a ≤ b`, the filler is `hornMap`. -/
lemma fillerMap_eq_hornMap {a b : Fin (n + 3)} (hab : a ≤ b)
    (hne : ¬ (a = 0 ∧ b = Fin.last (n + 2))) :
    fillerMap F o ho h0 hn g a b = hornMap F o ho h0 hn a b hab hne := by
  rw [fillerMap, dif_pos hab, dif_neg hne]

/-- On `Map(0, n + 2)` the filler is `g`. -/
lemma fillerMap_zero_last : fillerMap F o ho h0 hn g 0 (Fin.last (n + 2)) = g := by
  rw [fillerMap, dif_pos (Fin.zero_le _), dif_pos ⟨rfl, rfl⟩]
  simp [thickCast]

include hF in
/-- The filler respects identities. -/
lemma fillerMap_id (a : Fin (n + 3)) :
    eId SSet (vx.{v} a) ≫ fillerMap F o ho h0 hn g a a = eId SSet (o a) := by
  rw [fillerMap_eq_hornMap F o ho h0 hn g le_rfl (not_zero_and_last a)]
  exact hornMap_id F hF o ho h0 hn a

include hF in
/-- The filler respects composition through an inner vertex, given the open-box data. -/
lemma fillerMap_comp (box : (thickeningOpenBox.{v} i h0 hn : SSet) ⟶
      sHom (o 0) (o (Fin.last (n + 2))))
    (hbox : BoxCompSpec F o ho h0 hn box) (hg : (thickeningOpenBox i h0 hn).ι ≫ g = box)
    (a b c : Fin (n + 3)) :
    eComp SSet (vx.{v} a) (vx b) (vx c) ≫ fillerMap F o ho h0 hn g a c =
      (fillerMap F o ho h0 hn g a b ⊗ₘ fillerMap F o ho h0 hn g b c) ≫
        eComp SSet (o a) (o b) (o c) := by
  by_cases hab : a ≤ b
  swap
  · exact hom_ext_tensor_left hab _ _
  by_cases hbc : b ≤ c
  swap
  · exact hom_ext_tensor_right hbc _ _
  by_cases hac : a = 0 ∧ c = Fin.last (n + 2)
  swap
  · rw [fillerMap_eq_hornMap F o ho h0 hn g (hab.trans hbc) hac,
      fillerMap_eq_hornMap F o ho h0 hn g hab (hornNe_left hbc hac),
      fillerMap_eq_hornMap F o ho h0 hn g hbc (hornNe_right hab hac)]
    exact hornMap_comp F hF o ho h0 hn a b c hab hbc hac
  obtain ⟨rfl, rfl⟩ := hac
  rw [fillerMap_zero_last]
  rcases (Fin.zero_le b).lt_or_eq with hb0 | rfl
  · rcases (Fin.le_last b).lt_or_eq with hbn | rfl
    · rw [fillerMap_eq_hornMap F o ho h0 hn g hab (fun h => hbn.ne h.2),
        fillerMap_eq_hornMap F o ho h0 hn g hbc (fun h => hb0.ne' h.1)]
      have hψ := Subcomplex.lift_ι _ (range_eComp_le_box h0 hn b hb0 hbn)
      rw [← hψ, Category.assoc, hg]
      exact hbox b hb0 hbn _ hψ
    · rw [fillerMap_eq_hornMap F o ho h0 hn g le_rfl (not_zero_and_last _)]
      have := isIso_eId.{v} (Fin.last (n + 2))
      rw [← cancel_epi ((ρ_ _).inv ≫ _ ◁ eId SSet (vx.{v} (Fin.last (n + 2))))]
      rw [Category.assoc, e_comp_id_assoc, fillerMap_zero_last, Category.assoc,
        ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
        Category.id_comp, hornMap_id F hF o ho h0 hn, MonoidalCategory.tensorHom_def,
        Category.assoc, ← MonoidalCategory.rightUnitor_inv_naturality_assoc, e_comp_id,
        Category.comp_id]
  · rw [fillerMap_eq_hornMap F o ho h0 hn g le_rfl (not_zero_and_last _)]
    have := isIso_eId.{v} (0 : Fin (n + 3))
    rw [← cancel_epi ((λ_ _).inv ≫ eId SSet (vx.{v} (0 : Fin (n + 3))) ▷ _)]
    rw [Category.assoc, e_id_comp_assoc, fillerMap_zero_last, Category.assoc,
      ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      Category.id_comp, hornMap_id F hF o ho h0 hn, MonoidalCategory.tensorHom_def',
      Category.assoc, ← MonoidalCategory.leftUnitor_inv_naturality_assoc, e_id_comp,
      Category.comp_id]

/-- The filler of the inner horn (HTT 1.1.5.10): the simplicial functor on the thickening of
`[n + 2]` with objects `o`, the map `g` on `Map(0, n + 2)` (an extension of the open-box map
`box`) and `hornMap` elsewhere. -/
noncomputable def filler (box : (thickeningOpenBox.{v} i h0 hn : SSet) ⟶
      sHom (o 0) (o (Fin.last (n + 2))))
    (hbox : BoxCompSpec F o ho h0 hn box) (hg : (thickeningOpenBox i h0 hn).ι ≫ g = box) :
    (SimplicialNerve C) _⦋n + 2⦌ where
  obj x := o x.as.down
  map x y := fillerMap F o ho h0 hn g x.as.down y.as.down
  map_id x := fillerMap_id F hF o ho h0 hn g x.as.down
  map_comp x y z := fillerMap_comp F hF o ho h0 hn g box hbox hg x.as.down y.as.down z.as.down

variable (box : (thickeningOpenBox.{v} i h0 hn : SSet) ⟶ sHom (o 0) (o (Fin.last (n + 2))))
  (hbox : BoxCompSpec F o ho h0 hn box) (hg : (thickeningOpenBox i h0 hn).ι ≫ g = box)

/-- The objects of the filler are `o`. -/
lemma filler_obj (a : Fin (n + 3)) :
    (filler F hF o ho h0 hn g box hbox hg).obj (vx a) = o a :=
  rfl

/-- The maps of the filler are `fillerMap`. -/
lemma filler_map (a b : Fin (n + 3)) :
    (filler F hF o ho h0 hn g box hbox hg).map (vx a) (vx b) = fillerMap F o ho h0 hn g a b :=
  rfl

include hF in
/-- HTT 1.1.5.10, the filler: if `Map(o 0, o (n + 2))` is a Kan complex, a map `box` on the open
box that is composition on the faces `{b ∈ S}` extends (`exists_extension_thickeningOpenBox`)
to `g`, and `filler` is a simplicial functor on the thickening of `[n + 2]` with objects `o`,
equal to `hornMap` on `Map(a, b)` for `a ≤ b`, `(a, b) ≠ (0, n + 2)`, and to `g` on
`Map(0, n + 2)`. -/
theorem exists_filler [KanComplex (sHom (o 0) (o (Fin.last (n + 2))))]
    (box : (thickeningOpenBox.{v} i h0 hn : SSet) ⟶ sHom (o 0) (o (Fin.last (n + 2))))
    (hbox : BoxCompSpec F o ho h0 hn box) :
    ∃ (g : sHom (vx.{v} 0) (vx (Fin.last (n + 2))) ⟶ sHom (o 0) (o (Fin.last (n + 2))))
      (hg : (thickeningOpenBox i h0 hn).ι ≫ g = box),
      (∀ (a b : Fin (n + 3)) (hab : a ≤ b) (hne : ¬ (a = 0 ∧ b = Fin.last (n + 2))),
        (filler F hF o ho h0 hn g box hbox hg).map (vx a) (vx b) =
          hornMap F o ho h0 hn a b hab hne) ∧
      (filler F hF o ho h0 hn g box hbox hg).map (vx 0) (vx (Fin.last (n + 2))) = g := by
  obtain ⟨g, hg⟩ := exists_extension_thickeningOpenBox i h0 hn box
  exact ⟨g, hg, fun a b hab hne => fillerMap_eq_hornMap F o ho h0 hn g hab hne,
    fillerMap_zero_last F o ho h0 hn g⟩

end

end Canon.Models.CoherentNerve
