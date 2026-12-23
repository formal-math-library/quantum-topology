import Canon.Models.CoherentNerve.Objects
import Canon.Models.CoherentNerve.Face

universe v u

namespace Canon.Models.CoherentNerve

open CategoryTheory Simplicial SSet SimplicialCategory EnrichedCategory MonoidalCategory

/-- The vertex `a` of the simplicial thickening of `[m]`. -/
abbrev vx {m : ℕ} (a : Fin (m + 1)) : SimplicialThickening (ULift.{v} (Fin (m + 1))) :=
  SimplicialThickening.mk (ULift.up a)

/-- The coface map `δ j`, as an order embedding of lifted finite orders. -/
def faceEmb {m : ℕ} (j : Fin (m + 2)) : ULift.{v} (Fin (m + 1)) ↪o ULift.{v} (Fin (m + 2)) :=
  OrderEmbedding.ofStrictMono (fun x => ULift.up (j.succAbove x.down))
    (fun _ _ h => Fin.strictMono_succAbove j h)

/-- The simplicial functor between thickenings given by the coface map `δ j`. -/
abbrev thickδ {m : ℕ} (j : Fin (m + 2)) :
    EnrichedFunctor SSet (SimplicialThickening (ULift.{v} (Fin (m + 1))))
      (SimplicialThickening (ULift.{v} (Fin (m + 2)))) :=
  SimplicialThickening.functor (faceEmb j : ULift.{v} (Fin (m + 1)) →o ULift.{v} (Fin (m + 2)))

/-- `faceEmb j` is Mathlib's lift of `δ j`. -/
lemma faceEmb_toOrderHom {m : ℕ} (j : Fin (m + 2)) :
    (faceEmb.{v} j : ULift.{v} (Fin (m + 1)) →o ULift.{v} (Fin (m + 2))) =
      (SimplexCategory.δ j).toOrderHom.uliftMap :=
  rfl

/-- An interval `[j.succAbove k, j.succAbove l]` that misses `j` lies in the image of `δ j`. -/
lemma range_faceEmb {m : ℕ} (j : Fin (m + 2)) (k l : Fin (m + 1))
    (h : ∀ t, j.succAbove k ≤ t → t ≤ j.succAbove l → t ≠ j) :
    ∀ t, faceEmb.{v} j (vx k).as ≤ t → t ≤ faceEmb j (vx l).as → t ∈ Set.range (faceEmb j) := by
  intro t h₁ h₂
  obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq (h t.down h₁ h₂)
  exact ⟨ULift.up s, ULift.ext _ _ hs⟩

/-- Cancelling a cast against its inverse inside a composite. -/
lemma comp_eqToHom_eqToHom_comp {D : Type*} [Category D] {X Y Z Z' W : D} (a : X ⟶ Y)
    (b : Y ⟶ Z) (e : Z = Z') (e' : Z' = Z) (g : Z ⟶ W) :
    (a ≫ b ≫ eqToHom e) ≫ eqToHom e' ≫ g = a ≫ b ≫ g := by
  subst e
  simp

/-- Composing an equation `a ≫ b = a' ≫ b' ≫ eqToHom e₀` with one more cast. -/
lemma comp_eqToHom_of_eq {D : Type*} [Category D] {X Y Y' Z Z' W : D} {a : X ⟶ Y}
    {b : Y ⟶ Z} {a' : X ⟶ Y'} {b' : Y' ⟶ Z'} {e₀ : Z' = Z} (h : a ≫ b = a' ≫ b' ≫ eqToHom e₀)
    (e : Z = W) : a ≫ b ≫ eqToHom e = a' ≫ b' ≫ eqToHom (e₀.trans e) := by
  rw [← Category.assoc, h]
  simp

/-- Appending a cast to an equation `a ≫ b ≫ c = d ≫ eqToHom e₀`. -/
lemma comp_comp_eqToHom_of_eq {D : Type*} [Category D] {X Y Z W V V' : D} {a : X ⟶ Y}
    {b : Y ⟶ Z} {c : Z ⟶ W} {d : X ⟶ V} {e₀ : V = W} (h : a ≫ b ≫ c = d ≫ eqToHom e₀)
    (e : W = V') : a ≫ b ≫ c ≫ eqToHom e = d ≫ eqToHom (e₀.trans e) := by
  simp only [← Category.assoc] at h ⊢
  rw [h]
  simp

/-- Equal simplicial functors have equal maps on mapping spaces, up to the casts along the
equalities of objects. -/
lemma enrichedMap_congr {A B : Type*} [EnrichedCategory SSet.{v} A]
    [EnrichedCategory SSet.{v} B] {G G' : EnrichedFunctor SSet A B} (h : G = G') (x y : A) :
    G.map x y = G'.map x y ≫ eqToHom (by rw [h]) := by
  subst h
  simp

/-- The map of a simplicial functor commutes with the casts along equalities of objects. -/
lemma eqToHom_enrichedMap {A B : Type*} [EnrichedCategory SSet.{v} A]
    [EnrichedCategory SSet.{v} B] (G : EnrichedFunctor SSet A B) {x x' y y' : A}
    (hx : x = x') (hy : y = y') :
    eqToHom (by rw [hx, hy]) ≫ G.map x' y' = G.map x y ≫ eqToHom (by rw [hx, hy]) := by
  subst hx hy
  simp

/-- The cast `Map(a, b) ⟶ Map(a', b')` in a thickening along `a = a'` and `b = b'`. -/
def thickCast {m : ℕ} {a a' b b' : Fin (m + 1)} (ha : a = a') (hb : b = b') :
    sHom (vx.{v} a) (vx b) ⟶ sHom (vx.{v} a') (vx b') :=
  eqToHom (by rw [ha, hb])

section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {n : ℕ} {i : Fin (n + 3)}
  (F : ∀ j : Fin (n + 3), j ≠ i → (SimplicialNerve C) _⦋n + 1⦌)

/-- Two distinct faces `j ≠ j'` of a compatible family meet in a face of codimension two: there
are `p, p'` with `δ p ≫ δ j = δ p' ≫ δ j'`, on which the two simplicial functors agree. -/
lemma exists_codimTwo_faces
    (hF : horn.IsCompatible (fun j hj => yonedaEquiv.symm (F j hj)))
    {j j' : Fin (n + 3)} (hj : j ≠ i) (hj' : j' ≠ i) (hne : j ≠ j') :
    ∃ p p' : Fin (n + 2),
      SimplexCategory.δ p ≫ SimplexCategory.δ j = SimplexCategory.δ p' ≫ SimplexCategory.δ j' ∧
      (thickδ p).comp SSet (F j hj) = (thickδ p').comp SSet (F j' hj') ∧
      j.succAbove p = j' ∧ j'.succAbove p' = j := by
  have key : ∀ {a b : Fin (n + 3)} (ha : a ≠ i) (hb : b ≠ i) (hab : a < b),
      SimplexCategory.δ (b.pred (Fin.ne_zero_of_lt hab)) ≫ SimplexCategory.δ a =
        SimplexCategory.δ (a.castPred (Fin.ne_last_of_lt hab)) ≫ SimplexCategory.δ b ∧
      (thickδ (b.pred (Fin.ne_zero_of_lt hab))).comp SSet (F a ha) =
        (thickδ (a.castPred (Fin.ne_last_of_lt hab))).comp SSet (F b hb) ∧
      a.succAbove (b.pred (Fin.ne_zero_of_lt hab)) = b ∧
      b.succAbove (a.castPred (Fin.ne_last_of_lt hab)) = a := by
    intro a b ha hb hab
    refine ⟨?_, facesAgree C F hF a b ha hb hab, Fin.succAbove_pred_of_lt _ _ hab,
      Fin.succAbove_castPred_of_lt _ _ hab⟩
    have H : a.castPred (Fin.ne_last_of_lt hab) ≤ b.pred (Fin.ne_zero_of_lt hab) := by
      rw [Fin.le_iff_val_le_val, Fin.coe_castPred, Fin.val_pred]
      have := Fin.lt_def.1 hab
      omega
    have h := SimplexCategory.δ_comp_δ H
    rw [Fin.succ_pred, Fin.castSucc_castPred] at h
    exact h.symm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨_, _, key hj hj' hlt⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := key hj' hj hgt
    exact ⟨_, _, h₁.symm, h₂.symm, h₄, h₃⟩

variable (o : Fin (n + 3) → C)
  (ho : ∀ (j : Fin (n + 3)) (hj : j ≠ i) (k : Fin (n + 2)),
    (F j hj).obj (vx k) = o (j.succAbove k))

/-- The map `Map(a, b) ⟶ Map(o a, o b)` read off the face `δ j` (`j ≠ i`), for an interval
`[a, b] = [j.succAbove k, j.succAbove l]` that misses `j`. -/
noncomputable def faceMap (j : Fin (n + 3)) (hj : j ≠ i) (k l : Fin (n + 2))
    (h : ∀ t, j.succAbove k ≤ t → t ≤ j.succAbove l → t ≠ j) :
    sHom (vx.{v} (j.succAbove k)) (vx (j.succAbove l)) ⟶
      sHom (o (j.succAbove k)) (o (j.succAbove l)) :=
  (thickeningFaceIso (faceEmb j) (vx k) (vx l) (range_faceEmb j k l h)).inv ≫
    (F j hj).map (vx k) (vx l) ≫ eqToHom (by rw [ho j hj k, ho j hj l])

/-- On the image of the face `δ j`, `faceMap` is the map of `F j`. -/
lemma faceMap_spec (j : Fin (n + 3)) (hj : j ≠ i) (k l : Fin (n + 2))
    (h : ∀ t, j.succAbove k ≤ t → t ≤ j.succAbove l → t ≠ j) :
    (thickδ j).map (vx k) (vx l) ≫ faceMap F o ho j hj k l h =
      (F j hj).map (vx k) (vx l) ≫ eqToHom (by rw [ho j hj k, ho j hj l]) := by
  change (thickeningFaceIso (faceEmb j) (vx k) (vx l) (range_faceEmb j k l h)).hom ≫ _ = _
  exact Iso.hom_inv_id_assoc _ _

/-- The face `δ j'` (`j' ≠ i`) reads off the same map as the face `δ j` on an interval that
misses `j`: `F j` and `F j'` agree on their common face. -/
lemma faceMap_transfer (hF : horn.IsCompatible (fun j hj => yonedaEquiv.symm (F j hj)))
    (j : Fin (n + 3)) (hj : j ≠ i) (k l : Fin (n + 2))
    (h : ∀ t, j.succAbove k ≤ t → t ≤ j.succAbove l → t ≠ j)
    (j' : Fin (n + 3)) (hj' : j' ≠ i) (k' l' : Fin (n + 2))
    (hk : j'.succAbove k' = j.succAbove k) (hl : j'.succAbove l' = j.succAbove l) :
    (thickδ j').map (vx k') (vx l') ≫ thickCast hk hl ≫ faceMap F o ho j hj k l h =
      (F j' hj').map (vx k') (vx l') ≫
        eqToHom (by rw [ho j' hj' k', ho j' hj' l', hk, hl]) := by
  by_cases hjj : j' = j
  · subst hjj
    obtain rfl := Fin.succAbove_right_injective hk
    obtain rfl := Fin.succAbove_right_injective hl
    simp only [thickCast, eqToHom_refl]
    exact faceMap_spec F o ho j' hj _ _ h
  obtain ⟨p, p', hδ, hG, hp, hp'⟩ := exists_codimTwo_faces F hF hj hj' (Ne.symm hjj)
  have hδx : ∀ x, j.succAbove (p.succAbove x) = j'.succAbove (p'.succAbove x) :=
    fun x => congrArg (fun f => f.toOrderHom x) hδ
  have hk' : k' ≠ p' := by
    rintro rfl
    exact Fin.succAbove_ne j k (hk.symm.trans hp')
  have hl' : l' ≠ p' := by
    rintro rfl
    exact Fin.succAbove_ne j l (hl.symm.trans hp')
  obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hk'
  obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq hl'
  obtain rfl : k = p.succAbove c := Fin.succAbove_right_injective (hk.symm.trans (hδx c).symm)
  obtain rfl : l = p.succAbove d := Fin.succAbove_right_injective (hl.symm.trans (hδx d).symm)
  have hr : ∀ t, p'.succAbove c ≤ t → t ≤ p'.succAbove d → t ≠ p' := by
    rintro t h₁ h₂ rfl
    have m := (Fin.strictMono_succAbove j').monotone
    exact h _ (by rw [← hk]; exact m h₁) (by rw [← hl]; exact m h₂) hp'
  have hT : (thickδ p').comp SSet (thickδ j') = (thickδ p).comp SSet (thickδ j) := by
    rw [← SimplicialThickening.functor_comp, ← SimplicialThickening.functor_comp]
    congr 1
    ext x
    exact congrArg Fin.val (hδx x.down).symm
  have e₁ : (thickδ p').map (vx c) (vx d) ≫
      (thickδ j').map (vx (p'.succAbove c)) (vx (p'.succAbove d)) =
        (thickδ p).map (vx c) (vx d) ≫
          (thickδ j).map (vx (p.succAbove c)) (vx (p.succAbove d)) ≫
            thickCast (hδx c) (hδx d) :=
    enrichedMap_congr hT (vx c) (vx d)
  have e₂ : (thickδ p).map (vx c) (vx d) ≫
      (F j hj).map (vx (p.succAbove c)) (vx (p.succAbove d)) =
        (thickδ p').map (vx c) (vx d) ≫
          (F j' hj').map (vx (p'.succAbove c)) (vx (p'.succAbove d)) ≫
            eqToHom (by rw [ho j hj, ho j hj, ho j' hj', ho j' hj', hδx c, hδx d]) :=
    enrichedMap_congr hG (vx c) (vx d)
  have hΦ : Epi ((thickδ p').map (vx c) (vx d) :
      sHom (vx c) (vx d) ⟶ sHom (vx (p'.succAbove c)) (vx (p'.succAbove d))) :=
    inferInstanceAs (Epi (thickeningFaceIso (faceEmb p') (vx c) (vx d)
      (range_faceEmb p' c d hr)).hom)
  refine (cancel_epi ((thickδ p').map (vx c) (vx d) :
      sHom (vx c) (vx d) ⟶ sHom (vx (p'.succAbove c)) (vx (p'.succAbove d)))).1 ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁).trans ?_)
  refine (comp_eqToHom_eqToHom_comp _ _ _ _ _).trans ?_
  refine (congrArg (fun x => (thickδ p).map (vx c) (vx d) ≫ x)
    (faceMap_spec F o ho j hj _ _ h)).trans ?_
  exact comp_eqToHom_of_eq e₂ _

/-- `faceMap` of the face `δ j`, moved to an interval `[a, b]` with `a = j.succAbove k`,
`b = j.succAbove l`. -/
noncomputable def faceMapAt (j : Fin (n + 3)) (hj : j ≠ i) {a b : Fin (n + 3)}
    {k l : Fin (n + 2)} (hk : j.succAbove k = a) (hl : j.succAbove l = b)
    (h : ∀ t, a ≤ t → t ≤ b → t ≠ j) : sHom (vx.{v} a) (vx b) ⟶ sHom (o a) (o b) :=
  thickCast hk.symm hl.symm ≫ faceMap F o ho j hj k l (by rw [hk, hl]; exact h) ≫
    eqToHom (by rw [hk, hl])

/-- Any face `δ j'` with `j' ≠ i` reads `faceMapAt` off as the map of `F j'`. -/
lemma faceMapAt_spec (hF : horn.IsCompatible (fun j hj => yonedaEquiv.symm (F j hj)))
    (j : Fin (n + 3)) (hj : j ≠ i) {a b : Fin (n + 3)} {k l : Fin (n + 2)}
    (hk : j.succAbove k = a) (hl : j.succAbove l = b) (h : ∀ t, a ≤ t → t ≤ b → t ≠ j)
    (j' : Fin (n + 3)) (hj' : j' ≠ i) (k' l' : Fin (n + 2)) (hk' : j'.succAbove k' = a)
    (hl' : j'.succAbove l' = b) :
    (thickδ j').map (vx k') (vx l') ≫ thickCast hk' hl' ≫ faceMapAt F o ho j hj hk hl h =
      (F j' hj').map (vx k') (vx l') ≫ eqToHom (by rw [ho j' hj' k', ho j' hj' l', hk', hl']) := by
  subst hk' hl'
  simp only [thickCast, eqToHom_refl, faceMapAt]
  exact comp_comp_eqToHom_of_eq
    (faceMap_transfer F o ho hF j hj k l _ j' hj' k' l' hk.symm hl.symm) _

/-- The face used for `Map(a, b)`: an element of `exists_face_of_ne`. -/
noncomputable def hornFace (h0 : 0 < i) (hn : i < Fin.last (n + 2)) {a b : Fin (n + 3)}
    (hne : ¬ (a = 0 ∧ b = Fin.last (n + 2))) : Fin (n + 3) :=
  (exists_face_of_ne h0 hn hne).choose

/-- The face used for `Map(a, b)` is not the missing face `i`. -/
lemma hornFace_ne (h0 : 0 < i) (hn : i < Fin.last (n + 2)) {a b : Fin (n + 3)}
    (hne : ¬ (a = 0 ∧ b = Fin.last (n + 2))) : hornFace h0 hn hne ≠ i :=
  (exists_face_of_ne h0 hn hne).choose_spec.1

/-- The face used for `Map(a, b)` misses the interval `[a, b]`. -/
lemma hornFace_spec (h0 : 0 < i) (hn : i < Fin.last (n + 2)) {a b : Fin (n + 3)}
    (hne : ¬ (a = 0 ∧ b = Fin.last (n + 2))) :
    ∀ t, a ≤ t → t ≤ b → t ≠ hornFace h0 hn hne :=
  (exists_face_of_ne h0 hn hne).choose_spec.2

/-- The map `Map(a, b) ⟶ Map(o a, o b)` of the filler of the inner horn, for `a ≤ b` and
`(a, b) ≠ (0, n + 2)` (HTT 1.1.5.10). -/
noncomputable def hornMap (h0 : 0 < i) (hn : i < Fin.last (n + 2)) (a b : Fin (n + 3))
    (hab : a ≤ b) (hne : ¬ (a = 0 ∧ b = Fin.last (n + 2))) :
    sHom (vx.{v} a) (vx b) ⟶ sHom (o a) (o b) :=
  faceMapAt F o ho (hornFace h0 hn hne) (hornFace_ne h0 hn hne)
    (Fin.exists_succAbove_eq (hornFace_spec h0 hn hne a le_rfl hab)).choose_spec
    (Fin.exists_succAbove_eq (hornFace_spec h0 hn hne b hab le_rfl)).choose_spec
    (hornFace_spec h0 hn hne)

/-- Every face `δ j` (`j ≠ i`) of the horn reads `hornMap` off as the map of `F j`: on the
image of `Map(k, l)` under `δ j`, `hornMap` is `F j` (HTT 1.1.5.10). -/
theorem hornMap_spec (hF : horn.IsCompatible (fun j hj => yonedaEquiv.symm (F j hj)))
    (h0 : 0 < i) (hn : i < Fin.last (n + 2)) (j : Fin (n + 3)) (hj : j ≠ i) (k l : Fin (n + 2))
    (hab : j.succAbove k ≤ j.succAbove l)
    (hne : ¬ (j.succAbove k = 0 ∧ j.succAbove l = Fin.last (n + 2))) :
    (thickδ j).map (vx k) (vx l) ≫ hornMap F o ho h0 hn _ _ hab hne =
      (F j hj).map (vx k) (vx l) ≫ eqToHom (by rw [ho j hj k, ho j hj l]) := by
  have := faceMapAt_spec F o ho hF (hornFace h0 hn hne) (hornFace_ne h0 hn hne)
    (Fin.exists_succAbove_eq (hornFace_spec h0 hn hne _ le_rfl hab)).choose_spec
    (Fin.exists_succAbove_eq (hornFace_spec h0 hn hne _ hab le_rfl)).choose_spec
    (hornFace_spec h0 hn hne) j hj k l rfl rfl
  simp only [thickCast, eqToHom_refl] at this
  exact this

end

end Canon.Models.CoherentNerve
