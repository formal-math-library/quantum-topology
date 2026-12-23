import Canon.Models.CoherentNerve.Filler

universe v u

namespace Canon.Models.CoherentNerve

open CategoryTheory Simplicial SSet SimplicialCategory EnrichedCategory MonoidalCategory

/-- Maps out of `Map(a, b)` agree when `b < a`. -/
lemma hom_ext_of_not_le {m : ℕ} {a b : Fin (m + 1)} (h : ¬ a ≤ b) {Z : SSet.{v}}
    (f g : sHom (vx.{v} a) (vx b) ⟶ Z) : f = g := by
  ext _ x
  exact False.elim (h (le_of_simplex x))

/-- A cast of mapping spaces of a thickening does not change the underlying sets of paths. -/
lemma thickCast_app_I {m : ℕ} {a a' b b' : Fin (m + 1)} (ha : a = a') (hb : b = b')
    {d : SimplexCategoryᵒᵖ} (z : (sHom (vx.{v} a) (vx b)).obj d) (k : Fin (d.unop.len + 1)) :
    ((show ComposableArrows (vx.{v} a' ⟶ vx b') d.unop.len from
      (thickCast ha hb).app d z).obj k).I =
      ((show ComposableArrows (vx.{v} a ⟶ vx b) d.unop.len from z).obj k).I := by
  subst ha hb
  rfl

section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {n : ℕ} {i : Fin (n + 3)} (F : ∀ j : Fin (n + 3), j ≠ i → (SimplicialNerve C) _⦋n + 1⦌)
  (hF : horn.IsCompatible (fun j hj => yonedaEquiv.symm (F j hj))) (o : Fin (n + 3) → C)
  (ho : ∀ (j : Fin (n + 3)) (hj : j ≠ i) (k : Fin (n + 2)),
    (F j hj).obj (vx k) = o (j.succAbove k))
  (h0 : 0 < i) (hn : i < Fin.last (n + 2))
  (g : sHom (vx.{v} 0) (vx (Fin.last (n + 2))) ⟶ sHom (o 0) (o (Fin.last (n + 2))))

/-- On `Map(a, b)` with `a = 0`, `b = n + 2`, the filler is `g`, moved along the casts. -/
lemma fillerMap_of_eq {a b : Fin (n + 3)} (ha : a = 0) (hb : b = Fin.last (n + 2)) :
    fillerMap F o ho h0 hn g a b =
      thickCast ha hb ≫ g ≫ eqToHom (by rw [ha, hb]) := by
  rw [fillerMap, dif_pos (by rw [ha]; exact Fin.zero_le _), dif_pos ⟨ha, hb⟩]

/-- The image of `Map(0, n + 1)` under an inner face `δ j`, `j ≠ i`, lies in the open box. -/
lemma range_face_le_box (j : Fin (n + 3)) (hj : j ≠ i) (h₀ : j.succAbove 0 = 0)
    (hₗ : j.succAbove (Fin.last (n + 1)) = Fin.last (n + 2)) :
    Subcomplex.range ((thickδ j).map (vx.{v} (0 : Fin (n + 2))) (vx (Fin.last (n + 1))) ≫
      thickCast h₀ hₗ) ≤ thickeningOpenBox.{v} i h0 hn := by
  have hj0 : 0 < j := by
    refine Fin.pos_iff_ne_zero.2 fun h => ?_
    subst h
    simp at h₀
  have hjn : j < Fin.last (n + 2) := by
    refine Fin.lt_last_iff_ne_last.2 fun h => ?_
    subst h
    simp at hₗ
  rintro d _ ⟨y, rfl⟩
  induction d using Opposite.rec with | op d => ?_
  induction d using SimplexCategory.rec with | _ m => ?_
  rw [mem_thickeningOpenBox_iff]
  refine Or.inr ⟨⟨ULift.up j, hj0, hjn⟩, fun h => hj ?_, Or.inl ?_⟩
  · exact congrArg ULift.down (congrArg Subtype.val h)
  · intro hmem
    obtain ⟨t, -, ht⟩ := Eq.mp (congrArg (ULift.up j ∈ ·) (thickCast_app_I h₀ hₗ
      (((thickδ j).map (vx.{v} (0 : Fin (n + 2))) (vx (Fin.last (n + 1)))).app _ y)
        (Fin.last m))) hmem
    exact Fin.succAbove_ne j t.down (congrArg ULift.down ht)

variable (box : (thickeningOpenBox.{v} i h0 hn : SSet) ⟶ sHom (o 0) (o (Fin.last (n + 2))))
  (hbox : BoxCompSpec F o ho h0 hn box) (hface : BoxFaceSpec F o ho h0 hn box)
  (hg : (thickeningOpenBox i h0 hn).ι ≫ g = box)

include hF hface hg in
/-- On the image of `Map(k, l)` under a face `δ j` (`j ≠ i`), the filler is `F j`. -/
lemma fillerMap_face (j : Fin (n + 3)) (hj : j ≠ i) (k l : Fin (n + 2)) :
    (thickδ j).map (vx k) (vx l) ≫ fillerMap F o ho h0 hn g (j.succAbove k) (j.succAbove l) =
      (F j hj).map (vx k) (vx l) ≫ eqToHom (by rw [ho j hj k, ho j hj l]) := by
  by_cases hkl : k ≤ l
  swap
  · exact hom_ext_of_not_le hkl _ _
  have hab := (Fin.strictMono_succAbove j).monotone hkl
  by_cases hne : j.succAbove k = 0 ∧ j.succAbove l = Fin.last (n + 2)
  swap
  · exact (congrArg (fun x => (thickδ j).map (vx k) (vx l) ≫ x)
      (fillerMap_eq_hornMap F o ho h0 hn g hab hne)).trans
        (hornMap_spec F o ho hF h0 hn j hj k l hab hne)
  obtain ⟨ha, hb⟩ := hne
  have hj0 : j ≠ 0 := by
    rintro rfl
    simp at ha
  have hjl : j ≠ Fin.last (n + 2) := by
    rintro rfl
    simp at hb
  obtain rfl : k = 0 := (Fin.succAbove_eq_zero_iff hj0).1 ha
  obtain rfl : l = Fin.last (n + 1) := (Fin.succAbove_eq_last_iff hjl).1 hb
  have hr := range_face_le_box h0 hn j hj ha hb
  refine (congrArg (fun x => (thickδ j).map (vx 0) (vx (Fin.last (n + 1))) ≫ x)
    (fillerMap_of_eq F o ho h0 hn g ha hb)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (Subcomplex.lift_ι _ hr).symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun x => Subcomplex.lift _ hr ≫ x)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hg))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (hface j hj ha hb _ (Subcomplex.lift_ι _ hr))).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg _ (eqToHom_trans _ _)

include hface in
/-- HTT 1.1.5.10, the faces of the filler: the faces `δ j` (`j ≠ i`) of the filler are the
given simplicial functors `F j`, so the filler fills the inner horn. -/
theorem filler_δ (j : Fin (n + 3)) (hj : j ≠ i) :
    (SimplicialNerve C).δ j (filler F hF o ho h0 hn g box hbox hg) = F j hj := by
  rw [simplicialNerve_δ]
  refine EnrichedFunctor.ext _ (fun X => (ho j hj X.as.down).symm) (fun X Y => ?_)
  exact (comp_eqToHom_iff _ _ _).2
    (fillerMap_face F hF o ho h0 hn g box hface hg j hj X.as.down Y.as.down)

end

/-- HTT 1.1.5.10 for the inner horn `Λ[n + 2, i]`, given the open-box map: if the mapping
spaces of `C` are Kan complexes and every compatible family of faces has a map on the open box
with the two gluing properties `BoxCompSpec`, `BoxFaceSpec`, then compatible families extend. -/
theorem facesExtend_of_box (C : Type u) [Category.{v} C] [SimplicialCategory C]
    (hC : ∀ X Y : C, KanComplex (sHom X Y)) (n : ℕ) (i : Fin (n + 3)) (h0 : 0 < i)
    (hn : i < Fin.last (n + 2))
    (hbox : ∀ (F : ∀ j : Fin (n + 3), j ≠ i → (SimplicialNerve C) _⦋n + 1⦌)
      (_ : horn.IsCompatible (fun j hj => yonedaEquiv.symm (F j hj))) (o : Fin (n + 3) → C)
      (ho : ∀ (j : Fin (n + 3)) (hj : j ≠ i) (k : Fin (n + 2)),
        (F j hj).obj (vx k) = o (j.succAbove k)),
      ∃ box : (thickeningOpenBox.{v} i h0 hn : SSet) ⟶ sHom (o 0) (o (Fin.last (n + 2))),
        BoxCompSpec F o ho h0 hn box ∧ BoxFaceSpec F o ho h0 hn box) :
    FacesExtend C n i := by
  intro F hF
  obtain ⟨o, ho⟩ := exists_hornObj F hF
  obtain ⟨box, hb, hf⟩ := hbox F hF o ho
  obtain ⟨g, hg⟩ := exists_extension_thickeningOpenBox i h0 hn box
  exact ⟨filler F hF o ho h0 hn g box hb hg, filler_δ F hF o ho h0 hn g box hb hf hg⟩

end Canon.Models.CoherentNerve
