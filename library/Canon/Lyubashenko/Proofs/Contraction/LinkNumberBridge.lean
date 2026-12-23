import Canon.Lemmas.Tangle.Ribbon.WordTops
import Canon.Lyubashenko.Proofs.Contraction.CutCups
import Canon.Lyubashenko.Proofs.Contraction.CutDiagram

/-!
# The number of a cut tangle is the contraction of its link

The number `φ(T_L, α)` of a tangle cut out of a framed link is the contraction of that link.

## Main results

* `Lyubashenko.Contraction.mate_of_isCutTangle`: the strings join the two ends of every cut.
* `Lyubashenko.Contraction.linkNumber_eq_linkVal`
-/

open CategoryTheory MonoidalCategory Autonomous
open TangleB.RibbonCat (sig signedObj)
open Canon Canon.SlicedTangle TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

/-- The label at a place of the line of the cuts. -/
theorem getElem?_flatMap_pairs : ∀ (m : ℕ) {n : ℕ}, n < 2 * m →
    ((List.range m).flatMap fun a => [a, a])[n]? = some (n / 2)
  | 0, _, hn => by omega
  | m + 1, n, hn => by
    have hlen : ((List.range m).flatMap fun a => [a, a]).length = 2 * m := by
      simp [List.length_flatMap]; omega
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_or_ge n (2 * m) with hn' | hn'
    · rw [List.getElem?_append_left (by omega)]; exact getElem?_flatMap_pairs m hn'
    · rw [List.getElem?_append_right (by omega), hlen]
      obtain rfl | rfl : n = 2 * m ∨ n = 2 * m + 1 := by omega
      · simp
      · simp; omega

/-- The word of a tangle of a link pairs the two ends of every cut. -/
theorem mate_of_isCutTangle {m : ℕ} {f : TangleB.FT.of (cutWord m) ⟶ TangleB.FT.of []}
    {K : Knot.FramedLink (ℝ × ℝ × ℝ) m} (hf : IsCutTangle f K) {W : List (WordCat.Slab sig)}
    (h : WordCat.IsPath (cutWord m) W [])
    (hW : (TangleB.FramedHom.stacking.wordClass W h :
      TangleB.FT.of (cutWord m) ⟶ TangleB.FT.of []) = f) {a : ℕ} (ha : a < m) :
    mate (W.map evOfSlab) (2 * a) = 2 * a + 1 := by
  have hlen : ∀ k, (cutWord k).length = 2 * k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => simp [cutWord, ih]; omega
  have hl : ((endLabels m).map Fin.val).length = 2 * m :=
    hf.2.1.length_eq.1.trans (hlen m)
  obtain ⟨vb, hfst, hsnd⟩ := TangleB.FramedHom.exists_coloured ((endLabels m).map Fin.val)
    (cutWord m) (hl.trans (hlen m).symm)
  subst hW
  have hA := hf.2.1
  rw [← hfst] at hA
  obtain ⟨w, hp, he⟩ := exists_slices_of_admits h hsnd hA
  have hlab : ∀ n (hn : n < 2 * m), vb[n]?.map Prod.fst = some (n / 2) := by
    intro n hn
    rw [← List.getElem?_map, hfst, map_val_endLabels]
    exact getElem?_flatMap_pairs m hn
  have hV : Valid (W.map evOfSlab) (vb.map Prod.snd) := hsnd ▸ valid_evOfSlab h
  have hm := hV.mate
  have hvb : vb.length = 2 * m := by
    have := congrArg List.length hsnd
    rw [List.length_map, hlen] at this; exact this
  have h2a : 2 * a < (vb.map Prod.snd).length := by rw [List.length_map, hvb]; omega
  have hlt := hm.lt _ h2a
  rw [List.length_map, hvb] at hlt
  have hne := hm.ne h2a
  have e := (he ▸ fit_evs hp : Fit (mate (W.map evOfSlab)) vb) (2 * a) (by omega)
  rw [hlab _ hlt, hlab _ (by omega), Option.some.injEq] at e
  omega

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {m : ℕ}
  {f : TangleB.FT.of (cutWord m) ⟶ TangleB.FT.of []} {K : Knot.FramedLink (ℝ × ℝ × ℝ) m}

/-- **The number of a tangle cut out of a framed link is the contraction of the link.** -/
theorem linkNumber_eq_linkVal (hθ : IsRibbon θ) (hF : IsDualCoend (𝟭 C) F i) {α : 𝟙_ C ⟶ F}
    (hα : letI := toOtherRibbonCategory θ hθ; IsReversalFixed (toRightCoendLeg i) α)
    {hf : IsCutTangle f K} {Φ : BraidRep.tensorPow F m ⟶ 𝟙_ C}
    (hΦ : IsInducedMorphism hθ (𝟭 C) hF hf Φ) :
    letI := toOtherRibbonCategory θ hθ
    linkNumber hθ (𝟭 C) hΦ α = linkVal (toRightCoendLeg i) α
      (K.mapLinear TangleB.tripleOfEuclid.symm).toPeriodOneFramed := by
  let _ := toOtherRibbonCategory θ hθ
  obtain ⟨W, h, hW⟩ := TangleB.FramedHom.stacking.exists_wordClass_eq f
  rw [linkVal_eq_zv_of_isCutTangle (isRightDualCoend_toRightCoendLeg hF) hα hf h hW,
    List.map_append, map_evOfSlab_cupSlabs]
  refine Eq.trans ?_ (zv_cutCups hF m (w := W.map evOfSlab) (valid_evOfSlab h)
    (fun a ha => mate_of_isCutTangle hf h hW ha) (Φ := Φ) fun X => ?_).symm
  · apply (Functor.preimage_map (F := 𝟭 C) _).trans
    simp
  · subst hW
    rw [Category.assoc, show (lineIso (cutColours m X)).hom ≫
        zv (toRightCoendLeg i) α (W.map evOfSlab) (cutColours m X) = _ from
      zv_evOfSlab hθ (fun _ => rfl) _ α h hf.1 (cutColours_map_snd m X)
        (hf.admits_cutColours X), ← cTangleMorphism_eq_cval hθ hf X]
    exact ((hΦ X).trans (Category.comp_id _)).symm

end Lyubashenko.Contraction
