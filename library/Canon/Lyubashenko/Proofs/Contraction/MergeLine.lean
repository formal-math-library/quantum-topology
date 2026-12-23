import Canon.Lyubashenko.Proofs.Contraction.Double
import Canon.Lyubashenko.Proofs.Contraction.Merge
import Canon.Lyubashenko.Proofs.Contraction.WordInterchange

/-!
# Merging the strands of a doubled line

One coupon on each bundle of a doubled line merges it to a line of single strands.  The merging
carries a doubled slice on upward strands to the slice.

## Main definitions

* `Lyubashenko.Contraction.mergeLine`: the coupons that merge a doubled line.

## Main results

* `Lyubashenko.Contraction.pullW_doubleSlice`: merging passes a doubled slice.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] (A U : C)

/-- The ends of a coloured line with doubled strands, of colours `A` and `U`. -/
abbrev bundle (a : TangleEnd (PUnit.{u + 1} ⊕ C)) : List (TangleEnd C) :=
  doubleEnd (fun _ => A) (fun _ => U) a

/-- A coloured line with doubled strands. -/
abbrev bundleLine (R : List (TangleEnd (PUnit.{u + 1} ⊕ C))) : List (TangleEnd C) :=
  doubleLine (fun _ => A) (fun _ => U) R

/-- An end with the product colour for a doubled strand. -/
abbrev wholeEnd : TangleEnd (PUnit.{u + 1} ⊕ C) → TangleEnd C :=
  Prod.map (Sum.elim (fun _ => A ⊗ U) _root_.id) _root_.id

/-- The coupon that merges one bundle. -/
def mergeBox : ∀ a : TangleEnd (PUnit.{u + 1} ⊕ C), Box C (bundle A U a) [wholeEnd A U a]
  | (.inl _, true) => mergeUp A U
  | (.inl _, false) => mergeDown A U
  | (.inr c, d) => 𝟙 (lineObj [(c, d)])

/-- The coupons that merge the bundles of a line, the leftmost first. -/
def mergeLine : List (TangleEnd (PUnit.{u + 1} ⊕ C)) → List (Sl C)
  | [] => []
  | a :: R => ⟨[], .coupon (mergeBox A U a), bundleLine A U R⟩ ::
      (mergeLine R).map (Slice.whisker · [wholeEnd A U a] [])

omit [BraidedCategory C] [Canon.RibbonCategory C] in
theorem isPath_mergeLine : ∀ R : List (TangleEnd (PUnit.{u + 1} ⊕ C)),
    IsPath (bundleLine A U R) (mergeLine A U R) (R.map (wholeEnd A U))
  | [] => rfl
  | a :: R => ⟨rfl, by
      simpa [Slice.tgt, Generator.tgt] using
        (isPath_mergeLine R).whisker [wholeEnd A U a] []⟩

omit [BraidedCategory C] [Canon.RibbonCategory C] in
theorem mergeLine_append : ∀ R R' : List (TangleEnd (PUnit.{u + 1} ⊕ C)),
    mergeLine A U (R ++ R') = (mergeLine A U R).map (Slice.whisker · [] (bundleLine A U R')) ++
      (mergeLine A U R').map (Slice.whisker · (R.map (wholeEnd A U)) [])
  | [], R' => by simp [mergeLine, Slice.whisker]
  | a :: R, R' => by
    simp [mergeLine, mergeLine_append R R', List.map_map, Function.comp_def, Slice.whisker,
      bundleLine, doubleLine, List.flatMap_append]

/-- The slice of whole colours of an elementary tangle on upward strands. -/
def wholeGen : Generator (PUnit.{u + 1} ⊕ C) (NoCoupon _) → Generator C (Box C)
  | .crossing a b o => .crossing (wholeEnd A U a) (wholeEnd A U b) o
  | .cup a => .cup (wholeEnd A U a)
  | .cap a => .cap (wholeEnd A U a)
  | .coupon box => nomatch box

/-- An elementary tangle whose named ends point up. -/
def IsUpward {κ : Type*} : Generator κ (NoCoupon κ) → Prop
  | .crossing a b _ => a.2 = true ∧ b.2 = true
  | .cup a => a.2 = true
  | .cap a => a.2 = true
  | .coupon box => nomatch box

/-- The doubled generator, with arbitrary coupons. -/
def bundleGen : Generator (PUnit.{u + 1} ⊕ C) (NoCoupon _) → List (Sl C)
  | .crossing a b o => braidWord o (bundle A U a) (bundle A U b)
  | .cup a => cupsWord (bundle A U a)
  | .cap a => capsWord (bundle A U a)
  | .coupon box => nomatch box

/-- Merging passes one doubled generator. -/
theorem evalEq_bundleGen : ∀ g : Generator (PUnit.{u + 1} ⊕ C) (NoCoupon _), IsUpward g →
    Same (bundleGen A U g ++ mergeLine A U g.tgt)
      (mergeLine A U g.src ++ [⟨[], wholeGen A U g, []⟩])
  | .crossing a b o, _ => by
    simpa [bundleGen, wholeGen, mergeLine, Generator.src, Generator.tgt, Slice.whisker,
      bundleLine, doubleLine] using
      evalEq_coupons_crossing (mergeBox A U a) (mergeBox A U b) o
  | .cup (.inl _, d), h => by
    obtain rfl : d = true := h
    exact evalEq_merge_cup A U
  | .cap (.inl _, d), h => by
    obtain rfl : d = true := h
    exact (fun ⟨s, t, p, q, e⟩ => ⟨s, t, q, p, e.symm⟩) (evalEq_merge_cap A U)
  | .cup (.inr c, d), h => by
    obtain rfl : d = true := h
    refine ⟨[], [(c, true), (c, false)], ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
    change 𝟙 (endsObject id []) ≫ Slice.eval id boxMap ⟨[], .cup (c, true), []⟩ ≫
        𝟙 (endsObject id [(c, true), (c, false)]) ≫
        Slice.eval id boxMap
          ⟨[], .coupon (show Box C [(c, true)] [(c, true)] from 𝟙 _), [(c, false)]⟩ ≫
        𝟙 (endsObject id [(c, true), (c, false)]) ≫
        Slice.eval id boxMap
          ⟨[(c, true)], .coupon (show Box C [(c, false)] [(c, false)] from 𝟙 _), []⟩ ≫
        𝟙 (endsObject id [(c, true), (c, false)]) =
      𝟙 (endsObject id []) ≫ Slice.eval id boxMap ⟨[], .cup (c, true), []⟩ ≫
        𝟙 (endsObject id [(c, true), (c, false)])
    simp only [Slice.eval, padEnds, Generator.eval, boxMap, cupMap, Generator.src, Generator.tgt,
      Slice.tgt, List.nil_append, List.cons_append, tensorList_cons, tensorList_nil,
      tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    dsimp [endObject, TangleEnd.flip]
    monoidal
  | .cap (.inr c, d), h => by
    obtain rfl : d = true := h
    refine ⟨[(c, true), (c, false)], [], ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    change 𝟙 (endsObject id [(c, true), (c, false)]) ≫
        Slice.eval id boxMap ⟨[], .cap (c, true), []⟩ ≫ 𝟙 (endsObject id []) =
      𝟙 (endsObject id [(c, true), (c, false)]) ≫
        Slice.eval id boxMap
          ⟨[], .coupon (show Box C [(c, true)] [(c, true)] from 𝟙 _), [(c, false)]⟩ ≫
        𝟙 (endsObject id [(c, true), (c, false)]) ≫
        Slice.eval id boxMap
          ⟨[(c, true)], .coupon (show Box C [(c, false)] [(c, false)] from 𝟙 _), []⟩ ≫
        𝟙 (endsObject id [(c, true), (c, false)]) ≫
        Slice.eval id boxMap ⟨[], .cap (c, true), []⟩ ≫ 𝟙 (endsObject id [])
    simp only [Slice.eval, padEnds, Generator.eval, boxMap, capMap, Generator.src, Generator.tgt,
      Slice.tgt, List.nil_append, List.cons_append, tensorList_cons, tensorList_nil,
      tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    dsimp [endObject, TangleEnd.flip]
    monoidal
  | .coupon box, _ => nomatch box

omit [BraidedCategory C] [Canon.RibbonCategory C] in
theorem isPath_bundleGen : ∀ g : Generator (PUnit.{u + 1} ⊕ C) (NoCoupon _),
    IsPath (bundleLine A U g.src) (bundleGen A U g) (bundleLine A U g.tgt)
  | .crossing a b o => by
    simpa [bundleGen, bundleLine, doubleLine, Generator.src, Generator.tgt] using
      isPath_braidWord (Coupon := Box C) o (bundle A U a) (bundle A U b)
  | .cup a => by
    simpa [bundleGen, bundleLine, doubleLine, Generator.src, Generator.tgt, doubleEnd_flip] using
      isPath_cupsWord (Coupon := Box C) (bundle A U a)
  | .cap a => by
    simpa [bundleGen, bundleLine, doubleLine, Generator.src, Generator.tgt, doubleEnd_flip] using
      isPath_capsWord (Coupon := Box C) (bundle A U a)
  | .coupon box => nomatch box

variable [HasZeroMorphisms C]

/-- Merging passes a doubled slice. -/
theorem pullW_doubleSlice (g : Generator (PUnit.{u + 1} ⊕ C) (NoCoupon _)) (hg : IsUpward g)
    (l r : List (TangleEnd (PUnit.{u + 1} ⊕ C))) (K : Val C) :
    pullW ((bundleGen A U g).map (Slice.whisker · (bundleLine A U l) (bundleLine A U r)))
        (pullW (mergeLine A U (l ++ (g.tgt ++ r))) K) (bundleLine A U (l ++ (g.src ++ r))) =
      pullW (mergeLine A U (l ++ (g.src ++ r)))
        (pullW [⟨l.map (wholeEnd A U), wholeGen A U g, r.map (wholeEnd A U)⟩] K)
        (bundleLine A U (l ++ (g.src ++ r))) := by
  have hflat : ∀ R R', bundleLine A U (R ++ R') = bundleLine A U R ++ bundleLine A U R' :=
    fun R R' => List.flatMap_append
  set x : Sl C := ⟨[], wholeGen A U g, []⟩
  have hx : IsPath (g.src.map (wholeEnd A U)) [x] (g.tgt.map (wholeEnd A U)) := by
    cases g with
    | coupon box => exact nomatch box
    | _ => simp [x, wholeGen, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt,
        TangleEnd.flip]
  have hu := isPath_mergeLine A U l
  have hm := isPath_mergeLine A U g.src
  have hm' := isPath_mergeLine A U g.tgt
  have hG := isPath_bundleGen A U g
  set u := mergeLine A U l
  set v := mergeLine A U r
  set gl := l.map (wholeEnd A U)
  set gt := g.tgt.map (wholeEnd A U)
  set gs := g.src.map (wholeEnd A U)
  set fs := bundleLine A U g.src
  set ft := bundleLine A U g.tgt
  set fr := bundleLine A U r
  set Y : Val C := pullW (v.map (Slice.whisker · (gl ++ gt) [])) K
  have eT : mergeLine A U (l ++ (g.tgt ++ r)) = u.map (Slice.whisker · [] (ft ++ fr)) ++
      ((mergeLine A U g.tgt).map (Slice.whisker · gl fr) ++
        v.map (Slice.whisker · (gl ++ gt) [])) := by
    rw [mergeLine_append, mergeLine_append, hflat]
    simp [gl, gt, fr, ft, u, v, Function.comp_def, Slice.whisker]
  have eS : mergeLine A U (l ++ (g.src ++ r)) = u.map (Slice.whisker · [] (fs ++ fr)) ++
      ((mergeLine A U g.src).map (Slice.whisker · gl fr) ++
        v.map (Slice.whisker · (gl ++ gs) [])) := by
    rw [mergeLine_append, mergeLine_append, hflat]
    simp [gl, gs, fr, fs, u, v, Function.comp_def, Slice.whisker]
  rw [eT, eS, pullW_append, pullW_append, pullW_append, pullW_append, hflat, hflat]
  have e₁ := pullW_exchange hu hG [] fr (pullW ((mergeLine A U g.tgt).map
    (Slice.whisker · gl fr)) Y)
  simp only [List.nil_append] at e₁
  refine e₁.symm.trans (pullW_congr (hu.whisker [] (fs ++ fr)) ?_)
  simp only [List.nil_append]
  have p₁ : IsPath (gl ++ (fs ++ fr))
      ((bundleGen A U g ++ mergeLine A U g.tgt).map (Slice.whisker · gl fr))
      (gl ++ (gt ++ fr)) := (hG.append hm').whisker gl fr
  have p₂ : IsPath (gl ++ (fs ++ fr))
      ((mergeLine A U g.src ++ [x]).map (Slice.whisker · gl fr))
      (gl ++ (gt ++ fr)) := (hm.append hx).whisker gl fr
  have e₂ := pullW_eq_of_evalEq (evalEq_bundleGen A U g hg) gl fr p₁ p₂ Y
  rw [List.map_append, List.map_append, pullW_append, pullW_append] at e₂
  refine e₂.trans (pullW_congr (hm.whisker gl fr) ?_)
  have e₃ := pullW_exchange hx (isPath_mergeLine A U r) gl [] K
  refine eq_of_line_eq (show _ = gl ++ (gs ++ (fr ++ [])) by simp) ?_
  simpa [Y, x, v, gl, gs, gt, fr, Slice.whisker] using e₃

end Lyubashenko.Contraction
