import Canon.Other.Proofs.Lemmas.Knot.Tangle.WordClosureIsotopy
import Canon.Lyubashenko.Proofs.Contraction.ClosedJoins
import Canon.Lyubashenko.Proofs.Contraction.CurlInsert
import Canon.Lyubashenko.Proofs.Contraction.SiteSlide
import Canon.Lyubashenko.Proofs.Contraction.SlideForm

/-!
# Band slides keep the contraction

With an element that absorbs a parallel strand and is fixed by the reversals of the legs, links
that differ by a band slide have one contraction.

## Main results

* `Lyubashenko.Contraction.linkVal_eq_of_isBandSlide`
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Canon.BraidWord Canon.BraidGroup Canon.CableFormula

noncomputable section

namespace Lyubashenko.Contraction

universe w v u

/-- The generators of an upward closed word above its first two minima point up. -/
theorem isUpward_siteRest {κ : Type w} {m : ℕ} (c : Fin (m + 2) → κ) (v : BraidWord (m + 2)) :
    ∀ x ∈ siteRest c v, IsUpward x.gen := by
  have hup : ∀ {n : ℕ} (c : Fin n → κ), ∀ a ∈ upEnds c, a.2 = true := fun c a ha => by
    rw [upEnds_eq_ofFn, List.mem_ofFn] at ha
    obtain ⟨q, rfl⟩ := ha
    rfl
  have hcups : ∀ S : List (TangleEnd κ), (∀ a ∈ S, a.2 = true) →
      ∀ y ∈ cupsWord (Coupon := NoCoupon κ) S, IsUpward y.gen := by
    intro S
    induction S with
    | nil => simp [cupsWord]
    | cons a S ih =>
      intro h y hy
      simp only [cupsWord, List.mem_cons, List.mem_map] at hy
      rcases hy with rfl | ⟨z, hz, rfl⟩
      · exact h a List.mem_cons_self
      · exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) z hz
  have hcaps : ∀ S : List (TangleEnd κ), (∀ a ∈ S, a.2 = true) →
      ∀ y ∈ capsWord (Coupon := NoCoupon κ) S, IsUpward y.gen := by
    intro S
    induction S with
    | nil => simp [capsWord]
    | cons a S ih =>
      intro h y hy
      simp only [capsWord, List.mem_append, List.mem_map, List.mem_singleton] at hy
      rcases hy with ⟨z, hz, rfl⟩ | rfl
      · exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) z hz
      · exact h a List.mem_cons_self
  have hletters : ∀ (w : BraidWord (m + 2)) (c : Fin (m + 2) → κ),
      ∀ y ∈ wordSlices (Coupon := NoCoupon κ) c w, IsUpward y.gen := by
    intro w
    induction w with
    | nil => simp [wordSlices]
    | cons p w ih =>
      intro c y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨rfl, rfl⟩
      · exact ih _ y hy
  intro x hx
  simp only [siteRest, bodyWord, List.mem_append, List.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | hx
  · exact hcups _ (hup _) y hy
  · exact hletters _ _ y hy
  · exact hcaps _ (hup _) x hx

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

/-- A crossing at the first two places moves below nested minima further in. -/
theorem sim_cups_cross (hj : IsRightDualCoend F j) (o : Bool) (a : List Ev) :
    ∀ (len k : ℕ) {D : List Bool}, 2 ≤ k →
      Valid ((List.range' k len).map (Ev.cup · true) ++ .cross 0 o :: a) D →
      Sim j α D ((List.range' k len).map (Ev.cup · true) ++ .cross 0 o :: a)
        (.cross 0 o :: ((List.range' k len).map (Ev.cup · true) ++ a))
  | 0, _, _, _, hV => Sim.refl hV
  | len + 1, k, D, hk, hV => by
    simp only [List.range'_succ, List.map_cons, List.cons_append] at hV ⊢
    have s : Sim j α D _ _ := Sim.cons (Ev.cup k true) hV fun D' hD' =>
      sim_cups_cross hj o a len (k + 1) (by omega) hD'
    exact s.trans (sim_cup_cross hj (Or.inl ⟨by omega, rfl⟩) s.right)

/-- A labelled closure is contracted as the events of its closed word. -/
theorem exists_closedDiagram {L : SpatialFramedLink} {n : ℕ} {f : Fin (n + 1) → Fin L.numComponents}
    {v : BraidWord (n + 1)}
    (h : IsLabelledClosure (ofWord (v.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1))) L
      (f ∘ Fin.rev)) :
    ∃ (hc : topColours f v = f)
      (d : SlicedTangle (Fin L.numComponents) (NoCoupon (Fin L.numComponents)) [] []),
      d.IsNumberedDiagram ∧ WordIsotopic [] [] d.slices
        (closeUp (cutClosure (Coupon := NoCoupon (Fin L.numComponents)) f v hc)).slices := by
  have hff : (f ∘ Fin.rev) ∘ Fin.rev = f := by
    rw [Function.comp_assoc, Fin.rev_involutive.comp_self, Function.comp_id]
  have hvv : ((v.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)).map
      (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) = v := map_rev_map_rev v
  obtain ⟨w', hw, hc', hd⟩ := h.exists_isNumberedDiagram
  have hc := h.topColours_rev
  have hi := wordIsotopic_closeUp ((f ∘ Fin.rev) ∘ Fin.rev) hw hc' hc
  revert hc' hd hc hi
  rw [hff, hvv]
  intro hc' hd hc hi
  exact ⟨hc, _, hd, hi⟩

/-- **A band slide keeps the contraction.** -/
theorem linkVal_eq_of_isBandSlide (hj : IsRightDualCoend F j) (hα : IsReversalFixed j α)
    (hab : IsAbsorbing j α) {A B : SpatialFramedLink} (h : A.IsBandSlide B) :
    linkVal j α A = linkVal j α B := by
  obtain ⟨m, N, v, s, zero, A', L, f, g, φ, hφ, hAA, hA, hf01, hs, hN, hzero, hL, hfr, hB⟩ :=
    exists_outerForm h
  rw [linkVal_congr hj hα hAA, ← linkVal_congr hj hα hB]
  obtain ⟨hcf, dA, hdA, eA⟩ := exists_closedDiagram hA
  obtain ⟨hcg, dL, hdL, eL⟩ := exists_closedDiagram hL
  -- the labels that tell the doubled component from the others
  let mark : Fin A'.numComponents → PUnit.{u + 1} ⊕ PUnit.{u + 1} :=
    fun k => if k = f 1 then .inl ⟨⟩ else .inr ⟨⟩
  set c := mark ∘ f
  have hc : topColours c v = c := by rw [topColours_comp, hcf]
  have c0 : c 0 = .inr ⟨⟩ := by simp [c, mark, hf01]
  have c1 : c 1 = .inl ⟨⟩ := by simp [c, mark]
  have hsc : ∀ q, s q =
      (doubleEnd (fun _ => PUnit.unit) (fun _ => PUnit.unit) (c q, true)).length := fun q => by
    rw [hs]
    by_cases e : f q = f 1 <;> simp [c, mark, e, doubleEnd]
  set T := siteRest c v
  have hT : IsPath siteLine.{u} T [] := by
    simpa [c0, c1] using isPath_siteRest c v hc
  have hJ : Joins T := by
    refine joins_siteRest hc (x := ⟨⟩) (fun q hq => ?_) c1 fun b hb q hq => ?_
    · revert hq
      rcases c q with ⟨⟩ | _ <;> simp
    have hq' : f q = f 1 := by
      by_contra e
      simp [c, mark, e] at hq
    set W : BraidWord (m + 2) := v.map (Prod.map Fin.rev _root_.id)
    have hstep : ∀ p, b (toPerm (ofWord W) p).rev = b p.rev := fun p => by
      have e := congrFun hb p.rev
      rw [show v = (W.map (Prod.map Fin.rev _root_.id) : BraidWord (m + 2)) from
        (map_rev_map_rev v).symm, topColours_map_rev] at e
      exact e
    have hcyc : (toPerm (ofWord W)).SameCycle q.rev (1 : Fin (m + 2)).rev :=
      (hA.apply_eq_iff _ _).1 (by simpa using hq')
    obtain ⟨k, hk⟩ := hcyc.exists_nat_pow_eq
    have hinv : ∀ (k : ℕ) p, b (((toPerm (ofWord W)) ^ k) p).rev = b p.rev := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => intro p; rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
    have e := hinv k q.rev
    rw [hk, Fin.rev_rev, Fin.rev_rev] at e
    exact e.symm
  -- the two closed words
  have eM : closedEvs (m + 2) (natLetters v) = .cup 0 true :: .cup 1 true :: evs T := by
    rw [← evs_closeUp c v hc, slices_eq_siteRest]
    rfl
  have eD : closedEvs (N + 3) (blockLetters v s) =
      .cup 0 true :: .cup 1 true :: .cup 2 true ::
        evs (doubleWord (fun _ => PUnit.unit) (fun _ => PUnit.unit) T) := by
    rw [← evs_doubleWord_closeUp _ _ c v hc hsc hN, slices_eq_siteRest, doubleWord_cons,
      doubleWord_cons, evs_append, evs_append]
    simp [c0, c1, doubleSlice, doubleEnd, cupsWord, evs, evOf, Slice.whisker, T]
  rw [linkVal_eq hj hα hdA.isComponentLabelled hdA.representsFramed]
  obtain ⟨p, q, eA⟩ := eA
  rw [zv_evs_eq_of_equivalent (d := dA) (d' := ⟨_, q⟩) hj eA]
  rw [show evs (closeUp (cutClosure (Coupon := NoCoupon _) f v hcf)).slices = _ from
    (evs_closeUp f v hcf).trans eM]
  rw [zv_site_slide hj hab hT (isUpward_siteRest c v) hJ]
  -- the slid link, with the curl on its first strand
  set W : BraidWord (N + 3) := (zero, false) :: toWord (N + 3) (blockLetters v s)
  obtain ⟨yL, hyL⟩ : ∃ yL, (closeUp (cutClosure (Coupon := NoCoupon _) g W hcg)).slices =
      ⟨[], .cup (g 0, true), []⟩ :: yL := by
    rw [slices_closeUp_cutClosure]
    exact ⟨_, rfl⟩
  have hp := (closeUp (cutClosure (Coupon := NoCoupon _) g W hcg)).isPath
  rw [hyL] at hp eL
  rw [linkVal_insertCurl hj hα hdL (x := [⟨[], .cup (g 0, true), []⟩]) (y := yL) (l := [])
    (a := (g 0, true)) (r := [(g 0, false)]) (by simpa using eL) ⟨rfl, rfl⟩ hp.2 hfr]
  have hy : evs yL = .cup 1 true :: .cup 2 true :: ((List.range' 3 N).map (Ev.cup · true) ++
      .cross 0 false :: (crossEvs (blockLetters v s) ++
        ((List.range' 0 (N + 3)).map Ev.cap).reverse)) := by
    have e := evs_closeUp g W hcg
    rw [hyL] at e
    have hn : natLetters W = (0, false) :: blockLetters v s := by
      show (Prod.map Fin.val id (zero, false)) :: natLetters (toWord _ _) = _
      rw [natLetters_toWord fun b hb => (add_two_le_of_mem_blockLetters hb).trans hN.le]
      simp [hzero]
    rw [hn] at e
    simpa [closedEvs, crossEvs, evs, evOf, List.range'_succ] using e
  have hrest : evs (doubleWord (fun _ => PUnit.unit) (fun _ => PUnit.unit) T) =
      (List.range' 3 N).map (Ev.cup · true) ++ (crossEvs (blockLetters v s) ++
        ((List.range' 0 (N + 3)).map Ev.cap).reverse) := by
    simpa [closedEvs, List.range'_succ] using eD.symm
  have hp' : IsPath [] (insertAt [⟨[], .cup (g 0, true), []⟩] [] (g 0, true) [(g 0, false)]
      yL true) [] :=
    IsPath.append (t := [(g 0, true), (g 0, false)]) ⟨rfl, rfl⟩
      (((isPath_curlWord (g 0, true) true).whisker [] [(g 0, false)]).append hp.2)
  have hV := valid_evs hp'
  simp only [insertAt, evs_append, hy] at hV ⊢
  rw [hrest]
  symm
  set b : List Ev := .cup 0 true :: (curlEvs true ++ [.cup 1 true, .cup 2 true])
  have e := (Sim.append (j := j) (α := α) b (by simpa [b, evs, evOf, Slice.whisker] using hV)
    fun D hD => sim_cups_cross hj false _ N 3 (by omega) hD).zv_eq [] rfl
      fun _ hn => absurd hn (Nat.not_lt_zero _)
  simpa [b, evs, evOf, Slice.whisker] using e

end Lyubashenko.Contraction
