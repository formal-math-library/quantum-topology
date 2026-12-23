/-
Subdivisions of fat graphs are homeomorphisms of thickenings.
-/
import Canon.Lemmas.Surface.FatGraph.InducedMap
import Canon.Lemmas.Surface.FatGraph.SpaceMap
import Canon.Lemmas.Surface.FatGraph.Subdivide
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Subdivisions

A map of graphs which cuts every dart into the darts of its image, each dart of the target
occurring once and following along the boundary as its parts do, cuts every strip of the
thickening into strips; so it is induced by a homeomorphism.

* `Surface.FatGraph.WalkMap.IsSubdivision`: such maps.
* `Surface.FatGraph.WalkMap.IsSubdivision.exists_isInducedBy`: they are induced.
-/

noncomputable section

open unitInterval

namespace Surface

namespace FatGraph

variable {X Y : FatGraph}

namespace WalkMap

/-- The map cuts the darts, and with them the strips, into those of the target. -/
structure IsSubdivision (w : WalkMap X Y) : Prop where
  /-- No image is empty. -/
  ne_nil : ∀ d, w.word d ≠ []
  /-- Each dart of the target is in one place of one image. -/
  bijective : Function.Bijective (Strand.over : Strand w.word → Y.Dart)
  /-- The parts of a dart follow each other along the boundary. -/
  next_inner : ∀ d i, (h : i + 1 < (w.word d).length) →
    Y.next ((w.word d)[i]'(i.lt_succ_self.trans h)) = (w.word d)[i + 1]
  /-- The last part of a dart is followed by the first of the next one. -/
  next_last : ∀ d, Y.next ((w.word d).getLast (ne_nil d)) =
    (w.word (X.next d)).head (ne_nil (X.next d))

variable {w : WalkMap X Y} (h : w.IsSubdivision)
include h

/-- A subdivision is induced by a homeomorphism of the thickenings. -/
theorem IsSubdivision.exists_isInducedBy : ∃ Φ, w.IsInducedBy Φ := by
  have hpos : ∀ d, 0 < (w.word d).length := fun d => List.length_pos_of_ne_nil (h.ne_nil d)
  let e : Strand w.word ≃ Y.Dart := Equiv.ofBijective _ h.bijective
  have hτ : ∀ s : Strand w.word, ∀ hi, e ⟨X.τ s.1, ⟨(w.word s.1).length - 1 - s.2, hi⟩⟩ =
      Y.τ (e s) := fun s hi => by
    have := s.2.2
    simp only [e, Equiv.ofBijective_apply, Strand.over, Fin.getElem_fin, w.word_τ, revWalk,
      List.getElem_map, List.getElem_reverse]
    congr 2
    omega
  -- where a point of a strip of the target lies in the strips of the source
  have hle : ∀ (s : Strand w.word) (t : I), ((s.2 : ℕ) : ℝ) + t ≤ ((w.word s.1).length : ℝ) := by
    intro s t
    have : ((s.2 : ℕ) : ℝ) + 1 ≤ (w.word s.1).length := by exact_mod_cast s.2.2
    linarith [t.2.2]
  let par : Strand w.word × I → I := fun p =>
    ⟨(((p.1.2 : ℕ) : ℝ) + p.2) / (w.word p.1.1).length,
      div_nonneg (add_nonneg (Nat.cast_nonneg _) p.2.2.1) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (hle p.1 p.2) (Nat.cast_nonneg _)⟩
  let c₀ : Y.Dart × I → X.Dart × I := fun p => ((e.symm p.1).1, par (e.symm p.1, p.2))
  have hpar : ∀ s : Strand w.word, Continuous fun t : I => par (s, t) := fun s =>
    Continuous.subtype_mk (f := fun t : I =>
      (((s.2 : ℕ) : ℝ) + t) / (w.word s.1).length) (by fun_prop) _
  have hc₀ : Continuous c₀ := continuous_prod_of_discrete_left.2 fun a =>
    show Continuous fun t : I => ((e.symm a).1, par (e.symm a, t)) from
      continuous_const.prodMk (hpar (e.symm a))
  let c : Y.Dart × I × NNReal → X.Dart × I × NNReal := fun q =>
    ((c₀ (q.1, q.2.1)).1, (c₀ (q.1, q.2.1)).2, q.2.2)
  have hcs : ∀ s t y, c (e s, t, y) = (s.1, par (s, t), y) := fun s t y => by
    simp only [c, c₀]
    rw [Equiv.symm_apply_apply]
  have hc : Topology.IsQuotientMap c := by
    have hcl : IsClosedMap c := ((Homeomorph.prodAssoc X.Dart I NNReal).isClosedMap.comp
      (hc₀.isProperMap.prodMap isProperMap_id).isClosedMap).comp
      (Homeomorph.prodAssoc Y.Dart I NNReal).symm.isClosedMap
    refine hcl.isQuotientMap (by fun_prop) ?_
    rintro ⟨d, t, y⟩
    set x : ℝ := ((w.word d).length : ℝ) * t with hx
    have hn : (1 : ℝ) ≤ (w.word d).length := by exact_mod_cast hpos d
    have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) t.2.1
    set i := min ⌊x⌋₊ ((w.word d).length - 1) with hi
    have hi' : i < (w.word d).length := by have := hpos d; omega
    have hlo : (i : ℝ) ≤ x :=
      (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le hx0)
    have hhi : x ≤ (i : ℝ) + 1 := by
      rcases le_total ⌊x⌋₊ ((w.word d).length - 1) with h' | h'
      · rw [hi, min_eq_left h']
        exact (Nat.lt_floor_add_one x).le
      · rw [hi, min_eq_right h', Nat.cast_sub (show 1 ≤ _ from hpos d), Nat.cast_one]
        nlinarith [t.2.2]
    refine ⟨(e ⟨d, ⟨i, hi'⟩⟩, ⟨x - i, by linarith, by linarith⟩, y), ?_⟩
    rw [hcs]
    simp only [Prod.mk.injEq, true_and, and_true]
    refine Subtype.ext ?_
    simp only [par, add_sub_cancel]
    rw [hx, mul_div_cancel_left₀ _ (by linarith)]
  -- the point of the thickening of the target over one of the source
  let F : X.Dart × I × NNReal → Y.Thickening := fun p =>
    let i : ℕ := min ⌊((w.word p.1).length : ℝ) * p.2.1⌋₊ ((w.word p.1).length - 1)
    Thickening.mk ((w.word p.1).getD i (w.base p.1))
      (Set.projIcc 0 1 zero_le_one (((w.word p.1).length : ℝ) * p.2.1 - i)) p.2.2
  have hFc : ∀ q, F (c q) = Thickening.mk q.1 q.2.1 q.2.2 := by
    rintro ⟨a, t, y⟩
    obtain ⟨s, rfl⟩ := e.surjective a
    have hn : ((w.word s.1).length : ℝ) ≠ 0 := by exact_mod_cast (hpos s.1).ne'
    have hi := s.2.2
    rw [hcs]
    simp only [F, par, mul_div_cancel₀ _ hn]
    have he : e s = (w.word s.1)[(s.2 : ℕ)] := rfl
    rcases t.2.2.lt_or_eq with ht | ht
    · have hfl : ⌊((s.2 : ℕ) : ℝ) + t⌋₊ = s.2 := by
        rw [add_comm, Nat.floor_add_natCast t.2.1, Nat.floor_eq_zero.2 ht, zero_add]
      rw [hfl, min_eq_left (by omega), List.getD_eq_getElem _ _ hi, add_sub_cancel_left,
        Set.projIcc_val, ← he]
    · obtain rfl : t = 1 := Subtype.ext ht
      have hfl : ⌊((s.2 : ℕ) : ℝ) + (1 : I)⌋₊ = s.2 + 1 := by
        rw [Set.Icc.coe_one, ← Nat.cast_add_one, Nat.floor_natCast]
      rw [hfl, Set.Icc.coe_one]
      rcases (show (s.2 : ℕ) + 1 ≤ (w.word s.1).length from hi).lt_or_eq with hlt | heq
      · rw [min_eq_left (by omega), List.getD_eq_getElem _ _ hlt, Nat.cast_add, Nat.cast_one,
          sub_self, Set.projIcc_left, he]
        refine Eq.trans ?_ (Quot.sound (StripGlue.side ((w.word s.1)[(s.2 : ℕ)]) y)).symm
        rw [h.next_inner s.1 _ hlt]
        rfl
      · rw [show min ((s.2 : ℕ) + 1) ((w.word s.1).length - 1) = s.2 by omega,
          List.getD_eq_getElem _ _ hi, add_sub_cancel_left, Set.projIcc_right, he]
        rfl
  obtain ⟨P, hP⟩ := w.exists_isSpaceMap
  have hFbot : ∀ d t, F (d, t, 0) = Y.toThickening (P (Space.mk d t)) := fun d t => by
    rw [hP d t, spaceFun, pathPoint, if_neg (h.ne_nil d)]
    rfl
  have hFend : ∀ d y, F (d, 1, y) = F (X.next d, 0, y) := by
    intro d y
    have := hpos d
    simp only [F, Set.Icc.coe_one, mul_one, Nat.floor_natCast, Set.Icc.coe_zero, mul_zero,
      Nat.floor_zero, Nat.zero_min, Nat.cast_zero, sub_zero, Set.projIcc_left]
    rw [min_eq_right (by omega), List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ (hpos _), Nat.cast_sub (by omega), Nat.cast_one, sub_sub_cancel,
      Set.projIcc_right, ← List.head_eq_getElem (h.ne_nil _), ← h.next_last d,
      ← List.getLast_eq_getElem (h.ne_nil d)]
    exact Quot.sound (StripGlue.side _ y)
  let Φ₀ : X.Thickening → Y.Thickening := Quot.lift F <| by
    rintro _ _ (⟨d, t⟩ | ⟨d, y⟩)
    · rw [hFbot, hFbot, mk_τ]
    · exact hFend d y
  have hquot : Topology.IsQuotientMap fun q => (Quot.mk X.StripGlue (c q) : X.Thickening) :=
    isQuotientMap_quot_mk.comp hc
  have hΦ₀ : Continuous Φ₀ := by
    refine hquot.continuous_iff.2 ?_
    exact (continuous_quot_mk : Continuous fun q : Y.Dart × I × NNReal =>
      (Thickening.mk q.1 q.2.1 q.2.2 : Y.Thickening)).congr fun q => (hFc q).symm
  let Ψ₀ : Y.Thickening → X.Thickening := Quot.lift (fun q => Quot.mk X.StripGlue (c q)) <| by
    rintro _ _ (⟨a, t⟩ | ⟨a, y⟩) <;> obtain ⟨s, rfl⟩ := e.surjective a
    · have hi := s.2.2
      have hl : (w.word (X.τ s.1)).length = (w.word s.1).length := w.length_word_reverse s.1
      rw [← hτ s (by omega)]
      rw [hcs, hcs]
      refine (Quot.sound (StripGlue.bottom s.1 (par (s, t)))).trans ?_
      refine congrArg (fun u => Quot.mk X.StripGlue (X.τ s.1, u, 0)) (Subtype.ext ?_)
      simp only [coe_symm_eq, par, hl]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      have hn : ((w.word s.1).length : ℝ) ≠ 0 := by exact_mod_cast (hpos s.1).ne'
      field_simp
      ring
    · have hi := s.2.2
      rw [hcs]
      rcases (show (s.2 : ℕ) + 1 ≤ (w.word s.1).length from hi).lt_or_eq with hlt | heq
      · have : Y.next (e s) = e ⟨s.1, ⟨s.2 + 1, hlt⟩⟩ := h.next_inner s.1 _ hlt
        rw [this, hcs]
        refine congrArg (fun u => Quot.mk X.StripGlue (s.1, u, y)) (Subtype.ext ?_)
        simp [par]
      · have : Y.next (e s) = e ⟨X.next s.1, ⟨0, hpos _⟩⟩ := by
          have hs : e s = (w.word s.1).getLast (h.ne_nil _) := by
            rw [List.getLast_eq_getElem]
            show (w.word s.1)[(s.2 : ℕ)] = _
            congr 1
            omega
          rw [hs, h.next_last, List.head_eq_getElem]
          rfl
        rw [this, hcs]
        have h1 : par (s, 1) = 1 := Subtype.ext (by
          simp only [par, Set.Icc.coe_one]
          rw [show ((s.2 : ℕ) : ℝ) + 1 = (w.word s.1).length by exact_mod_cast heq]
          exact div_self (by exact_mod_cast (hpos s.1).ne'))
        have h0 : par (⟨X.next s.1, ⟨0, hpos _⟩⟩, 0) = 0 := Subtype.ext (by simp [par])
        rw [h1, h0]
        exact Quot.sound (StripGlue.side s.1 y)
  have hleft : ∀ z, Ψ₀ (Φ₀ z) = z := fun z => by
    obtain ⟨q, rfl⟩ := hquot.surjective z
    show Ψ₀ (F (c q)) = _
    rw [hFc q]
    rfl
  have hright : ∀ z, Φ₀ (Ψ₀ z) = z := fun z => by
    induction z using Quot.ind with
    | mk q => exact hFc q
  have hΨ₀ : Continuous Ψ₀ := continuous_quot_lift _ hquot.continuous
  refine ⟨⟨⟨Φ₀, Ψ₀, hleft, hright⟩, hΦ₀, hΨ₀⟩, P, hP, ?_⟩
  rw [show Y.toThickening.comp P = (⟨Φ₀, hΦ₀⟩ : C(X.Thickening, Y.Thickening)).comp X.toThickening
    from ContinuousMap.ext fun z => by
      induction z using Quot.ind with
      | mk p => exact (hFbot p.1 p.2).symm]
  exact ContinuousMap.Homotopic.refl _

end WalkMap

end FatGraph

end Surface

end
