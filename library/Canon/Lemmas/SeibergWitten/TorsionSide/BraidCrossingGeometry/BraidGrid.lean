/-
Closed braids with every crossing in a box, twisted at any of them.
-/
import Canon.Lemmas.Braid.TwistGrid
import Canon.Lemmas.Kirby.CrossingCircle.TwistFamily
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BraidSmoothing

/-!
# Grids of twists at the crossings of a closed braid

Around a crossing of a closed braid all other letters may be drawn straight at once, each in its
box.  The numbers of twists at these boxes make a grid of links, with the crossing, its switch and
its oriented smoothing.  At the numbers `0` and `1` these are closures of the words with the given
senses of the letters.  So a function of links with the value of a braid on its closures, which is
affine along twists and satisfies the skein relation up to a sign at every box, extends the
values of the braids to grids of twists.

## Main definitions

* `SeibergWitten.TorsionSide.gridSteps`: the steps, switched where they are twisted once.
* `SeibergWitten.TorsionSide.gridBox`: the boxes of the other letters.

## Main results

* `SeibergWitten.TorsionSide.hasTwistGrid_of_linkValue`: the grids of twists.
-/

open Kirby.CrossingCircle Braid Braid.ClosedBraid Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Kirby.CrossingCircle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- An oriented smoothing is carried by an injection which fixes the window. -/
theorem IsSmoothing.map_of_fix {m m₀ : ℕ} {L L' : Knot.Link (𝓡 3) M m} {Φ : ℝ × ℂ → M}
    {L₀ L₀' : Knot.Link (𝓡 3) M m₀} (hs : IsSmoothing L Φ L₀) {T : M → M} (hT : Injective T)
    (hfix : ∀ x ∈ Φ '' window, T x = x) (hL : ∀ c t, L' c t = T (L c t))
    (hL₀ : ∀ c t, L₀' c t = T (L₀ c t)) : IsSmoothing L' Φ L₀' := by
  have hc : L'.carrier = T '' L.carrier := by
    simp only [Knot.Link.carrier, image_iUnion, ← range_comp]
    exact iUnion_congr fun c => congrArg range (funext (hL c))
  have hc₀ : L₀'.carrier = T '' L₀.carrier := by
    simp only [Knot.Link.carrier, image_iUnion, ← range_comp]
    exact iUnion_congr fun c => congrArg range (funext (hL₀ c))
  have hW : T '' (Φ '' window) = Φ '' window := by
    rw [image_congr hfix, image_id']
  refine ⟨fun q hq => ?_, ?_, fun c t ht => ?_⟩
  · rw [hc₀, ← hs.inside q hq]
    conv_lhs => rw [← hfix _ (mem_image_of_mem Φ hq)]
    exact hT.mem_set_image
  · conv_lhs => rw [hc₀, ← hW, ← image_sdiff hT, hs.outside, image_sdiff hT, ← hc, hW]
  · obtain ⟨k, s, r, hr, hev⟩ := hs.locally c t fun e => ht <| by
      rw [hL₀, hfix _ (image_mono core_subset_window e)]
      exact e
    refine ⟨k, s, r, hr, hev.mono fun τ hτ => ?_⟩
    rw [hL₀, hL, hτ]

end Kirby.CrossingCircle

namespace SeibergWitten.TorsionSide

variable {n : ℕ} (u : List (Fin (n - 1))) (c : BraidStep n) (v : List (Fin (n - 1)))
  (p : Fin u.length ⊕ Fin v.length → ℕ)

/-- The steps of the letters `u`, the step `c` and those of `v`: straight where the number of
twists is `0`, else switched. -/
def gridSteps : List (BraidStep n) :=
  List.ofFn (fun a => if p (.inl a) = 0 then straightStep (u.get a) else switchedStep (u.get a)) ++
    c :: List.ofFn (fun b =>
      if p (.inr b) = 0 then straightStep (v.get b) else switchedStep (v.get b))

/-- The boxes of the letters of `u` and `v`. -/
def gridBox : Fin u.length ⊕ Fin v.length → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)
  | .inl a => crossingBox n (u.get a).val a.val (u.length + 1 + v.length)
  | .inr b => crossingBox n (v.get b).val (u.length + 1 + b.val) (u.length + 1 + v.length)

theorem length_gridSteps : (gridSteps u c v p).length = u.length + 1 + v.length := by
  simp [gridSteps]
  omega

/-- The permutation does not depend on the twists. -/
theorem stepPerm_gridSteps :
    stepPerm (gridSteps u c v p) = stepPerm (gridSteps u c v 0) := by
  have h : ∀ {m : ℕ} (w : Fin m → Fin (n - 1)) (q : Fin m → ℕ),
      stepPerm (List.ofFn fun a => if q a = 0 then straightStep (w a) else switchedStep (w a)) =
        stepPerm (List.ofFn fun a => straightStep (w a)) := fun {m} w q => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.ofFn_succ, List.ofFn_succ, stepPerm_cons, stepPerm_cons, ih]
      congr 1
      split_ifs <;> rfl
  simp [gridSteps, stepPerm_append, h]

omit c p in
/-- The switched step has the permutation of the straight one. -/
theorem stepPerm_gridSteps_switched (i : Fin (n - 1)) (p : Fin u.length ⊕ Fin v.length → ℕ) :
    stepPerm (gridSteps u (switchedStep i) v p) = stepPerm (gridSteps u (straightStep i) v p) := by
  simp [gridSteps, stepPerm_append]
  rfl

/-- Boxes at different depths are disjoint. -/
theorem disjoint_crossingBox {i i' j j' ℓ : ℕ} (hi : i + 2 ≤ n) (hi' : i' + 2 ≤ n) (hj : j < ℓ)
    (hj' : j' < ℓ) (hne : j ≠ j') :
    Disjoint (crossingBox n i j ℓ '' window) (crossingBox n i' j' ℓ '' window) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
  obtain ⟨-, h⟩ := eq_of_cyl_eq (Nat.cast_pos.2 (Nat.zero_lt_of_lt hj))
    (crossingBox_depth_mem hj' hq') (crossingBox_depth_mem hj hq)
    (crossingBox_radius_pos hi' hq') (crossingBox_radius_pos hi hq) e
  have h1 := abs_lt.1 (abs_im_shear_lt hq)
  have h2 := abs_lt.1 (abs_im_shear_lt hq')
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : (j : ℝ) + 1 ≤ j' := by exact_mod_cast hlt
    linarith
  · have : (j' : ℝ) + 1 ≤ j := by exact_mod_cast hlt
    linarith

/-- The boxes of the letters are disjoint. -/
theorem pairwise_disjoint_gridBox :
    Pairwise (Disjoint on fun k => gridBox u v k '' window) := by
  intro k k' hne
  rcases k with a | b <;> rcases k' with a' | b' <;>
    refine disjoint_crossingBox ?_ ?_ ?_ ?_ ?_ <;> try omega
  · exact fun e => hne (congrArg Sum.inl (Fin.ext e))
  · exact fun e => hne (congrArg Sum.inr (Fin.ext (by omega)))

omit c p in
/-- They are disjoint from the box of the step between `u` and `v`. -/
theorem disjoint_gridBox (i : Fin (n - 1)) (k : Fin u.length ⊕ Fin v.length) :
    Disjoint (gridBox u v k '' window)
      (crossingBox n i.val u.length (u.length + 1 + v.length) '' window) := by
  rcases k with a | b <;> refine disjoint_crossingBox ?_ ?_ ?_ ?_ ?_ <;> omega

variable {m : ℕ} (f : Fin m → Fin n)

/-- Equal lists of steps have one link. -/
theorem stepLink_congr {w w' : List (BraidStep n)} (e : w = w')
    (hf : ∀ k : Fin n, ∃! j : Fin m, (stepPerm w).SameCycle (f j) k)
    (hf' : ∀ k : Fin n, ∃! j : Fin m, (stepPerm w').SameCycle (f j) k) :
    stepLink w f hf = stepLink w' f hf' := by
  subst e
  rfl

/-- **A letter that is not twisted has its box, and the twist switches it.** -/
theorem isBox_gridBox {k : Fin u.length ⊕ Fin v.length} (hk : p k = 0)
    (hf : ∀ l : Fin n, ∃! j : Fin m, (stepPerm (gridSteps u c v p)).SameCycle (f j) l)
    (hf' : ∀ l : Fin n, ∃! j : Fin m,
      (stepPerm (gridSteps u c v (update p k 1))).SameCycle (f j) l) :
    ∃ a b, IsBox (stepLink (gridSteps u c v p) f hf) a b (gridBox u v k) ∧
      ∀ j t, twistMap (gridBox u v k) (stepLink (gridSteps u c v p) f hf j t) =
        stepLink (gridSteps u c v (update p k 1)) f hf' j t := by
  obtain ⟨pre, i, post, hs, hs', hΦ⟩ : ∃ pre i post,
      gridSteps u c v p = pre ++ straightStep i :: post ∧
      gridSteps u c v (update p k 1) = pre ++ switchedStep i :: post ∧
      gridBox u v k = crossingBox n i.val pre.length (pre ++ straightStep i :: post).length := by
    rcases k with a | b
    · refine ⟨(List.ofFn fun a => if p (.inl a) = 0 then straightStep (u.get a)
          else switchedStep (u.get a)).take a, u.get a,
        (List.ofFn fun a => if p (.inl a) = 0 then straightStep (u.get a)
          else switchedStep (u.get a)).drop (a + 1) ++ c :: List.ofFn fun b =>
            if p (.inr b) = 0 then straightStep (v.get b) else switchedStep (v.get b), ?_, ?_, ?_⟩
      · conv_lhs => rw [gridSteps, ← List.take_append_drop a.val (List.ofFn _),
          List.drop_eq_getElem_cons (by simp)]
        simp [hk]
      · have e : (List.ofFn fun a' => if update p (.inl a) 1 (.inl a') = 0 then
            straightStep (u.get a') else switchedStep (u.get a')) =
            (List.ofFn fun a => if p (.inl a) = 0 then straightStep (u.get a)
              else switchedStep (u.get a)).set a (switchedStep (u.get a)) := by
          refine List.ext_getElem (by simp) fun l h₁ h₂ => ?_
          rw [List.getElem_set, List.getElem_ofFn]
          rcases eq_or_ne a.val l with e | e
          · subst e
            simp
          · rw [if_neg e, List.getElem_ofFn, update_of_ne]
            exact fun h => e (congrArg Fin.val (Sum.inl_injective h)).symm
        simp only [gridSteps, update_of_ne (Sum.inr_ne_inl), e]
        rw [List.set_eq_take_cons_drop _ (by simp)]
        simp
      · simp only [gridBox, List.length_append, List.length_cons, List.length_take,
          List.length_drop, List.length_ofFn]
        congr 1 <;> omega
    · refine ⟨List.ofFn (fun a => if p (.inl a) = 0 then straightStep (u.get a)
          else switchedStep (u.get a)) ++ c :: (List.ofFn fun b => if p (.inr b) = 0 then
            straightStep (v.get b) else switchedStep (v.get b)).take b, v.get b,
        (List.ofFn fun b => if p (.inr b) = 0 then straightStep (v.get b)
          else switchedStep (v.get b)).drop (b + 1), ?_, ?_, ?_⟩
      · conv_lhs => rw [gridSteps]; arg 2; arg 2; rw [← List.take_append_drop b.val (List.ofFn _),
          List.drop_eq_getElem_cons (by simp)]
        simp [hk]
      · have e : (List.ofFn fun b' => if update p (.inr b) 1 (.inr b') = 0 then
            straightStep (v.get b') else switchedStep (v.get b')) =
            (List.ofFn fun b => if p (.inr b) = 0 then straightStep (v.get b)
              else switchedStep (v.get b)).set b (switchedStep (v.get b)) := by
          refine List.ext_getElem (by simp) fun l h₁ h₂ => ?_
          rw [List.getElem_set, List.getElem_ofFn]
          rcases eq_or_ne b.val l with e | e
          · subst e
            simp
          · rw [if_neg e, List.getElem_ofFn, update_of_ne]
            exact fun h => e (congrArg Fin.val (Sum.inr_injective h)).symm
        simp only [gridSteps, update_of_ne (Sum.inl_ne_inr), e]
        rw [List.set_eq_take_cons_drop _ (by simp)]
        simp
      · simp only [gridBox, List.length_append, List.length_cons, List.length_take,
          List.length_drop, List.length_ofFn]
        congr 1 <;> omega
  obtain ⟨a, b, hbox, htw⟩ :=
    isBox_crossingBox pre i post f (hs ▸ hf) (hs' ▸ hf')
  rw [stepLink_congr f hs hf (hs ▸ hf), stepLink_congr f hs' hf' (hs' ▸ hf'), hΦ]
  exact ⟨a, b, hbox, htw⟩

/-- **Letters twisted once are switched.** -/
theorem twistsMap_stepLink (hp : ∀ k, p k ≤ 1)
    (hf : ∀ l : Fin n, ∃! j : Fin m, (stepPerm (gridSteps u c v 0)).SameCycle (f j) l)
    (hf' : ∀ l : Fin n, ∃! j : Fin m, (stepPerm (gridSteps u c v p)).SameCycle (f j) l)
    (j : Fin m) (t : ℝ) :
    twistsMap (gridBox u v) p (stepLink (gridSteps u c v 0) f hf j t) =
      stepLink (gridSteps u c v p) f hf' j t := by
  have hfz : ∀ q k l, ∃! j : Fin m,
      (stepPerm (gridSteps u c v (update q k 0))).SameCycle (f j) l := fun q k l => by
    rw [stepPerm_gridSteps]
    exact hf l
  have h0 : ∀ k, ∃ a b, IsBox (stepLink (gridSteps u c v 0) f hf) a b (gridBox u v k) := fun k => by
    obtain ⟨a, b, h, -⟩ := isBox_gridBox u c v 0 f (k := k) rfl hf
      (by rw [stepPerm_gridSteps]; exact hf)
    exact ⟨a, b, h⟩
  choose A B hAB using h0
  induction hs : ∑ k, p k generalizing p with
  | zero =>
    obtain rfl : p = 0 := funext fun k => Finset.sum_eq_zero_iff.1 hs k (Finset.mem_univ k)
    by_cases hx : ∃ k, stepLink (gridSteps u c v 0) f hf j t ∈ gridBox u v k '' window
    · obtain ⟨k, hk⟩ := hx
      exact twistsMap_eq_self_of_zero (pairwise_disjoint_gridBox u v) (k := k) rfl hk
    · exact twistsMap_of_notMem fun k hk => hx ⟨k, hk⟩
  | succ s ih =>
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.trans_ne s.succ_ne_zero)
    have hk1 : p k = 1 := le_antisymm (hp k) (Nat.one_le_iff_ne_zero.2 hk)
    obtain ⟨q, hq, rfl⟩ : ∃ q, q k = 0 ∧ update q k 1 = p :=
      ⟨update p k 0, by simp, by rw [update_idem]; exact update_eq_self_iff.2 hk1.symm⟩
    have hfq : ∀ l : Fin n, ∃! j : Fin m, (stepPerm (gridSteps u c v q)).SameCycle (f j) l :=
      fun l => by
        rw [stepPerm_gridSteps]
        exact hf l
    have e := ih q (fun l => by
        rcases eq_or_ne l k with rfl | hne
        · simp [hq]
        · simpa [hne] using hp l) hfq (by
        have h1 := Finset.sum_update_of_mem (Finset.mem_univ k) q 1
        have h2 := Finset.add_sum_erase Finset.univ q (Finset.mem_univ k)
        rw [← Finset.erase_eq] at h1
        omega)
    obtain ⟨a, b, -, htw⟩ := isBox_gridBox u c v q f hq hfq hf'
    rw [← htw, ← e, twistMap_twistsMap hAB (pairwise_disjoint_gridBox u v), hq, zero_add]

omit m f in
/-- The step of a letter with a sense, twisted `q ≤ 1` times, is joined to its half circle. -/
private theorem isClosure_gridSteps_aux {l : ℕ} (w : Fin l → Fin (n - 1)) (q : Fin l → ℕ) :
    ∃ mid : List (BraidStep n),
      List.Forall₂ BraidStep.Joined
        ((List.ofFn fun a => (w a, decide (q a = 0))).map BraidStep.ofLetter) mid ∧
      List.Forall₂ BraidStep.Joined mid
        (List.ofFn fun a => if q a = 0 then straightStep (w a) else switchedStep (w a)) := by
  refine ⟨List.ofFn fun a => if q a = 0 then straightStep (w a) else
    ⟨w a, true, crossPath fun _ => 1, isStepPath_crossPath contDiff_const one_ne_zero⟩, ?_, ?_⟩ <;>
    refine List.forall₂_iff_get.2 ⟨by simp, fun l' h₁ h₂ => ?_⟩ <;>
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn] <;>
    split_ifs with h
  · simp only [h, decide_true]
    exact joined_straightStep _
  · simp only [h, decide_false]
    exact joined_straightStep_inv _
  · exact .refl _
  · exact joined_switchedStep _

omit c in
/-- Between two signed words a straight step gives a closure with the generator, a switched one
with its inverse, a smoothed one without. -/
theorem isClosure_gridSteps (i : Fin (n - 1))
    (hfs : ∀ l : Fin n, ∃! j : Fin m,
      (stepPerm (gridSteps u (straightStep i) v p)).SameCycle (f j) l)
    (hfw : ∀ l : Fin n, ∃! j : Fin m,
      (stepPerm (gridSteps u (switchedStep i) v p)).SameCycle (f j) l)
    {m₀ : ℕ} (f₀ : Fin m₀ → Fin n)
    (hf₀ : ∀ l : Fin n, ∃! j : Fin m₀,
      (stepPerm (gridSteps u (smoothedStep i) v p)).SameCycle (f₀ j) l) :
    let x := BraidGroup.mk n (FreeGroup.mk (List.ofFn fun a => (u.get a, decide (p (.inl a) = 0))))
    let y := BraidGroup.mk n (FreeGroup.mk (List.ofFn fun b => (v.get b, decide (p (.inr b) = 0))))
    IsClosure (x * BraidGroup.σ i * y) (stepLink (gridSteps u (straightStep i) v p) f hfs) ∧
      IsClosure (x * (BraidGroup.σ i)⁻¹ * y)
        (stepLink (gridSteps u (switchedStep i) v p) f hfw) ∧
      IsClosure (x * y) (stepLink (gridSteps u (smoothedStep i) v p) f₀ hf₀) := by
  obtain ⟨U, hU, hU'⟩ := isClosure_gridSteps_aux u.get fun a => p (.inl a)
  obtain ⟨V, hV, hV'⟩ := isClosure_gridSteps_aux v.get fun b => p (.inr b)
  set u' := List.ofFn fun a => (u.get a, decide (p (.inl a) = 0))
  set v' := List.ofFn fun b => (v.get b, decide (p (.inr b) = 0))
  have hmk : ∀ b : Bool, BraidGroup.mk n (FreeGroup.mk (u' ++ (i, b) :: v')) =
      BraidGroup.mk n (FreeGroup.mk u') * BraidGroup.mk n (FreeGroup.mk [(i, b)]) *
        BraidGroup.mk n (FreeGroup.mk v') := fun b => by
    rw [← map_mul, ← map_mul, FreeGroup.mul_mk, FreeGroup.mul_mk, List.append_assoc,
      List.singleton_append]
  have hfirst : ∀ {b : Bool} {s : BraidStep n}, (BraidStep.ofLetter (i, b)).Joined s →
      List.Forall₂ BraidStep.Joined ((u' ++ (i, b) :: v').map BraidStep.ofLetter)
        (U ++ s :: V) := fun {b s} hs => by
    rw [List.map_append, List.map_cons]
    exact List.rel_append hU (.cons hs hV)
  have hperm : ∀ {s s' : BraidStep n} {g : List (BraidStep n)} {r : ℕ} {φ : Fin r → Fin n},
      List.Forall₂ BraidStep.Joined g (gridSteps u s' v p) → s = s' →
      (∀ l : Fin n, ∃! j : Fin r, (stepPerm (gridSteps u s v p)).SameCycle (φ j) l) →
      ∀ l : Fin n, ∃! j : Fin r, (stepPerm g).SameCycle (φ j) l := by
    rintro s _ g r φ hg rfl hφ
    rwa [(exists_stepStrand_segment hg).1] at hφ
  refine ⟨?_, ?_, ?_⟩
  · have hj : List.Forall₂ BraidStep.Joined (U ++ straightStep i :: V)
        (gridSteps u (straightStep i) v p) := List.rel_append hU' (.cons (.refl _) hV')
    have h := (isClosure_stepLink (hfirst (joined_straightStep i)) f
      (hperm hj rfl hfs)).of_isotopic (stepLink_isotopic hj f (hperm hj rfl hfs) hfs)
    rwa [hmk, show (FreeGroup.mk [(i, true)] : FreeGroup (Fin (n - 1))) = FreeGroup.of i from rfl,
      BraidGroup.mk_of] at h
  · have hj : List.Forall₂ BraidStep.Joined
        (U ++ ⟨i, true, crossPath fun _ => 1, isStepPath_crossPath contDiff_const one_ne_zero⟩ :: V)
        (gridSteps u (switchedStep i) v p) :=
      List.rel_append hU' (.cons (joined_switchedStep i) hV')
    have h := (isClosure_stepLink (hfirst (joined_straightStep_inv i)) f
      (hperm hj rfl hfw)).of_isotopic (stepLink_isotopic hj f (hperm hj rfl hfw) hfw)
    rwa [hmk, show (FreeGroup.mk [(i, false)] : FreeGroup (Fin (n - 1))) = (FreeGroup.of i)⁻¹
      from rfl, map_inv, BraidGroup.mk_of] at h
  · have hj : List.Forall₂ BraidStep.Joined (U ++ smoothedStep i :: V)
        (gridSteps u (smoothedStep i) v p) := List.rel_append hU' (.cons (.refl _) hV')
    exact (isClosure_stepLink_rest u' i v' (List.rel_append hU (.cons (joined_smoothedStep i) hV))
      f₀ (hperm hj rfl hf₀)).of_isotopic (stepLink_isotopic hj f₀ (hperm hj rfl hf₀) hf₀)

omit u c v p f in
/-- **Values of links give grids of twists**: values of links which are those of the braids on
their closures, affine along twists and with the skein relation up to a sign at every box. -/
theorem hasTwistGrid_of_linkValue {R : Type*} [CommRing R] (z : R) (value : BraidGroup n → R)
    (F : ∀ {m : ℕ}, Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m → R)
    (hvalue : ∀ β {m : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
      IsClosure β L → F L = value β)
    (hprog : ∀ {m : ℕ} (L L' L'' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) {a b : Fin m}
      {Φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}, IsBox L a b Φ →
      (∀ j t, L' j t = twistMap Φ (L j t)) → (∀ j t, L'' j t = twistMap Φ (L' j t)) →
        F L + F L'' = F L' + F L')
    (hskein : ∀ {m m₀ : ℕ} (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
      (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m₀) {a b : Fin m}
      {Φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}, IsBox L a b Φ →
      (∀ j t, L' j t = twistMap Φ (L j t)) → IsSmoothing L Φ L₀ →
        ∃ ε : ℤˣ, F L - F L' = (ε : ℤ) • (z * F L₀))
    (i : Fin (n - 1)) : HasTwistGrid z value i := by
  intro u v
  set f := cycleMin (stepPerm (gridSteps u (straightStep i) v 0))
  set f₀ := cycleMin (stepPerm (gridSteps u (smoothedStep i) v 0))
  have hf := existsUnique_sameCycle_cycleMin (stepPerm (gridSteps u (straightStep i) v 0))
  have hf₀ := existsUnique_sameCycle_cycleMin (stepPerm (gridSteps u (smoothedStep i) v 0))
  have hf' : ∀ l : Fin n,
      ∃! j, (stepPerm (gridSteps u (switchedStep i) v 0)).SameCycle (f j) l := by
    rw [stepPerm_gridSteps_switched]
    exact hf
  have hd := pairwise_disjoint_gridBox u v
  have hbox : ∀ (c : BraidStep n) {m : ℕ} (φ : Fin m → Fin n)
      (hφ : ∀ l : Fin n, ∃! j, (stepPerm (gridSteps u c v 0)).SameCycle (φ j) l),
      ∃ A B : Fin u.length ⊕ Fin v.length → Fin m,
        ∀ k, IsBox (stepLink (gridSteps u c v 0) φ hφ) (A k) (B k) (gridBox u v k) := by
    intro c m φ hφ
    choose A B h _ using fun k => isBox_gridBox u c v 0 φ (k := k) rfl hφ
      (by rw [stepPerm_gridSteps]; exact hφ)
    exact ⟨A, B, h⟩
  obtain ⟨A, B, hAB⟩ := hbox (straightStep i) f hf
  obtain ⟨A', B', hAB'⟩ := hbox (switchedStep i) f hf'
  obtain ⟨A₀, B₀, hAB₀⟩ := hbox (smoothedStep i) f₀ hf₀
  choose S hS using exists_twistsLink hAB hd
  choose W hW using exists_twistsLink hAB' hd
  choose T hT using exists_twistsLink hAB₀ hd
  have haff : ∀ {m : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
      {A B : Fin u.length ⊕ Fin v.length → Fin m} (_ : ∀ k, IsBox L (A k) (B k) (gridBox u v k))
      (P : (Fin u.length ⊕ Fin v.length → ℕ) → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
      (_ : ∀ q j t, P q j t = twistsMap (gridBox u v) q (L j t))
      (p : Fin u.length ⊕ Fin v.length → Fin 3) k,
      F (P fun l => (update p k 0 l).val) + F (P fun l => (update p k 2 l).val) =
        F (P fun l => (update p k 1 l).val) + F (P fun l => (update p k 1 l).val) := by
    intro m L A B h P hP p k
    have hupd : ∀ b : Fin 3, (fun l => (update p k b l).val) =
        update (fun l => (update p k 0 l).val) k b.val := fun b => funext fun l => by
      rcases eq_or_ne l k with rfl | hne <;> simp [*]
    have hstep : ∀ b b' : Fin 3, b.val + 1 = b'.val → ∀ j t,
        P (fun l => (update p k b' l).val) j t =
          twistMap (gridBox u v k) (P (fun l => (update p k b l).val) j t) := by
      intro b b' e j t
      rw [hP, hP, twistMap_twistsMap h hd, hupd b', hupd b, update_self, update_idem, e]
    exact hprog _ _ _ (isBox_twistsLink h hd (hP _) (h k) fun x hx =>
      twistsMap_eq_self_of_zero hd (by simp) hx) (hstep 0 1 rfl) (hstep 1 2 rfl)
  refine ⟨_, inferInstance, inferInstance, fun p => F (T fun k => (p k).val),
    fun p => F (S fun k => (p k).val) - F (W fun k => (p k).val),
    haff hAB₀ T hT, fun p k => ?_, fun p => ?_, ?_⟩
  · linear_combination haff hAB S hS p k - haff hAB' W hW p k
  · set q := fun k => (p k).val
    obtain ⟨a, b, hc, htw⟩ := isBox_crossingBox
      (List.ofFn fun a => straightStep (u.get a)) i (List.ofFn fun b => straightStep (v.get b))
      f hf hf'
    have hΦ : ∀ k, Disjoint (gridBox u v k '' window) (crossingBox n i.val
        (List.ofFn fun a => straightStep (u.get a)).length
        (gridSteps u (straightStep i) v 0).length '' window) := by
      rw [length_gridSteps, List.length_ofFn]
      exact disjoint_gridBox u v i
    have hfix := fun x (hx : x ∈ _) => twistsMap_eq_self_of_disjoint q hΦ (x := x) hx
    refine hskein _ _ _ (isBox_twistsLink hAB hd (hS q) hc hfix) (fun j t => ?_) ?_
    · rw [hW, hS, twistMap_twistsMap_comm hAB hd q hc hΦ]
      exact congrArg _ (htw j t).symm
    · exact (isSmoothing_stepLink (List.ofFn fun a => straightStep (u.get a)) i
        (List.ofFn fun b => straightStep (v.get b)) f₀ hf₀ f hf).map_of_fix
        (twistsMap_injective hAB hd q) hfix (hS q) (hT q)
  · rintro u' v' rfl rfl
    set p : Fin (u'.map Prod.fst).length ⊕ Fin (v'.map Prod.fst).length → Fin 3 :=
      Sum.elim (fun a => bif (u'[a.val]'(by simpa using a.isLt)).2 then 0 else 1)
        (fun b => bif (v'[b.val]'(by simpa using b.isLt)).2 then 0 else 1)
    set q := fun k => (p k).val
    have hq : ∀ k, q k ≤ 1 := by
      rintro (a | b) <;> simp only [q, p, Sum.elim_inl, Sum.elim_inr]
      · cases (u'[a.val]'(by simpa using a.isLt)).2 <;> simp
      · cases (v'[b.val]'(by simpa using b.isLt)).2 <;> simp
    have hu : (List.ofFn fun a => ((u'.map Prod.fst).get a, decide (q (.inl a) = 0))) = u' :=
      List.ext_getElem (by simp) fun l h₁ h₂ => by
        rcases h : u'[l] with ⟨x, _ | _⟩ <;> simp [q, p, h]
    have hv : (List.ofFn fun b => ((v'.map Prod.fst).get b, decide (q (.inr b) = 0))) = v' :=
      List.ext_getElem (by simp) fun l h₁ h₂ => by
        rcases h : v'[l] with ⟨x, _ | _⟩ <;> simp [q, p, h]
    have hperm : ∀ c {r : ℕ} (φ : Fin r → Fin n),
        (∀ l, ∃! j, (stepPerm (gridSteps _ c _ 0)).SameCycle (φ j) l) →
          ∀ l, ∃! j, (stepPerm (gridSteps _ c _ q)).SameCycle (φ j) l := fun c r φ h => by
      rwa [stepPerm_gridSteps]
    have hcl := isClosure_gridSteps _ _ q f i (hperm _ f hf) (hperm _ f hf') f₀ (hperm _ f₀ hf₀)
    rw [hu, hv] at hcl
    refine ⟨p, ?_, ?_⟩
    · rw [← hvalue _ _ hcl.2.2]
      exact congrArg F (Knot.Link.ext fun j t =>
        (hT q j t).trans (twistsMap_stepLink _ _ _ q f₀ hq hf₀ _ j t))
    · rw [← hvalue _ _ hcl.1, ← hvalue _ _ hcl.2.1]
      exact congrArg₂ (fun x y => F x - F y)
        (Knot.Link.ext fun j t => (hS q j t).trans (twistsMap_stepLink _ _ _ q f hq hf _ j t))
        (Knot.Link.ext fun j t => (hW q j t).trans (twistsMap_stepLink _ _ _ q f hq hf' _ j t))

end SeibergWitten.TorsionSide

end
