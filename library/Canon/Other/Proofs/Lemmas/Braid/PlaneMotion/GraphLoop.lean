import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Laws

/-!
# Loops of one point along two graphs

A point that runs to a vertical line along one graph and comes back along another, all other
points at rest, has tracks as soon as the graphs miss the other points. Such loops along `f, g`
and along `g, h` make up the one along `f, h`, so a commutator with the long loop splits into
conjugated commutators with the short ones. A translation of a bundle round a point at rest is
homotopic to the opposite motion of that point round the bundle.
-/

noncomputable section

open Set
open scoped ContDiff commutatorElement
open Real (smoothTransition)

namespace Canon.PlaneMotion

variable {C S : Set ℂ}

open Classical in
/-- The tracks in which only `e` moves, along `c`. -/
def moveOne (e : ℂ) (c : ℝ → ℂ) (q : ℂ) (z : ℝ) : ℂ := if q = e then c z else q

lemma moveOne_self (e : ℂ) (c : ℝ → ℂ) (z : ℝ) : moveOne e c e z = c z := if_pos rfl

lemma moveOne_of_ne {e q : ℂ} (h : q ≠ e) (c : ℝ → ℂ) : moveOne e c q = fun _ => q :=
  funext fun _ => if_neg h

/-- A closed path of `e` in `C` that misses the other points gives tracks. -/
theorem isTracks_moveOne (hS : S ⊆ C) {e : ℂ} {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c)
    (hends : ∀ z ∉ Ioo (0 : ℝ) 1, c z = e) (hmem : ∀ z, c z ∈ C ∧ (c z ∈ S → c z = e)) :
    IsTracks C S (moveOne e c) where
  contDiff q _ := by
    rcases eq_or_ne q e with rfl | h
    · rw [show moveOne q c q = c from funext (moveOne_self q c)]
      exact hc
    · exact moveOne_of_ne h c ▸ contDiff_const
  ends q _ z hz := by
    rcases eq_or_ne q e with rfl | h
    · rw [moveOne_self, hends z hz]
    · rw [moveOne_of_ne h c]
  mem q hq z := by
    rcases eq_or_ne q e with rfl | h
    · exact moveOne_self q c z ▸ (hmem z).1
    · exact moveOne_of_ne h c ▸ hS hq
  injective q hq q' hq' z he := by
    rcases eq_or_ne q e with rfl | h <;> rcases eq_or_ne q' q with rfl | h'
    · rfl
    · rw [moveOne_self, moveOne_of_ne h' c] at he
      exact ((hmem z).2 (he ▸ hq')).symm.trans he
    · rfl
    rcases eq_or_ne q' e with rfl | h''
    · rw [moveOne_self, moveOne_of_ne h c] at he
      exact he.trans ((hmem z).2 (he ▸ hq))
    · rw [moveOne_of_ne h c, moveOne_of_ne h'' c] at he
      exact he

/-- The point of a graph over `x`. -/
def graphPoint (f : ℝ → ℝ) (x : ℝ) : ℂ := ⟨x, f x⟩

lemma contDiff_graphPoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ}
    {x : X → ℝ} (hf : ContDiff ℝ ∞ f) (hx : ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞ fun a => (⟨x a, f a⟩ : ℂ) :=
  have e : (fun a => (⟨x a, f a⟩ : ℂ)) = fun a => (x a : ℂ) + (f a : ℂ) * Complex.I :=
    funext fun a => by apply Complex.ext <;> simp
  e ▸ (Complex.ofRealCLM.contDiff.comp hx).add
    ((Complex.ofRealCLM.contDiff.comp hf).mul contDiff_const)

/-- The graph of `f` between `e` and the vertical line at `r` lies in `C`, starts at `e` and
misses the other points of `S`. -/
structure IsClearGraph (C S : Set ℂ) (e : ℂ) (r : ℝ) (f : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ f
  start : f e.re = e.im
  clear : ∀ x ∈ uIcc e.re r, graphPoint f x ∈ C ∧ (graphPoint f x ∈ S → graphPoint f x = e)

/-- The abscissa at the time `t` on the way from `a` to `r`. -/
def wayPoint (a r t : ℝ) : ℝ := a + (r - a) * t

lemma wayPoint_mem (a r : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : wayPoint a r t ∈ uIcc a r := by
  rw [← segment_eq_uIcc]
  exact ⟨1 - t, t, sub_nonneg.2 ht.2, ht.1, sub_add_cancel _ _, by simp [wayPoint]; ring⟩

@[simp] lemma wayPoint_zero (a r : ℝ) : wayPoint a r 0 = a := by simp [wayPoint]

@[simp] lemma wayPoint_one (a r : ℝ) : wayPoint a r 1 = r := by simp [wayPoint]

/-- Out along `f` with progress `u` and back along `g` with progress `v`. -/
def legs (e : ℂ) (r : ℝ) (f g : ℝ → ℝ) (u v : ℝ) : ℂ :=
  graphPoint f (wayPoint e.re r u) + (graphPoint g (wayPoint e.re r v) - graphPoint g r)

/-- The loop of `e` out along `f` to the line at `r` and back along `g`, the others at rest. -/
def graphLoop (e : ℂ) (r : ℝ) (f g : ℝ → ℝ) : ℂ → ℝ → ℂ :=
  moveOne e fun z => legs e r f g (smoothTransition (2 * z)) (smoothTransition (2 - 2 * z))

namespace IsClearGraph

variable {e : ℂ} {r : ℝ} {f g h : ℝ → ℝ} (hf : IsClearGraph C S e r f)
  (hg : IsClearGraph C S e r g) (hfg : f r = g r) (hh : IsClearGraph C S e r h) (hgh : g r = h r)

include hf in
lemma graphPoint_start : graphPoint f e.re = e := Complex.ext rfl hf.start

include hf hg hfg in
lemma legs_clear {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (h : u = 1 ∨ v = 1) :
    legs e r f g u v ∈ C ∧ (legs e r f g u v ∈ S → legs e r f g u v = e) := by
  have hr : graphPoint f r = graphPoint g r := Complex.ext rfl hfg
  rcases h with rfl | rfl
  · rw [show legs e r f g 1 v = graphPoint g (wayPoint e.re r v) by simp [legs, hr]]
    exact hg.clear _ (wayPoint_mem _ _ hv)
  · rw [show legs e r f g u 1 = graphPoint f (wayPoint e.re r u) by simp [legs]]
    exact hf.clear _ (wayPoint_mem _ _ hu)

include hf hg hfg in
lemma legs_start {u v : ℝ} (h : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) : legs e r f g u v = e := by
  have hr : graphPoint f r = graphPoint g r := Complex.ext rfl hfg
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [legs, hf.graphPoint_start]
  · simp [legs, hr, hg.graphPoint_start]

include hf hg hfg in
/-- The loop gives tracks. -/
theorem isTracks_graphLoop (hS : S ⊆ C) : IsTracks C S (graphLoop e r f g) := by
  refine isTracks_moveOne hS ?_ (fun z hz => hf.legs_start hg hfg ?_) fun z => hf.legs_clear hg hfg
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩ ?_
  · have hw : ∀ {a : ℝ → ℝ}, ContDiff ℝ ∞ a →
        ContDiff ℝ ∞ fun z => wayPoint e.re r (smoothTransition (a z)) :=
      fun ha => contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.comp ha))
    have hu := hw (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun z : ℝ => 2 * z)
    have hv := hw (contDiff_const.sub (contDiff_const.mul contDiff_id) :
      ContDiff ℝ ∞ fun z : ℝ => 2 - 2 * z)
    exact (contDiff_graphPoint (hf.contDiff.comp hu) hu).add
      ((contDiff_graphPoint (hg.contDiff.comp hv) hv).sub contDiff_const)
  · rcases not_and_or.1 hz with h | h <;> rw [not_lt] at h
    · exact Or.inl ⟨smoothTransition.zero_of_nonpos (by linarith),
        smoothTransition.one_of_one_le (by linarith)⟩
    · exact Or.inr ⟨smoothTransition.one_of_one_le (by linarith),
        smoothTransition.zero_of_nonpos (by linarith)⟩
  · rcases le_total z (1 / 2) with h | h
    · exact Or.inr (smoothTransition.one_of_one_le (by linarith))
    · exact Or.inl (smoothTransition.one_of_one_le (by linarith))

/-- The progress of the middle excursion. -/
private def middleTime (z : ℝ) : ℝ := smoothTransition (2 - 4 * z) + smoothTransition (4 * z - 2)

/-- Out along `f`, an excursion back along `g` drawn towards the line as `s` grows, back along
`h`. -/
private def excursion (e : ℂ) (r : ℝ) (f g h : ℝ → ℝ) (s z : ℝ) : ℂ :=
  legs e r f h (smoothTransition (4 * z)) (smoothTransition (4 - 4 * z)) +
    (graphPoint g (wayPoint e.re r (1 - (1 - s) * (1 - middleTime z))) - graphPoint g r)

/-- Out along `f` and back along `h`, the wait at the line shrinking as `s` grows. -/
private def shortcut (e : ℂ) (r : ℝ) (f h : ℝ → ℝ) (s z : ℝ) : ℂ :=
  legs e r f h (smoothTransition ((4 - 2 * s) * z)) (smoothTransition ((4 - 2 * s) * (1 - z)))

private lemma middleTime_mem (z : ℝ) : middleTime z ∈ Icc (0 : ℝ) 1 := by
  rcases le_total z (1 / 2) with h | h
  · rw [middleTime, smoothTransition.zero_of_nonpos (show 4 * z - 2 ≤ 0 by linarith), add_zero]
    exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  · rw [middleTime, smoothTransition.zero_of_nonpos (show 2 - 4 * z ≤ 0 by linarith), zero_add]
    exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

private lemma contDiff_wayPoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (a r : ℝ)
    {t : X → ℝ} (ht : ContDiff ℝ ∞ t) : ContDiff ℝ ∞ fun x => wayPoint a r (t x) :=
  contDiff_const.add (contDiff_const.mul ht)

private lemma contDiff_legs {e : ℂ} {r : ℝ} {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {a b : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ fun x => legs e r f g (smoothTransition (a x)) (smoothTransition (b x)) :=
  (contDiff_graphPoint (hf.comp (contDiff_wayPoint _ _ (smoothTransition.contDiff.comp ha)))
    (contDiff_wayPoint _ _ (smoothTransition.contDiff.comp ha))).add
    ((contDiff_graphPoint (hg.comp (contDiff_wayPoint _ _ (smoothTransition.contDiff.comp hb)))
      (contDiff_wayPoint _ _ (smoothTransition.contDiff.comp hb))).sub contDiff_const)

include hf hg hh in
private lemma contDiff_excursion :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => excursion e r f g h x.1 x.2 := by
  have hz4 : ContDiff ℝ ∞ fun x : ℝ × ℝ => 4 * x.2 := contDiff_const.mul contDiff_snd
  have hm : ContDiff ℝ ∞ fun x : ℝ × ℝ => middleTime x.2 :=
    (smoothTransition.contDiff.comp (contDiff_const.sub hz4)).add
      (smoothTransition.contDiff.comp (hz4.sub contDiff_const))
  have ht := contDiff_wayPoint e.re r (contDiff_const.sub
    ((contDiff_const.sub contDiff_fst).mul (contDiff_const.sub hm)) :
      ContDiff ℝ ∞ fun x : ℝ × ℝ => 1 - (1 - x.1) * (1 - middleTime x.2))
  exact (contDiff_legs hf.contDiff hh.contDiff hz4 (contDiff_const.sub hz4)).add
    ((contDiff_graphPoint (hg.contDiff.comp ht) ht).sub contDiff_const)

include hf hh in
private lemma contDiff_shortcut : ContDiff ℝ ∞ fun x : ℝ × ℝ => shortcut e r f h x.1 x.2 := by
  have hk : ContDiff ℝ ∞ fun x : ℝ × ℝ => 4 - 2 * x.1 :=
    contDiff_const.sub (contDiff_const.mul contDiff_fst)
  exact contDiff_legs hf.contDiff hh.contDiff (hk.mul contDiff_snd)
    (hk.mul (contDiff_const.sub contDiff_snd))

include hf hg hfg hh hgh in
private lemma isTracks_excursion (hS : S ⊆ C) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsTracks C S (moveOne e (excursion e r f g h s)) := by
  have hfh : f r = h r := hfg.trans hgh
  refine isTracks_moveOne hS ((hf.contDiff_excursion hg hh).comp
    (f := fun z : ℝ => (s, z)) (contDiff_const.prodMk contDiff_id)) (fun z hz => ?_) fun z => ?_
  · have hm : middleTime z = 1 := by
      rcases not_and_or.1 hz with h' | h' <;> rw [not_lt] at h'
      · rw [middleTime, smoothTransition.one_of_one_le (show 1 ≤ 2 - 4 * z by linarith),
          smoothTransition.zero_of_nonpos (show 4 * z - 2 ≤ 0 by linarith), add_zero]
      · rw [middleTime, smoothTransition.zero_of_nonpos (show 2 - 4 * z ≤ 0 by linarith),
          smoothTransition.one_of_one_le (show 1 ≤ 4 * z - 2 by linarith), zero_add]
    rw [excursion, hm, hf.legs_start hh hfh (v := smoothTransition (4 - 4 * z)) ?_]
    · simp
    · rcases not_and_or.1 hz with h' | h' <;> rw [not_lt] at h'
      · exact Or.inl ⟨smoothTransition.zero_of_nonpos (by linarith),
          smoothTransition.one_of_one_le (by linarith)⟩
      · exact Or.inr ⟨smoothTransition.one_of_one_le (by linarith),
          smoothTransition.zero_of_nonpos (by linarith)⟩
  · have hσ : ∀ t, smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
      ⟨smoothTransition.nonneg t, smoothTransition.le_one t⟩
    rcases le_total z (1 / 4) with h₁ | h₁
    · have hm : middleTime z = 1 := by
        rw [middleTime, smoothTransition.one_of_one_le (show 1 ≤ 2 - 4 * z by linarith),
          smoothTransition.zero_of_nonpos (show 4 * z - 2 ≤ 0 by linarith), add_zero]
      simpa [excursion, hm] using hf.legs_clear hh hfh (hσ (4 * z)) (hσ (4 - 4 * z))
        (Or.inr (smoothTransition.one_of_one_le (by linarith)))
    rcases le_total z (3 / 4) with h₂ | h₂
    · have hw : (1 - (1 - s) * (1 - middleTime z)) ∈ Icc (0 : ℝ) 1 := by
        obtain ⟨h₃, h₄⟩ := middleTime_mem z
        constructor <;> nlinarith [hs.1, hs.2]
      have hr : graphPoint f r = graphPoint g r := Complex.ext rfl hfg
      simpa [excursion, legs, smoothTransition.one_of_one_le (show 1 ≤ 4 * z by linarith),
        smoothTransition.one_of_one_le (show 1 ≤ 4 - 4 * z by linarith), hr] using
        hg.clear _ (wayPoint_mem _ r hw)
    · have hm : middleTime z = 1 := by
        rw [middleTime, smoothTransition.zero_of_nonpos (show 2 - 4 * z ≤ 0 by linarith),
          smoothTransition.one_of_one_le (show 1 ≤ 4 * z - 2 by linarith), zero_add]
      simpa [excursion, hm] using hf.legs_clear hh hfh (hσ (4 * z)) (hσ (4 - 4 * z))
        (Or.inl (smoothTransition.one_of_one_le (by linarith)))

include hf hfg hh hgh in
private lemma isTracks_shortcut (hS : S ⊆ C) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsTracks C S (moveOne e (shortcut e r f h s)) := by
  have hfh : f r = h r := hfg.trans hgh
  refine isTracks_moveOne hS ((hf.contDiff_shortcut hh).comp
    (f := fun z : ℝ => (s, z)) (contDiff_const.prodMk contDiff_id))
    (fun z hz => hf.legs_start hh hfh ?_) fun z => hf.legs_clear hh hfh
      ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
      ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩ ?_
  · rcases not_and_or.1 hz with h' | h' <;> rw [not_lt] at h'
    · exact Or.inl ⟨smoothTransition.zero_of_nonpos (by nlinarith [hs.2]),
        smoothTransition.one_of_one_le (by nlinarith [hs.2])⟩
    · exact Or.inr ⟨smoothTransition.one_of_one_le (by nlinarith [hs.2]),
        smoothTransition.zero_of_nonpos (by nlinarith [hs.2])⟩
  · rcases le_total z (1 / 2) with h' | h'
    · exact Or.inr (smoothTransition.one_of_one_le (by nlinarith [hs.2]))
    · exact Or.inl (smoothTransition.one_of_one_le (by nlinarith [hs.2]))

omit hh in
private lemma contDiff_moveOne {P : ℝ → ℝ → ℂ} (hP : ContDiff ℝ ∞ fun x : ℝ × ℝ => P x.1 x.2)
    (e q : ℂ) : ContDiff ℝ ∞ fun x : ℝ × ℝ => moveOne e (P x.1) q x.2 := by
  rcases eq_or_ne q e with rfl | hq
  · simpa only [moveOne_self] using hP
  · simpa only [moveOne_of_ne hq] using contDiff_const

include hg hgh in
private lemma excursion_zero (z : ℝ) : excursion e r f g h 0 z =
    concat (1 / 2) (graphLoop e r f g) (graphLoop e r g h) e z := by
  simp only [concat, graphLoop, moveOne_self, excursion, middleTime, legs, sub_zero, one_mul,
    sub_sub_cancel]
  rw [show 2 * (z / (1 / 2)) = 4 * z by ring,
    show 2 * ((z - 1 / 2) / (1 - 1 / 2)) = 4 * z - 2 by ring,
    show 2 - (4 * z - 2) = 4 - 4 * z by ring]
  have hr : graphPoint g r = graphPoint h r := Complex.ext rfl hgh
  rcases le_total z (1 / 2) with h' | h'
  · rw [smoothTransition.zero_of_nonpos (show 4 * z - 2 ≤ 0 by linarith), add_zero,
      wayPoint_zero, hg.graphPoint_start]
    ring
  · rw [smoothTransition.zero_of_nonpos (show 2 - 4 * z ≤ 0 by linarith), zero_add,
      wayPoint_zero, hg.graphPoint_start]
    ring

include hf hg hfg hh hgh in
/-- The loop along `f, g` and then the one along `g, h` is the loop along `f, h`. -/
theorem homotopic_concat_graphLoop (hS : S ⊆ C) :
    Homotopic C S (concat (1 / 2) (graphLoop e r f g) (graphLoop e r g h))
      (graphLoop e r f h) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine ((Homotopic.of_eq ((hf.isTracks_graphLoop hg hfg hS).concat
    (hg.isTracks_graphLoop hh hgh hS) ⟨by norm_num, by norm_num⟩)
    (δ := moveOne e (excursion e r f g h 0)) fun q _ => funext fun z => ?_).trans
    (.single (IsHomotopyStep.of_family (Γ := fun s => moveOne e (excursion e r f g h s))
      (fun q _ => contDiff_moveOne (hf.contDiff_excursion hg hh) e q)
      (fun s hs => hf.isTracks_excursion hg hfg hh hgh hS hs)
      (fun _ _ => rfl) fun _ _ => rfl))).trans
    ((Homotopic.of_eq (hf.isTracks_excursion hg hfg hh hgh hS h1)
      (δ := moveOne e (shortcut e r f h 0)) fun q _ => funext fun z => ?_).trans
      (.single (IsHomotopyStep.of_family (Γ := fun s => moveOne e (shortcut e r f h s))
        (fun q _ => contDiff_moveOne (hf.contDiff_shortcut hh) e q)
        (fun s hs => hf.isTracks_shortcut hfg hh hgh hS hs)
        (fun _ _ => rfl) fun q _ => funext fun z => ?_)))
  · rcases eq_or_ne q e with rfl | hq
    · rw [moveOne_self, hg.excursion_zero hgh]
    · simp [concat, graphLoop, moveOne_of_ne hq]
  · rcases eq_or_ne q e with rfl | hq
    · simp only [moveOne_self, excursion, shortcut]
      norm_num
      ring_nf
    · simp [moveOne_of_ne hq]
  · rcases eq_or_ne q e with rfl | hq
    · simp only [moveOne_self, graphLoop, shortcut]
      norm_num
      ring_nf
    · simp [graphLoop, moveOne_of_ne hq]

include hf hg hfg hh hgh in
/-- In the group of tracks the long loop is the product of the short ones. -/
theorem mk_graphLoop_mul (hS : S ⊆ C) :
    (TrackGroup.mk (hf.isTracks_graphLoop hg hfg hS) *
        TrackGroup.mk (hg.isTracks_graphLoop hh hgh hS) : TrackGroup hS) =
      TrackGroup.mk (hf.isTracks_graphLoop hh (hfg.trans hgh) hS) :=
  (TrackGroup.mk_eq_mk _ _).2 (hf.homotopic_concat_graphLoop hg hfg hh hgh hS)

end IsClearGraph

/-- Loops along graphs that move, missing the other points, are homotopic. -/
theorem homotopic_graphLoop (hS : S ⊆ C) {e : ℂ} {r : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    (hr : ContDiff ℝ ∞ r) (hf : ContDiff ℝ ∞ fun x : ℝ × ℝ => f x.1 x.2)
    (hg : ContDiff ℝ ∞ fun x : ℝ × ℝ => g x.1 x.2)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, IsClearGraph C S e (r s) (f s) ∧ IsClearGraph C S e (r s) (g s) ∧
      f s (r s) = g s (r s)) :
    Homotopic C S (graphLoop e (r 0) (f 0) (g 0)) (graphLoop e (r 1) (f 1) (g 1)) := by
  refine .single (IsHomotopyStep.of_family (Γ := fun s => graphLoop e (r s) (f s) (g s))
    (fun q _ => ?_) (fun s hs => (h s hs).1.isTracks_graphLoop (h s hs).2.1 (h s hs).2.2 hS)
    (fun _ _ => rfl) fun _ _ => rfl)
  rcases eq_or_ne q e with rfl | hq
  · have hw : ∀ {a : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ fun x : ℝ × ℝ =>
        wayPoint q.re (r x.1) (smoothTransition (a x)) := fun ha =>
      contDiff_const.add (((hr.comp contDiff_fst).sub contDiff_const).mul
        (smoothTransition.contDiff.comp ha))
    have hu := hw (contDiff_const.mul contDiff_snd : ContDiff ℝ ∞ fun x : ℝ × ℝ => 2 * x.2)
    have hv := hw (contDiff_const.sub (contDiff_const.mul contDiff_snd) :
      ContDiff ℝ ∞ fun x : ℝ × ℝ => 2 - 2 * x.2)
    have hfs : ∀ {k : ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (fun x : ℝ × ℝ => k x.1 x.2) → ∀ {a : ℝ × ℝ → ℝ},
        ContDiff ℝ ∞ a → ContDiff ℝ ∞ fun x : ℝ × ℝ => graphPoint (k x.1) (a x) :=
      fun hk _ ha => contDiff_graphPoint (hk.comp (contDiff_fst.prodMk ha)) ha
    simp only [graphLoop, moveOne_self, legs]
    exact (hfs hf hu).add ((hfs hg hv).sub (hfs hg (hr.comp contDiff_fst)))
  · simp only [graphLoop, moveOne_of_ne hq]
    exact contDiff_const

open Classical in
/-- The tracks in which the points of `R` are translated by `τ`. -/
def translate (R : Set ℂ) (τ : ℝ → ℂ) (q : ℂ) (z : ℝ) : ℂ := if q ∈ R then q + τ z else q

/-- Translating a bundle round a point at rest is homotopic to moving that point the other way
round the bundle, where all the translations in between miss the other points. -/
theorem homotopic_translate (hS : S ⊆ C) {R : Set ℂ} {p : ℂ} (hpR : p ∉ R)
    {τ : ℝ → ℂ} (hτ : ContDiff ℝ ∞ τ) (hends : ∀ z ∉ Ioo (0 : ℝ) 1, τ z = 0)
    (hmiss : ∀ q ∈ S, q ∈ R → ∀ z, q + τ z ≠ p)
    (hbundle : ∀ q ∈ S, q ∈ R → ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, q + (1 - s : ℝ) • τ z ∈ C ∧
      ∀ q' ∈ S, q' ∉ R → q' ≠ p → q + (1 - s : ℝ) • τ z ≠ q')
    (hpoint : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, p - s • τ z ∈ C ∧
      ∀ q' ∈ S, q' ∉ R → q' ≠ p → p - s • τ z ≠ q') :
    Homotopic C S (translate R τ) (moveOne p fun z => p - τ z) := by
  classical
  set Γ : ℝ → ℂ → ℝ → ℂ := fun s q z =>
    if q ∈ R then q + (1 - s : ℝ) • τ z else if q = p then p - s • τ z else q with hΓ
  refine ((Relation.TransGen.single (IsHomotopyStep.of_family (Γ := Γ) (fun q _ => ?_)
    (fun s hs => ?_)
    (γ := translate R τ) (δ := moveOne p fun z => p - τ z) (fun q _ => ?_) fun q _ => ?_)))
  · simp only [hΓ]
    split_ifs
    · exact contDiff_const.add ((contDiff_const.sub contDiff_fst).smul (hτ.comp contDiff_snd))
    · exact contDiff_const.sub (contDiff_fst.smul (hτ.comp contDiff_snd))
    · exact contDiff_const
  · constructor
    · intro q _
      simp only [hΓ]
      split_ifs
      · exact contDiff_const.add (hτ.const_smul (1 - s : ℝ))
      · exact contDiff_const.sub (hτ.const_smul s)
      · exact contDiff_const
    · intro q _ z hz
      simp only [hΓ]
      split_ifs with h₁ h₂ <;> simp [hends z hz, *]
    · intro q hq z
      simp only [hΓ]
      split_ifs with h₁ h₂
      exacts [(hbundle q hq h₁ s hs z).1, (hpoint s hs z).1, hS hq]
    · intro q hq q' hq' z he
      simp only [hΓ] at he
      have key : ∀ {a}, a ∈ S → a ∈ R → a + (1 - s : ℝ) • τ z ≠ p - s • τ z := fun ha haR e =>
        hmiss _ ha haR z (by
          simp only [Complex.real_smul] at e
          push_cast at e
          linear_combination e)
      by_cases a : q ∈ R <;> by_cases a' : q' ∈ R <;>
        by_cases b : q = p <;> by_cases b' : q' = p <;>
        simp only [a, a', b, b', hpR, if_true, if_false] at he ⊢ <;>
        first
          | exact add_right_cancel he
          | exact (hpR (b ▸ a)).elim
          | exact (hpR (b' ▸ a')).elim
          | exact absurd he (key hq a)
          | exact absurd he.symm (key hq' a')
          | exact absurd he ((hbundle q hq a s hs z).2 q' hq' a' b')
          | exact absurd he.symm ((hbundle q' hq' a' s hs z).2 q hq a b)
          | exact absurd he ((hpoint s hs z).2 q' hq' a' b')
          | exact absurd he.symm ((hpoint s hs z).2 q hq a b)
          | rfl
          | exact he
  · funext z
    simp only [hΓ, translate]
    split_ifs with h₁ h₂ <;> simp [*]
  · funext z
    simp only [hΓ, moveOne]
    split_ifs with h₁ h₂ h₃ <;> simp_all

end Canon.PlaneMotion
