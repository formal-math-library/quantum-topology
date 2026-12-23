/-
The pair increment of two closed curves over full turns is their intersection number.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.PairIncrement

/-!
# Full turns and intersection numbers

For two closed curves the increment of their glued difference round a rectangle of parameters
changes by the increment over a full turn when an end is moved by one.  Over a full turn of each,
the glued difference has a zero at every crossing, of index minus the crossing sign, so the
increment is `-2 π i` times the intersection number, also after a small push of the second curve.

## Main results

* `FloerAnalysis.IND.pairIncrement_add_turns`: moving the upper ends by whole turns.
* `FloerAnalysis.IND.pairIncrement_full_eq`: full turns count the crossings with signs.
* `FloerAnalysis.IND.exists_pairIncrement_pushed`: the same after a small push.
-/

noncomputable section

namespace FloerAnalysis

namespace IND

open Set Filter Complex HeegaardFloer HeegaardFloer.CurveFamily SymmetricProductSpace Increment
  TransverseField
open scoped Manifold ContDiff Topology Real ComplexConjugate

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {γ δ : Circle → S}

/-- At the angle `x` the curve `γ` is off the curve `δ`. -/
def AvoidsAt (γ δ : Circle → S) (x : ℝ) : Prop := ∀ t, γ (Circle.exp x) ≠ δ t

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- Avoidance does not see whole turns. -/
theorem AvoidsAt.add_turns {x : ℝ} (h : AvoidsAt γ δ x) (n : ℤ) :
    AvoidsAt γ δ (x + n * (2 * π)) := fun t => by
  rw [show Circle.exp (x + n * (2 * π)) = Circle.exp x from
    Circle.exp_eq_exp.2 ⟨n, rfl⟩]
  exact h t

/-- The increment of a positive function round a rectangle vanishes. -/
theorem rectIncrement_ofReal_pos {w : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hw : ContinuousOn w (rectEdges a b c d)) (h0 : ∀ p ∈ rectEdges a b c d, 0 < w p) :
    rectIncrement (fun p => (w p : ℂ)) a b c d = 0 := by
  have hor : ∀ {t : ℝ}, t = c ∨ t = d → increment (fun x => (w (x, t) : ℂ)) a b =
      Real.log (w (b, t)) - Real.log (w (a, t)) := fun {t} ht => by
    have hm := mapsTo_horizontal (a := a) (b := b) (c := c) (d := d) ht
    exact increment_eq (L := fun x => (Real.log (w (x, t)) : ℂ))
      (Complex.continuous_ofReal.comp_continuousOn ((hw.comp (by fun_prop) hm).log
        fun x hx => (h0 _ (hm hx)).ne'))
      fun x hx => by rw [← Complex.ofReal_exp, Real.exp_log (h0 _ (hm hx))]
  have ver : ∀ {x : ℝ}, x = a ∨ x = b → increment (fun t => (w (x, t) : ℂ)) c d =
      Real.log (w (x, d)) - Real.log (w (x, c)) := fun {x} hx => by
    have hm := mapsTo_vertical (a := a) (b := b) (c := c) (d := d) hx
    exact increment_eq (L := fun t => (Real.log (w (x, t)) : ℂ))
      (Complex.continuous_ofReal.comp_continuousOn ((hw.comp (by fun_prop) hm).log
        fun t ht => (h0 _ (hm ht)).ne'))
      fun t ht => by rw [← Complex.ofReal_exp, Real.exp_log (h0 _ (hm ht))]
  unfold rectIncrement
  rw [hor (Or.inl rfl), hor (Or.inr rfl), ver (Or.inl rfl), ver (Or.inr rfl)]
  ring

variable [RiemannSurface S] [Nonempty S]

/-- Two paths without a common point on the whole rectangle have increment zero. -/
theorem pairIncrement_eq_zero {P Q : ℝ → S} (hP : Continuous P) (hQ : Continuous Q) {a b c d : ℝ}
    (h : ∀ p ∈ uIcc a b ×ˢ uIcc c d, P p.1 ≠ Q p.2) : pairIncrement P Q a b c d = 0 := by
  obtain ⟨hc, hg⟩ := pairFunction_spec hP hQ (cornerBound a b c d)
  have hR := rect_subset_paramSquare (a := a) (b := b) (c := c) (d := d) le_rfl
  exact rectIncrement_eq_zero (hc.mono hR) fun p hp => glued_pair_ne_zero hg (hR hp) (h p hp)

/-- The increment is periodic in the first pair of ends. -/
theorem pairIncrement_periodic_fst (hγ : Continuous γ) (hδ : Continuous δ) {a b c d : ℝ}
    (ha : AvoidsAt γ δ a) (hb : AvoidsAt γ δ b) (hc : AvoidsAt δ γ c) (hd : AvoidsAt δ γ d)
    (n : ℤ) :
    pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) (a + n * (2 * π)) (b + n * (2 * π)) c d =
      pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a b c d := by
  refine (pairIncrement_comp (α := fun x => x + n * (2 * π)) (β := id)
    (hγ.comp Circle.exp.continuous) (hδ.comp Circle.exp.continuous) (by fun_prop) continuous_id
    (fun x => ⟨(hc _).symm, (hd _).symm⟩)
    fun t => ⟨(ha.add_turns n) _, (hb.add_turns n) _⟩).symm.trans ?_
  refine congrArg (fun f => pairIncrement f (δ ∘ Circle.exp) a b c d) (funext fun x => ?_)
  simp only [Function.comp_apply]
  rw [show Circle.exp (x + n * (2 * π)) = Circle.exp x from Circle.exp_eq_exp.2 ⟨n, rfl⟩]

/-- The increment is periodic in the second pair of ends. -/
theorem pairIncrement_periodic_snd (hγ : Continuous γ) (hδ : Continuous δ) {a b c d : ℝ}
    (ha : AvoidsAt γ δ a) (hb : AvoidsAt γ δ b) (hc : AvoidsAt δ γ c) (hd : AvoidsAt δ γ d)
    (n : ℤ) :
    pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a b (c + n * (2 * π)) (d + n * (2 * π)) =
      pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a b c d := by
  refine (pairIncrement_comp (α := id) (β := fun x => x + n * (2 * π))
    (hγ.comp Circle.exp.continuous) (hδ.comp Circle.exp.continuous) continuous_id (by fun_prop)
    (fun x => ⟨((hc.add_turns n) _).symm, ((hd.add_turns n) _).symm⟩)
    fun t => ⟨ha _, hb _⟩).symm.trans ?_
  refine congrArg (fun f => pairIncrement (γ ∘ Circle.exp) f a b c d) (funext fun x => ?_)
  simp only [Function.comp_apply]
  rw [show Circle.exp (x + n * (2 * π)) = Circle.exp x from Circle.exp_eq_exp.2 ⟨n, rfl⟩]

/-- A full turn of the first curve does not depend on where it starts. -/
theorem pairIncrement_turn_fst (hγ : Continuous γ) (hδ : Continuous δ) {a a' c d : ℝ}
    (ha : AvoidsAt γ δ a) (ha' : AvoidsAt γ δ a') (hc : AvoidsAt δ γ c) (hd : AvoidsAt δ γ d) :
    pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a (a + 2 * π) c d =
      pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a' (a' + 2 * π) c d := by
  have h1 : AvoidsAt γ δ (a + 2 * π) := by simpa using ha.add_turns 1
  have h1' : AvoidsAt γ δ (a' + 2 * π) := by simpa using ha'.add_turns 1
  have sp : ∀ {p m q : ℝ}, AvoidsAt γ δ p → AvoidsAt γ δ m → AvoidsAt γ δ q →
      pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) p m c d +
        pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) m q c d =
        pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) p q c d :=
    fun hp hm hq => pairIncrement_split_fst (hγ.comp Circle.exp.continuous)
      (hδ.comp Circle.exp.continuous) (fun x => ⟨(hc _).symm, (hd _).symm⟩) fun x hx t => by
        rcases hx with rfl | rfl | rfl
        exacts [hp _, hm _, hq _]
  have e1 := sp ha ha' h1'
  have e2 := sp ha h1 h1'
  have e3 := pairIncrement_periodic_fst hγ hδ ha ha' hc hd 1
  simp only [Int.cast_one, one_mul] at e3
  linear_combination -e1 + e2 - e3

/-- A full turn of the second curve does not depend on where it starts. -/
theorem pairIncrement_turn_snd (hγ : Continuous γ) (hδ : Continuous δ) {a b c c' : ℝ}
    (ha : AvoidsAt γ δ a) (hb : AvoidsAt γ δ b) (hc : AvoidsAt δ γ c) (hc' : AvoidsAt δ γ c') :
    pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a b c (c + 2 * π) =
      pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a b c' (c' + 2 * π) := by
  have h1 : AvoidsAt δ γ (c + 2 * π) := by simpa using hc.add_turns 1
  have h1' : AvoidsAt δ γ (c' + 2 * π) := by simpa using hc'.add_turns 1
  have sp : ∀ {p m q : ℝ}, AvoidsAt δ γ p → AvoidsAt δ γ m → AvoidsAt δ γ q →
      pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a b p m +
        pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a b m q =
        pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a b p q :=
    fun hp hm hq => pairIncrement_split_snd (hγ.comp Circle.exp.continuous)
      (hδ.comp Circle.exp.continuous) (fun t => ⟨ha _, hb _⟩) fun t ht x => by
        rcases ht with rfl | rfl | rfl
        exacts [(hp _).symm, (hm _).symm, (hq _).symm]
  have e1 := sp hc hc' h1'
  have e2 := sp hc h1 h1'
  have e3 := pairIncrement_periodic_snd hγ hδ ha hb hc hc' 1
  simp only [Int.cast_one, one_mul] at e3
  linear_combination -e1 + e2 - e3

/-- Whole turns of the upper end of the first curve. -/
theorem pairIncrement_add_turns_fst (hγ : Continuous γ) (hδ : Continuous δ) {a b c d : ℝ}
    (ha : AvoidsAt γ δ a) (hb : AvoidsAt γ δ b) (hc : AvoidsAt δ γ c) (hd : AvoidsAt δ γ d)
    (m : ℤ) :
    pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a (b + m * (2 * π)) c d =
      pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a b c d +
        m * pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a (a + 2 * π) c d := by
  set f : ℤ → ℂ := fun m => pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a
    (b + m * (2 * π)) c d with hf
  have step : ∀ n : ℤ, f (n + 1) =
      f n + pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a (a + 2 * π) c d := fun n => by
    have e := pairIncrement_split_fst (a := a) (b := b + (n + 1 : ℤ) * (2 * π))
      (m := b + n * (2 * π)) (hγ.comp Circle.exp.continuous) (hδ.comp Circle.exp.continuous)
      (c := c) (d' := d) (fun x => ⟨(hc _).symm, (hd _).symm⟩) fun x hx t => by
        rcases hx with rfl | rfl | rfl
        exacts [ha _, hb.add_turns n _, hb.add_turns (n + 1) _]
    rw [hf]
    simp only
    rw [← e, pairIncrement_turn_fst hγ hδ ha (hb.add_turns n) hc hd,
      show b + ((n + 1 : ℤ) : ℝ) * (2 * π) = b + n * (2 * π) + 2 * π by push_cast; ring]
  suffices h : f m = f 0 + m * pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a (a + 2 * π) c d by
    simpa [hf] using h
  induction m with
  | zero => simp
  | succ n ih => rw [step, ih]; push_cast; ring
  | pred n ih =>
    have := step (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at this
    push_cast at this ⊢
    linear_combination -this

/-- **Whole turns of both upper ends.** -/
theorem pairIncrement_add_turns (hγ : Continuous γ) (hδ : Continuous δ) {a b c d : ℝ}
    (ha : AvoidsAt γ δ a) (hb : AvoidsAt γ δ b) (hc : AvoidsAt δ γ c) (hd : AvoidsAt δ γ d)
    (m n : ℤ) :
    pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a (b + m * (2 * π)) c (d + n * (2 * π)) =
      pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a b c d +
        m * pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a (a + 2 * π) c d +
        n * pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a b c (c + 2 * π) +
        m * n * pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a (a + 2 * π) c (c + 2 * π) := by
  have h1 : AvoidsAt γ δ (a + 2 * π) := by simpa using ha.add_turns 1
  set f : ℤ → ℝ → ℂ := fun k b' => pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a b' c
    (d + k * (2 * π)) with hf
  have key : ∀ b', AvoidsAt γ δ b' → ∀ k : ℤ, f k b' =
      f 0 b' + k * pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a b' c (c + 2 * π) := by
    intro b' hb'
    have step : ∀ k : ℤ, f (k + 1) b' =
        f k b' + pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a b' c (c + 2 * π) := fun k => by
      have e := pairIncrement_split_snd (c := c) (d' := d + (k + 1 : ℤ) * (2 * π))
        (m := d + k * (2 * π)) (hγ.comp Circle.exp.continuous) (hδ.comp Circle.exp.continuous)
        (a := a) (b := b') (fun t => ⟨ha _, hb' _⟩) fun t ht x => by
          rcases ht with rfl | rfl | rfl
          exacts [(hc _).symm, ((hd.add_turns k) _).symm, ((hd.add_turns (k + 1)) _).symm]
      rw [hf]
      simp only
      rw [← e, pairIncrement_turn_snd hγ hδ ha hb' hc (hd.add_turns k),
        show d + ((k + 1 : ℤ) : ℝ) * (2 * π) = d + k * (2 * π) + 2 * π by push_cast; ring]
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [step, ih]; push_cast; ring
    | pred k ih =>
      have := step (-(k : ℤ) - 1)
      rw [sub_add_cancel, ih] at this
      push_cast at this ⊢
      linear_combination -this
  have e0 := key _ (hb.add_turns m) n
  simp only [hf, Int.cast_zero, zero_mul, add_zero] at e0
  have hc1 : AvoidsAt δ γ (c + 2 * π) := by simpa using hc.add_turns 1
  rw [e0, pairIncrement_add_turns_fst hγ hδ ha hb hc hd,
    pairIncrement_add_turns_fst hγ hδ ha hb hc hc1]
  ring

/-- Full turns of both curves do not depend on where they start. -/
theorem pairIncrement_full_base (hγ : Continuous γ) (hδ : Continuous δ) {a a' c c' : ℝ}
    (ha : AvoidsAt γ δ a) (ha' : AvoidsAt γ δ a') (hc : AvoidsAt δ γ c) (hc' : AvoidsAt δ γ c') :
    pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a (a + 2 * π) c (c + 2 * π) =
      pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a' (a' + 2 * π) c' (c' + 2 * π) := by
  have hc1 : AvoidsAt δ γ (c + 2 * π) := by simpa using hc.add_turns 1
  have ha1 : AvoidsAt γ δ (a' + 2 * π) := by simpa using ha'.add_turns 1
  rw [pairIncrement_turn_fst hγ hδ ha ha' hc hc1, pairIncrement_turn_snd hγ hδ ha' ha1 hc hc']

variable {d : ℕ} {α β : Fin d → Circle → S}

omit [RiemannSurface S] [Nonempty S] in
/-- A rotated angle in a window. -/
theorem exists_exp_eq_mem_Ioo {x : ℝ} {s : Circle} (h : Circle.exp x ≠ s) :
    ∃ θ ∈ Ioo x (x + 2 * π), Circle.exp θ = s := by
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective s
  refine ⟨toIcoMod Real.two_pi_pos x φ, ?_, ?_⟩
  · have hm := toIcoMod_mem_Ico Real.two_pi_pos x φ
    refine ⟨lt_of_le_of_ne hm.1 fun e => h ?_, hm.2⟩
    refine Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos x φ, ?_⟩
    conv_lhs => rw [e]
    rw [toIcoMod, zsmul_eq_mul]
    push_cast
    ring
  · refine Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos x φ, ?_⟩
    rw [toIcoMod, zsmul_eq_mul]
    push_cast
    ring

omit [RiemannSurface S] [Nonempty S] in
/-- The velocities give the index at a crossing read in a chart. -/
theorem hasFDerivAt_difference {P Q : ℝ → ℂ} {A B : ℂ} {p : ℂ} (hP : HasDerivAt P A p.re)
    (hQ : HasDerivAt Q B p.im) :
    HasFDerivAt (fun z : ℂ => Q z.im - P z.re)
      (Complex.imCLM.smulRight B - Complex.reCLM.smulRight A) p := by
  refine ((hQ.hasFDerivAt.comp p Complex.imCLM.hasFDerivAt).sub
    (hP.hasFDerivAt.comp p Complex.reCLM.hasFDerivAt)).congr_fderiv ?_
  ext z; simp

open Classical in
/-- **Full turns count the crossings**: the increment over full turns of two crossing closed
curves is `-2 π i` times their intersection number. -/
theorem pairIncrement_full_eq (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hab : Crosses α β)
    (i j : Fin d) {a c : ℝ} (ha : AvoidsAt (α i) (β j) a) (hc : AvoidsAt (β j) (α i) c) :
    pairIncrement (α i ∘ Circle.exp) (β j ∘ Circle.exp) a (a + 2 * π) c (c + 2 * π) =
      -(algebraicIntersection (α i) (β j) : ℂ) * (2 * π * Complex.I) := by
  set γ := α i
  set δ := β j
  have hγ : Continuous (γ ∘ Circle.exp) := (hα.continuous i).comp Circle.exp.continuous
  have hδ : Continuous (δ ∘ Circle.exp) := (hβ.continuous j).comp Circle.exp.continuous
  set R := cornerBound a (a + 2 * π) c (c + 2 * π)
  obtain ⟨hFc, hFg⟩ := pairFunction_spec hγ hδ R
  set F := pairFunction (γ ∘ Circle.exp) (δ ∘ Circle.exp) R
  have hab' : a ≤ a + 2 * π := by linarith [Real.pi_pos]
  have hcd' : c ≤ c + 2 * π := by linarith [Real.pi_pos]
  have hR : Icc a (a + 2 * π) ×ˢ Icc c (c + 2 * π) ⊆ paramSquare R := by
    simpa [uIcc_of_le hab', uIcc_of_le hcd'] using
      rect_subset_paramSquare (a := a) (b := a + 2 * π) (c := c) (d := c + 2 * π) (R := R) le_rfl
  -- the crossings and their angles in the window
  set X := (finite_crossings hα hβ hab i j).toFinset with hX
  have hmemX : ∀ {z}, z ∈ X ↔ γ z.1 = δ z.2 := by simp [hX, γ, δ]
  have hang : ∀ z ∈ X, ∃ p : ℂ, (p.re ∈ Ioo a (a + 2 * π) ∧ p.im ∈ Ioo c (c + 2 * π)) ∧
      Circle.exp p.re = z.1 ∧ Circle.exp p.im = z.2 := fun z hz => by
    obtain ⟨x, hx, hx'⟩ := exists_exp_eq_mem_Ioo (x := a) (s := z.1) fun e =>
      ha z.2 (by rw [e]; exact hmemX.1 hz)
    obtain ⟨t, ht, ht'⟩ := exists_exp_eq_mem_Ioo (x := c) (s := z.2) fun e =>
      hc z.1 (by rw [e]; exact (hmemX.1 hz).symm)
    exact ⟨⟨x, t⟩, ⟨hx, ht⟩, hx', ht'⟩
  choose! ang hangI hang₁ hang₂ using hang
  have hinj : ∀ {x x' l : ℝ}, x ∈ Icc l (l + 2 * π) → x' ∈ Ioo l (l + 2 * π) →
      Circle.exp x = Circle.exp x' → x = x' := by
    intro x x' l hx hx' h
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
    have h2 := Real.two_pi_pos
    have hlt : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := ⟨by nlinarith [hx.1, hx'.2], by nlinarith [hx.2, hx'.1]⟩
    have : n = 0 := by
      have h1 : (-1 : ℤ) < n := by exact_mod_cast hlt.1
      have h1' : n < 1 := by exact_mod_cast hlt.2
      omega
    simpa [this] using hn
  set Z : Finset ℂ := X.image ang with hZ
  have hzero : ∀ z : ℂ, z.re ∈ Icc a (a + 2 * π) → z.im ∈ Icc c (c + 2 * π) →
      γ (Circle.exp z.re) = δ (Circle.exp z.im) → z ∈ Z := fun z hx ht h => by
    have hzX : (Circle.exp z.re, Circle.exp z.im) ∈ X := hmemX.2 h
    refine Finset.mem_image.2 ⟨_, hzX, ?_⟩
    exact Complex.ext (hinj hx (hangI _ hzX).1 (hang₁ _ hzX).symm).symm
      (hinj ht (hangI _ hzX).2 (hang₂ _ hzX).symm).symm
  set sg : ℂ → ℤ := fun p => crossingSign γ δ (Circle.exp p.re) (Circle.exp p.im) with hsg
  -- a positive factor makes every index one of a derivative
  set N := Z.filter fun p => sg p = 1 with hN
  set w : ℂ → ℝ := fun z => (∏ p ∈ N, Complex.normSq (z - p))⁻¹ with hw
  have hwpos : ∀ z ∉ Z, 0 < w z := fun z hz => inv_pos.2 (Finset.prod_pos fun p hp =>
    Complex.normSq_pos.2 (sub_ne_zero.2 fun e => hz (e ▸ (Finset.mem_filter.1 hp).1)))
  have hwc : ContinuousOn w (Z : Set ℂ)ᶜ :=
    (Continuous.continuousOn (by fun_prop)).inv₀ fun z hz =>
      (inv_pos.1 (hwpos z hz)).ne'
  set G : ℂ → ℂ := fun z => (w z : ℂ) * F (z.re, z.im) with hG
  have hmem : ∀ z ∈ Icc a (a + 2 * π) ×ℂ Icc c (c + 2 * π),
      ((z.re, z.im) : ℝ × ℝ) ∈ paramSquare R := fun z hz => hR ⟨(mem_reProdIm.1 hz).1, (mem_reProdIm.1 hz).2⟩
  have key : boundaryIncrement (fun q => G (ofPair q)) a (a + 2 * π) c (c + 2 * π) =
      (∑ p ∈ Z, -sg p : ℤ) * (2 * π * Complex.I) := by
    refine boundaryIncrement_eq_sum_index hab' hcd' Z (fun p => -sg p) (fun p hp => ?_) ?_ ?_ ?_
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hp
      exact hangI z hz
    · exact ((Complex.continuous_ofReal.comp_continuousOn hwc).mono fun z hz => hz.2).mul
        (hFc.comp (f := fun z : ℂ => ((z.re, z.im) : ℝ × ℝ)) (by fun_prop) fun z hz => hmem z hz.1)
    · intro z hz
      refine mul_ne_zero (Complex.ofReal_ne_zero.2 (hwpos z hz.2).ne')
        (glued_pair_ne_zero hFg (hmem z hz.1) fun e => hz.2 ?_)
      exact hzero z (mem_reProdIm.1 hz.1).1 (mem_reProdIm.1 hz.1).2 e
    · intro p hp
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.1 hp
      set p := ang e₀
      have heq : γ (Circle.exp p.re) = δ (Circle.exp p.im) := by
        rw [hang₁ _ he₀, hang₂ _ he₀]; exact hmemX.1 he₀
      set q := γ (Circle.exp p.re) with hq
      set φ : IsManifold.maximalAtlas 𝓘(ℂ) ω S :=
        ⟨chartAt ℂ q, IsManifold.chart_mem_maximalAtlas q⟩
      set f : ℂ → ℂ := fun z =>
        φ.1 (δ (Circle.exp z.im)) - φ.1 (γ (Circle.exp z.re)) with hf
      set A := velocity γ (Circle.exp p.re) with hA
      set B := velocity δ (Circle.exp p.im) with hB
      have hDA : HasDerivAt (fun x : ℝ => φ.1 (γ (Circle.exp x))) A p.re :=
        hasDerivAt_velocity (hα.contMDiff i) p.re
      have hDB : HasDerivAt (fun x : ℝ => φ.1 (δ (Circle.exp x))) B p.im := by
        show HasDerivAt (fun x : ℝ => chartAt ℂ q (δ (Circle.exp x))) B p.im
        rw [heq]
        exact hasDerivAt_velocity (hβ.contMDiff j) p.im
      have hder := hasFDerivAt_difference hDA hDB
      set L : ℂ →L[ℝ] ℂ := Complex.imCLM.smulRight B - Complex.reCLM.smulRight A
      have hL1 : L 1 = -A := by simp [L]
      have hLI : L Complex.I = B := by simp [L]
      have hK : (conj A * B).im ≠ 0 := hab i j _ _ heq
      have hf0 : f p = 0 := by
        rw [hf]
        simp only
        rw [← heq, sub_self]
      -- the glued function is a unit times the difference near the crossing
      obtain ⟨s, hs, -, hFs⟩ := id hFg
      have hevsrc : ∀ᶠ z in 𝓝 p, γ (Circle.exp z.re) ∈ φ.1.source ∧
          δ (Circle.exp z.im) ∈ φ.1.source ∧
          z ∈ Icc a (a + 2 * π) ×ℂ Icc c (c + 2 * π) := by
        refine ((((hγ.comp Complex.continuous_re).continuousAt (x := p)).eventually_mem
          (φ.1.open_source.mem_nhds (mem_chart_source ℂ q))).and
          ((((hδ.comp Complex.continuous_im).continuousAt (x := p)).eventually_mem
            (φ.1.open_source.mem_nhds (show δ (Circle.exp p.im) ∈ (chartAt ℂ q).source by
              rw [← heq]; exact mem_chart_source ℂ q))).and ?_))
        refine mem_of_superset ((isOpen_Ioo.preimage continuous_re).inter
          (isOpen_Ioo.preimage continuous_im) |>.mem_nhds (hangI e₀ he₀)) fun z hz => ?_
        exact mem_reProdIm.2 ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
      set pr : ℂ → ℝ × ℝ := fun z => (z.re, z.im)
      have hdom : ∀ {z : ℂ}, γ (Circle.exp z.re) ∈ φ.1.source → δ (Circle.exp z.im) ∈ φ.1.source →
          pr z ∈ chartDomain (fun x => single ((γ ∘ Circle.exp) x.1))
            (fun x => single ((δ ∘ Circle.exp) x.2)) φ := fun h h' =>
        ⟨fun x hx => by rw [mem_points_single.1 hx]; exact h,
          fun x hx => by rw [mem_points_single.1 hx]; exact h'⟩
      have hres : ∀ z : ℂ, pairLoc (γ ∘ Circle.exp) (δ ∘ Circle.exp) φ (pr z) = f z := fun z => by
        simp [pairLoc, single, resultant, pairProd_mk, pr, hf]
      have hp0 := hevsrc.self_of_nhds
      have hpd := hdom hp0.1 hp0.2.1
      have hsc : Tendsto (fun z => s φ (pr z)) (𝓝[≠] p) (𝓝 (s φ (pr p))) := by
        refine ((hs φ _ (hmem p hp0.2.2) hpd).1.tendsto).comp ?_
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact ((by fun_prop : Continuous pr).tendsto p).mono_left nhdsWithin_le_nhds
        · filter_upwards [nhdsWithin_le_nhds hevsrc] with z hz using hmem z hz.2.2
      have hFz : ∀ᶠ z in 𝓝[≠] p, F (pr z) = s φ (pr z) * f z := by
        filter_upwards [nhdsWithin_le_nhds hevsrc] with z hz
        rw [hFs φ _ (hmem z hz.2.2) (hdom hz.1 hz.2.1), hres]
      -- the weight without its factor at the crossing
      set w' : ℂ → ℂ := fun z => ((∏ o ∈ N.erase p, Complex.normSq (z - o) : ℝ) : ℂ)⁻¹
      have hw'0 : ((∏ o ∈ N.erase p, Complex.normSq (p - o) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun o ho =>
          (Complex.normSq_pos.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase ho).symm)).ne')
      have hw'c : Tendsto w' (𝓝[≠] p) (𝓝 (w' p)) := by
        refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
        exact (((Complex.continuous_ofReal.comp (continuous_finsetProd _ fun o _ =>
          Complex.continuous_normSq.comp (continuous_id.sub continuous_const))).continuousAt (x := p)
          ).inv₀ hw'0).tendsto
      have hsign : sg p = 1 ∧ 0 < (conj A * B).im ∨ sg p = -1 ∧ (conj A * B).im < 0 := by
        rcases hK.lt_or_gt with h | h
        · refine Or.inr ⟨?_, h⟩
          show ((SignType.sign (conj A * B).im : SignType) : ℤ) = -1
          rw [sign_neg h]
          rfl
        · refine Or.inl ⟨?_, h⟩
          show ((SignType.sign (conj A * B).im : SignType) : ℤ) = 1
          rw [sign_pos h]
          rfl
      have hpsF : s φ (pr p) * w' p ≠ 0 :=
        mul_ne_zero (hs φ _ (hmem p hp0.2.2) hpd).2 (inv_ne_zero hw'0)
      rcases hsign with ⟨h1, hpos⟩ | ⟨h1, hneg⟩
      · -- index minus one
        have hpN : p ∈ N := Finset.mem_filter.2 ⟨hp, h1⟩
        obtain ⟨κ, θ, hθ, hev⟩ := exists_norm_sub_one_le_of_hasFDerivAt
          (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp p hder) (by
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
              Complex.conjCLE_apply, hL1, hLI, map_neg, Complex.conj_conj]
            simp only [mul_im, neg_re, neg_im, conj_re, conj_im] at hpos ⊢
            linarith)
        have hev' : ∀ᶠ z in 𝓝[≠] p, ‖conj κ * (f z * (conj (z - p))⁻¹) - 1‖ ≤ θ := by
          filter_upwards [hev] with z hz
          simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe,
            Complex.conjCLE_apply] at hz
          rw [← Complex.norm_conj]
          simp only [map_sub, map_mul, map_inv₀, Complex.conj_conj, map_one]
          simp only [hf] at hf0 ⊢
          rwa [hf0, map_zero, sub_zero] at hz
        obtain ⟨κ', θ', hθ', hev''⟩ :=
          exists_norm_sub_one_le_mul hθ hev' hpsF (hsc.mul hw'c)
        refine ⟨κ', θ', hθ', ?_⟩
        filter_upwards [hev'', hFz, self_mem_nhdsWithin] with z hz hz' hne
        have hne' : z - p ≠ 0 := sub_ne_zero.2 hne
        have hcne : conj (z - p) ≠ 0 := (map_ne_zero _).2 hne'
        convert hz using 4
        have hsplit : (w z : ℂ) = ((z - p) * conj (z - p))⁻¹ * w' z := by
          simp only [hw, w', ← Finset.mul_prod_erase N _ hpN, Complex.ofReal_inv, mul_inv,
            Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
          ring
        simp only [hG, h1, hsplit, show F (z.re, z.im) = _ from hz']
        rw [zpow_neg_one, inv_inv]
        field_simp
      · -- index one
        have hpN : p ∉ N := fun h => by
          have := (Finset.mem_filter.1 h).2
          omega
        obtain ⟨κ, θ, hθ, hev⟩ := exists_norm_sub_one_le_of_hasFDerivAt hder (by
          simp only [hL1, hLI, map_neg, neg_mul, neg_im]
          linarith)
        have hev' : ∀ᶠ z in 𝓝[≠] p, ‖κ * (f z * (z - p)⁻¹) - 1‖ ≤ θ := by
          filter_upwards [hev] with z hz
          simp only [hf] at hf0 hz ⊢
          rwa [hf0, sub_zero] at hz
        obtain ⟨κ', θ', hθ', hev''⟩ :=
          exists_norm_sub_one_le_mul hθ hev' hpsF (hsc.mul hw'c)
        refine ⟨κ', θ', hθ', ?_⟩
        filter_upwards [hev'', hFz] with z hz hz'
        convert hz using 4
        simp only [hG, h1, hw, w', show F (z.re, z.im) = _ from hz',
          Finset.erase_eq_of_notMem hpN, Complex.ofReal_inv,
          neg_neg, zpow_one]
        ring
  have hedge : ∀ p ∈ rectEdges a (a + 2 * π) c (c + 2 * π), ofPair p ∉ Z := by
    intro p hp hpZ
    obtain ⟨z, hz, e⟩ := Finset.mem_image.1 hpZ
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hangI z hz
    have e1 : p.1 = (ang z).re := by rw [e]; simp
    have e2 : p.2 = (ang z).im := by rw [e]; simp
    rcases hp with ⟨-, h | h⟩ | ⟨h | h, -⟩ <;>
      (try simp only [mem_singleton_iff] at h) <;> linarith
  have hsub : rectEdges a (a + 2 * π) c (c + 2 * π) ⊆ paramSquare R :=
    rectEdges_subset.trans (by simpa [uIcc_of_le hab', uIcc_of_le hcd'] using hR)
  have hF0 : ∀ p ∈ rectEdges a (a + 2 * π) c (c + 2 * π), F p ≠ 0 := fun p hp => by
    refine glued_pair_ne_zero hFg (hsub hp) ?_
    have h1 : AvoidsAt γ δ (a + 2 * π) := by simpa using ha.add_turns 1
    have h2 : AvoidsAt δ γ (c + 2 * π) := by simpa using hc.add_turns 1
    rcases hp with ⟨-, h | h⟩ | ⟨h | h, -⟩ <;>
      (try simp only [mem_singleton_iff] at h) <;> simp only [Function.comp_apply, h]
    exacts [(hc _).symm, (h2 _).symm, ha _, h1 _]
  rw [show pairIncrement (γ ∘ Circle.exp) (δ ∘ Circle.exp) a (a + 2 * π) c (c + 2 * π) =
    rectIncrement F a (a + 2 * π) c (c + 2 * π) from rfl]
  have hwe : ContinuousOn (fun p : ℝ × ℝ => w (ofPair p))
      (rectEdges a (a + 2 * π) c (c + 2 * π)) :=
    hwc.comp (by fun_prop : Continuous ofPair).continuousOn hedge
  have hGe : rectIncrement (fun q => G (ofPair q)) a (a + 2 * π) c (c + 2 * π) =
      rectIncrement F a (a + 2 * π) c (c + 2 * π) := by
    rw [show (fun q : ℝ × ℝ => G (ofPair q)) = fun q => (w (ofPair q) : ℂ) * F q from
        funext fun q => by simp [hG],
      rectIncrement_mul (F := fun q : ℝ × ℝ => (w (ofPair q) : ℂ))
        (Complex.continuous_ofReal.comp_continuousOn hwe)
        (fun p hp => Complex.ofReal_ne_zero.2 (hwpos _ (hedge p hp)).ne') (hFc.mono hsub) hF0,
      rectIncrement_ofReal_pos hwe fun p hp => hwpos _ (hedge p hp), zero_add]
  rw [← hGe, rectIncrement_eq_boundaryIncrement hab' hcd', key]
  congr 1
  rw [algebraicIntersection, finsum_mem_eq_finite_toFinset_sum _ (finite_crossings hα hβ hab i j),
    ← hX, hZ, Finset.sum_image]
  · push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    simp only [hsg, hang₁ z hz, hang₂ z hz]
  · intro z hz z' hz' e
    exact Prod.ext (by rw [← hang₁ z hz, e, hang₁ z' hz']) (by rw [← hang₂ z hz, e, hang₂ z' hz'])

omit [Nonempty S] in
/-- A closed curve has an angle off a finite set and off the times of a crossing curve. -/
theorem exists_avoidsAt (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hab : Crosses α β)
    (i j : Fin d) : ∃ a c, AvoidsAt (α i) (β j) a ∧ AvoidsAt (β j) (α i) c := by
  have hfin := finite_crossings hα hβ hab i j
  have key : ∀ T : Set Circle, T.Finite → ∃ x : ℝ, Circle.exp x ∉ T := by
    intro T hT
    have hinf : (univ : Set Circle).Infinite := by
      refine ((Ioo_infinite Real.two_pi_pos).image (f := Circle.exp) ?_).mono (subset_univ _)
      intro x hx y hy h
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
      have h2 := Real.two_pi_pos
      have hlt : (-1 : ℝ) < n ∧ (n : ℝ) < 1 :=
        ⟨by nlinarith [hx.1, hy.2], by nlinarith [hx.2, hy.1]⟩
      have : n = 0 := by
        have h1 : (-1 : ℤ) < n := by exact_mod_cast hlt.1
        have h1' : n < 1 := by exact_mod_cast hlt.2
        omega
      simpa [this] using hn
    obtain ⟨s, -, hs⟩ := (hinf.sdiff hT).nonempty
    exact ⟨_, by rwa [(Circle.exp_surjective s).choose_spec]⟩
  obtain ⟨a, ha⟩ := key _ (hfin.image Prod.fst)
  obtain ⟨c, hc⟩ := key _ (hfin.image Prod.snd)
  exact ⟨a, c, fun t h => ha ⟨(_, t), h, rfl⟩, fun s h => hc ⟨(s, _), h.symm, rfl⟩⟩

/-- **Full turns after a small push.** -/
theorem exists_pairIncrement_pushed {Φ : ℝ → S → S} {V : S → ℂ} (hΦ : IsPush Φ V)
    (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hab : Crosses α β) (i j : Fin d) :
    ∃ ε > 0, ∀ s : ℝ, |s| < ε → ∀ a c : ℝ, AvoidsAt (α i) (Φ s ∘ β j) a →
      AvoidsAt (Φ s ∘ β j) (α i) c →
        pairIncrement (α i ∘ Circle.exp) ((Φ s ∘ β j) ∘ Circle.exp) a (a + 2 * π) c (c + 2 * π) =
          -(algebraicIntersection (α i) (β j) : ℂ) * (2 * π * Complex.I) := by
  obtain ⟨a₀, c₀, ha₀, hc₀⟩ := exists_avoidsAt hα hβ hab i j
  have hcα := hα.continuous i
  have hcβ := hβ.continuous j
  have hopen : ∀ᶠ t : ℝ in 𝓝 0, AvoidsAt (α i) (Φ t ∘ β j) a₀ ∧
      AvoidsAt (Φ t ∘ β j) (α i) c₀ := by
    have h₁ : ∀ᶠ t : ℝ in 𝓝 0, ∀ u ∈ (univ : Set Circle),
        α i (Circle.exp a₀) ≠ Φ t (β j u) :=
      isCompact_univ.eventually_forall_of_forall_eventually fun u _ => by
        have h : Continuous fun z : ℝ × Circle => Φ z.1 (β j z.2) :=
          hΦ.continuous.comp (continuous_fst.prodMk (hcβ.comp continuous_snd))
        exact (isOpen_ne_fun continuous_const h).mem_nhds (x := (0, u)) (by
          show α i (Circle.exp a₀) ≠ Φ 0 (β j u)
          rw [hΦ.apply_zero]; exact ha₀ u)
    have h₂ : ∀ᶠ t : ℝ in 𝓝 0, ∀ u ∈ (univ : Set Circle),
        Φ t (β j (Circle.exp c₀)) ≠ α i u :=
      isCompact_univ.eventually_forall_of_forall_eventually fun u _ => by
        have h : Continuous fun z : ℝ × Circle => Φ z.1 (β j (Circle.exp c₀)) :=
          hΦ.continuous.comp (continuous_fst.prodMk continuous_const)
        exact (isOpen_ne_fun h (hcα.comp continuous_snd)).mem_nhds (x := (0, u)) (by
          show Φ 0 (β j (Circle.exp c₀)) ≠ α i u
          rw [hΦ.apply_zero]; exact hc₀ u)
    filter_upwards [h₁, h₂] with t h1 h2
    exact ⟨fun u => h1 u trivial, fun u => h2 u trivial⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hopen
  refine ⟨ε, hε, fun s hs a c ha hc => ?_⟩
  have hat : ∀ r ∈ Icc (0 : ℝ) 1, AvoidsAt (α i) (Φ (r * s) ∘ β j) a₀ ∧
      AvoidsAt (Φ (r * s) ∘ β j) (α i) c₀ := fun r hr => hball (by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (abs_nonneg s) hr.2).trans_lt hs)
  have hc' : ∀ t, Continuous (Φ t) := fun t => hΦ.continuous.comp (Continuous.prodMk_right t)
  rw [pairIncrement_full_base hcα ((hc' s).comp hcβ) ha
    (by simpa using (hat 1 (right_mem_Icc.2 zero_le_one)).1) hc
    (by simpa using (hat 1 (right_mem_Icc.2 zero_le_one)).2)]
  have h := pairIncrement_eq_of_homotopy (Γ := fun _ => α i ∘ Circle.exp)
    (Δ := fun r => (Φ (r * s) ∘ β j) ∘ Circle.exp)
    (a := a₀) (b := a₀ + 2 * π) (c := c₀) (d' := c₀ + 2 * π)
    ((hcα.comp Circle.exp.continuous).comp continuous_snd)
    (hΦ.continuous.comp ((continuous_fst.mul continuous_const).prodMk
      ((hcβ.comp Circle.exp.continuous).comp continuous_snd))) fun r hr => by
      obtain ⟨h1, h2⟩ := hat r hr
      have h1' : AvoidsAt (α i) (Φ (r * s) ∘ β j) (a₀ + 2 * π) := by simpa using h1.add_turns 1
      have h2' : AvoidsAt (Φ (r * s) ∘ β j) (α i) (c₀ + 2 * π) := by simpa using h2.add_turns 1
      rintro ⟨x, t⟩ (⟨-, rfl | rfl⟩ | ⟨rfl | rfl, -⟩)
      exacts [(h2 _).symm, (h2' _).symm, h1 _, h1' _]
  simp only [one_mul, zero_mul] at h
  rw [← h, show Φ 0 ∘ β j = β j from funext fun u => hΦ.apply_zero _]
  exact pairIncrement_full_eq hα hβ hab i j ha₀ hc₀

end IND

end FloerAnalysis

end
