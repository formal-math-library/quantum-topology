/-
The sign at an end of glued solutions: two pieces glued carry the product of their signs.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedTransport
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.IndexOneSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.Preglue
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SwitchPath
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Nesting
import Canon.Lemmas.FloerAnalysis.Orientation.TransportAppend

/-!
# Signs at broken ends

A path glued from two far apart pieces has the borders of the pieces side by side.  When the
switch to complex linear operators slides past the first piece and then past the second one, the
orientations pick up the sign of each, so the glued borders carry the product.  The length of a
splice moves a trajectory before a solution forwards along its velocity and a trajectory after one
backwards, so a functional that is positive on the velocity orients the two kinds of ends
oppositely.

* `FarTopology.InstantonClosed.eventually_transportSign_glued`,
  `FarTopology.InstantonClosed.eventually_transportSign_glued_reversed`: the product of the signs.
* `FarTopology.InstantonClosed.isIndexOneSign_of_segments`: the sign of index one.
* `FarTopology.InstantonClosed.eventually_hasDerivAt_leftPreglue`,
  `FarTopology.InstantonClosed.eventually_hasDerivAt_rightPreglue`: the velocity at the two ends.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border TransportSign relSign)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {e : OrientedFrame o}

/-- Borders of the switch operators of the piece `L₁`, translated to `a` and put after the fixed
borders `z`, frame the glued switch operators with the same relative signs, for late parameters. -/
def IsGluedPiece {X : Type*} (e : OrientedFrame o) (l : Filter X) (L₁ : ℝ → Pair M → Pair M)
    (L : X → ℝ → Pair M → Pair M) (a : X → ℝ) (z : X → Border (PairPath M) (PairPath M)) : Prop :=
  (∀ g c d, IsContinuousFraming (fun σ => switchOperator L₁ (0, σ))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) (Icc c d)
      g → ∀ᶠ x in l, IsContinuousFraming (fun σ => switchOperator (L x) (0, a x + σ))
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
        (Icc c d) ((z x).append (g.transport (shift (a x)) (shift (-a x))))) ∧
    ∀ σ (g g' : Border (PairPath M) (PairPath M)),
      g.IsFraming (switchOperator L₁ (0, σ)) (orientationSubmodule e) (orientationSubmodule e)
        (evalForms M) →
      g'.IsFraming (switchOperator L₁ (0, σ)) (orientationSubmodule e) (orientationSubmodule e)
        (evalForms M) → ∀ᶠ x in l,
        relSign (switchOperator (L x) (0, a x + σ)) (orientationSubmodule e : Set (PairPath M))
            (orientationSubmodule e) (evalForms M)
            ((z x).append (g.transport (shift (a x)) (shift (-a x))))
            ((z x).append (g'.transport (shift (a x)) (shift (-a x)))) =
          relSign (switchOperator L₁ (0, σ)) (orientationSubmodule e : Set (PairPath M))
            (orientationSubmodule e) (evalForms M) g g'

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A border translated by zero. -/
theorem transport_shift_zero (x : Border (PairPath M) (PairPath M)) :
    x.transport (shift 0) (shift (-0)) = x := by
  obtain ⟨m, n, ψ, Q, N⟩ := x
  simp only [SingularInstanton.Border.transport, neg_zero, shift_zero]
  rfl

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A carried border has the levels of the original one. -/
theorem transport_levels (u v : PairPath M → PairPath M) (x : Border (PairPath M) (PairPath M)) :
    (x.transport u v).m = x.m ∧ (x.transport u v).n = x.n := by
  obtain ⟨m, n, ψ, Q, N⟩ := x
  exact ⟨rfl, rfl⟩

/-- Along a straight segment in a set of glued framings the glued borders are transported to each
other with the sign one. -/
theorem IsGluedFraming.transportSign_segment {L : ℝ → Pair M → Pair M}
    (hL : IsLocallyFramed e L) {x y : Border (PairPath M) (PairPath M)} {S : Set (ℝ × ℝ)}
    (h : IsGluedFraming e L x y S) {p q : ℝ × ℝ}
    (hpq : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • p + r • q ∈ S) :
    TransportSign (fun r : ℝ => switchOperator L ((1 - r) • p + r • q))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
      (gluedBorder x y p) (gluedBorder x y q) 1 := by
  have hγ : Continuous fun r : ℝ => (1 - r) • p + r • q := by fun_prop
  have key := transportSign_one_of_locallyConstant (fun t _ => (hL _).1)
    (fun t _ => by
      obtain ⟨g, V, hV, hg⟩ := (hL ((1 - t) • p + t • q)).2
      exact ⟨g, _, mem_nhdsWithin_of_mem_nhds (hγ.continuousAt hV),
        hg.comp hγ.continuousOn fun _ hs => hs⟩)
    (fun r : ℝ => gluedBorder x y ((1 - r) • p + r • q))
    (fun σ₀ hσ₀ => h.along hγ hpq σ₀ hσ₀)
  simpa using key

/-- Two segments one after the other: the straight segment between their ends carries the product
of their signs. -/
theorem transportSign_segment_trans {L : ℝ → Pair M → Pair M} (hL : IsLocallyFramed e L)
    {p q w : ℝ × ℝ} {f g h : Border (PairPath M) (PairPath M)} {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (h₁ : TransportSign (fun r : ℝ => switchOperator L ((1 - r) • p + r • q))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) f g s)
    (h₂ : TransportSign (fun r : ℝ => switchOperator L ((1 - r) • q + r • w))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) g h t) :
    TransportSign (fun r : ℝ => switchOperator L ((1 - r) • p + r • w))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) f h
      (s * t) := by
  have hf : f.IsFraming (switchOperator L p) (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M) := by simpa using (h₁.isFraming hs).1
  have hg : g.IsFraming (switchOperator L q) (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M) := by simpa using (h₁.isFraming hs).2
  have hh : h.IsFraming (switchOperator L w) (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M) := by simpa using (h₂.isFraming ht).2
  have hseg := SingularInstanton.TransportSign.trans (hL _).1 (by simp) (by simpa using hg) h₁ h₂
  -- the broken path is homotopic to the straight one
  set γ : ℝ → ℝ × ℝ := fun r =>
    if r ≤ 1 / 2 then (1 - 2 * r) • p + (2 * r) • q
    else (1 - (2 * r - 1)) • q + (2 * r - 1) • w with hγ
  have hγc : Continuous γ := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
    rintro r (rfl : r = 1 / 2)
    norm_num
  have hγp : γ 0 = p := by simp [hγ]
  have hγw : γ 1 = w := by norm_num [hγ]
  have hop : (fun r : ℝ => if r ≤ 1 / 2 then switchOperator L ((1 - 2 * r) • p + (2 * r) • q)
      else switchOperator L ((1 - (2 * r - 1)) • q + (2 * r - 1) • w)) =
      fun r => switchOperator L (γ r) := by
    funext r
    simp only [hγ]
    split <;> rfl
  rw [hop] at hseg
  have hloc : ∀ {Z : Type} [TopologicalSpace Z] (δ : Z → ℝ × ℝ), Continuous δ → ∀ (I : Set Z)
      (z : Z), ∃ g, ∃ V ∈ 𝓝[I] z, IsContinuousFraming (fun v => switchOperator L (δ v))
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) V g := by
    intro Z _ δ hδ I z
    obtain ⟨g, V, hV, hgc⟩ := (hL (δ z)).2
    exact ⟨g, δ ⁻¹' V, mem_nhdsWithin_of_mem_nhds (hδ.continuousAt hV),
      hgc.comp hδ.continuousOn fun _ hv => hv⟩
  obtain ⟨v, -, hv⟩ := exists_transportSign_of_local
    (D := fun r : ℝ => switchOperator L ((1 - r) • p + r • w)) (fun r _ => (hL _).1)
    (fun r _ => hloc _ (by fun_prop) _ r) (f₀ := f) (f₁ := h) (by simpa using hf)
    (by simpa using hh)
  have key := transportSign_eq_of_square
    (D := fun z : ℝ × ℝ => switchOperator L ((1 - z.1) • γ z.2 + z.1 • ((1 - z.2) • p + z.2 • w)))
    (f₀ := fun _ => f) (f₁ := fun _ => h) (s := s * t) (s' := v) (fun z _ => (hL _).1)
    (fun z _ => hloc _ (by fun_prop) _ z)
    (fun σ₀ _ => ⟨f, univ, univ_mem, ?_, fun σ _ => ⟨?_, ?_⟩⟩)
    (fun σ₀ _ => ⟨h, univ, univ_mem, ?_, fun σ _ => ⟨?_, ?_⟩⟩)
    (by simpa using hseg) (by simpa using hv)
  · rwa [key]
  all_goals
    have hcol : ∀ σ : ℝ, (1 - σ) • γ 0 + σ • ((1 - (0 : ℝ)) • p + (0 : ℝ) • w) = p ∧
        (1 - σ) • γ 1 + σ • ((1 - (1 : ℝ)) • p + (1 : ℝ) • w) = w := fun σ => by
      simp [hγp, hγw, ← add_smul]
    simp only [(hcol _).1, (hcol _).2]
  · exact ⟨fun _ _ => hf, fun _ _ _ => ⟨continuousOn_const, fun _ _ => continuousOn_const⟩⟩
  · exact hf
  · exact ⟨fun _ _ => hh, fun _ _ _ => ⟨continuousOn_const, fun _ _ => continuousOn_const⟩⟩
  · exact hh

/-- Exchanging two borders glued inside a glued border keeps framings, and the orientation when
the exchange is even. -/
theorem isFraming_relSign_gluedBorder_exchange {D : PairPath M → PairPath M}
    (hD : IsLinearMap ℝ fun u : orientationSubmodule e => D u)
    {x₁ x₂ y : Border (PairPath M) (PairPath M)} {a b : ℝ} {p : ℝ × ℝ}
    (h12 : Even (x₁.m * x₂.m + x₁.n * x₂.n))
    (h : (gluedBorder (gluedBorder x₁ x₂ (a, b)) y p).IsFraming D (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M)) :
    (gluedBorder (gluedBorder x₂ x₁ (b, a)) y p).IsFraming D (orientationSubmodule e)
        (orientationSubmodule e) (evalForms M) ∧
      relSign D (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
        (gluedBorder (gluedBorder x₁ x₂ (a, b)) y p)
        (gluedBorder (gluedBorder x₂ x₁ (b, a)) y p) = 1 := by
  simp only [gluedBorder, FloerAnalysis.Orientation.transport_append] at h ⊢
  obtain ⟨hf, hs⟩ := relSign_append_swap hD h
  refine ⟨hf, hs.trans ?_⟩
  simpa only [(transport_levels _ _ _).1, (transport_levels _ _ _).2] using h12.neg_one_pow

/-- An even exchange inside the glued borders keeps their orientations locally constant. -/
theorem IsGluedFraming.exchange {L : ℝ → Pair M → Pair M}
    {x₁ x₂ y : Border (PairPath M) (PairPath M)} {a b : ℝ} {S : Set (ℝ × ℝ)}
    (h : IsGluedFraming e L (gluedBorder x₁ x₂ (a, b)) y S) (hL : IsLocallyFramed e L)
    (h12 : Even (x₁.m * x₂.m + x₁.n * x₂.n)) :
    IsGluedFraming e L (gluedBorder x₂ x₁ (b, a)) y S := fun p₀ hp₀ => by
  obtain ⟨g, V, hV, hg, hb⟩ := h p₀ hp₀
  have key : ∀ p ∈ V, (gluedBorder (gluedBorder x₂ x₁ (b, a)) y p).IsFraming (switchOperator L p)
        (orientationSubmodule e) (orientationSubmodule e) (evalForms M) ∧
      relSign (switchOperator L p) (orientationSubmodule e : Set (PairPath M))
          (orientationSubmodule e) (evalForms M) (gluedBorder (gluedBorder x₂ x₁ (b, a)) y p) g =
        relSign (switchOperator L p) (orientationSubmodule e : Set (PairPath M))
          (orientationSubmodule e) (evalForms M) (gluedBorder (gluedBorder x₁ x₂ (a, b)) y p) g :=
      fun p hp => by
    obtain ⟨hf, hs⟩ := isFraming_relSign_gluedBorder_exchange (hL p).1 h12 (hb p hp).1
    refine ⟨hf, ?_⟩
    rw [← SingularInstanton.relSign_mul (hL p).1 (hb p hp).1 hf (hg.1 p hp)
      ((hb p hp).1.index_eq (hL p).1 hf) (hf.index_eq (hL p).1 (hg.1 p hp)), hs, one_mul]
  refine ⟨g, V, hV, hg, fun p hp => ⟨(key p hp).1, ?_⟩⟩
  rw [(key p hp).2, (hb p hp).2, (key p₀ (mem_of_mem_nhdsWithin hp₀ hV)).2]

/-- A piece glued after a fixed border slides the switch past itself with its own sign. -/
theorem IsGluedPiece.eventually_transportSign {X : Type*} {l : Filter X}
    {L₁ : ℝ → Pair M → Pair M} {L : X → ℝ → Pair M → Pair M} {a : X → ℝ}
    {z : X → Border (PairPath M) (PairPath M)} (h : IsGluedPiece e l L₁ L a z)
    (hlin : ∀ᶠ x in l, IsLocallyFramed e (L x)) {R : ℝ}
    {f₀ f₁ : Border (PairPath M) (PairPath M)} {s : ℤ} (hs : s ≠ 0)
    (hsign : TransportSign (fun r : ℝ => switchOperator L₁ ((1 - r) • (0, -R) + r • (0, R)))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) f₀ f₁ s) :
    ∀ᶠ x in l, TransportSign
      (fun r : ℝ => switchOperator (L x) ((1 - r) • (0, a x + -R) + r • (0, a x + R)))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
      ((z x).append (f₀.transport (shift (a x)) (shift (-a x))))
      ((z x).append (f₁.transport (shift (a x)) (shift (-a x)))) s := by
  have hp : ∀ r : ℝ, (1 - r) • ((0 : ℝ), -R) + r • ((0 : ℝ), R) = (0, (2 * r - 1) * R) :=
    fun r => Prod.ext (by simp) (by simp; ring)
  have hq : ∀ (x : X) (r : ℝ), (1 - r) • ((0 : ℝ), a x + -R) + r • ((0 : ℝ), a x + R) =
      (0, a x + (2 * r - 1) * R) :=
    fun x r => Prod.ext (by simp) (by simp; ring)
  obtain ⟨hf₀, hf₁⟩ := hsign.isFraming hs
  simp only [hp] at hsign hf₀ hf₁
  simp only [hq]
  refine eventually_transportSign_glue (fun x g => (z x).append
    (g.transport (shift (a x)) (shift (-a x)))) (hlin.mono fun x hx r _ => (hx _).1)
    (fun g c d hcd hg => ?_) (fun r _ g g' hg hg' => h.2 _ g g' hg hg') hsign hf₀ hf₁
  by_cases hcd' : d < c
  · refine Eventually.of_forall fun x => ⟨fun t ht => absurd (ht.1.trans ht.2) hcd'.not_ge,
      fun _ _ _ => ?_⟩
    rw [Icc_eq_empty hcd'.not_ge]
    exact ⟨continuousOn_empty _, fun _ _ => continuousOn_empty _⟩
  rw [not_lt] at hcd'
  rcases eq_or_ne R 0 with rfl | hR
  · have hg' := hg.comp (γ := fun _ : ℝ => c) (R := Icc (0 : ℝ) 0) continuousOn_const
      fun _ _ => ⟨le_rfl, hcd'⟩
    have h0 := h.1 g 0 0 ?_
    · refine h0.mono fun x hx => ?_
      simpa using hx.comp (γ := fun _ : ℝ => (0 : ℝ)) (R := Icc c d) continuousOn_const
        fun _ _ => ⟨le_rfl, le_rfl⟩
    refine ⟨fun t ht => ?_, fun w hw y => ?_⟩
    · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      simpa using hg'.1 0 ⟨le_rfl, le_rfl⟩
    · rw [Icc_self]
      exact ⟨continuousOn_singleton _ _, fun _ _ => continuousOn_singleton _ _⟩
  · -- the piece is framed on the image interval
    have hmem : ∀ σ ∈ uIcc ((2 * c - 1) * R) ((2 * d - 1) * R),
        (σ / R + 1) / 2 ∈ Icc c d := fun σ hσ => by
      rcases lt_or_gt_of_ne hR with hR' | hR'
      · rw [uIcc_of_ge (mul_le_mul_of_nonpos_right (by linarith) hR'.le)] at hσ
        constructor
        · have := (le_div_iff_of_neg hR').2 hσ.2
          linarith
        · have := (div_le_iff_of_neg hR').2 hσ.1
          linarith
      · rw [uIcc_of_le (mul_le_mul_of_nonneg_right (by linarith) hR'.le)] at hσ
        constructor
        · have := (le_div_iff₀ hR').2 hσ.1
          linarith
        · have := (div_le_iff₀ hR').2 hσ.2
          linarith
    have hg' : IsContinuousFraming (fun σ => switchOperator L₁ (0, σ))
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
        (Icc (min ((2 * c - 1) * R) ((2 * d - 1) * R))
          (max ((2 * c - 1) * R) ((2 * d - 1) * R))) g := by
      have hid : ∀ σ : ℝ, (2 * ((σ / R + 1) / 2) - 1) * R = σ := fun σ => by field_simp; ring
      have h := hg.comp (γ := fun σ => (σ / R + 1) / 2) (by fun_prop) hmem
      simp only [hid] at h
      exact h
    refine (h.1 g _ _ hg').mono fun x hx => ?_
    exact hx.comp (γ := fun r => (2 * r - 1) * R) (by fun_prop) fun r hr => by
      rcases le_total 0 R with hR' | hR'
      · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right (by linarith [hr.1]) hR'),
          le_trans (mul_le_mul_of_nonneg_right (by linarith [hr.2]) hR') (le_max_right _ _)⟩
      · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right (by linarith [hr.2]) hR'),
          le_trans (mul_le_mul_of_nonpos_right (by linarith [hr.1]) hR') (le_max_left _ _)⟩

/-- **Two glued pieces carry the product of their signs**, the borders of the second piece put
before those of the first.  The first piece sits at `a`, the second at `b`, and the framing `fβ` is
the middle one. -/
theorem eventually_transportSign_glued_reversed {X : Type*} {l : Filter X}
    {L₁ L₂ : ℝ → Pair M → Pair M} {L : X → ℝ → Pair M → Pair M} {a b : X → ℝ}
    {x₁ x₂ c₁ c₂ fα fβ fγ : Border (PairPath M) (PairPath M)} {R : ℝ} {s t : ℤ}
    (hs : IsUnit s) (ht : IsUnit t) (hgap : Tendsto (fun x => b x - a x) l atTop)
    (h₁ : ∀ p ∈ switchEarly R, ∀ q ∈ switchLate R,
      TransportSign (fun r : ℝ => switchOperator L₁ ((1 - r) • p + r • q))
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
        (gluedBorder x₁ fα p) (gluedBorder c₁ fβ q) s)
    (h₂ : ∀ p ∈ switchEarly R, ∀ q ∈ switchLate R,
      TransportSign (fun r : ℝ => switchOperator L₂ ((1 - r) • p + r • q))
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
        (gluedBorder x₂ fβ p) (gluedBorder c₂ fγ q) t)
    (hL : ∀ᶠ x in l, IsLocallyFramed e (L x))
    (hp₁ : IsGluedPiece e l L₁ L a fun x => x₂.transport (shift (b x)) (shift (-b x)))
    (hp₂ : IsGluedPiece e l L₂ L b fun x => c₁.transport (shift (a x)) (shift (-a x)))
    (hE : ∀ᶠ x in l, IsGluedFraming e (L x) (gluedBorder x₂ x₁ (b x, a x)) fα
      (switchEarly (R - a x)))
    (hmid : ∀ᶠ x in l, IsGluedFraming e (L x) (gluedBorder x₂ c₁ (b x, a x)) fβ
      (switchLate (a x + R) ∩ switchEarly (R - b x)))
    (hT : ∀ᶠ x in l, IsGluedFraming e (L x) (gluedBorder c₁ c₂ (a x, b x)) fγ
      (switchLate (R + b x)))
    (h21 : Even (x₂.m * c₁.m + x₂.n * c₁.n)) :
    ∀ᶠ x in l, ∀ p ∈ switchEarly (R - a x), ∀ q ∈ switchLate (R + b x),
      TransportSign (fun r : ℝ => switchOperator (L x) ((1 - r) • p + r • q))
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
        (gluedBorder (gluedBorder x₂ x₁ (b x, a x)) fα p)
        (gluedBorder (gluedBorder c₁ c₂ (a x, b x)) fγ q) (s * t) := by
  have hp : ((0 : ℝ), -R) ∈ switchEarly R := show -R + R ≤ 0 by linarith
  have hq : ((0 : ℝ), R) ∈ switchLate R := show 0 + R ≤ R by linarith
  filter_upwards [hp₁.eventually_transportSign hL hs.ne_zero (h₁ _ hp _ hq),
    hp₂.eventually_transportSign hL ht.ne_zero (h₂ _ hp _ hq), hL, hE, hmid, hT,
    hgap.eventually_ge_atTop (2 * R)] with x k₁ k₂ hLx hEx hMx hTx hx
  have htr : ∀ (u w : Border (PairPath M) (PairPath M)) (c ρ : ℝ),
      (gluedBorder u w (0, ρ)).transport (shift c) (shift (-c)) =
        (u.transport (shift c) (shift (-c))).append
          (w.transport (shift (c + ρ)) (shift (-(c + ρ)))) := fun u w c ρ => by
    rw [gluedBorder, FloerAnalysis.Orientation.transport_append, transport_shift_shift,
      transport_shift_shift, add_zero]
  have hgl : ∀ (u w : Border (PairPath M) (PairPath M)) (ρ : ℝ), gluedBorder u w (0, ρ) =
      u.append (w.transport (shift ρ) (shift (-ρ))) := fun u w ρ => by
    rw [gluedBorder, transport_shift_zero]
  simp only [htr] at k₁ k₂
  obtain ⟨f₁, g₁⟩ := k₁.isFraming hs.ne_zero
  obtain ⟨f₂, g₂⟩ := k₂.isFraming ht.ne_zero
  simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at f₁ g₁ f₂ g₂
  have hP₀ : ((0 : ℝ), a x + -R) ∈ switchEarly (R - a x) :=
    show a x + -R + (R - a x) ≤ 0 by linarith
  have hP₃ : ((0 : ℝ), b x + R) ∈ switchLate (R + b x) :=
    show 0 + (R + b x) ≤ b x + R by linarith
  have hmemM : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • ((0 : ℝ), a x + R) + r • ((0 : ℝ), b x + -R) ∈
      switchLate (a x + R) ∩ switchEarly (R - b x) := fun r hr => by
    simp only [switchLate, switchEarly, mem_inter_iff, mem_ofPred_eq, Prod.smul_mk,
      Prod.mk_add_mk, smul_eq_mul]
    constructor <;> nlinarith [hr.1, hr.2]
  have kM := hMx.transportSign_segment hLx hmemM
  obtain ⟨fM, gM⟩ := kM.isFraming one_ne_zero
  simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at fM gM
  obtain ⟨_, V, hV, -, hbE⟩ := hEx _ hP₀
  have fE := (hbE _ (mem_of_mem_nhdsWithin hP₀ hV)).1
  obtain ⟨_, W, hW, -, hbT⟩ := hTx _ hP₃
  have fT := (hbT _ (mem_of_mem_nhdsWithin hP₃ hW)).1
  rw [hgl, gluedBorder] at fE fT fM gM
  rw [hgl, hgl, gluedBorder] at kM
  have hlin := fun p : ℝ × ℝ => (hLx p).1
  -- bracketing and exchanges at the four corners
  have r0 : relSign (switchOperator (L x) (0, a x + -R))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
      (((x₂.transport (shift (b x)) (shift (-b x))).append
          (x₁.transport (shift (a x)) (shift (-a x)))).append
        (fα.transport (shift (a x + -R)) (shift (-(a x + -R)))))
      ((x₂.transport (shift (b x)) (shift (-b x))).append
        ((x₁.transport (shift (a x)) (shift (-a x))).append
          (fα.transport (shift (a x + -R)) (shift (-(a x + -R)))))) = 1 :=
    relSign_append_assoc (hlin _) fE
  have r1 : relSign (switchOperator (L x) (0, a x + R))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
      ((x₂.transport (shift (b x)) (shift (-b x))).append
        ((c₁.transport (shift (a x)) (shift (-a x))).append
          (fβ.transport (shift (a x + R)) (shift (-(a x + R))))))
      (((x₂.transport (shift (b x)) (shift (-b x))).append
          (c₁.transport (shift (a x)) (shift (-a x)))).append
        (fβ.transport (shift (a x + R)) (shift (-(a x + R))))) = 1 := by
    rw [SingularInstanton.relSign_comm (hlin _), relSign_append_assoc (hlin _) fM]
  have r2 : relSign (switchOperator (L x) (0, b x + -R))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
      (((x₂.transport (shift (b x)) (shift (-b x))).append
          (c₁.transport (shift (a x)) (shift (-a x)))).append
        (fβ.transport (shift (b x + -R)) (shift (-(b x + -R)))))
      ((c₁.transport (shift (a x)) (shift (-a x))).append
        ((x₂.transport (shift (b x)) (shift (-b x))).append
          (fβ.transport (shift (b x + -R)) (shift (-(b x + -R)))))) = 1 := by
    obtain ⟨hf, hsw⟩ := relSign_append_swap (hlin _) gM
    rw [← SingularInstanton.relSign_mul (hlin _) gM hf f₂ (gM.index_eq (hlin _) hf)
      (hf.index_eq (hlin _) f₂), hsw, relSign_append_assoc (hlin _) hf, mul_one]
    simpa only [(transport_levels _ _ _).1, (transport_levels _ _ _).2] using h21.neg_one_pow
  have r3 : relSign (switchOperator (L x) (0, b x + R))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
      ((c₁.transport (shift (a x)) (shift (-a x))).append
        ((c₂.transport (shift (b x)) (shift (-b x))).append
          (fγ.transport (shift (b x + R)) (shift (-(b x + R))))))
      (((c₁.transport (shift (a x)) (shift (-a x))).append
          (c₂.transport (shift (b x)) (shift (-b x)))).append
        (fγ.transport (shift (b x + R)) (shift (-(b x + R))))) = 1 := by
    rw [SingularInstanton.relSign_comm (hlin _), relSign_append_assoc (hlin _) fT]
  -- the three segments, with their borders bracketed alike
  have e₁ := transportSign_change_ends k₁
    (by simpa only [sub_zero, one_smul, zero_smul, add_zero] using f₁)
    (by simpa only [sub_zero, one_smul, zero_smul, add_zero] using fE)
    (by simpa only [sub_self, one_smul, zero_smul, zero_add] using g₁)
    (by simpa only [sub_self, one_smul, zero_smul, zero_add] using fM)
  have e₂ := transportSign_change_ends k₂
    (by simpa only [sub_zero, one_smul, zero_smul, add_zero] using f₂)
    (by simpa only [sub_zero, one_smul, zero_smul, add_zero] using gM)
    (by simpa only [sub_self, one_smul, zero_smul, zero_add] using g₂)
    (by simpa only [sub_self, one_smul, zero_smul, zero_add] using fT)
  simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add, r0, r1, one_mul,
    mul_one] at e₁
  simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add, r2, r3, one_mul,
    mul_one] at e₂
  have key := transportSign_segment_trans hLx (by simpa using hs.ne_zero) ht.ne_zero
    (transportSign_segment_trans hLx hs.ne_zero one_ne_zero e₁ kM) e₂
  rw [mul_one] at key
  obtain ⟨v, -, hv⟩ := exists_switchSign hLx hEx hTx
  have := hv _ hP₀ _ hP₃
  rw [hgl, hgl, gluedBorder, gluedBorder] at this
  obtain rfl := key.eq_sign this
  exact hv

/-- **Two glued pieces carry the product of their signs**, also with the borders in the order of
the pieces, when exchanging the auxiliary borders is even. -/
theorem eventually_transportSign_glued {X : Type*} {l : Filter X}
    {L₁ L₂ : ℝ → Pair M → Pair M} {L : X → ℝ → Pair M → Pair M} {a b : X → ℝ}
    {x₁ x₂ c₁ c₂ fα fβ fγ : Border (PairPath M) (PairPath M)} {R : ℝ} {s t : ℤ}
    (hs : IsUnit s) (ht : IsUnit t) (hgap : Tendsto (fun x => b x - a x) l atTop)
    (h₁ : ∀ p ∈ switchEarly R, ∀ q ∈ switchLate R,
      TransportSign (fun r : ℝ => switchOperator L₁ ((1 - r) • p + r • q))
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
        (gluedBorder x₁ fα p) (gluedBorder c₁ fβ q) s)
    (h₂ : ∀ p ∈ switchEarly R, ∀ q ∈ switchLate R,
      TransportSign (fun r : ℝ => switchOperator L₂ ((1 - r) • p + r • q))
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
        (gluedBorder x₂ fβ p) (gluedBorder c₂ fγ q) t)
    (hL : ∀ᶠ x in l, IsLocallyFramed e (L x))
    (hp₁ : IsGluedPiece e l L₁ L a fun x => x₂.transport (shift (b x)) (shift (-b x)))
    (hp₂ : IsGluedPiece e l L₂ L b fun x => c₁.transport (shift (a x)) (shift (-a x)))
    (hE : ∀ᶠ x in l, IsGluedFraming e (L x) (gluedBorder x₁ x₂ (a x, b x)) fα
      (switchEarly (R - a x)))
    (hmid : ∀ᶠ x in l, IsGluedFraming e (L x) (gluedBorder x₂ c₁ (b x, a x)) fβ
      (switchLate (a x + R) ∩ switchEarly (R - b x)))
    (hT : ∀ᶠ x in l, IsGluedFraming e (L x) (gluedBorder c₁ c₂ (a x, b x)) fγ
      (switchLate (R + b x)))
    (h12 : Even (x₁.m * x₂.m + x₁.n * x₂.n)) (h21 : Even (x₂.m * c₁.m + x₂.n * c₁.n)) :
    ∀ᶠ x in l, ∀ p ∈ switchEarly (R - a x), ∀ q ∈ switchLate (R + b x),
      TransportSign (fun r : ℝ => switchOperator (L x) ((1 - r) • p + r • q))
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
        (gluedBorder (gluedBorder x₁ x₂ (a x, b x)) fα p)
        (gluedBorder (gluedBorder c₁ c₂ (a x, b x)) fγ q) (s * t) := by
  have hsw : ∀ᶠ x in l, IsGluedFraming e (L x) (gluedBorder x₂ x₁ (b x, a x)) fα
      (switchEarly (R - a x)) := by
    filter_upwards [hL, hE] with x hLx hEx
    exact hEx.exchange hLx h12
  filter_upwards [eventually_transportSign_glued_reversed hs ht hgap h₁ h₂ hL hp₁ hp₂ hsw hmid hT
    h21, hL, hE] with x hx hLx hEx p hp q hq
  have k := hx p hp q hq
  obtain ⟨f0, f1⟩ := k.isFraming (hs.mul ht).ne_zero
  simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at f0 f1
  obtain ⟨_, V, hV, -, hb⟩ := hEx p hp
  have f0' := (hb p (mem_of_mem_nhdsWithin hp hV)).1
  have h := transportSign_change_ends k
    (by simpa only [sub_zero, one_smul, zero_smul, add_zero] using f0)
    (by simpa only [sub_zero, one_smul, zero_smul, add_zero] using f0')
    (by simpa only [sub_self, one_smul, zero_smul, zero_add] using f1)
    (by simpa only [sub_self, one_smul, zero_smul, zero_add] using f1)
  simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add,
    SingularInstanton.relSign_self f1 (orientationSubmodule e).zero_mem
      (orientationSubmodule e).zero_mem (hLx q).1.map_zero,
    (isFraming_relSign_gluedBorder_exchange (hLx p).1 h12 f0').2, one_mul, mul_one] at h
  exact h

/-- **The glued paths of the definition.**  A sign of all straight paths across the switch square
is the sign of the paths by which the signs of solutions are defined. -/
theorem exists_transportSign_switchTime_of_segments {L : ℝ → Pair M → Pair M}
    {x y x' y' : Border (PairPath M) (PairPath M)} {R R' : ℝ} {s : ℤ}
    (h : ∀ p ∈ switchEarly R, ∀ q ∈ switchLate R',
      TransportSign (fun r : ℝ => switchOperator L ((1 - r) • p + r • q))
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
        (gluedBorder x y p) (gluedBorder x' y' q) s) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, TransportSign
      (fun r => pathOperator (fun t => L (switchTime T r t))
        fun t => Real.smoothTransition (-switchTime (-T) r t))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
      ((x.transport (shift T) (shift (-T))).append (y.transport (shift (-T)) (shift T)))
      ((x'.transport (shift (-T)) (shift T)).append (y'.transport (shift T) (shift (-T)))) s := by
  refine ⟨max (R / 2) (R' / 2), fun T hT => ?_⟩
  have h₁ := le_max_left (R / 2) (R' / 2)
  have h₂ := le_max_right (R / 2) (R' / 2)
  have key := h (T, -T) (show -T + R ≤ T by linarith) (-T, T) (show -T + R' ≤ T by linarith)
  have hop : (fun r : ℝ => switchOperator L ((1 - r) • (T, -T) + r • (-T, T))) =
      fun r => pathOperator (fun t => L (switchTime T r t))
        fun t => Real.smoothTransition (-switchTime (-T) r t) := by
    funext r
    simp only [switchOperator, switchTime, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    congr 1
    · funext t; congr 1; ring
    · funext t; congr 1; ring
  rw [hop] at key
  simpa [gluedBorder] using key

/-- **The sign of the definition on all straight paths.**  A sign of the paths by which signs of
solutions are defined is that of all straight paths across a framed switch square. -/
theorem transportSign_segments_of_switchTime {L : ℝ → Pair M → Pair M}
    (hL : IsLocallyFramed e L) {x y x' y' : Border (PairPath M) (PairPath M)} {R R' : ℝ} {s : ℤ}
    (hE : IsGluedFraming e L x y (switchEarly R)) (hT : IsGluedFraming e L x' y' (switchLate R'))
    (h : ∃ T₀ : ℝ, ∀ T ≥ T₀, TransportSign
      (fun r => pathOperator (fun t => L (switchTime T r t))
        fun t => Real.smoothTransition (-switchTime (-T) r t))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
      ((x.transport (shift T) (shift (-T))).append (y.transport (shift (-T)) (shift T)))
      ((x'.transport (shift (-T)) (shift T)).append (y'.transport (shift T) (shift (-T)))) s) :
    ∀ p ∈ switchEarly R, ∀ q ∈ switchLate R',
      TransportSign (fun r : ℝ => switchOperator L ((1 - r) • p + r • q))
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
        (gluedBorder x y p) (gluedBorder x' y' q) s := by
  obtain ⟨v, -, hv⟩ := exists_switchSign hL hE hT
  obtain ⟨T₁, hT₁⟩ := exists_transportSign_switchTime_of_segments hv
  obtain ⟨T₀, hT₀⟩ := h
  obtain rfl := (hT₀ _ (le_max_left T₀ T₁)).eq_sign (hT₁ _ (le_max_right T₀ T₁))
  exact hv

section IndexOne

variable [MeasurableSpace M] [BorelSpace M] {e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **The sign of index one from all straight paths.** -/
theorem isIndexOneSign_of_segments [CompactSpace M] {H : Homotopy P π P' π'}
    {fα fβ bA c : Border (PairPath M) (PairPath M)} {A : ℝ → Form M} {v : PairPath M}
    (hpair : IsIndexOnePair H bA c A v) {R R' : ℝ} {σ : ℤ}
    (h : ∀ p ∈ switchEarly R, ∀ q ∈ switchLate R',
      TransportSign (fun r : ℝ =>
          switchOperator (fun t => H.operatorAt t (A t)) ((1 - r) • p + r • q))
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
        (gluedBorder bA fα p) (gluedBorder c fβ q) σ) :
    IsIndexOneSign H fα fβ A v σ := by
  obtain ⟨T₀, hT₀⟩ := exists_transportSign_switchTime_of_segments h
  rw [coe_orientationSubmodule] at hT₀
  exact ⟨bA, c, hpair, T₀, hT₀⟩

end IndexOne

variable {β : Form M} {A A' : ℝ → Form M} {q : PairPath M → ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A form that evaluates a path of forms, along a curve of such paths which eventually runs
through `A` at a multiple of the speed. -/
theorem hasDerivAt_evalForm_comp (hA : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × M => A p.1 a p.2) (p : ℝ × M) (w : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) {T k : ℝ} {c : ℝ}
    {B : ℝ → PairPath M} (hB : ∀ᶠ s in 𝓝 T, B s p.1 = ((0 : M → ℍ[ℝ]), A (c + k * s)))
    (hc : c + k * T = p.1) :
    HasDerivAt (fun s => ⟪(B s p.1).1 p.2, w.1⟫ + ∑ a, ⟪(B s p.1).2 a p.2, w.2 a⟫)
      (k * (⟪(velocity A p.1).1 p.2, w.1⟫ + ∑ a, ⟪(velocity A p.1).2 a p.2, w.2 a⟫)) T := by
  have hd : ∀ a, HasDerivAt (fun r => A r a p.2) (deriv (fun r => A r a p.2) p.1) p.1 := fun a =>
    (((hA a).comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable
      (by simp) p.1).hasDerivAt
  have hlin : HasDerivAt (fun s => c + k * s) k T := by
    simpa using ((hasDerivAt_id T).const_mul k).const_add c
  have hsum : HasDerivAt (fun s => ∑ a, ⟪A (c + k * s) a p.2, w.2 a⟫)
      (k * ∑ a, ⟪deriv (fun r => A r a p.2) p.1, w.2 a⟫) T := by
    rw [Finset.mul_sum]
    refine HasDerivAt.fun_sum fun a _ => ?_
    have h := (hd a).scomp_of_eq T hlin hc.symm
    simpa [real_inner_smul_left] using h.inner ℝ (hasDerivAt_const T (w.2 a))
  simp only [velocity, Pi.zero_apply, inner_zero_left, zero_add]
  exact hsum.congr_of_eventuallyEq (hB.mono fun s hs => by simp [hs])

omit [IsManifold (𝓡 3) ∞ M] in
/-- **A trajectory before a solution moves forwards.**  As the length of the splice grows, a
form at the trajectory, positive on its velocity, grows at twice that value. -/
theorem eventually_hasDerivAt_leftPreglue (hA : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × M => A p.1 a p.2) (hq : q ∈ evalForms M) :
    ∀ᶠ T in atTop, HasDerivAt
      (fun s => q (shift (2 * T) fun t => (0, preglue β A A' s (t + s))))
      (2 * q (velocity A)) T := by
  obtain ⟨p, w, rfl⟩ := hq
  filter_upwards [eventually_gt_atTop (p.1 + 1)] with T hT
  refine hasDerivAt_evalForm_comp hA p w (c := p.1 - 2 * T) ?_ (by ring)
  filter_upwards [eventually_lt_nhds (show T < 2 * T - p.1 - 1 by linarith)] with s hs
  simp only [shift]
  rw [preglue_of_le β A A' s (by linarith)]
  congr 2
  ring

omit [IsManifold (𝓡 3) ∞ M] in
/-- **A trajectory after a solution moves backwards.**  As the length of the splice grows, a form
at the trajectory, positive on its velocity, falls at twice that value. -/
theorem eventually_hasDerivAt_rightPreglue
    (hA' : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => A' p.1 a p.2)
    (hq : q ∈ evalForms M) :
    ∀ᶠ T in atTop, HasDerivAt
      (fun s => q (shift (-(2 * T)) fun t => (0, preglue β A A' s (t - s))))
      (-2 * q (velocity A')) T := by
  obtain ⟨p, w, rfl⟩ := hq
  filter_upwards [eventually_gt_atTop (1 - p.1)] with T hT
  refine hasDerivAt_evalForm_comp hA' p w (c := p.1 + 2 * T) ?_ (by ring)
  filter_upwards [eventually_lt_nhds (show T < 2 * T + p.1 - 1 by linarith)] with s hs
  simp only [shift, sub_neg_eq_add]
  rw [preglue_of_ge β A A' s (by linarith)]
  congr 2
  ring

end FarTopology.InstantonClosed

end
