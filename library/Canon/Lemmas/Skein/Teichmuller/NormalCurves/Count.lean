import Canon.Lemmas.DefectTQFT.AGS.CyclicConjugacy
import Canon.Lemmas.Skein.Teichmuller.NormalCurves.NormalHolonomy
import Canon.Lemmas.Skein.Teichmuller.NormalCurves.Reparametrisation

/-!
# Isotopic normal curves cross each edge equally often

A closed curve on a punctured surface that runs through the triangles of an ideal triangulation
without turning back crosses an edge as often as every isotopic curve with this property.

## Main statements

* `NormalCurves.card_exits_eq`: the numbers of crossings are equal.
-/

noncomputable section

open Set Topology Filter CombinatorialTriangulation PuncturedSurface

namespace NormalCurves

section Words

variable {α : Type*}

open FreeGroup

/-- The inverse of a cyclically reduced word is cyclically reduced. -/
theorem isCyclicallyReduced_invRev {L : List (α × Bool)} (h : IsCyclicallyReduced L) :
    IsCyclicallyReduced (invRev L) := by
  refine ⟨?_, fun a ha b hb e => ?_⟩
  · have h1 := h.1
    unfold FreeGroup.IsReduced at h1 ⊢
    unfold invRev
    rw [List.isChain_reverse, List.isChain_map]
    exact h1.imp fun a b hab e => by simpa using (hab e.symm).symm
  · unfold invRev at ha hb
    rw [List.getLast?_reverse, List.head?_map] at ha
    rw [List.head?_reverse, List.getLast?_map] at hb
    simp only [Option.mem_def, Option.map_eq_some_iff] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    simpa using (h.2 b' hb' a' ha' e.symm).symm

/-- Cyclically reduced words with conjugate or inversely conjugate values have the same number of
letters of each kind. -/
theorem countP_eq_of_conj [DecidableEq α] {L L' : List (α × Bool)} (h : IsCyclicallyReduced L)
    (h' : IsCyclicallyReduced L') (hne : L ≠ []) {c : FreeGroup α}
    (hc : c * mk L' * c⁻¹ = mk L ∨ c * (mk L')⁻¹ * c⁻¹ = mk L) (p : α → Bool) :
    L'.countP (fun l => p l.1) = L.countP fun l => p l.1 := by
  rcases hc with hc | hc
  · obtain ⟨A, B, -, rfl, rfl, -⟩ := exists_rotation_of_conj h hne h' hc
    rw [List.countP_append, List.countP_append, add_comm]
  · rw [inv_mk] at hc
    obtain ⟨A, B, -, rfl, e, -⟩ :=
      exists_rotation_of_conj h hne (isCyclicallyReduced_invRev h') hc
    have e' : (invRev L').countP (fun l => p l.1) = L'.countP fun l => p l.1 := by
      unfold invRev
      rw [List.countP_reverse, List.countP_map]
      rfl
    rw [← e', e, List.countP_append, List.countP_append, add_comm]

end Words

/-- An element of the normal closure of the maps isotopic to the identity is homotopic to it. -/
theorem homotopic_of_mem_normalClosure {X : Type*} [TopologicalSpace X] {g : X ≃ₜ X}
    (h : g ∈ Subgroup.normalClosure {f : X ≃ₜ X | (Homeomorph.refl _).IsotopicB f}) :
    (ContinuousMap.id X).Homotopic g := by
  let N : Subgroup (X ≃ₜ X) :=
    { carrier := {f | (ContinuousMap.id X).Homotopic f}
      one_mem' := .refl _
      mul_mem' := fun {a b} ha hb => ContinuousMap.Homotopic.comp ha hb
      inv_mem' := fun {a} ha => by
        have h := (ContinuousMap.Homotopic.comp ha (.refl (a.symm : C(X, X)))).symm
        rwa [show (a : C(X, X)).comp (a.symm : C(X, X)) = ContinuousMap.id X from
          ContinuousMap.ext a.apply_symm_apply] at h }
  have : N.Normal := ⟨fun a ha b => by
    have h := ContinuousMap.Homotopic.comp (.refl (b : C(X, X)))
      (ContinuousMap.Homotopic.comp ha (.refl (b.symm : C(X, X))))
    rwa [show (b : C(X, X)).comp ((ContinuousMap.id X).comp (b.symm : C(X, X))) =
      ContinuousMap.id X from ContinuousMap.ext b.apply_symm_apply] at h⟩
  refine Subgroup.normalClosure_le_normal (N := N) ?_ h
  rintro f ⟨F⟩
  exact ⟨F.toHomotopy⟩

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {Sp : PuncturedSurface 𝓜 F} {T : Sp.IdealTriangulation} {ε ε' : Sp.punctures → ℤˣ}
  {C C' : Set Sp.carrier} (w : WoundPath T ε C)

/-- The times of a periodic normal path move by one over a period. -/
theorem time_add_mul (h0 : w.period ≠ 0) (k n : ℤ) :
    w.time (k + n * w.period) = w.time k + n := by
  have h := w.winds
  rw [if_neg h0] at h
  have h := h.2.2.2
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_mul, one_mul, ← add_assoc, h, ih]
    push_cast
    ring
  | pred n ih =>
    have := h (k + (-(n : ℤ) - 1) * w.period)
    rw [sub_mul, one_mul, add_assoc, sub_add_cancel, ih] at this
    push_cast at this ⊢
    rw [sub_mul, one_mul]
    linarith

/-- A periodic normal path is continuous. -/
theorem continuous_curve (h0 : w.period ≠ 0) : Continuous w.curve := by
  have hN : (0 : ℤ) < w.period := by exact_mod_cast Nat.pos_of_ne_zero h0
  have ht : ∀ n : ℤ, w.time (n * w.period) = w.time 0 + n := fun n => by
    simpa using time_add_mul w h0 0 n
  have hm := w.strictMono_time.monotone
  refine LocallyFinite.continuous (f := fun k : ℤ => Icc (w.time k) (w.time (k + 1))) ?_ ?_
    (fun k => isClosed_Icc) fun k => ?_
  · intro x
    obtain ⟨m, hm₁⟩ := exists_int_lt (x - 1 - w.time 0)
    obtain ⟨n, hn⟩ := exists_int_gt (x + 1 - w.time 0)
    refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
      (finite_Icc (m * w.period - 1) (n * w.period)).subset ?_⟩
    rintro k ⟨y, ⟨hy₁, hy₂⟩, hy₃, hy₄⟩
    constructor
    · by_contra! h
      have := hm (show k + 1 ≤ m * w.period by omega)
      rw [ht] at this
      linarith
    · by_contra! h
      have := hm h.le
      rw [ht] at this
      linarith
  · rw [eq_univ_iff_forall]
    intro x
    obtain ⟨m, hm₁⟩ := exists_int_lt (x - w.time 0)
    obtain ⟨n, hn⟩ := exists_int_gt (x - w.time 0)
    obtain ⟨k, hk, hk'⟩ := Int.exists_greatest_of_bdd (P := fun k => w.time k ≤ x)
      ⟨n * w.period, fun z hz => by
        by_contra! h
        have := hm h.le
        rw [ht] at this
        linarith⟩ ⟨m * w.period, by rw [ht]; linarith⟩
    refine mem_iUnion.2 ⟨k, hk, ?_⟩
    by_contra! h
    exact absurd (hk' (k + 1) h.le) (by omega)
  · obtain ⟨δ, hc, hγ, -⟩ := w.normal k
    refine ContinuousOn.congr ?_ hγ
    exact T.2.toFun.continuous.comp_continuousOn (continuous_sigmaMk.comp_continuousOn hc)

/-- If the holonomy along a normal path changes by a constant factor on the right over a period,
then the inverse of this factor is conjugate to the value of the word of a period. -/
theorem mk_word_eq (h0 : w.period ≠ 0) {u : ℝ → FreeGroup T.1.Edge}
    (h : (edgeCocycle T.2).IsHolonomy w.curve u) {g : FreeGroup T.1.Edge}
    (hg : ∀ t, u (t + 1) = u t * g) : ∃ c, FreeGroup.mk (word w w.period) = c * g⁻¹ * c⁻¹ := by
  obtain ⟨s, hs⟩ := exists_between (w.strictMono_time zero_lt_one)
  have ht : ∀ k, w.time (k + w.period) = w.time k + 1 := fun k => by
    simpa using time_add_mul w h0 k 1
  have := holonomy_eq w h hs w.period (s' := s + 1) (by
    have h1 := ht 0
    have h2 := ht 1
    rw [zero_add] at h1
    rw [add_comm (1 : ℤ)] at h2
    rw [h1, h2]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  refine ⟨u s, ?_⟩
  rw [hg] at this
  rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq, mul_assoc]
  exact this.symm

/-- Isotopic closed curves that run through the triangles without turning back have words with the
same number of letters of each edge. -/
theorem countP_word_eq (w' : WoundPath T ε' C') (h0 : w.period ≠ 0) (h0' : w'.period ≠ 0)
    (hC : C' ∈ Sp.isotopyClass C) (p : T.1.Edge → Bool) :
    (word w' w'.period).countP (fun l => p l.1) = (word w w.period).countP fun l => p l.1 := by
  have := Sp.t2Space
  obtain ⟨g, hg, rfl⟩ := hC
  obtain ⟨Φ⟩ := homotopic_of_mem_normalClosure hg
  have hw := w.winds
  have hw' := w'.winds
  rw [if_neg h0] at hw
  rw [if_neg h0'] at hw'
  obtain ⟨hp, hi, hr, -⟩ := hw
  obtain ⟨hp', hi', hr', -⟩ := hw'
  have hc := continuous_curve w h0
  -- the two parametrisations of the second curve
  obtain ⟨φ, hφ, hφc, hφ1⟩ := exists_reparametrisation (c := g ∘ w.curve) (c' := w'.curve)
    (g.continuous.comp hc) (hp.comp g) (g.injective.comp_injOn hi) (continuous_curve w' h0') hp' hi'
    (by rw [hr', range_comp, hr])
  -- a holonomy along the isotopy
  let K : C(ℝ × ℝ, Sp.carrier) :=
    ⟨fun p => Φ (projIcc 0 1 zero_le_one p.1, w.curve p.2), by fun_prop⟩
  obtain ⟨u, hu⟩ := (edgeCocycle T.2).exists_isHolonomy K
  obtain ⟨a, ha⟩ : ∃ a, ∀ p : ℝ × ℝ, u (p.1, p.2 + 1) = u p * a := by
    have h := hu.comp (f := fun p : ℝ × ℝ => (p.1, p.2 + 1)) (by fun_prop)
    rw [show K ∘ (fun p : ℝ × ℝ => (p.1, p.2 + 1)) = K from funext fun p =>
      congrArg (fun x => Φ (_, x)) (hp p.2)] at h
    exact hu.exists_mul_right h
  obtain ⟨c, hc₁⟩ := mk_word_eq w h0 (u := fun t => u (0, t)) (g := a) (by
    have h := hu.comp (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop)
    rwa [show K ∘ (fun t : ℝ => ((0 : ℝ), t)) = w.curve from funext fun t => by
      show Φ (projIcc 0 1 zero_le_one 0, w.curve t) = _
      rw [projIcc_left]
      exact Φ.apply_zero _] at h) fun t => ha (0, t)
  have hu₁ : (edgeCocycle T.2).IsHolonomy w'.curve fun t => u (1, φ t) := by
    have h := hu.comp (f := fun t : ℝ => ((1 : ℝ), φ t)) (by fun_prop)
    rwa [show K ∘ (fun t : ℝ => ((1 : ℝ), φ t)) = w'.curve from funext fun t => by
      show Φ (projIcc 0 1 zero_le_one 1, w.curve (φ t)) = _
      rw [projIcc_right, hφc]
      exact Φ.apply_one _] at h
  have hconj : ∃ b : FreeGroup T.1.Edge,
      b * FreeGroup.mk (word w' w'.period) * b⁻¹ = FreeGroup.mk (word w w.period) ∨
        b * (FreeGroup.mk (word w' w'.period))⁻¹ * b⁻¹ = FreeGroup.mk (word w w.period) := by
    rcases hφ1 with h1 | h1
    · obtain ⟨b, hb⟩ := mk_word_eq w' h0' hu₁ (g := a) fun t => by rw [h1]; exact ha (1, φ t)
      exact ⟨c * b⁻¹, Or.inl (by rw [hb, hc₁]; group)⟩
    · obtain ⟨b, hb⟩ := mk_word_eq w' h0' hu₁ (g := a⁻¹) fun t => by
        rw [h1, eq_mul_inv_iff_mul_eq, ← ha (1, φ t - 1), sub_add_cancel]
      exact ⟨c * b⁻¹, Or.inr (by rw [hb, hc₁]; group)⟩
  obtain ⟨b, hb⟩ := hconj
  have hne : word w w.period ≠ [] := by
    simpa [word] using h0
  exact countP_eq_of_conj (isCyclicallyReduced_word w) (isCyclicallyReduced_word w') hne hb p

/-- **Two closed curves of one isotopy class that run through the triangles without turning back
cross each edge equally often.** -/
theorem card_exits_eq {D D' : Set Sp.carrier} (hD : D ∈ Sp.isotopyClass C)
    (hD' : D' ∈ Sp.isotopyClass C) (w : WoundPath T ε D) (w' : WoundPath T ε' D')
    (h0 : w.period ≠ 0) (h0' : w'.period ≠ 0) (e : T.1.Edge) :
    ((Finset.range w.period).filter fun k : ℕ =>
        T.1.side (T.1.exitSide (w.entry k) (w.turn k)).1
          (T.1.exitSide (w.entry k) (w.turn k)).2 = e).card =
      ((Finset.range w'.period).filter fun k : ℕ =>
        T.1.side (T.1.exitSide (w'.entry k) (w'.turn k)).1
          (T.1.exitSide (w'.entry k) (w'.turn k)).2 = e).card := by
  have hcard : ∀ {ε : Sp.punctures → ℤˣ} {C : Set Sp.carrier} (w : WoundPath T ε C) (n : ℕ),
      ((Finset.range n).filter fun k : ℕ =>
        T.1.side (T.1.exitSide (w.entry k) (w.turn k)).1
          (T.1.exitSide (w.entry k) (w.turn k)).2 = e).card =
        (word w n).countP fun l => decide (l.1 = e) := fun w n => by
    rw [word, List.countP_map, List.countP_eq_length_filter]
    rfl
  rw [hcard, hcard]
  obtain ⟨g, hg, rfl⟩ := hD
  obtain ⟨g', hg', rfl⟩ := hD'
  refine countP_word_eq w' w h0' h0 ⟨g * g'⁻¹, mul_mem hg (inv_mem hg'), ?_⟩ fun x => decide (x = e)
  rw [← image_comp]
  exact image_congr fun x _ => congrArg g (g'.symm_apply_apply x)

end NormalCurves
