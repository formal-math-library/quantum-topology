/-
Continuation of a solution across a time, up to gauge.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.SingularTime

/-!
# Continuation across a time, up to gauge

A time independent gauge transformation carries solutions of the flow equation to solutions and
bounded derivatives to bounded derivatives.  So for the continuation it is enough that the
derivatives are bounded on each side in some gauge of that side, and a solution whose limits from
the two sides differ by a gauge transformation continues after it is undone on the right.

## Main results

* `FarTopology.InstantonClosed.exists_smooth_continuation_of_gauges_field`: bounds in a gauge per
  side; `exists_smooth_continuation_of_gauges` for the flow equation of a perturbation.
* `FarTopology.InstantonClosed.exists_smooth_continuation_of_gauge_related_field`: limits related
  by a gauge transformation; `exists_smooth_continuation_of_gauge_related` likewise.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- A gauge transformation is undone by its conjugate. -/
theorem gaugeTransform_star_cancel {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (A : Form M) :
    gaugeTransform e (fun x => star (g x)) (gaugeTransform e g A) = A := by
  rw [← gaugeTransform_mul e hg (star_mem_gaugeGroup hg),
    funext fun y => mul_star_of_mem_gaugeGroup hg y]
  funext a x
  simp [gaugeTransform, OrientedFrame.deriv, Manifold.frameDeriv_fun_const]

/-- The velocities of a transformed path are the conjugates of the velocities. -/
theorem formVelocity_iterate_gaugeTransform_on {S : Set ℝ} (hS : IsOpen S) {A : ℝ → Form M}
    (hA : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => A p.1 i p.2)
      (S ×ˢ univ))
    (hA' : ∀ t ∈ S, IsConnection (A t)) (g : M → ℍ[ℝ]) (k : ℕ) :
    ∀ t ∈ S, formVelocity^[k + 1] (fun s => gaugeTransform e g (A s)) t =
      fun i x => (g x)⁻¹ * formVelocity^[k + 1] A t i x * g x := by
  induction k with
  | zero =>
    intro t ht
    funext i x
    exact ((((hasDerivAt_iterate_on e hS hA hA' 0 ht).2 [] i x).1.const_mul _).mul_const _
      |>.add_const _).deriv
  | succ k ih =>
    intro t ht
    rw [Function.iterate_succ_apply']
    funext i x
    refine Eq.trans (Filter.EventuallyEq.deriv_eq ?_)
      ((((hasDerivAt_iterate_on e hS hA hA' (k + 1) ht).2 [] i x).1.const_mul _).mul_const _).deriv
    filter_upwards [hS.mem_nhds ht] with s hs
    rw [ih s hs]
    rfl

/-- A time independent gauge transformation keeps bounds of the derivatives. -/
theorem exists_jet_bound_gaugeTransform [CompactSpace M] {S : Set ℝ} (hS : IsOpen S)
    {A : ℝ → Form M}
    (hA : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => A p.1 i p.2)
      (S ×ˢ univ))
    (hA' : ∀ t ∈ S, IsConnection (A t)) {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    (hjets : ∀ k w, ∃ C, ∀ t ∈ S, ∀ i x, ‖e.iteratedDeriv w (formVelocity^[k] A t i) x‖ ≤ C)
    (k : ℕ) (w : List (Fin 3)) : ∃ C, ∀ t ∈ S, ∀ i x,
      ‖e.iteratedDeriv w (formVelocity^[k] (fun s => gaugeTransform e g (A s)) t i) x‖ ≤ C := by
  have hinv := inv_eq_star_of_mem_gaugeGroup hg
  have hsg := (star_mem_gaugeGroup hg).1
  obtain ⟨L, hL, hmul⟩ := exists_norm_iteratedDeriv_mul_le e w.length _ g hsg hg.1
  choose C hC using hjets k
  set R := ∑ v ∈ (List.finite_length_le (Fin 3) w.length).toFinset, |C v|
  have hR : 0 ≤ R := Finset.sum_nonneg fun v _ => abs_nonneg _
  have hdg : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => star (g x) * e.deriv i g x := fun i =>
    contMDiff_mul_quaternion hsg (e.contMDiff_deriv i hg.1)
  choose D hD using fun i => isCompact_univ.exists_bound_of_continuousOn
    (e.contMDiff_iteratedDeriv w (hdg i)).continuous.continuousOn
  have hmain : ∀ t ∈ S, ∀ i x,
      ‖e.iteratedDeriv w (fun y => star (g y) * formVelocity^[k] A t i y * g y) x‖ ≤ L * R :=
    fun t ht i x => hmul _ R ((hasDerivAt_iterate_on e hS hA hA' k ht).1 i).1 hR
      (fun v hv y => (hC v t ht i y).trans ((le_abs_self _).trans (Finset.single_le_sum
        (f := fun v => |C v|) (fun v _ => abs_nonneg _)
        ((List.finite_length_le (Fin 3) w.length).mem_toFinset.2 hv)))) w le_rfl x
  refine ⟨L * R + ∑ i, |D i|, fun t ht i x => ?_⟩
  have hDi : |D i| ≤ ∑ i, |D i| :=
    Finset.single_le_sum (f := fun i => |D i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  rcases k with _ | k
  · have he : gaugeTransform e g (A t) i =
        fun y => star (g y) * A t i y * g y + star (g y) * e.deriv i g y := funext fun y => by
      simp [gaugeTransform, hinv]
    show ‖e.iteratedDeriv w (gaugeTransform e g (A t) i) x‖ ≤ _
    rw [he, iteratedDeriv_add e w
      (contMDiff_mul_quaternion (contMDiff_mul_quaternion hsg (hA' t ht i).1) hg.1) (hdg i)]
    exact (norm_add_le _ _).trans (add_le_add (hmain t ht i x)
      (((hD i x trivial).trans (le_abs_self _)).trans hDi))
  · rw [formVelocity_iterate_gaugeTransform_on e hS hA hA' g k t ht]
    simp only [hinv]
    exact (hmain t ht i x).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _))

/-- A time independent gauge transformation keeps smoothness in time and point. -/
theorem contMDiffOn_gaugeTransform {S : Set ℝ} {A : ℝ → Form M}
    (hA : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => A p.1 i p.2)
      (S ×ˢ univ))
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (i : Fin 3) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : ℝ × M => gaugeTransform e g (A p.1) i p.2) (S ×ˢ univ) := by
  have hinv := inv_eq_star_of_mem_gaugeGroup hg
  have hc : ∀ {f : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => f p.2) (S ×ˢ univ) :=
    fun hf => (hf.comp contMDiff_snd).contMDiffOn
  have hsg := (star_mem_gaugeGroup hg).1
  refine ((contDiff_mul.contMDiff.comp_contMDiffOn ((contDiff_mul.contMDiff.comp_contMDiffOn
    ((hc hsg).prodMk_space (hA i))).prodMk_space (hc hg.1))).add
      (hc (contMDiff_mul_quaternion hsg (e.contMDiff_deriv i hg.1)))).congr fun p _ => ?_
  simp [gaugeTransform, hinv]

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {e} {P : PerturbationFamily e}
  {π : P.Element} {X : ℝ → Form M → Form M}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- A time independent gauge transformation carries solutions to solutions. -/
theorem formVelocity_gaugeTransform_eq_field (hX : IsFlowField e X) {S : Set ℝ} (hS : IsOpen S)
    {A : ℝ → Form M}
    (hA : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => A p.1 i p.2)
      (S ×ˢ univ))
    (hA' : ∀ t ∈ S, IsConnection (A t))
    (hflow : ∀ t ∈ S, formVelocity A t = X t (A t)) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) {t : ℝ} (ht : t ∈ S) :
    formVelocity (fun s => gaugeTransform e g (A s)) t = X t (gaugeTransform e g (A t)) := by
  refine (formVelocity_iterate_gaugeTransform_on e hS hA hA' g 0 t ht).trans
    (funext fun i => funext fun x => ?_)
  show (g x)⁻¹ * formVelocity A t i x * g x = _
  rw [hflow t ht, hX.covariant t _ g (hA' t ht) hg, inv_eq_star_of_mem_gaugeGroup hg]

/-- A time independent gauge transformation carries flow lines to flow lines. -/
theorem formVelocity_gaugeTransform_eq_vectorField {S : Set ℝ} (hS : IsOpen S) {A : ℝ → Form M}
    (hA : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => A p.1 i p.2)
      (S ×ˢ univ))
    (hA' : ∀ t ∈ S, IsConnection (A t))
    (hflow : ∀ t ∈ S, formVelocity A t = vectorField P π (A t)) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) {t : ℝ} (ht : t ∈ S) :
    formVelocity (fun s => gaugeTransform e g (A s)) t =
      vectorField P π (gaugeTransform e g (A t)) :=
  formVelocity_gaugeTransform_eq_field (isFlowField_vectorField P π) hS hA hA' hflow hg ht

variable [T2Space M] [ConnectedSpace M]

/-- **Continuation with bounds in a gauge on each side.**  A solution on a punctured interval
with one limit `β` at the time, whose derivatives are bounded on each side in some time independent
gauge of that side, continues smoothly. -/
theorem exists_smooth_continuation_of_gauges_field (hX : IsFlowField e X) {A : ℝ → Form M} {a t₀ b : ℝ} (ha : a < t₀)
    (hb : t₀ < b) {β : Form M}
    (hA : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => A p.1 i p.2)
      ((Ioo a b \ {t₀}) ×ˢ univ))
    (hA' : ∀ t ∈ Ioo a b \ {t₀}, IsConnection (A t))
    (hflow : ∀ t ∈ Ioo a b \ {t₀}, formVelocity A t = X t (A t))
    {g h : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (hh : h ∈ gaugeGroup M)
    (hleft : ∀ k w, ∃ C, ∀ t ∈ Ioo a t₀, ∀ i x,
      ‖e.iteratedDeriv w (formVelocity^[k] (fun s => gaugeTransform e g (A s)) t i) x‖ ≤ C)
    (hright : ∀ k w, ∃ C, ∀ t ∈ Ioo t₀ b, ∀ i x,
      ‖e.iteratedDeriv w (formVelocity^[k] (fun s => gaugeTransform e h (A s)) t i) x‖ ≤ C)
    (hlim : ∀ i x, Tendsto (fun t => A t i x) (𝓝[≠] t₀) (𝓝 (β i x))) :
    IsConnection β ∧
      (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun p : ℝ × M => Function.update A t₀ β p.1 i p.2) (Ioo a b ×ˢ univ)) ∧
      ∀ t ∈ Ioo a b, formVelocity (Function.update A t₀ β) t =
        X t (Function.update A t₀ β t) := by
  refine exists_smooth_continuation_field hX ha hb hA hA' hflow (fun k w => ?_) hlim
  have hback : ∀ {S : Set ℝ}, IsOpen S → S ⊆ Ioo a b \ {t₀} → ∀ {u : M → ℍ[ℝ]},
      u ∈ gaugeGroup M → (∀ k w, ∃ C, ∀ t ∈ S, ∀ i x,
        ‖e.iteratedDeriv w (formVelocity^[k] (fun s => gaugeTransform e u (A s)) t i) x‖ ≤ C) →
      ∃ C, ∀ t ∈ S, ∀ i x, ‖e.iteratedDeriv w (formVelocity^[k] A t i) x‖ ≤ C := by
    intro S hS hSU u hu hb'
    obtain ⟨C, hC⟩ := exists_jet_bound_gaugeTransform e hS
      (A := fun s => gaugeTransform e u (A s))
      (contMDiffOn_gaugeTransform e (fun i => (hA i).mono (prod_mono_left hSU)) hu)
      (fun t ht => isConnection_gaugeTransform e hu (hA' t (hSU ht))) (star_mem_gaugeGroup hu)
      hb' k w
    refine ⟨C, fun t ht i x => ?_⟩
    simpa only [gaugeTransform_star_cancel e hu] using hC t ht i x
  obtain ⟨C, hC⟩ := hback isOpen_Ioo
    (fun t ht => ⟨⟨ht.1, ht.2.trans hb⟩, ht.2.ne⟩) hg hleft
  obtain ⟨C', hC'⟩ := hback isOpen_Ioo
    (fun t ht => ⟨⟨ha.trans ht.1, ht.2⟩, ht.1.ne'⟩) hh hright
  refine ⟨max C C', fun t ht i x => ?_⟩
  rcases lt_or_gt_of_ne ht.2 with h' | h'
  · exact (hC t ⟨ht.1.1, h'⟩ i x).trans (le_max_left _ _)
  · exact (hC' t ⟨h', ht.1.2⟩ i x).trans (le_max_right _ _)

/-- **Continuation with bounds in a gauge on each side**, for the flow equation of a
perturbation. -/
theorem exists_smooth_continuation_of_gauges {A : ℝ → Form M} {a t₀ b : ℝ} (ha : a < t₀)
    (hb : t₀ < b) {β : Form M}
    (hA : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => A p.1 i p.2)
      ((Ioo a b \ {t₀}) ×ˢ univ))
    (hA' : ∀ t ∈ Ioo a b \ {t₀}, IsConnection (A t))
    (hflow : ∀ t ∈ Ioo a b \ {t₀}, formVelocity A t = vectorField P π (A t))
    {g h : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (hh : h ∈ gaugeGroup M)
    (hleft : ∀ k w, ∃ C, ∀ t ∈ Ioo a t₀, ∀ i x,
      ‖e.iteratedDeriv w (formVelocity^[k] (fun s => gaugeTransform e g (A s)) t i) x‖ ≤ C)
    (hright : ∀ k w, ∃ C, ∀ t ∈ Ioo t₀ b, ∀ i x,
      ‖e.iteratedDeriv w (formVelocity^[k] (fun s => gaugeTransform e h (A s)) t i) x‖ ≤ C)
    (hlim : ∀ i x, Tendsto (fun t => A t i x) (𝓝[≠] t₀) (𝓝 (β i x))) :
    IsConnection β ∧
      (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun p : ℝ × M => Function.update A t₀ β p.1 i p.2) (Ioo a b ×ˢ univ)) ∧
      ∀ t ∈ Ioo a b, formVelocity (Function.update A t₀ β) t =
        vectorField P π (Function.update A t₀ β t) :=
  exists_smooth_continuation_of_gauges_field (isFlowField_vectorField P π) ha hb hA hA' hflow hg hh hleft hright hlim

/-- **Continuation when the limits differ by a gauge transformation**: undoing it on the right
gives a smooth solution. -/
theorem exists_smooth_continuation_of_gauge_related_field (hX : IsFlowField e X) {A : ℝ → Form M} {a t₀ b : ℝ} (ha : a < t₀)
    (hb : t₀ < b) {β : Form M}
    (hA : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => A p.1 i p.2)
      ((Ioo a b \ {t₀}) ×ˢ univ))
    (hA' : ∀ t ∈ Ioo a b \ {t₀}, IsConnection (A t))
    (hflow : ∀ t ∈ Ioo a b \ {t₀}, formVelocity A t = X t (A t))
    (hjets : ∀ k w, ∃ C, ∀ t ∈ Ioo a b \ {t₀}, ∀ i x,
      ‖e.iteratedDeriv w (formVelocity^[k] A t i) x‖ ≤ C)
    {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup M)
    (hleft : ∀ i x, Tendsto (fun t => A t i x) (𝓝[<] t₀) (𝓝 (β i x)))
    (hright : ∀ i x, Tendsto (fun t => A t i x) (𝓝[>] t₀) (𝓝 (gaugeTransform e u β i x))) :
    ∃ B : ℝ → Form M, B t₀ = β ∧ IsConnection β ∧ (∀ t < t₀, B t = A t) ∧
      (∀ t, t₀ < t → gaugeTransform e u (B t) = A t) ∧
      (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => B p.1 i p.2)
        (Ioo a b ×ˢ univ)) ∧
      ∀ t ∈ Ioo a b, formVelocity B t = X t (B t) := by
  set v : M → ℍ[ℝ] := fun x => star (u x)
  have hv : v ∈ gaugeGroup M := star_mem_gaugeGroup hu
  set B₀ : ℝ → Form M := fun t => if t < t₀ then A t else gaugeTransform e v (A t)
  have hU : IsOpen (Ioo a b \ {t₀}) := isOpen_Ioo.sdiff isClosed_singleton
  have hBl : ∀ t < t₀, B₀ t = A t := fun t ht => if_pos ht
  have hBr : ∀ t, t₀ < t → B₀ t = gaugeTransform e v (A t) := fun t ht => if_neg ht.le.not_gt
  have hevl : ∀ t < t₀, ∀ᶠ s in 𝓝 t, A s = B₀ s := fun t ht =>
    (eventually_lt_nhds ht).mono fun s hs => (hBl s hs).symm
  have hevr : ∀ t, t₀ < t → ∀ᶠ s in 𝓝 t, gaugeTransform e v (A s) = B₀ s := fun t ht =>
    (eventually_gt_nhds ht).mono fun s hs => (hBr s hs).symm
  have hB : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => B₀ p.1 i p.2)
      ((Ioo a b \ {t₀}) ×ˢ univ) := fun i p hp => by
    rcases lt_or_gt_of_ne hp.1.2 with h | h
    · refine (hA i p hp).congr_of_eventuallyEq ?_ (by rw [hBl _ h])
      filter_upwards [nhdsWithin_le_nhds ((continuousAt_fst (p := p)).eventually
        (eventually_lt_nhds h))] with q hq
      rw [hBl _ hq]
    · refine (contMDiffOn_gaugeTransform e hA hv i p hp).congr_of_eventuallyEq ?_ (by rw [hBr _ h])
      filter_upwards [nhdsWithin_le_nhds ((continuousAt_fst (p := p)).eventually
        (eventually_gt_nhds h))] with q hq
      rw [hBr _ hq]
  have hlim : ∀ i x, Tendsto (fun t => B₀ t i x) (𝓝[≠] t₀) (𝓝 (β i x)) := fun i x => by
    rw [← nhdsLT_sup_nhdsGT, tendsto_sup]
    refine ⟨(hleft i x).congr'
      (eventually_nhdsWithin_of_forall fun t ht => by simp only [hBl t ht]), ?_⟩
    have h : Tendsto (fun t => gaugeTransform e v (A t) i x) (𝓝[>] t₀)
        (𝓝 (gaugeTransform e v (gaugeTransform e u β) i x)) :=
      (((hright i x).const_mul _).mul_const _).add_const _
    rw [gaugeTransform_star_cancel e hu] at h
    exact h.congr' (eventually_nhdsWithin_of_forall fun t ht => by simp only [hBr t ht])
  obtain ⟨hβ, hsm, hfl⟩ := exists_smooth_continuation_field hX ha hb hB
    (fun t ht => by
      rcases lt_or_gt_of_ne ht.2 with h | h
      · rw [hBl t h]; exact hA' t ht
      · rw [hBr t h]; exact isConnection_gaugeTransform e hv (hA' t ht))
    (fun t ht => by
      rcases lt_or_gt_of_ne ht.2 with h | h
      · rw [hBl t h]
        exact ((eventually_formVelocity_iterate_eq (hevl t h) 1).self_of_nhds).symm.trans
          (hflow t ht)
      · rw [hBr t h]
        exact ((eventually_formVelocity_iterate_eq (hevr t h) 1).self_of_nhds).symm.trans
          (formVelocity_gaugeTransform_eq_field hX hU hA hA' hflow hv ht))
    (fun k w => by
      obtain ⟨C, hC⟩ := hjets k w
      obtain ⟨C', hC'⟩ := exists_jet_bound_gaugeTransform e hU hA hA' hv hjets k w
      refine ⟨max C C', fun t ht i x => ?_⟩
      rcases lt_or_gt_of_ne ht.2 with h | h
      · rw [← (eventually_formVelocity_iterate_eq (hevl t h) k).self_of_nhds]
        exact (hC t ht i x).trans (le_max_left _ _)
      · rw [← (eventually_formVelocity_iterate_eq (hevr t h) k).self_of_nhds]
        exact (hC' t ht i x).trans (le_max_right _ _)) hlim
  refine ⟨Function.update B₀ t₀ β, Function.update_self t₀ β B₀, hβ, fun t ht => ?_,
    fun t ht => ?_, hsm, hfl⟩
  · rw [Function.update_of_ne ht.ne, hBl t ht]
  · rw [Function.update_of_ne ht.ne', hBr t ht]
    have h := gaugeTransform_star_cancel e hv (A t)
    simpa [v] using h

/-- **Continuation when the limits differ by a gauge transformation**, for the flow equation
of a perturbation. -/
theorem exists_smooth_continuation_of_gauge_related {A : ℝ → Form M} {a t₀ b : ℝ} (ha : a < t₀)
    (hb : t₀ < b) {β : Form M}
    (hA : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => A p.1 i p.2)
      ((Ioo a b \ {t₀}) ×ˢ univ))
    (hA' : ∀ t ∈ Ioo a b \ {t₀}, IsConnection (A t))
    (hflow : ∀ t ∈ Ioo a b \ {t₀}, formVelocity A t = vectorField P π (A t))
    (hjets : ∀ k w, ∃ C, ∀ t ∈ Ioo a b \ {t₀}, ∀ i x,
      ‖e.iteratedDeriv w (formVelocity^[k] A t i) x‖ ≤ C)
    {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup M)
    (hleft : ∀ i x, Tendsto (fun t => A t i x) (𝓝[<] t₀) (𝓝 (β i x)))
    (hright : ∀ i x, Tendsto (fun t => A t i x) (𝓝[>] t₀) (𝓝 (gaugeTransform e u β i x))) :
    ∃ B : ℝ → Form M, B t₀ = β ∧ IsConnection β ∧ (∀ t < t₀, B t = A t) ∧
      (∀ t, t₀ < t → gaugeTransform e u (B t) = A t) ∧
      (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => B p.1 i p.2)
        (Ioo a b ×ˢ univ)) ∧
      ∀ t ∈ Ioo a b, formVelocity B t = vectorField P π (B t) :=
  exists_smooth_continuation_of_gauge_related_field (isFlowField_vectorField P π) ha hb hA hA' hflow hjets hu hleft hright

end FarTopology.InstantonClosed
