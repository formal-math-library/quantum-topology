/-
The winding of a knot with one pair of basepoints, read on the Heegaard surface.
-/
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.PushedArc
import Canon.Lemmas.Topology.BruschlinskySurgery

/-!
# The winding of a knot read on its diagram

A knot with a diagram with one pair of basepoints runs in one handlebody from `w` to `z` and in the
other one back.  On the surface off the lower circles, and on the surface off the upper ones, let a
map of the manifold to the circle have a logarithm.  The change of the first one from `z` to `w` and
that of the second one from `w` to `z` add up to the winding of the map along the knot.

## Main results

* `Manifold3.IsKnotDiagram.exists_arcs`: the two arcs of the knot.
* `Manifold3.IsKnotDiagram.exists_logarithm`: the winding along the knot.
-/

open Set Topology Bruschlinsky
open scoped Real Manifold

namespace Manifold3

section Arcs

variable {M : Type*} [TopologicalSpace M] {H H' C : Set M}

/-- A path off the common part of two closed pieces of the space which starts outside one of them
stays in the other. -/
theorem forall_mem_Icc_of_start (hH : IsClosed H) (hH' : IsClosed H') (hu : H ∪ H' = univ)
    {c : ℝ → M} (hc : Continuous c) {a b ε : ℝ} (hab : a < b) (hε : 0 < ε)
    (hstart : ∀ u ∈ Ioo 0 ε, c (a + u) ∉ H) (hoff : ∀ u ∈ Ioo a b, c u ∉ H ∩ H') :
    ∀ u ∈ Icc a b, c u ∈ H' := by
  have hin : ∀ x, x ∉ H → x ∈ H' := fun x hx => (eq_univ_iff_forall.1 hu x).resolve_left hx
  have hsub : Ioo a b ⊆ c ⁻¹' Hᶜ := by
    refine IsPreconnected.subset_left_of_subset_union (hH.isOpen_compl.preimage hc)
      (hH'.isOpen_compl.preimage hc) (disjoint_left.2 fun u h1 h2 => h2 (hin _ h1))
      (fun u hu' => ?_) ⟨a + min (ε / 2) ((b - a) / 2), ⟨?_, ?_⟩, hstart _ ⟨?_, ?_⟩⟩
      isPreconnected_Ioo
    · by_contra hcon
      simp only [mem_union, mem_preimage, mem_compl_iff, not_or, not_not] at hcon
      exact hoff u hu' hcon
    · linarith [lt_min (half_pos hε) (half_pos (sub_pos.2 hab))]
    · linarith [min_le_right (ε / 2) ((b - a) / 2)]
    · exact lt_min (half_pos hε) (half_pos (sub_pos.2 hab))
    · linarith [min_le_left (ε / 2) ((b - a) / 2)]
  have hcl : closure (Ioo a b) ⊆ c ⁻¹' H' :=
    closure_minimal (fun u hu' => hin _ (hsub hu')) (hH'.preimage hc)
  rwa [closure_Ioo hab.ne] at hcl

/-- Let a disc in `H` off `C` meet `H'` along the upper half of its boundary, and let a map to the
circle have a logarithm on the surface off `C`.  Along a path of the disc with its ends on the
surface every logarithm of the map changes as much as that one does between the ends. -/
theorem sub_eq_sub_of_disc {S : Type*} [TopologicalSpace S] {ι : S → M} (hι : IsEmbedding ι)
    (hr : range ι = H ∩ H') {D : Metric.closedBall (0 : ℂ) 1 → M} (hD : IsEmbedding D)
    (hDH : range D ⊆ H \ C)
    (hDH' : ∀ x : Metric.closedBall (0 : ℂ) 1, D x ∈ H' ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im)
    (f : C(M, Circle)) {A : S → ℝ} (hA : ContinuousOn A {p | ι p ∉ C})
    (hfA : ∀ p, ι p ∉ C → f (ι p) = Circle.exp (A p)) {c : ℝ → M} (hc : Continuous c) {a b : ℝ}
    (hab : a ≤ b) (hcD : ∀ u ∈ Icc a b, c u ∈ range D) {p q : S} (hp : ι p = c a) (hq : ι q = c b)
    {L : ℝ → ℝ} (hL : Continuous L) (hfL : ∀ u, f (c u) = Circle.exp (L u)) :
    L b - L a = A q - A p := by
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  obtain ⟨l, hl⟩ := isNull_of_contractibleSpace (f.comp ⟨D, hD.continuous⟩)
  have hl' : ∀ x, f (D x) = Circle.exp (l x) := hl
  -- the path in the disc
  let ξ : Icc a b → Metric.closedBall (0 : ℂ) 1 := fun u => hD.toHomeomorph.symm ⟨c u, hcD u u.2⟩
  have hξc : Continuous ξ := hD.toHomeomorph.symm.continuous.comp
    ((hc.comp continuous_subtype_val).subtype_mk _)
  have hξ : ∀ u, D (ξ u) = c u := fun u =>
    congrArg Subtype.val (hD.toHomeomorph.apply_symm_apply ⟨c u, hcD u u.2⟩)
  have : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  obtain ⟨k, -, hk⟩ := exists_sub_eq_of_isPreconnected isPreconnected_univ
    (F := fun u : Icc a b => L u) (G := fun u => l (ξ u)) (by fun_prop) (by fun_prop)
    fun u _ => by rw [← hfL, ← hl', hξ]
  -- the arc of the surface
  let e : Icc 0 π → Metric.closedBall (0 : ℂ) 1 := fun θ =>
    ⟨Circle.exp θ, mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩
  have hec : Continuous e := by fun_prop
  have hmem : ∀ θ, D (e θ) ∈ range ι := fun θ => hr ▸ ⟨(hDH (mem_range_self _)).1,
    (hDH' _).2 ⟨Circle.norm_coe _, by
      simpa [e, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using
        Real.sin_nonneg_of_nonneg_of_le_pi θ.2.1 θ.2.2⟩⟩
  let σ : Icc 0 π → S := fun θ => hι.toHomeomorph.symm ⟨D (e θ), hmem θ⟩
  have hσc : Continuous σ := hι.toHomeomorph.symm.continuous.comp
    ((hD.continuous.comp hec).subtype_mk _)
  have hσ : ∀ θ, ι (σ θ) = D (e θ) := fun θ =>
    congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply ⟨D (e θ), hmem θ⟩)
  have hσC : ∀ θ, ι (σ θ) ∉ C := fun θ => hσ θ ▸ (hDH (mem_range_self _)).2
  have : PreconnectedSpace (Icc 0 π) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  obtain ⟨m, -, hm⟩ := exists_sub_eq_of_isPreconnected isPreconnected_univ
    (F := fun θ : Icc 0 π => l (e θ)) (G := fun θ => A (σ θ)) (by fun_prop)
    (hA.comp_continuous hσc hσC).continuousOn fun θ _ => by
      rw [← hl', ← hfA _ (hσC θ), hσ]
  -- the ends
  have hend : ∀ (u : Icc a b) (r : S), ι r = c u → l (ξ u) = A r + m := fun u r hru => by
    obtain ⟨hn, him⟩ := (hDH' (ξ u)).1 (hξ u ▸ hru ▸ (hr ▸ mem_range_self r : ι r ∈ H ∩ H').2)
    have he : e ⟨(ξ u : ℂ).arg, Complex.arg_nonneg_iff.2 him, Complex.arg_le_pi _⟩ = ξ u := by
      refine Subtype.ext ?_
      show ((Circle.exp (ξ u : ℂ).arg : Circle) : ℂ) = ξ u
      rw [Circle.coe_exp]
      simpa [hn] using Complex.norm_mul_exp_arg_mul_I (ξ u : ℂ)
    have h1 := hm ⟨_, Complex.arg_nonneg_iff.2 him, Complex.arg_le_pi _⟩ (mem_univ _)
    have h2 := hσ ⟨_, Complex.arg_nonneg_iff.2 him, Complex.arg_le_pi _⟩
    rw [he] at h1 h2
    rw [hι.injective (h2.trans ((hξ u).trans hru.symm))] at h1
    linarith
  have h1 := hk ⟨a, left_mem_Icc.2 hab⟩ (mem_univ _)
  have h2 := hk ⟨b, right_mem_Icc.2 hab⟩ (mem_univ _)
  rw [hend _ p hp] at h1
  rw [hend _ q hq] at h2
  linarith

end Arcs

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {g : ℕ} {H₁ H₂ : Set M} {α β : Fin (g + 1 - 1) → Circle → M} {w z : Fin 1 → M}
  {K : Knot.Link I M 1}

namespace IsKnotDiagram

/-- **The two arcs.**  A knot with a diagram with one pair of basepoints runs in the upper
handlebody from `w` to `z` and in the lower one back. -/
theorem exists_arcs (h : IsKnotDiagram g 1 H₁ H₂ α β w z K) :
    ∃ s t : ℝ, s < t ∧ t < s + 2 * π ∧ K 0 s = w 0 ∧ K 0 t = z 0 ∧
      (∀ u ∈ Icc s t, K 0 u ∈ H₂) ∧ ∀ u ∈ Icc t (s + 2 * π), K 0 u ∈ H₁ := by
  have hs := h.isPointed.1.isHeegaardSplitting
  obtain ⟨s, t₀, ε, hε, hw, hz, hK⟩ := h.crosses 0
  obtain ⟨t, ht, htz⟩ := (K.periodic 0).exists_mem_Ico (by positivity) t₀ s
  have hper : ∀ u, K 0 (t + u) = K 0 (t₀ + u) := fun u => by
    obtain ⟨-, k, hk⟩ := K.injective htz
    have := (K.periodic 0).int_mul k (t + u)
    rw [← this]
    congr 1
    linarith
  have hne : w 0 ≠ z 0 := fun e => disjoint_left.1 h.disjoint_basepoints ⟨0, rfl⟩ ⟨0, e.symm⟩
  have hst : s < t := ht.1.lt_of_ne fun e => hne (by rw [← hw, ← hz, e, htz])
  have hKt : K 0 t = z 0 := htz.symm.trans hz
  have hend : K 0 (s + 2 * π) = w 0 := (K.periodic 0 s).trans hw
  have hoff : ∀ u, K 0 u ∈ H₁ ∩ H₂ → K 0 u = w 0 ∨ K 0 u = z 0 := fun u hu => by
    have := h.carrier_inter.subset ⟨mem_iUnion.2 ⟨0, mem_range_self u⟩, hu⟩
    simpa [Fin.exists_fin_one, eq_comm] using this
  refine ⟨s, t, hst, ht.2, hw, hKt, ?_, ?_⟩
  · refine forall_mem_Icc_of_start hs.isClosed_fst hs.isClosed_snd hs.union_eq_univ
      (K.contMDiff 0).continuous hst hε (fun u hu => (hK u hu).2.1) fun u hu hmem => ?_
    rcases hoff u hmem with e | e
    · exact apply_ne_of_lt K hu.1 (by linarith [hu.2, ht.2]) (e.trans hw.symm)
    · exact apply_ne_of_lt K hu.2 (by linarith [hu.1, ht.2]) (hKt.trans e.symm)
  · refine forall_mem_Icc_of_start hs.isClosed_snd hs.isClosed_fst
      ((union_comm _ _).trans hs.union_eq_univ) (K.contMDiff 0).continuous ht.2 hε
      (fun u hu => hper u ▸ (hK u hu).2.2.2) fun u hu hmem => ?_
    rcases hoff u hmem.symm with e | e
    · exact apply_ne_of_lt K hu.2 (by linarith [hu.1]) (hend.trans e.symm)
    · exact apply_ne_of_lt K hu.1 (by linarith [hu.2]) (e.trans hKt.symm)

/-- **The winding along the knot.**  Let a map of the manifold to the circle have the logarithms `A`
on the surface off the lower circles and `B` off the upper ones.  Along the knot it has a logarithm
that grows in one turn by the change of `A` from `z` to `w` and that of `B` from `w` to `z`. -/
theorem exists_logarithm (h : IsKnotDiagram g 1 H₁ H₂ α β w z K) {S : Type*} [TopologicalSpace S]
    {ι : S → M} (hι : IsEmbedding ι) (hr : range ι = H₁ ∩ H₂) (f : C(M, Circle)) {A B : S → ℝ}
    (hA : ContinuousOn A {p | ι p ∉ circleSet α})
    (hfA : ∀ p, ι p ∉ circleSet α → f (ι p) = Circle.exp (A p))
    (hB : ContinuousOn B {p | ι p ∉ circleSet β})
    (hfB : ∀ p, ι p ∉ circleSet β → f (ι p) = Circle.exp (B p)) {p q : S} (hp : ι p = w 0)
    (hq : ι q = z 0) :
    ∃ L : C(ℝ, ℝ), (∀ t, f (K 0 t) = Circle.exp (L t)) ∧
      ∀ t, L (t + 2 * π) - L t = A p - A q + (B q - B p) := by
  obtain ⟨s, t, hst, hts, hw, hz, h2, h1⟩ := h.exists_arcs
  have hKc : Continuous (K 0) := (K.contMDiff 0).continuous
  obtain ⟨L, hL⟩ := isNull_of_contractibleSpace (f.comp ⟨K 0, hKc⟩)
  have hL' : ∀ u, f (K 0 u) = Circle.exp (L u) := hL
  have hcar : ∀ u, K 0 u ∈ K.carrier := fun u => mem_iUnion.2 ⟨0, mem_range_self u⟩
  obtain ⟨D₁, hD₁, -, hD₁', -, hD₁K⟩ := h.lower_arcs
  obtain ⟨D₂, hD₂, -, hD₂', -, hD₂K⟩ := h.upper_arcs
  have e2 := sub_eq_sub_of_disc hι (hr.trans (inter_comm _ _)) (hD₂ 0).1 (hD₂ 0).2 (hD₂' 0) f hB
    hfB hKc hst.le (fun u hu => by simpa using hD₂K ⟨hcar u, h2 u hu⟩) (hp.trans hw.symm)
    (hq.trans hz.symm) L.continuous hL'
  have e1 := sub_eq_sub_of_disc hι hr (hD₁ 0).1 (hD₁ 0).2 (hD₁' 0) f hA
    hfA hKc hts.le (fun u hu => by simpa using hD₁K ⟨hcar u, h1 u hu⟩) (hq.trans hz.symm)
    (hp.trans (hw.symm.trans (K.periodic 0 s).symm)) L.continuous hL'
  obtain ⟨k, -, hk⟩ := exists_sub_eq_of_isPreconnected isPreconnected_univ
    (F := fun u : ℝ => L (u + 2 * π)) (G := fun u => L u) (by fun_prop) (by fun_prop)
    fun u _ => by rw [← hL', ← hL', K.periodic 0 u]
  refine ⟨L, hL', fun u => (hk u (mem_univ _)).trans ((hk s (mem_univ _)).symm.trans ?_)⟩
  linarith

end IsKnotDiagram

end Manifold3
