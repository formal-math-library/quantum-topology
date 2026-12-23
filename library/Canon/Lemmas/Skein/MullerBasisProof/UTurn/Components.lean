/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.UTurn.Strands
import Canon.Lemmas.Surface.SmoothIsotopyHomotopy

/-!
# Normalising a closed-up diagram

Disjoint simple closed curves and arcs of a glued space `S`, closed up by strands in the fans to
a curve system of the closure, are moved by U-turn moves within `S` to normal position: each
closed curve within its free homotopy class in `S` and each arc with fixed ends in `S`.  The
moves fail only if an arc is homotopic with fixed ends into a boundary side or a closed curve is
null-homotopic in `S`.

## Main statements

* `Surface.IsCurveSystem.exists_lift_Icc`, `Surface.IsCurveSystem.exists_lift_loop`: a path, or a
  simple loop, in the union of a curve system is a reparametrised part of one curve.
* `Surface.ClosurePattern.IsFanInput.exists_normal_or_trivial`: the normalisation.
-/

universe u t

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S]
  {n : ℕ} {U : Fin n → ℝ → S}

/-- A path in the union of a curve system runs in one of the curves: it is that curve composed
with a continuous function. -/
theorem IsCurveSystem.exists_lift_Icc (hU : IsCurveSystem U) {f : ℝ → S}
    (hf : ContinuousOn f (Icc 0 1)) (h : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ ⋃ i, range (U i)) :
    ∃ (i : Fin n) (θ : ℝ → ℝ), Continuous θ ∧ ∀ x ∈ Icc (0 : ℝ) 1, U i (θ x) = f x := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h 0 ⟨le_rfl, zero_le_one⟩)
  have hsub : f '' Icc 0 1 ⊆ range (U i) :=
    subset_of_isPreconnected_iUnion
      (fun j => ((hU.periodic j).compact_of_continuous one_ne_zero
        (hU.contMDiff j).continuous).isClosed)
      (fun a b z ⟨s, hs⟩ ⟨s', hs'⟩ => (hU.eq_imp a b s s' (hs.trans hs'.symm)).1)
      (isPreconnected_Icc.image f hf) (image_subset_iff.2 h)
      ⟨f 0, mem_image_of_mem f ⟨le_rfl, zero_le_one⟩, hi⟩
  have hp := hU.periodic i
  have hcb : ∀ s : ℝ, hp.lift (s : AddCircle (1 : ℝ)) = U i s := fun s => hp.lift_coe s
  have hcbc : Continuous hp.lift :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.2
      ((hU.contMDiff i).continuous.congr fun s => (hcb s).symm)
  have hcbi : Function.Injective hp.lift := by
    intro x y hxy
    induction x using QuotientAddGroup.induction_on with | _ a => ?_
    induction y using QuotientAddGroup.induction_on with | _ b => ?_
    obtain ⟨-, k, hk⟩ := hU.eq_imp i i a b (by simpa [hcb] using hxy)
    have hk0 : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp⟩
    change (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ))
    rw [hk, AddCircle.coe_add, hk0, add_zero]
  have hemb : IsClosedEmbedding hp.lift := hcbc.isClosedEmbedding hcbi
  have hex : ∀ x : unitInterval, ∃ z, hp.lift z = f x := fun x => by
    obtain ⟨s, hs⟩ := hsub (mem_image_of_mem f x.2)
    exact ⟨(s : AddCircle (1 : ℝ)), (hcb s).trans hs⟩
  choose ψ hψ using hex
  have hψc : Continuous ψ := hemb.isEmbedding.continuous_iff.2
    ((hf.comp_continuous continuous_subtype_val fun x => x.2).congr fun x => (hψ x).symm)
  obtain ⟨s₀, hs₀⟩ := hi
  have cov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe 1
  have h0 : (⟨ψ, hψc⟩ : C(unitInterval, AddCircle (1 : ℝ))) 0 = ((s₀ : ℝ) : AddCircle (1 : ℝ)) :=
    hcbi ((hψ 0).trans (hs₀.symm.trans (hcb s₀).symm))
  set Γ := cov.liftPath ⟨ψ, hψc⟩ s₀ h0
  refine ⟨i, IccExtend zero_le_one Γ, Γ.continuous.Icc_extend', fun x hx => ?_⟩
  rw [IccExtend_of_mem zero_le_one (⇑Γ) hx, ← hcb]
  refine Eq.trans ?_ (hψ ⟨x, hx⟩)
  exact congrArg _ (congrFun (cov.liftPath_lifts ⟨ψ, hψc⟩ s₀ h0) ⟨x, hx⟩)

/-- A simple loop in the union of a curve system runs once round one of the curves, forwards or
backwards. -/
theorem IsCurveSystem.exists_lift_loop (hU : IsCurveSystem U) {f : ℝ → S} (hf : Continuous f)
    (hp : Function.Periodic f 1) (hfi : ∀ t t', f t = f t' → ∃ k : ℤ, t' = t + k)
    (h : ∀ x, f x ∈ ⋃ i, range (U i)) :
    ∃ (i : Fin n) (θ : ℝ → ℝ) (ε : ℝ), Continuous θ ∧ (ε = 1 ∨ ε = -1) ∧
      (∀ x, θ (x + 1) = θ x + ε) ∧ (∀ x, U i (θ x) = f x) ∧ range f = range (U i) := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h 0)
  have hsub : range f ⊆ range (U i) :=
    subset_of_isPreconnected_iUnion
      (fun j => ((hU.periodic j).compact_of_continuous one_ne_zero
        (hU.contMDiff j).continuous).isClosed)
      (fun a b z ⟨s, hs⟩ ⟨s', hs'⟩ => (hU.eq_imp a b s s' (hs.trans hs'.symm)).1)
      (isPreconnected_range hf) (range_subset_iff.2 h) ⟨f 0, mem_range_self 0, hi⟩
  have hUi : ∀ t t', U i t = U i t' → ∃ k : ℤ, t' = t + k := fun t t' ht =>
    (hU.eq_imp i i t t' ht).2
  obtain ⟨θ, ε, hθ, hε, hstep, hθf⟩ := exists_lift_of_range_subset_range hf hp hfi
    (hU.contMDiff i).continuous (hU.periodic i) hUi hsub
  exact ⟨i, θ, ε, hθ, hε, hstep, hθf, range_eq_of_range_subset_range hf hp hfi
    (hU.contMDiff i).continuous (hU.periodic i) hUi hsub⟩

namespace ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} {P : ClosurePattern side₀}
  [Finite F] [hs₀ : Fact (SideLeTwo side₀)] {hsurj : ∀ e, ∃ f k, side₀ f k = e}
  {n m N : ℕ} {c : Fin n → ℝ → IdealRealization side₀} {γ : Fin m → ℝ → IdealRealization side₀}
  {e : Fin m × Bool ≃ P.End} {U : Fin N → ℝ → IdealRealization P.side}
  {Y : P.StrandArc → ℝ → Fin 3 → ℝ}

/-- An arc of the input meets the fans exactly at its two ends. -/
theorem IsFanInput.incl_mem_fanFaces_iff (h : P.IsFanInput hsurj c γ e) (k : Fin m) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : P.incl (γ k x) ∈ P.fanFaces hsurj ↔ x = 0 ∨ x = 1 := by
  rw [P.incl_mem_fanFaces_iff hsurj, h.mem_boundary_iff k x hx]

/-- A closed curve of the input does not meet the fans. -/
theorem IsFanInput.incl_curve_notMem_fanFaces (h : P.IsFanInput hsurj c γ e) (i : Fin n) (x : ℝ) :
    P.incl (c i x) ∉ P.fanFaces hsurj := by
  rw [P.incl_mem_fanFaces_iff hsurj]
  intro hb
  exact (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hb)
    (h.isCurveSystem.isInteriorPoint i x)

/-- **Normalising a closed-up diagram.**  Let closed curves `c` and arcs `γ` of the surface be
closed up by the strands `Y` in the fans to the curve system `U` of the closure, transverse to
the edges at its times in the fans.  Then either `U` is moved within the surface, relative to the
fans, to a normal system whose part in the surface consists of closed curves `c'` freely
homotopic in the surface to `c` and of arcs `γ'` homotopic to `γ` in the surface with fixed ends,
or an arc is homotopic with fixed ends into a boundary side, or a closed curve is null-homotopic
in the surface. -/
theorem IsFanInput.exists_normal_or_trivial (h : P.IsFanInput hsurj c γ e)
    (hY : P.IsFanDrawing Y) (hU : IsCurveSystem U)
    (hrange : ⋃ i, range (U i) =
      P.incl '' ((⋃ i, range (c i)) ∪ ⋃ k, γ k '' Icc 0 1) ∪ P.fanArcSet Y)
    (ht : ∀ i s e, U i s ∈ P.fanFaces hsurj → U i s ∈ (P.triangulation hsurj).edgeSet e →
      Skein.IsTransverseAtB (𝓡∂ 2) ((P.triangulation hsurj).edgeSet e) (U i) s) :
    (∃ (U' : Fin N → ℝ → IdealRealization P.side) (c' : Fin n → ℝ → IdealRealization side₀)
        (γ' : Fin m → ℝ → IdealRealization side₀),
      (P.triangulation hsurj).IsNormalSystem U' ∧
      (∀ i, LoopHomotopicWithin (P.oldFaces hsurj) (P.fanFaces hsurj) (U i) (U' i)) ∧
      (⋃ i, range (U' i)) ∩ P.fanFaces hsurj = (⋃ i, range (U i)) ∩ P.fanFaces hsurj ∧
      (∀ i, LoopHomotopic (c i) (c' i)) ∧
      (∀ k, ContinuousOn (γ' k) (Icc 0 1) ∧ ∃ G : ℝ × ℝ → IdealRealization side₀,
        ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, G (0, x) = γ k x) ∧ (∀ x ∈ Icc (0 : ℝ) 1, G (1, x) = γ' k x) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, G (u, 0) = γ k 0 ∧ G (u, 1) = γ k 1) ∧
      (∀ j, ∃ (i : Fin N) (θ : ℝ → ℝ), Continuous θ ∧ ∀ x, U' i (θ x) = P.incl (c' j x)) ∧
      (∀ k, ∃ (i : Fin N) (θ : ℝ → ℝ), Continuous θ ∧ InjOn θ (Icc 0 1) ∧
        ∀ x ∈ Icc (0 : ℝ) 1, U' i (θ x) = P.incl (γ' k x)) ∧
      (⋃ i, range (U' i)) ∩ P.oldFaces hsurj =
        P.incl '' ((⋃ i, range (c' i)) ∪ ⋃ k, γ' k '' Icc 0 1)) ∨
    (∃ (k : Fin m) (b : BoundarySide side₀) (G : ℝ × ℝ → IdealRealization side₀),
      ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, G (0, x) = γ k x) ∧ (∀ x ∈ Icc (0 : ℝ) 1, G (1, x) ∈ sideSet b) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, G (u, 0) = γ k 0 ∧ G (u, 1) = γ k 1) ∨
    ∃ (j : Fin n) (x : IdealRealization side₀), LoopHomotopic (c j) fun _ => x := by
  have : T2Space (IdealRealization P.side) := (P.triangulation hsurj).t2Space
  have : T2Space (IdealRealization side₀) := IdealRealization.t2Space hs₀.out
  have hincl : Continuous P.incl := (P.isClosedEmbedding_incl hsurj).continuous
  have hγc : ∀ k, ContinuousOn (γ k) (Icc 0 1) := fun k => (h.contMDiffOn k).continuousOn
  set D := (⋃ i, range (c i)) ∪ ⋃ k, γ k '' Icc 0 1 with hD
  have hDc : IsClosed D :=
    ((isCompact_iUnion fun i => (h.isCurveSystem.periodic i).compact_of_continuous one_ne_zero
      (h.isCurveSystem.contMDiff i).continuous).union
      (isCompact_iUnion fun k => isCompact_Icc.image_of_continuousOn (hγc k))).isClosed
  have hK := IsFanDrawing.inter_oldFaces_eq (hsurj := hsurj) hU hrange ht hDc
  -- the curves and the arcs in the system
  have hmemU : ∀ w ∈ D, P.incl w ∈ ⋃ i, range (U i) := fun w hw =>
    hrange ▸ Or.inl (mem_image_of_mem _ hw)
  choose iA θA hθA hUA using fun k => hU.exists_lift_Icc (f := fun x => P.incl (γ k x))
    (hincl.comp_continuousOn (hγc k))
    fun x hx => hmemU _ (Or.inr (mem_iUnion.2 ⟨k, x, hx, rfl⟩))
  choose iC θC εC hθC hεC hstepC hUC hrangeC using fun j => hU.exists_lift_loop
    (f := fun x => P.incl (c j x)) (hincl.comp (h.isCurveSystem.contMDiff j).continuous)
    (fun x => congrArg P.incl (h.isCurveSystem.periodic j x))
    (fun t t' e => (h.isCurveSystem.eq_imp j j t t' (P.incl_injective e)).2)
    fun x => hmemU _ (Or.inl (mem_iUnion.2 ⟨j, x, rfl⟩))
  have hθinj : ∀ k, InjOn (θA k) (Icc 0 1) := fun k x hx x' hx' e => by
    refine (h.eq_imp k k x hx x' hx' (P.incl_injective ?_)).2
    rw [← hUA k x hx, ← hUA k x' hx', e]
  -- a point of a curve in the surface is on an arc or on a closed curve
  have hloc : ∀ i t, U i t ∈ P.oldFaces hsurj →
      (∃ j x, i = iC j ∧ (∃ z : ℤ, t = θC j x + z) ∧ U i t = P.incl (c j x)) ∨
      ∃ k, ∃ x ∈ Icc (0 : ℝ) 1, i = iA k ∧ (∃ z : ℤ, t = θA k x + z) ∧
        U i t = P.incl (γ k x) := by
    intro i t hit
    have hz : U i t ∈ P.incl '' D := hK.subset ⟨mem_iUnion.2 ⟨i, mem_range_self t⟩, hit⟩
    obtain ⟨w, hw, hwe⟩ := hz
    rcases hw with hw | hw
    · obtain ⟨j, x, rfl⟩ := mem_iUnion.1 hw
      obtain ⟨hi, z, hz⟩ := hU.eq_imp (iC j) i (θC j x) t ((hUC j x).trans hwe)
      exact Or.inl ⟨j, x, hi.symm, ⟨z, hz⟩, hwe.symm⟩
    · obtain ⟨k, x, hx, rfl⟩ := mem_iUnion.1 hw
      obtain ⟨hi, z, hz⟩ := hU.eq_imp (iA k) i (θA k x) t ((hUA k x hx).trans hwe)
      exact Or.inr ⟨k, x, hx, hi.symm, ⟨z, hz⟩, hwe.symm⟩
  rcases P.exists_normal_or_returning_arc_of_fan hsurj hU ht
      (hY.hasNoReturnOutside hU hrange) (hY.exists_mem_range_incl hU hrange ht) with
    ⟨U', hn, hH, hfan⟩ | ⟨i, t₁, t₂, b, G, h12, -, ht₁, ht₂, hint, hG, hG0, hG1, hGe⟩ |
    ⟨i, σ, x₀, hσ, hnot, hnull⟩
  · refine Or.inl ?_
    choose H hHc hH0 hH1 hHp hHL hHK hHL' using hH
    have hH' : ∀ i, LoopHomotopicWithin (P.oldFaces hsurj) (P.fanFaces hsurj) (U i) (U' i) :=
      fun i => ⟨H i, hHc i, hH0 i, hH1 i, hHp i, hHL i, hHK i, hHL' i⟩
    have hmem : ∀ (i : Fin N) (q : ℝ × ℝ), U i q.2 ∈ range P.incl → H i q ∈ range P.incl :=
      fun i q hq => by
        rw [← P.oldFaces_eq hsurj] at hq ⊢
        exact hHK i q.1 q.2 hq
    have hA : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, U (iA k) (θA k x) ∈ range P.incl := fun k x hx =>
      (hUA k x hx).symm ▸ mem_range_self _
    have hC : ∀ j x, U (iC j) (θC j x) ∈ range P.incl := fun j x =>
      (hUC j x).symm ▸ mem_range_self _
    -- the homotopies, read in the surface
    have hexA : ∀ k, ∃ G : ℝ × ℝ → IdealRealization side₀,
        ContinuousOn G (univ ×ˢ Icc (0 : ℝ) 1) ∧
          ∀ u, ∀ x ∈ Icc (0 : ℝ) 1, P.incl (G (u, x)) = H (iA k) (u, θA k x) := by
      intro k
      have : Nonempty (IdealRealization side₀) := ⟨γ k 0⟩
      have hinv : ∀ u, ∀ x ∈ Icc (0 : ℝ) 1,
          P.incl (Function.invFun P.incl (H (iA k) (u, θA k x))) = H (iA k) (u, θA k x) :=
        fun u x hx => Function.invFun_eq (hmem _ (u, θA k x) (hA k x hx))
      refine ⟨fun q => Function.invFun P.incl (H (iA k) (q.1, θA k q.2)), ?_, hinv⟩
      refine (P.isClosedEmbedding_incl hsurj).isEmbedding.isInducing.continuousOn_iff.2 ?_
      exact ((hHc (iA k)).comp
        (continuous_fst.prodMk ((hθA k).comp continuous_snd))).continuousOn.congr
          fun q hq => hinv q.1 q.2 hq.2
    choose GA hGA hGAe using hexA
    have hexC : ∀ j, ∃ G : ℝ × ℝ → IdealRealization side₀, Continuous G ∧
          ∀ u x, P.incl (G (u, x)) = H (iC j) (u, θC j x) := by
      intro j
      have : Nonempty (IdealRealization side₀) := ⟨c j 0⟩
      have hinv : ∀ u x,
          P.incl (Function.invFun P.incl (H (iC j) (u, θC j x))) = H (iC j) (u, θC j x) :=
        fun u x => Function.invFun_eq (hmem _ (u, θC j x) (hC j x))
      refine ⟨fun q => Function.invFun P.incl (H (iC j) (q.1, θC j q.2)), ?_, hinv⟩
      exact (P.isClosedEmbedding_incl hsurj).isEmbedding.isInducing.continuous_iff.2
        (((hHc (iC j)).comp (continuous_fst.prodMk ((hθC j).comp continuous_snd))).congr
          fun q => (hinv q.1 q.2).symm)
    choose GC hGC hGCe using hexC
    have hperC : ∀ j u x, GC j (u, x + 1) = GC j (u, x) := fun j u x => by
      apply P.incl_injective
      rw [hGCe, hGCe, hstepC j x]
      rcases hεC j with e | e <;> rw [e]
      · exact hHp _ u _
      · have := hHp (iC j) u (θC j x + -1)
        rw [neg_add_cancel_right] at this
        exact this.symm
    have hγ'A : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, U' (iA k) (θA k x) = P.incl (GA k (1, x)) :=
      fun k x hx => by rw [hGAe k 1 x hx, hH1]
    have hc'C : ∀ j x, U' (iC j) (θC j x) = P.incl (GC j (1, x)) :=
      fun j x => by rw [hGCe j 1 x, hH1]
    have hperU' : ∀ i (t : ℝ) (z : ℤ), U' i (t + z) = U' i t := fun i t z => by
      simpa using (hn.periodic i).int_mul z t
    refine ⟨U', fun j x => GC j (1, x), fun k x => GA k (1, x), hn, hH', hfan, fun j => ?_,
      fun k => ?_, fun j => ⟨iC j, θC j, hθC j, hc'C j⟩,
      fun k => ⟨iA k, θA k, hθA k, hθinj k, hγ'A k⟩, ?_⟩
    · refine ⟨GC j, hGC j, fun x => P.incl_injective ?_, fun x => rfl, hperC j⟩
      rw [hGCe, hH0]
      exact hUC j x
    · refine ⟨(hGA k).comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx => ⟨trivial, hx⟩, GA k, (hGA k).mono fun q hq => ⟨trivial, hq.2⟩,
        fun x hx => P.incl_injective ?_, fun x _ => rfl,
        fun u _ => ⟨P.incl_injective ?_, P.incl_injective ?_⟩⟩
      · rw [hGAe k 0 x hx, hH0]
        exact hUA k x hx
      · rw [hGAe k u 0 ⟨le_rfl, zero_le_one⟩, hHL]
        · exact hUA k 0 ⟨le_rfl, zero_le_one⟩
        · rw [hUA k 0 ⟨le_rfl, zero_le_one⟩]
          exact (h.incl_mem_fanFaces_iff k ⟨le_rfl, zero_le_one⟩).2 (Or.inl rfl)
      · rw [hGAe k u 1 ⟨zero_le_one, le_rfl⟩, hHL]
        · exact hUA k 1 ⟨zero_le_one, le_rfl⟩
        · rw [hUA k 1 ⟨zero_le_one, le_rfl⟩]
          exact (h.incl_mem_fanFaces_iff k ⟨zero_le_one, le_rfl⟩).2 (Or.inr rfl)
    · refine Subset.antisymm ?_ ?_
      · rintro z ⟨hz, hzK⟩
        obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
        have hold : U i t ∈ P.oldFaces hsurj := by
          by_cases hf : U i t ∈ P.fanFaces hsurj
          · rwa [(hH' i).eq_of_mem hf] at hzK
          · exact (P.mem_oldFaces_or_mem_fanFaces hsurj _).resolve_right hf
        rcases hloc i t hold with ⟨j, x, rfl, ⟨z, rfl⟩, -⟩ | ⟨k, x, hx, rfl, ⟨z, rfl⟩, -⟩
        · rw [hperU', hc'C]
          exact mem_image_of_mem _ (Or.inl (mem_iUnion.2 ⟨j, x, rfl⟩))
        · rw [hperU', hγ'A k x hx]
          exact mem_image_of_mem _ (Or.inr (mem_iUnion.2 ⟨k, x, hx, rfl⟩))
      · rintro _ ⟨w, hw, rfl⟩
        refine ⟨?_, by rw [P.oldFaces_eq hsurj]; exact mem_range_self w⟩
        rcases hw with hw | hw
        · obtain ⟨j, x, rfl⟩ := mem_iUnion.1 hw
          exact mem_iUnion.2 ⟨iC j, θC j x, hc'C j x⟩
        · obtain ⟨k, x, hx, rfl⟩ := mem_iUnion.1 hw
          exact mem_iUnion.2 ⟨iA k, θA k x, hγ'A k x hx⟩
  · -- an arc which is homotopic into a boundary side
    refine Or.inr (Or.inl ?_)
    set τ := (t₁ + t₂) / 2 with hτ
    have hτm : τ ∈ Ioo t₁ t₂ := ⟨by linarith, by linarith⟩
    have hτo : U i τ ∈ P.oldFaces hsurj :=
      (P.mem_oldFaces_or_mem_fanFaces hsurj _).resolve_right (hint τ hτm)
    rcases hloc i τ hτo with ⟨j, x, rfl, -, -⟩ | ⟨k, x, hx, rfl, ⟨z, hz⟩, hxe⟩
    · obtain ⟨y, hy⟩ : U (iC j) t₁ ∈ range fun x => P.incl (c j x) := by
        rw [hrangeC j]
        exact mem_range_self t₁
      rw [← hy] at ht₁
      exact absurd ht₁ (h.incl_curve_notMem_fanFaces j y)
    -- the times of the arc
    set θ : ℝ → ℝ := fun x => θA k x + z with hθdef
    have hθc : Continuous θ := (hθA k).add continuous_const
    have hθe : ∀ y ∈ Icc (0 : ℝ) 1, U (iA k) (θ y) = P.incl (γ k y) := fun y hy => by
      rw [← hUA k y hy]
      simpa using (hU.periodic (iA k)).int_mul z (θA k y)
    have hfan : ∀ y ∈ Icc (0 : ℝ) 1,
        (U (iA k) (θ y) ∈ P.fanFaces hsurj ↔ y = 0 ∨ y = 1) := fun y hy => by
      rw [hθe y hy]
      exact h.incl_mem_fanFaces_iff k hy
    have hxI : x ∈ Ioo (0 : ℝ) 1 := by
      have hxn : ¬ (x = 0 ∨ x = 1) := fun e => hint τ hτm (by
        rw [hxe]
        exact (h.incl_mem_fanFaces_iff k hx).2 e)
      push Not at hxn
      exact ⟨hx.1.lt_of_ne' hxn.1, hx.2.lt_of_ne hxn.2⟩
    have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hθinj' : InjOn θ (Icc 0 1) := fun a ha b hb e => hθinj k ha hb (by simpa [θ] using e)
    have hθx : θ x = τ := hz.symm
    have he : ∀ y ∈ Icc (0 : ℝ) 1, θ y ∈ Icc t₁ t₂ := by
      -- a time of the window other than the ends is not an end of the arc
      have hout : ∀ y ∈ Icc (0 : ℝ) 1, y = 0 ∨ y = 1 → θ y ≤ t₁ ∨ t₂ ≤ θ y := fun y hy h01 => by
        by_contra hc'
        push Not at hc'
        exact hint _ ⟨hc'.1, hc'.2⟩ ((hfan y hy).2 h01)
      have hin : ∀ t, (t = t₁ ∨ t = t₂) → ∀ y ∈ Ioo (0 : ℝ) 1, θ y ≠ t := fun t hte y hy e => by
        have hf : U (iA k) (θ y) ∈ P.fanFaces hsurj := by
          rw [e]
          rcases hte with rfl | rfl
          · exact ht₁
          · exact ht₂
        rcases (hfan y (Ioo_subset_Icc_self hy)).1 hf with h' | h'
        · exact hy.1.ne' h'
        · exact hy.2.ne h'
      intro y hy
      rcases hθc.continuousOn.strictMonoOn_of_injOn_Icc' zero_le_one hθinj' with hmono | hanti
      · constructor
        · by_contra hlt
          push Not at hlt
          have h0lt : θ 0 < t₁ := (hmono.monotoneOn h0I hy hy.1).trans_lt hlt
          have hxt : t₁ < θ x := hθx ▸ hτm.1
          obtain ⟨y', hy', hy'e⟩ :=
            intermediate_value_Ioo hxI.1.le hθc.continuousOn ⟨h0lt, hxt⟩
          exact hin t₁ (Or.inl rfl) y' ⟨hy'.1, hy'.2.trans hxI.2⟩ hy'e
        · by_contra hlt
          push Not at hlt
          have h1lt : t₂ < θ 1 := hlt.trans_le (hmono.monotoneOn hy h1I hy.2)
          have hxt : θ x < t₂ := hθx ▸ hτm.2
          obtain ⟨y', hy', hy'e⟩ :=
            intermediate_value_Ioo hxI.2.le hθc.continuousOn ⟨hxt, h1lt⟩
          exact hin t₂ (Or.inr rfl) y' ⟨hxI.1.trans hy'.1, hy'.2⟩ hy'e
      · constructor
        · by_contra hlt
          push Not at hlt
          have h1lt : θ 1 < t₁ := (hanti.antitoneOn hy h1I hy.2).trans_lt hlt
          have hxt : t₁ < θ x := hθx ▸ hτm.1
          obtain ⟨y', hy', hy'e⟩ :=
            intermediate_value_Ioo' hxI.2.le hθc.continuousOn ⟨h1lt, hxt⟩
          exact hin t₁ (Or.inl rfl) y' ⟨hxI.1.trans hy'.1, hy'.2⟩ hy'e
        · by_contra hlt
          push Not at hlt
          have h0lt : t₂ < θ 0 := hlt.trans_le (hanti.antitoneOn h0I hy hy.1)
          have hxt : θ x < t₂ := hθx ▸ hτm.2
          obtain ⟨y', hy', hy'e⟩ :=
            intermediate_value_Ioo' hxI.1.le hθc.continuousOn ⟨hxt, h0lt⟩
          exact hin t₂ (Or.inr rfl) y' ⟨hy'.1, hy'.2.trans hxI.2⟩ hy'e
    have hend : ∀ y ∈ Icc (0 : ℝ) 1, y = 0 ∨ y = 1 → θ y = t₁ ∨ θ y = t₂ := fun y hy h01 => by
      by_contra hc'
      push Not at hc'
      exact hint (θ y) ⟨(he y hy).1.lt_of_ne' hc'.1, (he y hy).2.lt_of_ne hc'.2⟩
        ((hfan y hy).2 h01)
    refine ⟨k, b, fun q => G (q.1, θ q.2),
      hG.comp (continuous_fst.prodMk (hθc.comp continuous_snd)).continuousOn
        fun q hq => ⟨hq.1, he q.2 hq.2⟩,
      fun y hy => P.incl_injective (by rw [hG0 _ (he y hy), hθe y hy]),
      fun y hy => hG1 _ (he y hy), fun u hu => ⟨P.incl_injective ?_, P.incl_injective ?_⟩⟩
    · show P.incl (G (u, θ 0)) = P.incl (γ k 0)
      rw [← hθe 0 h0I]
      rcases hend 0 h0I (Or.inl rfl) with e | e <;> rw [e]
      · exact (hGe u hu).1
      · exact (hGe u hu).2
    · show P.incl (G (u, θ 1)) = P.incl (γ k 1)
      rw [← hθe 1 h1I]
      rcases hend 1 h1I (Or.inr rfl) with e | e <;> rw [e]
      · exact (hGe u hu).1
      · exact (hGe u hu).2
  · -- a null-homotopic closed curve
    refine Or.inr (Or.inr ?_)
    have h0 : U i 0 ∈ P.oldFaces hsurj :=
      (P.mem_oldFaces_or_mem_fanFaces hsurj _).resolve_right (hnot 0)
    rcases hloc i 0 h0 with ⟨j, x, rfl, -, -⟩ | ⟨k, x, hx, rfl, -, -⟩
    · obtain ⟨H, hH, hH0, hH1, hHp⟩ := hnull
      refine ⟨j, x₀, fun q => H (q.1, θC j q.2),
        hH.comp (continuous_fst.prodMk ((hθC j).comp continuous_snd)),
        fun y => P.incl_injective ?_, fun y => hH1 _, fun u y => ?_⟩
      · show P.incl (H (0, θC j y)) = P.incl (c j y)
        rw [hH0, hσ]
        exact hUC j y
      · show H (u, θC j (y + 1)) = H (u, θC j y)
        rw [hstepC j y]
        rcases hεC j with e | e <;> rw [e]
        · exact hHp u _
        · have := hHp u (θC j y + -1)
          rw [neg_add_cancel_right] at this
          exact this.symm
    · refine absurd ?_ (hnot (θA k 0))
      rw [hUA k 0 ⟨le_rfl, zero_le_one⟩]
      exact (h.incl_mem_fanFaces_iff k ⟨le_rfl, zero_le_one⟩).2 (Or.inl rfl)

end ClosurePattern

end Surface
