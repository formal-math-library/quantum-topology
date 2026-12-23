import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.LocalParameter
import Canon.Other.Proofs.Manifold.RibbonGraphCover

/-!
# Deformations of framings carried to a graph with the same strands outside a set

When a graph covers outside a closed set what another covers there, and has there no coupons but
those of the other, a deformation of the framings of the other that rests near the set gives one
of the first, which rests in the set and agrees with the given one outside.

## Main results

* `Canon.EmbeddedRibbonGraph.exists_deformation_of_strandsAlong_eq`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {X T : EmbeddedRibbonGraph κ Coupon I M}

omit [FiniteDimensional ℝ E] in
/-- A point of a strand that is covered like one of another graph has the same framing and
colour, and a positive multiple of its velocity. -/
theorem exists_of_mem_strandsAlong {U : Set M} {e : T.Strand} {t : ℝ} (ht : t ∈ T.domain e)
    (hU : T.curve e t ∈ U) (h : T.strandsAlong I id U ⊆ X.strandsAlong I id U) :
    ∃ e', ∃ t' ∈ X.domain e', X.curve e' t' = T.curve e t ∧ X.band e' t' = T.band e t ∧
      ∃ a : ℝ, 0 < a ∧ (T.velocity e t : E) = a • (X.velocity e' t' : E) := by
  have hid : ∀ (x : M) (w : E), (differential I I id x w : E) = w := fun x w ↦ by
    rw [differential, mfderiv_id]
    rfl
  obtain ⟨e', t', ht', -, hq⟩ := h ⟨e, t, ht, hU, rfl⟩
  simp only [hid, id_eq, Prod.mk.injEq] at hq
  obtain ⟨-, hband, hray⟩ := hq
  have hp : T.curve e t = X.curve e' t' :=
    (congrArg (fun q : TangentBundle I M ↦ q.proj) hband :)
  refine ⟨e', t', ht', hp.symm, (Bundle.TotalSpace.ext hp (heq_of_eq
    (((hid (T.curve e t) _).symm.trans (congrArg (fun q : TangentBundle I M ↦ (q.2 : E)) hband)).trans
      (hid (X.curve e' t') _)))).symm, ?_⟩
  obtain ⟨a, ha, hav⟩ := hray.subset ⟨1, mem_Ioi.2 one_pos, rfl⟩
  exact ⟨a, ha, ((one_smul ℝ _).symm.trans hav.symm)⟩

omit [FiniteDimensional ℝ E] in
/-- A periodic deformation takes one value at the parameters of one point. -/
theorem deformation_eq_of_curve_eq (Ψ : X.Strand → ℝ × ℝ → TangentBundle I M)
    (hper : ∀ i u t, Ψ (Sum.inl i) (u, t + 1) = Ψ (Sum.inl i) (u, t)) {e e' : X.Strand}
    {t t' : ℝ} (ht : t ∈ X.domain e) (ht' : t' ∈ X.domain e')
    (h : X.curve e t = X.curve e' t') (u : ℝ) : Ψ e (u, t) = Ψ e' (u, t') := by
  obtain ⟨rfl, k, rfl, hk, -⟩ := X.exists_shift_of_curve_eq ht ht' h
  rcases e with i | i
  · have hp : Periodic (fun s ↦ Ψ (Sum.inl i) (u, s)) 1 := fun s ↦ hper i u s
    simpa using ((hp.int_mul k) t).symm
  · simp [hk i rfl]

omit [FiniteDimensional ℝ E] in
/-- A deformation of the framings of a graph that rests near a closed set gives one of a graph
that covers the same outside the set. -/
theorem exists_deformation_of_strandsAlong_eq [T2Space M] (hT : T.numEnds = 0) {B V : Set M}
    (hB : IsClosed B) (hV : IsOpen V) (hBV : B ⊆ V)
    (hout : T.strandsAlong I id Bᶜ = X.strandsAlong I id Bᶜ)
    (hcp : ∀ c, T.coupon c '' Icc 0 1 ⊆ B ∨
      ∃ c', ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.coupon c p = X.coupon c' p)
    (Ψ : X.Strand → ℝ × ℝ → TangentBundle I M)
    (hs : ∀ e, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Ψ e) (Icc 0 1 ×ˢ X.domain e))
    (hi : ∀ e, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ X.domain e, (Ψ e (u, t)).proj = X.curve e t ∧
      LinearIndependent ℝ ![(X.velocity e t : E), ((Ψ e (u, t)).2 : E)])
    (h0 : ∀ e, ∀ t ∈ X.domain e, Ψ e (0, t) = X.band e t)
    (hper : ∀ i u t, Ψ (Sum.inl i) (u, t + 1) = Ψ (Sum.inl i) (u, t))
    (hend : ∀ i (b : Fin 2), ∀ u ∈ Icc (0 : ℝ) 1, ∃ a : ℝ, 0 < a ∧
      ((Ψ (Sum.inr i) (u, ((b : ℕ) : ℝ))).2 : E) = a • ((X.edge i ((b : ℕ) : ℝ)).2 : E))
    (hrest : ∀ e, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ X.domain e, X.curve e t ∈ V →
      Ψ e (u, t) = X.band e t) :
    ∃ Φ : T.Strand → ℝ × ℝ → TangentBundle I M,
      (∀ e, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ e) (Icc 0 1 ×ˢ T.domain e)) ∧
      (∀ e, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ T.domain e, (Φ e (u, t)).proj = T.curve e t ∧
        LinearIndependent ℝ ![(T.velocity e t : E), ((Φ e (u, t)).2 : E)]) ∧
      (∀ e, ∀ t ∈ T.domain e, Φ e (0, t) = T.band e t) ∧
      (∀ i u t, Φ (Sum.inl i) (u, t + 1) = Φ (Sum.inl i) (u, t)) ∧
      (∀ i (b : Fin 2), ∀ u ∈ Icc (0 : ℝ) 1, ∃ a : ℝ, 0 < a ∧
        ((Φ (Sum.inr i) (u, ((b : ℕ) : ℝ))).2 : E) = a • ((T.edge i ((b : ℕ) : ℝ)).2 : E)) ∧
      (∀ e, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ T.domain e, T.curve e t ∈ B →
        Φ e (u, t) = T.band e t) ∧
      ∀ e, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ T.domain e, T.curve e t ∉ B →
        ∀ e', ∀ t' ∈ X.domain e', X.curve e' t' = T.curve e t → Φ e (u, t) = Ψ e' (u, t') := by
  classical
  set Φ : T.Strand → ℝ × ℝ → TangentBundle I M := fun e p ↦
    if h : T.curve e p.2 ∉ B ∧ ∃ z : X.Strand × ℝ, z.2 ∈ X.domain z.1 ∧
        X.curve z.1 z.2 = T.curve e p.2 then
      Ψ h.2.choose.1 (p.1, h.2.choose.2) else T.band e p.2
  have hin : ∀ e u t, T.curve e t ∈ B → Φ e (u, t) = T.band e t :=
    fun e u t h ↦ dif_neg fun h' ↦ h'.1 h
  have hout' : ∀ e u t, T.curve e t ∉ B → ∀ e', ∀ t' ∈ X.domain e',
      X.curve e' t' = T.curve e t → Φ e (u, t) = Ψ e' (u, t') := by
    intro e u t hB' e' t' ht' he
    have hex : ∃ z : X.Strand × ℝ, z.2 ∈ X.domain z.1 ∧ X.curve z.1 z.2 = T.curve e t :=
      ⟨(e', t'), ht', he⟩
    refine (dif_pos ⟨hB', hex⟩).trans ?_
    exact X.deformation_eq_of_curve_eq Ψ hper hex.choose_spec.1 ht'
      (hex.choose_spec.2.trans he.symm) u
  have hpt : ∀ e, ∀ t ∈ T.domain e, T.curve e t ∉ B → ∃ e', ∃ t' ∈ X.domain e',
      X.curve e' t' = T.curve e t ∧ X.band e' t' = T.band e t ∧
        ∃ a : ℝ, 0 < a ∧ (T.velocity e t : E) = a • (X.velocity e' t' : E) :=
    fun e t ht h ↦ exists_of_mem_strandsAlong ht h hout.subset
  have hband : ∀ e, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ T.domain e, T.curve e t ∈ V →
      Φ e (u, t) = T.band e t := by
    intro e u hu t ht hv
    by_cases hB' : T.curve e t ∈ B
    · exact hin e u t hB'
    · obtain ⟨e', t', ht', hc, hb, -⟩ := hpt e t ht hB'
      rw [hout' e u t hB' e' t' ht' hc, hrest e' u hu t' ht' (hc ▸ hv), hb]
  refine ⟨Φ, fun e p hp ↦ ?_, fun e u hu t ht ↦ ?_, fun e t ht ↦ ?_, fun i u t ↦ ?_,
    fun i b u hu ↦ ?_, fun e u _ t _ h ↦ hin e u t h,
    fun e u _ t _ h e' t' ht' hc ↦ hout' e u t h e' t' ht' hc⟩
  · obtain ⟨u₀, t₀⟩ := p
    obtain ⟨hu₀, ht₀⟩ : u₀ ∈ Icc (0 : ℝ) 1 ∧ t₀ ∈ T.domain e := hp
    have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) :=
      contMDiff_iff_contDiff.2 contDiff_snd
    have hcw : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ ↦ T.curve e q.2)
        (Icc 0 1 ×ˢ T.domain e) (u₀, t₀) :=
      ((T.contMDiffOn_curve e).comp hsnd.contMDiffOn fun q hq ↦ hq.2) _ ⟨hu₀, ht₀⟩
    by_cases hv : T.curve e t₀ ∈ V
    · refine (((T.contMDiffOn_band e).comp (s := Icc (0 : ℝ) 1 ×ˢ T.domain e) hsnd.contMDiffOn
        fun q hq ↦ hq.2) (u₀, t₀) ⟨hu₀, ht₀⟩).congr_of_eventuallyEq ?_ (hband e u₀ hu₀ t₀ ht₀ hv)
      filter_upwards [hcw.continuousWithinAt.preimage_mem_nhdsWithin (hV.mem_nhds hv),
        self_mem_nhdsWithin] with q hq hq' using hband e q.1 hq'.1 q.2 hq'.2 hq
    · have hB' : T.curve e t₀ ∉ B := fun h ↦ hv (hBV h)
      obtain ⟨e', t', ht', hc, -, -⟩ := hpt e t₀ ht₀ hB'
      obtain ⟨L, N, hN, hmem, hL, hLev, hcl⟩ := X.exists_localParameter e' ht'
      rw [hc] at hmem
      have hnear : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ T.domain e, T.curve e q.2 ∈ N ∩ Bᶜ →
          L (T.curve e q.2) ∈ X.domain e' ∧
            Φ e q = Ψ e' (q.1, L (T.curve e q.2)) := by
        intro q hq hqN
        obtain ⟨e'', t'', ht'', hc'', -, -⟩ := hpt e q.2 hq.2 hqN.2
        obtain ⟨rfl, hd, hb⟩ := hcl e'' t'' ht'' (hc''.symm ▸ hqN.1)
        rw [hc''] at hd hb
        exact ⟨hd, hout' e q.1 q.2 hqN.2 _ _ hd
          ((congrArg (fun z : TangentBundle I M ↦ z.proj) hb).trans hc'')⟩
      have hev : ∀ᶠ q in 𝓝[Icc 0 1 ×ˢ T.domain e] (u₀, t₀),
          q ∈ Icc (0 : ℝ) 1 ×ˢ T.domain e ∧ T.curve e q.2 ∈ N ∩ Bᶜ :=
        Filter.Eventually.and self_mem_nhdsWithin
          (hcw.continuousWithinAt.preimage_mem_nhdsWithin
            ((hN.inter hB.isOpen_compl).mem_nhds ⟨hmem, hB'⟩))
      obtain ⟨hd₀, he₀⟩ := hnear (u₀, t₀) ⟨hu₀, ht₀⟩ ⟨hmem, hB'⟩
      have hS : {q | q ∈ Icc (0 : ℝ) 1 ×ˢ T.domain e ∧ T.curve e q.2 ∈ N ∩ Bᶜ} ∈
          𝓝[Icc 0 1 ×ˢ T.domain e] (u₀, t₀) := hev
      refine ContMDiffWithinAt.mono_of_mem_nhdsWithin ?_ hS
      refine ((hs e' _ ⟨hu₀, hd₀⟩).comp (u₀, t₀) ?_ fun q hq ↦
        ⟨hq.1.1, (hnear q hq.1 hq.2).1⟩).congr (fun q hq ↦ (hnear q hq.1 hq.2).2) he₀
      have hfst : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.fst : ℝ × ℝ → ℝ) :=
        contMDiff_iff_contDiff.2 contDiff_fst
      refine (hfst _).contMDiffWithinAt.prodMk_space ?_
      exact ((hL.contMDiffAt (hN.mem_nhds hmem)).comp_contMDiffWithinAt (u₀, t₀) hcw).mono
        fun q hq ↦ hq.1
  · by_cases hB' : T.curve e t ∈ B
    · rw [hin e u t hB']
      exact ⟨rfl, T.linearIndependent_band e ht⟩
    · obtain ⟨e', t', ht', hc, -, a, ha, hv⟩ := hpt e t ht hB'
      rw [hout' e u t hB' e' t' ht' hc]
      refine ⟨(hi e' u hu t' ht').1.trans hc, LinearIndependent.pair_iff.2 fun x y hxy ↦ ?_⟩
      rw [hv, smul_smul] at hxy
      obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1 (hi e' u hu t' ht').2 _ _ hxy
      exact ⟨(mul_eq_zero.1 hx).resolve_right ha.ne', hy⟩
  · by_cases hB' : T.curve e t ∈ B
    · exact hin e 0 t hB'
    · obtain ⟨e', t', ht', hc, hb, -⟩ := hpt e t ht hB'
      rw [hout' e 0 t hB' e' t' ht' hc, h0 e' t' ht', hb]
  · have hcur : T.curve (Sum.inl i) (t + 1) = T.curve (Sum.inl i) t :=
      congrArg (fun q : TangentBundle I M ↦ q.proj) (T.isFramedLinkBand.periodic i t)
    by_cases hB' : T.curve (Sum.inl i) t ∈ B
    · rw [hin _ u t hB', hin _ u (t + 1) (hcur.symm ▸ hB')]
      exact T.isFramedLinkBand.periodic i t
    · obtain ⟨e', t', ht', hc, -, -⟩ := hpt (Sum.inl i) t trivial hB'
      rw [hout' _ u t hB' e' t' ht' hc,
        hout' _ u (t + 1) (hcur.symm ▸ hB') e' t' ht' (hc.trans hcur.symm)]
  · set t := ((b : ℕ) : ℝ)
    have ht : t ∈ T.domain (Sum.inr i) := arcEnd_mem_Icc b
    by_cases hB' : T.curve (Sum.inr i) t ∈ B
    · refine ⟨1, one_pos, ?_⟩
      rw [hin _ u t hB']
      exact (one_smul ℝ _).symm
    · obtain ⟨⟨c, p⟩, hx⟩ := T.exists_endpoint_eq_inl hT (i, b)
      obtain ⟨-, -, hat, -⟩ := T.attached i b c p hx
      have hmem := (T.label c).portPoint_mem p
      obtain ⟨c', hc'⟩ := (hcp c).resolve_left fun h ↦ hB' (by
        show (T.edge i t).proj ∈ B
        rw [hat]
        exact h ⟨_, hmem, rfl⟩)
      obtain ⟨e', t', ht', hc, hb, -⟩ := hpt (Sum.inr i) t ht hB'
      have hon : X.curve e' t' ∈ X.coupon c' '' Icc (0 : ℝ × ℝ) 1 := by
        refine ⟨_, hmem, ?_⟩
        rw [hc, ← hc' _ hmem]
        exact hat.symm
      rcases e' with j | j
      · exact absurd hon (X.loop_notMem_coupon j t' c')
      · obtain ⟨b', rfl⟩ : ∃ b' : Fin 2, t' = ((b' : ℕ) : ℝ) := by
          rcases eq_or_lt_of_le ht'.1 with h | h
          · exact ⟨0, by simpa using h.symm⟩
          rcases eq_or_lt_of_le ht'.2 with h' | h'
          · exact ⟨1, by simpa using h'⟩
          exact absurd hon (X.edge_notMem_coupon j t' ⟨h, h'⟩ c')
        obtain ⟨a, ha, hae⟩ := hend j b' u hu
        refine ⟨a, ha, ?_⟩
        rw [hout' _ u t hB' _ _ ht' hc]
        exact hae.trans (congrArg (fun q : TangentBundle I M ↦ a • (q.2 : E)) hb)

end Canon.EmbeddedRibbonGraph

end
