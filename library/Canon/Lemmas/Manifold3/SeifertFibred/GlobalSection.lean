/-
Seifert fibrations with a section over the whole space of fibres.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Classification

/-!
# A section over the whole space of fibres

A fibre over which a section extends is regular, and a fibration with no pairs and `b = 0` is
equivalent to any fibration with a section over a homeomorphic space of fibres.

## Main results

* `Manifold3.SeifertFibration.IsSectionOn.mem_regularPart`
* `Manifold3.SeifertFibration.HasInvariants.exists_homeomorph_of_section`
-/

open Set Filter Topology Metric
open scoped Manifold

namespace Manifold3.SeifertFibration

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {S : SeifertFibration M}

/-- A point at which a section is defined and continuous nearby is regular. -/
theorem IsSectionOn.mem_regularPart {U F : Set (Quotient S.fibres)} {s : Quotient S.fibres → M}
    (hs : S.IsSectionOn U F s) {b : Quotient S.fibres} (hU : U ∈ 𝓝 b) (hF : b ∉ F) :
    b ∈ S.regularPart := by
  obtain ⟨p, q, φ, j, hφ, hj, hjφ, -, -, rfl⟩ :=
    S.exists_tube_chart TopManifold.boundary_eq_empty_of_chartedSpace b hU
  have h : S.IsTubeChart p q φ j := ⟨hφ, hj, hjφ⟩
  obtain ⟨c, hc, hcs⟩ := h.exists_lift hs
  have hfin : ((j ⁻¹' F) \ {0}).Finite := (hs.finite.preimage hj.injective.injOn).sdiff
  obtain ⟨δ, hδ, hδs⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem
    (hj.continuous.continuousAt.preimage_mem_nhds hU)
    (hfin.isClosed.isOpen_compl.mem_nhds fun h0 => h0.2 rfl))
  have hsub : closedBall (0 : ℂ) δ ⊆ j ⁻¹' (U \ F) := fun v hv =>
    ⟨(hδs hv).1, fun hvF => (hδs hv).2 ⟨hvF, fun h0 => hF ((h0 : v = 0) ▸ hvF)⟩⟩
  obtain ⟨a, ha⟩ := h.exists_det hδ (hc.mono (sdiff_subset.trans hsub))
    fun v hv => (hcs v (hsub hv.1)).1
  rw [Circle.winding_eq_zero hδ.le (hc.snd.mono hsub), zero_mul, sub_zero] at ha
  obtain rfl : q = 1 := by
    have := Int.eq_one_of_mul_eq_one_left (Int.natCast_nonneg q) ha
    omega
  have hj0 : j 0 = S.fibreMk (φ ((0 : ℂ), (1 : Circle))) := by
    rw [← hjφ, (tubeProj_eq_zero_iff one_ne_zero).2 rfl]
  exact hj0 ▸ hφ.mem_regularPart _

variable [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) 1 M'] {S' : SeifertFibration M'}

/-- **No pairs and `b = 0`.** Such a fibration is equivalent to every fibration with a section
over the whole of a homeomorphic space of fibres. -/
theorem HasInvariants.exists_homeomorph_of_section [T2Space M] [CompactSpace M] [T2Space M']
    {I : SeifertSymbol} (h : S.HasInvariants o I) (hp : I.pairs = 0) (hb : I.b = 0)
    (o' : Manifold.Orientation (𝓡 3) M') (f : Quotient S.fibres ≃ₜ Quotient S'.fibres)
    {s' : Quotient S'.fibres → M'} (hs' : S'.IsSectionOn univ ∅ s') :
    ∃ k : M ≃ₜ M', o.HomeomorphPreserves o' k ∧
      ∀ x y, S.fibres x y ↔ S'.fibres (k x) (k y) := by
  obtain ⟨-, r, V, σ, β, hV, hpos, hσ, hβ, hb0, hpairs⟩ := h
  obtain rfl : r = 0 := by simpa [hp] using (congrArg Multiset.card hpairs).symm
  obtain ⟨s, hs, hidx⟩ := exists_isSectionOn_of_isSectionOff hV.1 hpos hσ hβ
  have hreg' : ∀ c, c ∈ S'.regularPart := fun c => hs'.mem_regularPart univ_mem (notMem_empty c)
  set E := range fun i => S.fibreMk (V i).centre
  have hs'' : S'.IsSectionOn univ (f '' E) s' :=
    ⟨hs.finite.image _, hs'.continuousOn.mono (by simp), fun c _ => hs'.fibreMk_eq c (by simp)⟩
  refine (S.exists_fibrewise_homeomorph f hs hs''
    (fun c _ => ⟨hV.mem_regularPart_iff.2 fun i => i.elim0, hreg' (f c)⟩) ?_).imp
      fun k hk => ⟨hk.1, hk.2.1⟩
  rintro _ ⟨i, rfl⟩
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  dsimp only
  obtain ⟨j, hj, hj0⟩ := (V 0).exists_isTubeChart
  rw [hV.2.1] at hj
  obtain ⟨φ₁, j₁, hd₁, hj₁, -⟩ := S'.exists_isRegularDisc (hreg' _) (univ_mem (f := 𝓝 (f (j 0))))
  have h₁ : S'.IsTubeChart 0 1 φ₁ j₁ :=
    ⟨hd₁.isTube, hd₁.isOpenEmbedding, fun a => by simp [tubeProj, hd₁.fibreMk_eq]⟩
  obtain ⟨p₂, φ₂, h₂, hpos₂⟩ := h₁.exists_positive o'
  have hd' : S'.HasIndex o' s' (j₁ 0) 0 :=
    h₂.hasIndex_zero hpos₂ hs' univ_mem (notMem_empty _)
  have hd : S.HasIndex o s (j 0) 0 := by
    rw [hj0, ← neg_eq_zero.2 (hb0.symm.trans hb)]
    exact hidx 0
  obtain ⟨p, φ, φ', j', hj', hpos', hj'0, hk', hkpos'⟩ :=
    exists_matched_tubes (o := o) (o' := o') f hj h₁ hj₁.symm hs hs' hd hd'
  refine ⟨p, _, φ, φ', j', 0, hj', hpos', hj'0.trans hj0, hk', hkpos', hj0 ▸ hd, ?_⟩
  rw [← hj0, ← hj₁]
  exact hd'

end Manifold3.SeifertFibration
