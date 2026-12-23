import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibreRetraction

/-!
# Retractions keeping the times in bands

Near a compact part of a fibrewise submanifold whose tangent spaces are onto the times lying in
given closed bands, there is a retraction keeping each time in its band: the sections near the
points are those keeping the times there in the bands, and their cutoffs avoid the other bands.

## Main results

* `Canon.Bordism.IsFibrewiseSubmanifold.exists_band_retraction`
-/

open Set Filter
open scoped ContDiff Topology

namespace Canon.Bordism

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {P : Type*} [MetricSpace P] {m d : ℕ} {S : Set ((F × (Fin m → ℝ)) × P)} {B : Fin m → Set ℝ}

/-- Near a compact part of a fibrewise submanifold whose tangent spaces are onto the times lying
in closed bands there is a retraction keeping each time in its band. -/
theorem IsFibrewiseSubmanifold.exists_band_retraction (hS : IsFibrewiseSubmanifold d S)
    (B : Fin m → Set ℝ) (hB : ∀ i, IsClosed (B i)) {K : Set ((F × (Fin m → ℝ)) × P)}
    (hK : IsCompact K) (hKS : K ⊆ S)
    (hτ : ∀ q ∈ K, ∀ w : Fin m → ℝ,
      ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1),
        ∀ i, q.1.2 i ∈ B i → v.2 i = w i) :
    ∃ U r, IsRetractionPreserving S 0 U r ∧ K ⊆ U ∧
      ∀ x ∈ U, ∀ i, x.1.2 i ∈ B i → (r x).2 i = x.1.2 i := by
  classical
  have hloc : ∀ p : K, ∃ N : Set ((F × (Fin m → ℝ)) × P), IsOpen N ∧ p.1 ∈ N ∧ ∀ U r,
      IsRetractionPreserving S 0 U r → (∀ x ∈ U, ∀ i, x.1.2 i ∈ B i → (r x).2 i = x.1.2 i) →
        ∃ U' r', IsRetractionPreserving S 0 U' r' ∧
          (∀ x ∈ U', ∀ i, x.1.2 i ∈ B i → (r' x).2 i = x.1.2 i) ∧
          U ∩ S ⊆ U' ∧ N ∩ S ⊆ U' := by
    rintro ⟨p, hp⟩
    let τ : (F × (Fin m → ℝ)) →L[ℝ] {i // p.1.2 i ∈ B i} → ℝ :=
      ContinuousLinearMap.pi fun i ↦
        (ContinuousLinearMap.proj (i : Fin m)).comp (ContinuousLinearMap.snd ℝ F _)
    obtain ⟨T, π, O, W, σ, -, -, hπτ, hO, hW, hpW, hσ, hval, huniq⟩ :=
      hS.exists_graph_preserving_map (hKS hp) τ fun w ↦ by
        obtain ⟨v, hv, hvw⟩ := hτ p hp fun i ↦ if h : p.1.2 i ∈ B i then w ⟨i, h⟩ else 0
        exact ⟨v, hv, funext fun i ↦ (hvw i i.2).trans (dif_pos i.2)⟩
    let W' : Set ((F × (Fin m → ℝ)) × P) :=
      W ∩ ⋂ i ∈ {i | p.1.2 i ∉ B i}, (fun x ↦ x.1.2 i) ⁻¹' (B i)ᶜ
    have hW' : IsOpen W' := hW.inter
      ((toFinite _).isOpen_biInter fun i _ ↦ (hB i).isOpen_compl.preimage (by fun_prop))
    have hpW' : p ∈ W' := ⟨hpW, mem_iInter₂.2 fun i hi ↦ hi⟩
    have hactive : ∀ x ∈ W', ∀ i, x.1.2 i ∈ B i → p.1.2 i ∈ B i := fun x hx i hi ↦
      by_contra fun h ↦ mem_iInter₂.1 hx.2 i h hi
    obtain ⟨φ, N, hφ, hN, hpN, hφW, hφN⟩ := exists_cutoff (hW'.mem_nhds hpW')
    refine ⟨N, hN, hpN, fun U r hr hband ↦ ?_⟩
    obtain ⟨U', r', hr', hsub, hNU, hout, hform⟩ :=
      hr.exists_extend (π := π) (fun _ ↦ rfl) hO hW' hσ hval
        (fun q hq ↦ huniq q hq.1) hφ hN hφW hφN
    refine ⟨U', r', hr', fun x hx i hi ↦ ?_, hsub, hNU⟩
    by_cases hxφ : x ∈ tsupport φ
    · exact hform x hx hxφ ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ F _))
        (fun e ↦ congrFun (hπτ e) ⟨i, hactive x (hφW hxφ) i hi⟩) fun hxU ↦ hband x hxU i hi
    · rw [(hout x hxφ).2]
      exact hband x ((hout x hxφ).1.1 hx) i hi
  choose N hN hpN hstep using hloc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover N hN fun p hp ↦ mem_iUnion.2 ⟨⟨p, hp⟩, hpN _⟩
  suffices ∀ t : Finset K, ∃ U r, IsRetractionPreserving S 0 U r ∧
      (∀ x ∈ U, ∀ i, x.1.2 i ∈ B i → (r x).2 i = x.1.2 i) ∧ ∀ p ∈ t, N p ∩ S ⊆ U by
    obtain ⟨U, r, hr, hband, hU⟩ := this t
    refine ⟨U, r, hr, fun x hx ↦ ?_, hband⟩
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (ht hx)
    exact hU p hp ⟨hxp, hKS hx⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨∅, fun x ↦ x.1, ⟨isOpen_empty,
      (IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id), fun _ h ↦ h.elim,
      fun _ h ↦ h.elim⟩, fun _ h ↦ h.elim, by simp⟩
  | insert p t hp ih =>
    obtain ⟨U, r, hr, hband, hU⟩ := ih
    obtain ⟨U', r', hr', hband', hsub, hNp⟩ := hstep p U r hr hband
    refine ⟨U', r', hr', hband', fun q hq ↦ ?_⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact hNp
    · exact fun x hx ↦ hsub ⟨hU q hq hx, hx.2⟩

end Canon.Bordism
