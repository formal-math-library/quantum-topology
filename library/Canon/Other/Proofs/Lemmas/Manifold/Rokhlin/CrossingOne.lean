import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.CrossingSums
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SelfSum
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SpinSelfSum
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SpinSum

/-!
# Presentations of levels across a saddle of index one

Crossing a critical point of index one replaces two pieces of a presented level by their connected
sum, or one piece by its sum with itself, so keeps the residue, and flatness.

## Main result

* `Canon.IsPresentedLevel.cross_saddle`.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Canon

private abbrev E₃ := EuclideanSpace ℝ (Fin 3)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] [T2Space X] {oX : ManifoldOrientation (𝓡 4) X}
  {v : X → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → X → X} {f : X → ℝ}
  {hv : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) X)}
  {τ : ManifoldSpinStructure oX 4} {fl : Prop} {m : ZMod 16}

/-- Presentations pass across a saddle of index one alone in a compact band. -/
theorem IsPresentedLevel.cross_saddle (h : IsGradientLike f v) (hφ : IsFlowOf φ v)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hinj : InjOn f {q | IsCriticalPoint (𝓡 4) f q})
    {p : X} {χ₀ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4))}
    (hmc : IsMorseChart f p 1 χ₀) (hlc : IsLinearChart v p 1 χ₀) {a b : ℝ} (ha : a < f p)
    (hb : f p < b) (hK : IsCompact (f ⁻¹' Icc a b))
    (honly : ∀ q, IsCriticalPoint (𝓡 4) f q → f q ∈ Icc a b → q = p)
    (hP : IsPresentedLevel hv τ f a m fl) : IsPresentedLevel hv τ f b m fl := by
  classical
  obtain ⟨χ, r, δ, ε, hbox, hlo, hhi, hsign⟩ :=
    exists_isSaddleBox (oX := oX) hf hmc hlc ha hb hK honly
  have hδ := hbox.δ_pos
  have hsub : ∀ {c c' : ℝ}, c ∈ Icc a b → c' ∈ Icc a b → uIcc c c' ⊆ Icc a b :=
    fun hc hc' => uIcc_subset_Icc hc hc'
  have hreg : ∀ {c c' : ℝ}, c ∈ Icc a b → c' ∈ Icc a b → f p ∉ uIcc c c' →
      (∀ q, IsCriticalPoint (𝓡 4) f q → f q ∉ uIcc c c') ∧ IsCompact (f ⁻¹' uIcc c c') :=
    fun hc hc' hp => ⟨fun q hq hI => hp (honly q hq (hsub hc hc' hI) ▸ hI),
      hK.of_isClosed_subset (isClosed_Icc.preimage hf.continuous) (preimage_mono (hsub hc hc'))⟩
  have ha' : a ∈ Icc a b := ⟨le_rfl, by linarith⟩
  have hb' : b ∈ Icc a b := ⟨by linarith, le_rfl⟩
  obtain ⟨h1, h2⟩ := hreg ha' (c' := f p - δ) ⟨hlo, by linarith⟩ (by
    rw [uIcc_of_le hlo]; exact fun h => by linarith [h.2])
  obtain ⟨n, P, hPinj, hrange, hm⟩ := hP.of_regular h hφ hf hinj h1 h2
  obtain ⟨h3, h4⟩ := hreg (c := f p + δ) (c' := b) ⟨by linarith, hhi⟩ hb' (by
    rw [uIcc_of_le hhi]; exact fun h => by linarith [h.1])
  suffices hup : IsPresentedLevel hv τ f (f p + δ) m fl from hup.of_regular h hφ hf hinj h3 h4
  have hlevel : ∀ k y, f ((P k).map y) = f p - δ := fun k y =>
    hrange.subset (mem_iUnion_of_mem k (mem_range_self y))
  have hPk : ∀ k, Injective (P k).map := fun k y z e =>
    eq_of_heq (Sigma.mk.inj (@hPinj ⟨k, y⟩ ⟨k, z⟩ e)).2
  have hlift : ∀ {s : ℝ}, s = 1 ∨ s = -1 → ∃ (k : Fin n) (i : E₃ → (P k).space.carrier),
      Continuous i ∧ ∀ w, (P k).map (i w) = saddleLeg χ δ ε s w := fun {s} hs =>
    exists_lift_of_sigma (fun k => (P k).isFlowSlice.contMDiff.continuous) hPinj
      (hbox.contMDiff_leg hs).continuous fun w => hrange.superset (hbox.apply_leg hs)
  obtain ⟨k, i, hi, hie⟩ := hlift (.inr rfl)
  obtain ⟨l, j, hj, hje⟩ := hlift (.inl rfl)
  have := (P k).connected
  by_cases hkl : k = l
  · subst hkl
    obtain ⟨hio, hil, hiP⟩ := (P k).isFlowSlice.exists_disc_lift
      (hbox.isFlowSlice_negLeg hv hsign)
      (fun _ _ e => (hbox.leg_injective (.inr rfl) (.inr rfl) e).2) hi hie
    obtain ⟨hjo, hjl, hjP⟩ := (P k).isFlowSlice.exists_disc_lift
      (hbox.isFlowSlice_posLeg hv hsign)
      (fun _ _ e => (hbox.leg_injective (.inl rfl) (.inl rfl) e).2) hj hje
    have hd : Disjoint (i '' closedBall 0 1) (j '' closedBall 0 1) := by
      rw [disjoint_left]
      rintro _ ⟨w, -, rfl⟩ ⟨w', -, e⟩
      have := hbox.leg_injective (.inr rfl) (.inl rfl) ((hie w).symm.trans (e ▸ hje w'))
      norm_num at this
    obtain ⟨N, ψ, hsum⟩ := exists_isSelfSumBy
      (IsOrientedDisc.of_isOrientationPreserving hio hil hiP)
      (IsOrientedDisc.of_isOrientationPreserving hjo hjl fun w =>
        preservesOrientationAt_neg_left_iff.1 (hjP w)) hd
    obtain ⟨κ, hκ, hN, hκinj, hκrange, hagree⟩ := hbox.exists_slice_selfSum (hv := hv) h hφ hf
      hsign (P k).isFlowSlice (hlevel k) (hPk k) hie hje hsum τ
    obtain ⟨G, C, hG, hres, hflat⟩ := SpatialFramedLink.exists_presentsSpin_selfSum hsum hagree
      (P k).presents (P k).hasResidue
    refine hbox.isPresentedLevel_upper h hφ hf hinj hPinj hrange hm {k} ?_
      (Q := { space := N, map := κ, isFlowSlice := hκ, connected := hN, link := G, sublink := C,
              residue := (P k).residue, presents := hG, hasResidue := hres,
              flat := fun hfl => hflat ((P k).flat hfl) }) (by simp) hκinj ?_
    · rw [Finset.set_biUnion_singleton]
      rintro _ (⟨w, -, rfl⟩ | ⟨w, -, rfl⟩)
      exacts [⟨i w, hie w⟩, ⟨j w, hje w⟩]
    · rw [Finset.set_biUnion_singleton]
      exact hκrange
  · have := (P l).connected
    obtain ⟨N, ψ₁, ψ₂, κ, hκ, hsum, hN, hκinj, hκrange, hag₁, hag₂⟩ :=
      hbox.exists_slice_connectedSum (hv := hv) h hφ hf hsign (P k).isFlowSlice (P l).isFlowSlice
        (hlevel k) (hlevel l) (hPk k) (hPk l)
        (fun y z e => hkl (congrArg Sigma.fst (@hPinj ⟨k, y⟩ ⟨l, z⟩ e))) hi hj hie hje τ
    obtain ⟨G, C, hG, hres, hflat⟩ := SpatialFramedLink.exists_presentsSpin_connectedSum hsum
      hag₁ hag₂ (P k).presents (P l).presents (P k).hasResidue (P l).hasResidue
    refine hbox.isPresentedLevel_upper h hφ hf hinj hPinj hrange hm {k, l} ?_
      (Q := { space := N, map := κ, isFlowSlice := hκ, connected := hN, link := G, sublink := C,
              residue := (P k).residue + (P l).residue, presents := hG, hasResidue := hres,
              flat := fun hfl => hflat ((P k).flat hfl) ((P l).flat hfl) })
      (Finset.sum_pair (f := fun k => (P k).residue) hkl).symm hκinj ?_
    · rw [Finset.set_biUnion_insert, Finset.set_biUnion_singleton]
      rintro _ (⟨w, -, rfl⟩ | ⟨w, -, rfl⟩)
      exacts [.inl ⟨i w, hie w⟩, .inr ⟨j w, hje w⟩]
    · rw [Finset.set_biUnion_insert, Finset.set_biUnion_singleton]
      exact hκrange

end Canon

end
