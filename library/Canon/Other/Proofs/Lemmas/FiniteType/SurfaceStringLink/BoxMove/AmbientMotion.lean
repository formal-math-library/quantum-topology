import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Side

/-!
# Tangles moved in the open slab off the fixed lines

An ambient isotopy that is fixed outside a compact part of the open slab off the fixed lines
carries every tangle to an isotopic one. More generally families of bijections of the slab that
keep the fixed lines move tangles through tangles.

## Main results

* `Canon.SlabTangle.exists_isStraight`: the straight tangle;
* `Canon.SlabTangle.exists_family_moved`: a tangle moved by a family of bijections that keep
  the fixed lines;
* `Canon.SlabTangle.exists_moved`: a tangle moved by an ambient isotopy.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h : ℕ}

/-- There is a straight tangle. -/
theorem exists_isStraight (n h : ℕ) : ∃ γ : SlabTangle n h, γ.IsStraight := by
  refine ⟨{
    toFun := fun i t => !₂[(i : ℝ) + 1, 0, t]
    smooth := fun i => contDiff_euclidean.2 fun c => by fin_cases c <;> simp <;> fun_prop
    deriv_ne_zero := fun i t _ h0 => ?_
    vertical := ⟨1, one_pos, fun _ _ _ => rfl⟩
    mem_slab := fun _ _ ht => by simpa using ht
    injective := fun i j s _ t _ e => ?_
    avoids := fun i t _ he => ?_ }, fun _ _ _ => rfl⟩
  · have hd : DifferentiableAt ℝ (fun t : ℝ => (!₂[(i : ℝ) + 1, 0, t] : V)) t :=
      (contDiff_euclidean.2 fun c => by fin_cases c <;> simp <;> fun_prop :
        ContDiff ℝ 1 fun t : ℝ => (!₂[(i : ℝ) + 1, 0, t] : V)).differentiable (by simp) t
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      hd.hasDerivAt
    rw [h0, map_zero] at h2
    have h3 : (⇑(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ∘
        fun t : ℝ => (!₂[(i : ℝ) + 1, 0, t] : V)) = id := funext fun t => by simp
    rw [h3] at h2
    exact one_ne_zero ((hasDerivAt_id t).unique h2)
  · have e0 := congrArg (fun x : V => x 0) e
    have e2 := congrArg (fun x : V => x 2) e
    simp at e0 e2
    exact ⟨Fin.ext e0, e2⟩
  · obtain ⟨j, hj, -⟩ := he
    simp only [Matrix.cons_val_zero, add_left_inj, Nat.cast_inj] at hj
    omega

/-- An isotopy fixed outside a set keeps the set. -/
theorem _root_.Canon.AmbientIsotopy.mapsTo_of_fixed (ψ : AmbientIsotopy) {C : Set V}
    (hψ : ∀ u, ∀ y ∉ C, ψ.toFun u y = y) (u : ℝ) : MapsTo (ψ.toFun u) C C := fun y hy => by
  by_contra hn
  have h1 := congrArg (ψ.invFun u) (hψ u _ hn)
  rw [ψ.left_inv, ψ.left_inv] at h1
  exact hn (h1.symm ▸ hy)

/-- A smooth family of bijections of space that are fixed outside a compact part of the open
slab and send no point off the fixed lines onto them carries a tangle through tangles. -/
theorem exists_family_moved {F G : ℝ → V → V} (hF : ContDiff ℝ ∞ (uncurry F))
    (hG : ContDiff ℝ ∞ (uncurry G)) (hGF : ∀ u x, G u (F u x) = x)
    {C : Set V} (hC : IsCompact C) (hCO : ∀ p ∈ C, p 2 ∈ Ioo (0 : ℝ) 1)
    (hfix : ∀ u, ∀ y ∉ C, F u y = y)
    (hlines : ∀ u y, y 2 ∈ Icc (0 : ℝ) 1 → F u y ∈ fixedLines n h → y ∈ fixedLines n h)
    (γ : SlabTangle n h) :
    ∃ Ψ : ℝ → SlabTangle n h, (∀ u i t, (Ψ u).toFun i t = F u (γ.toFun i t)) ∧
      (∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (Ψ q.1).toFun i q.2) ∧
      ∃ δ > (0 : ℝ), ∀ u i t, t < δ ∨ 1 - δ < t → (Ψ u).toFun i t = !₂[(i : ℝ) + 1, 0, t] := by
  obtain ⟨δ, hδ, hv⟩ := γ.vertical
  obtain ⟨η, hη, hfar⟩ : ∃ η > (0 : ℝ), ∀ p ∈ C, η ≤ p 2 ∧ p 2 ≤ 1 - η := by
    have hcl : IsClosed ((fun p : V => p 2) '' C) := (hC.image (by fun_prop)).isClosed
    have hn : ∀ z ∈ ({0, 1} : Set ℝ), ∀ᶠ t in 𝓝 z, t ∉ (fun p : V => p 2) '' C := by
      intro z hz
      refine hcl.isOpen_compl.mem_nhds ?_
      rintro ⟨p, hp, rfl⟩
      rcases hz with hz | hz <;> linarith [(hCO p hp).1, (hCO p hp).2, show p 2 = _ from hz]
    obtain ⟨a, ha, ha'⟩ := Metric.eventually_nhds_iff.1 (hn 0 (by simp))
    obtain ⟨b, hb, hb'⟩ := Metric.eventually_nhds_iff.1 (hn 1 (by simp))
    refine ⟨min a b, lt_min ha hb, fun p hp => ⟨?_, ?_⟩⟩
    · by_contra hlt
      refine ha' ?_ ⟨p, hp, rfl⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (hCO p hp).1]
      linarith [min_le_left a b]
    · by_contra hlt
      refine hb' ?_ ⟨p, hp, rfl⟩
      rw [Real.dist_eq, abs_of_neg (by linarith [(hCO p hp).2])]
      linarith [min_le_right a b]
  have hv' : ∀ u i t, t < min δ η ∨ 1 - min δ η < t →
      F u (γ.toFun i t) = !₂[(i : ℝ) + 1, 0, t] := fun u i t ht => by
    rw [hv i t (ht.imp (fun h => h.trans_le (min_le_left _ _))
      fun h => by linarith [min_le_left δ η]), hfix]
    intro hm
    have h2 := hfar _ hm
    simp at h2
    rcases ht with ht | ht <;> linarith [min_le_right δ η]
  have hs : ∀ u, ContDiff ℝ ∞ (F u) := fun u => hF.comp (contDiff_const.prodMk contDiff_id)
  have hsi : ∀ u, ContDiff ℝ ∞ (G u) := fun u => hG.comp (contDiff_const.prodMk contDiff_id)
  have hmaps : ∀ u, ∀ y ∈ C, F u y ∈ C := fun u y hy => by
    by_contra hn
    have h1 := congrArg (G u) (hfix u _ hn)
    rw [hGF, hGF] at h1
    exact hn (h1.symm ▸ hy)
  refine ⟨fun u =>
    { toFun := fun i t => F u (γ.toFun i t)
      smooth := fun i => (hs u).comp (γ.smooth i)
      deriv_ne_zero := fun i t ht h0 => by
        have hg : HasDerivAt (fun t => F u (γ.toFun i t)) 0 t :=
          h0 ▸ (((hs u).comp (γ.smooth i)).differentiable (by simp) t).hasDerivAt
        have hb := (((hsi u).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t hg
        rw [show G u ∘ (fun t => F u (γ.toFun i t)) = γ.toFun i from
          funext fun t => hGF u _, map_zero] at hb
        exact γ.deriv_ne_zero i t ht hb.deriv
      vertical := ⟨min δ η, lt_min hδ hη, hv' u⟩
      mem_slab := fun i t ht => by
        by_cases hm : γ.toFun i t ∈ C
        · exact hCO _ (hmaps u _ hm)
        · rw [hfix u _ hm]
          exact γ.mem_slab i t ht
      injective := fun i j s hs t ht e =>
        γ.injective i j s hs t ht (by simpa [hGF] using congrArg (G u) e)
      avoids := fun i t ht he => by
        refine γ.avoids i t ht (hlines u _ ?_ he)
        rcases ht.1.eq_or_lt with h0 | h0
        · rw [hv i t (.inl (h0 ▸ hδ))]
          simpa using ht
        rcases ht.2.eq_or_lt with h1 | h1
        · rw [hv i t (.inr (by linarith))]
          simpa using ht
        · exact Ioo_subset_Icc_self (γ.mem_slab i t ⟨h0, h1⟩) },
    fun _ _ _ => rfl, fun i => hF.comp (contDiff_fst.prodMk ((γ.smooth i).comp contDiff_snd)),
    min δ η, lt_min hδ hη, hv'⟩

/-- An ambient isotopy fixed outside a compact part of the open slab off the fixed lines carries
a tangle to an isotopic one. -/
theorem exists_moved (ψ : AmbientIsotopy) {C : Set V} (hC : IsCompact C)
    (hCO : C ⊆ slabDomain n h) (hψ : ∀ u, ∀ y ∉ C, ψ.toFun u y = y) (γ : SlabTangle n h) :
    ∃ γ' : SlabTangle n h, (∀ i t, γ'.toFun i t = ψ.toFun 1 (γ.toFun i t)) ∧
      γ.IsIsotopic γ' := by
  obtain ⟨Ψ, hΨ, hs, hv⟩ := exists_family_moved ψ.smooth ψ.smooth_inv ψ.left_inv hC
    (fun p hp => (hCO hp).1) hψ (fun u y _ hy => by
      by_cases hm : y ∈ C
      · exact absurd hy (hCO (ψ.mapsTo_of_fixed hψ u hm)).2
      · rwa [hψ u y hm] at hy) γ
  exact ⟨Ψ 1, hΨ 1, .rel _ _ ⟨Ψ, hs, hv, fun i t _ =>
    ⟨by rw [hΨ, ψ.map_zero], rfl⟩⟩⟩

end Canon.SlabTangle
