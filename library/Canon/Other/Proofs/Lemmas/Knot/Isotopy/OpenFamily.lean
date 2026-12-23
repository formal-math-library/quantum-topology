import Canon.Other.Proofs.Lemmas.Knot.IsotopyExtension

/-!
# Isotopy extension for families of open embeddings

A smooth family of embeddings of an open set of space into itself, starting at the identity, is
realised on each compact part of the set by an ambient isotopy fixed outside a compact part of it.

## Main results

* `Canon.exists_ambientIsotopy_of_openFamily`
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology NNReal Manifold

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- An ambient isotopy to a small displacement, fixed where the displacement vanishes. -/
private theorem exists_fixedIsotopy_of_small {X : E → E} (hX : ContDiff ℝ ∞ X)
    (hsmall : ∀ x, ‖fderiv ℝ X x‖₊ ≤ 1 / 2) :
    ∃ ψ : AmbientIsotopy, (∀ x, ψ.toFun 1 x = x + X x) ∧
      ∀ τ x, X x = 0 → ψ.toFun τ x = x := by
  obtain ⟨T, U, hT, hU, hUT, hTU, h₀, h₁, hc⟩ := exists_displacement_isotopy hX hsmall
  refine ⟨⟨T, U, hT, hU, hUT, hTU, h₀⟩, h₁, fun τ x hx => ?_⟩
  obtain ⟨c, hc⟩ := hc τ
  simpa [hx] using hc x

/-- An isotopy that fixes a point at a time has its inverse fix it. -/
private theorem invFun_eq_self (ψ : AmbientIsotopy) {u : ℝ} {y : E} (h : ψ.toFun u y = y) :
    ψ.invFun u y = y := by
  conv_lhs => rw [← h]
  exact ψ.left_inv u y

variable {θ : ℝ → E → E} {O K : Set E}

/-- Near one member, a displacement onto the nearby members on the image of a compact set, cut
off inside the image of the open set. -/
private theorem exists_familyField (hO : IsOpen O)
    (hθ : ContDiffOn ℝ ∞ (uncurry θ) (univ ×ˢ O)) {u₀ : ℝ} (hmaps : MapsTo (θ u₀) O O)
    (hinj : InjOn (θ u₀) O) (hdiff : ∀ p ∈ O, Injective (fderiv ℝ (θ u₀) p))
    (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ (X : ℝ × E → E) (C : Set E), IsCompact C ∧ C ⊆ O ∧ ContDiff ℝ ∞ X ∧
      (∀ y, X (u₀, y) = 0) ∧ (∀ v, ∀ y ∉ C, X (v, y) = 0) ∧
      ∀ v, ∀ p ∈ K, X (v, θ u₀ p) = θ v p - θ u₀ p := by
  classical
  set g := θ u₀ with hg
  have hgs : ContDiffOn ℝ ∞ g O :=
    hθ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun p hp => ⟨mem_univ _, hp⟩
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨χ, hχd, -, hχt, hχ1⟩ := exists_contMDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    𝓘(ℝ, E) isOpen_interior hK.isClosed hKL
  have hχs : ContDiff ℝ ∞ χ := hχd.contDiff
  set C := g '' L with hC
  have hCc : IsCompact C := hL.image_of_continuousOn (hgs.continuousOn.mono hLO)
  let Φ : ℝ → E → E := fun v p => χ p • (θ v p - g p)
  let X : ℝ × E → E := fun q => if h : q.2 ∈ g '' O then Φ q.1 h.choose else 0
  have hXg : ∀ v, ∀ p ∈ O, X (v, g p) = Φ v p := fun v p hp => by
    have h : g p ∈ g '' O := mem_image_of_mem g hp
    simp only [X, dif_pos h]
    rw [hinj h.choose_spec.1 hp h.choose_spec.2]
  have hout : ∀ v, ∀ y ∉ C, X (v, y) = 0 := fun v y hy => by
    by_cases h : y ∈ g '' O
    · obtain ⟨p, hp, rfl⟩ := h
      have : χ p = 0 := by
        by_contra h0
        exact hy ⟨p, interior_subset (hχt ▸ mem_support.2 h0 : p ∈ interior L), rfl⟩
      simp [hXg v p hp, Φ, this]
    · exact dif_neg h
  refine ⟨X, C, hCc, image_subset_iff.2 fun p hp => hmaps (hLO hp), ?_, fun y => ?_, hout,
    fun v p hp => by simp [hXg v p (hKO hp), Φ, (hχ1 p).1 hp]⟩
  · refine contDiff_iff_contDiffAt.2 fun ⟨v, y⟩ => ?_
    by_cases h : y ∈ g '' O
    · obtain ⟨p, hp, rfl⟩ := h
      have hgp : ContDiffAt ℝ ∞ g p := hgs.contDiffAt (hO.mem_nhds hp)
      let A : E ≃L[ℝ] E := ((fderiv ℝ g p).toLinearMap.linearEquivOfInjective (hdiff p hp)
        rfl).toContinuousLinearEquiv
      have hA : HasFDerivAt g (A : E →L[ℝ] E) p :=
        (hgp.differentiableAt (by simp)).hasFDerivAt.congr_fderiv
          (ContinuousLinearMap.ext fun _ => rfl)
      set e := hgp.toOpenPartialHomeomorph g hA (by simp)
      have hsrc : p ∈ e.source := hgp.mem_toOpenPartialHomeomorph_source hA (by simp)
      have htgt : g p ∈ e.target := hgp.image_mem_toOpenPartialHomeomorph_target hA (by simp)
      have hleft : e.symm (g p) = p := e.left_inv hsrc
      have hinv : ContDiffAt ℝ ∞ e.symm (g p) :=
        e.contDiffAt_symm htgt (f₀' := A) (by rw [hleft]; exact hA) (by rw [hleft]; exact hgp)
      have hin : ∀ᶠ z in 𝓝 (g p), z ∈ e.target ∧ e.symm z ∈ O :=
        Filter.Eventually.and (e.open_target.mem_nhds htgt)
          (hinv.continuousAt.eventually (hO.mem_nhds (by rw [hleft]; exact hp)))
      have hΦ : ContDiffAt ℝ ∞ (uncurry Φ) (v, p) :=
        (hχs.contDiffAt.comp (v, p) contDiffAt_snd).smul
          ((hθ.contDiffAt ((isOpen_univ.prod hO).mem_nhds ⟨mem_univ v, hp⟩)).sub
            (hgp.comp (v, p) contDiffAt_snd))
      refine (ContDiffAt.comp (v, g p) (g := uncurry Φ) (by simpa [hleft] using hΦ)
        (contDiffAt_fst.prodMk (hinv.comp (v, g p) contDiffAt_snd))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually hin] with q hq
      have := hXg q.1 _ hq.2
      rwa [show g (e.symm q.2) = q.2 from e.right_inv hq.1] at this
    · have hy : y ∉ C := fun hy => h (image_mono hLO hy)
      refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually
        (hCc.isClosed.isOpen_compl.mem_nhds hy)] with q hq using hout q.1 q.2 hq
  · by_cases h : y ∈ g '' O
    · obtain ⟨p, hp, rfl⟩ := h
      simp [hXg u₀ p hp, Φ, g]
    · exact dif_neg h

/-- A smooth family of embeddings of an open set in itself that starts at the identity is, on a
compact part, the end of an ambient isotopy fixed outside a compact part of the open set. -/
theorem exists_ambientIsotopy_of_openFamily (hO : IsOpen O)
    (hθ : ContDiffOn ℝ ∞ (uncurry θ) (univ ×ˢ O)) (hmaps : ∀ u, MapsTo (θ u) O O)
    (hinj : ∀ u, InjOn (θ u) O) (hdiff : ∀ u, ∀ p ∈ O, Injective (fderiv ℝ (θ u) p))
    (h0 : EqOn (θ 0) id O) (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ (ψ : AmbientIsotopy) (C : Set E), IsCompact C ∧ C ⊆ O ∧
      (∀ u, ∀ y ∉ C, ψ.toFun u y = y) ∧ ∀ p ∈ K, ψ.toFun 1 p = θ 1 p := by
  let P : Icc (0 : ℝ) 1 → Prop := fun u => ∃ (ψ : AmbientIsotopy) (C : Set E), IsCompact C ∧
    C ⊆ O ∧ (∀ v, ∀ y ∉ C, ψ.toFun v y = y) ∧ ∀ p ∈ K, ψ.toFun 1 p = θ u p
  have hP : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq P).mpr fun u => ?_
    obtain ⟨X, D, hD, hDO, hX, hX0, hout, hXK⟩ :=
      exists_familyField hO hθ (hmaps u) (hinj u) (hdiff u) hK hKO
    have hfd : ∀ v y, fderiv ℝ (fun z => X (v, z)) y =
        (fderiv ℝ X (v, y)).comp (ContinuousLinearMap.inr ℝ ℝ E) := fun v y =>
      ((hX.differentiable (by simp) (v, y)).hasFDerivAt.comp y
        (hasFDerivAt_prodMk_right v y)).fderiv
    have hev : ∀ᶠ v in 𝓝 (u : ℝ), ∀ y ∈ D, ‖fderiv ℝ (fun z => X (v, z)) y‖₊ < 1 / 2 := by
      refine hD.eventually_forall_of_forall_eventually fun y _ => ?_
      have hc : Continuous fun p : ℝ × E => ‖fderiv ℝ (fun z => X (p.1, z)) p.2‖₊ := by
        simp_rw [hfd]
        exact ((hX.continuous_fderiv (by simp)).clm_comp continuous_const).nnnorm
      have hz : fderiv ℝ (fun z => X ((u : ℝ), z)) y = 0 := by simp [hX0]
      exact hc.continuousAt.eventually (gt_mem_nhds (by simp [hz]))
    filter_upwards [continuous_subtype_val.continuousAt.eventually hev] with v hv
    have hsmall : ∀ y, ‖fderiv ℝ (fun z => X ((v : ℝ), z)) y‖₊ ≤ 1 / 2 := fun y => by
      by_cases hy : y ∈ D
      · exact (hv y hy).le
      · have he : (fun z => X ((v : ℝ), z)) =ᶠ[𝓝 y] fun _ => (0 : E) := by
          filter_upwards [hD.isClosed.isOpen_compl.mem_nhds hy] with z hz using hout v z hz
        simp [he.fderiv_eq]
    obtain ⟨ψ, hψ, hfix⟩ := exists_fixedIsotopy_of_small
      (hX.comp (contDiff_const.prodMk contDiff_id)) hsmall
    have hψ' : ∀ p ∈ K, ψ.toFun 1 (θ u p) = θ v p := fun p hp => by
      rw [hψ, Function.comp_apply, id_eq, hXK v p hp, add_sub_cancel]
    have hψD : ∀ w, ∀ y ∉ D, ψ.toFun w y = y := fun w y hy => hfix w y (hout v y hy)
    refine propext ⟨fun ⟨φ, C, hC, hCO, hφC, hφ⟩ =>
        ⟨φ.trans ψ.symm, C ∪ D, hC.union hD, union_subset hCO hDO, fun w y hy => ?_,
          fun p hp => ?_⟩,
      fun ⟨φ, C, hC, hCO, hφC, hφ⟩ =>
        ⟨φ.trans ψ, C ∪ D, hC.union hD, union_subset hCO hDO, fun w y hy => ?_,
          fun p hp => ?_⟩⟩
    · show ψ.invFun w (φ.toFun w y) = y
      rw [hφC w y fun h => hy (Or.inl h)]
      exact invFun_eq_self ψ (hψD w y fun h => hy (Or.inr h))
    · show ψ.invFun 1 (φ.toFun 1 p) = _
      rw [hφ p hp, ← hψ' p hp, ψ.left_inv]
    · show ψ.toFun w (φ.toFun w y) = y
      rw [hφC w y fun h => hy (Or.inl h), hψD w y fun h => hy (Or.inr h)]
    · show ψ.toFun 1 (φ.toFun 1 p) = _
      rw [hφ p hp, hψ' p hp]
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  exact (hP.apply_eq_of_preconnectedSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
    ⟨1, right_mem_Icc.2 zero_le_one⟩).mp
    ⟨.refl, ∅, isCompact_empty, empty_subset _, fun _ _ _ => rfl,
      fun _ hp => (h0 (hKO hp)).symm⟩

end Canon
