import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction

/-!
# Isotopies carried by an embedding

An embedding of an open set of space carries an isotopy that moves only points of a compact part
of the set to an isotopy of space that moves only points of the image of that part.

## Main results

* `Canon.AmbientIsotopy.exists_transplant`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.AmbientIsotopy

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- An isotopy fixed outside a compact part `C` of an open set `U` is carried by an embedding `f`
of `U` to an isotopy fixed outside `f '' C`. -/
theorem exists_transplant {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {U C : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hinj : InjOn f U) (hd : ∀ x ∈ U, Bijective (fderiv ℝ f x)) (φ : AmbientIsotopy)
    (hC : IsCompact C) (hCU : C ⊆ U) (hout : ∀ s, ∀ x ∉ C, φ.toFun s x = x) :
    ∃ ψ : AmbientIsotopy, (∀ s, ∀ y ∉ f '' C, ψ.toFun s y = y) ∧
      ∀ s, ∀ x ∈ U, φ.toFun s x ∈ U ∧ ψ.toFun s (f x) = f (φ.toFun s x) := by
  classical
  have hfi : ∀ x ∈ U, map f (𝓝 x) = 𝓝 (f x) ∧ ContDiffAt ℝ ∞ (invFunOn f U) (f x) := fun x hx =>
    (map_nhds_and_contMDiffAt_invFunOn (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)) hU hf.contMDiffOn hinj hx
      (by rw [mfderiv_eq_fderiv]; exact hd x hx)).imp_right fun h => h.contDiffAt
  have hleft : ∀ x ∈ U, invFunOn f U (f x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  have hCf : IsClosed (f '' C) := (hC.image_of_continuousOn (hf.continuousOn.mono hCU)).isClosed
  have hout' : ∀ s, ∀ x ∉ C, φ.invFun s x = x := fun s x hx => by
    conv_lhs => rw [← hout s x hx]
    exact φ.left_inv s x
  -- one family carried by the embedding
  let carry : (ℝ → E → E) → ℝ → E → E :=
    fun T s y => if y ∈ f '' C then f (T s (invFunOn f U y)) else y
  have hmem : ∀ {T S : ℝ → E → E}, (∀ s x, S s (T s x) = x) → (∀ s, ∀ x ∉ C, S s x = x) →
      ∀ s, ∀ x ∈ C, T s x ∈ C := fun hST hS s x hx => by
    by_contra h
    exact h (((hS s _ h).symm.trans (hST s x)).symm ▸ hx)
  have hval : ∀ {T : ℝ → E → E}, (∀ s, ∀ x ∉ C, T s x = x) → ∀ s, ∀ x ∈ U,
      carry T s (f x) = f (T s x) := fun hT s x hx => by
    show (if _ then _ else _) = _
    split_ifs with h
    · rw [hleft x hx]
    · rw [hT s x fun hxC => h (mem_image_of_mem f hxC)]
  have hsmooth : ∀ {T S : ℝ → E → E}, ContDiff ℝ ∞ (uncurry T) → (∀ s x, S s (T s x) = x) →
      (∀ s, ∀ x ∉ C, S s x = x) → (∀ s, ∀ x ∉ C, T s x = x) →
      ContDiff ℝ ∞ (uncurry (carry T)) := fun {T S} hT hST hS hTo =>
    contDiff_iff_contDiffAt.2 fun ⟨s, y⟩ => by
      by_cases hy : y ∈ f '' C
      · obtain ⟨x, hx, rfl⟩ := hy
        obtain ⟨hmap, hinv⟩ := hfi x (hCU hx)
        have hin : ContDiffAt ℝ ∞ (fun q : ℝ × E => T q.1 (invFunOn f U q.2)) (s, f x) :=
          hT.contDiffAt.comp (g := uncurry T) (s, f x) (f := fun q : ℝ × E => (q.1, invFunOn f U q.2))
            (contDiffAt_fst.prodMk (hinv.comp (g := invFunOn f U) (s, f x) contDiffAt_snd))
        have hg : ContDiffAt ℝ ∞ (fun q : ℝ × E => f (T q.1 (invFunOn f U q.2))) (s, f x) := by
          refine (hf.contDiffAt (hU.mem_nhds ?_)).comp (s, f x) hin
          show T s (invFunOn f U (f x)) ∈ U
          rw [hleft x (hCU hx)]
          exact hCU (hmem hST hS s x hx)
        refine hg.congr_of_eventuallyEq ?_
        have him : f '' U ∈ 𝓝 (f x) := hmap ▸ image_mem_map (hU.mem_nhds (hCU hx))
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
          (show f '' U ∈ 𝓝 ((s, f x) : ℝ × E).2 from him)] with q hq
        obtain ⟨x', hx', hx'q⟩ := hq
        show carry T q.1 q.2 = _
        rw [← hx'q, hval hTo q.1 x' hx', hleft x' hx']
      · refine contDiffAt_snd.congr_of_eventuallyEq ?_
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
          (hCf.isOpen_compl.mem_nhds hy)] with q hq
        exact if_neg hq
  have hinvs : ∀ {T S : ℝ → E → E}, (∀ s x, S s (T s x) = x) → (∀ s, ∀ x ∉ C, S s x = x) →
      ∀ s y, carry S s (carry T s y) = y := fun {T S} hST hS s y => by
    by_cases hy : y ∈ f '' C
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [show carry T s (f x) = f (T s x) by
          show (if _ then _ else _) = _
          rw [if_pos (mem_image_of_mem f hx), hleft x (hCU hx)],
        hval hS s _ (hCU (hmem hST hS s x hx)), hST]
    · rw [show carry T s y = y from if_neg hy]
      exact if_neg hy
  refine ⟨
    { toFun := carry φ.toFun
      invFun := carry φ.invFun
      smooth := hsmooth φ.smooth φ.left_inv hout' hout
      smooth_inv := hsmooth φ.smooth_inv φ.right_inv hout hout'
      left_inv := hinvs φ.left_inv hout'
      right_inv := hinvs φ.right_inv hout
      map_zero := fun y => by
        by_cases hy : y ∈ f '' C
        · obtain ⟨x, hx, rfl⟩ := hy
          rw [hval hout 0 x (hCU hx), φ.map_zero]
        · exact if_neg hy }, fun s y hy => if_neg hy, fun s x hx => ⟨?_, hval hout s x hx⟩⟩
  by_cases hxC : x ∈ C
  · exact hCU (hmem φ.left_inv hout' s x hxC)
  · rw [hout s x hxC]; exact hx

end Canon.AmbientIsotopy

end
