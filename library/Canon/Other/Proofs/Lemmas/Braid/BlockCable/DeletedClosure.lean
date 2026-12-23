import Canon.Other.Proofs.Lemmas.Braid.BlockCable.DeletedBurau
import Canon.Other.Proofs.Lemmas.Braid.BlockCable.Projection

/-!
# Labelled closures with components deleted

If some components are deleted from a framed link with a labelled closed word, the word without
their strands is a labelled closure of the components that stay, with their framings.

## Main results

* `Canon.BraidGroup.IsLabelledClosure.exists_deletion`
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.BraidGroup

open BraidWord CableFormula LinkDiagram

variable {n : ℕ} {β : BraidGroup n} {F' : SpatialFramedLink}
  {c : Fin n → Fin F'.numComponents}

/-- Deleting components of a labelled closure leaves the labelled closure of a word of the braid
without their strands. -/
theorem IsLabelledClosure.exists_deletion (hc : IsLabelledClosure β F' c) (F : SpatialFramedLink)
    {ι : Fin F.numComponents → Fin F'.numComponents} (hι : Function.Injective ι)
    (hcurve : ∀ i, F'.curve (ι i) = F.curve i) (hframing : ∀ i, F'.framing (ι i) = F.framing i)
    (s : Fin n → ℕ) (hs₁ : ∀ p, s p ≤ 1) (hs : ∀ p, s p = 1 ↔ c p ∈ range ι) :
    ∃ w, ofWord w = β ∧ ∃ cV : Fin (∑ p, s p) → Fin F.numComponents,
      IsLabelledClosure (ofWord (w.blockCable s)) F cV ∧
        ∀ p (hp : s p = 1), ι (cV (keptPlace rfl hp)) = c p := by
  classical
  obtain ⟨w, hw, L, hg, strand, e, hproj, hf, ψ, h, hψ, hψf⟩ := hc
  refine ⟨w, hw, ?_⟩
  obtain ⟨hinj, hrange, hcr, hedge, hfree⟩ := id hproj
  let W : w.closureDiagram.Drawing L :=
    ⟨⟨hg, strand, hinj, hrange, fun c => (hcr c).1, fun c => (hcr c).2.1, fun c => (hcr c).2.2,
      hedge, hfree⟩, ((Finite.equivFin _).trans (finCongr hfree.symm)).symm⟩
  let q : Fin L.numComponents → ℕ := fun i => if e i ∈ range ι then 1 else 0
  have hq : ∀ p, q (e.symm (c p)) = s p := fun p => by
    have h₁ := hs₁ p
    have h₂ := hs p
    simp only [q, Equiv.apply_symm_apply]
    split_ifs with h₃
    · exact (h₂.2 h₃).symm
    · have h₄ : s p ≠ 1 := fun e₁ => h₃ (h₂.1 e₁)
      omega
  let j : w.closureDiagram.Component → ℕ := q ∘ W.componentEquiv
  have hj : ∀ i, j (W.componentEquiv.symm i) = q i := fun i => by simp [j]
  -- the components that stay
  let M : Link :=
    { numComponents := F.numComponents
      curve := fun k => L.curve (e.symm (ι k))
      smooth := fun _ => L.smooth _
      periodic := fun _ => L.periodic _
      deriv_ne_zero := fun _ => L.deriv_ne_zero _
      eq_imp := fun a b t t' hab =>
        ⟨hι (e.symm.injective (L.eq_imp _ _ t t' hab).1), (L.eq_imp _ _ t t' hab).2⟩ }
  have hmem : ∀ p : W.Parallels j, e p.1 ∈ range ι ∧ (p.2 : ℕ) = 0 := fun p => by
    have h₁ : (p.2 : ℕ) < q p.1 := p.2.isLt.trans_le (hj p.1).le
    simp only [q] at h₁
    split_ifs at h₁ with h₂
    · exact ⟨h₂, by omega⟩
    · omega
  let eM : W.Parallels j ≃ Fin M.numComponents :=
    { toFun := fun p => (hmem p).1.choose
      invFun := fun k => ⟨e.symm (ι k), ⟨0, by
        rw [hj]
        simp [q]⟩⟩
      left_inv := fun p => Drawing.parallels_ext (by
        show e.symm (ι _) = p.1
        rw [(hmem p).1.choose_spec, Equiv.symm_apply_apply]) (hmem p).2.symm
      right_inv := fun k => hι (by
        have hk : ∃ k', ι k' = e (e.symm (ι k)) := ⟨k, (e.apply_symm_apply _).symm⟩
        exact hk.choose_spec.trans (e.apply_symm_apply _)) }
  have hM : ∀ p, e.symm (ι (eM p)) = p.1 := fun p => by
    rw [show ι (eM p) = e p.1 from (hmem p).1.choose_spec, Equiv.symm_apply_apply]
  obtain ⟨ε, hvis⟩ := (W.eventually_exists_visits j).exists
  obtain ⟨V, hV⟩ := hvis M eM fun p => by
    show L.curve (e.symm (ι (eM p))) = _
    rw [hM]
    funext t
    simp [parallelCurve, (hmem p).2]
  obtain ⟨strand', hproj', hlab, -⟩ := exists_isProjectionVia_blockCable W hf (j := j) (s := s)
    (fun p => by rw [hj]; exact (hq p).symm) eM V hV
  refine ⟨_, ⟨_, rfl, M, V.generic, strand', Equiv.refl _, hproj', hlab, ψ,
    fun k => h (e.symm (ι k)), fun k t => ?_, fun k => ?_⟩, fun p hp => ?_⟩
  · show ψ.toFun 1 (L.curve (e.symm (ι k)) t) = F.curve k _
    refine (hψ (e.symm (ι k)) t).trans ?_
    exact congrArg (fun γ : ℝ → EuclideanSpace ℝ (Fin 3) => γ ((h (e.symm (ι k))).toFun t))
      ((congrArg F'.curve (e.apply_symm_apply (ι k))).trans (hcurve k))
  · have H : ∀ a, a = ι k →
        AreFramingsHomotopic (fun t => F'.curve a ((h (e.symm (ι k))).toFun t))
          (fun t => fderiv ℝ (ψ.toFun 1) (L.curve (e.symm (ι k)) t)
            (blackboardField (L.curve (e.symm (ι k))) t))
          (fun t => F'.framing a ((h (e.symm (ι k))).toFun t)) →
        AreFramingsHomotopic (fun t => F.curve k ((h (e.symm (ι k))).toFun t))
          (fun t => fderiv ℝ (ψ.toFun 1) (L.curve (e.symm (ι k)) t)
            (blackboardField (L.curve (e.symm (ι k))) t))
          (fun t => F.framing k ((h (e.symm (ι k))).toFun t)) := by
      rintro a rfl hH
      exact Eq.mp (congrArg₂ (fun γ v => AreFramingsHomotopic γ _ v)
        (funext fun t => congrFun (hcurve k) _) (funext fun t => congrFun (hframing k) _)) hH
    exact H _ (e.apply_symm_apply _) (hψf (e.symm (ι k)))
  · have hP : finSigmaFinEquiv ⟨p, ⟨0, by omega⟩⟩ = keptPlace (s := s) rfl hp := by
      refine Fin.ext ((eq_blockStart_add s _).trans ?_)
      rw [Equiv.symm_apply_apply]
      rfl
    show ι ((Equiv.refl _) (eM _)) = _
    rw [Equiv.refl_apply, ← hP, show ∀ x, ι (eM x) = e x.1 from fun x => (hmem x).1.choose_spec,
      Equiv.symm_apply_apply]
    exact e.apply_symm_apply _

end Canon.BraidGroup

end
