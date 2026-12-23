import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior
import Canon.Other.Proofs.Manifold.DehnFilling

/-!
# Open gluings are Dehn surgeries

Let the complement of a knot be glued to an open solid torus along punctured tubes by a
homeomorphism `A` of the torus, radius by radius. Cut along the tori of radius one this is Dehn
surgery on the closed unit tube, along the slope of the image of the meridian under `A`.

## Main results

* `Canon.isDehnSurgery_of_openGluing`
-/

noncomputable section

open Topology Set

namespace Canon

/-- An open gluing by a homeomorphism of the torus is Dehn surgery along the image of the
meridian. -/
theorem isDehnSurgery_of_openGluing {M N : Type*} [TopologicalSpace M] [CompactSpace M]
    [TopologicalSpace N] [T2Space N] {K : Set M} {τ : Circle × ℂ → M} {σ : Circle × ℂ → N}
    {ψ : M → N} (hτ : IsOpenEmbedding τ) (hK : (range fun z : Circle => τ (z, 0)) = K)
    (hσ : IsOpenEmbedding σ) (hψ : ContinuousOn ψ Kᶜ) (hinj : InjOn ψ Kᶜ)
    (himage : ψ '' Kᶜ = (range fun z : Circle => σ (z, 0))ᶜ) (A : Torus ≃ₜ Torus)
    (hA : ∀ (t : Torus) (r : ℝ), 0 < r →
      σ (t.1, (r : ℂ) * t.2) = ψ (τ ((A t).1, (r : ℂ) * (A t).2)))
    {s : Slope} (hs : s.IsRepresentedBy (A '' SolidTorus.meridian)) :
    IsDehnSurgery (fun p : SolidTorus => τ (p.1, p.2)) s N := by
  set τ' : SolidTorus → M := fun p => τ (p.1, p.2)
  have ht : IsTube τ' := ⟨τ, hτ, fun _ => rfl⟩
  set σ' : SolidTorus → N := fun p => σ (p.1, p.2)
  have hσ' : IsEmbedding σ' := IsTube.isEmbedding ⟨σ, hσ, fun _ => rfl⟩
  have hext : ∀ p ∈ knotExterior τ', p ∉ K := fun p hp h =>
    IsTube.notMem_tubeCore_of_mem_knotExterior hp (hK ▸ h :)
  have hoff : ∀ {p : Circle × ℂ}, p.2 ≠ 0 → τ p ∉ K := fun {p} hp h => by
    rw [← hK] at h
    obtain ⟨z, hz⟩ := h
    exact hp (congrArg Prod.snd (hτ.injective hz)).symm
  have hglue : ∀ t : Torus, ψ (τ' (SolidTorus.boundaryMap (A t))) =
      σ' (SolidTorus.boundaryMap t) := fun t => by
    have h := hA t 1 one_pos
    simp only [Complex.ofReal_one, one_mul] at h
    exact h.symm
  -- a point of the punctured new torus comes from the punctured old tube at the same radius
  have hpol : ∀ q : SolidTorus, (q.2 : ℂ) ≠ 0 → ∃ t : Torus,
      σ' q = ψ (τ ((A t).1, (‖(q.2 : ℂ)‖ : ℂ) * (A t).2)) ∧ (q.2 : ℂ) = ‖(q.2 : ℂ)‖ * t.2 :=
    fun q hq => by
      have e : (q.2 : ℂ) = ‖(q.2 : ℂ)‖ * (Circle.exp (q.2 : ℂ).arg : Circle) := by
        rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
      refine ⟨(q.1, Circle.exp (q.2 : ℂ).arg), ?_, e⟩
      rw [← hA _ _ (norm_pos_iff.2 hq)]
      exact congrArg (fun x => σ (q.1, x)) e
  have : CompactSpace ↥(knotExterior τ') :=
    isCompact_iff_compactSpace.1 ht.isClosed_knotExterior.isCompact
  let j : ↥(knotExterior τ') → N := fun p => ψ p
  have hj : Continuous j := hψ.comp_continuous continuous_subtype_val fun p => hext _ p.2
  have hji : Function.Injective j := fun p q e =>
    Subtype.ext (hinj (hext _ p.2) (hext _ q.2) e)
  refine ⟨ht.isTubeFamily, j, fun _ => σ', ?_⟩
  refine
    { isEmbedding := fun _ => ?_
      isClosedEmbedding := hj.isClosedEmbedding hji
      isClosedEmbedding_solidTorus := fun _ => hσ'.continuous.isClosedEmbedding hσ'.injective
      disjoint := fun i k hik => absurd (Subsingleton.elim i k) hik
      union_eq_univ := Set.eq_univ_of_forall fun y => ?_
      inter_eq := fun _ => ?_
      image_torus := fun _ => ?_
      meridian_slope := fun _ => ?_ }
  · exact IsEmbedding.of_comp ((ht.isEmbedding.continuous.comp
      SolidTorus.continuous_boundaryMap).subtype_mk _) continuous_subtype_val
      (ht.isEmbedding.comp (SolidTorus.continuous_boundaryMap.isClosedEmbedding
        SolidTorus.boundaryMap_injective).isEmbedding)
  · rw [iUnion_const]
    by_cases hy : y ∈ range fun z : Circle => σ (z, 0)
    · obtain ⟨z, rfl⟩ := hy
      exact Or.inr ⟨SolidTorus.core z, rfl⟩
    · obtain ⟨p, hp, rfl⟩ : y ∈ ψ '' Kᶜ := by rw [himage]; exact hy
      by_cases hpe : p ∈ knotExterior τ'
      · exact Or.inl ⟨⟨p, hpe⟩, rfl⟩
      · simp only [tubeExterior, iUnion_const, mem_compl_iff, not_not] at hpe
        obtain ⟨q, hqo, rfl⟩ := hpe
        have hq : (q.2 : ℂ) ≠ 0 := fun e => hp (hK ▸ ⟨q.1, by simp [τ', e]⟩)
        have e : (q.2 : ℂ) = ‖(q.2 : ℂ)‖ * (Circle.exp (q.2 : ℂ).arg : Circle) := by
          rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
        set t := A.symm (q.1, Circle.exp (q.2 : ℂ).arg)
        refine Or.inr ⟨(t.1, ⟨(‖(q.2 : ℂ)‖ : ℂ) * t.2, mem_closedBall_zero_iff.2 ?_⟩), ?_⟩
        · simpa [Circle.norm_coe] using mem_closedBall_zero_iff.1 q.2.2
        · refine (hA t _ (norm_pos_iff.2 hq)).trans ?_
          simp only [t, A.apply_symm_apply]
          exact congrArg (fun x => ψ (τ (q.1, x))) e.symm
  · ext y
    constructor
    · rintro ⟨⟨p, rfl⟩, q, hq⟩
      rcases (openPart_union_range_boundaryMap ▸ mem_univ q :
        q ∈ SolidTorus.openPart ∪ range SolidTorus.boundaryMap) with hqo | hqb
      · exfalso
        by_cases hq0 : (q.2 : ℂ) = 0
        · have : j p ∈ ψ '' Kᶜ := ⟨_, hext _ p.2, rfl⟩
          rw [himage] at this
          exact this ⟨q.1, by rw [← hq]; simp [σ', hq0]⟩
        · obtain ⟨t, ht', -⟩ := hpol q hq0
          have hn : ‖(q.2 : ℂ)‖ < 1 := hqo
          have hz : τ ((A t).1, (‖(q.2 : ℂ)‖ : ℂ) * (A t).2) ∉ K :=
            hoff (mul_ne_zero (by simpa using hq0) (Circle.coe_ne_zero _))
          have hmem := p.2
          rw [← hinj hz (hext _ p.2) (ht'.symm.trans hq)] at hmem
          simp only [tubeExterior, iUnion_const, mem_compl_iff] at hmem
          refine hmem ⟨((A t).1, ⟨_, mem_closedBall_zero_iff.2 ?_⟩), ?_, rfl⟩
          · simpa [Circle.norm_coe] using hn.le
          · show ‖(_ : ℂ)‖ < 1
            simpa [Circle.norm_coe] using hn
      · exact ⟨q, hqb, hq⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨⟨ht.isTubeFamily.boundaryTorus () (A t), hglue t⟩, mem_range_self _⟩
  · rw [← range_comp, SolidTorus.boundary, ← range_comp]
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨A.symm t, by
        have h := hglue (A.symm t)
        rw [A.apply_symm_apply] at h
        exact h.symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨A t, hglue t⟩
  · convert hs using 1
    ext x
    simp only [mem_preimage, mem_image, Function.comp_apply]
    constructor
    · rintro ⟨u, hu, e⟩
      refine ⟨A.symm x, ?_, A.apply_symm_apply x⟩
      have h := hglue (A.symm x)
      rw [A.apply_symm_apply] at h
      have e' := SolidTorus.boundaryMap_injective (hσ'.injective (e.trans h))
      exact e' ▸ hu
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, (hglue u).symm⟩

end Canon

end
