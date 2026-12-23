import Canon.Other.Proofs.Lemmas.CharacterVariety.GoldmanForm
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.SplittingImage
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Canon.Other.Proofs.Manifold.Casson.Heegaard

/-!
# Markings carried by homeomorphisms

An orientation-preserving homeomorphism carries a marked Heegaard splitting to a marked splitting
with the same words.

## Main results

* `Canon.HeegaardMarking.exists_image`
-/

noncomputable section

open Set Topology
open scoped Manifold

namespace Canon.HeegaardMarking

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) 1 N]
  {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N} {g : ℕ} {U V : Set M}

/-- An orientation-preserving homeomorphism carries a marking to a marking of the image splitting
with the same words. -/
theorem exists_image (m : HeegaardMarking o g U V) (h : M ≃ₜ N)
    (ho : IsTopologicallyOrientationPreserving o o' h) :
    ∃ m' : HeegaardMarking o' g (h '' U) (h '' V),
      m'.leftWord = m.leftWord ∧ m'.rightWord = m.rightWord := by
  let eS : ↥(U ∩ V) ≃ₜ ↥(h '' U ∩ h '' V) :=
    (h.image (U ∩ V)).trans (Homeomorph.setCongr (image_inter h.injective))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : FundamentalGroup ↥(U ∩ V) m.base ≃*
      FundamentalGroup ↥(h '' U ∩ h '' V) (eS m.base),
      ∀ z, ψ z = FundamentalGroup.map (eS : C(↥(U ∩ V), ↥(h '' U ∩ h '' V))) m.base z :=
    ⟨MulEquiv.ofBijective _ (fundamentalGroup_map_bijective_of_homeomorph eS m.base), fun _ => rfl⟩
  let iU : C(↥(U ∩ V), U) := ⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩
  let iV : C(↥(U ∩ V), V) := ⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩
  let jU : C(↥(h '' U ∩ h '' V), h '' U) :=
    ⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩
  let jV : C(↥(h '' U ∩ h '' V), h '' V) :=
    ⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩
  obtain ⟨ψU, hψU⟩ : ∃ ψU : FundamentalGroup U (iU m.base) ≃*
      FundamentalGroup (h '' U) (jU (eS m.base)),
      ∀ z, FundamentalGroup.map jU (eS m.base) (ψ z) = ψU (FundamentalGroup.map iU m.base z) := by
    refine ⟨MulEquiv.ofBijective _ (fundamentalGroup_map_bijective_of_homeomorph (h.image U)
      (iU m.base)), fun z => ?_⟩
    rw [hψ]
    induction z using Path.Homotopic.Quotient.ind with | mk γ => rfl
  obtain ⟨ψV, hψV⟩ : ∃ ψV : FundamentalGroup V (iV m.base) ≃*
      FundamentalGroup (h '' V) (jV (eS m.base)),
      ∀ z, FundamentalGroup.map jV (eS m.base) (ψ z) = ψV (FundamentalGroup.map iV m.base z) := by
    refine ⟨MulEquiv.ofBijective _ (fundamentalGroup_map_bijective_of_homeomorph (h.image V)
      (iV m.base)), fun z => ?_⟩
    rw [hψ]
    induction z using Path.Homotopic.Quotient.ind with | mk γ => rfl
  have hb : (h (m.base : M)) = (eS m.base : N) := rfl
  refine ⟨{
    splitting := m.splitting.image h
    base := eS m.base
    a := fun i => ψ (m.a i)
    b := fun i => ψ (m.b i)
    generators := m.generators.map (f := ψ.toMonoidHom) ψ.bijective
    crossing := fun i hi => ?_
    freeLeft := m.freeLeft.trans ψU
    freeRight := m.freeRight.trans ψV }, funext fun j => ?_, funext fun j => ?_⟩
  · obtain ⟨φ, p, q, hφ, hor, hU, hV, h0, hp, hq, hpi, hqi, hpq, hev⟩ := m.crossing i hi
    refine ⟨h ∘ φ, p.map eS.continuous, q.map eS.continuous, h.isOpenEmbedding.comp hφ,
      ho.homeomorph_comp hor, ?_, ?_, by rw [Function.comp_apply, h0, hb], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [preimage_comp, h.injective.preimage_image, hU]
    · rw [preimage_comp, h.injective.preimage_image, hV]
    · rw [hψ, ← hp]; rfl
    · rw [hψ, ← hq]; rfl
    · exact fun s hs t ht he => hpi hs ht (eS.injective he)
    · exact fun s hs t ht he => hqi hs ht (eS.injective he)
    · rw [show range (p.map eS.continuous) = eS '' range p from range_comp eS p,
        show range (q.map eS.continuous) = eS '' range q from range_comp eS q,
        ← image_inter eS.injective, hpq, image_singleton]
    · filter_upwards [hev] with t ⟨⟨s, hs, hs'⟩, ⟨s₁, hs₁, hs₁'⟩, ⟨r, hr, hr'⟩, r₁, hr₁, hr₁'⟩
      exact ⟨⟨s, hs, congrArg h hs'⟩, ⟨s₁, hs₁, congrArg h hs₁'⟩, ⟨r, hr, congrArg h hr'⟩,
        r₁, hr₁, congrArg h hr₁'⟩
  · obtain ⟨i, k⟩ := j
    fin_cases k
    · show (m.freeLeft.trans ψU).symm (FundamentalGroup.map jU (eS m.base) (ψ (m.a i))) =
        m.freeLeft.symm (FundamentalGroup.map iU m.base (m.a i))
      rw [hψU, MulEquiv.symm_trans_apply, MulEquiv.symm_apply_apply]
    · show (m.freeLeft.trans ψU).symm (FundamentalGroup.map jU (eS m.base) (ψ (m.b i))) =
        m.freeLeft.symm (FundamentalGroup.map iU m.base (m.b i))
      rw [hψU, MulEquiv.symm_trans_apply, MulEquiv.symm_apply_apply]
  · obtain ⟨i, k⟩ := j
    fin_cases k
    · show (m.freeRight.trans ψV).symm (FundamentalGroup.map jV (eS m.base) (ψ (m.a i))) =
        m.freeRight.symm (FundamentalGroup.map iV m.base (m.a i))
      rw [hψV, MulEquiv.symm_trans_apply, MulEquiv.symm_apply_apply]
    · show (m.freeRight.trans ψV).symm (FundamentalGroup.map jV (eS m.base) (ψ (m.b i))) =
        m.freeRight.symm (FundamentalGroup.map iV m.base (m.b i))
      rw [hψV, MulEquiv.symm_trans_apply, MulEquiv.symm_apply_apply]

end Canon.HeegaardMarking

end
