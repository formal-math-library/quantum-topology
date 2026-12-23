import Canon.Other.Proofs.HigherCategory.Bordism.PBord

/-!
# Properness and closedness of families of bordisms

Over the box, closedness together with boundedness gives properness, and properness gives
closedness back.
-/

open Set

namespace Canon.Bordism

variable {n l : ℕ}

instance : CompactSpace (TopologicalSimplex l) :=
  isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))

theorem isCompact_of_isClosed_of_bounded {B : Set ((Fin n → ℝ) × TopologicalSimplex l)}
    {M : Set (Point n l)} (hclosed : ∀ p ∈ closure M, timeParam p ∈ B → p ∈ M)
    (hbdd : Bornology.IsBounded ((fun p : Point n l ↦ p.1.1) '' M))
    {K : Set ((Fin n → ℝ) × TopologicalSimplex l)} (hK : IsCompact K) (hKB : K ⊆ B) :
    IsCompact (M ∩ timeParam ⁻¹' K) := by
  have hb := Bornology.forall_isBounded_image_eval_iff.2 hbdd
  choose C hC using fun j : ℕ ↦ (isBounded_iff_forall_norm_le.1 (hb j))
  have hC' : IsCompact ((Set.univ.pi fun j ↦ Metric.closedBall (0 : ℝ) (C j)) ×ˢ
      (Prod.fst '' K)) :=
    (isCompact_univ_pi fun j ↦ isCompact_closedBall _ _).prod (hK.image continuous_fst)
  refine (hC'.prod (hK.image continuous_snd)).of_isClosed_subset ?_ fun p hp ↦ ?_
  · refine isClosed_of_closure_subset fun p hp ↦ ?_
    have hpK : timeParam p ∈ K := closure_minimal (fun q hq ↦ hq.2)
      (hK.isClosed.preimage continuous_timeParam) hp
    exact ⟨hclosed p (closure_mono inter_subset_left hp) (hKB hpK), hpK⟩
  · refine ⟨⟨fun j _ ↦ ?_, ⟨_, hp.2, rfl⟩⟩, ⟨_, hp.2, rfl⟩⟩
    rw [mem_closedBall_zero_iff]
    exact hC j _ ⟨p.1.1, ⟨p, hp.1, rfl⟩, rfl⟩

end Canon.Bordism
