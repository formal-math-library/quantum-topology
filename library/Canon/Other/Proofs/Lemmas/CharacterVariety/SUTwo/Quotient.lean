import Canon.Other.Proofs.Lemmas.CharacterVariety.SUTwo.Slice

/-!
# The topology of the space of classes of representations in `SU(2)`

The projection to classes is open, and a continuous family of representations over a compact set
sends closed sets to closed sets, so where it is injective it is an embedding.
-/

noncomputable section

open Matrix Filter
open scoped Topology ContDiff

namespace Canon.CharacterVariety

variable {π : Type*} [Group π]

theorem continuous_irreducible_eval (x : π) :
    Continuous fun ρ : IrreducibleSUTwoRep π => ρ.1 x :=
  (continuous_apply x).comp continuous_induced_dom

theorem continuous_mk : Continuous (SUTwoCharacterSpace.mk (π := π)) :=
  continuous_quotient_mk'

/-- Conjugating an irreducible representation. -/
def conjRep (k : specialUnitaryGroup (Fin 2) ℂ) (ρ : IrreducibleSUTwoRep π) :
    IrreducibleSUTwoRep π :=
  ⟨(MulAut.conj k).toMonoidHom.comp ρ.1, by
    obtain ⟨x, y, hxy⟩ := (isIrreducible_iff_exists_not_commute ρ.1).1 ρ.2
    refine (isIrreducible_iff_exists_not_commute _).2 ⟨x, y, fun h => hxy ?_⟩
    have h' : k * ρ.1 x * k⁻¹ * (k * ρ.1 y * k⁻¹) = k * ρ.1 y * k⁻¹ * (k * ρ.1 x * k⁻¹) := h
    simp only [conj_mul, mul_left_cancel_iff, mul_right_cancel_iff] at h'
    exact h'⟩

theorem continuous_conjRep (k : specialUnitaryGroup (Fin 2) ℂ) :
    Continuous (conjRep (π := π) k) :=
  continuous_induced_rng.2 (continuous_pi fun x =>
    (continuous_const.mul (continuous_irreducible_eval x)).mul continuous_const)

theorem mk_eq_mk_iff {ρ σ : IrreducibleSUTwoRep π} :
    SUTwoCharacterSpace.mk ρ = SUTwoCharacterSpace.mk σ ↔
      ∃ k : specialUnitaryGroup (Fin 2) ℂ, ∀ x, σ.1 x = k * ρ.1 x * k⁻¹ :=
  Quotient.eq

theorem mk_conjRep (k : specialUnitaryGroup (Fin 2) ℂ) (ρ : IrreducibleSUTwoRep π) :
    SUTwoCharacterSpace.mk (conjRep k ρ) = SUTwoCharacterSpace.mk ρ :=
  (mk_eq_mk_iff.2 ⟨k, fun _ => rfl⟩).symm

/-- The projection to classes is open. -/
theorem isOpenMap_mk : IsOpenMap (SUTwoCharacterSpace.mk (π := π)) := fun s hs => by
  refine (isQuotientMap_quotient_mk'.isOpen_preimage (s := SUTwoCharacterSpace.mk '' s)).1 ?_
  have e : SUTwoCharacterSpace.mk ⁻¹' (SUTwoCharacterSpace.mk '' s) =
      ⋃ k : specialUnitaryGroup (Fin 2) ℂ, conjRep (π := π) k ⁻¹' s := by
    ext σ
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨ρ, hρ, h⟩
      obtain ⟨k, hk⟩ := mk_eq_mk_iff.1 h.symm
      refine ⟨k, ?_⟩
      rwa [show conjRep k σ = ρ from Subtype.ext (MonoidHom.ext fun x => (hk x).symm)]
    · rintro ⟨k, hk⟩
      exact ⟨_, hk, mk_conjRep k σ⟩
  exact e ▸ isOpen_iUnion fun k => hs.preimage (continuous_conjRep k)

/-- A continuous family of representations sends compact sets of parameters to closed sets of
classes. -/
theorem isClosed_image_mk {T : Type*} [TopologicalSpace T] {φ : T → IrreducibleSUTwoRep π}
    {K : Set T} (hK : IsCompact K) (hφ : ∀ x, ContinuousOn (fun t => (φ t).1 x) K) :
    IsClosed ((fun t => SUTwoCharacterSpace.mk (φ t)) '' K) := by
  have := compactSpace_suTwo
  have := isCompact_iff_compactSpace.1 hK
  let Y := K × specialUnitaryGroup (Fin 2) ℂ
  have hc : IsClosed {q : IrreducibleSUTwoRep π × Y |
      ∀ x, q.1.1 x = q.2.2 * (φ q.2.1).1 x * q.2.2⁻¹} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun x => ?_
    have hk : Continuous fun q : IrreducibleSUTwoRep π × Y => (φ q.2.1).1 x :=
      ((hφ x).domRestrict).comp (continuous_fst.comp continuous_snd)
    have hs : Continuous fun q : IrreducibleSUTwoRep π × Y => q.2.2 :=
      continuous_snd.comp continuous_snd
    have hi : Continuous fun q : IrreducibleSUTwoRep π × Y =>
        (q.2.2⁻¹ : specialUnitaryGroup (Fin 2) ℂ) :=
      Continuous.subtype_mk (starCLM.continuous.comp (continuous_subtype_val.comp hs)) _
    exact isClosed_eq ((continuous_irreducible_eval x).comp continuous_fst)
      ((hs.mul hk).mul hi)
  refine (isQuotientMap_quotient_mk'.isClosed_preimage
    (s := (fun t => SUTwoCharacterSpace.mk (φ t)) '' K)).1 ?_
  convert isClosedMap_fst_of_compactSpace _ hc using 1
  ext σ
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨k, hk⟩ := mk_eq_mk_iff.1 (h : SUTwoCharacterSpace.mk (φ t) = SUTwoCharacterSpace.mk σ)
    exact ⟨(σ, ⟨t, ht⟩, k), hk, rfl⟩
  · rintro ⟨⟨τ, ⟨t, ht⟩, k⟩, hq, rfl⟩
    exact ⟨t, ht, mk_eq_mk_iff.2 ⟨k, hq⟩⟩

variable {n : ℕ} {U : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → IrreducibleSUTwoRep π}

theorem IsClassParametrisation.continuousOn_eval (h : IsClassParametrisation U φ) (x : π) :
    ContinuousOn (fun t => (φ t).1 x) U :=
  Topology.IsInducing.subtypeVal.continuousOn_iff.2
    (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (h.contDiffOn x i j).continuousOn)

theorem IsClassParametrisation.continuousOn_mk (h : IsClassParametrisation U φ) :
    ContinuousOn (fun t => SUTwoCharacterSpace.mk (φ t)) U :=
  continuous_mk.comp_continuousOn
    ((Topology.IsInducing.induced _).continuousOn_iff.2 (continuousOn_pi.2 h.continuousOn_eval))

theorem IsClassParametrisation.mono (h : IsClassParametrisation U φ) {V : Set (Fin n → ℝ)}
    (hV : IsOpen V) (hVU : V ⊆ U) : IsClassParametrisation V φ :=
  ⟨hV, fun x i j => (h.contDiffOn x i j).mono hVU, h.injOn.mono hVU⟩

end Canon.CharacterVariety

end
