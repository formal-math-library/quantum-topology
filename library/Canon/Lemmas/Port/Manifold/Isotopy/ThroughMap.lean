import Canon.Lemmas.Port.Notions.Manifold.Isotopy
import Mathlib.Topology.Maps.Basic

/-!
# Isotopies pushed along a map

An isotopy of `X` supported in a compact set `K` descends along a map `j : X → Y` that is
injective on `K` up to fixed points, to an isotopy of `Y` that is the identity outside the image
of `K`, when the points of `K` lying over the frontier of the image are fixed.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Port

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

/-- The map descended from one slice: through `j` on the image of `K`, the identity elsewhere. -/
def descendThrough (j : X → Y) (K : Set X) (Φ : I × X → I × X) (p : I × Y) : I × Y :=
  haveI := Classical.propDecidable
  if h : p.2 ∈ j '' K then (p.1, j (Φ (p.1, h.choose)).2) else p

omit [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] in
lemma descendThrough_apply {j : X → Y} {K : Set X} {Φ : I × X → I × X}
    (hinj : ∀ k ∈ K, ∀ k' ∈ K, j k = j k' → k = k' ∨
      ∀ τ, Φ (τ, k) = (τ, k) ∧ Φ (τ, k') = (τ, k'))
    (τ : I) {k : X} (hk : k ∈ K) :
    descendThrough j K Φ (τ, j k) = (τ, j (Φ (τ, k)).2) := by
  have h : j k ∈ j '' K := mem_image_of_mem j hk
  rw [descendThrough, dif_pos h]
  obtain ⟨hc, he⟩ := h.choose_spec
  rcases hinj _ hc k hk he with e | e
  · simp only [e]
  · simp only [(e τ).1, (e τ).2, he]

/-- The descended maps of a supported family are continuous. -/
theorem continuous_descendThrough {j : X → Y} (hj : Continuous j) {K : Set X} (hK : IsCompact K)
    {Φ : I × X → I × X} (hΦ : Continuous Φ)
    (hinj : ∀ k ∈ K, ∀ k' ∈ K, j k = j k' → k = k' ∨
      ∀ τ, Φ (τ, k) = (τ, k) ∧ Φ (τ, k') = (τ, k'))
    (hfr : ∀ k ∈ K, j k ∈ closure (j '' K)ᶜ → ∀ τ, Φ (τ, k) = (τ, k)) :
    Continuous (descendThrough j K Φ) := by
  set J : Set (I × Y) := univ ×ˢ (j '' K)
  set C : Set (I × Y) := univ ×ˢ closure (j '' K)ᶜ
  have hJC : J ∪ C = univ := eq_univ_of_forall fun p => (em (p.2 ∈ j '' K)).imp
    (fun h => ⟨trivial, h⟩) fun h => ⟨trivial, subset_closure h⟩
  rw [← continuousOn_univ, ← hJC]
  refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr fun p hp => ?_)
    (isClosed_univ.prod (hK.image hj).isClosed) (isClosed_univ.prod isClosed_closure)
  · have hcK : IsCompact ((univ : Set I) ×ˢ K) := isCompact_univ.prod hK
    refine continuousOn_iff_isClosed.2 fun A hA => ?_
    set m : I × X → I × Y := fun p => (p.1, j p.2)
    set G : I × X → I × Y := fun p => (p.1, j (Φ p).2)
    refine ⟨m '' ((univ ×ˢ K) ∩ G ⁻¹' A),
      ((hcK.inter_right (hA.preimage (by fun_prop))).image (by fun_prop)).isClosed, ?_⟩
    ext ⟨τ, y⟩
    constructor
    · rintro ⟨hy, ⟨-, k, hk, rfl⟩⟩
      rw [mem_preimage, descendThrough_apply hinj τ hk] at hy
      exact ⟨⟨(τ, k), ⟨⟨trivial, hk⟩, hy⟩, rfl⟩, trivial, mem_image_of_mem j hk⟩
    · rintro ⟨⟨⟨τ', k⟩, ⟨⟨-, hk⟩, hy⟩, e⟩, hJ⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      refine ⟨?_, hJ⟩
      rw [mem_preimage, descendThrough_apply hinj τ' hk]
      exact hy
  · obtain ⟨τ, y⟩ := p
    by_cases hy : y ∈ j '' K
    · obtain ⟨k, hk, rfl⟩ := hy
      rw [descendThrough_apply hinj τ hk, hfr k hk hp.2 τ]
      rfl
    · exact dif_neg hy

/-- **An isotopy supported in a compact set descends along a map.** -/
theorem exists_isotopy_through_map {j : X → Y} (hj : Continuous j) {K : Set X} (hK : IsCompact K)
    (Φ : I × X ≃ₜ I × X) (hfst : ∀ p, (Φ p).1 = p.1) (h0 : ∀ x, Φ (0, x) = (0, x))
    (hout : ∀ p, p.2 ∉ K → Φ p = p)
    (hinj : ∀ k ∈ K, ∀ k' ∈ K, j k = j k' → k = k' ∨
      ∀ τ, Φ (τ, k) = (τ, k) ∧ Φ (τ, k') = (τ, k'))
    (hfr : ∀ k ∈ K, j k ∈ closure (j '' K)ᶜ → ∀ τ, Φ (τ, k) = (τ, k)) :
    ∃ ψ : Y ≃ₜ Y, AreIsotopic (Homeomorph.refl Y) ψ ∧
      (∀ k ∈ K, ψ (j k) = j (Φ (1, k)).2) ∧ ∀ y, y ∉ j '' K → ψ y = y := by
  have hmem : ∀ τ, ∀ k ∈ K, (Φ (τ, k)).2 ∈ K := fun τ k hk => by
    by_contra h
    have := congrArg Prod.snd (Φ.injective (hout _ h) : Φ (τ, k) = (τ, k))
    exact h (this.symm ▸ hk)
  have hfix : ∀ {τ k}, Φ (τ, k) = (τ, k) → Φ.symm (τ, k) = (τ, k) := fun h =>
    Φ.symm_apply_eq.2 h.symm
  have hinj' : ∀ k ∈ K, ∀ k' ∈ K, j k = j k' → k = k' ∨
      ∀ τ, Φ.symm (τ, k) = (τ, k) ∧ Φ.symm (τ, k') = (τ, k') := fun k hk k' hk' e =>
    (hinj k hk k' hk' e).imp id fun h τ => ⟨hfix (h τ).1, hfix (h τ).2⟩
  have hfst' : ∀ p, (Φ.symm p).1 = p.1 := fun p => by
    conv_rhs => rw [← Φ.apply_symm_apply p, hfst]
  have hmem' : ∀ τ, ∀ k ∈ K, (Φ.symm (τ, k)).2 ∈ K := fun τ k hk => by
    by_contra h
    have := hout _ h
    rw [Φ.apply_symm_apply] at this
    exact h (by rwa [← this])
  have hinv : ∀ {Φ Ψ : I × X → I × X},
      (∀ k ∈ K, ∀ k' ∈ K, j k = j k' → k = k' ∨
        ∀ τ, Φ (τ, k) = (τ, k) ∧ Φ (τ, k') = (τ, k')) →
      (∀ k ∈ K, ∀ k' ∈ K, j k = j k' → k = k' ∨
        ∀ τ, Ψ (τ, k) = (τ, k) ∧ Ψ (τ, k') = (τ, k')) →
      (∀ τ, ∀ k ∈ K, (Φ (τ, k)).2 ∈ K) → (∀ p, (Φ p).1 = p.1) → LeftInverse Ψ Φ →
      LeftInverse (descendThrough j K Ψ) (descendThrough j K Φ) := by
    intro Φ Ψ hiΦ hiΨ hm hf hΨΦ p
    obtain ⟨τ, y⟩ := p
    by_cases hy : y ∈ j '' K
    · obtain ⟨k, hk, rfl⟩ := hy
      rw [descendThrough_apply hiΦ τ hk, descendThrough_apply hiΨ τ (hm τ k hk)]
      have : (τ, (Φ (τ, k)).2) = Φ (τ, k) := Prod.ext (hf (τ, k)).symm rfl
      rw [this, hΨΦ]
    · have h : descendThrough j K Φ (τ, y) = (τ, y) := dif_neg hy
      rw [h]
      exact dif_neg hy
  let F : I × Y ≃ₜ I × Y :=
    { toFun := descendThrough j K Φ
      invFun := descendThrough j K Φ.symm
      left_inv := hinv hinj hinj' hmem hfst Φ.symm_apply_apply
      right_inv := hinv hinj' hinj hmem' hfst' Φ.apply_symm_apply
      continuous_toFun := continuous_descendThrough hj hK Φ.continuous hinj hfr
      continuous_invFun := continuous_descendThrough hj hK Φ.symm.continuous hinj'
        fun k hk h τ => hfix (hfr k hk h τ) }
  have hF : ∀ p, (F p).1 = p.1 := fun p => by
    show (descendThrough j K Φ p).1 = p.1
    unfold descendThrough
    split <;> rfl
  have hF' : ∀ p, (F.symm p).1 = p.1 := fun p => by
    conv_rhs => rw [← F.apply_symm_apply p, hF]
  have h1 : ∀ y, F (1, y) = (1, (F (1, y)).2) := fun y => Prod.ext (hF _) rfl
  let ψ : Y ≃ₜ Y :=
    { toFun := fun y => (F (1, y)).2
      invFun := fun y => (F.symm (1, y)).2
      left_inv := fun y => by
        show (F.symm (1, (F (1, y)).2)).2 = y
        rw [← h1, F.symm_apply_apply]
      right_inv := fun y => by
        show (F (1, (F.symm (1, y)).2)).2 = y
        rw [show ((1 : I), (F.symm (1, y)).2) = F.symm (1, y) from Prod.ext (hF' (1, y)).symm rfl,
          F.apply_symm_apply] }
  refine ⟨ψ, ⟨F, hF, fun y => ?_, h1⟩, fun k hk => ?_, fun y hy => ?_⟩
  · show descendThrough j K Φ (0, y) = (0, y)
    by_cases hy : y ∈ j '' K
    · obtain ⟨k, hk, rfl⟩ := hy
      rw [descendThrough_apply hinj 0 hk, h0]
    · exact dif_neg hy
  · show (descendThrough j K Φ (1, j k)).2 = _
    rw [descendThrough_apply hinj 1 hk]
  · show (descendThrough j K Φ (1, y)).2 = y
    rw [show descendThrough j K Φ (1, y) = (1, y) from dif_neg hy]

end Port

end
