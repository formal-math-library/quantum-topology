/-
Flat strips glued to thick surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.ComplexMaps
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.OffEnds
import Canon.Lemmas.StatementNotions.OpenModuli.MarkedEnds
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Cover
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.LongStrips

/-!
# Flat strips glued to thick surfaces

Thick surfaces can be pulled away from their ends, by factors that vary in a family. So flat strips
of variable length that are glued to a thick surface do not change it up to smooth isomorphism.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.IsFlatStrip`

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsThick.exists_pull`
* `StatementNotions.OpenModuli.SurfaceFamily.IsThick.exists_isIso_of_outgoing`
* `StatementNotions.OpenModuli.SurfaceFamily.IsThick.exists_isIso_of_incoming`
-/

open ChainFactorization Set Filter Function Topology Manifold TopologicalSpace OpenClosedTFT
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- The half-plane can be pulled radially away from the half-disc of radius `1`: the points that
stay in the half-disc of radius `r` are multiplied by `1 + q²`, and nothing beyond the radius `s`
moves. -/
theorem exists_radialPull {n : ℕ} {q : ExtendedSimplex n → ℝ} (hq : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ q)
    {r s : ℝ} (hr : 1 < r) (hrs : r < s) :
    ∃ H : ExtendedSimplex n → EuclideanHalfSpace 2 → EuclideanHalfSpace 2, IsEmbeddingFamily H ∧
      (∀ b z, 1 < ‖z.1‖ → ∃ c : ℝ, 1 ≤ c ∧ (H b z).1 = c • z.1) ∧
      (∀ b z w, 1 < ‖z.1‖ → s ≤ ‖w.1‖ → (H b z = w ↔ z = w)) ∧
      (∀ b z w, 1 < ‖z.1‖ → ‖w.1‖ ≤ r → (H b z = w ↔ w.1 = (1 + q b ^ 2) • z.1)) ∧
      ∀ b w, 1 + q b ^ 2 < ‖w.1‖ → ∃ z, 1 < ‖z.1‖ ∧ H b z = w := by
  have hd : 0 < s - r := sub_pos.2 hrs
  let σ : ℝ → ℝ := fun t => Real.smoothTransition ((t - r) / (s - r))
  let τ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1)
  have hσ1 : ∀ t, σ t ≤ 1 := fun t => Real.smoothTransition.le_one _
  have hσ0 : ∀ t, 0 ≤ σ t := fun t => Real.smoothTransition.nonneg _
  have hσr : ∀ t ≤ r, σ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
  have hσs : ∀ t, s ≤ t → σ t = 1 := fun t ht => Real.smoothTransition.one_of_one_le
    ((one_le_div hd).2 (by linarith))
  obtain ⟨G, hG, hGs, hG'⟩ := exists_radialFamily (σ := σ)
    (Real.smoothTransition.contDiff.comp (by fun_prop))
    (fun t t' h => Real.smoothTransition.monotone (by gcongr)) (one_pos.trans hr) hσr hq
  obtain ⟨M, hM, hMs, hM'⟩ := exists_radialFamily (σ := τ)
    (Real.smoothTransition.contDiff.comp (by fun_prop))
    (fun t t' h => Real.smoothTransition.monotone (by linarith)) (a := 1 / 2) (by norm_num)
    (fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith)) hq
  obtain ⟨H, hH, hH'⟩ := hG.exists_lift hM fun b x => hGs b _
  have hl : ∀ b, 0 < 1 + q b ^ 2 := fun b => by positivity
  have hM1 : ∀ b z, 1 < ‖z.1‖ → (M b z).1 = (1 + q b ^ 2) • z.1 := fun b z hz => by
    rw [hM', show τ ‖z.1‖ = 1 from Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  have key : ∀ b z w, H b z = w ↔ (M b z).1 = (G b w).1 := fun b z w =>
    ⟨fun h => by rw [← h, hH'], fun h => hG.injective b ((hH' b z).trans (Subtype.ext h))⟩
  refine ⟨H, hH, fun b z hz => ?_, fun b z w hz hw => ?_, fun b z w hz hw => ?_, fun b w hw => ?_⟩
  · have h := (key b z _).1 rfl
    have h0 : 0 < 1 + q b ^ 2 * σ ‖(H b z).1‖ := by
      have := hσ0 ‖(H b z).1‖
      positivity
    refine ⟨(1 + q b ^ 2 * σ ‖(H b z).1‖)⁻¹ * (1 + q b ^ 2), ?_, ?_⟩
    · rw [le_inv_mul_iff₀ h0, mul_one]
      gcongr
      exact mul_le_of_le_one_right (sq_nonneg _) (hσ1 _)
    · rw [mul_smul, ← hM1 b z hz, h, hG', inv_smul_smul₀ h0.ne']
  · rw [key, hM1 b z hz, hG', hσs _ hw, mul_one, smul_right_inj (hl b).ne', Subtype.ext_iff]
  · rw [key, hM1 b z hz, hG', hσr _ hw, mul_zero, add_zero, one_smul, eq_comm]
  · obtain ⟨z, hz⟩ := hMs b (G b w)
    refine ⟨z, not_le.1 fun h => hw.not_ge ?_, (key b z w).2 (congrArg Subtype.val hz)⟩
    have h1 := congrArg (fun z : EuclideanHalfSpace 2 => ‖z.1‖) hz
    simp only [hM', hG', norm_smul] at h1
    have h2 : 0 ≤ τ ‖z.1‖ := Real.smoothTransition.nonneg _
    have h3 : τ ‖z.1‖ ≤ 1 := Real.smoothTransition.le_one _
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by have := hσ0 ‖w.1‖; positivity)]
      at h1
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (q b)) (hσ0 ‖w.1‖)) (norm_nonneg w.1),
      mul_le_mul_of_nonneg_left h3 (sq_nonneg (q b)), mul_nonneg (sq_nonneg (q b)) h2,
      norm_nonneg z.1]

/-- The points of an annulus in the half-plane that lie on one ray are connected. -/
theorem isPreconnected_ray {r R : ℝ} (hr : 0 < r) {z : EuclideanHalfSpace 2} (hz : z.1 ≠ 0) :
    IsPreconnected {w : EuclideanHalfSpace 2 |
      (r < ‖w.1‖ ∧ ‖w.1‖ < R) ∧ ∃ t : ℝ, 0 < t ∧ w.1 = t • z.1} := by
  have hz' := norm_pos_iff.2 hz
  let γ : ℝ → EuclideanHalfSpace 2 := fun t => ⟨max t 0 • z.1, mul_nonneg (le_max_right _ _) z.2⟩
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  convert isPreconnected_Ioo (a := r / ‖z.1‖) (b := R / ‖z.1‖) |>.image γ hγ.continuousOn
  ext w
  constructor
  · rintro ⟨⟨h1, h2⟩, t, ht, h⟩
    rw [h, norm_smul, Real.norm_of_nonneg ht.le] at h1 h2
    exact ⟨t, ⟨(div_lt_iff₀ hz').2 h1, (lt_div_iff₀ hz').2 h2⟩, Subtype.ext (by
      rw [h, show (γ t).1 = max t 0 • z.1 from rfl, max_eq_left ht.le])⟩
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    have ht : 0 < t := (div_pos hr hz').trans h1
    have h : (γ t).1 = t • z.1 := by rw [show (γ t).1 = max t 0 • z.1 from rfl, max_eq_left ht.le]
    refine ⟨?_, t, ht, h⟩
    rw [h, norm_smul, Real.norm_of_nonneg ht.le]
    exact ⟨(div_lt_iff₀ hz').1 h1, (lt_div_iff₀ hz').1 h2⟩

section Implant

variable {n : ℕ} {κ : Type*} {M N : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace 2) N]

/-- Families of embeddings of disjoint open pieces of a surface in themselves that are the identity
outside a closed part of the surface are restrictions of a family of embeddings of the surface. -/
theorem IsEmbeddingFamily.exists_implant {c : κ → N → M}
    (hc : ∀ k, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (c k))
    (hi : ∀ k l z w, c k z = c l w → k = l ∧ z = w) {A : Set N}
    (hA : IsClosed (⋃ k, c k '' A)) {H : κ → ExtendedSimplex n → N → N}
    (hH : ∀ k, IsEmbeddingFamily (H k)) (hHA : ∀ k b, ∀ z ∉ A, H k b z = z) :
    ∃ f : ExtendedSimplex n → M → M, IsEmbeddingFamily f ∧ (∀ k b z, f b (c k z) = c k (H k b z)) ∧
      ∀ b, ∀ x ∉ ⋃ k, c k '' A, f b x = x := by
  classical
  have key : ∀ b x, ∃ y, (∀ k z, c k z = x → c k (H k b z) = y) ∧
      (x ∉ ⋃ k, c k '' A → y = x) := fun b x => by
    by_cases h : ∃ k z, c k z = x
    · obtain ⟨k, z, rfl⟩ := h
      refine ⟨c k (H k b z), fun l w hw => ?_, fun h => ?_⟩
      · obtain ⟨rfl, rfl⟩ := hi _ _ _ _ hw
        rfl
      · rw [hHA k b z fun hz => h (mem_iUnion.2 ⟨k, z, hz, rfl⟩)]
    · exact ⟨x, fun k z hz => (h ⟨k, z, hz⟩).elim, fun _ => rfl⟩
  choose f hf hf' using key
  have hfc : ∀ k b z, f b (c k z) = c k (H k b z) := fun k b z => (hf b _ k z rfl).symm
  have hfx : ∀ b x, (∀ k z, c k z ≠ x) → f b x = x := fun b x h => hf' b x fun hx => by
    obtain ⟨k, z, -, hz⟩ := mem_iUnion.1 hx
    exact h k z hz
  have hk := fun k => IsEmbeddingFamily.const n (hc k) fun z w h => (hi k k z w h).2
  refine ⟨f, ⟨fun b x y h => ?_, fun ⟨b, x⟩ => ?_⟩, hfc, hf'⟩
  · by_cases hx : ∃ k z, c k z = x <;> by_cases hy : ∃ k z, c k z = y
    · obtain ⟨k, z, rfl⟩ := hx
      obtain ⟨l, w, rfl⟩ := hy
      rw [hfc, hfc] at h
      obtain ⟨rfl, h⟩ := hi _ _ _ _ h
      rw [(hH k).injective b h]
    · obtain ⟨k, z, rfl⟩ := hx
      push Not at hy
      rw [hfc, hfx b y hy] at h
      exact (hy _ _ h).elim
    · obtain ⟨k, z, rfl⟩ := hy
      push Not at hx
      rw [hfc, hfx b x hx] at h
      exact (hx _ _ h.symm).elim
    · push Not at hx hy
      rwa [hfx b x hx, hfx b y hy] at h
  · by_cases hx : x ∈ ⋃ k, c k '' A
    · obtain ⟨k, z, -, rfl⟩ := mem_iUnion.1 hx
      exact isLocalDiffeomorphAt_of_eventually_comp_eq (w := (b, z))
        (ψ := fun q : ExtendedSimplex n × M => (q.1, f q.1 q.2)) ((hk k).isLocalDiffeomorph (b, z))
        (((hk k).comp (hH k)).isLocalDiffeomorph (b, z))
        (.of_forall fun q => Prod.ext rfl (hfc k q.1 q.2))
    · refine isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((IsEmbeddingFamily.refl (n := n) M).isLocalDiffeomorph (b, x)) ?_
      filter_upwards [(hA.isOpen_compl.preimage continuous_snd).mem_nhds (x := (b, x)) hx]
        with q hq
      exact Prod.ext rfl (hf' q.1 q.2 hq).symm

end Implant

namespace SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ} {X Z : SurfaceFamily α β n}

/-- **Thick surfaces can be pulled away from their ends**, by factors that vary in the family. -/
theorem IsThick.exists_pull (hX : X.IsThick)
    {q : Fin α.numOpen ⊕ Fin β.numOpen → ExtendedSimplex n → ℝ}
    (hq : ∀ k, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (q k)) (hq' : ∀ k b, q k b ^ 2 < 7) :
    ∃ f : ExtendedSimplex n → X.carrier → X.carrier, IsSmoothEmbedding X X f ∧
      (∀ b k x, ∀ z ∈ halfAnnulus, f b x = X.ends b k z ↔
        ∃ w ∈ halfAnnulus, X.ends b k w = x ∧ z.1 = (1 + q k b ^ 2) • w.1) ∧
      ∀ b x, x ∈ range (f b) ∨ ∃ k, ∃ z ∈ halfAnnulus, X.ends b k z = x := by
  obtain ⟨R, o, e, hR, he, hXe⟩ := hX
  obtain ⟨s, hs, hsR⟩ := exists_between hR
  choose H hH hH1 hH2 hH3 hH4 using fun k => exists_radialPull (hq k) (r := 8) (by norm_num) hs
  let N : Opens (EuclideanHalfSpace 2) := ⟨{z | 1 < ‖z.1‖ ∧ ‖z.1‖ < R},
    (isOpen_lt continuous_const continuous_subtype_val.norm).inter
      (isOpen_lt continuous_subtype_val.norm continuous_const)⟩
  have hnorm : ∀ k b (z : N), ‖z.1.1‖ ≤ ‖(H k b z).1‖ := fun k b z => by
    obtain ⟨c, hc, h⟩ := hH1 k b z z.2.1
    rw [h, norm_smul, Real.norm_of_nonneg (by linarith)]
    exact le_mul_of_one_le_left (norm_nonneg _) hc
  have hHN : ∀ k b (z : N), H k b z ∈ N := fun k b z => by
    refine ⟨z.2.1.trans_le (hnorm k b z), not_le.1 fun h => z.2.2.not_ge ?_⟩
    rwa [← (hH2 k b z _ z.2.1 (hsR.le.trans h)).1 rfl] at h
  have hv := IsEmbeddingFamily.const n (isLocalDiffeomorph_subtype_val N) Subtype.val_injective
  choose C hC hC' using fun k => hv.exists_lift ((hH k).comp hv) fun b z => ⟨⟨_, hHN k b z⟩, rfl⟩
  replace hC' : ∀ k b z, (C k b z).1 = H k b z := hC'
  have hd : ∀ k, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ fun z : N => e k z := fun k z =>
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_subtype_val N z)
      (he.isLocalDiffeomorphAt k z z.2.1 z.2.2)
  have hi : ∀ k l (z w : N), e k z = e l w → k = l ∧ z = w := fun k l z w h =>
    (he.eq_of_eq k l z w z.2.1 z.2.2 w.2.1 w.2.2 h).imp_right Subtype.ext
  have hA : ⋃ k, (fun z : N => e k z) '' {z | ‖z.1.1‖ ≤ s} =
      ⋃ k, e k '' {z | 1 < ‖z.1‖ ∧ ‖z.1‖ ≤ s} := by
    refine iUnion_congr fun k => Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, ⟨z.2.1, hz⟩, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz.1, hz.2.trans_lt hsR⟩, hz.2, rfl⟩
  obtain ⟨f, hf, hfe, hf'⟩ := IsEmbeddingFamily.exists_implant hd hi (A := {z | ‖z.1.1‖ ≤ s})
    (hA ▸ he.isClosed_iUnion hsR) hC fun k b z hz => Subtype.ext ((hC' k b z).trans
      ((hH2 k b z z z.2.1 (not_le.1 hz).le).2 rfl))
  rw [hA] at hf'
  replace hfe : ∀ k b z, 1 < ‖z.1‖ → ‖z.1‖ < R → f b (e k z) = e k (H k b z) :=
    fun k b z hz hz' => (hfe k b ⟨z, hz, hz'⟩).trans (congrArg (e k) (hC' k b _))
  have hfx : ∀ b x, (∀ k (z : EuclideanHalfSpace 2), 1 < ‖z.1‖ → ‖z.1‖ < R → e k z ≠ x) →
      f b x = x := fun b x h => hf' b x fun hx => by
    obtain ⟨k, z, hz, hx⟩ := mem_iUnion.1 hx
    exact h k z hz.1 (hz.2.trans_lt hsR) hx
  -- the points of the ends on one ray
  have hray : ∀ k (z : EuclideanHalfSpace 2), 1 < ‖z.1‖ → IsPreconnected (e k ''
      {w | (1 < ‖w.1‖ ∧ ‖w.1‖ < R) ∧ ∃ t : ℝ, 0 < t ∧ w.1 = t • z.1}) := fun k z hz =>
    (isPreconnected_ray one_pos (norm_pos_iff.1 (one_pos.trans hz))).image _ fun w hw =>
      (he.isLocalDiffeomorphAt k w hw.1.1 hw.1.2).contMDiffAt.continuousAt.continuousWithinAt
  refine ⟨f, ⟨hf, fun b x v => ?_, fun b x y hy => ?_⟩, fun b k x z hz => ?_, fun b x => ?_⟩
  · obtain ⟨p, hp⟩ := X.exists_isComplexOrientation b
    refine hp.exists_eq hp (X.isComplexFamily.comp_self b) (X.isComplexFamily.comp_self b) ?_ v
    have h1 : ∀ x ∉ ⋃ k, e k '' {z | 1 < ‖z.1‖ ∧ ‖z.1‖ ≤ s}, p.PreservesAt p (f b) x :=
      fun x hx => (p.preservesAt_id x).congr_of_eventuallyEq
        (eventually_of_mem ((he.isClosed_iUnion hsR).isOpen_compl.mem_nhds hx) fun y hy =>
          (hf' b y hy).symm)
    by_cases hx : x ∈ ⋃ k, e k '' {z | 1 < ‖z.1‖ ∧ ‖z.1‖ ≤ s}
    · obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨m, hm, hm'⟩ := exists_between hsR
      have hz0 : 0 < ‖z.1‖ := one_pos.trans hz.1
      have ht : 0 < m / ‖z.1‖ := div_pos (by linarith) hz0
      let w : EuclideanHalfSpace 2 := ⟨(m / ‖z.1‖) • z.1, mul_nonneg ht.le z.2⟩
      have hw : ‖w.1‖ = m := by
        rw [norm_smul, Real.norm_of_nonneg ht.le, div_mul_cancel₀ _ hz0.ne']
      refine (h1 (e k w) fun h => ?_).of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
        (hray k z hz.1) (fun x _ => hf.isLocalDiffeomorph_apply b x)
        ⟨w, ⟨by rw [hw]; constructor <;> linarith, _, ht, rfl⟩, rfl⟩
        ⟨z, ⟨⟨hz.1, hz.2.trans_lt hsR⟩, 1, one_pos, (one_smul _ _).symm⟩, rfl⟩
      obtain ⟨l, v, hv, h⟩ := mem_iUnion.1 h
      obtain ⟨-, rfl⟩ := he.eq_of_eq l k v w hv.1 (hv.2.trans_lt hsR) (by linarith) (by linarith) h
      linarith [hv.2]
    · exact h1 x hx
  · by_cases hx : ∃ k z, 1 < ‖z.1‖ ∧ ‖z.1‖ < R ∧ e k z = x
    · obtain ⟨k, z, hz, hz', hx⟩ := hx
      have hz0 : z ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
        ((he.isLocalDiffeomorphAt k z hz hz').isBoundaryPoint_iff (by simp)).2 (hx ▸ x.2)
      obtain ⟨c, hc, h⟩ := hH1 k b z hz
      refine (eq_of_mem_connectedComponentIn X.isLocallyConstant_label
        ((hray k z hz).subset_connectedComponentIn
          ⟨z, ⟨⟨hz, hz'⟩, 1, one_pos, (one_smul _ _).symm⟩, hx⟩ ?_
          ⟨H k b z, ⟨hHN k b ⟨z, hz, hz'⟩, c, by linarith, h⟩, ?_⟩)).symm
      · rintro _ ⟨w, ⟨hw, t, -, h⟩, rfl⟩
        refine ((he.isLocalDiffeomorphAt k w hw.1 hw.2).isBoundaryPoint_iff (by simp)).1 ?_
        rw [HalfSpace.mem_boundary_iff] at hz0
        refine HalfSpace.mem_boundary_iff.2 ?_
        rw [h]
        exact (congrArg (t * ·) hz0).trans (mul_zero t)
      · rw [← hfe k b z hz hz', hx, hy]
    · push Not at hx
      rw [hfx b x hx] at hy
      rw [Subtype.ext hy]
  · rw [hXe b k z hz.1 hz.2]
    refine ⟨fun h => ?_, ?_⟩
    · by_cases hx : ∃ l w, 1 < ‖w.1‖ ∧ ‖w.1‖ < R ∧ e l w = x
      · obtain ⟨l, w, hw, hw', rfl⟩ := hx
        rw [hfe l b w hw hw'] at h
        obtain ⟨rfl, h1⟩ := he.eq_of_eq _ _ _ _ (hHN l b ⟨w, hw, hw'⟩).1 (hHN l b ⟨w, hw, hw'⟩).2
          hz.1 (hz.2.trans hR) h
        have hw8 : ‖w.1‖ < 8 := (hnorm l b ⟨w, hw, hw'⟩).trans_lt (h1 ▸ hz.2)
        exact ⟨w, ⟨hw, hw8⟩, hXe b l w hw hw8, (hH3 l b w z hw hz.2.le).1 h1⟩
      · push Not at hx
        rw [hfx b x hx] at h
        exact (hx k z hz.1 (hz.2.trans hR) h.symm).elim
    · rintro ⟨w, hw, rfl, h⟩
      rw [hXe b k w hw.1 hw.2, hfe k b w hw.1 (hw.2.trans hR), (hH3 k b w z hw.1 hz.2.le).2 h]
  · by_cases hx : ∃ k z, 1 < ‖z.1‖ ∧ ‖z.1‖ < R ∧ e k z = x
    · obtain ⟨k, z, hz, hz', rfl⟩ := hx
      rcases lt_or_ge ‖z.1‖ 8 with h | h
      · exact .inr ⟨k, z, ⟨hz, h⟩, hXe b k z hz h⟩
      · obtain ⟨w, hw, hwz⟩ := hH4 k b z (by linarith [hq' k b])
        obtain ⟨c, hc, h'⟩ := hH1 k b w hw
        have hwR : ‖w.1‖ < R := by
          refine lt_of_le_of_lt ?_ hz'
          rw [← hwz, h', norm_smul, Real.norm_of_nonneg (by linarith)]
          exact le_mul_of_one_le_left (norm_nonneg _) hc
        exact .inl ⟨e k w, by rw [hfe k b w hw hwR, hwz]⟩
    · push Not at hx
      exact .inl ⟨x, hfx b x hx⟩

end SurfaceFamily

namespace SurfaceFamily

variable {L : Type u} {α β γ γ' δ δ' : OpenClosedBoundary L} {n : ℕ} {X Z : SurfaceFamily α β n}

/-- The incoming collars are ends. -/
theorem ends_inl (X : SurfaceFamily α β n) (b : ExtendedSimplex n) (k : Fin α.numOpen)
    (z : halfAnnulus) : X.ends b (.inl k) z = X.incoming k b z :=
  congrArg (X.incoming k b) (Subtype.ext (coe_toHalfAnnulus z.2))

/-- The outgoing collars are ends after a half-turn. -/
theorem ends_inr (X : SurfaceFamily α β n) (b : ExtendedSimplex n) (k : Fin β.numOpen)
    (z : halfAnnulus) : X.ends b (.inr k) (halfTurn z) = X.outgoing k b z := by
  refine congrArg (X.outgoing k b) (Subtype.ext ?_)
  rw [comp_apply, halfTurn_halfTurn (norm_pos_iff.1 (one_pos.trans z.2.1)), coe_toHalfAnnulus z.2]

/-- Thick surfaces can be pulled away from their incoming and their outgoing collars. -/
theorem IsThick.exists_pull_collars (hX : X.IsThick) {q q' : ExtendedSimplex n → ℝ}
    (hq : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ q) (hq' : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ q') (h7 : ∀ b, q b ^ 2 < 7)
    (h7' : ∀ b, q' b ^ 2 < 7) :
    ∃ f : ExtendedSimplex n → X.carrier → X.carrier, IsSmoothEmbedding X X f ∧
      (∀ b k x z, f b x = X.incoming k b z ↔
        ∃ w, X.incoming k b w = x ∧ z.1.1 = (1 + q b ^ 2) • w.1.1) ∧
      (∀ b k x z, f b x = X.outgoing k b z ↔
        ∃ w, X.outgoing k b w = x ∧ w.1.1 = (1 + q' b ^ 2) • z.1.1) ∧
      ∀ b x, x ∈ range (f b) ∨ (∃ k, x ∈ range (X.incoming k b)) ∨
        ∃ k, x ∈ range (X.outgoing k b) := by
  obtain ⟨f, hf, hfe, hfr⟩ := hX.exists_pull (q := Sum.elim (fun _ => q) fun _ => q')
    (Sum.forall.2 ⟨fun _ => hq, fun _ => hq'⟩) (Sum.forall.2 ⟨fun _ => h7, fun _ => h7'⟩)
  have h0 : ∀ z : halfAnnulus, z.1.1 ≠ 0 := fun z => norm_pos_iff.1 (one_pos.trans z.2.1)
  have ht : ∀ z : halfAnnulus, halfTurn z ∈ halfAnnulus := fun z => halfTurn_mem z.2.1 z.2.2
  have hs : ∀ w ∈ halfAnnulus, ∃ w' : halfAnnulus, halfTurn w' = w := fun w hw =>
    ⟨⟨halfTurn w, ht ⟨w, hw⟩⟩, halfTurn_halfTurn (h0 ⟨w, hw⟩)⟩
  refine ⟨f, hf, fun b k x z => ?_, fun b k x z => ?_, fun b x => (hfr b x).imp_right ?_⟩
  · rw [← ends_inl, hfe b _ x z z.2]
    exact ⟨fun ⟨w, hw, h, h'⟩ => ⟨⟨w, hw⟩, by rw [← h, ← ends_inl], h'⟩,
      fun ⟨w, h, h'⟩ => ⟨w, w.2, by rw [ends_inl, h], h'⟩⟩
  · rw [← ends_inr, hfe b _ x _ (ht z)]
    constructor
    · rintro ⟨w, hw, h, h'⟩
      obtain ⟨w, rfl⟩ := hs w hw
      exact ⟨w, by rw [← h, ← ends_inr], (halfTurn_eq_smul_iff (h0 w) (h0 z) _).1 h'⟩
    · rintro ⟨w, h, h'⟩
      exact ⟨halfTurn w, ht w, by rw [ends_inr, h], (halfTurn_eq_smul_iff (h0 w) (h0 z) _).2 h'⟩
  · rintro ⟨k | k, z, hz, rfl⟩
    · exact .inl ⟨k, ⟨z, hz⟩, (X.ends_inl b k ⟨z, hz⟩).symm⟩
    · obtain ⟨z, rfl⟩ := hs z hz
      exact .inr ⟨k, z, (X.ends_inr b k z).symm⟩

/-- A surface `X` to which the strips `S` are glued along the collar `c` is embedded in `X`, if `X`
can be pulled away from this collar by as much as the strips are longer than it. -/
theorem exists_desc_of_strips {α' β' : OpenClosedBoundary L} {T : SurfaceFamily δ δ' n}
    {S : SurfaceFamily γ γ' n} {Z : SurfaceFamily α' β' n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → S.carrier → Z.carrier}
    {a a' : ExtendedSimplex n → T.carrier → S.carrier}
    {c : ExtendedSimplex n → T.carrier → X.carrier} {f : ExtendedSimplex n → X.carrier → X.carrier}
    (hi : IsSmoothEmbedding X Z i) (hj : IsSmoothEmbedding S Z j)
    (hZ : ∀ b z, z ∈ range (i b) ∨ z ∈ range (j b)) (ha : IsSmoothEmbedding T S a)
    (ha' : IsSmoothEmbedding T S a') (hS : ∀ b s, s ∈ range (a b) ∨ s ∈ range (a' b))
    (hc : IsSmoothEmbedding T X c) (hf : IsSmoothEmbedding X X f)
    (hij : ∀ b x s, i b x = j b s ↔ ∃ t, c b t = x ∧ a b t = s)
    (haf : ∀ b s t, a b s = a' b t ↔ f b (c b s) = c b t)
    (hfc : ∀ b x t, f b x = c b t → x ∈ range (c b)) :
    ∃ χ, IsSmoothEmbedding Z X χ ∧ (∀ b x, χ b (i b x) = f b x) ∧
      ∀ b t, χ b (j b (a' b t)) = c b t := by
  obtain ⟨g, hg, hga, hga'⟩ := ha.exists_desc ha' hS (hf.comp hc) hc haf
  obtain ⟨χ, hχ, h1, h2⟩ := hi.exists_desc hj hZ hf hg fun b x s => by
    rw [hij]
    refine ⟨fun ⟨t, h, h'⟩ => h ▸ h' ▸ (hga b t).symm, fun h => ?_⟩
    rcases hS b s with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t, (hf.injective b (h.trans (hga b t))).symm, rfl⟩
    · rw [hga'] at h
      obtain ⟨s, rfl⟩ := hfc b x t h
      exact ⟨s, rfl, (haf b s t).2 h⟩
  exact ⟨χ, hχ, h1, fun b t => (h2 b _).trans (hga' b t)⟩

/-- A family that is smoothly isomorphic to a thick one is isomorphic to a thick one. -/
theorem IsThick.exists_isIso_of_isSmoothIso (hX : X.IsThick) {χ} (h : IsSmoothIso Z X χ) :
    ∃ (Y : SurfaceFamily α β n) (φ : _), Y.IsThick ∧ IsIso Z Y φ := by
  obtain ⟨φ, hφ, -⟩ := h.exists_symm
  obtain ⟨ψ, hψ, -⟩ := (isIso_pullStructures (hX.isSmoothIso.trans hφ)).exists_symm
  exact ⟨_, ψ, (hX.comap _).family _, hψ⟩

end SurfaceFamily

namespace SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {m n : ℕ} {X Z : SurfaceFamily α β n}

/-- The incoming and the outgoing collars of the strips cover them and differ by a factor from `1`
to `8`, which can vary in the family. -/
def IsFlatStrip (S : SurfaceFamily α α n) : Prop :=
  ∃ q : ExtendedSimplex n → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ q ∧ (∀ b, q b ^ 2 < 7) ∧
    (∀ k k' b z w, S.incoming k b z = S.outgoing k' b w ↔
      k = k' ∧ z.1.1 = (1 + q b ^ 2) • w.1.1) ∧
    ∀ b x, ∃ k, x ∈ range (S.incoming k b) ∨ x ∈ range (S.outgoing k b)

theorem IsFlatStrip.comap {S : SurfaceFamily α α n} (hS : S.IsFlatStrip)
    (θ : Fin (m + 1) → Fin (n + 1)) : (S.comap θ).IsFlatStrip := by
  obtain ⟨q, hq, h7, h, h'⟩ := hS
  exact ⟨_, hq.comp (contMDiff_simplexMap θ), fun b => h7 _, fun k k' b => h k k' _, fun b => h' _⟩

/-- **Flat strips glued to the outgoing boundaries** of a thick surface do not change it up to
smooth isomorphism, so the surface is isomorphic to a thick one. -/
theorem IsThick.exists_isIso_of_outgoing (hX : X.IsThick) {S : SurfaceFamily β β n}
    (hS : S.IsFlatStrip) {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → S.carrier → Z.carrier} (h : IsComposite X S Z i j) :
    ∃ (Y : SurfaceFamily α β n) (φ : _), Y.IsThick ∧ IsIso Z Y φ := by
  obtain ⟨q, hq, h7, hqS, hS⟩ := hS
  obtain ⟨f, hf, hfi, hfo, hfr⟩ := hX.exists_pull_collars contMDiff_const hq (fun b => by norm_num)
    h7 (q := fun _ => 0)
  replace hfi : ∀ k b z, f b (X.incoming k b z) = X.incoming k b z := fun k b z =>
    (hfi b k _ z).2 ⟨z, rfl, by simp⟩
  obtain ⟨T, hT⟩ := exists_isStrip n (BoundaryIso.refl β) S.numClosed_in
  obtain ⟨a, ha, hat⟩ := hT.exists_isEmbedding S.isCollar_incoming S.incoming_ne S.label_incoming
  obtain ⟨a', ha', hat'⟩ := hT.exists_isEmbedding S.isCollar_outgoing S.outgoing_ne S.label_outgoing
  obtain ⟨c, hc, hct⟩ := hT.exists_isEmbedding X.isCollar_outgoing X.outgoing_ne X.label_outgoing
  obtain ⟨χ, hχ, h1, h2⟩ := exists_desc_of_strips h.left.isSmoothEmbedding h.right.isSmoothEmbedding
    h.mem_range ha.isSmoothEmbedding ha'.isSmoothEmbedding (fun b s => by
      obtain ⟨k, ⟨z, rfl⟩ | ⟨z, rfl⟩⟩ := hS b s
      exacts [.inl ⟨_, hat k b z⟩, .inr ⟨_, hat' k b z⟩]) hc.isSmoothEmbedding hf
    (fun b x s => by
      rw [h.eq_iff]
      refine ⟨fun ⟨k, z, hx, hs⟩ => ⟨T.incoming k b z, by rw [hct, hx], by rw [hat, hs]⟩, ?_⟩
      rintro ⟨t, rfl, rfl⟩
      obtain ⟨k, z, rfl⟩ := hT.exists_eq b t
      exact ⟨k, z, (hct k b z).symm, (hat k b z).symm⟩)
    (fun b s t => by
      obtain ⟨k, z, rfl⟩ := hT.exists_eq b s
      obtain ⟨l, w, rfl⟩ := hT.exists_eq b t
      rw [hat, hat', hct, hct, hqS, hfo]
      refine ⟨fun ⟨h, h'⟩ => ⟨z, h ▸ rfl, h'⟩, fun ⟨v, hv, h'⟩ => ?_⟩
      obtain ⟨rfl, rfl⟩ := X.outgoing_eq_outgoing_iff.1 hv
      exact ⟨rfl, h'⟩)
    fun b x t hx => by
      obtain ⟨k, z, rfl⟩ := hT.exists_eq b t
      rw [hct, hfo] at hx
      obtain ⟨w, rfl, -⟩ := hx
      exact ⟨_, hct k b w⟩
  have h3 : ∀ k b z, χ b (Z.outgoing k b z) = X.outgoing k b z := fun k b z => by
    rw [h.outgoing, ← hat', h2, hct]
  refine hX.exists_isIso_of_isSmoothIso ⟨hχ, fun b x => ?_, fun k b z => ?_, h3⟩
  · rcases hfr b x with ⟨x, rfl⟩ | ⟨k, z, rfl⟩ | ⟨k, z, rfl⟩
    exacts [⟨_, h1 b x⟩, ⟨_, (h1 b _).trans (hfi k b z)⟩, ⟨_, h3 k b z⟩]
  · rw [h.incoming, h1, hfi]

/-- **Flat strips glued to the incoming boundaries** of a thick surface do not change it up to
smooth isomorphism, so the surface is isomorphic to a thick one. -/
theorem IsThick.exists_isIso_of_incoming (hX : X.IsThick) {S : SurfaceFamily α α n}
    (hS : S.IsFlatStrip) {i : ExtendedSimplex n → S.carrier → Z.carrier}
    {j : ExtendedSimplex n → X.carrier → Z.carrier} (h : IsComposite S X Z i j) :
    ∃ (Y : SurfaceFamily α β n) (φ : _), Y.IsThick ∧ IsIso Z Y φ := by
  obtain ⟨q, hq, h7, hqS, hS⟩ := hS
  obtain ⟨f, hf, hfi, hfo, hfr⟩ := hX.exists_pull_collars hq contMDiff_const h7
    (fun b => by norm_num) (q' := fun _ => 0)
  replace hfo : ∀ k b z, f b (X.outgoing k b z) = X.outgoing k b z := fun k b z =>
    (hfo b k _ z).2 ⟨z, rfl, by simp⟩
  obtain ⟨T, hT⟩ := exists_isStrip n (BoundaryIso.refl α) S.numClosed_in
  obtain ⟨a, ha, hat⟩ := hT.exists_isEmbedding S.isCollar_outgoing S.outgoing_ne S.label_outgoing
  obtain ⟨a', ha', hat'⟩ := hT.exists_isEmbedding S.isCollar_incoming S.incoming_ne S.label_incoming
  obtain ⟨c, hc, hct⟩ := hT.exists_isEmbedding X.isCollar_incoming X.incoming_ne X.label_incoming
  obtain ⟨χ, hχ, h1, h2⟩ := exists_desc_of_strips h.right.isSmoothEmbedding h.left.isSmoothEmbedding
    (fun b z => (h.mem_range b z).symm) ha.isSmoothEmbedding ha'.isSmoothEmbedding (fun b s => by
      obtain ⟨k, ⟨z, rfl⟩ | ⟨z, rfl⟩⟩ := hS b s
      exacts [.inr ⟨_, hat' k b z⟩, .inl ⟨_, hat k b z⟩]) hc.isSmoothEmbedding hf
    (fun b x s => by
      rw [eq_comm, h.eq_iff]
      refine ⟨fun ⟨k, z, hs, hx⟩ => ⟨T.incoming k b z, by rw [hct, hx], by rw [hat, hs]⟩, ?_⟩
      rintro ⟨t, rfl, rfl⟩
      obtain ⟨k, z, rfl⟩ := hT.exists_eq b t
      exact ⟨k, z, (hat k b z).symm, (hct k b z).symm⟩)
    (fun b s t => by
      obtain ⟨k, z, rfl⟩ := hT.exists_eq b s
      obtain ⟨l, w, rfl⟩ := hT.exists_eq b t
      rw [hat, hat', hct, hct, eq_comm, hqS, hfi]
      refine ⟨fun ⟨h, h'⟩ => ⟨z, h ▸ rfl, h'⟩, fun ⟨v, hv, h'⟩ => ?_⟩
      obtain ⟨rfl, rfl⟩ := X.incoming_eq_incoming_iff.1 hv
      exact ⟨rfl, h'⟩)
    fun b x t hx => by
      obtain ⟨k, z, rfl⟩ := hT.exists_eq b t
      rw [hct, hfi] at hx
      obtain ⟨w, rfl, -⟩ := hx
      exact ⟨_, hct k b w⟩
  have h3 : ∀ k b z, χ b (Z.incoming k b z) = X.incoming k b z := fun k b z => by
    rw [h.incoming, ← hat', h2, hct]
  refine hX.exists_isIso_of_isSmoothIso ⟨hχ, fun b x => ?_, h3, fun k b z => ?_⟩
  · rcases hfr b x with ⟨x, rfl⟩ | ⟨k, z, rfl⟩ | ⟨k, z, rfl⟩
    exacts [⟨_, h1 b x⟩, ⟨_, h3 k b z⟩, ⟨_, (h1 b _).trans (hfo k b z)⟩]
  · rw [h.outgoing, h1, hfo]

end SurfaceFamily

end StatementNotions.OpenModuli
