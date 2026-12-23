/-
The index of the points of a level set where a field is opposite to a transverse field.
-/
import Canon.Lemmas.SingularHomology.MapZeroIndex

/-!
# The index of the opposite points

Read in coordinates, let `ν` and `u` be fields, `ℓ` covectors with `ℓ ν > 0` and `ψ` a function
on an open set `W` of an oriented three-manifold.  The points of the level `ψ = 0` at which `u` is
a negative multiple of `ν` are the zeros of the map `ψ ν + u - (ℓ u / ℓ ν) ν` where `ℓ u < 0`.
When they form a compact set of interior points, the index of this map is their *opposite index*.
For a surface with normal `ν` it counts, with signs, the points where `u` is opposite to `ν`.
It does not depend on `ℓ` and is a homotopy invariant.

## Main definitions

* `AlgebraicTopology.oppositeSet`: the opposite points.
* `AlgebraicTopology.oppositeIndex`: their index.

## Main results

* `AlgebraicTopology.oppositeIndex_eq_of_homotopy`: homotopy invariance.
* `AlgebraicTopology.oppositeIndex_eq_of_linear`: linear changes of coordinates.
* `AlgebraicTopology.oppositeIndex_eq_sum`: additivity.
-/

open Module Set Filter
open scoped Manifold Topology

noncomputable section

namespace AlgebraicTopology

section Set

variable {X : Type*} [TopologicalSpace X]

/-- The points of `W` on the level `ψ = 0` at which `u` is a negative multiple of `ν`. -/
def oppositeSet (W : Set X) (ψ : X → ℝ) (ν u : X → Fin 3 → ℝ) : Set X :=
  {q ∈ W | ψ q = 0 ∧ ∃ c : ℝ, c < 0 ∧ u q = c • ν q}

/-- The map whose zeros, where `ℓ u < 0`, are the opposite points. -/
def oppositeMap (ψ : X → ℝ) (ν u : X → Fin 3 → ℝ) (ℓ : X → (Fin 3 → ℝ) →L[ℝ] ℝ) (q : X) :
    Fin 3 → ℝ :=
  ψ q • ν q + (u q - (ℓ q (u q) / ℓ q (ν q)) • ν q)

/-- The part of `W` where `ℓ u < 0`. -/
def oppositeDomain (W : Set X) (u : X → Fin 3 → ℝ) (ℓ : X → (Fin 3 → ℝ) →L[ℝ] ℝ) : Set X :=
  W ∩ {q | ℓ q (u q) < 0}

/-- The data `ψ, ν, u, ℓ` are continuous on `W` and `ℓ ν` is positive there. -/
def IsOppositeData (W : Set X) (ψ : X → ℝ) (ν u : X → Fin 3 → ℝ)
    (ℓ : X → (Fin 3 → ℝ) →L[ℝ] ℝ) : Prop :=
  IsOpen W ∧ ContinuousOn ψ W ∧ ContinuousOn ν W ∧ ContinuousOn u W ∧ ContinuousOn ℓ W ∧
    ∀ q ∈ W, 0 < ℓ q (ν q)

variable {W : Set X} {ψ : X → ℝ} {ν u : X → Fin 3 → ℝ} {ℓ : X → (Fin 3 → ℝ) →L[ℝ] ℝ}

omit [TopologicalSpace X] in
/-- The opposite points are the zeros of the map where `ℓ u < 0`. -/
theorem oppositeDomain_inter_zeros (hpos : ∀ q ∈ W, 0 < ℓ q (ν q)) :
    oppositeDomain W u ℓ ∩ oppositeMap ψ ν u ℓ ⁻¹' {0} = oppositeSet W ψ ν u := by
  ext q
  constructor
  · rintro ⟨⟨hq, hneg⟩, h0⟩
    have h := hpos q hq
    have h0' : oppositeMap ψ ν u ℓ q = 0 := h0
    rw [oppositeMap] at h0'
    have h1 := congrArg (ℓ q) h0'
    simp only [map_add, map_sub, map_smul, smul_eq_mul, map_zero] at h1
    rw [div_mul_cancel₀ _ h.ne', sub_self, add_zero, mul_eq_zero] at h1
    have hψ := h1.resolve_right h.ne'
    rw [hψ, zero_smul, zero_add, sub_eq_zero] at h0'
    exact ⟨hq, hψ, _, div_neg_of_neg_of_pos hneg h, h0'⟩
  · rintro ⟨hq, hψ, c, hc, he⟩
    have h := hpos q hq
    refine ⟨⟨hq, ?_⟩, ?_⟩
    · show ℓ q (u q) < 0
      rw [he, map_smul, smul_eq_mul]
      exact mul_neg_of_neg_of_pos hc h
    · show oppositeMap ψ ν u ℓ q = 0
      simp [oppositeMap, hψ, he, h.ne']

/-- The part where `ℓ u < 0` is open. -/
theorem IsOppositeData.isOpen_oppositeDomain (h : IsOppositeData W ψ ν u ℓ) :
    IsOpen (oppositeDomain W u ℓ) :=
  (h.2.2.2.2.1.clm_apply h.2.2.2.1).isOpen_inter_preimage h.1 isOpen_Iio

/-- The map of the opposite points is continuous where `ℓ u < 0`. -/
theorem IsOppositeData.continuousOn_oppositeMap (h : IsOppositeData W ψ ν u ℓ) :
    ContinuousOn (oppositeMap ψ ν u ℓ) (oppositeDomain W u ℓ) := by
  obtain ⟨-, hψ, hν, hu, hℓ, hpos⟩ := h
  exact ((hψ.smul hν).add (hu.sub (((hℓ.clm_apply hu).div (hℓ.clm_apply hν)
    fun q hq => (hpos q hq).ne').smul hν))).mono inter_subset_left

/-- The opposite points in a compact subset `K` of `W` on which `u` does not vanish on the level
form a compact set, if there are no others. -/
theorem IsOppositeData.isCompact_oppositeSet [T2Space X] (h : IsOppositeData W ψ ν u ℓ)
    {K : Set X} (hK : IsCompact K) (hKW : K ⊆ W) (hu0 : ∀ q ∈ K, ψ q = 0 → u q ≠ 0)
    (hsub : oppositeSet W ψ ν u ⊆ K) : IsCompact (oppositeSet W ψ ν u) := by
  obtain ⟨-, hψ, hν, hu, hℓ, hpos⟩ := h
  let F : X → ℝ × ℝ × (Fin 3 → ℝ) := fun q =>
    (ψ q, ℓ q (u q), u q - (ℓ q (u q) / ℓ q (ν q)) • ν q)
  have hF : ContinuousOn F W :=
    hψ.prodMk ((hℓ.clm_apply hu).prodMk (hu.sub (((hℓ.clm_apply hu).div (hℓ.clm_apply hν)
      fun q hq => (hpos q hq).ne').smul hν)))
  have e : oppositeSet W ψ ν u = K ∩ F ⁻¹' ({0} ×ˢ Iic 0 ×ˢ {0}) := by
    ext q
    constructor
    · intro hq
      obtain ⟨hqW, hψq, c, hc, he⟩ := hq
      refine ⟨hsub ⟨hqW, hψq, c, hc, he⟩, hψq, ?_, ?_⟩
      · show ℓ q (u q) ≤ 0
        rw [he, map_smul, smul_eq_mul]
        exact (mul_neg_of_neg_of_pos hc (hpos q hqW)).le
      · show u q - (ℓ q (u q) / ℓ q (ν q)) • ν q = 0
        simp [he, (hpos q hqW).ne']
    · rintro ⟨hqK, h0, h1, h2⟩
      have hqW := hKW hqK
      have h1' : ℓ q (u q) ≤ 0 := h1
      have h2' : u q - (ℓ q (u q) / ℓ q (ν q)) • ν q = 0 := h2
      refine ⟨hqW, h0, _, div_neg_of_neg_of_pos (h1'.lt_of_ne fun he => hu0 q hqK h0 ?_)
        (hpos q hqW), sub_eq_zero.1 h2'⟩
      rwa [he, zero_div, zero_smul, sub_zero] at h2'
  rw [e]
  exact hK.of_isClosed_subset
    ((hF.mono hKW).preimage_isClosed_of_isClosed hK.isClosed
      (isClosed_singleton.prod (isClosed_Iic.prod isClosed_singleton))) inter_subset_left

end Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]

/-- The data on `W` have compactly many opposite points, all interior. -/
def HasCompactOpposite (I : ModelWithCorners ℝ E H) (W : Set M) (ψ : M → ℝ)
    (ν u : M → Fin 3 → ℝ) (ℓ : M → (Fin 3 → ℝ) →L[ℝ] ℝ) : Prop :=
  IsOppositeData W ψ ν u ℓ ∧ IsCompact (oppositeSet W ψ ν u) ∧
    ∀ q ∈ oppositeSet W ψ ν u, I.IsInteriorPoint q

variable (hE : finrank ℝ E = 3) (o : Manifold.Orientation I M)

/-- The index of the opposite points of the data on `W`. -/
def oppositeIndex (W : Set M) (ψ : M → ℝ) (ν u : M → Fin 3 → ℝ)
    (ℓ : M → (Fin 3 → ℝ) →L[ℝ] ℝ) : ℤ :=
  zeroIndexOn hE o (oppositeDomain W u ℓ) (oppositeMap ψ ν u ℓ)

variable {W W' : Set M} {ψ : M → ℝ} {ν u : M → Fin 3 → ℝ} {ℓ : M → (Fin 3 → ℝ) →L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] [T2Space M] in
/-- The map of the opposite points has compact zeros. -/
theorem HasCompactOpposite.hasCompactZeros (h : HasCompactOpposite I W ψ ν u ℓ) :
    HasCompactZeros I (oppositeDomain W u ℓ) (oppositeMap ψ ν u ℓ) :=
  ⟨h.1.isOpen_oppositeDomain, h.1.continuousOn_oppositeMap,
    by rw [oppositeDomain_inter_zeros h.1.2.2.2.2.2]; exact h.2.1,
    by rw [oppositeDomain_inter_zeros h.1.2.2.2.2.2]; exact h.2.2⟩

/-- Without opposite points the index is zero. -/
theorem oppositeIndex_eq_zero (hpos : ∀ q ∈ W, 0 < ℓ q (ν q))
    (h : oppositeSet W ψ ν u = ∅) : oppositeIndex hE o W ψ ν u ℓ = 0 :=
  zeroIndexOn_eq_zero hE o (by rw [oppositeDomain_inter_zeros hpos, h])

/-- The index depends only on the data on the domain. -/
theorem oppositeIndex_congr {ψ' : M → ℝ} {ν' u' : M → Fin 3 → ℝ}
    {ℓ' : M → (Fin 3 → ℝ) →L[ℝ] ℝ} (hψ : EqOn ψ ψ' W) (hν : EqOn ν ν' W) (hu : EqOn u u' W)
    (hℓ : EqOn ℓ ℓ' W) :
    oppositeIndex hE o W ψ ν u ℓ = oppositeIndex hE o W ψ' ν' u' ℓ' := by
  have hdom : oppositeDomain W u ℓ = oppositeDomain W u' ℓ' := by
    ext q
    simp only [oppositeDomain, mem_inter_iff, mem_ofPred_eq]
    exact and_congr_right fun hq => by rw [hu hq, hℓ hq]
  rw [oppositeIndex, oppositeIndex, hdom]
  exact zeroIndexOn_congr hE o fun q hq => by
    simp only [oppositeMap, hψ hq.1, hν hq.1, hu hq.1, hℓ hq.1]

/-- **Excision.**  On an open subset containing the opposite points, with the same data, the
index is the same. -/
theorem oppositeIndex_eq_of_subset (h : HasCompactOpposite I W ψ ν u ℓ) (hW' : IsOpen W')
    (hsub : W' ⊆ W) {ψ' : M → ℝ} {ν' u' : M → Fin 3 → ℝ} {ℓ' : M → (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hψ : EqOn ψ' ψ W') (hν : EqOn ν' ν W') (hu : EqOn u' u W') (hℓ : EqOn ℓ' ℓ W')
    (hZ : oppositeSet W ψ ν u ⊆ W') :
    oppositeIndex hE o W' ψ' ν' u' ℓ' = oppositeIndex hE o W ψ ν u ℓ := by
  have e : oppositeDomain W' u' ℓ' = W' ∩ oppositeDomain W u ℓ := by
    ext q
    simp only [oppositeDomain, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hq => ⟨hq.1, hsub hq.1, hu hq.1 ▸ hℓ hq.1 ▸ hq.2⟩,
      fun hq => ⟨hq.1, by rw [hu hq.1, hℓ hq.1]; exact hq.2.2⟩⟩
  rw [oppositeIndex, oppositeIndex, e]
  refine (zeroIndexOn_eq_of_subset hE o h.hasCompactZeros (hW'.inter h.1.isOpen_oppositeDomain)
    inter_subset_right (fun q hq => ?_) ?_).2
  · simp only [oppositeMap, hψ hq.1, hν hq.1, hu hq.1, hℓ hq.1]
  · intro q hq
    refine ⟨hZ ?_, hq.1⟩
    rwa [oppositeDomain_inter_zeros h.1.2.2.2.2.2] at hq

/-- **Homotopy invariance.**  The ends of data on an open set of `ℝ × M` with compactly many
opposite points at the times in `[0, 1]`, over interior points, have the same index. -/
theorem oppositeIndex_eq_of_homotopy {Ω : Set (ℝ × M)} {Ψ : ℝ × M → ℝ}
    {N U : ℝ × M → Fin 3 → ℝ} {L : ℝ × M → (Fin 3 → ℝ) →L[ℝ] ℝ}
    (h : IsOppositeData Ω Ψ N U L)
    (hc : IsCompact (oppositeSet Ω Ψ N U ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    (hi : ∀ p ∈ oppositeSet Ω Ψ N U, p.1 ∈ Icc (0 : ℝ) 1 → I.IsInteriorPoint p.2) :
    oppositeIndex hE o {q | ((0 : ℝ), q) ∈ Ω} (fun q => Ψ (0, q)) (fun q => N (0, q))
        (fun q => U (0, q)) (fun q => L (0, q)) =
      oppositeIndex hE o {q | ((1 : ℝ), q) ∈ Ω} (fun q => Ψ (1, q)) (fun q => N (1, q))
        (fun q => U (1, q)) (fun q => L (1, q)) := by
  refine zeroIndexOn_eq_of_homotopy hE o h.isOpen_oppositeDomain h.continuousOn_oppositeMap ?_ ?_
  · rwa [oppositeDomain_inter_zeros h.2.2.2.2.2]
  · intro p hp
    rw [oppositeDomain_inter_zeros h.2.2.2.2.2] at hp
    exact hi p hp

/-- **Homotopy invariance on a fixed set.**  If for the times in `[0, 1]` the opposite points stay
in a compact set `K` of interior points on which the field does not vanish on the level, the ends
have the same index. -/
theorem oppositeIndex_eq_of_homotopy_subset {Ψ : ℝ × M → ℝ} {N U : ℝ × M → Fin 3 → ℝ}
    {L : ℝ × M → (Fin 3 → ℝ) →L[ℝ] ℝ} (hW : IsOpen W)
    (hΨ : ContinuousOn Ψ (univ ×ˢ W)) (hN : ContinuousOn N (univ ×ˢ W))
    (hU : ContinuousOn U (univ ×ˢ W)) (hL : ContinuousOn L (univ ×ˢ W))
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ W, 0 < L (s, q) (N (s, q)))
    {K : Set M} (hK : IsCompact K) (hKW : K ⊆ W) (hKi : ∀ q ∈ K, I.IsInteriorPoint q)
    (hU0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ K, Ψ (s, q) = 0 → U (s, q) ≠ 0)
    (hsub : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ W, Ψ (s, q) = 0 →
      ∀ c : ℝ, c < 0 → U (s, q) = c • N (s, q) → q ∈ K) :
    oppositeIndex hE o W (fun q => Ψ (0, q)) (fun q => N (0, q)) (fun q => U (0, q))
        (fun q => L (0, q)) =
      oppositeIndex hE o W (fun q => Ψ (1, q)) (fun q => N (1, q)) (fun q => U (1, q))
        (fun q => L (1, q)) := by
  let r : C(ℝ × M, ℝ × M) := ⟨fun p => (max 0 (min 1 p.1), p.2), by fun_prop⟩
  have hr : ∀ (t : ℝ) (x : M), t ∈ Icc (0 : ℝ) 1 → r (t, x) = (t, x) := fun t x ht =>
    Prod.ext (by show max 0 (min 1 t) = t; rw [min_eq_right ht.2, max_eq_right ht.1]) rfl
  have hrI : ∀ p, (r p).1 ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hmaps : MapsTo r (univ ×ˢ W) (univ ×ˢ W) := fun p hp => ⟨mem_univ _, hp.2⟩
  have hdata : IsOppositeData (univ ×ˢ W) (Ψ ∘ r) (N ∘ r) (U ∘ r) (L ∘ r) :=
    ⟨isOpen_univ.prod hW, hΨ.comp r.continuous.continuousOn hmaps,
      hN.comp r.continuous.continuousOn hmaps, hU.comp r.continuous.continuousOn hmaps,
      hL.comp r.continuous.continuousOn hmaps, fun p hp => hpos _ (hrI p) _ hp.2⟩
  set Z := oppositeSet (univ ×ˢ W) (Ψ ∘ r) (N ∘ r) (U ∘ r) ∩ Icc (0 : ℝ) 1 ×ˢ univ with hZdef
  have hsub' : Z ⊆ Icc (0 : ℝ) 1 ×ˢ K := by
    rintro ⟨s, q⟩ ⟨⟨⟨-, hq⟩, h0, c, hc, he⟩, hs, -⟩
    simp only [Function.comp_apply, hr s q hs] at h0 he
    exact ⟨hs, hsub s hs q hq h0 c hc he⟩
  have hZ : IsCompact Z := by
    -- cut the data down to the times near the interval
    let Ω : Set (ℝ × M) := univ ×ˢ W
    have hKΩ : Icc (0 : ℝ) 1 ×ˢ K ⊆ Ω := fun p hp => ⟨mem_univ _, hKW hp.2⟩
    let T : ℝ × M → ℝ := fun p => |Ψ (r p)| + max 0 (p.1 - 1) + max 0 (-p.1)
    have hT0 : ∀ p, T p = 0 ↔ Ψ (r p) = 0 ∧ p.1 ∈ Icc (0 : ℝ) 1 := fun p => by
      refine ⟨fun h => ?_, fun ⟨h, h'⟩ => ?_⟩
      · have a1 := abs_nonneg (Ψ (r p))
        have a2 := le_max_left (0 : ℝ) (p.1 - 1)
        have a3 := le_max_left (0 : ℝ) (-p.1)
        have b2 := le_max_right (0 : ℝ) (p.1 - 1)
        have b3 := le_max_right (0 : ℝ) (-p.1)
        have h' : |Ψ (r p)| + max 0 (p.1 - 1) + max 0 (-p.1) = 0 := h
        exact ⟨abs_eq_zero.1 (by linarith), by linarith, by linarith⟩
      · simp [T, h, h'.1, h'.2]
    have hZ' : Z = oppositeSet Ω T (N ∘ r) (U ∘ r) := by
      ext p
      simp only [hZdef, oppositeSet, mem_inter_iff, mem_ofPred_eq, mem_prod, hT0,
        Function.comp_apply, Ω]
      tauto
    rw [hZ']
    refine IsOppositeData.isCompact_oppositeSet (ℓ := L ∘ r) ⟨hdata.1, ?_, hdata.2.2.1,
      hdata.2.2.2.1, hdata.2.2.2.2.1, hdata.2.2.2.2.2⟩ (isCompact_Icc.prod hK) hKΩ ?_
      (hZ' ▸ hsub')
    · exact ((hdata.2.1.abs.add (by fun_prop)).add (by fun_prop))
    · intro p hp h0 hu
      exact hU0 _ (hrI p) p.2 hp.2 ((hT0 p).1 h0).1 hu
  have h := oppositeIndex_eq_of_homotopy hE o hdata hZ fun p hp hs =>
    hKi p.2 (hsub' ⟨hp, hs, mem_univ _⟩).2
  have h0 : ∀ x : M, r ((0 : ℝ), x) = (0, x) := fun x => hr 0 x (by simp)
  have h1 : ∀ x : M, r ((1 : ℝ), x) = (1, x) := fun x => hr 1 x (by simp)
  have hu : ∀ t : ℝ, {x | (t, x) ∈ (univ : Set ℝ) ×ˢ W} = W := fun t => by ext x; simp
  simpa [hu, h0, h1] using h

/-- **Change of coordinates.**  A linear change of coordinates which near the opposite points
stays in a segment from one of positive determinant on which the determinant does not vanish
preserves the index. -/
theorem oppositeIndex_eq_of_linear (h : HasCompactOpposite I W ψ ν u ℓ)
    (A : M → (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) (hA : ContinuousOn A W) (hA' : ∀ q ∈ W, (A q).det ≠ 0)
    (A₀ : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) (hA₀ : 0 < A₀.det)
    (hseg : ∀ q ∈ oppositeSet W ψ ν u, ∀ s ∈ Icc (0 : ℝ) 1,
      ((1 - s) • A q + s • A₀).det ≠ 0)
    {ν' u' : M → Fin 3 → ℝ} {ℓ' : M → (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hν : ∀ q ∈ W, ν' q = A q (ν q)) (hu : ∀ q ∈ W, u' q = A q (u q))
    (hℓ : ∀ q ∈ W, ∀ v, ℓ' q (A q v) = ℓ q v) :
    oppositeIndex hE o W ψ ν' u' ℓ' = oppositeIndex hE o W ψ ν u ℓ := by
  have e : oppositeDomain W u' ℓ' = oppositeDomain W u ℓ := by
    ext q
    simp only [oppositeDomain, mem_inter_iff, mem_ofPred_eq]
    exact and_congr_right fun hq => by rw [hu q hq, hℓ q hq]
  rw [oppositeIndex, oppositeIndex, e]
  refine zeroIndexOn_eq_of_linear hE o h.hasCompactZeros A (hA.mono inter_subset_left)
    (fun q hq => hA' q hq.1) A₀ hA₀ (fun q hq h0 => hseg q ?_) fun q hq => ?_
  · rw [← oppositeDomain_inter_zeros h.1.2.2.2.2.2]
    exact ⟨hq, h0⟩
  · simp only [oppositeMap, hν q hq.1, hu q hq.1, hℓ q hq.1, map_add, map_sub, map_smul]

/-- **Additivity.**  If finitely many disjoint open subsets of `W` contain the opposite points,
the index is the sum of the indices on them. -/
theorem oppositeIndex_eq_sum {ι : Type*} (s : Finset ι) (U : ι → Set M)
    (h : HasCompactOpposite I W ψ ν u ℓ) (hU : ∀ i ∈ s, IsOpen (U i) ∧ U i ⊆ W)
    (hd : (s : Set ι).Pairwise fun i j => Disjoint (U i) (U j))
    (hZ : oppositeSet W ψ ν u ⊆ ⋃ i ∈ s, U i) :
    oppositeIndex hE o W ψ ν u ℓ = ∑ i ∈ s, oppositeIndex hE o (U i) ψ ν u ℓ := by
  refine zeroIndexOn_eq_sum hE o s (fun i => oppositeDomain (U i) u ℓ) h.hasCompactZeros
    (fun i hi => ⟨?_, inter_subset_inter_left _ (hU i hi).2⟩)
    (fun i hi j hj hij => (hd hi hj hij).mono inter_subset_left inter_subset_left) ?_
  · exact ((h.1.2.2.2.2.1.clm_apply h.1.2.2.2.1).mono (hU i hi).2).isOpen_inter_preimage
      (hU i hi).1 isOpen_Iio
  · intro q hq
    rw [oppositeDomain_inter_zeros h.1.2.2.2.2.2] at hq
    obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 (hZ hq)
    refine mem_iUnion₂.2 ⟨i, hi, hqi, ?_⟩
    have := oppositeDomain_inter_zeros (ψ := ψ) (u := u) h.1.2.2.2.2.2 ▸ hq
    exact this.1.2

end AlgebraicTopology
