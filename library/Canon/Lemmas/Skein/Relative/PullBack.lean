/-
Relative framed links pulled back along a partly defined map.
-/
import Canon.Lemmas.Skein.Relative.Push
import Canon.Lemmas.Skein.Relative.TransverseToBoundary

/-!
# Pulling relative framed links back

Let `g` be a map of a region `N'` to a region `N`, defined and smooth on a part of `N'` which
contains its boundary, injective, and such that exactly the boundary points go to boundary points.
Smooth maps of the plane and of rectangles which `g` carries to the bands of a relative framed link
of `N` then parametrise the bands of a relative framed link of `N'`.  Nothing is asked of the
differential of `g`.

## Main results

* `Skein.IsTransverseToBoundary.of_comp`: rectangles carried to transverse ones are transverse.
* `Skein.IsRelBandSystem.of_comp`: bands carried to those of a relative framed link.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W']
  {N : Set W} {N' : Set W'} {n m k : ℕ} {a : Fin m → ℝ × ℝ → W} {a' : Fin m → ℝ × ℝ → W'}
  {g : W' → W} {S : Set W'}

/-- **Rectangles carried to transverse ones are transverse.**  The map `g` need only be defined and
smooth on a set `S` which contains the rectangles `a'` and the boundary near their ends. -/
theorem IsTransverseToBoundary.of_comp (h : IsTransverseToBoundary I N a)
    (ha' : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I' ∞ (a' j) (Icc 0 1 ×ˢ Icc (-1) 1))
    (hg : ContMDiffOn I' I ∞ g S)
    (haS : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a' j q ∈ S ∧ g (a' j q) = a j q)
    (hN : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.1 = 0 ∨ q.1 = 1 →
      ∀ᶠ y in 𝓝 (a' j q), y ∈ regionBoundary I' N' → y ∈ S ∧ g y ∈ regionBoundary I N) :
    IsTransverseToBoundary I' N' a' := by
  intro j q hq hq1 q' hq' hne p hp hpb hp0 hv
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- the path is carried into the boundary for small times
  obtain ⟨ε, hε, hεp⟩ : ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) ε,
      p u ∈ S ∧ g (p u) ∈ regionBoundary I N := by
    have h1 : ∀ᶠ u in 𝓝[Icc 0 1] (0 : ℝ), p u ∈ regionBoundary I' N' →
        p u ∈ S ∧ g (p u) ∈ regionBoundary I N :=
      (hp.continuousOn 0 h0).eventually (by rw [hp0]; exact hN j q hq hq1)
    rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one, eventually_iff,
      mem_nhdsGE_iff_exists_Icc_subset] at h1
    obtain ⟨δ, hδ, hδp⟩ := h1
    refine ⟨min δ 1, ⟨lt_min hδ one_pos, min_le_right _ _⟩, fun u hu => ?_⟩
    exact hδp ⟨hu.1, hu.2.trans (min_le_left _ _)⟩ (hpb u ⟨hu.1, hu.2.trans (min_le_right _ _)⟩)
  have hmaps : MapsTo (fun u : ℝ => ε * u) (Icc 0 1) (Icc 0 ε) := fun u hu =>
    ⟨mul_nonneg hε.1.le hu.1, mul_le_of_le_one_right hε.1.le hu.2⟩
  have hmaps' : MapsTo (fun u : ℝ => ε * u) (Icc 0 1) (Icc 0 1) := fun u hu =>
    ⟨(hmaps hu).1, (hmaps hu).2.trans hε.2⟩
  have hsmall : ContMDiffOn 𝓘(ℝ, ℝ) I' ∞ (fun u => p (ε * u)) (Icc 0 1) :=
    hp.comp (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn hmaps'
  have hconv : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := (convex_Icc _ _).prod (convex_Icc _ _)
  refine h j q hq hq1 (q + ε • (q' - q)) (hconv.add_smul_sub_mem hq hq' ⟨hε.1.le, hε.2⟩) ?_
    (fun u => g (p (ε * u))) (hg.comp hsmall fun u hu => (hεp _ (hmaps hu)).1)
    (fun u hu => (hεp _ (hmaps hu)).2) (by simp only [mul_zero, hp0, (haS j q hq).2]) ?_
  · have h1 : ε * (q'.1 - q.1) ≠ 0 := mul_ne_zero hε.1.ne' (sub_ne_zero.2 hne)
    simpa using h1
  -- the velocities
  let P : ℝ →L[ℝ] E' := mfderivWithin 𝓘(ℝ, ℝ) I' p (Icc 0 1) 0
  let G : E' →L[ℝ] E := mfderivWithin I' I g S (a' j q)
  let D : ℝ × ℝ →L[ℝ] E' := mfderivWithin 𝓘(ℝ, ℝ × ℝ) I' (a' j) (Icc 0 1 ×ˢ Icc (-1) 1) q
  have hP : ∀ z, z = 0 → HasMFDerivWithinAt 𝓘(ℝ, ℝ) I' p (Icc 0 1) z P := by
    rintro _ rfl
    exact ((hp 0 h0).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hG : ∀ y, y = a' j q → HasMFDerivWithinAt I' I g S y G := by
    rintro _ rfl
    exact ((hg _ (haS j q hq).1).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hD : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) I' (a' j) (Icc 0 1 ×ˢ Icc (-1) 1) q D :=
    ((ha' j q hq).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hε' : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => ε * u) (Icc 0 1) 0
      (ε • ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (0 : ℝ)).const_mul ε).hasMFDerivAt.hasMFDerivWithinAt
  have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u => g (p (ε * u))) (Icc 0 1) 0
      (G.comp (P.comp (ε • ContinuousLinearMap.id ℝ ℝ))) :=
    (hG _ (by rw [mul_zero, hp0])).comp 0 ((hP _ (mul_zero ε)).comp 0 hε' hmaps')
      fun u hu => (hεp _ (hmaps hu)).1
  have hrect : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  have h2 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a j) (Icc 0 1 ×ˢ Icc (-1) 1) q = G.comp D :=
    (((hG _ rfl).comp q hD fun y hy => (haS j y hy).1).congr_of_eventuallyEq
      (eventually_mem_nhdsWithin.mono fun y hy => ((haS j y hy).2).symm)
      (haS j q hq).2.symm).mfderivWithin (hrect q hq).uniqueMDiffWithinAt
  have h3 : G (P (ε • (1 : ℝ))) = G (D (q + ε • (q' - q) - q)) := by
    rw [map_smul, add_sub_cancel_left, map_smul, map_smul, map_smul]
    exact congrArg (fun v => ε • G v) hv
  exact ((DFunLike.congr_fun (h1.mfderivWithin
    (uniqueDiffOn_Icc zero_lt_one 0 h0).uniqueMDiffWithinAt) (1 : ℝ)).trans h3).trans
    (DFunLike.congr_fun h2 _).symm

variable [T2Space W] [IsManifold I ∞ W] [T2Space W'] [IsManifold I' ∞ W']
  {b : Fin n → ℝ × ℝ → W} {b' : Fin n → ℝ × ℝ → W'} {ξ : Fin k → ℝ → W} {ξ' : Fin k → ℝ → W'}

/-- **Bands carried to those of a relative framed link parametrise a relative framed link.** -/
theorem IsRelBandSystem.of_comp (h : IsRelBandSystem I N ξ b a) (hg : ContMDiffOn I' I ∞ g S)
    (hinj : InjOn g S) (hSN : S ⊆ N') (hbS : regionBoundary I' N' ⊆ S)
    (hbd : ∀ x ∈ S, x ∈ regionBoundary I' N' ↔ g x ∈ regionBoundary I N)
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ x ∈ regionBoundary I' N', g x = ξ i t → x = ξ' i t)
    (hb' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I' ∞ (b' i))
    (ha' : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I' ∞ (a' j) (Icc 0 1 ×ˢ Icc (-1) 1))
    (hbb : ∀ i p, b' i p ∈ S ∧ g (b' i p) = b i p)
    (haa : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a' j q ∈ S ∧ g (a' j q) = a j q) :
    IsRelBandSystem I' N' ξ' b' a' := by
  obtain ⟨⟨δ, hδ, hb, hbN, hsm, hder, hemb, hba, haN, hend, hall⟩, htr⟩ := h
  have hint : ∀ i s t, |t| ≤ 1 → b' i (s, t) ∈ interior N' ∧ I'.IsInteriorPoint (b' i (s, t)) :=
    fun i s t ht => mem_diff_regionBoundary_iff.1 ⟨hSN (hbb i _).1, fun hx =>
      (mem_diff_regionBoundary_iff.2 ⟨hbN i s t ht, hb.2.2.2.2 i s t ht⟩).2
        ((hbb i _).2 ▸ (hbd _ (hbb i _).1).1 hx)⟩
  have hrb : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      a' j q ∈ regionBoundary I' N' ↔ q.1 = 0 ∨ q.1 = 1 := fun j q hq => by
    rw [hbd _ (haa j q hq).1, (haa j q hq).2]
    exact (haN j q hq).2
  have hG : ∀ x ∈ S, HasMFDerivWithinAt I' I g S x (mfderivWithin I' I g S x) := fun x hx =>
    ((hg x hx).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hend' : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.1 = 0 ∨ q.1 = 1 → ∀ i,
      ∀ t ∈ Icc (-1 : ℝ) 1, a j q = ξ i (δ i * t) → a' j q = ξ' i (δ i * t) :=
    fun j q hq h01 i t ht e => hξ i _ (abs_le.1 (by rw [abs_mul, hδ, one_mul]; exact abs_le.2 ht)) _
      ((hrb j q hq).2 h01) ((haa j q hq).2.trans e)
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have m0 : ∀ t ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨⟨le_rfl, zero_le_one⟩, ht⟩
  have m1 : ∀ t ∈ Icc (-1 : ℝ) 1, ((1 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨⟨zero_le_one, le_rfl⟩, ht⟩
  refine ⟨⟨δ, hδ, ⟨hb', fun i s t => hinj (hbb i _).1 (hbb i _).1 ?_, fun i s t ht => ?_,
    fun i j s t s' t' ht ht' e => hb.2.2.2.1 i j s t s' t' ht ht' ?_, fun i s t ht =>
      (hint i s t ht).2⟩, fun i s t ht => (hint i s t ht).1, ha', fun j q hq => ?_,
    fun j j' q hq q' hq' e => hemb j j' q hq q' hq' ?_, fun i j s t ht q hq e =>
      hba i j s t ht q hq ?_, fun j q hq => ⟨hSN (haa j q hq).1, hrb j q hq⟩, fun j => ?_,
    fun i => ?_⟩, htr.of_comp ha' hg haa fun j q hq _ => .of_forall fun y hy =>
      ⟨hbS hy, (hbd y (hbS hy)).1 hy⟩⟩
  · rw [(hbb i _).2, (hbb i _).2, hb.2.1]
  · have h1 := hb.2.2.1 i s t ht
    have h2 := (hG _ (hbb i (s, t)).1).comp (s, t) (((hb' i).mdifferentiableAt
      (by simp)).hasMFDerivAt.hasMFDerivWithinAt (s := univ)) fun p _ => (hbb i p).1
    rw [hasMFDerivWithinAt_univ, show g ∘ b' i = b i from funext fun p => (hbb i p).2] at h2
    rw [h2.mfderiv] at h1
    exact Injective.of_comp h1
  · rw [← (hbb i _).2, ← (hbb j _).2, e]
  · have h1 := hder j q hq
    have h2 := ((hG _ (haa j q hq).1).comp q ((ha' j q hq).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt fun p hp => (haa j p hp).1).congr_of_eventuallyEq
      (eventually_mem_nhdsWithin.mono fun y hy => ((haa j y hy).2).symm) (haa j q hq).2.symm
    rw [h2.mfderivWithin ((uniqueDiffOn_Icc zero_lt_one).prod
      (uniqueDiffOn_Icc (by norm_num)) q hq).uniqueMDiffWithinAt] at h1
    exact Injective.of_comp h1
  · rw [← (haa j q hq).2, ← (haa j' q' hq').2, e]
  · rw [← (hbb i _).2, ← (haa j q hq).2, e]
  · obtain ⟨i, i', hi⟩ := hend j
    exact ⟨i, i', fun t ht => ⟨hend' j _ (m0 t ht) (Or.inl rfl) i _
      ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩ (hi t ht).1, hend' j _ (m1 t ht) (Or.inr rfl) i' t ht
      (hi t ht).2⟩⟩
  · obtain ⟨j, hj⟩ := hall i
    exact ⟨j, hj.imp (hend' j _ (m0 0 h0) (Or.inl rfl) i 0 h0)
      (hend' j _ (m1 0 h0) (Or.inr rfl) i 0 h0)⟩

end Skein
