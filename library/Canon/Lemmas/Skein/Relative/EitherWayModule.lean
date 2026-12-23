/-
The skein module of bands which meet the framed points either way round.
-/
import Canon.Lemmas.Skein.Relative.Classes
import Canon.Lemmas.Skein.Relative.EitherWay
import Canon.Lemmas.Skein.Relative.Reparam
import Canon.Lemmas.Skein.Stack

/-!
# The skein module of bands which meet the framed points either way round

The framed points of a relative framed link are intervals in the boundary with given directions,
which the bands respect (`Skein.IsRelLinkParam`).  This file compares the relative skein module with
the skein module of all systems of bands which end in the intervals, run through in either direction
at each of them (`Skein.EitherWay.BandModule`).

Such a system is a relative framed link for some directions of the intervals, and the links of each
relation have common directions.  The directions of the two ends of a rectangle are determined by
the link up to reversing both: they give the parity of the half twists of the rectangle.  Two
intervals have, up to reversing both, two choices of directions, and the module of all systems of
bands is the product of the two relative skein modules (`Skein.EitherWay.exists_linearEquiv_prod`).

## Main definitions

* `Skein.EitherWay.IsLink I ξ L`: the set `L` is a system of bands which end in the intervals `ξ i`.
* `Skein.EitherWay.BandModule ξ o R A`: the skein module of these systems.

## Main results

* `Skein.IsRelLinkParam.mul_eq_mul_of_union_eq`: the parity of a band is determined by the link.
* `Skein.exists_sign_forall_isRelLinkParam`: the directions do not change during an isotopy.
* `Skein.EitherWay.exists_linearEquiv_prod`: for two intervals the module of all systems of bands is
  the product of the relative skein modules for the two choices of directions.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}

/-- The product of a sign with itself is `1`. -/
private theorem sign_mul_self {e : ℝ} (he : |e| = 1) : e * e = 1 :=
  mul_self_eq_one_of_abs_eq_one he

/-- A sign times a number of `[-1, 1]` lies in `[-1, 1]`. -/
private theorem sign_mul_mem {e t : ℝ} (he : |e| = 1) (ht : t ∈ Icc (-1 : ℝ) 1) :
    e * t ∈ Icc (-1 : ℝ) 1 :=
  abs_le.1 (by rw [abs_mul, he, one_mul]; exact abs_le.2 ht)

/-- **The parity of a band is determined by the link.**  Let a subset of `W` be a relative framed
link both for the framed points `t ↦ ξ i (δ i * t)` and for `t ↦ ξ i (δ' i * t)`, where `δ i` and
`δ' i` are signs.  If one of its rectangles joins the framed points `i` and `i'`, then
`δ i * δ i' = δ' i * δ' i'`: the directions of the two ends of a rectangle differ from each other
in the same way for all directions which the rectangle respects. -/
theorem IsRelLinkParam.mul_eq_mul_of_union_eq (hξ : IsFramedPoints I N ξ) {δ δ' : Fin k → ℝ}
    (hδ : ∀ i, |δ i| = 1) (hδ' : ∀ i, |δ' i| = 1) {n m n' m' : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W}
    (h : IsRelLinkParam I N (fun i t => ξ i (δ i * t)) b a)
    (h' : IsRelLinkParam I N (fun i t => ξ i (δ' i * t)) b' a')
    (hL : bandSet b ∪ arcSet a = bandSet b' ∪ arcSet a') {j : Fin m} {i i' : Fin k}
    (hj : ∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) = ξ i (δ i * -t) ∧ a j (1, t) = ξ i' (δ i' * t)) :
    δ i * δ i' = δ' i * δ' i' := by
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have m0 : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → ((0, t) : ℝ × ℝ) ∈ bandRect := fun ht =>
    ⟨left_mem_Icc.2 zero_le_one, ht⟩
  have m1 : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → ((1, t) : ℝ × ℝ) ∈ bandRect := fun ht =>
    ⟨right_mem_Icc.2 zero_le_one, ht⟩
  have hneg : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → -t ∈ Icc (-1 : ℝ) 1 := fun ht =>
    ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  have e0 : a j (0, 0) = ξ i 0 := by simpa using (hj 0 hz).1
  have e1 : a j (1, 0) = ξ i' 0 := by simpa using (hj 0 hz).2
  have hii : i ≠ i' := by
    rintro rfl
    have := (h.2.2.2.2.1 j j _ (m0 hz) _ (m1 hz) (e0.trans e1.symm)).2
    simp at this
  have hcont : ContinuousOn (a j) bandRect := (h.2.2.1 j).continuousOn
  -- the rectangle lies in a rectangle of the other parametrisation
  obtain ⟨j', hsub⟩ := h'.exists_subset_image_of_isPreconnected (D := a j '' bandRect) (i := i)
    (((isConnected_Icc zero_le_one).prod (isConnected_Icc (by norm_num))).image _
      hcont).isPreconnected
    (by
      rw [← hL]
      rintro _ ⟨p, hp, rfl⟩
      exact Or.inr ⟨j, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩)
    ⟨_, m0 hz, by rw [e0, mul_zero]⟩
  obtain ⟨l, l', hl⟩ := h'.2.2.2.2.2.2.2.1 j'
  -- an end of the rectangle is an end of the other one
  have hend : ∀ {i₀ : Fin k}, ξ i₀ 0 ∈ a j '' bandRect → i₀ = l ∨ i₀ = l' := by
    intro i₀ hmem
    obtain ⟨p, hp, hpe⟩ := hsub hmem
    have hb : a' j' p ∈ regionBoundary I N := by
      rw [hpe]
      exact hξ.2.2.2 i₀ 0 hz
    rcases (h'.2.2.2.2.2.2.1 j' p hp).2.1 hb with h0 | h1
    · left
      have h2 := (hl p.2 hp.2).1
      rw [show ((0 : ℝ), p.2) = p from Prod.ext h0.symm rfl, hpe] at h2
      exact (hξ.2.2.1 i₀ l 0 hz _ (sign_mul_mem (hδ' l) (hneg hp.2)) h2).1
    · right
      have h2 := (hl p.2 hp.2).2
      rw [show ((1 : ℝ), p.2) = p from Prod.ext h1.symm rfl, hpe] at h2
      exact (hξ.2.2.1 i₀ l' 0 hz _ (sign_mul_mem (hδ' l') hp.2) h2).1
  have hi := hend ⟨_, m0 hz, e0⟩
  have hi' := hend ⟨_, m1 hz, e1⟩
  have hcont' : ContinuousOn (a' j') bandRect := (h'.2.2.1 j').continuousOn
  have hinj : InjOn (a j) bandRect := fun p hp q hq he => (h.2.2.2.2.1 j j p hp q hq he).2
  have hinj' : InjOn (a' j') bandRect := fun p hp q hq he =>
    (h'.2.2.2.2.1 j' j' p hp q hq he).2
  have s := sign_mul_self (hδ i)
  have s' := sign_mul_self (hδ' i)
  have r := sign_mul_self (hδ i')
  have r' := sign_mul_self (hδ' i')
  have habs : ∀ {x y : ℝ}, |x| = 1 → |y| = 1 → |x * y| = 1 := fun hx hy => by
    rw [abs_mul, hx, hy, one_mul]
  rcases hi with rfl | rfl
  · obtain rfl : i' = l' := hi'.resolve_left (Ne.symm hii)
    have key := eq_of_image_subset_of_ends hcont hcont' hinj hinj' hsub (Or.inl rfl)
      (habs (hδ' i) (hδ i)) (habs (hδ' i') (hδ i'))
      (fun t ht => by
        rw [(hj t ht).1, (hl _ (sign_mul_mem (habs (hδ' i) (hδ i)) ht)).1]
        congr 1
        linear_combination δ i * t * s')
      (fun t ht => by
        rw [sub_zero, (hj t ht).2, (hl _ (sign_mul_mem (habs (hδ' i') (hδ i')) ht)).2]
        congr 1
        linear_combination -(δ i' * t) * r')
    linear_combination δ' i * δ i' * key + δ i * δ i' * (-s') + δ' i * δ' i' * r
  · obtain rfl : i' = l := hi'.resolve_right (Ne.symm hii)
    have hn : ∀ {x : ℝ}, |x| = 1 → |-x| = 1 := fun hx => by rw [abs_neg, hx]
    have key := eq_of_image_subset_of_ends hcont hcont' hinj hinj' hsub (Or.inr rfl)
      (hn (habs (hδ' i) (hδ i))) (hn (habs (hδ' i') (hδ i')))
      (fun t ht => by
        rw [(hj t ht).1, (hl _ (sign_mul_mem (hn (habs (hδ' i) (hδ i))) ht)).2]
        congr 1
        linear_combination δ i * t * s')
      (fun t ht => by
        rw [sub_self, (hj t ht).2, (hl _ (sign_mul_mem (hn (habs (hδ' i') (hδ i'))) ht)).1]
        congr 1
        linear_combination -(δ i' * t) * r')
    linear_combination -(δ' i * δ i') * key + δ i * δ i' * (-s') + δ' i * δ' i' * r

/-- **The directions do not change during an isotopy.**  If a family of bands which depends
continuously on a parameter `u` parametrises, for every `u` in `[0, 1]`, a relative framed link
for some directions of the framed points, then the same directions serve for all `u`. -/
theorem exists_sign_forall_isRelLinkParam (hξ : IsFramedPoints I N ξ) {n m : ℕ}
    {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (ha : ∀ j, ∀ p ∈ bandRect, ContinuousOn (fun u => a u j p) (Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∃ δ : Fin k → ℝ, (∀ i, |δ i| = 1) ∧
      IsRelLinkParam I N (fun i t => ξ i (δ i * t)) (b u) (a u)) :
    ∃ δ : Fin k → ℝ, (∀ i, |δ i| = 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, IsRelLinkParam I N (fun i t => ξ i (δ i * t)) (b u) (a u) := by
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ho : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have u0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hneg : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → -t ∈ Icc (-1 : ℝ) 1 := fun ht =>
    ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  obtain ⟨δ, hδ, h0⟩ := h 0 u0
  refine ⟨δ, hδ, fun u hu => ?_⟩
  obtain ⟨ε, hε, hp⟩ := h u hu
  -- a continuous function of the parameter with values in a finite set is constant
  have hconst : ∀ {j : Fin m} {p : ℝ × ℝ} {S : Set W}, p ∈ bandRect → S.Finite →
      (∀ v ∈ Icc (0 : ℝ) 1, a v j p ∈ S) → a u j p = a 0 j p := by
    intro j p S hpr hS hv
    exact isPreconnected_Icc.constant_of_mapsTo hS.isDiscrete (ha j p hpr) hv hu u0
  have hfin : (range fun q : Fin k × Bool => ξ q.1 (if q.2 then 1 else -1)).Finite :=
    finite_range _
  have hval : ∀ {e : ℝ} (i : Fin k), |e| = 1 →
      ξ i e ∈ range fun q : Fin k × Bool => ξ q.1 (if q.2 then 1 else -1) := by
    intro e i he
    rcases eq_or_eq_neg_of_abs_eq he with rfl | rfl
    · exact ⟨(i, true), rfl⟩
    · exact ⟨(i, false), rfl⟩
  have hcorner : ∀ (s : ℝ), s = 0 ∨ s = 1 → ∀ j, a u j (s, 1) = a 0 j (s, 1) := by
    intro s hs j
    refine hconst ⟨by rcases hs with rfl | rfl <;> simp, ho⟩ hfin fun v hv => ?_
    obtain ⟨δ', hδ', h'⟩ := h v hv
    obtain ⟨i, i', hi⟩ := h'.2.2.2.2.2.2.2.1 j
    rcases hs with rfl | rfl
    · rw [(hi 1 ho).1]
      exact hval i (by rw [abs_mul, hδ', abs_neg, abs_one, one_mul])
    · rw [(hi 1 ho).2]
      exact hval i' (by rw [abs_mul, hδ', abs_one, one_mul])
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun j => ?_, fun i => by simpa using h9 i⟩
  obtain ⟨i, i', hi⟩ := h8 j
  obtain ⟨l, l', hl⟩ := h0.2.2.2.2.2.2.2.1 j
  have c0 := hcorner 0 (Or.inl rfl) j
  have c1 := hcorner 1 (Or.inr rfl) j
  rw [(hi 1 ho).1, (hl 1 ho).1] at c0
  rw [(hi 1 ho).2, (hl 1 ho).2] at c1
  obtain ⟨rfl, e0⟩ := hξ.2.2.1 i l _ (sign_mul_mem (hε i) (hneg ho)) _
    (sign_mul_mem (hδ l) (hneg ho)) c0
  obtain ⟨rfl, e1⟩ := hξ.2.2.1 i' l' _ (sign_mul_mem (hε i') ho) _ (sign_mul_mem (hδ l') ho) c1
  have e0' : ε i = δ i := by linarith
  have e1' : ε i' = δ i' := by linarith
  refine ⟨i, i', fun t ht => ?_⟩
  change a u j (0, t) = ξ i (δ i * -t) ∧ a u j (1, t) = ξ i' (δ i' * t)
  rw [← e0', ← e1']
  exact hi t ht

/-- The union of a relative framed link with a trivial framed knot in a coordinate ball which
misses it is a relative framed link with the same framed points. -/
theorem Directed.IsRelLink.union_standardAnnulus {o : Manifold.Orientation I W} {L : Set W}
    (h : Directed.IsRelLink I N ξ L) {φ : EuclideanSpace ℝ (Fin 3) → W} (hφ : IsOrientedBall o φ)
    (hN : φ '' standardBall ⊆ interior N) (hd : Disjoint (φ '' standardBall) L) :
    Directed.IsRelLink I N ξ (L ∪ φ '' standardAnnulus) := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := h
  have hset : bandSet (fun _ : Fin 1 => fun p => φ (tiltedBand 0 p)) = φ '' standardAnnulus := by
    rw [bandSet_comp φ fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
  have hmem : ∀ s t : ℝ, |t| ≤ 1 → φ (tiltedBand 0 (s, t)) ∈ φ '' standardBall := fun s t ht =>
    mem_image_of_mem φ (tiltedBand_mem_standardBall 0 ht)
  have hsub : φ '' standardAnnulus ⊆ φ '' standardBall := by
    rw [← hset]
    rintro _ ⟨-, s, t, ht, rfl⟩
    exact hmem s t ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp
  refine ⟨n + 1, m, Fin.append b fun _ p => φ (tiltedBand 0 p), a,
    ⟨h1.append (SkeinModule.isBandFamily_comp_tiltedBand hφ 0) ?_, fun i s t ht => ?_, h3, h4, h5,
      fun i j s t ht p hp he => ?_, h7, h8, h9⟩, ?_⟩
  · rw [hset]
    exact (hd.mono_left hsub).symm.mono_left subset_union_left
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact h2 i s t ht
    | right i => rw [Fin.append_right]; exact hN (hmem s t ht)
  · induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left] at he
      exact h6 i j s t ht p hp he
    | right i =>
      rw [Fin.append_right] at he
      have h10 := hmem s t ht
      rw [he] at h10
      exact Set.disjoint_left.1 hd h10 (Or.inr ⟨j, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩)
  · rw [bandSet_append, hset, union_right_comm]

/-! ### Systems of bands that meet the intervals either way round -/

namespace EitherWay

variable (I ξ) in
/-- The subset `L` of `W` is a system of bands whose ends are the intervals `ξ i`, each of them
met *either way round*: closed annuli in the interior of `W` and rectangles that meet the boundary
exactly in their two ends, as for `Skein.Directed.IsRelLink`, without a condition on the directions
in which the bands run through the intervals.  Equivalently, `L` is a relative framed link for the
framed points `t ↦ ξ i (δ i * t)`, for some signs `δ i`. -/
def IsLink (L : Set W) : Prop :=
  ∃ δ : Fin k → ℝ, (∀ i, |δ i| = 1) ∧ Directed.IsRelLink I univ (fun i t => ξ i (δ i * t)) L

variable (I ξ) in
/-- Two systems of bands that meet the intervals `ξ i` either way round are joined by a smooth
family of such systems. -/
def BandIsotopic (L L' : Set W) : Prop :=
  ∃ (n m : ℕ) (b : ℝ → Fin n → ℝ × ℝ → W) (a : ℝ → Fin m → ℝ × ℝ → W),
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => b q.1 i q.2) ∧
    (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1))) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∃ δ : Fin k → ℝ, (∀ i, |δ i| = 1) ∧
      IsRelLinkParam I univ (fun i t => ξ i (δ i * t)) (b u) (a u)) ∧
    L = bandSet (b 0) ∪ arcSet (a 0) ∧ L' = bandSet (b 1) ∪ arcSet (a 1)

variable (ξ) in
/-- A skein triple of systems of bands that meet the intervals `ξ i` either way round: as for
`Skein.Directed.IsRelSkeinTriple`, the three systems agree outside an oriented coordinate ball, in
which they are the standard crossing and its two smoothings.  Each of the three may run through the
intervals in directions of its own. -/
def IsSkeinTriple (o : Manifold.Orientation I W) (Lp L0 Li : Set W) : Prop :=
  IsLink I ξ L0 ∧ IsLink I ξ Li ∧
  ∃ φ : EuclideanSpace ℝ (Fin 3) → W, IsOrientedBall o φ ∧
    (∃ (δ : Fin k → ℝ) (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
      (∀ i, |δ i| = 1) ∧ IsRelLinkParam I univ (fun i t => ξ i (δ i * t)) b a ∧
      Lp = bandSet b ∪ arcSet a ∧
      (IsCrossStrip b φ overStrip ∨ IsArcCrossStrip a φ overStrip) ∧
      (IsCrossStrip b φ underStrip ∨ IsArcCrossStrip a φ underStrip)) ∧
    Lp ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) ∧
    L0 ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall) ∧
    Li ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall) ∧
    Lp \ φ '' standardBall = L0 \ φ '' standardBall ∧
    Lp \ φ '' standardBall = Li \ φ '' standardBall

variable (ξ) in
/-- The system of bands `L'`, which meet the intervals `ξ i` either way round, is the disjoint
union of such a system `L` and a trivial framed knot, as for `Skein.Directed.IsRelTrivialUnion`. -/
def IsTrivialUnion (o : Manifold.Orientation I W) (L L' : Set W) : Prop :=
  IsLink I ξ L ∧ IsLink I ξ L' ∧ ∃ φ : EuclideanSpace ℝ (Fin 3) → W, IsOrientedBall o φ ∧
    Disjoint (φ '' standardBall) L ∧ L' = L ∪ φ '' standardAnnulus

variable (o : Manifold.Orientation I W) (ξ) (R : Type*) [CommRing R] (A : Rˣ)

/-- The relations between systems of bands that meet the intervals `ξ i` either way round: the
differences of isotopic systems and the two Kauffman bracket skein relations. -/
def relators : Set ({L : Set W // IsLink I ξ L} →₀ R) :=
  {x | ∃ L L' : {L : Set W // IsLink I ξ L}, BandIsotopic I ξ L.1 L'.1 ∧
      x = Finsupp.single L 1 - Finsupp.single L' 1} ∪
    ({x | ∃ Lp L0 Li : {L : Set W // IsLink I ξ L}, IsSkeinTriple ξ o Lp.1 L0.1 Li.1 ∧
      x = Finsupp.single Lp 1 - (A : R) • Finsupp.single L0 1 -
        ((A⁻¹ : Rˣ) : R) • Finsupp.single Li 1} ∪
    {x | ∃ L L' : {L : Set W // IsLink I ξ L}, IsTrivialUnion ξ o L.1 L'.1 ∧
      x = Finsupp.single L' 1 +
        ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • Finsupp.single L 1})

/-- The Kauffman bracket skein module of the systems of bands that meet the intervals `ξ i`
either way round: the free module on these systems, divided by isotopy and by the two Kauffman
bracket skein relations. -/
def BandModule : Type _ :=
  ({L : Set W // IsLink I ξ L} →₀ R) ⧸ Submodule.span R (relators ξ o R A)
deriving AddCommGroup, Module R

/-- The class of a system of bands that meet the intervals `ξ i` either way round. -/
def BandModule.mk (L : {L : Set W // IsLink I ξ L}) : BandModule ξ o R A :=
  Submodule.Quotient.mk (Finsupp.single L 1)

variable {o ξ R A}

/-- **Common directions for an isotopy.**  A smooth family of systems of bands that meet the
intervals `ξ i` either way round is an isotopy of relative framed links for some directions of
the framed points. -/
theorem BandIsotopic.exists_sign (hξ : IsFramedPoints I univ ξ) {L L' : Set W}
    (h : BandIsotopic I ξ L L') :
    ∃ δ : Fin k → ℝ, (∀ i, |δ i| = 1) ∧
      Directed.RelBandIsotopic I univ (fun i t => ξ i (δ i * t)) L L' := by
  obtain ⟨n, m, b, a, hb, ha, hp, hL, hL'⟩ := h
  obtain ⟨δ, hδ, h⟩ := exists_sign_forall_isRelLinkParam hξ (fun j p hp =>
    (ha j).continuousOn.comp (f := fun u : ℝ => ((u, p) : ℝ × ℝ × ℝ)) (by fun_prop)
      fun u _ => ⟨mem_univ _, hp⟩) hp
  exact ⟨δ, hδ, n, m, b, a, hb, ha, h, hL, hL'⟩

/-- **Common directions for a skein triple.**  Three systems of bands that meet the intervals
`ξ i` either way round and form a skein triple are a skein triple of relative framed links for
some directions of the framed points. -/
theorem IsSkeinTriple.exists_sign {Lp L0 Li : Set W} (h : IsSkeinTriple ξ o Lp L0 Li) :
    ∃ δ : Fin k → ℝ, (∀ i, |δ i| = 1) ∧
      Directed.IsRelSkeinTriple o univ (fun i t => ξ i (δ i * t)) Lp L0 Li := by
  obtain ⟨⟨δ₀, -, h0⟩, ⟨δ₁, -, hi⟩, φ, hφ, ⟨δ, n, m, b, a, hδ, hp, hL, hs1, hs2⟩, e1, e2, e3,
    e4, e5⟩ := h
  exact exists_isRelSkeinTriple hδ h0 hi hφ (by simp) hp hL hs1 hs2 e1 e2 e3 e4 e5

/-- **Common directions for a trivial component.** -/
theorem IsTrivialUnion.exists_sign {L L' : Set W} (h : IsTrivialUnion ξ o L L') :
    ∃ δ : Fin k → ℝ, (∀ i, |δ i| = 1) ∧
      Directed.IsRelTrivialUnion o univ (fun i t => ξ i (δ i * t)) L L' := by
  obtain ⟨⟨δ, hδ, hL⟩, -, φ, hφ, hd, rfl⟩ := h
  have hN : φ '' standardBall ⊆ interior univ := by
    rw [interior_univ]
    exact subset_univ _
  exact ⟨δ, hδ, hL, hL.union_standardAnnulus hφ hN hd, φ, hφ, hN, hd, rfl⟩

/-! ### The relative skein modules for the choices of directions -/

/-- The class of a subset of `W` in the module of the systems of bands that meet the intervals
`ξ i` either way round, and `0` if the subset is not such a system. -/
def BandModule.ofSet (ξ : Fin k → ℝ → W) (o : Manifold.Orientation I W) (R : Type*) [CommRing R]
    (A : Rˣ) (L : Set W) : BandModule ξ o R A :=
  open Classical in if h : IsLink I ξ L then BandModule.mk ξ o R A ⟨L, h⟩ else 0

/-- The class of a system of bands that meet the intervals `ξ i` either way round. -/
theorem BandModule.ofSet_coe (L : {L : Set W // IsLink I ξ L}) :
    BandModule.ofSet ξ o R A L.1 = BandModule.mk ξ o R A L :=
  dif_pos L.2

/-- The linear map to the module of the systems of bands that meet the intervals `ξ i` either way
round from the relative skein module of framed points `η` which are the intervals `ξ i` with some
directions. -/
def BandModule.ofDirected {η : Fin k → ℝ → W} {δ : Fin k → ℝ} (hδ : ∀ i, |δ i| = 1)
    (hη : η = fun i t => ξ i (δ i * t)) (o : Manifold.Orientation I W) (R : Type*) [CommRing R]
    (A : Rˣ) : Directed.RelSkeinModule o univ η R A →ₗ[R] BandModule ξ o R A :=
  Directed.RelSkeinModule.lift (BandModule.ofSet ξ o R A)
    (fun L L' h => by
      subst hη
      obtain ⟨n, m, b, a, hb, ha, hp, hL, hL'⟩ := h
      have h1 : IsLink I ξ L := ⟨δ, hδ, n, m, _, _, hp 0 (left_mem_Icc.2 zero_le_one), hL⟩
      have h2 : IsLink I ξ L' := ⟨δ, hδ, n, m, _, _, hp 1 (right_mem_Icc.2 zero_le_one), hL'⟩
      rw [BandModule.ofSet_coe ⟨L, h1⟩, BandModule.ofSet_coe ⟨L', h2⟩]
      exact (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl ⟨⟨L, h1⟩, ⟨L', h2⟩,
        ⟨n, m, b, a, hb, ha, fun u hu => ⟨δ, hδ, hp u hu⟩, hL, hL'⟩, rfl⟩)))
    (fun Lp L0 Li h => by
      subst hη
      have h1 : IsLink I ξ Lp := ⟨δ, hδ, h.isRelLink_pos⟩
      obtain ⟨h0, hi, φ, hφ, -, ⟨n, m, b, a, hp, hL, hs⟩, hrest⟩ := h
      have h2 : IsLink I ξ L0 := ⟨δ, hδ, h0⟩
      have h3 : IsLink I ξ Li := ⟨δ, hδ, hi⟩
      rw [BandModule.ofSet_coe ⟨Lp, h1⟩, BandModule.ofSet_coe ⟨L0, h2⟩,
        BandModule.ofSet_coe ⟨Li, h3⟩]
      refine (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inr (Or.inl
        ⟨⟨Lp, h1⟩, ⟨L0, h2⟩, ⟨Li, h3⟩, ⟨h2, h3, φ, hφ, ⟨δ, n, m, b, a, hδ, hp, hL, hs⟩, hrest⟩,
          ?_⟩)))
      rw [sub_sub])
    (fun L L' h => by
      subst hη
      obtain ⟨hL, hL', φ, hφ, -, hrest⟩ := h
      have h1 : IsLink I ξ L := ⟨δ, hδ, hL⟩
      have h2 : IsLink I ξ L' := ⟨δ, hδ, hL'⟩
      rw [BandModule.ofSet_coe ⟨L, h1⟩, BandModule.ofSet_coe ⟨L', h2⟩]
      refine (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inr (Or.inr
        ⟨⟨L, h1⟩, ⟨L', h2⟩, ⟨h1, h2, φ, hφ, hrest⟩, ?_⟩)))
      rw [sub_neg_eq_add])

/-! ### Two framed points -/

section Two

variable {ξ : Fin 2 → ℝ → W}

/-- Two framed points, the first of them run through in the other direction. -/
def turned (ξ : Fin 2 → ℝ → W) : Fin 2 → ℝ → W := fun i t => ξ i ((![-1, 1] : Fin 2 → ℝ) i * t)

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- Two framed points have, up to a change of both directions, two choices of directions. -/
theorem redirect_cases {δ : Fin 2 → ℝ} (hδ : ∀ i, |δ i| = 1) {p : (Fin 2 → ℝ → W) → Prop}
    (hp : ∀ η, p η → p fun i t => η i (-t)) (h : p fun i t => ξ i (δ i * t)) :
    p ξ ∨ p (turned ξ) := by
  have key : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → p fun i t => ξ i (δ i * (ε * t)) := by
    rintro ε (rfl | rfl)
    · simpa using h
    · simpa using hp _ h
  have h1 := key (δ 1) (eq_or_eq_neg_of_abs_eq (hδ 1))
  have s1 : δ 1 * δ 1 = 1 := mul_self_eq_one_of_abs_eq_one (hδ 1)
  rcases eq_or_eq_neg_of_abs_eq (hδ 0) with e0 | e0 <;>
    rcases eq_or_eq_neg_of_abs_eq (hδ 1) with e1 | e1
  · left
    convert h1 using 3 with i t
    fin_cases i <;> simp [e0, e1]
  · right
    convert h1 using 3 with i t
    fin_cases i <;> simp [e0, e1, turned]
  · right
    convert h1 using 3 with i t
    fin_cases i <;> simp [e0, e1, turned]
  · left
    convert h1 using 3 with i t
    fin_cases i <;> simp [e0, e1]

/-- A subset of `W` is not a relative framed link for both choices of directions of two framed
points. -/
theorem not_isRelLink_turned (hξ : IsFramedPoints I N ξ) {L : Set W}
    (h : Directed.IsRelLink I N ξ L) : ¬ Directed.IsRelLink I N (turned ξ) L := by
  rintro ⟨n', m', b', a', h', hL'⟩
  obtain ⟨n, m, b, a, h, rfl⟩ := h
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨j, -⟩ := h.2.2.2.2.2.2.2.2 0
  obtain ⟨i, i', hi⟩ := h.2.2.2.2.2.2.2.1 j
  have hii : i ≠ i' := by
    rintro rfl
    have := (h.2.2.2.2.1 j j (0, 0) ⟨left_mem_Icc.2 zero_le_one, hz⟩ (1, 0)
      ⟨right_mem_Icc.2 zero_le_one, hz⟩ (by rw [(hi 0 hz).1, (hi 0 hz).2, neg_zero])).2
    simp at this
  have key := IsRelLinkParam.mul_eq_mul_of_union_eq hξ (δ := fun _ => 1) (δ' := ![-1, 1])
    (fun _ => abs_one) (fun i => by fin_cases i <;> simp) (by simpa using h) h' hL'
    (j := j) (i := i) (i' := i') (by simpa using hi)
  fin_cases i <;> fin_cases i' <;> first | exact hii rfl | norm_num at key

/-- **Two framed points: bands of both parities.**  Let `ξ` be two framed points on the boundary of
`W`.  The skein module of the systems of bands that meet the two intervals either way round is the
product of the two relative skein modules for the two choices of directions. -/
theorem exists_linearEquiv_prod (hξ : IsFramedPoints I univ ξ) (o : Manifold.Orientation I W)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : BandModule ξ o R A ≃ₗ[R]
        Directed.RelSkeinModule o univ ξ R A × Directed.RelSkeinModule o univ (turned ξ) R A,
      ∀ L : {L : Set W // IsLink I ξ L}, e (BandModule.mk ξ o R A L) =
        (Directed.RelSkeinModule.mk o univ ξ R A L.1,
          Directed.RelSkeinModule.mk o univ (turned ξ) R A L.1) := by
  have hone : ∀ i : Fin 2, |(fun _ => 1 : Fin 2 → ℝ) i| = 1 := fun _ => abs_one
  have hturn : ∀ i : Fin 2, |(![-1, 1] : Fin 2 → ℝ) i| = 1 := fun i => by fin_cases i <;> simp
  have z1 : ∀ {L}, Directed.IsRelLink I univ ξ L →
      Directed.RelSkeinModule.mk o univ (turned ξ) R A L = 0 :=
    fun h => Directed.RelSkeinModule.mk_eq_zero_of_not_isRelLink _ _ _ _ _
      (not_isRelLink_turned hξ h)
  have z2 : ∀ {L}, Directed.IsRelLink I univ (turned ξ) L →
      Directed.RelSkeinModule.mk o univ ξ R A L = 0 :=
    fun h => Directed.RelSkeinModule.mk_eq_zero_of_not_isRelLink _ _ _ _ _
      fun h' => not_isRelLink_turned hξ h' h
  let f : Set W → Directed.RelSkeinModule o univ ξ R A ×
      Directed.RelSkeinModule o univ (turned ξ) R A := fun L =>
    (Directed.RelSkeinModule.mk o univ ξ R A L, Directed.RelSkeinModule.mk o univ (turned ξ) R A L)
  have hker : Submodule.span R (relators ξ o R A) ≤ LinearMap.ker
      (Finsupp.linearCombination R fun L : {L : Set W // IsLink I ξ L} => f L.1) := by
    rw [Submodule.span_le]
    rintro x (⟨L, L', h, rfl⟩ | ⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩)
    · obtain ⟨δ, hδ, h⟩ := h.exists_sign hξ
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single,
        one_smul, sub_eq_zero]
      rcases redirect_cases hδ (p := fun η => Directed.RelBandIsotopic I univ η L.1 L'.1)
        (fun η h => h.comp_neg) h with h | h
      · exact Prod.ext (Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic _ _ _ _ _ h)
          ((z1 h.isRelLink_fst).trans (z1 h.isRelLink_snd).symm)
      · exact Prod.ext ((z2 h.isRelLink_fst).trans (z2 h.isRelLink_snd).symm)
          (Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic _ _ _ _ _ h)
    · obtain ⟨δ, hδ, h⟩ := h.exists_sign
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul,
        Finsupp.linearCombination_single, one_smul]
      rw [sub_sub, sub_eq_zero]
      rcases redirect_cases hδ (p := fun η => Directed.IsRelSkeinTriple o univ η Lp.1 L0.1 Li.1)
        (fun η h => h.comp_neg) h with h | h
      · refine Prod.ext (Directed.RelSkeinModule.mk_eq_of_isRelSkeinTriple _ _ _ _ _ h) ?_
        simp [f, z1 h.isRelLink_pos, z1 h.1, z1 h.2.1]
      · refine Prod.ext ?_ (Directed.RelSkeinModule.mk_eq_of_isRelSkeinTriple _ _ _ _ _ h)
        simp [f, z2 h.isRelLink_pos, z2 h.1, z2 h.2.1]
    · obtain ⟨δ, hδ, h⟩ := h.exists_sign
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_smul,
        Finsupp.linearCombination_single, one_smul]
      rw [← eq_neg_iff_add_eq_zero]
      rcases redirect_cases hδ (p := fun η => Directed.IsRelTrivialUnion o univ η L.1 L'.1)
        (fun η h => ⟨h.1.comp_neg, h.2.1.comp_neg, h.2.2⟩) h with h | h
      · refine Prod.ext (Directed.RelSkeinModule.mk_eq_of_isRelTrivialUnion _ _ _ _ _ h) ?_
        simp [f, z1 h.1, z1 h.2.1]
      · refine Prod.ext ?_ (Directed.RelSkeinModule.mk_eq_of_isRelTrivialUnion _ _ _ _ _ h)
        simp [f, z2 h.1, z2 h.2.1]
  let F : BandModule ξ o R A →ₗ[R]
      Directed.RelSkeinModule o univ ξ R A × Directed.RelSkeinModule o univ (turned ξ) R A :=
    (Submodule.span R (relators ξ o R A)).liftQ _ hker
  have hF : ∀ L : {L : Set W // IsLink I ξ L}, F (BandModule.mk ξ o R A L) = f L.1 := fun L => by
    change Finsupp.linearCombination R (fun L : {L : Set W // IsLink I ξ L} => f L.1)
      (Finsupp.single L 1) = f L.1
    rw [Finsupp.linearCombination_single, one_smul]
  let G₁ := BandModule.ofDirected (ξ := ξ) (η := ξ) hone (by simp) o R A
  let G₂ := BandModule.ofDirected (ξ := ξ) (η := turned ξ) hturn rfl o R A
  have hG₁ : ∀ {L} (h : Directed.IsRelLink I univ ξ L),
      G₁ (Directed.RelSkeinModule.mk o univ ξ R A L) =
      BandModule.ofSet ξ o R A L := fun h => Directed.RelSkeinModule.lift_mk _ _ _ _ h
  have hG₂ : ∀ {L} (h : Directed.IsRelLink I univ (turned ξ) L),
      G₂ (Directed.RelSkeinModule.mk o univ (turned ξ) R A L) = BandModule.ofSet ξ o R A L :=
    fun h => Directed.RelSkeinModule.lift_mk _ _ _ _ h
  refine ⟨LinearEquiv.ofLinearMap F (G₁.coprod G₂) ?_ ?_, hF⟩
  · refine LinearMap.prod_ext (Directed.RelSkeinModule.hom_ext fun L hL => ?_)
      (Directed.RelSkeinModule.hom_ext fun L hL => ?_)
    · have hL' : IsLink I ξ L := ⟨fun _ => 1, hone, by simpa using hL⟩
      simp only [LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.inl_apply, map_zero,
        add_zero, LinearMap.id_apply]
      rw [hG₁ hL, BandModule.ofSet_coe ⟨L, hL'⟩, hF]
      exact Prod.ext rfl (z1 hL)
    · have hL' : IsLink I ξ L := ⟨_, hturn, hL⟩
      simp only [LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.inr_apply, map_zero,
        zero_add, LinearMap.id_apply]
      rw [hG₂ hL, BandModule.ofSet_coe ⟨L, hL'⟩, hF]
      exact Prod.ext (z2 hL) rfl
  · refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun L => LinearMap.ext_ring ?_)
    change (G₁.coprod G₂) (F (BandModule.mk ξ o R A L)) = BandModule.mk ξ o R A L
    rw [hF]
    obtain ⟨δ, hδ, h⟩ := L.2
    change G₁ (Directed.RelSkeinModule.mk o univ ξ R A L.1) +
      G₂ (Directed.RelSkeinModule.mk o univ (turned ξ) R A L.1) = _
    rcases redirect_cases hδ (p := fun η => Directed.IsRelLink I univ η L.1)
      (fun η h => h.comp_neg) h
      with h | h
    · rw [hG₁ h, z1 h, map_zero, add_zero, BandModule.ofSet_coe]
    · rw [hG₂ h, z2 h, map_zero, zero_add, BandModule.ofSet_coe]

end Two

end EitherWay

end Skein
