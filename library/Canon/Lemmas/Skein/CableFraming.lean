/-
The framing and the self-linking of parallel copies of bands in Euclidean 3-space.
-/
import Canon.Lemmas.Analysis.GaussLinking.VerticalTranslate
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.CableBands
import Canon.Lemmas.Skein.Framing

/-!
# Linking numbers of parallel sub-bands

A band of a family of bands in Euclidean 3-space is swept out by the closed curves
`s ↦ b i (s, t)`, `|t| ≤ 1`.  Any two different ones among them are linked exactly as the two
edges of the band are: their Gauss linking integral is `4π` times the framing of the band.  Hence
thinner bands inside a band inherit its framing, and two disjoint ones among them are linked as
often as the band is twisted.

* `Skein.IsBandFamily.gaussLinking_edgeCurve_of_ne`: two different curves of one band have the
  Gauss linking integral of its two edges.
* `Skein.framingIntegral_subBandFamily`, `Skein.totalLinkingIntegral_subBandFamily`: the framing
  integral and the total linking integral of a family of sub-bands, with `k i` sub-bands inside
  the `i`-th band.
* `Skein.IsBandFamily.exists_linkingMatrix_cableBands`: the total framing and the total
  self-linking of every framed link swept out by the parallel sub-bands `Skein.cableBands b k`
  are the linear and the quadratic form of one integer matrix, the linking matrix of the bands.
* `Skein.FramedLink.selfLinking_union_add_vertical`: putting a second copy of a framed link far
  above it doubles the total self-linking.
-/

open Set Topology

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open Knot (coords3 coords3_injective coords3_apply)

open GaussLinking

variable {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

namespace IsBandFamily

/-- The Gauss linking integral of two curves `s ↦ b i (s, t)`, `s ↦ b i (s, t')` of one band,
the first on the side of the edge `t = 1` of the second, is that of the two edges of the band. -/
theorem gaussLinking_edgeCurve_of_lt (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (i : Fin n) {t t' : ℝ} (ht : t ≤ 1) (ht' : -1 ≤ t') (h : t' < t) :
    gaussLinking 1 (edgeCurve b i t) (edgeCurve b i t') =
      gaussLinking 1 (edgeCurve b i 1) (edgeCurve b i (-1)) := by
  have habs : |t'| ≤ 1 := abs_le.2 ⟨ht', by linarith⟩
  have h1 := gaussLinking_eq_of_disjoint_on_uIcc (T := 1)
    (c₁ := fun v s => edgeCurve b i v s) (c₂ := fun _ s => edgeCurve b i t' s)
    (hb.contDiff_edgeCurve i ENat.LEInfty.out)
    ((hb.contDiff_edgeCurve_apply i t' ENat.LEInfty.out).comp contDiff_snd)
    (fun v s => hb.edgeCurve_add_one i v s) (fun _ s => hb.edgeCurve_add_one i t' s)
    (u := t) (u' := 1) (fun v hv s s' => by
      rw [uIcc_of_le ht] at hv
      exact hb.edgeCurve_ne (abs_le.2 ⟨by linarith [hv.1], hv.2⟩) habs
        (Or.inr (by linarith [hv.1] : t' < v).ne') s s')
  have h2 := gaussLinking_eq_of_disjoint_on_uIcc (T := 1)
    (c₁ := fun _ s => edgeCurve b i 1 s) (c₂ := fun v s => edgeCurve b i v s)
    ((hb.contDiff_edgeCurve_apply i 1 ENat.LEInfty.out).comp contDiff_snd)
    (hb.contDiff_edgeCurve i ENat.LEInfty.out)
    (fun _ s => hb.edgeCurve_add_one i 1 s) (fun v s => hb.edgeCurve_add_one i v s)
    (u := t') (u' := -1) (fun v hv s s' => by
      rw [uIcc_of_ge ht'] at hv
      exact hb.edgeCurve_ne (by simp) (abs_le.2 ⟨hv.1, by linarith [hv.2]⟩)
        (Or.inr (by linarith [hv.2] : v < 1).ne') s s')
  exact h1.trans h2

/-- **Parallel curves of a band are linked as its edges are.**  Any two different curves
`s ↦ b i (s, t)`, `s ↦ b i (s, t')`, `|t|, |t'| ≤ 1`, of one band of a family of bands in
Euclidean 3-space have the Gauss linking integral of the two edges of the band. -/
theorem gaussLinking_edgeCurve_of_ne (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (i : Fin n) {t t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) (h : t ≠ t') :
    gaussLinking 1 (edgeCurve b i t) (edgeCurve b i t') =
      gaussLinking 1 (edgeCurve b i 1) (edgeCurve b i (-1)) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [gaussLinking_symm zero_le_one (hb.contDiff_edgeCurve_apply i t ENat.LEInfty.out)
      (hb.contDiff_edgeCurve_apply i t' ENat.LEInfty.out)
      (fun s s' => hb.edgeCurve_ne ht ht' (Or.inr h.ne) s s')]
    exact hb.gaussLinking_edgeCurve_of_lt i (abs_le.1 ht').2 (abs_le.1 ht).1 h
  · exact hb.gaussLinking_edgeCurve_of_lt i (abs_le.1 ht).2 (abs_le.1 ht').1 h

/-- The Gauss linking integral of a curve `s ↦ b i (s, t)` of one band and a curve
`s ↦ b j (s, t')` of the same or of another band of the family, `t ≠ t'` if the bands are the
same, is that of the edge `t = 1` of the first band and the edge `t = -1` of the second. -/
theorem gaussLinking_edgeCurve_eq_edges (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (i j : Fin n) {t t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) (h : i = j → t ≠ t') :
    gaussLinking 1 (edgeCurve b i t) (edgeCurve b j t') =
      gaussLinking 1 (edgeCurve b i 1) (edgeCurve b j (-1)) := by
  by_cases hij : i = j
  · subst hij
    exact hb.gaussLinking_edgeCurve_of_ne i ht ht' (h rfl)
  · rw [hb.gaussLinking_edgeCurve_eq hij ht ht',
      hb.gaussLinking_edgeCurve_eq hij (by simp : |(1 : ℝ)| ≤ 1) (by simp : |(-1 : ℝ)| ≤ 1)]

end IsBandFamily

/-- The curves of a sub-band parametrised over `[-1, 1]` are curves of the band: the curve at
`t` is the curve of the band at `(u + v) / 2 + (v - u) / 2 * t`. -/
theorem edgeCurve_subBandFamily (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (k : Fin n → ℕ)
    (u v : Fin n → ℕ → ℝ) (l : Fin (∑ i, k i)) (t : ℝ) :
    edgeCurve (subBandFamily b k (-1) 1 u v) l t =
      edgeCurve b (finSigmaFinEquiv.symm l).1
        ((u (finSigmaFinEquiv.symm l).1 (finSigmaFinEquiv.symm l).2 +
          v (finSigmaFinEquiv.symm l).1 (finSigmaFinEquiv.symm l).2) / 2 +
          (v (finSigmaFinEquiv.symm l).1 (finSigmaFinEquiv.symm l).2 -
            u (finSigmaFinEquiv.symm l).1 (finSigmaFinEquiv.symm l).2) / 2 * t) := by
  funext s
  simp only [edgeCurve, subBandFamily, subBand, widthAffine_apply]
  congr 3
  ring

/-- The edge `t = 1` of a sub-band over `[u, v]` is the curve of the band at `v`. -/
theorem edgeCurve_subBandFamily_one (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (k : Fin n → ℕ) (u v : Fin n → ℕ → ℝ) (l : Fin (∑ i, k i)) :
    edgeCurve (subBandFamily b k (-1) 1 u v) l 1 =
      edgeCurve b (finSigmaFinEquiv.symm l).1
        (v (finSigmaFinEquiv.symm l).1 (finSigmaFinEquiv.symm l).2) := by
  rw [edgeCurve_subBandFamily]
  congr 1
  ring

/-- The edge `t = -1` of a sub-band over `[u, v]` is the curve of the band at `u`. -/
theorem edgeCurve_subBandFamily_neg_one (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (k : Fin n → ℕ) (u v : Fin n → ℕ → ℝ) (l : Fin (∑ i, k i)) :
    edgeCurve (subBandFamily b k (-1) 1 u v) l (-1) =
      edgeCurve b (finSigmaFinEquiv.symm l).1
        (u (finSigmaFinEquiv.symm l).1 (finSigmaFinEquiv.symm l).2) := by
  rw [edgeCurve_subBandFamily]
  congr 1
  ring

/-- A sum over the index set of a family of sub-bands of a function of the band alone counts
each band as often as it has sub-bands. -/
theorem sum_finSigmaFinEquiv_symm_fst {R : Type*} [CommSemiring R] (k : Fin n → ℕ)
    (f : Fin n → R) :
    ∑ l : Fin (∑ i, k i), f (finSigmaFinEquiv.symm l).1 = ∑ i, (k i : R) * f i := by
  rw [Fintype.sum_equiv finSigmaFinEquiv.symm (fun l => f (finSigmaFinEquiv.symm l).1)
    (fun x : (i : Fin n) × Fin (k i) => f x.1) (fun _ => rfl), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Sub-bands inherit the framing.**  Let `b` be a family of bands in Euclidean 3-space and
take `k i` sub-bands of the `i`-th band, over nondegenerate intervals `[u i j, v i j]` inside
`[-1, 1]`.  The framing integral of the family of sub-bands is the sum over the bands of `k i`
times the Gauss linking integral of the two edges of the `i`-th band. -/
theorem framingIntegral_subBandFamily (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (k : Fin n → ℕ) (u v : Fin n → ℕ → ℝ) (huv : ∀ i, ∀ j < k i, u i j < v i j)
    (hu : ∀ i, ∀ j < k i, -1 ≤ u i j) (hv : ∀ i, ∀ j < k i, v i j ≤ 1) :
    framingIntegral (subBandFamily b k (-1) 1 u v) =
      ∑ i, (k i : ℝ) * gaussLinking 1 (edgeCurve b i 1) (edgeCurve b i (-1)) := by
  rw [← sum_finSigmaFinEquiv_symm_fst k
    fun i => gaussLinking 1 (edgeCurve b i 1) (edgeCurve b i (-1))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [edgeCurve_subBandFamily_one, edgeCurve_subBandFamily_neg_one]
  have hl := (finSigmaFinEquiv.symm l).2.isLt
  exact hb.gaussLinking_edgeCurve_of_lt _ (hv _ _ hl) (hu _ _ hl) (huv _ _ hl)

/-- **Sub-bands of one band are linked as the band is twisted.**  Let `b` be a family of bands in
Euclidean 3-space and take `k i` sub-bands of the `i`-th band, over pairwise disjoint
nondegenerate intervals `[u i j, v i j]` inside `[-1, 1]`.  The total linking integral of the
family of sub-bands is the sum over all pairs of bands of `k i * k j` times the Gauss linking
integral of the edge `t = 1` of the `i`-th band and the edge `t = -1` of the `j`-th band. -/
theorem totalLinkingIntegral_subBandFamily (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (k : Fin n → ℕ) (u v : Fin n → ℕ → ℝ) (huv : ∀ i, ∀ j < k i, u i j < v i j)
    (hu : ∀ i, ∀ j < k i, -1 ≤ u i j) (hv : ∀ i, ∀ j < k i, v i j ≤ 1)
    (hdisj : ∀ i, ∀ j < k i, ∀ j' < k i, j ≠ j' →
      Disjoint (Icc (u i j) (v i j)) (Icc (u i j') (v i j'))) :
    totalLinkingIntegral (subBandFamily b k (-1) 1 u v) =
      ∑ i, ∑ j, (k i : ℝ) * ((k j : ℝ) *
        gaussLinking 1 (edgeCurve b i 1) (edgeCurve b j (-1))) := by
  have hterm : ∀ l l' : Fin (∑ i, k i),
      gaussLinking 1 (edgeCurve (subBandFamily b k (-1) 1 u v) l 1)
        (edgeCurve (subBandFamily b k (-1) 1 u v) l' (-1)) =
      gaussLinking 1 (edgeCurve b (finSigmaFinEquiv.symm l).1 1)
        (edgeCurve b (finSigmaFinEquiv.symm l').1 (-1)) := by
    intro l l'
    rw [edgeCurve_subBandFamily_one, edgeCurve_subBandFamily_neg_one]
    obtain ⟨i, j⟩ := finSigmaFinEquiv.symm l
    obtain ⟨i', j'⟩ := finSigmaFinEquiv.symm l'
    have hj := j.isLt
    have hj' := j'.isLt
    refine hb.gaussLinking_edgeCurve_eq_edges i i'
      (abs_le.2 ⟨by linarith [hu i j hj, huv i j hj], hv i j hj⟩)
      (abs_le.2 ⟨hu i' j' hj', by linarith [hv i' j' hj', huv i' j' hj']⟩) ?_
    rintro rfl heq
    simp only at heq
    by_cases hjj : (j : ℕ) = j'
    · rw [hjj] at heq
      linarith [huv i j' hj']
    · refine Set.disjoint_left.1 (hdisj i j hj j' hj' hjj)
        (right_mem_Icc.2 (huv i j hj).le) ?_
      rw [heq]
      exact left_mem_Icc.2 (huv i j' hj').le
  unfold totalLinkingIntegral
  simp only [hterm]
  rw [sum_finSigmaFinEquiv_symm_fst k fun i => ∑ l' : Fin (∑ i, k i),
    gaussLinking 1 (edgeCurve b i 1) (edgeCurve b (finSigmaFinEquiv.symm l').1 (-1))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_finSigmaFinEquiv_symm_fst k fun j =>
    gaussLinking 1 (edgeCurve b i 1) (edgeCurve b j (-1)), Finset.mul_sum]

namespace IsBandFamily

/-- **The linking matrix of a family of bands.**  There are integers `lam i j` such that the Gauss
linking integral of the edge `t = 1` of the `i`-th band and the edge `t = -1` of the `j`-th band
is `4π * lam i j`: the framings of the bands on the diagonal, the linking numbers of the cores
off it. -/
theorem exists_linkingMatrix (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) :
    ∃ lam : Fin n → Fin n → ℤ, ∀ i j,
      gaussLinking 1 (edgeCurve b i 1) (edgeCurve b j (-1)) = 4 * Real.pi * lam i j := by
  choose lam hlam using fun i j => hb.exists_int_gaussLinking_edgeCurve i j
  exact ⟨lam, hlam⟩

/-- **Parallel copies along the framing, in linking numbers.**  A family of bands in Euclidean
3-space has an integer matrix `lam` such that every framed link swept out by the parallel
sub-bands `cableBands b k`, `k i` of them inside the `i`-th band, has total framing
`∑ i, k i * lam i i` and total self-linking number `∑ i, ∑ j, k i * k j * lam i j` modulo `4`.
So every parallel copy of a band has the framing of the band, and two parallel copies of one band
are linked as often as the band is twisted. -/
theorem exists_linkingMatrix_cableBands (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) :
    ∃ lam : Fin n → Fin n → ℤ, ∀ (k : Fin n → ℕ)
      (L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))),
      (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet (Skein.cableBands b k) →
      L.framing = ∑ i, (k i : ℤ) * lam i i ∧
        L.selfLinking = ((∑ i, ∑ j, (k i : ℤ) * ((k j : ℤ) * lam i j) : ℤ) : ZMod 4) := by
  obtain ⟨lam, hlam⟩ := hb.exists_linkingMatrix
  have hlt : ∀ (k : Fin n → ℕ) (i : Fin n), ∀ j < k i,
      stripCentre (k i) j - stripWidth (k i) < stripCentre (k i) j + stripWidth (k i) :=
    fun k i j hj => by
      have := stripWidth_pos (lt_of_le_of_lt (Nat.zero_le _) hj)
      linarith
  refine ⟨lam, fun k L hL => ⟨?_, ?_⟩⟩
  · refine L.framing_eq_of_framingIntegral_eq (hb.cableBands k) hL ?_
    unfold Skein.cableBands
    rw [framingIntegral_subBandFamily hb k _ _ (hlt k)
      (fun i j hj => neg_one_le_stripCentre_sub hj) (fun i j hj => stripCentre_add_le_one hj)]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hlam]
    ring
  · refine L.selfLinking_eq (hb.cableBands k) hL ?_
    unfold Skein.cableBands
    rw [totalLinkingIntegral_subBandFamily hb k _ _ (hlt k)
      (fun i j hj => neg_one_le_stripCentre_sub hj) (fun i j hj => stripCentre_add_le_one hj)
      (fun i j hj j' hj' hne => by
        have hk : 0 < k i := lt_of_le_of_lt (Nat.zero_le _) hj
        rcases lt_or_gt_of_ne hne with h | h
        · exact disjoint_Icc_of_lt (stripCentre_add_lt_sub hk h)
        · exact (disjoint_Icc_of_lt (stripCentre_add_lt_sub hk h)).symm)]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hlam]
    ring

end IsBandFamily

/-! ### A second copy far above -/

/-- A translate of a family of bands of Euclidean 3-space is a family of bands. -/
theorem IsBandFamily.add_const (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (w : EuclideanSpace ℝ (Fin 3)) :
    IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun i p => b i p + w) := by
  refine hb.comp_of_injOn (f := fun x => x + w) (contMDiff_id.add contMDiff_const)
    (add_left_injective w).injOn (fun x _ => ?_) (fun x _ => BoundarylessManifold.isInteriorPoint)
  have h : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun x => x + w) x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
  rw [h]
  exact Function.injective_id

/-- The curves of a translated family of bands are the translated curves. -/
theorem edgeCurve_add_const (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 3)) (i : Fin n) (t : ℝ) :
    edgeCurve (fun i p => b i p + w) i t = fun s => edgeCurve b i t s + coords3 w := by
  funext s
  simp only [edgeCurve, map_add]

/-- The coordinates of the vertical vector of height `h`. -/
theorem coords3_single_two (h : ℝ) : coords3 (EuclideanSpace.single 2 h) = (0, 0, h) := by
  simp [coords3_apply]

/-- The third coordinate of a point of a curve of a band. -/
theorem edgeCurve_snd_snd (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (t s : ℝ) :
    (edgeCurve b i t s).2.2 = b i (s, t) 2 := by
  simp [edgeCurve, coords3_apply]

/-- **Bands far above are not linked with the bands below.**  Let `b` be a family of bands in
Euclidean 3-space whose points differ in height by at most `M`, and let `h > M`.  The Gauss
linking integral of an edge of a band and an edge of a band lifted by `h` vanishes, in either
order. -/
theorem IsBandFamily.gaussLinking_edgeCurve_add_vertical
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) {M h : ℝ}
    (hM : ∀ x ∈ bandSet b, ∀ y ∈ bandSet b, x 2 - y 2 ≤ M) (hMh : M < h) (i j : Fin n)
    {t t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) :
    gaussLinking 1 (edgeCurve b i t) (fun s => edgeCurve b j t' s + (0, 0, h)) = 0 ∧
      gaussLinking 1 (fun s => edgeCurve b i t s + (0, 0, h)) (edgeCurve b j t') = 0 := by
  have hper : ∀ (i : Fin n) (t : ℝ), Function.Periodic (edgeCurve b i t) 1 := fun i t s =>
    hb.edgeCurve_add_one i t s
  have hsm : ∀ (i : Fin n) (t : ℝ), ContDiff ℝ 2 (edgeCurve b i t) := fun i t =>
    hb.contDiff_edgeCurve_apply i t ENat.LEInfty.out
  have hdiff : ∀ (i j : Fin n) {t t' : ℝ}, |t| ≤ 1 → |t'| ≤ 1 → ∀ s s',
      (edgeCurve b i t s).2.2 - (edgeCurve b j t' s').2.2 ≤ M := fun i j t t' ht ht' s s' => by
    rw [edgeCurve_snd_snd, edgeCurve_snd_snd]
    exact hM _ ⟨i, s, t, ht, rfl⟩ _ ⟨j, s', t', ht', rfl⟩
  refine ⟨gaussLinking_add_vertical_eq_zero one_pos (hsm i t) (hsm j t') (hper i t) (hper j t')
    (hdiff i j ht ht') hMh, ?_⟩
  rw [gaussLinking_symm zero_le_one (((hsm i t).add contDiff_const).of_le (by norm_num))
    ((hsm j t').of_le (by norm_num)) (fun s s' heq => ?_)]
  · exact gaussLinking_add_vertical_eq_zero one_pos (hsm j t') (hsm i t) (hper j t') (hper i t)
      (hdiff j i ht' ht) hMh
  · have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) heq
    simp only [Prod.snd_add] at h3
    linarith [hdiff j i ht' ht s' s]

/-- A family of bands of Euclidean 3-space whose points differ in height by at most `M`,
together with its translate by a height `h > M`, is a family of bands. -/
theorem IsBandFamily.append_add_vertical (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    {M h : ℝ} (hM : ∀ x ∈ bandSet b, ∀ y ∈ bandSet b, x 2 - y 2 ≤ M) (hMh : M < h) :
    IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Fin.append b (fun i p => b i p + EuclideanSpace.single 2 h)) := by
  refine hb.append (hb.add_const _) (Set.disjoint_left.2 fun x hx hx' => ?_)
  rw [bandSet_comp (fun x => x + EuclideanSpace.single 2 h) b] at hx'
  obtain ⟨y, hy, rfl⟩ := hx'
  have := hM _ hx _ hy
  simp at this
  linarith

/-- **A second copy far above doubles the total linking integral.**  For a family of bands in
Euclidean 3-space whose points differ in height by at most `M`, the family together with its
translate by a height `h > M` has twice its total linking integral. -/
theorem IsBandFamily.totalLinkingIntegral_append_add_vertical
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) {M h : ℝ}
    (hM : ∀ x ∈ bandSet b, ∀ y ∈ bandSet b, x 2 - y 2 ≤ M) (hMh : M < h) :
    totalLinkingIntegral (Fin.append b (fun i p => b i p + EuclideanSpace.single 2 h)) =
      2 * totalLinkingIntegral b := by
  have hl : ∀ (i : Fin n) (t : ℝ), edgeCurve
      (Fin.append b (fun i p => b i p + EuclideanSpace.single 2 h)) (Fin.castAdd n i) t =
      edgeCurve b i t := fun i t => by
    funext s
    simp only [edgeCurve, Fin.append_left]
  have hr : ∀ (i : Fin n) (t : ℝ), edgeCurve
      (Fin.append b (fun i p => b i p + EuclideanSpace.single 2 h)) (Fin.natAdd n i) t =
      fun s => edgeCurve b i t s + (0, 0, h) := fun i t => by
    funext s
    simp only [edgeCurve, Fin.append_right, map_add, coords3_single_two]
  have h1 : |(1 : ℝ)| ≤ 1 := by simp
  have h2 : |(-1 : ℝ)| ≤ 1 := by simp
  unfold totalLinkingIntegral
  simp only [Fin.sum_univ_add, hl, hr, gaussLinking_add_const,
    (hb.gaussLinking_edgeCurve_add_vertical hM hMh _ _ h1 h2).1,
    (hb.gaussLinking_edgeCurve_add_vertical hM hMh _ _ h1 h2).2, Finset.sum_const_zero,
    add_zero, zero_add]
  ring

/-- **A second copy far above doubles the total self-linking.**  Let the framed link `L` of
Euclidean 3-space be swept out by a family of bands whose points differ in height by at most `M`,
and let `h > M`.  A framed link which is the union of `L` and of its translate by the height `h`
has twice the total self-linking number of `L`, modulo `4`. -/
theorem FramedLink.selfLinking_union_add_vertical
    (L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (hL : (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b) {M h : ℝ}
    (hM : ∀ x ∈ bandSet b, ∀ y ∈ bandSet b, x 2 - y 2 ≤ M) (hMh : M < h)
    (hL' : (L' : Set (EuclideanSpace ℝ (Fin 3))) =
      bandSet b ∪ (fun x => x + EuclideanSpace.single 2 h) '' bandSet b) :
    L'.selfLinking = 2 * L.selfLinking := by
  obtain ⟨z, hz⟩ := hb.exists_int_totalLinkingIntegral
  rw [L.selfLinking_eq hb hL hz]
  have hset : (L' : Set (EuclideanSpace ℝ (Fin 3))) =
      bandSet (Fin.append b (fun i p => b i p + EuclideanSpace.single 2 h)) := by
    rw [hL', bandSet_append, bandSet_comp (fun x => x + EuclideanSpace.single 2 h) b]
  rw [L'.selfLinking_eq (hb.append_add_vertical hM hMh) hset (z := 2 * z)
    (by rw [hb.totalLinkingIntegral_append_add_vertical hM hMh, hz]; push_cast; ring)]
  push_cast
  ring

end Skein
