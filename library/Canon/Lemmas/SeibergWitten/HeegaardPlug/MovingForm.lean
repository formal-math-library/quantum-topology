/-
One-forms along the lines of an exact field that change in time.
-/
import Canon.Lemmas.Analysis.DerivBound
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BentField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStripFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovingField
import Canon.Lemmas.SeibergWitten.VortexSurface.EndRules

/-!
# Moving forms along lines

We add to the one-form of an exact field one-forms that are given in coordinates along its lines. If
they change in time and converge exponentially at both ends, then we get a moving field.

## Main results

* `SeibergWitten.HeegaardPlug.contMDiff_of_comp_eq` and
  `SeibergWitten.HeegaardPlug.exists_contMDiff_comp_eq`: functions in local coordinates.
* `SeibergWitten.HeegaardPlug.exists_formField_eq`: one-forms in the coordinates of the lines.
* `SeibergWitten.HeegaardPlug.exists_isBent`: one-forms along lines bend an exact field.
* `SeibergWitten.HeegaardPlug.ExactField.IsBent.vector_field`: the lines of the bent field.
* `SeibergWitten.HeegaardPlug.isMovingField_of_isBent`: moving forms give a moving field.
-/

open Complex Filter Manifold Matrix Set SeibergWitten.VortexSurface Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {D : Set (ℂ × ℝ)}
  {n : ℂ × ℝ → M} {A : Set M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Extension by zero**: functions that are smooth in local coordinates and vanish off a closed
set are smooth. -/
theorem contMDiff_of_comp_eq {J : Type*} {D : J → Set (ℂ × ℝ)} {n : J → ℂ × ℝ → M}
    (hn : ∀ j, ∀ p ∈ D j, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (n j) p)
    (hD : ∀ j, IsOpen (D j)) (hA : IsClosed A) (hAD : A ⊆ ⋃ j, n j '' D j)
    {g : J → ℝ × ℂ × ℝ → W} (hg : ∀ j, ContDiffOn ℝ ∞ (g j) (univ ×ˢ D j)) {G : ℝ → M → W}
    (hGn : ∀ j s, ∀ p ∈ D j, G s (n j p) = g j (s, p)) (hG0 : ∀ s, ∀ x ∉ A, G s x = 0) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun q : ℝ × M => G q.1 q.2 := by
  rintro ⟨s, x⟩
  by_cases hx : x ∈ A
  · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 (hAD hx)
    obtain ⟨Φ, hpΦ, hΦ⟩ := hn j p hp
    have h3 : n j p ∈ Φ.target := hΦ hpΦ ▸ Φ.map_source hpΦ
    have h4 : Φ.symm (n j p) = p := by
      rw [hΦ hpΦ]
      exact Φ.left_inv hpΦ
    have h5 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ Φ.symm (n j p) :=
      Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds h3)
    have h6 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞
        (fun q : ℝ × M => g j (q.1, Φ.symm q.2)) (s, n j p) := by
      have h7 : ContDiffAt ℝ ∞ (g j) (s, Φ.symm (n j p)) :=
        (hg j).contDiffAt ((isOpen_univ.prod (hD j)).mem_nhds ⟨trivial, h4.symm ▸ hp⟩)
      exact h7.contMDiffAt.comp (s, n j p) (f := fun q : ℝ × M => (q.1, Φ.symm q.2))
        (contMDiffAt_fst.prodMk_space (h5.comp (s, n j p) contMDiffAt_snd))
    refine h6.congr_of_eventuallyEq ?_
    have h7 : ∀ᶠ x in 𝓝 (n j p), x ∈ Φ.target ∧ Φ.symm x ∈ D j :=
      (Φ.open_target.eventually_mem h3).and
        (h5.continuousAt.eventually (h4.symm ▸ (hD j).eventually_mem hp))
    filter_upwards [continuousAt_snd.eventually h7] with q hq
    have h8 : n j (Φ.symm q.2) = q.2 := (hΦ (Φ.map_target hq.1)).trans (Φ.right_inv hq.1)
    exact (congrArg (G q.1) h8).symm.trans (hGn j q.1 _ hq.2)
  · refine (contMDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (hA.isOpen_compl.eventually_mem hx)] with q hq
    exact hG0 q.1 q.2 hq

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Functions in local coordinates** with compact support are functions on the manifold. -/
theorem exists_contMDiff_comp_eq {J : Type*} [Finite J] [T2Space M] {D C : J → Set (ℂ × ℝ)}
    {n : J → ℂ × ℝ → M} (hn : ∀ j, ∀ p ∈ D j, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (n j) p)
    (hD : ∀ j, IsOpen (D j)) (hd : Pairwise fun i j => Disjoint (n i '' D i) (n j '' D j))
    (hCD : ∀ j, C j ⊆ D j) (hC : ∀ j, IsCompact (n j '' C j)) {g : J → ℝ × ℂ × ℝ → W}
    (hg : ∀ j, ContDiffOn ℝ ∞ (g j) (univ ×ˢ D j)) (hg0 : ∀ j s, ∀ p ∈ D j \ C j, g j (s, p) = 0)
    (hgn : ∀ j s, ∀ p ∈ D j, ∀ q ∈ D j, n j p = n j q → g j (s, p) = g j (s, q)) :
    ∃ G : ℝ → M → W, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ (fun q : ℝ × M => G q.1 q.2) ∧
      (∀ j s, ∀ p ∈ D j, G s (n j p) = g j (s, p)) ∧ ∀ s, ∀ x ∉ ⋃ j, n j '' C j, G s x = 0 := by
  classical
  let G (s : ℝ) (x : M) : W := if h : ∃ q : J × ℂ × ℝ, q.2 ∈ D q.1 ∧ n q.1 q.2 = x then
    g h.choose.1 (s, h.choose.2) else 0
  have hG (j : J) (s : ℝ) (p : ℂ × ℝ) (hp : p ∈ D j) : G s (n j p) = g j (s, p) := by
    have h : ∃ q : J × ℂ × ℝ, q.2 ∈ D q.1 ∧ n q.1 q.2 = n j p := ⟨(j, p), hp, rfl⟩
    refine (dif_pos h).trans ?_
    obtain ⟨h1, h2⟩ := h.choose_spec
    generalize h.choose = q at h1 h2
    obtain ⟨i, q⟩ := q
    obtain rfl : i = j := by_contra fun hij =>
      (hd hij).le_bot ⟨⟨q, h1, rfl⟩, p, hp, h2.symm⟩
    exact hgn i s q h1 p hp h2
  have hG0 (s : ℝ) (x : M) (hx : x ∉ ⋃ j, n j '' C j) : G s x = 0 := by
    by_cases h : ∃ q : J × ℂ × ℝ, q.2 ∈ D q.1 ∧ n q.1 q.2 = x
    · obtain ⟨⟨j, p⟩, hp, rfl⟩ := h
      exact (hG j s p hp).trans (hg0 j s p ⟨hp, fun h => hx (mem_iUnion.2 ⟨j, p, h, rfl⟩)⟩)
    · exact dif_neg h
  exact ⟨G, contMDiff_of_comp_eq hn hD (isClosed_iUnion_of_finite fun j => (hC j).isClosed)
    (iUnion_mono fun j => image_mono (hCD j)) hg hG hG0, hG, hG0⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- A compact set in the range of local coordinates is covered by a compact set of them. -/
theorem exists_isCompact_subset
    (hn : ∀ p ∈ D, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ n p) (hD : IsOpen D)
    (hA : IsCompact A) (hAD : A ⊆ n '' D) : ∃ K ⊆ D, IsCompact K ∧ A ⊆ n '' K := by
  refine hA.induction_on (p := fun B => ∃ K ⊆ D, IsCompact K ∧ B ⊆ n '' K)
    ⟨∅, empty_subset _, isCompact_empty, empty_subset _⟩
    (fun B B' h ⟨K, hKD, hK, h'⟩ => ⟨K, hKD, hK, h.trans h'⟩) ?_ fun x hx => ?_
  · rintro B B' ⟨K, hKD, hK, h⟩ ⟨K', hKD', hK', h'⟩
    exact ⟨K ∪ K', union_subset hKD hKD', hK.union hK',
      image_union n K K' ▸ union_subset_union h h'⟩
  · obtain ⟨p, hp, rfl⟩ := hAD hx
    obtain ⟨Φ, hpΦ, hΦ⟩ := hn p hp
    obtain ⟨K, hKp, hKD, hK⟩ := local_compact_nhds ((hD.inter Φ.open_source).mem_nhds ⟨hp, hpΦ⟩)
    refine ⟨n '' K, mem_nhdsWithin_of_mem_nhds ?_, K, hKD.trans inter_subset_left, hK, subset_rfl⟩
    rw [hΦ hpΦ, (hΦ.mono (hKD.trans inter_subset_right)).image_eq]
    exact Φ.toOpenPartialHomeomorph.image_mem_nhds hpΦ hKp

/-- Frames in local coordinates. -/
theorem exists_mfderiv_eq_frame
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hn : ∀ p ∈ D, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ n p) :
    ∃ U : Fin 3 → ℂ × ℝ → ℂ × ℝ, (∀ i, ContDiffOn ℝ ∞ (U i) D) ∧
      ∀ i, ∀ p ∈ D, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p (U i p) = e i (n p) := by
  have h1 (p : ℂ × ℝ) (hp : p ∈ D) : (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p).IsInvertible :=
    ⟨(hn p hp).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  refine ⟨fun i => VectorField.mpullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (e i), fun i p hp => ?_,
    fun i p hp => ?_⟩
  · refine ContDiffAt.contDiffWithinAt (contMDiffAt_vectorSpace_iff_contDiffAt.1 ?_)
    exact (contMDiffOn_univ.1 (he.contMDiffOn i) (n p)).mpullback_vectorField_preimage
      (hn p hp).contMDiffAt (h1 p hp) le_rfl
  · exact (h1 p hp).self_apply_inverse _

/-- Repeated derivatives in local coordinates. -/
theorem derivBoundOn_pathDerivs
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hn : ∀ p ∈ D, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ n p) (hD : IsOpen D) {G : ℝ → M → W}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun q : ℝ × M => G q.1 q.2)
    {K : Set (ℂ × ℝ)} (hKD : K ⊆ D) (hK : IsCompact K) {T : Set ℝ} {w : ℝ → ℝ}
    (hw : ∀ s ∈ T, 0 ≤ w s) (h : ∀ N, DerivBoundOn N (fun q : ℝ × ℂ × ℝ => w q.1)
      (fun q => G q.1 (n q.2)) (T ×ˢ K)) (l : List (Fin 4)) :
    ∀ N, DerivBoundOn N (fun q : ℝ × ℂ × ℝ => w q.1) (fun q => pathDerivs e G l q.1 (n q.2))
      (T ×ˢ K) := by
  obtain ⟨U, hU, hUe⟩ := exists_mfderiv_eq_frame he hn
  have hO : IsOpen ((univ : Set ℝ) ×ˢ D) := isOpen_univ.prod hD
  have hS : T ×ˢ K ⊆ univ ×ˢ D := prod_mono (subset_univ T) hKD
  have hs (l : List (Fin 4)) (q : ℝ × ℂ × ℝ) (hq : q ∈ (univ : Set ℝ) ×ˢ D) :
      ContDiffAt ℝ ∞ (fun q : ℝ × ℂ × ℝ => pathDerivs e G l q.1 (n q.2)) q := by
    refine ContMDiffAt.contDiffAt ?_
    exact (contMDiff_pathDerivs he hG l (q.1, n q.2)).comp q
      (f := fun q : ℝ × ℂ × ℝ => (q.1, n q.2))
        (contDiffAt_fst.contMDiffAt.prodMk
          ((hn q.2 hq.2).contMDiffAt.comp q contDiffAt_snd.contMDiffAt))
  let X (k : Fin 4) (q : ℝ × ℂ × ℝ) : ℝ × ℂ × ℝ :=
    Fin.cases (motive := fun _ => ℝ × ℂ × ℝ) (1, 0) (fun i => (0, U i q.2)) k
  have hX (k : Fin 4) : ContDiffOn ℝ ∞ (X k) (univ ×ˢ D) := by
    refine Fin.cases contDiffOn_const (fun i => ?_) k
    exact contDiffOn_const.prodMk ((hU i).comp contDiffOn_snd fun q hq => hq.2)
  have hXb (k : Fin 4) (N : ℕ) : DerivBoundOn N (fun _ => 1) (X k) (T ×ˢ K) := by
    refine .of_invariant hO (hX k) (K := {0} ×ˢ K) (isCompact_singleton.prod hK)
      (prod_mono (subset_univ _) hKD) fun q hq => ⟨(q.1, 0), ?_, fun y => ?_⟩
    · exact ⟨sub_self q.1, by simpa using hq.2⟩
    · refine Fin.cases rfl (fun i => ?_) k
      change ((0 : ℝ), U i (y.2 + 0)) = (0, U i y.2)
      rw [add_zero]
  have key (l : List (Fin 4)) (k : Fin 4) (q : ℝ × ℂ × ℝ) (hq : q ∈ (univ : Set ℝ) ×ˢ D) :
      pathDerivs e G (k :: l) q.1 (n q.2) =
        fderiv ℝ (fun q : ℝ × ℂ × ℝ => pathDerivs e G l q.1 (n q.2)) q (X k q) := by
    have h2 := ((hs l q hq).differentiableAt (by simp)).hasFDerivAt
    refine Fin.cases ?_ (fun i => ?_) k
    · refine (pathDeriv_unit_zero _ _ _).trans ?_
      have h3 : HasDerivAt (fun s : ℝ => (s, q.2)) (1, 0) q.1 :=
        (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
      exact (h2.comp_hasDerivAt q.1 h3).deriv
    · refine (pathDeriv_unit_succ _ _ _ i).trans ?_
      have h3 : HasFDerivAt (fun p : ℂ × ℝ => (q.1, p)) (.inr ℝ ℝ (ℂ × ℝ)) q.2 :=
        (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
      have h4 := (h2.comp q.2 h3).hasMFDerivAt
      have h5 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, W) (pathDerivs e G l q.1) (n q.2) :=
        ((contMDiff_pathDerivs he hG l (q.1, n q.2)).comp (n q.2)
          (f := fun x : M => (q.1, x)) (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt
            (by simp)
      have h6 := h5.hasMFDerivAt.comp q.2 ((hn q.2 hq.2).mdifferentiableAt (by simp)).hasMFDerivAt
      have h7 := congrArg (fun L : ℂ × ℝ →L[ℝ] W => L (U i q.2)) (h6.mfderiv.symm.trans h4.mfderiv)
      refine Eq.trans ?_ h7
      exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, W) (pathDerivs e G l q.1) (n q.2)) (hUe i q.2 hq.2).symm
  induction l with
  | nil => exact h
  | cons k l ih =>
    intro N
    have h1 := DerivBoundOn.bilinear hO hS (ContinuousLinearMap.id ℝ (ℝ × ℂ × ℝ →L[ℝ] W))
      (f := fderiv ℝ fun q : ℝ × ℂ × ℝ => pathDerivs e G l q.1 (n q.2)) (g := X k)
      (ContDiffOn.fderiv_of_isOpen (fun q hq => (hs l q hq).contDiffWithinAt) hO (by simp)) (hX k)
      (fun q hq => hw q.1 hq.1) (fun _ _ => zero_le_one) (ih (N + 1)).fderiv (hXb k N)
    simp only [mul_one] at h1
    exact h1.congr_eventuallyEq fun q hq => eventually_of_mem (hO.mem_nhds (hS hq)) (key l k)

/-- Functions that decay in local coordinates decay with all derivatives. -/
private theorem exists_norm_pathDerivs_le [T2Space M] {J : Type*} [Finite J]
    {D C : J → Set (ℂ × ℝ)} {n : J → ℂ × ℝ → M}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hn : ∀ j, ∀ p ∈ D j, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (n j) p)
    (hD : ∀ j, IsOpen (D j)) (hCD : ∀ j, C j ⊆ D j) (hC : ∀ j, IsCompact (n j '' C j))
    {A : J → ℂ × ℝ → ℝ × ℝ →L[ℝ] W} (hA : ∀ j, ContDiffOn ℝ ∞ (A j) (D j))
    {f : J → ℝ × ℂ × ℝ → ℝ × ℝ} (hf : ∀ j, ContDiffOn ℝ ∞ (f j) (univ ×ˢ D j)) {G : ℝ → M → W}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun q : ℝ × M => G q.1 q.2)
    (hGn : ∀ j s, ∀ p ∈ D j, G s (n j p) = A j p (f j (s, p)))
    (hG0 : ∀ s, ∀ x ∉ ⋃ j, n j '' C j, G s x = 0) {T : Set ℝ} {w : ℝ → ℝ} (hw : ∀ s ∈ T, 0 ≤ w s)
    (hfw : ∀ j k, ∃ K, ∀ s ∈ T, ∀ p ∈ D j, ‖iteratedFDeriv ℝ k (f j) (s, p)‖ ≤ K * w s)
    (l : List (Fin 4)) : ∃ B, ∀ s ∈ T, ∀ x, ‖pathDerivs e G l s x‖ ≤ B * w s := by
  choose K hKD hK hCK using fun j =>
    exists_isCompact_subset (hn j) (hD j) (hC j) (image_mono (hCD j))
  have h (j : J) (N : ℕ) : DerivBoundOn N (fun q : ℝ × ℂ × ℝ => w q.1) (fun q => G q.1 (n j q.2))
      (T ×ˢ K j) := by
    have hO : IsOpen ((univ : Set ℝ) ×ˢ D j) := isOpen_univ.prod (hD j)
    have hS : T ×ˢ K j ⊆ univ ×ˢ D j := prod_mono (subset_univ T) (hKD j)
    have hA' : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ × ℝ => A j q.2) (univ ×ˢ D j) :=
      (hA j).comp contDiffOn_snd fun q hq => hq.2
    have h1 : DerivBoundOn N (fun _ => 1) (fun q : ℝ × ℂ × ℝ => A j q.2) (T ×ˢ K j) := by
      refine .of_invariant hO hA' (K := {0} ×ˢ K j) (isCompact_singleton.prod (hK j))
        (prod_mono (subset_univ _) (hKD j)) fun q hq => ⟨(q.1, 0), ⟨sub_self q.1, ?_⟩, fun y => ?_⟩
      · simpa using hq.2
      · exact congrArg (A j) (add_zero y.2)
    have h2 : DerivBoundOn N (fun q : ℝ × ℂ × ℝ => w q.1) (f j) (T ×ˢ K j) := by
      refine ⟨fun k _ => ?_⟩
      obtain ⟨B, hB⟩ := hfw j k
      exact ⟨B, fun q hq => hB q.1 hq.1 q.2 (hKD j hq.2)⟩
    have h3 := h1.bilinear hO hS (ContinuousLinearMap.id ℝ (ℝ × ℝ →L[ℝ] W)) hA' (hf j)
      (fun _ _ => zero_le_one) (fun q hq => hw q.1 hq.1) h2
    simp only [one_mul] at h3
    exact h3.congr_eventuallyEq fun q hq => eventually_of_mem (hO.mem_nhds (hS hq))
      fun q hq => hGn j q.1 q.2 hq.2
  choose B hB using fun j =>
    (derivBoundOn_pathDerivs he (hn j) (hD j) hG (hKD j) (hK j) hw (h j) l 0).exists_norm_le
  cases nonempty_fintype J
  refine ⟨∑ j, |B j|, fun s hs x => ?_⟩
  by_cases hx : x ∈ ⋃ j, n j '' C j
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    obtain ⟨p, hp, rfl⟩ := hCK j hj
    refine (hB j (s, p) ⟨hs, hp⟩).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_)
      (hw s hs))
    exact Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  · have h1 : IsClosed (⋃ j, n j '' C j) := isClosed_iUnion_of_finite fun j => (hC j).isClosed
    rw [pathDerivs_eq_zero (Ω := {q : ℝ × M | q.2 ∉ ⋃ j, n j '' C j})
      (h1.isOpen_compl.preimage continuous_snd) (fun q hq => hG0 q.1 q.2 hq) l (s, x) hx, norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hw s hs)

/-- A vector in space from its products with those of two others of a basis. -/
private theorem triple_smul (a b c x : Fin 3 → ℝ) : (c ⬝ᵥ (a ⨯₃ b)) • x =
    (x ⬝ᵥ (b ⨯₃ c)) • a + (x ⬝ᵥ (c ⨯₃ a)) • b + (x ⬝ᵥ (a ⨯₃ b)) • c := by
  ext i
  fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

variable {o : Manifold.Orientation (𝓡 3) M} {N : ExactField o} {τ w : ℝ}

/-- **The field** that belongs to a one-form in the coordinates of the lines. -/
private theorem vector_field_eq {N E : ExactField o} (hE : E.frame = N.frame) {τ w s : ℝ} {ν : ℂ}
    (hτ : τ = 1 ∨ τ = -1) (hn : N.IsLineStrip τ w D n) {f : ℝ × ℂ × ℝ → ℝ × ℝ}
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ D))
    (h : ∀ p ∈ D, ∀ u : ℂ × ℝ, E.form (n p) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p u) =
      N.form (n p) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p u) +
        ((f (s, p)).1 * u.1.re + (f (s, p)).2 * u.2)) {p : ℂ × ℝ} (hp : p ∈ D)
    (hν : N.IsLineMap τ ν n p) : E.vector (E.field (n p)) (n p) =
      τ • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p (curlField f (s, p)) := by
  let γ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ := E.form - N.form
  let L : ℝ × ℝ →L[ℝ] ℂ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (reCLM.comp (.fst ℝ ℂ ℝ)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (.snd ℝ ℂ ℝ)
  let J : (ℂ × ℝ →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (ℂ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingletonLIE 0
  let η (p : ℂ × ℝ) : (ℂ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ := J (L (f (s, p)))
  have hf' : HasFDerivAt (fun p => f (s, p)) ((fderiv ℝ f (s, p)).comp (.inr ℝ ℝ (ℂ × ℝ))) p :=
    HasFDerivAt.comp p ((hf.contDiffAt ((isOpen_univ.prod hn.isOpen).mem_nhds
      ⟨trivial, hp⟩)).differentiableAt (by simp)).hasFDerivAt
        ((hasFDerivAt_const s p).prodMk (hasFDerivAt_id p))
  have hγ : IsSmoothForm (𝓡 3) γ := E.isSmoothForm.sub N.isSmoothForm
  have h1 (u v : ℂ × ℝ) : extDeriv (𝓡 3) γ (n p)
      ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p u, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v] =
        L (fderiv ℝ f (s, p) (0, u)) v - L (fderiv ℝ f (s, p) (0, v)) u := by
    have h2 := extDeriv_pullback_apply (I := 𝓘(ℝ, ℂ × ℝ)) (I' := 𝓡 3) (f := n) (x := p)
      (eventually_of_mem (hn.isOpen.mem_nhds hp) hn.contMDiffAt) (hγ.differentiableWithinAt (n p))
    have h3 : extDeriv 𝓘(ℝ, ℂ × ℝ) (pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n γ) p =
        extDeriv 𝓘(ℝ, ℂ × ℝ) (M := ℂ × ℝ) η p := by
      refine extDeriv_congr_of_eventuallyEq
        (eventually_of_mem (hn.isOpen.mem_nhds hp) fun q hq => ?_)
      refine ContinuousAlternatingMap.ext_fin_one (E := ℂ × ℝ) fun v => ?_
      have h4 : (fun i : Fin 1 => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n q ((![v] : Fin 1 → ℂ × ℝ) i)) =
          fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n q v :=
        funext fun i => by rw [Subsingleton.elim i 0]; rfl
      change γ (n q) (fun i : Fin 1 => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n q ((![v] : Fin 1 → ℂ × ℝ) i)) =
        (f (s, q)).1 * v.1.re + (f (s, q)).2 * v.2
      rw [h4]
      exact sub_eq_of_eq_add' (h q hq v)
    have h4 : DifferentiableAt ℝ η p :=
      J.differentiableAt.comp p (L.differentiableAt.comp p hf'.differentiableAt)
    have h5 (u v : ℂ × ℝ) : fderiv ℝ (fun q => η q ![v]) p u = L (fderiv ℝ f (s, p) (0, u)) v := by
      have h6 : HasFDerivAt (fun q => L (f (s, q)) v) _ p :=
        ((L.hasFDerivAt.comp p hf').clm_apply (hasFDerivAt_const v p))
      rw [show (fun q => η q ![v]) = fun q => L (f (s, q)) v from rfl, h6.fderiv]
      simp
    have h6 := extDeriv_oneForm_apply h4 u v
    rw [h5, h5] at h6
    refine Eq.trans ?_ h6
    rw [← h3, h2]
    exact congrArg (extDeriv (𝓡 3) γ (n p)) (funext fun i => by fin_cases i <;> rfl)
  have h2 : extDeriv (𝓡 3) E.form (n p) = extDeriv (𝓡 3) N.form (n p) + extDeriv (𝓡 3) γ (n p) := by
    have h3 := extDeriv_add N.isSmoothForm hγ
    rw [add_sub_cancel] at h3
    exact congrFun h3 (n p)
  have hc (u : TangentSpace (𝓡 3) (n p)) : N.coord (n p) u = E.coord (n p) u := by
    have h3 : E.vector (N.coord (n p) u) (n p) = u :=
      (congrArg (fun e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x =>
        ∑ k, N.coord (n p) u k • e k (n p)) hE).trans (N.vector_coord (n p) u)
    rw [← E.coord_vector (n p) (N.coord (n p) u), h3]
  let d (u : ℂ × ℝ) : Fin 3 → ℝ := E.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p u)
  have h3 (u v : ℂ × ℝ) : E.field (n p) ⬝ᵥ (d u ⨯₃ d v) = N.field (n p) ⬝ᵥ (d u ⨯₃ d v) +
      (L (fderiv ℝ f (s, p) (0, u)) v - L (fderiv ℝ f (s, p) (0, v)) u) := by
    refine (E.extDeriv_form_apply (n p) _ _).symm.trans ?_
    rw [h2, ContinuousAlternatingMap.add_apply, h1, N.extDeriv_form_apply, hc, hc]
  have h4 : d (0, 1) = τ • N.field (n p) := by
    refine (hc _).symm.trans ?_
    rw [hν.mfderiv_apply, map_smul, N.coord_vector]
  have h5 : N.field (n p) ⬝ᵥ (d (1, 0) ⨯₃ d (I, 0)) = 1 := by
    refine Eq.trans ?_ hν.extDeriv_apply
    rw [N.extDeriv_form_apply, hc, hc]
  have h6 (u : ℂ × ℝ) : N.field (n p) ⬝ᵥ (d u ⨯₃ d (0, 1)) = 0 ∧
      N.field (n p) ⬝ᵥ (d (0, 1) ⨯₃ d u) = 0 := by simp [h4]
  have h7 := triple_smul (d (1, 0)) (d (I, 0)) (d (0, 1)) (E.field (n p))
  have h8 : d (0, 1) ⬝ᵥ (d (1, 0) ⨯₃ d (I, 0)) = τ := by
    rw [h4, smul_dotProduct, h5, smul_eq_mul, mul_one]
  have h9 (u : ℂ × ℝ) : d u = u.1.re • d (1, 0) + u.1.im • d (I, 0) + u.2 • d (0, 1) := by
    have h9 : u = u.1.re • (1, 0) + u.1.im • (I, 0) + u.2 • (0, 1) := by
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
    let d' : ℂ × ℝ →ₗ[ℝ] Fin 3 → ℝ := (E.coord (n p)).toLinearMap ∘ₗ
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p).toLinearMap
    change d' u = _
    conv_lhs => rw [h9]
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    rfl
  rw [h3, h3, h3, h5, h8, (h6 _).1, (h6 _).2] at h7
  refine (E.coord (n p)).injective ?_
  rw [E.coord_vector, map_smul]
  change _ = τ • d (curlField f (s, p))
  have h10 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  rw [← one_smul ℝ (E.field (n p)), ← h10, mul_smul, h7, h9 (curlField f (s, p))]
  simp [L, curlField, sub_eq_add_neg]

/-- **One-forms in the coordinates of the lines** have smooth components in the frame. -/
theorem exists_formField_eq (hτ : τ ≠ 0) (hn : N.IsLineStrip τ w D n) :
    ∃ A : ℂ × ℝ → ℝ × ℝ →L[ℝ] Fin 3 → ℝ, ContDiffOn ℝ ∞ A D ∧
      (∀ p ∈ D, ∀ q ∈ D, n p = n q → A p = A q) ∧
      (∀ p ∈ D, ∀ (v : ℝ × ℝ) (u : ℂ × ℝ),
        A p v ⬝ᵥ N.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p u) = v.1 * u.1.re + v.2 * u.2) ∧
      ∀ p ∈ D, ∀ (v : ℝ × ℝ) (G : ExactField o),
        (∀ u : ℂ × ℝ, G.form (n p) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p u) =
          N.form (n p) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p u) + (v.1 * u.1.re + v.2 * u.2)) →
        formField N.frame G.form (n p) = formField N.frame N.form (n p) + A p v := by
  obtain ⟨U, hU, hUe⟩ := exists_mfderiv_eq_frame N.isFrame fun p hp =>
    hn.isLocalDiffeomorphAt hτ hp
  have hi (p : ℂ × ℝ) (hp : p ∈ D) : Function.Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p) :=
    ((hn.isLocalDiffeomorphAt hτ hp).mfderivToContinuousLinearEquiv (by simp)).injective
  let A (p : ℂ × ℝ) : ℝ × ℝ →L[ℝ] Fin 3 → ℝ := .pi fun i =>
    (U i p).1.re • .fst ℝ ℝ ℝ + (U i p).2 • .snd ℝ ℝ ℝ
  refine ⟨A, ?_, fun p hp q hq hpq => ?_, fun p hp v u => ?_, fun p hp v G h => ?_⟩
  · refine contDiffOn_clm_apply.2 fun v => contDiffOn_pi.2 fun i => ?_
    exact ((reCLM.contDiff.comp_contDiffOn (hU i).fst).mul contDiffOn_const).add
      ((hU i).snd.mul contDiffOn_const)
  · have h1 (i : Fin 3) : U i p = U i q := by
      obtain ⟨k, rfl⟩ := (hn.eq_iff p q hp hq).1 hpq
      refine hi p hp ((hUe i p hp).trans ?_)
      exact (congrArg (fun x => (N.frame i x : EuclideanSpace ℝ (Fin 3))) hpq).trans
        ((hUe i _ hq).symm.trans (congrArg (fun L : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
          L (U i (p.1 + k * w, p.2))) (hn.mfderiv_eq hp hq)))
    simp only [A, h1]
  · set a := N.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p u) with ha
    have h1 : u = ∑ i, a i • U i p := by
      let L : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p
      refine hi p hp ((N.vector_coord (n p) _).symm.trans (Eq.trans ?_ (map_sum L _ _).symm))
      exact Finset.sum_congr rfl fun i _ =>
        (congrArg (a i • ·) (hUe i p hp).symm).trans (map_smul L _ _).symm
    conv_rhs => rw [h1]
    simp [A, dotProduct, Fin.sum_univ_three]
    ring
  · funext k
    have h1 := h (U k p)
    rw [hUe k p hp] at h1
    refine h1.trans (congrArg (N.form (n p) (fun _ => N.frame k (n p)) + ·) ?_)
    simp [A, mul_comm]

/-- A one-form in the frame. -/
private theorem form_apply (N : ExactField o) (F : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (x : M) (v : TangentSpace (𝓡 3) x) :
    F x (fun _ => v) = N.coord x v ⬝ᵥ formField N.frame F x :=
  (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => F x fun _ => v) (N.vector_coord x v).symm).trans
    (oneForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) (F x) (fun k => N.frame k x) (N.coord x v))

/-- One-forms with the same components are the same. -/
private theorem form_eq_of_formField_eq (N : ExactField o)
    {F G : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {x : M}
    (h : formField N.frame F x = formField N.frame G x) : F x = G x := by
  refine ContinuousAlternatingMap.ext_fin_one (E := EuclideanSpace ℝ (Fin 3)) fun v => ?_
  rw [Matrix.vec_single_eq_const]
  exact (form_apply N F x v).trans ((congrArg (N.coord x v ⬝ᵥ ·) h).trans (form_apply N G x v).symm)

section Bent

variable {J : Type*} {n : J → ℂ × ℝ → M} {D C : J → Set (ℂ × ℝ)} {τ : J → ℝ}

/-- **One-forms along lines** bend an exact field. -/
theorem exists_isBent [Finite J] [T2Space M] (hτ : ∀ j, τ j = 1 ∨ τ j = -1)
    (hn : ∀ j, N.IsLineStrip (τ j) w (D j) (n j))
    (hd : Pairwise fun i j => Disjoint (n i '' D i) (n j '' D j)) (hCD : ∀ j, C j ⊆ D j)
    (hC : ∀ j, IsCompact (n j '' C j)) {f : J → ℂ × ℝ → ℝ × ℝ}
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) (D j)) (hfC : ∀ j, ∀ p ∈ D j \ C j, f j p = 0)
    (hfn : ∀ j, ∀ p ∈ D j, ∀ q ∈ D j, n j p = n j q → f j p = f j q) :
    ∃ G, N.IsBent n D f G := by
  have hτ0 (j : J) : τ j ≠ 0 := by rcases hτ j with h | h <;> simp [h]
  choose A hA hAn hAu _ using fun j => exists_formField_eq (hτ0 j) (hn j)
  obtain ⟨c', hcs', hc', hc0'⟩ := exists_contMDiff_comp_eq
    (fun j p hp => (hn j).isLocalDiffeomorphAt (hτ0 j) hp) (fun j => (hn j).isOpen) hd hCD hC
    (g := fun j q => A j q.2 (f j q.2))
    (fun j => ((hA j).clm_apply (hf j)).comp contDiffOn_snd fun q hq => hq.2)
    (fun j _ p hp => by rw [hfC j p hp, map_zero])
    fun j _ p hp q hq h => by rw [hAn j p hp q hq h, hfn j p hp q hq h]
  let c := c' 0
  have hc (j : J) : ∀ p ∈ D j, c (n j p) = A j p (f j p) := hc' j 0
  have hc0 : ∀ x ∉ ⋃ j, n j '' C j, c x = 0 := hc0' 0
  have hcs : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c :=
    hcs'.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  obtain ⟨G, hG, hG'⟩ := exists_exactField N.isPositiveFrame (N.isSmoothForm.add
    (isSmoothForm_ofFrame N.isFrame (contMDiff_pi_space.1 hcs)))
  have h1 (x : M) : formField N.frame G.form x = formField N.frame N.form x + c x := by
    funext k
    rw [hG']
    exact congrArg (N.form x (fun _ => N.frame k x) + ·)
      ((congrArg (ofFrame N.isFrame (fun k x => c x k) x) (Matrix.vec_single_eq_const _).symm).trans
        (ofFrame_apply_frame N.isFrame (fun k x => c x k) k x))
  refine ⟨G, hG, fun x hx => form_eq_of_formField_eq N ?_, fun j p hp u => ?_⟩
  · rw [h1, hc0 x fun h => hx (iUnion_mono (fun j => image_mono (hCD j)) h), add_zero]
  · rw [form_apply N, form_apply N, h1, dotProduct_add, hc j p hp, dotProduct_comm _ (A j p _),
      hAu j p hp]

/-- **The lines of a bent field.** -/
theorem ExactField.IsBent.vector_field {s : ℝ} {f : J → ℝ × ℂ × ℝ → ℝ × ℝ} {G : ExactField o}
    (h : N.IsBent n D (fun j p => f j (s, p)) G) {j : J} (hτ : τ j = 1 ∨ τ j = -1)
    (hn : N.IsLineStrip (τ j) w (D j) (n j)) (hf : ContDiffOn ℝ ∞ (f j) (univ ×ˢ D j)) {p : ℂ × ℝ}
    (hp : p ∈ D j) {ν : ℂ} (hν : N.IsLineMap (τ j) ν (n j) p) :
    G.vector (G.field (n j p)) (n j p) =
      τ j • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (n j) p (curlField (f j) (s, p)) :=
  vector_field_eq h.frame_eq hτ hn hf (h.form_apply j) hp hν

/-- **Moving forms along lines** give a moving field. -/
theorem isMovingField_of_isBent [Finite J] [T2Space M] (hτ : ∀ j, τ j = 1 ∨ τ j = -1)
    (hn : ∀ j, N.IsLineStrip (τ j) w (D j) (n j)) (hCD : ∀ j, C j ⊆ D j)
    (hC : ∀ j, IsCompact (n j '' C j)) {f : J → ℝ × ℂ × ℝ → ℝ × ℝ} {f₁ f₂ : J → ℂ × ℝ → ℝ × ℝ}
    {κ : ℝ} (hκ : 0 < κ) (hf : ∀ j, ContDiffOn ℝ ∞ (f j) (univ ×ˢ D j))
    (hf₁ : ∀ j, ContDiffOn ℝ ∞ (f₁ j) (D j)) (hf₂ : ∀ j, ContDiffOn ℝ ∞ (f₂ j) (D j))
    (hfC : ∀ j s, ∀ p ∈ D j \ C j, f j (s, p) = 0 ∧ f₁ j p = 0 ∧ f₂ j p = 0)
    (hfκ : ∀ j k, ∃ K : ℝ, ∀ s, ∀ p ∈ D j,
      (s ≤ 0 → ‖iteratedFDeriv ℝ k (fun x => f j x - f₁ j x.2) (s, p)‖ ≤ K * Real.exp (κ * s)) ∧
        (0 ≤ s → ‖iteratedFDeriv ℝ k (fun x => f j x - f₂ j x.2) (s, p)‖ ≤ K * Real.exp (-κ * s)))
    {G : ℝ → ExactField o} {G₁ G₂ : ExactField o}
    (hG : ∀ s, N.IsBent n D (fun j p => f j (s, p)) (G s)) (h₁ : N.IsBent n D f₁ G₁)
    (h₂ : N.IsBent n D f₂ G₂) :
    IsMovingField G (⋃ j, n j '' C j) G₁ G₂ := by
  have hτ0 (j : J) : τ j ≠ 0 := by rcases hτ j with h | h <;> simp [h]
  have hn' (j : J) (p : ℂ × ℝ) (hp : p ∈ D j) := (hn j).isLocalDiffeomorphAt (hτ0 j) hp
  choose A hA _ _ hAF using fun j => exists_formField_eq (hτ0 j) (hn j)
  -- the components of the forms
  let c (F : ExactField o) (x : M) : Fin 3 → ℝ :=
    formField N.frame F.form x - formField N.frame N.form x
  have hc {F : ExactField o} {φ : J → ℂ × ℝ → ℝ × ℝ} (h : N.IsBent n D φ F) (j : J) (p : ℂ × ℝ)
      (hp : p ∈ D j) : c F (n j p) = A j p (φ j p) :=
    sub_eq_of_eq_add' (hAF j p hp _ F (h.form_apply j p hp))
  have hc0 {F : ExactField o} {φ : J → ℂ × ℝ → ℝ × ℝ} (h : N.IsBent n D φ F)
      (hφ : ∀ j, ∀ p ∈ D j \ C j, φ j p = 0) (x : M) (hx : x ∉ ⋃ j, n j '' C j) : c F x = 0 := by
    by_cases h' : x ∈ ⋃ j, n j '' D j
    · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 h'
      rw [hc h j p hp, hφ j p ⟨hp, fun h => hx (mem_iUnion.2 ⟨j, p, h, rfl⟩)⟩, map_zero]
    · refine sub_eq_zero.2 (funext fun k => ?_)
      rw [formField, formField, h.form_eq x h']
  have hcl : IsClosed (⋃ j, n j '' C j) := isClosed_iUnion_of_finite fun j => (hC j).isClosed
  have hsub : (⋃ j, n j '' C j) ⊆ ⋃ j, n j '' D j := iUnion_mono fun j => image_mono (hCD j)
  have hcs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun q : ℝ × M => c (G q.1) q.2 :=
    contMDiff_of_comp_eq hn' (fun j => (hn j).isOpen) hcl hsub (g := fun j q => A j q.2 (f j q))
      (fun j => ((hA j).comp contDiffOn_snd fun q hq => hq.2).clm_apply (hf j))
      (G := fun s => c (G s)) (fun j s => hc (hG s) j) fun s => hc0 (hG s) fun j p hp =>
        (hfC j s p hp).1
  -- the ends
  have key {T : Set ℝ} {κ' : ℝ} {F : ExactField o} {φ : J → ℂ × ℝ → ℝ × ℝ}
      (hφ : ∀ j, ContDiffOn ℝ ∞ (φ j) (D j)) (hφC : ∀ j, ∀ p ∈ D j \ C j, φ j p = 0)
      (hF : N.IsBent n D φ F) (hφκ : ∀ j k, ∃ K : ℝ, ∀ s ∈ T, ∀ p ∈ D j,
        ‖iteratedFDeriv ℝ k (fun x => f j x - φ j x.2) (s, p)‖ ≤ K * Real.exp (κ' * s)) :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
          (fun q : ℝ × M => c (G q.1) q.2 - c F q.2) ∧ ∀ l : List (Fin 4), ∃ B, ∀ s ∈ T, ∀ x,
        ‖pathDerivs N.frame (fun s x => c (G s) x - c F x) l s x‖ ≤ B * Real.exp (κ' * s) := by
    have h1 (j : J) : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ × ℝ => f j x - φ j x.2) (univ ×ˢ D j) :=
      (hf j).sub ((hφ j).comp contDiffOn_snd fun q hq => hq.2)
    have h2 (j : J) (s : ℝ) (p : ℂ × ℝ) (hp : p ∈ D j) :
        c (G s) (n j p) - c F (n j p) = A j p (f j (s, p) - φ j p) := by
      rw [hc (hG s) j p hp, hc hF j p hp, map_sub]
    have h3 (s : ℝ) (x : M) (hx : x ∉ ⋃ j, n j '' C j) : c (G s) x - c F x = 0 := by
      rw [hc0 (hG s) (fun j p hp => (hfC j s p hp).1) x hx, hc0 hF hφC x hx, sub_zero]
    have h4 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
        fun q : ℝ × M => c (G q.1) q.2 - c F q.2 :=
      contMDiff_of_comp_eq hn' (fun j => (hn j).isOpen) hcl hsub
        (g := fun j q => A j q.2 (f j q - φ j q.2))
        (fun j => ((hA j).comp contDiffOn_snd fun q hq => hq.2).clm_apply (h1 j))
        (G := fun s x => c (G s) x - c F x) h2 h3
    exact ⟨h4, fun l => exists_norm_pathDerivs_le N.isFrame hn' (fun j => (hn j).isOpen) hCD hC hA
      h1 h4 h2 h3 (w := fun s => Real.exp (κ' * s)) (fun s _ => (Real.exp_pos _).le) hφκ l⟩
  have him {F F' : ExactField o} (x : M) : imQ (formField N.frame F.form x) -
      imQ (formField N.frame F'.form x) = imQCLM (c F x - c F' x) := by
    rw [← imQCLM_apply, ← imQCLM_apply, ← map_sub, sub_sub_sub_cancel_right]
  obtain ⟨h3, h4⟩ := key (T := Iic 0) (κ' := κ) hf₁ (fun j p hp => (hfC j 0 p hp).2.1) h₁
    fun j k => (hfκ j k).imp fun K hK s hs p hp => (hK s p hp).1 hs
  obtain ⟨h5, h6⟩ := key (T := Ici 0) (κ' := -κ) hf₂ (fun j p hp => (hfC j 0 p hp).2.2) h₂
    fun j k => (hfκ j k).imp fun K hK s hs p hp => (hK s p hp).2 hs
  refine ⟨fun t => (hG t).frame_eq.trans h₁.frame_eq.symm, h₂.frame_eq.trans h₁.frame_eq.symm, ?_,
    fun t x hx => form_eq_of_formField_eq N (sub_left_injective
      (b := formField N.frame N.form x) ?_), ⟨κ, hκ, fun l => ?_⟩, κ, hκ, fun l => ?_⟩
  · rw [h₁.frame_eq]
    exact (((contMDiff_formField N.isFrame N.isSmoothForm).comp contMDiff_snd).add hcs).congr
      fun q => (add_sub_cancel _ _).symm
  · exact (hc0 (hG t) (fun j p hp => (hfC j t p hp).1) x hx).trans
      (hc0 h₁ (fun j p hp => (hfC j 0 p hp).2.1) x hx).symm
  · obtain ⟨B, hB⟩ := h4 l
    refine ⟨‖imQCLM‖ * B, fun t ht y => ?_⟩
    simp only [h₁.frame_eq, him]
    rw [pathDerivs_clm N.isFrame imQCLM (f := fun s z => c (G (-s)) z - c G₁ z)
      (h3.comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) l, mul_assoc]
    refine (imQCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_pathDerivs_neg_time N.isFrame (f := fun s x => c (G s) x - c G₁ x) h3, ← mul_neg]
    exact hB (-t) (neg_nonpos.2 ht) y
  · obtain ⟨B, hB⟩ := h6 l
    refine ⟨‖imQCLM‖ * B, fun t ht y => ?_⟩
    simp only [h₁.frame_eq, him]
    rw [pathDerivs_clm N.isFrame imQCLM h5 l, mul_assoc, ← neg_mul]
    exact (imQCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hB t ht y) (norm_nonneg _))

end Bent

end SeibergWitten.HeegaardPlug
