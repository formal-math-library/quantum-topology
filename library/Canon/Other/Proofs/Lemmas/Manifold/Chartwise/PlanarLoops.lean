import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarPeripheral
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveCentraliser

/-!
# Loops at the sides of bands on a surface of genus at least two

The loops round a band at two heights, tied to a base point by paths, are conjugate by the loop
crossing the band between these paths. A loop round a band that is not null commutes only with its
powers and is not conjugate to its inverse.

## Main definitions

* `Canon.crossingLoop`: the loop crossing a band between two tying paths.

## Main results

* `Canon.crossingLoop_conj`: the conjugation of the two tied edges;
* `Canon.mem_zpowers_of_commute_tie`, `Canon.ne_conj_inv_of_tie`: centralisers of tied edges.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)

namespace Canon

open AxisPunctures

namespace AxisPunctures

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x a b : X}

/-- Tying twice is tying by the composed path. -/
theorem tie_tie (u : Quotient x a) (w : Quotient a b) (c : Quotient b b) :
    tieHom u (tie w c) = tie (u.trans w) c := by
  change (u.trans ((w.trans c).trans w.symm)).trans u.symm = _
  have hsym : Path.Homotopic.Quotient.symm (u.trans w) = w.symm.trans u.symm := by
    induction u using Path.Homotopic.Quotient.ind with | mk u => ?_
    induction w using Path.Homotopic.Quotient.ind with | mk w => ?_
    simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      Path.trans_symm]
  rw [tie, hsym]
  simp only [Path.Homotopic.Quotient.trans_assoc]

/-- Tying by a path and back changes nothing. -/
theorem tieHom_symm_tieHom (u : Quotient x a) (c : FundamentalGroup X a) :
    tieHom u.symm (tieHom u c) = c := by
  have h : tieHom u c = tie u (FundamentalGroup.toPath c) := rfl
  rw [h, tie_tie, Path.Homotopic.Quotient.symm_trans]
  change (((Quotient.refl a).trans _).trans (Quotient.refl a).symm) = c
  rw [Path.Homotopic.Quotient.refl_trans]
  have : (Quotient.refl a).symm = Quotient.refl a :=
    congrArg Path.Homotopic.Quotient.mk Path.refl_symm
  rw [this, Path.Homotopic.Quotient.trans_refl]

end AxisPunctures

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

/-- The loop crossing a band at angle zero between paths to the two heights. -/
def crossingLoop {b : ℝ × ℝ → M} (hb : IsAnnularBand (𝓡 2) b) (u v : ℝ) {x : M}
    (p : Quotient x (b (0, u))) (q : Quotient x (b (0, v))) : FundamentalGroup M x :=
  FundamentalGroup.fromPath
    ((p.trans (Path.Homotopic.Quotient.mk (bandSeg hb u v))).trans q.symm)

/-- The edges at two heights, tied by paths, differ by conjugation by the crossing loop. -/
theorem crossingLoop_conj {b : ℝ × ℝ → M} (hb : IsAnnularBand (𝓡 2) b) (u v : ℝ) {x : M}
    (p : Quotient x (b (0, u))) (q : Quotient x (b (0, v))) :
    crossingLoop hb u v p q * tie p (Path.Homotopic.Quotient.mk (bandEdge hb u)) *
      (crossingLoop hb u v p q)⁻¹ = tie q (Path.Homotopic.Quotient.mk (bandEdge hb v)) := by
  set s := Path.Homotopic.Quotient.mk (bandSeg hb u v)
  set c := Path.Homotopic.Quotient.mk (bandEdge hb u)
  have hc : c = (s.trans (Path.Homotopic.Quotient.mk (bandEdge hb v))).trans s.symm := by
    rw [← bandEdge_trans_bandSeg, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
  rw [mul_assoc, FundamentalGroup.mul_def, FundamentalGroup.mul_def, FundamentalGroup.inv_def]
  simp only [crossingLoop, tie, FundamentalGroup.fromPath]
  have hG : Path.Homotopic.Quotient.symm ((p.trans s).trans q.symm) =
      q.trans (s.symm.trans p.symm) := by
    induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
    induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
    show Path.Homotopic.Quotient.symm _ = _
    simp only [s, ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      Path.trans_symm, Path.symm_symm]
  change ((Path.Homotopic.Quotient.symm _).trans _).trans _ = _
  rw [hG, hc]
  have h1 : ∀ {y : M} (z : Quotient (b (0, u)) y), p.symm.trans (p.trans z) = z := fun z => by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  have h2 : ∀ {y : M} (z : Quotient (b (0, v)) y), s.symm.trans (s.trans z) = z := fun z => by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  simp only [Path.Homotopic.Quotient.trans_assoc, h1, h2]
  exact congrArg _ (congrArg _ (h2 q.symm))

/-- A compact set off the cores of finitely many bands is off thin strips round them. -/
theorem exists_forall_notMem_strips {ι : Type*} [Finite ι] {X : Type*} [TopologicalSpace X]
    [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {e : ι → ℝ × ℝ → X}
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) {K : Set X} (hK : IsCompact K)
    (hKe : K ⊆ coreCompl e) :
    ∃ δ > 0, ∀ i t u, |u| < δ → e i (t, u) ∉ K := by
  have h : ∀ i, ∀ᶠ u in 𝓝 (0 : ℝ), ∀ t, e i (t, u) ∉ K := fun i => by
    have hopen : IsOpen ((e i) ⁻¹' Kᶜ) := hK.isClosed.isOpen_compl.preimage
      (he i).contMDiff.continuous
    obtain ⟨U, V, -, hV, hU, hVsub, hUV⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ))
      (b := 1)) (isCompact_singleton (x := (0 : ℝ))) hopen (fun q ⟨_, hq⟩ hqK => by
        rw [mem_singleton_iff] at hq
        exact hKe hqK i q.1 (by rw [← hq]))
    filter_upwards [hV.mem_nhds (hVsub rfl)] with u hu t
    have hper : e i (t, u) = e i (Int.fract t, u) := by
      have hp : Function.Periodic (fun s => e i (s, u)) 1 := fun s => (he i).periodic s u
      rw [Int.fract]
      simpa using (hp.sub_int_mul_eq ⌊t⌋ (x := t)).symm
    rw [hper]
    exact hUV (show (Int.fract t, u) ∈ U ×ˢ V from
      ⟨hU ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hu⟩)
  obtain ⟨δ, hδ, h'⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 h)
  exact ⟨δ, hδ, fun i t u hu => h' (by simpa [Real.dist_eq] using hu) i t⟩

section Centraliser

variable {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier] {g : ℕ}
  {b : ℝ × ℝ → S.carrier} {x : S.carrier}

/-- What commutes with a tied edge that is not null is a power of it. -/
theorem mem_zpowers_of_commute_tie (hg : 2 ≤ g) (hS : homTwoCard S.carrier = 2 ^ (2 * g))
    (hb : IsAnnularBand (𝓡 2) b) {u : ℝ} (w : Quotient x (b (0, u)))
    (h1 : tie w (Path.Homotopic.Quotient.mk (bandEdge hb u)) ≠ 1) {c : FundamentalGroup S.carrier x}
    (hc : Commute c (tie w (Path.Homotopic.Quotient.mk (bandEdge hb u)))) :
    c ∈ Subgroup.zpowers (tie w (Path.Homotopic.Quotient.mk (bandEdge hb u))) := by
  set P := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (bandEdge hb u))
  have hP : tie w (Path.Homotopic.Quotient.mk (bandEdge hb u)) = tieHom w P := rfl
  have hback : tieHom w.symm (tieHom w P) = P := tieHom_symm_tieHom w P
  obtain ⟨m, hm⟩ := (hb.parallel u).mem_zpowers_of_commute hg hS (bandEdge hb u) (fun t => rfl)
    (fun h => h1 (by rw [hP]; exact (congrArg (tieHom w) h).trans (map_one _)))
    (show Commute (tieHom w.symm c) P by simpa [hP, hback] using hc.map (tieHom w.symm))
  refine ⟨m, ?_⟩
  change tieHom w P ^ m = c
  have hw : w.symm.symm = w := by
    induction w using Path.Homotopic.Quotient.ind with | mk w => ?_
    exact congrArg Path.Homotopic.Quotient.mk w.symm_symm
  have hc' := tieHom_symm_tieHom w.symm c
  rw [hw] at hc'
  rw [← map_zpow, show P ^ m = tieHom w.symm c from hm, hc']

/-- A tied edge that is not null is not conjugate to its inverse. -/
theorem ne_conj_inv_of_tie (hg : 2 ≤ g) (hS : homTwoCard S.carrier = 2 ^ (2 * g))
    (hb : IsAnnularBand (𝓡 2) b) {u : ℝ} (w : Quotient x (b (0, u)))
    (h1 : tie w (Path.Homotopic.Quotient.mk (bandEdge hb u)) ≠ 1)
    (c : FundamentalGroup S.carrier x) :
    c * tie w (Path.Homotopic.Quotient.mk (bandEdge hb u)) * c⁻¹ ≠
      (tie w (Path.Homotopic.Quotient.mk (bandEdge hb u)))⁻¹ := by
  set a := tie w (Path.Homotopic.Quotient.mk (bandEdge hb u))
  intro h
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S.carrier
  obtain ⟨htf, -⟩ := isMulTorsionFree_and_noncommutingPairsFree_of_surface (I := 𝓡 2)
    finrank_euclideanSpace_fin (fun _ => BoundarylessManifold.isInteriorPoint) S.orientation x
  have h2 : Commute (c * c) a := by
    change c * c * a = a * (c * c)
    have h' : c * a = a⁻¹ * c := by rw [← h, inv_mul_cancel_right]
    have h'' : c * a⁻¹ = a * c := by
      rw [← mul_inv_eq_iff_eq_mul, ← inv_inj, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv,
        ← mul_assoc]
      exact h
    rw [mul_assoc c c, h', ← mul_assoc, h'', mul_assoc]
  obtain ⟨m, hm : a ^ m = c * c⟩ := mem_zpowers_of_commute_tie hg hS hb w h1 h2
  have hconj : c * a ^ m * c⁻¹ = a ^ (-m) := by rw [← conj_zpow, h, inv_zpow, zpow_neg]
  rw [hm, mul_assoc, mul_assoc, mul_inv_cancel, mul_one, ← hm] at hconj
  have hm0 : m = 0 := by
    have h3 : a ^ (m - -m) = 1 := by rw [zpow_sub, ← hconj, mul_inv_cancel]
    rw [IsMulTorsionFree.zpow_eq_one_iff_right h1] at h3
    omega
  have hc1 : c = 1 := by
    refine (pow_eq_one_iff_left (n := 2) (by norm_num)).1 ?_
    rw [pow_two, ← hm, hm0, zpow_zero]
  rw [hc1, one_mul, inv_one, mul_one] at h
  refine h1 ((pow_eq_one_iff_left (n := 2) (by norm_num)).1 ?_)
  rw [pow_two]
  exact mul_eq_one_iff_eq_inv.2 h

end Centraliser

end Canon

end
