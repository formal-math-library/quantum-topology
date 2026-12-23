import Canon.Other.Proofs.Lemmas.Knot.Virtual.CrossingPiece

/-!
# A piece of a link that moves to where it crosses nothing

A piece of a component of a link in a thickened surface that lies on top and whose projection can
be deformed, the ends fixed, to a curve that meets nothing takes the crossings along it away: the
link is isotopic to one whose Gauss diagram is the erasure of their arrows.

## Main results

* `Canon.exists_periodic_piece`;
* `Canon.GaussDiagram.exists_isotopic_of_clearPiece`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

/-- A closed curve may be replaced on an interval shorter than a turn by any curve with the same
germs at the two ends. -/
theorem exists_periodic_piece {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    {P Q : ℝ → X} (hP : ContMDiff 𝓘(ℝ) I ∞ P) (hper : Periodic P 1) {a b : ℝ} (hab : a < b)
    (hb : b < a + 1) (hQ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ) I ∞ Q t) (hQa : Q =ᶠ[𝓝 a] P)
    (hQb : Q =ᶠ[𝓝 b] P) :
    ∃ P' : ℝ → X, ContMDiff 𝓘(ℝ) I ∞ P' ∧ Periodic P' 1 ∧
      (∀ t ∈ Icc b (a + 1), P' t = P t) ∧ ∀ t ∈ Icc a b, P' =ᶠ[𝓝 t] Q := by
  set F : ℝ → X := fun u => if u < b then Q u else P u
  set P' : ℝ → X := fun t => F (a + Int.fract (t - a))
  have hperP' : Periodic P' 1 := fun t => by
    simp only [P', show t + 1 - a = t - a + 1 by ring, Int.fract_add_one]
  have hval : ∀ u ∈ Ico a (a + 1), P' u = F u := fun u hu => by
    simp only [P', Int.fract_eq_self.2 ⟨sub_nonneg.2 hu.1, by linarith [hu.2]⟩, add_sub_cancel]
  have hout : ∀ t ∈ Icc b (a + 1), P' t = P t := fun t ht => by
    rcases ht.2.lt_or_eq with h | rfl
    · rw [hval t ⟨by linarith [ht.1], h⟩]
      exact if_neg ht.1.not_gt
    · rw [hperP', hper, hval a ⟨le_rfl, by linarith⟩, show F a = Q a from if_pos hab]
      exact hQa.eq_of_nhds
  have hleft : ∀ t ∈ Icc (b - 1) a, P' t = P t := fun t ht => by
    rw [← hperP' t, ← hper t]
    exact hout _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hgerm : ∀ t ∈ Icc a b, P' =ᶠ[𝓝 t] Q := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | hlt
    · filter_upwards [hQa, Ioo_mem_nhds (show b - 1 < a by linarith) hab] with u hu hu'
      rcases lt_or_ge u a with h | h
      · rw [hleft u ⟨hu'.1.le, h.le⟩, hu]
      · rw [hval u ⟨h, by linarith [hu'.2]⟩]
        exact if_pos hu'.2
    rcases ht.2.eq_or_lt with rfl | hlt'
    · filter_upwards [hQb, Ioo_mem_nhds hab hb] with u hu hu'
      rw [hval u ⟨hu'.1.le, hu'.2⟩]
      simp only [F]
      split_ifs
      exacts [rfl, hu.symm]
    · filter_upwards [Ioo_mem_nhds hlt hlt'] with u hu
      rw [hval u ⟨hu.1.le, by linarith [hu.2]⟩]
      exact if_pos hu.2
  refine ⟨P', fun t => ?_, hperP', hout, hgerm⟩
  have hshift : ∀ k : ℤ, P' = P' ∘ fun u => u + k := fun k =>
    funext fun u => by simpa using ((hperP'.int_mul k) u).symm
  set k := -⌊t - a⌋
  have hk : t + k ∈ Ico a (a + 1) := by
    simp only [k, Int.cast_neg]
    constructor <;> linarith [Int.floor_le (t - a), Int.lt_floor_add_one (t - a)]
  rw [hshift k]
  refine ContMDiffAt.comp t ?_ (contDiff_id.add contDiff_const).contMDiff.contMDiffAt
  show ContMDiffAt 𝓘(ℝ) I ∞ P' (t + k)
  rcases le_or_gt (t + k) b with h | h
  · exact (hQ _ ⟨hk.1, h⟩).congr_of_eventuallyEq (hgerm _ ⟨hk.1, h⟩)
  · refine hP.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h hk.2] with u hu
    exact hout u ⟨hu.1.le, hu.2.le⟩

namespace GaussDiagram

variable {G H : GaussDiagram} {S : ClosedOrientedManifold 2} {L : SurfaceLink S}

/-- A piece that lies on top and moves to an immersed piece meeting nothing takes away the
arrows that have an end in it. -/
theorem exists_isotopic_of_clearPiece (hL : L.IsGeneric)
    {v : Fin G.numArrows × Bool → Fin L.numComponents × ℝ} (hF : G.FollowsParameters v)
    (hdouble : ∀ p, L.IsDoublePoint p ↔ ∃ x, SameParam (v x) p)
    (harr : ∀ c, L.shadow (v (c, true)).1 (v (c, true)).2 =
        L.shadow (v (c, false)).1 (v (c, false)).2 ∧
      L.height (v (c, false)).1 (v (c, false)).2 < L.height (v (c, true)).1 (v (c, true)).2 ∧
      (G.isPositive c = true ↔ IsPositiveFrame
        (S.orientation.orient (L.shadow (v (c, true)).1 (v (c, true)).2))
        (planeFrame (L.shadowVelocity (v (c, true)).1 (v (c, true)).2)
          (L.shadowVelocity (v (c, false)).1 (v (c, false)).2))))
    {E : Finset (Fin G.numArrows)} (hE : G.IsErasure H E) (i : Fin L.numComponents)
    {A a' a b b' B : ℝ} (hA : A < a') (ha : a' < a) (hab : a ≤ b) (hb : b < b') (hB : b' < B)
    (hlen : B - A < 1) (up : Bool)
    (hclear : ∀ t ∈ Icc A B, L.IsDoublePoint (i, t) → t ∈ Icc a b)
    (habove : ∀ t ∈ Icc a b, ∀ q : Fin L.numComponents × ℝ,
      L.shadow i t = L.shadow q.1 q.2 → (q.1 = i → ∀ k : ℤ, q.2 + k ∉ Icc A B) →
      L.height q.1 q.2 < L.height i t)
    (hself : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → L.shadow i x = L.shadow i y →
      if up then L.height i x < L.height i y else L.height i y < L.height i x)
    (hmem : ∀ c, c ∈ E ↔ ∃ β, (v (c, β)).1 = i ∧ ∃ k : ℤ, (v (c, β)).2 + k ∈ Icc a b)
    {P' : ℝ → S.carrier} (hP' : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ P') (hper : Periodic P' 1)
    (heq : ∀ t ∈ Icc b (a + 1), P' t = L.shadow i t)
    (himm : ∀ t ∈ Icc a b, (curveVelocity (𝓡 2) P' t : EuclideanSpace ℝ (Fin 2)) ≠ 0)
    (hnew : ∀ t ∈ Icc a b, ∀ q : Fin L.numComponents × ℝ,
      Function.update L.shadow i P' q.1 q.2 = P' t → SameParam q (i, t))
    (K : ℝ × ℝ → S.carrier) (hK : ContinuousOn K (Icc 0 1 ×ˢ Icc a b))
    (hKW : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b, ∀ u ∈ Icc A a' ∪ Icc b' B, L.shadow i u ≠ K p)
    (hK0 : ∀ t ∈ Icc a b, K (0, t) = L.shadow i t) (hK1 : ∀ t ∈ Icc a b, K (1, t) = P' t)
    (hKa : ∀ s ∈ Icc (0 : ℝ) 1, K (s, a) = L.shadow i a)
    (hKb : ∀ s ∈ Icc (0 : ℝ) 1, K (s, b) = L.shadow i b) :
    ∃ L' : SurfaceLink S, L.IsIsotopic L' ∧ H.IsGaussDiagramOf L' := by
  obtain ⟨e, he, hsign, hFe⟩ := hE.exists_followsParameters hF
  refine exists_isotopic_of_crossingPiece hL hF hdouble harr i hA ha hab hb hB hlen up hclear
    habove hself hP' hper heq himm hFe (fun c => .inl ⟨e c, hsign c, fun β => ⟨⟨rfl, 0, by simp⟩, ?_⟩⟩)
    (fun c hc => ?_) (fun t ht q hq => .inl (hnew t ht q hq)) K hK hKW hK0 hK1 hKa hKb
  · exact fun hi k hk => (he (e c)).1 ⟨c, rfl⟩ ((hmem _).2 ⟨β, hi, k, hk⟩)
  · obtain ⟨d, rfl⟩ := (he c).2 fun hmem' => by
      obtain ⟨β, hi, k, hk⟩ := (hmem c).1 hmem'
      exact hc β hi k hk
    exact ⟨d, fun β => ⟨rfl, 0, by simp⟩⟩

end GaussDiagram

end Canon
