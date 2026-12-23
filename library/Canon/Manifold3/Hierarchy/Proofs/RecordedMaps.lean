/-
Certificates of homeomorphisms give recorded maps.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.CutPoints
import Canon.Manifold3.Hierarchy

/-!
# Recorded maps from certificates

A certificate of a homeomorphism of two lists, followed by a map that is linear on the simplices of
the first, is a recorded map.  Labels can be moved by one.

## Main results

* `NormalSurfaces.Haken.exists_isRecordedMap`.
* `NormalSurfaces.Haken.isRecordedMap_tail`.

This file contains lemmas only.
-/

open Set Function NormalSurface Manifold3

namespace NormalSurfaces.Haken

/-- A sum over the labels of a list. -/
theorem sum_mem_list {E : Type*} [AddCommMonoid E] {N : ℕ} {l : List ℕ} (hl : ∀ j ∈ l, j ≤ N)
    (g : ℕ → E) : ∑ v : Fin (N + 1), (if (v : ℕ) ∈ l then g v else 0) = ∑ j ∈ l.toFinset, g j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j ∈ l then g j else 0) (N + 1), ← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun j => ?_) fun _ _ => rfl
  rw [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
  exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le (hl j h), h⟩⟩

/-- A sum with one weight. -/
theorem sum_single_smul {l : List ℕ} {j : ℕ} (hj : j ∈ l) (n : ℕ) (P : List (List ℕ)) :
    ∑ i ∈ l.toFinset, (Pi.single j 1 : ℕ → ℝ) i • PLEncoding.point n P i = PLEncoding.point n P j := by
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_smul])
    fun h => absurd (List.mem_toFinset.2 hj) h, Pi.single_eq_same, one_smul]

/-- The point of a simplex with given weights. -/
theorem exists_weights {N : ℕ} {L : List (List ℕ)} (hN : ∀ l ∈ L, ∀ j ∈ l, j ≤ N) {l : List ℕ}
    (hl : l ∈ L) {r : ℕ → ℝ} (h0 : ∀ j, 0 ≤ r j) (h1 : ∑ j ∈ l.toFinset, r j = 1) :
    ∃ y : tetrahedraSpace (N, L), ∀ (n : ℕ) (P : List (List ℕ)),
      pointMap n P N y = ∑ j ∈ l.toFinset, r j • PLEncoding.point n P j := by
  refine ⟨⟨fun v => if (v : ℕ) ∈ l then r v else 0, mem_tetrahedraSpace_list.2
    ⟨⟨fun v => ?_, ?_⟩, l, hl, fun v hv => by_contra fun h => hv (if_neg h)⟩⟩, fun n P => ?_⟩
  · dsimp only
    split_ifs
    exacts [h0 v, le_rfl]
  · exact (sum_mem_list (hN l hl) r).trans h1
  · rw [pointMap_apply, ← sum_mem_list (hN l hl) fun j => r j • PLEncoding.point n P j]
    exact Finset.sum_congr rfl fun v _ => by
      dsimp only
      split_ifs <;> simp

/-- **A certificate, followed by a linear map on the simplices of its first list, is recorded.** -/
theorem exists_isRecordedMap {a b d : ℕ × List (List ℕ)} (ha : IsTetrahedronList a)
    (hb : IsTetrahedronList b) {cert : List (List ℕ) × List (List ℕ) × List (List ℕ) ×
      List (List ℕ × List ℕ) × List (List ℕ × List ℕ)} (h : homeoTest a b cert = true)
    {Z : Set (tetrahedraSpace d)} (f : tetrahedraSpace a ≃ₜ Z) {Q : List (List ℕ)}
    (hf : ∀ x, ((f x : tetrahedraSpace d) : Fin (d.1 + 1) → ℝ) = pointMap d.1 Q a.1 x)
    (hQ : Q.length = a.1 + 1 ∧ ∀ p ∈ Q, p.length = d.1 + 1 ∧ 0 < p.sum) :
    ∃ g : tetrahedraSpace b ≃ₜ Z,
      IsRecordedMap (cert.2.1, composePoints d.1 Q cert.1, cert.2.2.1)
        (fun x => (g x : tetrahedraSpace d)) ∧
        ∀ l ∈ cert.2.2.1, ∀ j ∈ l, ∃ x : tetrahedraSpace b,
          (x : Fin (b.1 + 1) → ℝ) = PLEncoding.point b.1 cert.2.1 j := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ ▸ h
  have hlt : ∀ l ∈ cert.2.2.1, ∀ j ∈ l, j < cert.1.length := fun l hl =>
    ((of_isSubdivisionCert h1).2.1 l hl).2.1
  have hN : ∀ l ∈ cert.2.2.1, ∀ j ∈ l, j ≤ cert.1.length := fun l hl j hj => (hlt l hl j hj).le
  obtain ⟨F, hF⟩ := exists_homeomorph_pointMap ha hN h1
  obtain ⟨G, hG⟩ := exists_homeomorph_pointMap hb hN h2
  refine ⟨G.symm.trans (F.trans f), ⟨fun x => ?_, fun l hl r h0 hr x hx => ?_⟩, fun l hl j hj => ?_⟩
  · obtain ⟨⟨hpos, hsum⟩, l, hl, hsupp⟩ := mem_tetrahedraSpace_list.1 (G.symm x).2
    let r : ℕ → ℝ := fun j => if hj : j < cert.1.length + 1 then (G.symm x).1 ⟨j, hj⟩ else 0
    have hr (v : Fin (cert.1.length + 1)) :
        (if (v : ℕ) ∈ l then r v else 0) = (G.symm x).1 v := by
      split_ifs with hv
      · exact dif_pos v.isLt
      · exact (by_contra fun h => hv (hsupp v (Ne.symm h)))
    have hr1 : ∑ j ∈ l.toFinset, r j = 1 :=
      (sum_mem_list (hN l hl) r).symm.trans ((Finset.sum_congr rfl fun v _ => hr v).trans hsum)
    refine ⟨l, hl, r, fun j => ?_, hr1, ?_⟩
    · dsimp only [r]
      split_ifs
      exacts [hpos _, le_rfl]
    · have hx := hG (G.symm x)
      rw [G.apply_symm_apply] at hx
      rw [hx, pointMap_apply, ← sum_mem_list (hN l hl) fun j => r j • PLEncoding.point b.1 cert.2.1 j]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← hr v]
      split_ifs <;> simp
  · obtain ⟨y, hy⟩ := exists_weights hN hl h0 hr
    obtain rfl : G y = x := Subtype.ext ((hG y).trans ((hy _ _).trans hx.symm))
    change ((f (F (G.symm (G y))) : tetrahedraSpace d) : Fin (d.1 + 1) → ℝ) = _
    rw [G.symm_apply_apply, hf, hF, hy, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_smul, point_composePoints hQ.2 hQ.1 (of_isSubdivisionCert h1).1
      (hlt l hl j (List.mem_toFinset.1 hj))]
  · obtain ⟨y, hy⟩ := exists_weights hN hl (r := Pi.single j 1)
      (fun i => by rcases eq_or_ne i j with rfl | hi <;> simp [*])
      (by rw [Finset.sum_pi_single', if_pos (List.mem_toFinset.2 hj)])
    exact ⟨G y, (hG y).trans ((hy _ _).trans (sum_single_smul hj _ _))⟩

/-- A point with a zero in front, without it. -/
theorem point_map_tail {n : ℕ} {Q : List (List ℕ)} {j : ℕ}
    (h : PLEncoding.point (n + 1) Q j 0 = 0) (hne : PLEncoding.point (n + 1) Q j ≠ 0)
    (v : Fin (n + 1)) :
    PLEncoding.point n (Q.map List.tail) j v = PLEncoding.point (n + 1) Q j v.succ := by
  have e : (Q.map List.tail).getD j [] = (Q.getD j []).tail := by
    rcases lt_or_ge j Q.length with hj | hj
    · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj, List.getElem_map]
    · rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ hj, List.tail_nil]
  simp only [PLEncoding.point, PLEncoding.ratPoint, e] at h hne ⊢
  cases hq : Q.getD j [] with
  | nil => simp
  | cons z t =>
    rw [hq] at h hne
    have hz : z = 0 := by
      rcases div_eq_zero_iff.1 h with h | h
      · simpa using h
      · refine absurd (funext fun i => ?_) hne
        change ((z :: t).getD i 0 : ℝ) / ((z :: t).sum : ℕ) = 0
        rw [h, div_zero]
    simp [hz]

/-- A recorded map takes the points to the points. -/
theorem apply_point_of_isRecordedMap {b d : ℕ × List (List ℕ)}
    {m : List (List ℕ) × List (List ℕ) × List (List ℕ)} {f : tetrahedraSpace b → tetrahedraSpace d}
    (hm : IsRecordedMap m f) {l : List ℕ} (hl : l ∈ m.2.2) {j : ℕ} (hj : j ∈ l)
    {x : tetrahedraSpace b} (hx : (x : Fin (b.1 + 1) → ℝ) = PLEncoding.point b.1 m.1 j) :
    (f x : Fin (d.1 + 1) → ℝ) = PLEncoding.point d.1 m.2.1 j := by
  have h := hm.2 l hl (Pi.single j 1)
    (fun i => by rcases eq_or_ne i j with rfl | hi <;> simp [*])
    (by rw [Finset.sum_pi_single', if_pos (List.mem_toFinset.2 hj)]) x
  rw [sum_single_smul hj, sum_single_smul hj] at h
  exact h hx

/-- **Labels can be moved by one.** -/
theorem isRecordedMap_tail {b c : ℕ × List (List ℕ)} {D : List (List ℕ)}
    {m : List (List ℕ) × List (List ℕ) × List (List ℕ)}
    {f : tetrahedraSpace b → tetrahedraSpace (c.1 + 1, D)} (hm : IsRecordedMap m f)
    (hpt : ∀ l ∈ m.2.2, ∀ j ∈ l, ∃ x : tetrahedraSpace b,
      (x : Fin (b.1 + 1) → ℝ) = PLEncoding.point b.1 m.1 j)
    (h0 : ∀ x : tetrahedraSpace (c.1 + 1, D), x.1 0 = 0)
    (e : tetrahedraSpace (c.1 + 1, D) → tetrahedraSpace c)
    (he : ∀ (x : tetrahedraSpace (c.1 + 1, D)) (v : Fin (c.1 + 1)), (e x).1 v = x.1 v.succ) :
    IsRecordedMap (m.1, m.2.1.map List.tail, m.2.2) fun x => e (f x) := by
  refine ⟨hm.1, fun l hl r hr0 hr1 x hx => funext fun v => ?_⟩
  refine (he (f x) v).trans ((congrFun (hm.2 l hl r hr0 hr1 x hx) v.succ).trans ?_)
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨z, hz⟩ := hpt l hl j (List.mem_toFinset.1 hj)
  have hfz := apply_point_of_isRecordedMap hm hl (List.mem_toFinset.1 hj) hz
  have h1 : ∑ v, (f z).1 v = 1 := (mem_tetrahedraSpace_list.1 (f z).2).1.2
  refine congrArg (r j * ·) (point_map_tail ((congrFun hfz 0).symm.trans (h0 (f z)))
    (fun hn => ?_) v).symm
  rw [hfz] at h1
  refine zero_ne_one (Eq.trans (Eq.symm ?_) h1)
  exact Finset.sum_eq_zero fun v _ => congrFun hn v

end NormalSurfaces.Haken
