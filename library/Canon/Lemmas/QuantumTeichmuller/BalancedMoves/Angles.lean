import Canon.Lemmas.QuantumTeichmuller.BalancedMoves.FiveAngles
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.ThreeTwo

/-!
# The angles of the two sides of a 3-2 move

The angles of the two sides of a shaped 3-2 move depend on each other by linear maps: those of the
side of two tetrahedra are determined by those of the other side, which they determine up to a gauge
transformation.

## Main results

* `QuantumTeichmuller.ThreeTwoData.exists_lift`: from two tetrahedra to three.
* `QuantumTeichmuller.ThreeTwoData.exists_drop`: from three tetrahedra to two.
-/

open QuantumTeichmuller.OrderedTriangulation

noncomputable section

namespace QuantumTeichmuller

namespace ThreeTwoData

variable {X Y : OrderedTriangulation} {B : X.BoundaryFace ≃ Y.BoundaryFace} (D : ThreeTwoData X Y B)

/-- The angles `w` of `X` and `v` of `Y` are related as by a shaped 3-2 move, for angles that sum to
`m` in every tetrahedron. -/
def AreRelated (w : X.Tet → Fin 3 → ℝ) (v : Y.Tet → Fin 3 → ℝ) (m : ℝ) : Prop :=
  (∀ o, v (D.v (.inr o)) = w (D.u (.inr o))) ∧
    ∑ r, fiveAngle r.1 D.p D.q (w (D.u (.inl r))) = 2 * m ∧
    ∀ i j : Fin 5, i ≠ j → ({i, j} : Finset (Fin 5)) ≠ {D.p, D.q} →
      ∑ r, fiveAngle r.1 i j (w (D.u (.inl r))) = ∑ r, fiveAngle r.1 i j (v (D.v (.inl r)))

/-- The signs of the five tetrahedra of a 3-2 move. -/
def IsAlternating : Prop :=
  ∃ σ : ℤˣ, (∀ r, X.sign (D.u (.inl r)) = -σ * (-1) ^ (r.1 : ℕ)) ∧
    ∀ a, Y.sign (D.v (.inl a)) = σ * (-1) ^ (a.1 : ℕ)

/-- The five points, in the order of `sum_univ_of_nodup`. -/
theorem nodup : [D.a, D.a', D.a'', D.p, D.q].Nodup := by
  simp [D.a_lt.ne, (D.a_lt.trans D.a'_lt).ne, D.a'_lt.ne, D.mem_a, D.mem_a', D.mem_a'', D.pq_lt.ne]

theorem areRelated_of_edges {w : X.Tet → Fin 3 → ℝ} {v : Y.Tet → Fin 3 → ℝ} {m : ℝ}
    {A : Fin 5 → Fin 3 → ℝ} {x y : Fin 3 → ℝ}
    (hA : ∀ r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}, w (D.u (.inl r)) = A r.1)
    (hx : v (D.v (.inl ⟨D.q, Or.inr rfl⟩)) = x) (hy : v (D.v (.inl ⟨D.p, Or.inl rfl⟩)) = y)
    (hrest : ∀ o, v (D.v (.inr o)) = w (D.u (.inr o)))
    (hpq : fiveAngle D.a D.p D.q (A D.a) + fiveAngle D.a' D.p D.q (A D.a') +
      fiveAngle D.a'' D.p D.q (A D.a'') = 2 * m)
    (h : ∀ r s t, [r, s, t, D.p, D.q].Nodup →
      fiveAngle r D.p s (A r) + fiveAngle t D.p s (A t) = fiveAngle D.q D.p s x ∧
      fiveAngle r D.q s (A r) + fiveAngle t D.q s (A t) = fiveAngle D.p D.q s y ∧
      fiveAngle s r t (A s) = fiveAngle D.p r t y + fiveAngle D.q r t x) :
    D.AreRelated w v m := by
  refine ⟨hrest, ?_, fun i j hij hne => ?_⟩
  · simp only [hA]
    exact (D.sum_three fun r => fiveAngle r D.p D.q (A r)).trans hpq
  have e3 := D.sum_three fun r => fiveAngle r i j (A r)
  have e2 : ∑ r, fiveAngle r.1 i j (v (D.v (.inl r))) =
      fiveAngle D.p i j y + fiveAngle D.q i j x := by
    have hV : ∀ r : {r : Fin 5 // r = D.p ∨ r = D.q}, v (D.v (.inl r)) =
        if r.1 = D.p then y else x := by
      rintro ⟨r, rfl | rfl⟩
      · rw [if_pos rfl, ← hy]
      · rw [if_neg D.pq_lt.ne', ← hx]
    simp only [hV]
    refine (D.sum_two fun r => fiveAngle r i j (if r = D.p then y else x)).trans ?_
    rw [if_pos rfl, if_neg D.pq_lt.ne']
  simp only [hA]
  rw [e3, e2]
  have key : ∀ {r s t : Fin 5}, [r, s, t, D.p, D.q].Nodup → ∀ g : Fin 5 → ℝ,
      g D.a + g D.a' + g D.a'' = g r + g s + g t := fun hn g => by
    have h1 := sum_univ_of_nodup D.nodup g
    have h2 := sum_univ_of_nodup hn g
    linarith
  have zero : ∀ {k l : Fin 5}, k ≠ l → ∀ w, fiveAngle l k l w = 0 := fun hkl w => by
    rw [fiveAngle_comm, fiveAngle_left _ _ hkl.symm]
  have third : ∀ i j : Fin 5, i ≠ j → (i ≠ D.p ∧ i ≠ D.q) → (j ≠ D.p ∧ j ≠ D.q) →
      ∃ s, [i, s, j, D.p, D.q].Nodup := by
    have := D.pq_lt.ne
    revert this
    generalize D.p = p
    generalize D.q = q
    clear * -
    revert p q
    decide +kernel
  have hp : ∀ s, (s ≠ D.p ∧ s ≠ D.q) → fiveAngle D.a D.p s (A D.a) + fiveAngle D.a' D.p s (A D.a') +
      fiveAngle D.a'' D.p s (A D.a'') = fiveAngle D.p D.p s y + fiveAngle D.q D.p s x := by
    intro s hs
    obtain ⟨r, t, hn⟩ := exists_nodup D.pq_lt.ne hs
    have hn' : [r, s, t, D.p, D.q].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn ⊢
      tauto
    rw [key hn' fun r => fiveAngle r D.p s (A r), zero hs.1.symm, fiveAngle_left _ _ hs.1.symm,
      ← (h r s t hn').1]
    ring
  have hq : ∀ s, (s ≠ D.p ∧ s ≠ D.q) → fiveAngle D.a D.q s (A D.a) + fiveAngle D.a' D.q s (A D.a') +
      fiveAngle D.a'' D.q s (A D.a'') = fiveAngle D.p D.q s y + fiveAngle D.q D.q s x := by
    intro s hs
    obtain ⟨r, t, hn⟩ := exists_nodup D.pq_lt.ne hs
    have hn' : [r, s, t, D.p, D.q].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn ⊢
      tauto
    rw [key hn' fun r => fiveAngle r D.q s (A r), zero hs.2.symm, fiveAngle_left _ _ hs.2.symm,
      ← (h r s t hn').2.1]
    ring
  by_cases hi : i ≠ D.p ∧ i ≠ D.q
  · by_cases hj : j ≠ D.p ∧ j ≠ D.q
    · obtain ⟨s, hn⟩ := third i j hij hi hj
      rw [key hn fun r => fiveAngle r i j (A r), zero hij, fiveAngle_left _ _ hij,
        ← (h i s j hn).2.2]
      ring
    · simp only [fiveAngle_comm _ i j]
      rcases (by tauto : j = D.p ∨ j = D.q) with rfl | rfl
      exacts [hp i hi, hq i hi]
  · have hj : j ≠ D.p ∧ j ≠ D.q := by
      refine ⟨?_, ?_⟩ <;> rintro rfl <;> rcases (by tauto : i = D.p ∨ i = D.q) with rfl | rfl
      exacts [hij rfl, hne (Finset.pair_comm _ _), hne rfl, hij rfl]
    rcases (by tauto : i = D.p ∨ i = D.q) with rfl | rfl
    exacts [hp j hj, hq j hj]

/-- The angles of `X` that belong to angles of `Y`. -/
theorem exists_lift : ∃ S : (Y.Tet → Fin 3 → ℝ) →ₗ[ℝ] (X.Tet → Fin 3 → ℝ),
    ∀ v m, (∀ t, ∑ j, v t j = m) → (∀ t, ∑ j, S v t j = m) ∧ D.AreRelated (S v) v m := by
  let S : (Y.Tet → Fin 3 → ℝ) →ₗ[ℝ] (X.Tet → Fin 3 → ℝ) :=
    { toFun := fun v t => Sum.elim (fun r => liftAngles D.p D.q (v (D.v (.inl ⟨D.q, Or.inr rfl⟩)))
        (v (D.v (.inl ⟨D.p, Or.inl rfl⟩))) r.1) (fun o => v (D.v (.inr o))) (D.u.symm t)
      map_add' := fun v v' => by
        funext t
        obtain ⟨r | o, rfl⟩ := D.u.surjective t <;>
          simp only [Pi.add_apply, Equiv.symm_apply_apply]
        · exact liftAngles_add _ _ _ _ _ _ _
        · rfl
      map_smul' := fun c v => by
        funext t
        obtain ⟨r | o, rfl⟩ := D.u.surjective t <;>
          simp only [Pi.smul_apply, Equiv.symm_apply_apply]
        · exact liftAngles_smul _ _ _ _ _ _
        · rfl }
  have hS : ∀ v t, S v t = Sum.elim (fun r => liftAngles D.p D.q
      (v (D.v (.inl ⟨D.q, Or.inr rfl⟩))) (v (D.v (.inl ⟨D.p, Or.inl rfl⟩))) r.1)
      (fun o => v (D.v (.inr o))) (D.u.symm t) := fun _ _ => rfl
  refine ⟨S, fun v m hv => ⟨fun t => ?_, ?_⟩⟩
  · rw [hS]
    rcases D.u.symm t with r | o
    · exact sum_liftAngles D.pq_lt.ne r.2 (hv _) (hv _)
    · exact hv _
  · refine D.areRelated_of_edges (A := liftAngles D.p D.q (v (D.v (.inl ⟨D.q, Or.inr rfl⟩)))
      (v (D.v (.inl ⟨D.p, Or.inl rfl⟩)))) (fun r => by simp [hS]) rfl rfl (fun o => by simp [hS]) ?_
      fun r s t h => liftAngles_edge h (hv _) (hv _)
    have h1 := D.nodup
    have h2 : [D.a', D.a, D.a'', D.p, D.q].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1 ⊢
      tauto
    have h3 : [D.a'', D.a, D.a', D.p, D.q].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1 ⊢
      tauto
    have h4 : [D.q, D.p, D.a, D.a', D.a''].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1 ⊢
      tauto
    have h5 : [D.p, D.q, D.a, D.a', D.a''].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1 ⊢
      tauto
    rw [liftAngles_pivot h1, liftAngles_pivot h2, liftAngles_pivot h3]
    linarith [(fiveAngle_add_add h4 (v (D.v (.inl ⟨D.q, Or.inr rfl⟩)))).trans (hv _),
      (fiveAngle_add_add h5 (v (D.v (.inl ⟨D.p, Or.inl rfl⟩)))).trans (hv _)]

/-- The angles of `Y` that belong to angles of `X`. -/
theorem exists_drop : ∃ S : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] (Y.Tet → Fin 3 → ℝ),
    ∀ w m, (∀ t, ∑ j, w t j = m) → ∑ r, fiveAngle r.1 D.p D.q (w (D.u (.inl r))) = 2 * m →
      (∀ t, ∑ j, S w t j = m) ∧ ((∀ t j, 0 < w t j) → ∀ t j, 0 < S w t j) ∧
        D.AreRelated w (S w) m := by
  classical
  let A : (X.Tet → Fin 3 → ℝ) → Fin 5 → Fin 3 → ℝ := fun w r =>
    if h : r ≠ D.p ∧ r ≠ D.q then w (D.u (.inl ⟨r, h⟩)) else 0
  have hA : ∀ w (r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}), w (D.u (.inl r)) = A w r.1 :=
    fun w r => by simp only [A, dif_pos r.2]
  have hAadd : ∀ w w', A (w + w') = A w + A w' := fun w w' => by
    funext r
    simp only [A, Pi.add_apply]
    split <;> simp
  have hAsmul : ∀ (c : ℝ) w, A (c • w) = c • A w := fun c w => by
    funext r
    simp only [A, Pi.smul_apply]
    split <;> simp
  let S : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] (Y.Tet → Fin 3 → ℝ) :=
    { toFun := fun w t => Sum.elim (fun r => if r.1 = D.p then dropAngles D.q D.p (A w)
        else dropAngles D.p D.q (A w)) (fun o => w (D.u (.inr o))) (D.v.symm t)
      map_add' := fun w w' => by
        funext t
        obtain ⟨r | o, rfl⟩ := D.v.surjective t <;>
          simp only [Pi.add_apply, Equiv.symm_apply_apply]
        · simp only [Sum.elim_inl, hAadd, dropAngles_add]
          split <;> rfl
        · rfl
      map_smul' := fun c w => by
        funext t
        obtain ⟨r | o, rfl⟩ := D.v.surjective t <;>
          simp only [Pi.smul_apply, Equiv.symm_apply_apply]
        · simp only [Sum.elim_inl, hAsmul, dropAngles_smul]
          split <;> rfl
        · rfl }
  have hS : ∀ w t, S w t = Sum.elim (fun r => if r.1 = D.p then dropAngles D.q D.p (A w)
        else dropAngles D.p D.q (A w)) (fun o => w (D.u (.inr o))) (D.v.symm t) := fun _ _ => rfl
  refine ⟨S, fun w m hw hpq => ?_⟩
  have hsum : ∀ r, (r ≠ D.p ∧ r ≠ D.q) → ∑ j, A w r j = m := fun r hr => by
    rw [← hA w ⟨r, hr⟩, hw]
  have hpq' : fiveAngle D.a D.p D.q (A w D.a) + fiveAngle D.a' D.p D.q (A w D.a') +
      fiveAngle D.a'' D.p D.q (A w D.a'') = 2 * m := by
    rw [← hpq, ← D.sum_three fun r => fiveAngle r D.p D.q (A w r)]
    exact Finset.sum_congr rfl fun r _ => by rw [hA w r]
  have key : ∀ r s t, [r, s, t, D.p, D.q].Nodup → [r, s, t, D.q, D.p].Nodup ∧
      (∑ j, A w r j = m ∧ ∑ j, A w s j = m ∧ ∑ j, A w t j = m) ∧
      fiveAngle r D.p D.q (A w r) + fiveAngle s D.p D.q (A w s) +
        fiveAngle t D.p D.q (A w t) = 2 * m := fun r s t h => by
    have h1 := sum_univ_of_nodup D.nodup fun r => fiveAngle r D.p D.q (A w r)
    have h2 := sum_univ_of_nodup h fun r => fiveAngle r D.p D.q (A w r)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢
    exact ⟨by tauto, ⟨hsum r (by tauto), hsum s (by tauto), hsum t (by tauto)⟩, by linarith⟩
  obtain ⟨n2, ⟨s1, s2, s3⟩, -⟩ := key _ _ _ D.nodup
  have hpq2 := hpq'
  simp only [fiveAngle_comm _ D.p D.q] at hpq2
  have hpos : ∀ {p q : Fin 5}, p ≠ q → (∀ r, r ≠ p → r ≠ q → r ≠ D.p ∧ r ≠ D.q) →
      (∀ t j, 0 < w t j) → ∀ j, 0 < dropAngles p q (A w) j := fun {p q} hne hr h j => by
    obtain ⟨s, hsq, hsp, e⟩ := exists_edgeAngles_eq hne.symm (fun s =>
      ∑ r, if r = p ∨ r = q ∨ r = s then 0 else fiveAngle r p s (A w r)) j
    rw [dropAngles, e]
    have hterm : ∀ r, ¬(r = p ∨ r = q ∨ r = s) → 0 < fiveAngle r p s (A w r) := fun r hrs => by
      rw [← hA w ⟨r, hr r (by tauto) (by tauto)⟩]
      exact fiveAngle_pos (by tauto) (by tauto) hsp.symm (h _)
    obtain ⟨r, hrs⟩ : ∃ r, ¬(r = p ∨ r = q ∨ r = s) := by
      clear * -
      revert p q s
      decide +kernel
    exact Finset.sum_pos' (fun r _ => by split; exacts [le_rfl, (hterm r ‹_›).le])
      ⟨r, Finset.mem_univ _, by rw [if_neg hrs]; exact hterm r hrs⟩
  refine ⟨fun t => ?_, fun h t j => ?_, ?_⟩
  · rw [hS]
    rcases D.v.symm t with r | o
    · rw [Sum.elim_inl]
      split
      exacts [(dropAngles_edge n2 s1 s2 s3 hpq2).1, (dropAngles_edge D.nodup s1 s2 s3 hpq').1]
    · exact hw _
  · rw [hS]
    rcases D.v.symm t with r | o
    · rw [Sum.elim_inl]
      split
      exacts [hpos D.pq_lt.ne' (fun _ h1 h2 => ⟨h2, h1⟩) h j,
        hpos D.pq_lt.ne (fun _ h1 h2 => ⟨h1, h2⟩) h j]
    · exact h _ _
  · refine D.areRelated_of_edges (A := A w) (x := dropAngles D.p D.q (A w))
      (y := dropAngles D.q D.p (A w)) (hA w) (by simp [hS, D.pq_lt.ne']) (by simp [hS])
      (fun o => by simp [hS]) hpq' fun r s t h => ?_
    obtain ⟨h', ⟨h1, h2, h3⟩, h4⟩ := key r s t h
    exact ⟨(fiveAngle_dropAngles h).symm, (fiveAngle_dropAngles h').symm,
      (dropAngles_edge h h1 h2 h3 h4).2⟩

end ThreeTwoData

end QuantumTeichmuller
