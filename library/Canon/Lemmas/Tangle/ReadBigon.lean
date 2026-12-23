/-
Reading the second Reidemeister move off a local change of parametrised tangles.
-/
import Canon.Lemmas.Tangle.BigonCircles
import Canon.Lemmas.Tangle.BigonCross

/-!
# The codes of a tangle and of the tangle with one strand pushed over another

Let the tangle `T'` be the tangle `T` with the strand of one window pushed over the strand of
another (`TangleB.IsBigonChange`).  This file reads the move off the codes: a code of `T'` has
two crossings joined by two arcs that bound a face with two sides, the same strand being in front
at both, and a code of `T` is this code with the two crossings erased
(`TangleB.IsBigonChange.addsOrientedBigon`).
-/

open Set

namespace TangleB

namespace IsBigonChange

variable {k l a b : ℕ} {T T' : TangleB k l} {x : Fin 2 → Fin k ⊕ Fin l} {lo hi σ τ : Fin 2 → ℝ}
  {D' : RawPD a b} {o' : D'.Orientation} {comp' : D'.Dart → Fin k ⊕ Fin l} {par' : D'.Dart → ℝ}

/-- **The arc that comes back to its window.**  Let the second tangle pass over crossings, on the
window `j`, exactly at the parameters `u < v`.  The arc of the code that leaves the crossing at
`v` along the window ends where the tangle comes to the crossing at `u` exactly when the
component of the window is closed, has no crossing in the first tangle and does not carry the
other window. -/
theorem edge_self_iff (h : IsBigonChange T T' x lo hi σ τ) (hm' : D'.IsMarking o' T' comp' par')
    (j : Fin 2) {u v : ℝ} (huv : u < v) (hu : u ∈ Ioo (lo j) (hi j)) (hv : v ∈ Ioo (lo j) (hi j))
    (huniq : ∀ t ∈ Icc (lo j) (hi j), proj (T'.curve (x j) t) ∈ T'.crossings → t = u ∨ t = v)
    {d e : D'.Crossing × ZMod 4}
    (he : RawPD.markPoint T' comp' par' (Sum.inl e) = T'.curve (x j) u)
    (hoe : o'.out (Sum.inl e) = false)
    (hd : RawPD.markPoint T' comp' par' (Sum.inl d) = T'.curve (x j) v)
    (hod : o'.out (Sum.inl d) = true) :
    D'.edge (Sum.inl d) = Sum.inl e ↔
      (∃ c, x j = Sum.inr c ∧ ∀ t, proj (T.circle c t) ∉ T.crossings) ∧ x 0 ≠ x 1 := by
  have huI : u ∈ Icc (lo j) (hi j) := Ioo_subset_Icc_self hu
  have hvI : v ∈ Icc (lo j) (hi j) := Ioo_subset_Icc_self hv
  have hfu : u ∈ familyDomain (x j) := h.base.Icc_subset_familyDomain j huI
  have hfv : v ∈ familyDomain (x j) := h.base.Icc_subset_familyDomain j hvI
  obtain ⟨hcd, hsd⟩ := hm'.comp_eq_of_markPoint_eq hfv hd
  have hcur : ∀ θ, T'.curve (comp' (Sum.inl d)) (par' (Sum.inl d) + θ) = T'.curve (x j) (v + θ) :=
    fun θ => by
      rw [hcd]
      exact T'.curve_eq_of_sameParam (hsd.add_right θ)
  constructor
  · intro hedge
    obtain ⟨δ, hδ, -, hpt, harc, hfree⟩ := hm'.exists_edge hod
    rw [hedge, he, hcur] at hpt
    -- the component of the window is closed
    have hclosed : ∃ c, x j = Sum.inr c := by
      rcases hxj : x j with i | c
      · exfalso
        have h4 := harc i (hcd.trans hxj)
        have h3 : par' (Sum.inl d) = v := by
          rw [hxj] at hsd
          exact hsd
        rw [h3] at h4
        have hmem := h.base.mem j
        rw [hxj] at hmem
        have hmem' : 0 < lo j ∧ hi j < 1 := hmem
        have h5 : SameParam (x j) u (v + δ) :=
          (T'.curve_eq_imp hfu (by rw [hxj]; exact ⟨by linarith [hmem'.1, hv.1], h4⟩) hpt).2
        rw [hxj] at h5
        have h6 : u = v + δ := h5
        linarith
      · exact ⟨c, rfl⟩
    obtain ⟨c, hc⟩ := hclosed
    have hfd : ∀ t, t ∈ familyDomain (x j) := fun t => by
      rw [hc]
      exact mem_univ t
    obtain ⟨z, hz⟩ : ∃ z : ℤ, u - (v + δ) = z := by
      have := (T'.curve_eq_imp hfu (hfd _) hpt).2
      rw [hc] at this
      exact this
    have hz1 : (z : ℝ) ≤ -1 := by
      have h1 : (z : ℝ) < 0 := by rw [← hz]; linarith
      have h2 : z < 0 := by exact_mod_cast h1
      have h3 : z ≤ -1 := by omega
      exact_mod_cast h3
    have hδ' : u + 1 - v ≤ δ := by linarith
    -- no parameter off the closed window lies over a crossing of the second tangle
    have key : ∀ w, proj (T'.curve (x j) w) ∈ T'.crossings →
        (∀ s ∈ Icc (lo j) (hi j), ¬ SameParam (x j) s w) → False := by
      intro w hw hoff
      have hfl1 := Int.floor_le (w - v)
      have hfl2 := Int.lt_floor_add_one (w - v)
      have hsame : ∀ m : ℤ, SameParam (x j) (w - ⌊w - v⌋ + m) w := fun m => by
        rw [hc]
        exact ⟨m - ⌊w - v⌋, by push_cast; ring⟩
      rcases eq_or_lt_of_le (show v ≤ w - ⌊w - v⌋ by linarith) with h6 | h6
      · have := hsame 0
        rw [Int.cast_zero, add_zero, ← h6] at this
        exact hoff v hvI this
      · rcases lt_or_ge (w - ⌊w - v⌋) (u + 1) with h7 | h7
        · refine hfree (w - ⌊w - v⌋ - v) ⟨by linarith, by linarith⟩ ?_
          rw [hcur, show v + (w - ⌊w - v⌋ - v) = w - ⌊w - v⌋ + (0 : ℤ) by push_cast; ring,
            T'.curve_eq_of_sameParam (hsame 0)]
          exact hw
        · exact hoff (w - ⌊w - v⌋ + (-1 : ℤ))
            ⟨by push_cast; linarith [hu.1], by push_cast; linarith [hv.2]⟩ (hsame (-1))
    refine ⟨⟨c, hc, fun t hcr => ?_⟩, fun h01 => ?_⟩
    · have hcr' : proj (T.curve (x j) t) ∈ T.crossings := by
        rw [hc]
        exact hcr
      obtain ⟨h1, -, h3⟩ := h.of_mem_crossings (hfd t) hcr'
      exact key t h3 (h1 j rfl)
    · rcases fin_two_cases j with rfl | rfl
      · have hw : proj (T'.curve (x 0) (τ 0)) ∈ T'.crossings := by
          rw [h01]
          exact h.proj_tau_mem_crossings 0
        exact key (τ 0) hw fun s hs hst =>
          h.base.disjoint 0 1 (by decide) h01 s hs (τ 0) (Ioo_subset_Icc_self (h.mem₁ 0)) hst
      · have hw : proj (T'.curve (x 1) (σ 0)) ∈ T'.crossings := by
          rw [← h01]
          exact h.proj_sigma_mem_crossings 0
        exact key (σ 0) hw fun s hs hst =>
          h.base.disjoint 1 0 (by decide) h01.symm s hs (σ 0) (Ioo_subset_Icc_self (h.mem₀ 0)) hst
  · rintro ⟨⟨c, hc, hfreeT⟩, h01⟩
    have hlen : hi j - lo j < 1 := by
      have := h.base.mem j
      rw [hc] at this
      exact this
    have hfd : ∀ t, t ∈ familyDomain (x j) := fun t => by
      rw [hc]
      exact mem_univ t
    refine hm'.edge_eq_of hod hoe (δ := u + 1 - v) (by linarith [hu.1, hv.2]) ?_ ?_ ?_
    · rw [hcur, he]
      refine T'.curve_eq_of_sameParam ?_
      rw [hc]
      exact ⟨-1, by push_cast; ring⟩
    · intro i hi
      rw [hcd, hc] at hi
      exact absurd hi Sum.inr_ne_inl
    · intro θ hθ hcr
      rw [hcur] at hcr
      -- the parameters of the crossings of the window are not met
      have hno : ∀ s, s = u ∨ s = v → ¬ SameParam (x j) s (v + θ) := by
        intro s hs hst
        rw [hc] at hst
        obtain ⟨z, hz⟩ := hst
        have h1 : (-1 : ℝ) < z := by
          rw [← hz]
          rcases hs with rfl | rfl <;> linarith [hθ.2]
        have h2 : (z : ℝ) < 0 := by
          rw [← hz]
          rcases hs with rfl | rfl <;> linarith [hθ.1]
        have h3 : (-1 : ℤ) < z := by exact_mod_cast h1
        have h4 : z < 0 := by exact_mod_cast h2
        omega
      rcases h.of_mem_crossings' (hfd (v + θ)) hcr with ⟨h1, -⟩ | ⟨hy, i, hi⟩ | ⟨hy, i, hi⟩
      · rw [hc] at h1
        exact hfreeT (v + θ) h1
      · have hj : j = 0 := by
          rcases fin_two_cases j with rfl | rfl
          · rfl
          · exact absurd hy.symm h01
        subst hj
        exact hno (σ i) (huniq (σ i) (Ioo_subset_Icc_self (h.mem₀ i))
          (h.proj_sigma_mem_crossings i)) hi
      · have hj : j = 1 := by
          rcases fin_two_cases j with rfl | rfl
          · exact absurd hy h01
          · rfl
        subst hj
        exact hno (τ i) (huniq (τ i) (Ioo_subset_Icc_self (h.mem₁ i))
          (h.proj_tau_mem_crossings i)) hi

/-- **The closed strands at an oriented bigon.**  Let two crossings of an oriented code be joined
by two arcs that bound a face with two sides, and let the four arcs that leave the bigon start at
the ends `e₀`, `x₀` of one strand and `e₁`, `x₁` of the other, the strands running into the bigon
at `e₀`, `e₁` and out of it at `x₀`, `x₁`.  When the two crossings are erased, a strand closes up
if the arc leaving at its exit comes back to its entry, and the two strands together close up if
the arc leaving at each exit ends at the entry of the other strand. -/
theorem closedStrands_bigon {p q e₀ x₀ e₁ x₁ : D'.Crossing × ZMod 4} (hpq : p.1 ≠ q.1)
    (h1 : D'.edge (Sum.inl (D'.rot p)) = Sum.inl q) (h2 : D'.edge (Sum.inl (D'.rot q)) = Sum.inl p)
    (hoe₀ : o'.out (Sum.inl e₀) = false) (hox₀ : o'.out (Sum.inl x₀) = true)
    (hoe₁ : o'.out (Sum.inl e₁) = false) (hox₁ : o'.out (Sum.inl x₁) = true)
    (hopp₀ : (D'.opp p = e₀ ∧ D'.opp (D'.rot q) = x₀) ∨ (D'.opp p = x₀ ∧ D'.opp (D'.rot q) = e₀))
    (hopp₁ : (D'.opp (D'.rot p) = e₁ ∧ D'.opp q = x₁) ∨
      (D'.opp (D'.rot p) = x₁ ∧ D'.opp q = e₁)) :
    D'.closedStrands [p.1, q.1] =
      (if D'.edge (Sum.inl x₀) = Sum.inl e₀ then 1 else 0) +
        (if D'.edge (Sum.inl x₁) = Sum.inl e₁ then 1 else 0) +
        (if D'.edge (Sum.inl x₀) = Sum.inl e₁ ∧ D'.edge (Sum.inl x₁) = Sum.inl e₀
          then 1 else 0) := by
  have hsymm : ∀ u v : D'.Dart, D'.edge u = v ↔ D'.edge v = u := fun u v =>
    ⟨fun h => by rw [← h, D'.edge_edge], fun h => by rw [← h, D'.edge_edge]⟩
  have hout : ∀ u v : D'.Dart, o'.out u = o'.out v → D'.edge u ≠ v := fun u v huv he => by
    have := o'.out_edge u
    rw [he, huv] at this
    cases hv : o'.out v <;> simp [hv] at this
  have f1 := hsymm (Sum.inl x₀) (Sum.inl e₀)
  have f2 := hsymm (Sum.inl x₁) (Sum.inl e₁)
  have f3 := hsymm (Sum.inl x₀) (Sum.inl e₁)
  have f4 := hsymm (Sum.inl x₁) (Sum.inl e₀)
  have n1 := hout (Sum.inl x₁) (Sum.inl x₀) (hox₁.trans hox₀.symm)
  have n2 := hout (Sum.inl x₀) (Sum.inl x₁) (hox₀.trans hox₁.symm)
  have n3 := hout (Sum.inl e₁) (Sum.inl e₀) (hoe₁.trans hoe₀.symm)
  have n4 := hout (Sum.inl e₀) (Sum.inl e₁) (hoe₀.trans hoe₁.symm)
  rw [RawPD.closedStrands_pair_of_bigon hpq h1 h2]
  rcases hopp₀ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hopp₁ with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;>
    rw [ha, hb, hc, hd] <;> grind

/-- **Pushing a strand of the tangle over another adds a bigon to its code.**  If the tangle `T'`
is the tangle `T` with one strand pushed over another, then every oriented code of the diagram of
`T` is an oriented code of the diagram of `T'` with a bigon removed. -/
theorem addsOrientedBigon (h : IsBigonChange T T' x lo hi σ τ) {D D' : RawPD a b}
    {o : D.Orientation} {o' : D'.Orientation} (hD : D.Presents o T) (hD' : D'.Presents o' T') :
    RawPD.AddsOrientedBigon ⟨D, o⟩ ⟨D', o'⟩ := by
  classical
  obtain ⟨hT, comp, par, hm⟩ := hD
  obtain ⟨hT', comp', par', hm'⟩ := hD'
  obtain ⟨hA₀, hA₁⟩ :=
    h.base.agree_of_isMarking (fun y t ht hc => (h.of_mem_crossings ht hc).1) hm
  have hE : ∀ p,
      RawPD.markPoint T' comp' par' (Sum.inr p) = RawPD.markPoint T comp par (Sum.inr p) ∧
      o'.out (Sum.inr p) = o.out (Sum.inr p) := fun p =>
    ⟨hm.markPoint_inr_eq hm' h.base.endPoint_eq h.base.height_eq p,
      hm.out_inr_eq hm' h.base.endPoint_eq h.base.height_eq p⟩
  obtain ⟨p, q, e₀, x₀, e₁, x₁, f, g, hpq, hedge₁, hedge₂, hover₁, hover₂, ⟨ip, hip⟩, ⟨iq, hiq⟩,
    hfg, he₀, hoe₀, hx₀, hox₀, he₁, hoe₁, hx₁, hox₁, hopp₀, hopp₁⟩ := h.exists_bigon hm'
  -- the two crossings of the bigon are the crossings that are not crossings of the first tangle
  have hmem : ∀ c, c ∈ [p.1, q.1] ↔
      proj (RawPD.markPoint T' comp' par' (Sum.inl (c, 0))) ∉ T.crossings := by
    intro c
    constructor
    · intro hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · rw [hm'.proj_markPoint_eq_of_fst_eq (x := (p.1, 0)) (y := p) rfl, hip]
        exact h.proj_sigma_notMem_crossings ip
      · rw [hm'.proj_markPoint_eq_of_fst_eq (x := (q.1, 0)) (y := q) rfl, hiq]
        exact h.proj_sigma_notMem_crossings iq
    · intro hc
      have key : ∃ i, proj (RawPD.markPoint T' comp' par' (Sum.inl (c, 0))) =
          proj (T'.curve (x 0) (σ i)) := by
        rcases h.of_mem_crossings' (hm'.par_mem_familyDomain (Sum.inl (c, 0)))
          (hm'.proj_markPoint_mem_crossings (c, 0)) with ⟨h1, h2⟩ | ⟨hy, i, hi⟩ | ⟨hy, i, hi⟩
        · rw [← h2] at h1
          exact absurd h1 hc
        · exact ⟨i, congrArg proj ((congrArg (fun y => T'.curve y _) hy).trans
            (T'.curve_eq_of_sameParam (hy ▸ hi)).symm)⟩
        · exact ⟨i, (congrArg proj ((congrArg (fun y => T'.curve y _) hy).trans
            (T'.curve_eq_of_sameParam (hy ▸ hi)).symm)).trans (h.proj_eq i).symm⟩
      obtain ⟨i, hi⟩ := key
      have hne : ip ≠ iq := fun he =>
        hpq (hm'.fst_eq_of_proj_markPoint_eq (by rw [hip, hiq, he]))
      have hcases : i = ip ∨ i = iq := by omega
      rcases hcases with rfl | rfl
      · exact List.mem_cons.2 (Or.inl
          (hm'.fst_eq_of_proj_markPoint_eq (x := (c, 0)) (y := p) (by rw [hi, hip])))
      · exact List.mem_cons.2 (Or.inr (List.mem_singleton.2
          (hm'.fst_eq_of_proj_markPoint_eq (x := (c, 0)) (y := q) (by rw [hi, hiq]))))
  obtain ⟨φ, r, hinj, hrange, hedge, hover, hout, -⟩ :=
    hm.exists_erases hm' hT hT' hE hA₀ hA₁ (List.nodup_cons.2 ⟨by simpa using hpq, List.nodup_singleton q.1⟩) hmem
  -- the strands that close up
  have hloops : D.loops = D'.loops + D'.closedStrands [p.1, q.1] := by
    have hA := h.edge_self_iff hm' 0 h.lt (h.mem₀ 0) (h.mem₀ 1)
      (fun t ht hc => by
        obtain ⟨i, rfl⟩ := h.eq_sigma_of_mem_crossings ht hc
        rcases fin_two_cases i with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl) he₀ hoe₀ hx₀ hox₀
    have hB := h.edge_self_iff hm' 1 hfg (h.mem₁ f) (h.mem₁ g)
      (fun t ht hc => by
        obtain ⟨i, rfl⟩ := h.eq_tau_of_mem_crossings ht hc
        have hfg' : i = f ∨ i = g := by
          have hne : f ≠ g := fun he => hfg.ne (by rw [he])
          omega
        rcases hfg' with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl) he₁ hoe₁ hx₁ hox₁
    have hC := h.edge_cross_iff hm' hfg he₀ hoe₀ hx₀ hox₀ he₁ hoe₁ hx₁ hox₁
    rw [closedStrands_bigon hpq hedge₁ hedge₂ hoe₀ hox₀ hoe₁ hox₁ hopp₀ hopp₁,
      hm.2.2.2.2.2.2.2.2.2.2.2.2.2, hm'.2.2.2.2.2.2.2.2.2.2.2.2.2, h.card_free_circles]
    simp only [hA, hB, hC]
    by_cases c0 : ∃ c, x 0 = Sum.inr c ∧ ∀ t, proj (T.circle c t) ∉ T.crossings <;>
      by_cases h01 : x 0 = x 1 <;> simp [c0, h01, Nat.add_assoc]
  exact ⟨p, q, hpq, hedge₁, hedge₂, hover₁, hover₂, φ, r,
    ⟨hloops, hinj, hrange, hedge, hover⟩, hout⟩

end IsBigonChange

end TangleB
