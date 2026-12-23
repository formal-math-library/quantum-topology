import Canon.Other.Proofs.Lemmas.Manifold.PatternDisc.Curves

/-!
# The triangles filling a curve

The combinatorics of the triangles filling a curve, and the linear forms in barycentric
coordinates whose zero planes carry them.
-/

namespace Canon.TetraComplex.Pattern

variable {V : Type*} [LinearOrder V] {s : Finset V} {C : Finset (Finset V × ℤ)}
  {T : Finset (Finset (Finset V × ℤ))}

omit [LinearOrder V] in
/-- Four entries without repetition are pairwise different. -/
theorem four_ne {a b c d : V} (h : [a, b, c, d].Nodup) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1.1, h.2.1.2, h.2.2.1⟩

omit [LinearOrder V] in
/-- Points on different edges are different. -/
theorem ne_of_mem_fst {x y : Finset V × ℤ} {v : V} (hx : v ∈ x.1) (hy : v ∉ y.1) : x ≠ y :=
  fun e => hy (e ▸ hx)

/-- The four points of a curve cutting off two vertices, and which of their edges meet. -/
theorem quad_points {a b c d : V} {p q r u : Finset V × ℤ} (hnd : [a, b, c, d].Nodup)
    (hp : p.1 = {a, c}) (hq : q.1 = {a, d}) (hr : r.1 = {b, c}) (hu : u.1 = {b, d}) :
    (p ≠ q ∧ p ≠ r ∧ p ≠ u ∧ q ≠ r ∧ q ≠ u ∧ r ≠ u) ∧ Disjoint p.1 u.1 ∧ Disjoint q.1 r.1 ∧
      ¬ Disjoint p.1 q.1 ∧ ¬ Disjoint p.1 r.1 ∧ ¬ Disjoint q.1 u.1 ∧ ¬ Disjoint r.1 u.1 := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := four_ne hnd
  refine ⟨⟨ne_of_mem_fst (v := c) ?_ ?_, ne_of_mem_fst (v := a) ?_ ?_,
    ne_of_mem_fst (v := a) ?_ ?_, ne_of_mem_fst (v := a) ?_ ?_, ne_of_mem_fst (v := a) ?_ ?_,
    ne_of_mem_fst (v := c) ?_ ?_⟩, ?_, ?_, Finset.not_disjoint_iff.2 ⟨a, ?_, ?_⟩,
    Finset.not_disjoint_iff.2 ⟨c, ?_, ?_⟩, Finset.not_disjoint_iff.2 ⟨d, ?_, ?_⟩,
    Finset.not_disjoint_iff.2 ⟨b, ?_, ?_⟩⟩ <;>
    simp [hp, hq, hr, hu, hab, hac, had, hbc, hbd, hcd, hac.symm, hbc.symm, hbd.symm, hcd.symm,
      hab.symm, had.symm]

/-- The triangles of a filling have three vertices on the curve, whose edges cover the
tetrahedron, and cover the curve. -/
theorem IsTriangulation.basic (h : IsTriangulation s C T) :
    (∀ t ∈ T, t ⊆ C ∧ t.card = 3 ∧ ∀ v ∈ s, ∃ y ∈ t, v ∈ y.1) ∧
      (∀ y ∈ C, ∃ t ∈ T, y ∈ t) ∧ T.card ≤ 2 := by
  cases h with
  | @triangle a b c d x y z hnd hs hx hy hz hC hU =>
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := four_ne hnd
    have hxy : x ≠ y := ne_of_mem_fst (v := b) (by simp [hx]) (by simp [hy, hab.symm, hbc])
    have hxz : x ≠ z := ne_of_mem_fst (v := b) (by simp [hx]) (by simp [hz, hab.symm, hbd])
    have hyz : y ≠ z := ne_of_mem_fst (v := c) (by simp [hy]) (by simp [hz, hac.symm, hcd])
    refine ⟨fun t ht => ?_, fun w hw => ⟨C, by simp, hw⟩, by simp⟩
    rw [Finset.mem_singleton.1 ht]
    refine ⟨subset_rfl, hC ▸ Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩, fun v hv => ?_⟩
    simp only [hs, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    exacts [⟨x, by simp [hC], by simp [hx]⟩, ⟨x, by simp [hC], by simp [hx]⟩,
      ⟨y, by simp [hC], by simp [hy]⟩, ⟨z, by simp [hC], by simp [hz]⟩]
  | @quadrilateral a b c d p q r u hnd hs hp hq hr hu hC hU hbend =>
    obtain ⟨⟨hpq, hpr, hpu, hqr, hqu, hru⟩, -⟩ := quad_points hnd hp hq hr hu
    refine ⟨fun t ht => ?_, fun w hw => ?_, Finset.card_le_two⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · refine ⟨by simp [hC, Finset.insert_subset_iff],
          Finset.card_eq_three.2 ⟨p, q, u, hpq, hpu, hqu, rfl⟩, fun v hv => ?_⟩
        simp only [hs, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        exacts [⟨p, by simp, by simp [hp]⟩, ⟨u, by simp, by simp [hu]⟩,
          ⟨p, by simp, by simp [hp]⟩, ⟨q, by simp, by simp [hq]⟩]
      · refine ⟨by simp [hC, Finset.insert_subset_iff],
          Finset.card_eq_three.2 ⟨p, r, u, hpr, hpu, hru, rfl⟩, fun v hv => ?_⟩
        simp only [hs, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        exacts [⟨p, by simp, by simp [hp]⟩, ⟨r, by simp, by simp [hr]⟩,
          ⟨p, by simp, by simp [hp]⟩, ⟨u, by simp, by simp [hu]⟩]
    · simp only [hC, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      exacts [⟨{w, q, u}, by simp, by simp⟩, ⟨{p, w, u}, by simp, by simp⟩,
        ⟨{p, w, u}, by simp, by simp⟩, ⟨{p, q, w}, by simp, by simp⟩]

/-- The sides of the triangles: a pair of points whose edges meet is in exactly one triangle, a
pair with disjoint edges in none or two; two triangles share a side, and in a triangle two points
with disjoint edges are joined through the third. -/
theorem IsTriangulation.pairs (h : IsTriangulation s C T) :
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ Disjoint x.1 y.1 → {t ∈ T | x ∈ t ∧ y ∈ t}.card = 1) ∧
      (∀ x ∈ C, ∀ y ∈ C, Disjoint x.1 y.1 →
        (({t ∈ T | x ∈ t ∧ y ∈ t}.card : ℕ) : ZMod 2) = 0) ∧
      (∀ t ∈ T, ∀ t' ∈ T, 2 ≤ (t ∩ t').card) ∧
      ∀ t ∈ T, ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ¬ Disjoint x.1 y.1 ∨
        ∃ z ∈ t, z ≠ x ∧ z ≠ y ∧ ¬ Disjoint x.1 z.1 ∧ ¬ Disjoint z.1 y.1 := by
  have hb := h.basic
  cases h with
  | @triangle a b c d x y z hnd hs hx hy hz hC hU =>
    have hmeet : ∀ v ∈ C, a ∈ v.1 := by simp [hC, hx, hy, hz]
    refine ⟨fun v hv w hw _ _ => by simp [Finset.filter_singleton, hv, hw],
      fun v hv w hw hd => absurd (hmeet w hw) (Finset.disjoint_left.1 hd (hmeet v hv)),
      fun t ht t' ht' => ?_, fun t ht v hv w hw _ => Or.inl ?_⟩
    · rw [Finset.mem_singleton.1 ht, Finset.mem_singleton.1 ht', Finset.inter_self,
        (hb.1 C (by simp)).2.1]
      norm_num
    · exact Finset.not_disjoint_iff.2 ⟨a, hmeet v ((hb.1 t ht).1 hv), hmeet w ((hb.1 t ht).1 hw)⟩
  | @quadrilateral a b c d p q r u hnd hs hp hq hr hu hC hU hbend =>
    obtain ⟨⟨hpq, hpr, hpu, hqr, hqu, hru⟩, dpu, dqr, dpq, dpr, dqu, dru⟩ :=
      quad_points hnd hp hq hr hu
    have hne : ({p, q, u} : Finset (Finset V × ℤ)) ≠ {p, r, u} := fun e => by
      simpa [hqr, hpq.symm, hqu] using (show q ∈ ({p, r, u} : Finset _) by rw [← e]; simp)
    have self : ∀ {v : Finset V × ℤ}, v ∈ C → ¬ Disjoint v.1 v.1 := fun {v} hv => by
      simp only [hC, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;>
        exact fun h => by simp [hp, hq, hr, hu] at h
    refine ⟨fun x hx y hy hxy hd => ?_, fun x hx y hy hd => ?_, fun t ht t' ht' => ?_,
      fun t ht x hx y hy hxy => ?_⟩
    · simp only [hC, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hxy
        | exact absurd dpu hd
        | exact absurd dpu.symm hd
        | exact absurd dqr hd
        | exact absurd dqr.symm hd
        | simp [Finset.filter_insert, Finset.filter_singleton, hpq, hpr, hpu, hqr, hqu, hru,
            hpq.symm, hpr.symm, hpu.symm, hqr.symm, hqu.symm, hru.symm]
    · have hx' := hx
      simp only [hC, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd hd (self hx')
        | exact absurd hd dpq
        | exact absurd hd.symm dpq
        | exact absurd hd dpr
        | exact absurd hd.symm dpr
        | exact absurd hd dqu
        | exact absurd hd.symm dqu
        | exact absurd hd dru
        | exact absurd hd.symm dru
        | (rw [Finset.filter_true_of_mem, Finset.card_pair hne]
           · decide
           · simp; done)
        | (rw [Finset.filter_false_of_mem]
           · rfl
           · simp [hqu, hru, hqr, hpq.symm, hpr.symm, hqr.symm])
    · refine le_trans ?_ (Finset.card_le_card
        (show ({p, u} : Finset (Finset V × ℤ)) ⊆ t ∩ t' from ?_))
      · rw [Finset.card_pair hpu]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ht ht'
        rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;>
          simp [Finset.insert_subset_iff]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy <;>
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hxy
        | exact Or.inl dpq
        | exact Or.inl fun h => dpq h.symm
        | exact Or.inl dpr
        | exact Or.inl fun h => dpr h.symm
        | exact Or.inl dqu
        | exact Or.inl fun h => dqu h.symm
        | exact Or.inl dru
        | exact Or.inl fun h => dru h.symm
        | (refine Or.inr ⟨q, ?_, hpq.symm, hqu, dpq, dqu⟩; simp; done)
        | (refine Or.inr ⟨q, ?_, hqu, hpq.symm, fun h => dqu h.symm, fun h => dpq h.symm⟩
           simp; done)
        | (refine Or.inr ⟨r, ?_, hpr.symm, hru, dpr, dru⟩; simp)
        | (refine Or.inr ⟨r, ?_, hru, hpr.symm, fun h => dru h.symm, fun h => dpr h.symm⟩
           simp)

/-- The planes of the triangles: each triangle lies in the zero set of a linear form that is
negative on the part cut off, or on either part for one triangle, and nonpositive on the curve. -/
theorem IsTriangulation.exists_form (h : IsTriangulation s C T) {t : Finset (Finset V × ℤ)}
    (ht : t ∈ T) {W : Finset V}
    (hW : W = curvePart s C ∨ W = s \ curvePart s C ∧ T.card = 1) :
    ∃ γ : V → ℝ, (∀ v ∈ W, γ v < 0) ∧ (∀ y ∈ C, ∑ v ∈ s, γ v * place y v ≤ 0) ∧
      ∀ y ∈ t, ∑ v ∈ s, γ v * place y v = 0 := by
  have hb := h.basic.1 t ht
  cases h with
  | @triangle a b c d x y z hnd hs hx hy hz hC hU =>
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := four_ne hnd
    have hxp : 0 < place x a ∧ 0 < place x b := ⟨place_pos (by simp [hx]), place_pos (by simp [hx])⟩
    have hyp : 0 < place y a ∧ 0 < place y c := ⟨place_pos (by simp [hy]), place_pos (by simp [hy])⟩
    have hzp : 0 < place z a ∧ 0 < place z d := ⟨place_pos (by simp [hz]), place_pos (by simp [hz])⟩
    let γ : V → ℝ := fun v => if v = b then place x a / place x b else
      if v = c then place y a / place y c else if v = d then place z a / place z d else -1
    have ga : γ a = -1 := by simp [γ, hab, hac, had]
    have gb : γ b = place x a / place x b := by simp [γ]
    have gc : γ c = place y a / place y c := by simp [γ, hbc.symm]
    have gd : γ d = place z a / place z d := by simp [γ, hbd.symm, hcd.symm]
    have hzero : ∀ w ∈ C, ∑ v ∈ s, γ v * place w v = 0 := fun w hw => by
      simp only [hC, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · rw [sum_mul_place hab hx (by simp [hx, hs, Finset.insert_subset_iff]), ga, gb]
        field_simp [hxp.2.ne']
        ring
      · rw [sum_mul_place hac hy (by simp [hy, hs, Finset.insert_subset_iff]), ga, gc]
        field_simp [hyp.2.ne']
        ring
      · rw [sum_mul_place had hz (by simp [hz, hs, Finset.insert_subset_iff]), ga, gd]
        field_simp [hzp.2.ne']
        ring
    rcases hW with rfl | ⟨rfl, -⟩
    · exact ⟨γ, by simp [hU, ga], fun w hw => (hzero w hw).le, fun w hw => hzero w (hb.1 hw)⟩
    · refine ⟨fun v => -γ v, fun v hv => ?_, fun w hw => ?_, fun w hw => ?_⟩
      · rw [hU] at hv
        simp only [hs, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hv
        show -γ v < 0
        rcases hv with ⟨rfl | rfl | rfl | rfl, hva⟩
        · exact absurd rfl hva
        · rw [gb, neg_lt_zero]; exact div_pos hxp.1 hxp.2
        · rw [gc, neg_lt_zero]; exact div_pos hyp.1 hyp.2
        · rw [gd, neg_lt_zero]; exact div_pos hzp.1 hzp.2
      · simp [Finset.sum_neg_distrib, hzero w hw]
      · simp [Finset.sum_neg_distrib, hzero w (hb.1 hw)]
  | @quadrilateral a b c d p q r u hnd hs hp hq hr hu hC hU hbend =>
    obtain rfl : W = {a, b} := by
      rcases hW with rfl | ⟨-, h1⟩
      · exact hU
      · obtain ⟨⟨hpq, -, -, hqr, hqu, -⟩, -⟩ := quad_points hnd hp hq hr hu
        have hne : ({p, q, u} : Finset (Finset V × ℤ)) ≠ {p, r, u} := fun e => by
          simpa [hqr, hpq.symm, hqu] using (show q ∈ ({p, r, u} : Finset _) by rw [← e]; simp)
        simp [Finset.card_pair hne] at h1
    -- one triangle; the other is the same one after renaming the vertices
    suffices key : ∀ {a b c d : V} {p q r u : Finset V × ℤ}, [a, b, c, d].Nodup →
        s = {a, b, c, d} → p.1 = {a, c} → q.1 = {a, d} → r.1 = {b, c} → u.1 = {b, d} →
        C = {p, q, r, u} → place p a * place r c * (place q d * place u b) ≤
          place q a * place u d * (place p c * place r b) →
        ∃ γ : V → ℝ, (∀ v ∈ ({a, b} : Finset V), γ v < 0) ∧
          (∀ y ∈ C, ∑ v ∈ s, γ v * place y v ≤ 0) ∧
          ∀ y ∈ ({p, q, u} : Finset _), ∑ v ∈ s, γ v * place y v = 0 by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact key hnd hs hp hq hr hu hC hbend
      · obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := four_ne hnd
        obtain ⟨γ, h1, h2, h3⟩ := key (a := b) (b := a) (c := d) (d := c) (p := u) (q := r)
          (r := q) (u := p) (by simp [hab.symm, hac, had, hbc, hbd, hcd.symm])
          (by rw [hs]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hu hr hq
          hp (by rw [hC]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
          (by linarith)
        refine ⟨γ, fun v hv => h1 v (by simpa [or_comm] using hv), h2, fun y hy => h3 y ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        tauto
    clear hnd hs hp hq hr hu hC hU hbend ht hb hW
    clear a b c d p q r u t
    intro a b c d p q r u hnd hs hp hq hr hu hC hbend
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := four_ne hnd
    have hpp : 0 < place p a ∧ 0 < place p c := ⟨place_pos (by simp [hp]), place_pos (by simp [hp])⟩
    have hqp : 0 < place q a ∧ 0 < place q d := ⟨place_pos (by simp [hq]), place_pos (by simp [hq])⟩
    have hrp : 0 < place r b ∧ 0 < place r c := ⟨place_pos (by simp [hr]), place_pos (by simp [hr])⟩
    have hup : 0 < place u b ∧ 0 < place u d := ⟨place_pos (by simp [hu]), place_pos (by simp [hu])⟩
    let γ : V → ℝ := fun v => if v = c then place p a / place p c else
      if v = d then place q a / place q d else
      if v = b then -(place q a * place u d / (place q d * place u b)) else -1
    have ga : γ a = -1 := by simp [γ, hab, hac, had]
    have gb : γ b = -(place q a * place u d / (place q d * place u b)) := by simp [γ, hbc, hbd]
    have gc : γ c = place p a / place p c := by simp [γ]
    have gd : γ d = place q a / place q d := by simp [γ, hcd.symm]
    have zp : ∑ v ∈ s, γ v * place p v = 0 := by
      rw [sum_mul_place hac hp (by simp [hp, hs, Finset.insert_subset_iff]), ga, gc]
      field_simp [hpp.2.ne']
      ring
    have zq : ∑ v ∈ s, γ v * place q v = 0 := by
      rw [sum_mul_place had hq (by simp [hq, hs, Finset.insert_subset_iff]), ga, gd]
      field_simp [hqp.2.ne']
      ring
    have zu : ∑ v ∈ s, γ v * place u v = 0 := by
      rw [sum_mul_place hbd hu (by simp [hu, hs, Finset.insert_subset_iff]), gb, gd]
      field_simp [hqp.2.ne', hup.1.ne']
      ring
    refine ⟨γ, fun v hv => ?_, fun y hy => ?_, fun y hy => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · simp [ga]
      · rw [gb, neg_lt_zero]
        exact div_pos (mul_pos hqp.1 hup.2) (mul_pos hqp.2 hup.1)
    · simp only [hC, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact zp.le
      · exact zq.le
      · rw [sum_mul_place hbc hr (by simp [hr, hs, Finset.insert_subset_iff]), gb, gc,
          neg_mul, neg_add_nonpos_iff, div_mul_eq_mul_div, div_mul_eq_mul_div,
          div_le_div_iff₀ hpp.2 (mul_pos hqp.2 hup.1)]
        linarith
      · exact zu.le
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption

/-- Inside one filling a point has one weight. -/
theorem IsTriangulation.weight_eq (h : IsTriangulation s C T) {t t' : Finset (Finset V × ℤ)}
    (ht : t ∈ T) (ht' : t' ∈ T) {w w' : Finset V × ℤ → ℝ} (hw : PLDisc.IsWeight t w)
    (hw' : PLDisc.IsWeight t' w') (e : ∑ y ∈ t, w y • place y = ∑ y ∈ t', w' y • place y) :
    w = w' := by
  have hb := h.basic
  suffices key : ∀ y ∈ C, w y = w' y by
    funext y
    by_cases hy : y ∈ C
    · exact key y hy
    · rw [hw.eq_zero y fun h => hy ((hb.1 t ht).1 h),
        hw'.eq_zero y fun h => hy ((hb.1 t' ht').1 h)]
  rw [← (hw.mono (hb.1 t ht).1).2, ← (hw'.mono (hb.1 t' ht').1).2] at e
  have ev : ∀ v, ∑ y ∈ C, w y * place y v = ∑ y ∈ C, w' y * place y v := fun v => by
    simpa [Finset.sum_apply] using congrFun e v
  cases h with
  | @triangle a b c d x y z hnd hs hx hy hz hC hU =>
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := four_ne hnd
    have only : ∀ {v : V} {y₀ : Finset V × ℤ}, y₀ ∈ C → v ∈ y₀.1 →
        (∀ y' ∈ C, y' ≠ y₀ → v ∉ y'.1) → w y₀ = w' y₀ := fun {v y₀} h0 hv hoff => by
      have := ev v
      rw [Finset.sum_eq_single_of_mem y₀ h0 fun y' hy' hne => by
          rw [place_of_notMem (hoff y' hy' hne), mul_zero],
        Finset.sum_eq_single_of_mem y₀ h0 fun y' hy' hne => by
          rw [place_of_notMem (hoff y' hy' hne), mul_zero]] at this
      exact mul_right_cancel₀ (place_pos hv).ne' this
    intro y' hy'
    simp only [hC, Finset.mem_insert, Finset.mem_singleton] at hy'
    rcases hy' with rfl | rfl | rfl
    · refine only (v := b) (by simp [hC]) (by simp [hx]) fun y' hy' hne => ?_
      simp only [hC, Finset.mem_insert, Finset.mem_singleton] at hy'
      rcases hy' with rfl | rfl | rfl <;> simp_all [hab.symm]
    · refine only (v := c) (by simp [hC]) (by simp [hy]) fun y' hy' hne => ?_
      simp only [hC, Finset.mem_insert, Finset.mem_singleton] at hy'
      rcases hy' with rfl | rfl | rfl <;> simp_all [hac.symm, hbc.symm]
    · refine only (v := d) (by simp [hC]) (by simp [hz]) fun y' hy' hne => ?_
      simp only [hC, Finset.mem_insert, Finset.mem_singleton] at hy'
      rcases hy' with rfl | rfl | rfl <;> simp_all [had.symm, hbd.symm, hcd.symm]
  | @quadrilateral a b c d p q r u hnd hs hp hq hr hu hC hU hbend =>
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := four_ne hnd
    obtain ⟨⟨hpq, hpr, hpu, hqr, hqu, hru⟩, -⟩ := quad_points hnd hp hq hr hu
    have sum4 : ∀ g : Finset V × ℤ → ℝ, ∑ y ∈ C, g y = g p + g q + g r + g u := fun g => by
      rw [hC, Finset.sum_insert (by simp [hpq, hpr, hpu]), Finset.sum_insert (by simp [hqr, hqu]),
        Finset.sum_pair hru]
      ring
    have ea := ev a
    have eb := ev b
    have ec := ev c
    have ed := ev d
    simp [sum4, place_of_notMem, hp, hq, hr, hu, hab, hab.symm, hac, hac.symm, had, had.symm, hbc,
      hbc.symm, hbd, hbd.symm, hcd, hcd.symm] at ea eb ec ed
    -- each triangle misses one of the points `q` and `r`
    have miss : ∀ {t : Finset (Finset V × ℤ)} {w : Finset V × ℤ → ℝ},
        t ∈ ({{p, q, u}, {p, r, u}} : Finset _) → PLDisc.IsWeight t w → w q = 0 ∨ w r = 0 :=
      fun {t w} ht hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Or.inr (hw.eq_zero r (by simp [hpr.symm, hqr.symm, hru]))
      · exact Or.inl (hw.eq_zero q (by simp [hpq.symm, hqr, hqu]))
    have hpp : 0 < place p a ∧ 0 < place p c := ⟨place_pos (by simp [hp]), place_pos (by simp [hp])⟩
    have hqp : 0 < place q a := place_pos (by simp [hq])
    have hrp : 0 < place r c := place_pos (by simp [hr])
    have hub : 0 < place u b := place_pos (by simp [hu])
    have e1 : w p = w' p := by
      rcases miss ht hw with h1 | h1 <;> rcases miss ht' hw' with h2 | h2 <;>
        simp only [h1, h2, zero_mul] at ea ec
      · exact mul_right_cancel₀ hpp.1.ne' (by linarith only [ea])
      · have := mul_nonneg (hw'.nonneg q) hqp.le
        have := mul_nonneg (hw.nonneg r) hrp.le
        exact le_antisymm (le_of_mul_le_mul_right (by linarith) hpp.2)
          (le_of_mul_le_mul_right (by linarith) hpp.1)
      · have := mul_nonneg (hw.nonneg q) hqp.le
        have := mul_nonneg (hw'.nonneg r) hrp.le
        exact le_antisymm (le_of_mul_le_mul_right (by linarith) hpp.1)
          (le_of_mul_le_mul_right (by linarith) hpp.2)
      · exact mul_right_cancel₀ hpp.2.ne' (by linarith only [ec])
    rw [e1] at ea ec
    have e2 : w q = w' q := mul_right_cancel₀ hqp.ne' (by linarith)
    have e3 : w r = w' r := mul_right_cancel₀ hrp.ne' (by linarith)
    rw [e3] at eb
    have e4 : w u = w' u := mul_right_cancel₀ hub.ne' (by linarith)
    intro y hy
    simp only [hC, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> assumption

end Canon.TetraComplex.Pattern
