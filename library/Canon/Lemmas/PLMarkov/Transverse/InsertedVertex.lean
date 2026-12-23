/-
The transverse Markov theorem for polygonal links: a vertex put in beside an edge.
-/
import Canon.Lemmas.PLMarkov.Slide
import Canon.Lemmas.PLMarkov.Transverse.EdgeFamilies

/-!
# A vertex beside an edge

An edge of a transverse link that lies in a plane through the axis is broken by a vertex beside
it.  This file collects what is needed for the links so obtained.

* `PolyLink.free_of_forall_embedded`, `PolyLink.eventually_free_beside`: the triangle over the
  edge meets the link only in the edge.
* `PolyLink.Embedded.insert_of_increments`: insertion in a free triangle keeps a link embedded.
* `PolyLink.ContFamily.eventually_shortEdges_insert`: and the edges short.
* `PolyLink.unshaded_of_dist_lt`: a short negative edge passing near the axis is unshaded.
* `PolyLink.frequently_clear`: a vertex can be moved a little to a clear point.
-/

open Set Filter Topology Knot

noncomputable section

namespace PolyLink

variable {n : ℕ} {X : Type*} [TopologicalSpace X]

/-- The midpoint of a segment is inside it. -/
theorem lineMap_half_mem_openSegment (A V : R3) :
    AffineMap.lineMap A V (1 / 2 : ℝ) ∈ openSegment ℝ A V := by
  rw [openSegment_eq_image_lineMap]
  exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩

/-- Every point of the triangle `A V M` lies on a broken line from `A` to `V` whose corner is on
the median through `M`. -/
theorem exists_mem_segment_median {A V M x : R3} (hx : x ∈ triangle A V M) :
    ∃ s ∈ Icc (0 : ℝ) 1,
      x ∈ segment ℝ A (AffineMap.lineMap (AffineMap.lineMap A V (1 / 2 : ℝ)) M s) ∨
        x ∈ segment ℝ (AffineMap.lineMap (AffineMap.lineMap A V (1 / 2 : ℝ)) M s) V := by
  obtain ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ := hx
  rcases le_total b a with hba | hab
  · rcases (show (0 : ℝ) ≤ 2 * b + c by linarith).eq_or_lt with h0 | h0
    · refine ⟨0, left_mem_Icc.2 zero_le_one, Or.inl ?_⟩
      obtain ⟨rfl, rfl, rfl⟩ : a = 1 ∧ b = 0 ∧ c = 0 := ⟨by linarith, by linarith, by linarith⟩
      simp only [one_smul, zero_smul, add_zero]
      exact left_mem_segment ℝ _ _
    · refine ⟨c / (2 * b + c), ⟨by positivity, (div_le_one h0).2 (by linarith)⟩, Or.inl ?_⟩
      rw [segment_eq_image_lineMap]
      refine ⟨2 * b + c, ⟨h0.le, by linarith⟩, ?_⟩
      simp only [AffineMap.lineMap_apply_module]
      obtain rfl : a = 1 - b - c := by linarith
      match_scalars <;> field_simp <;> ring
  · rcases (show (0 : ℝ) ≤ 2 * a + c by linarith).eq_or_lt with h0 | h0
    · refine ⟨0, left_mem_Icc.2 zero_le_one, Or.inr ?_⟩
      obtain ⟨rfl, rfl, rfl⟩ : b = 1 ∧ a = 0 ∧ c = 0 := ⟨by linarith, by linarith, by linarith⟩
      simp only [one_smul, zero_smul, zero_add, add_zero]
      exact right_mem_segment ℝ _ _
    · refine ⟨c / (2 * a + c), ⟨by positivity, (div_le_one h0).2 (by linarith)⟩, Or.inr ?_⟩
      rw [segment_eq_image_lineMap]
      refine ⟨1 - (2 * a + c), ⟨by linarith, by linarith⟩, ?_⟩
      simp only [AffineMap.lineMap_apply_module]
      obtain rfl : b = 1 - a - c := by linarith
      match_scalars <;> field_simp <;> ring

variable {Q : PolyLink n} {i : Fin n} {A V : R3} {l : List R3}

/-- **A swept triangle is free.**  If all the links with a vertex on the median through `M` put
into the edge `A V` are embedded, the triangle `A V M` meets the link only in that edge. -/
theorem free_of_forall_embedded (hQ : Q.Embedded) (hrot : (Q i).IsRotated (A :: V :: l)) {M : R3}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, Embedded (Function.update Q i
      (A :: AffineMap.lineMap (AffineMap.lineMap A V (1 / 2 : ℝ)) M s :: V :: l))) :
    ∀ x ∈ triangle A V M, x ∈ Q.carrier → x ∈ segment ℝ A V := by
  rintro x hx ⟨e, he, hxe⟩
  by_cases heq : e = (A, V)
  · subst heq
    exact hxe
  obtain ⟨s, hs, hxs⟩ := exists_mem_segment_median hx
  have hF := h s hs
  set W := AffineMap.lineMap (AffineMap.lineMap A V (1 / 2 : ℝ)) M s with hW
  have heF : e ∈ edges (Function.update Q i (A :: W :: V :: l)) :=
    (mem_edges_insert hQ hrot W).2 (Or.inr (Or.inr ⟨he, heq⟩))
  have hnd : (A :: W :: V :: l).Nodup := by
    have := hF.nodup i
    rwa [Function.update_self] at this
  have hold : ∀ k, ∀ v ∈ Q k, v ≠ W := by
    rintro k v hv rfl
    by_cases hki : k = i
    · subst hki
      have hv' := hrot.mem_iff.1 hv
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      rcases List.mem_cons.1 hv' with h' | h'
      · exact hnd.1.1 h'.symm
      · rcases List.mem_cons.1 h' with h'' | h''
        · exact hnd.2.1.1 h''
        · exact hnd.2.1.2 h''
    · exact hF.disjoint i k (Ne.symm hki) W (by rw [Function.update_self]; simp)
        (by rwa [Function.update_of_ne hki])
  obtain ⟨k, hk⟩ := he
  have h1 : e.1 ≠ W := hold k _ (fst_mem_of_mem_edgeList hk)
  have h2 : e.2 ≠ W := hold k _ (snd_mem_of_mem_edgeList hk)
  rcases hxs with hxs | hxs
  · obtain ⟨hxA, hxe'⟩ := hF.inter (A, W) ((mem_edges_insert hQ hrot W).2 (Or.inl rfl)) e heF
      (fun h' => h2 (by rw [← h'])) x hxs hxe
    rcases hxA with rfl | rfl
    · exact left_mem_segment ℝ x V
    · rcases hxe' with h' | h'
      · exact absurd h'.symm h1
      · exact absurd h'.symm h2
  · obtain ⟨hxV, hxe'⟩ := hF.inter (W, V)
      ((mem_edges_insert hQ hrot W).2 (Or.inr (Or.inl rfl))) e heF
      (fun h' => h1 (by rw [← h'])) x hxs hxe
    rcases hxV with rfl | rfl
    · rcases hxe' with h' | h'
      · exact absurd h'.symm h1
      · exact absurd h'.symm h2
    · exact right_mem_segment ℝ A x

/-- A vertex in a free triangle over an edge, whose increment from the start of the edge is
strictly between zero and that of the edge, may be put into the edge. -/
theorem Embedded.insert_of_increments (hQ : Q.Embedded) (hrot : (Q i).IsRotated (A :: V :: l))
    {M C : R3} (hfree : ∀ x ∈ triangle A V M, x ∈ Q.carrier → x ∈ segment ℝ A V)
    (hC : C ∈ triangle A V M) (h₀ : 0 < contactIncrement A C)
    (h₁ : contactIncrement A C < contactIncrement A V) :
    Embedded (Function.update Q i (A :: C :: V :: l)) := by
  refine hQ.insert_vertex hrot (fun a b ha hb h => ?_) fun x hx hxQ =>
    hfree x (triangle_subset_of_mem hC ?_) hxQ
  · have e0 := congrArg (fun z : R3 => z 0) h
    have e1 := congrArg (fun z : R3 => z 1) h
    have e2 := congrArg (fun z : R3 => z 2) h
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      PiLp.zero_apply] at e0 e1 e2
    have e : a * contactIncrement A C + b * (contactIncrement A V - contactIncrement A C) = 0 := by
      simp only [contactIncrement, cross2]
      linear_combination e2 + A 0 * e1 - A 1 * e0
    have h1 := mul_nonneg ha h₀.le
    have h2 := mul_nonneg hb (sub_nonneg.2 h₁.le)
    exact ⟨(mul_eq_zero.1 (show a * contactIncrement A C = 0 by linarith)).resolve_right h₀.ne',
      (mul_eq_zero.1 (show b * (contactIncrement A V - contactIncrement A C) = 0 by
        linarith)).resolve_right (sub_pos.2 h₁).ne'⟩
  · rcases hx with hx | hx
    · exact segment_left_subset_triangle A V C hx
    · exact segment_right_subset_triangle A V C hx

/-- Near a midpoint, the triangle over an edge of a family is free. -/
theorem eventually_free_beside {Q : X → PolyLink n} (hQ : ContFamily Q) {p₀ : X}
    (hemb : (Q p₀).Embedded) {A V M : X → R3} {l : X → List R3} (hA : Continuous A)
    (hV : Continuous V) (hl : ContList l) (hM : Continuous M)
    (hrot : ∀ p, (Q p i).IsRotated (A p :: V p :: l p))
    (hM₀ : M p₀ = AffineMap.lineMap (A p₀) (V p₀) (1 / 2 : ℝ)) :
    ∀ᶠ p in 𝓝 p₀, ∀ x ∈ triangle (A p) (V p) (M p), x ∈ (Q p).carrier →
      x ∈ segment ℝ (A p) (V p) := by
  have hfam : ContFamily fun z : X × ℝ => Function.update (Q z.1) i (A z.1 ::
      AffineMap.lineMap (AffineMap.lineMap (A z.1) (V z.1) (1 / 2 : ℝ)) (M z.1) z.2 ::
      V z.1 :: l z.1) := by
    refine (hQ.comp continuous_fst).update i (ContList.cons (hA.comp continuous_fst)
      (ContList.cons ?_ (ContList.cons (hV.comp continuous_fst) (hl.comp continuous_fst))))
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have hev : ∀ᶠ p in 𝓝 p₀, ∀ s ∈ Icc (0 : ℝ) 1, Embedded (Function.update (Q p) i (A p ::
      AffineMap.lineMap (AffineMap.lineMap (A p) (V p) (1 / 2 : ℝ)) (M p) s :: V p :: l p)) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    refine hfam.eventually_embedded (p₀ := (p₀, s)) ?_
    simp only [hM₀, AffineMap.lineMap_same_apply]
    exact hemb.insert_of_mem_openSegment (hrot p₀) (lineMap_half_mem_openSegment _ _)
  filter_upwards [hev, hQ.eventually_embedded hemb] with p hp hp'
  exact free_of_forall_embedded hp' (hrot p) hp

/-- **Short edges after an insertion.**  A family of vertices `F p r` near a nonpositive edge is
put into it, above its start and with a counterclockwise first part: the edges stay short. -/
theorem ContFamily.eventually_shortEdges_insert {Q : X → PolyLink n} (hQ : ContFamily Q)
    {p₀ : X} (hemb : (Q p₀).Embedded) (hS : (Q p₀).ShortEdges) {A V : X → R3}
    {l : X → List R3} (hA : Continuous A) (hV : Continuous V)
    (hrot : ∀ p, (Q p i).IsRotated (A p :: V p :: l p))
    (hdeg : cross2 (A p₀) (V p₀) ≤ 0) {F : X × ℝ → R3} (hF : Continuous F)
    (hF₀ : ∀ r ∈ Icc (0 : ℝ) 1, F (p₀, r) ∈ segment ℝ (A p₀) (V p₀)) :
    ∀ᶠ p in 𝓝 p₀, ∀ r ∈ Icc (0 : ℝ) 1, A p 2 < F (p, r) 2 → 0 < cross2 (A p) (F (p, r)) →
      ShortEdges (Function.update (Q p) i (A p :: F (p, r) :: V p :: l p)) := by
  set O : Set ((X × ℝ) × (R3 × R3)) := {w | 0 < cross2 w.2.1 w.2.2 ∨ V w.1.1 2 < w.2.1 2 ∨
    w.2.2 2 < A w.1.1 2 ∨ Farther (F w.1, V w.1.1) w.2} with hO
  have hz : ∀ k : Fin 3, Continuous fun q : R3 => q k := fun k => PiLp.continuous_apply 2 _ k
  have hOo : IsOpen O := by
    refine (isOpen_lt continuous_const
      (continuous_cross2 continuous_snd.fst continuous_snd.snd)).union ?_
    refine (isOpen_lt ((hz 2).comp (hV.comp continuous_fst.fst))
      ((hz 2).comp continuous_snd.fst)).union ?_
    refine (isOpen_lt ((hz 2).comp continuous_snd.snd)
      ((hz 2).comp (hA.comp continuous_fst.fst))).union ?_
    exact isOpen_setOf_farther.preimage
      (((hF.comp continuous_fst).prodMk (hV.comp continuous_fst.fst)).prodMk continuous_snd)
  have hUmem : ∀ p, (A p, V p) ∈ (Q p).edges := fun p => mem_edges_of_isRotated (hrot p)
  have hev : ∀ᶠ p in 𝓝 p₀, ∀ r ∈ Icc (0 : ℝ) 1, ∀ e ∈ (Q p).edges, e ≠ (A p, V p) →
      e.2 = A p ∨ V p = e.1 ∨ ((p, r), e) ∈ O := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun r hr => ?_
    refine (hQ.comp continuous_fst).eventually_forall_ne (p₀ := (p₀, r)) hemb
      (U := fun z => (A z.1, V z.1)) ((hA.comp continuous_fst).prodMk (hV.comp continuous_fst))
      (fun z => hUmem z.1) hOo fun e he hne => ?_
    rcases lt_or_ge 0 (cross2 e.1 e.2) with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    rcases hS e he _ (hUmem p₀) hne h hdeg with h' | h' | h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ((Farther.symm (U := e) (V := (A p₀, V p₀)) h').mono (hF₀ r hr)
          (right_mem_segment ℝ _ _))))))
  filter_upwards [hev, hQ.eventually_embedded hemb, hQ.eventually_shortEdges hemb hS]
    with p hp hpe hps r hr hAF hcross
  have hnew : ∀ e ∈ (Q p).edges, e ≠ (A p, V p) → cross2 e.1 e.2 ≤ 0 →
      V p = e.1 ∨ e.2 2 < F (p, r) 2 ∨ V p 2 < e.1 2 ∨ Farther (F (p, r), V p) e := by
    intro e he hne hle
    rcases hp r hr e he hne with h | h | h | h | h | h
    · exact Or.inr (Or.inl (h ▸ hAF))
    · exact Or.inl h
    · exact absurd hle (not_le.2 h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl (lt_trans h hAF))
    · exact Or.inr (Or.inr (Or.inr h))
  intro U hU W hW hne hU0 hW0
  rcases (mem_edges_insert hpe (hrot p) _).1 hU with rfl | rfl | ⟨hU', hUne⟩
  · exact absurd hU0 (not_le.2 hcross)
  · rcases (mem_edges_insert hpe (hrot p) _).1 hW with rfl | rfl | ⟨hW', hWne⟩
    · exact absurd hW0 (not_le.2 hcross)
    · exact absurd rfl hne
    · rcases hnew W hW' hWne hW0 with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · rcases (mem_edges_insert hpe (hrot p) _).1 hW with rfl | rfl | ⟨hW', hWne⟩
    · exact absurd hW0 (not_le.2 hcross)
    · rcases hnew U hU' hUne hU0 with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h.symm)))
    · exact hps U hU' W hW' hne hU0 hW0

/-- **A short edge passing near the axis is unshaded.** -/
theorem unshaded_of_dist_lt (hS : Q.ShortEdges) (hT : Q.Transverse) {U : R3 × R3}
    (hU : U ∈ Q.negEdges) (h₁ : dist U.1 (axisPt (U.1 2)) < dist U.1 U.2)
    (h₂ : dist U.2 (axisPt (U.2 2)) < dist U.1 U.2) : Q.Unshaded U := by
  intro W hW
  have hUz := height_lt_of_clockwise (hT U hU.1) hU.2.le
  have hWz := height_lt_of_clockwise (hT W hW.1) hW.2.le
  by_cases hWU : W = U
  · subst hWU
    exact not_shades_self (ne_of_lt hU.2) hUz
  rcases hS W hW.1 U hU.1 hWU hW.2.le hU.2.le with h | h | h | h | h
  · exact not_shades_of_above hU.2.ne hUz hWz (Or.inl h)
  · exact not_shades_of_below hU.2.ne hUz hWz (Or.inl h)
  · exact not_shades_of_above hU.2.ne hUz hWz (Or.inr h)
  · exact not_shades_of_below hU.2.ne hUz hWz (Or.inr h)
  rintro ⟨t, ht, σ, hσ, x, hx, hx2, hx0, hx1⟩
  set p : R3 := AffineMap.lineMap U.1 U.2 t with hp
  have hpmem : p ∈ segment ℝ U.1 U.2 := segment_eq_image_lineMap ℝ U.1 U.2 ▸ ⟨t, ht, rfl⟩
  have hfar := h x hx p hpmem
  have hxp : x - p = (1 - σ) • (axisPt (p 2) - p) := by
    ext k
    fin_cases k
    · simp [hx0]; ring
    · simp [hx1]; ring
    · simp [hx2]
  have hsplit : axisPt (p 2) - p =
      (1 - t) • (axisPt (U.1 2) - U.1) + t • (axisPt (U.2 2) - U.2) := by
    ext k
    fin_cases k <;> simp [hp, AffineMap.lineMap_apply_module]
    all_goals ring
  have hle : ‖axisPt (p 2) - p‖ ≤ dist U.1 U.2 := by
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1,
      abs_of_nonneg (sub_nonneg.2 ht.2), ← dist_eq_norm, ← dist_eq_norm, dist_comm (axisPt _),
      dist_comm (axisPt _)]
    nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 h₁.le),
      mul_nonneg ht.1 (sub_nonneg.2 h₂.le)]
  have hxp' : dist x p ≤ dist U.1 U.2 := by
    rw [dist_eq_norm, hxp, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ 1 - σ by linarith [hσ.2])]
    exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hσ.1])) hle
  linarith [dist_nonneg (x := W.1) (y := W.2)]

/-- The points of the needle of a point are those that coincide with it. -/
theorem exists_coincides_of_mem_needle {p x : R3} (hx : x ∈ needle p) :
    ∃ σ, Coincides p x σ := by
  rw [needle, segment_eq_image_lineMap] at hx
  obtain ⟨s, -, rfl⟩ := hx
  exact ⟨1 - s, by simp [AffineMap.lineMap_apply_module]; ring,
    by simp [AffineMap.lineMap_apply_module], by simp [AffineMap.lineMap_apply_module]⟩

/-- **Clear vertices are dense.**  The end of an edge can be moved a little to a clear point. -/
theorem frequently_clear (hQ : Q.Embedded) (hT : Q.Transverse) (ho : Q.OffAxis)
    (hrot : (Q i).IsRotated (A :: V :: l)) :
    ∃ᶠ w in 𝓝 (0 : R3), Clear (Function.update Q i (A :: (V + w) :: l)) (V + w) := by
  have hrot' : Rot Q (Function.update Q i (A :: V :: l)) := fun j => by
    by_cases hj : j = i
    · subst hj
      rwa [Function.update_self]
    · rw [Function.update_of_ne hj]
  have hfam : ContFamily fun w : R3 => Function.update Q i (A :: (V + w) :: l) :=
    (ContFamily.const Q).update i
      (ContList.cons continuous_const (ContList.cons (by fun_prop) (ContList.const l)))
  have h0 : Function.update Q i (A :: (V + 0) :: l) = Function.update Q i (A :: V :: l) := by
    rw [add_zero]
  have hgood : ∀ᶠ w in 𝓝 (0 : R3), Embedded (Function.update Q i (A :: (V + w) :: l)) ∧
      Transverse (Function.update Q i (A :: (V + w) :: l)) := by
    refine (hfam.eventually_embedded ?_).and (hfam.eventually_transverse ?_) <;> rw [h0]
    · exact hrot'.embedded hQ
    · intro e he
      rw [← hrot'.edges_eq] at he
      exact hT e he
  rw [Filter.frequently_iff]
  intro S hS
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hS hgood)
  have hvert : ∀ e ∈ Q.edges,
      (e.1 0 ≠ 0 ∨ e.1 1 ≠ 0) ∧ (e.2 0 ≠ 0 ∨ e.2 1 ≠ 0) := by
    rintro e ⟨k, hk⟩
    exact ⟨ho k _ (fst_mem_of_mem_edgeList hk), ho k _ (snd_mem_of_mem_edgeList hk)⟩
  -- the heights to avoid
  set H : Set ℝ := ⋃ e ∈ Q.edges, {e.1 2, e.2 2} ∪
    {z | ∃ s : ℝ, (AffineMap.lineMap e.1 e.2 s : R3) 0 = 0 ∧
      (AffineMap.lineMap e.1 e.2 s : R3) 1 = 0 ∧ (AffineMap.lineMap e.1 e.2 s : R3) 2 = z} with hH
  have hHfin : H.Finite := by
    refine Q.finite_edges.biUnion fun e he => (Set.toFinite _).union (Set.Subsingleton.finite ?_)
    rintro z ⟨s, hs0, hs1, rfl⟩ z' ⟨s', hs0', hs1', rfl⟩
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      at hs0 hs1 hs0' hs1' ⊢
    rcases eq_or_ne s s' with rfl | hne
    · rfl
    have hs : s - s' ≠ 0 := sub_ne_zero.2 hne
    have d0 : e.2 0 - e.1 0 = 0 :=
      (mul_eq_zero.1 (show (s - s') * (e.2 0 - e.1 0) = 0 by linarith)).resolve_left hs
    have d1 : e.2 1 - e.1 1 = 0 :=
      (mul_eq_zero.1 (show (s - s') * (e.2 1 - e.1 1) = 0 by linarith)).resolve_left hs
    rcases (hvert e he).1 with h | h
    · exact absurd (by linear_combination hs0 - s * d0 : e.1 0 = 0) h
    · exact absurd (by linear_combination hs1 - s * d1 : e.1 1 = 0) h
  have hε4 : 0 < ε / (4 * (1 + ‖V‖)) := by positivity
  obtain ⟨μ, hμI, hμH⟩ := ((Ioo_infinite (show (0 : ℝ) < ε / 4 by positivity)).sdiff
    (hHfin.image (fun z => z - V 2))).nonempty
  set z₀ : ℝ := V 2 + μ with hz₀
  have hzH : z₀ ∉ H := fun h => hμH ⟨z₀, h, by rw [hz₀]; ring⟩
  -- the horizontal displacements to avoid
  set J : R3 := !₂[-V 1, V 0, 0] with hJ
  set L : Set ℝ := ⋃ e ∈ Q.edges, {c | ∃ s : ℝ, (AffineMap.lineMap e.1 e.2 s : R3) 2 = z₀ ∧
    cross2 V (AffineMap.lineMap e.1 e.2 s) + c * cross2 J (AffineMap.lineMap e.1 e.2 s) = 0}
    with hL
  have hLfin : L.Finite := by
    refine Q.finite_edges.biUnion fun e he => Set.Subsingleton.finite ?_
    rintro c ⟨s, hs, hc⟩ c' ⟨s', hs', hc'⟩
    have hne : e.1 2 ≠ z₀ := fun h => hzH (Set.mem_biUnion he (Or.inl (Or.inl h.symm)))
    have hsteep : e.2 2 - e.1 2 ≠ 0 := fun h => hne (by
      rw [lineMap_height, h, mul_zero, add_zero] at hs
      exact hs)
    have hss : s = s' := by
      rw [lineMap_height] at hs hs'
      exact sub_eq_zero.1 ((mul_eq_zero.1
        (show (s - s') * (e.2 2 - e.1 2) = 0 by linarith)).resolve_right hsteep)
    subst hss
    set x : R3 := AffineMap.lineMap e.1 e.2 s with hx
    by_cases hJx : cross2 J x = 0
    · exfalso
      rw [hJx, mul_zero, add_zero] at hc
      simp only [hJ, cross2, Matrix.cons_val_zero, Matrix.cons_val_one] at hJx
      simp only [cross2] at hc
      have hVoff := ho i V (hrot.mem_iff.2 (by simp))
      have hq : 0 < V 0 * V 0 + V 1 * V 1 := by
        rcases hVoff with h | h
        · linarith [mul_self_pos.2 h, mul_self_nonneg (V 1)]
        · linarith [mul_self_pos.2 h, mul_self_nonneg (V 0)]
      have hx0 : (V 0 * V 0 + V 1 * V 1) * x 0 = 0 := by
        linear_combination -V 0 * hJx - V 1 * hc
      have hx1 : (V 0 * V 0 + V 1 * V 1) * x 1 = 0 := by
        linear_combination -V 1 * hJx + V 0 * hc
      exact hzH (Set.mem_biUnion he (Or.inr ⟨s, (mul_eq_zero.1 hx0).resolve_left hq.ne',
        (mul_eq_zero.1 hx1).resolve_left hq.ne', hs⟩))
    · have : (c - c') * cross2 J x = 0 := by linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hJx)
  obtain ⟨c, hcI, hcL⟩ := ((Ioo_infinite hε4).sdiff hLfin).nonempty
  set w : R3 := c • J + μ • !₂[(0 : ℝ), 0, 1] with hw
  have hwε : w ∈ Metric.ball (0 : R3) ε := by
    rw [mem_ball_zero_iff]
    refine (norm_le_abs_add_abs_add_abs w).trans_lt ?_
    have hV0 := abs_apply_le_norm V 0
    have hV1 := abs_apply_le_norm V 1
    have hcV : c * (1 + ‖V‖) < ε / 4 := by
      have := mul_lt_mul_of_pos_right hcI.2 (show 0 < 1 + ‖V‖ by positivity)
      rwa [show ε / (4 * (1 + ‖V‖)) * (1 + ‖V‖) = ε / 4 by field_simp] at this
    simp only [hw, hJ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, mul_one, zero_add, abs_mul,
      abs_neg, abs_of_pos hcI.1, abs_of_pos hμI.1]
    nlinarith [mul_le_mul_of_nonneg_left hV0 hcI.1.le, mul_le_mul_of_nonneg_left hV1 hcI.1.le,
      hcI.1, hμI.2, norm_nonneg V]
  obtain ⟨hwS, hwe, hwT⟩ := hball hwε
  refine ⟨w, hwS, fun x hx hxc => ?_⟩
  obtain ⟨σ, hσ2, hσ0, hσ1⟩ := exists_coincides_of_mem_needle hx
  obtain ⟨e, he, hxe⟩ := hxc
  have hz : (V + w) 2 = z₀ := by simp [hw, hJ, hz₀]
  have hcr : cross2 (V + w) x = 0 := by
    simp only [cross2, hσ0, hσ1]
    ring
  rcases eq_or_ne e.1 (V + w) with h1 | h1
  · rw [segment_eq_image_lineMap] at hxe
    obtain ⟨s, hs, rfl⟩ := hxe
    rw [h1] at hσ2 hcr ⊢
    rw [cross2_lineMap_snd, cross2_self, mul_zero, zero_add] at hcr
    rw [lineMap_height] at hσ2
    rcases eq_or_ne s 0 with rfl | hs0
    · exact AffineMap.lineMap_apply_zero _ _
    exfalso
    have hpos := hwT e he
    rw [h1, contactIncrement, (mul_eq_zero.1 hcr).resolve_left hs0, add_zero] at hpos
    nlinarith [lt_of_le_of_ne hs.1 (Ne.symm hs0)]
  rcases eq_or_ne e.2 (V + w) with h2 | h2
  · rw [segment_eq_image_lineMap] at hxe
    obtain ⟨s, hs, rfl⟩ := hxe
    rw [h2] at hσ2 hcr ⊢
    rw [cross2_lineMap_snd, cross2_self, mul_zero, add_zero] at hcr
    rw [lineMap_height] at hσ2
    rcases eq_or_ne s 1 with rfl | hs1
    · exact AffineMap.lineMap_apply_one _ _
    exfalso
    have hpos := hwT e he
    have hcr' := (mul_eq_zero.1 hcr).resolve_left (sub_ne_zero.2 (Ne.symm hs1))
    rw [h2, contactIncrement, cross2_antisymm (V + w) e.1, hcr', neg_zero, add_zero] at hpos
    nlinarith [lt_of_le_of_ne hs.2 hs1]
  -- the edges that do not move
  have heQ : e ∈ Q.edges := by
    rw [hrot'.edges_eq]
    obtain ⟨k, hk⟩ := he
    refine ⟨k, ?_⟩
    by_cases hki : k = i
    · subst hki
      rw [Function.update_self] at hk ⊢
      rw [edgeList_cons_cons] at hk ⊢
      rcases List.mem_cons.1 hk with rfl | hk
      · exact absurd rfl h2
      refine List.mem_cons_of_mem _ ?_
      cases l with
      | nil =>
        simp only [List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton]
          at hk
        subst hk
        exact absurd rfl h1
      | cons W l' =>
        simp only [List.cons_append, List.zip_cons_cons] at hk ⊢
        rcases List.mem_cons.1 hk with rfl | hk
        · exact absurd rfl h1
        · exact List.mem_cons_of_mem _ hk
    · rw [Function.update_of_ne hki] at hk ⊢
      exact hk
  rw [segment_eq_image_lineMap] at hxe
  obtain ⟨s, -, rfl⟩ := hxe
  refine absurd (show c ∈ L from Set.mem_iUnion₂.2 ⟨e, heQ, s, hσ2.trans hz, ?_⟩) hcL
  have : cross2 (V + w) (AffineMap.lineMap e.1 e.2 s) =
      cross2 V (AffineMap.lineMap e.1 e.2 s) + c * cross2 J (AffineMap.lineMap e.1 e.2 s) := by
    simp [cross2, hw, hJ]
    ring
  rw [← this, hcr]

end PolyLink
