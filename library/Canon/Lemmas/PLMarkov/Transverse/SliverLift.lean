/-
The transverse Markov theorem for polygonal links: slivers at clear vertices.
-/
import Canon.Lemmas.PLMarkov.Transverse.Families
import Canon.Lemmas.PLMarkov.Transverse.Resolution

/-!
# Slivers at clear vertices keep the transverse class

A sliver before a clear vertex `t` of a link that is entered by a counterclockwise edge `Y t`
replaces this edge by three counterclockwise edges, which lie in two triangles shrinking to the
segment `Y t` and to the needle of `t`.  So a transverse sawtooth step on an unshaded negative
edge, whose teeth meet the needle of `t` only in `t`, is a step of the link with a short and thin
sliver as well, and the results differ by a rotation of the vertex lists.  By induction on the
number of negative edges the two links have one transverse class.

The link with only the short clockwise edge of the sliver before `t` has the same class, because
one tooth turns it into the link with the sliver.

* `PolyLink.tSameClass_sliverBefore`, `PolyLink.tSameClass_sliverAfter`,
  `PolyLink.tSameClass_insert_before`.
-/

open Filter Set Topology

noncomputable section

namespace PolyLink

variable {n : ℕ} {W : PolyLink n} {A B Y t u : R3}

/-- The parameters of short slivers with apexes much closer to the axis. -/
private abbrev sliverFilter : Filter (ℝ × ℝ) := (𝓝[>] (0 : ℝ)).curry (𝓝[>] (0 : ℝ))

/-- The parameters of short and thin slivers tend to zero. -/
private theorem sliverFilter_le_nhds : sliverFilter ≤ 𝓝 ((0 : ℝ), (0 : ℝ)) := by
  rw [nhds_prod_eq]
  exact curry_le_prod.trans (prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)

/-- The parameters of short and thin slivers are positive. -/
private theorem eventually_pos_params : ∀ᶠ p in sliverFilter, 0 < p.1 ∧ 0 < p.2 :=
  curry_le_prod (prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin)

/-- The set covered by a sliver: a triangle near the edge and one near the needle. -/
private def sliverSet (S a t Y : R3) : Set R3 := triangle S t Y ∪ triangle S t a

/-- A moving triangle that shrinks to a segment off a closed set misses this set. -/
private theorem eventually_disjoint_triangle {S D : ℝ × ℝ → R3} {x q : R3} {K : Set R3}
    (hS : Continuous S) (hD : Continuous D) (hS0 : S (0, 0) = x) (hD0 : D (0, 0) = q)
    (hK : IsClosed K) (h : Disjoint (segment ℝ x q) K) :
    ∀ᶠ p in sliverFilter, Disjoint (triangle (S p) x (D p)) K := by
  obtain ⟨ε, hε, hfree⟩ := exists_pos_disjoint_triangle hK h
  have h1 := hS.continuousAt.eventually (Metric.ball_mem_nhds (S (0, 0)) hε)
  have h2 := hD.continuousAt.eventually (Metric.ball_mem_nhds (D (0, 0)) hε)
  filter_upwards [sliverFilter_le_nhds h1, sliverFilter_le_nhds h2] with p hp hq
  rw [hS0] at hp
  rw [hD0] at hq
  exact hfree (S p) x (D p) hp (by rwa [dist_self]) hq

/-- **A closed set meets short and thin slivers only where it must.** -/
private theorem eventually_meet_only_ends {S a : ℝ × ℝ → R3} (hS : Continuous S)
    (ha : Continuous a) (hS0 : S (0, 0) = t) (ha0 : a (0, 0) = axisPt (t 2)) {K : Set R3}
    (hK : IsClosed K) (hn : ∀ x ∈ needle t, x ∈ K → x = t)
    (hs : ∀ x ∈ segment ℝ t Y, x ∈ K → x = Y ∨ x = t)
    (ht : t ∈ K → ∀ᶠ p in sliverFilter, ∀ x ∈ K, x ∈ sliverSet (S p) (a p) t Y → x = t)
    (hY : Y ∈ K → ∀ᶠ p in sliverFilter, ∀ x ∈ K, x ∈ triangle (S p) t Y → x = Y) :
    ∀ᶠ p in sliverFilter, ∀ x ∈ K, (x ∈ triangle (S p) t Y → x = Y ∨ x = t) ∧
      (x ∈ triangle (S p) t (a p) → x = t) := by
  by_cases htK : t ∈ K
  · filter_upwards [ht htK] with p hp x hx
    exact ⟨fun h => Or.inr (hp x hx (Or.inl h)), fun h => hp x hx (Or.inr h)⟩
  have h2 : Disjoint (segment ℝ t (axisPt (t 2))) K :=
    Set.disjoint_left.2 fun x hx hxK => htK (hn x hx hxK ▸ hxK)
  have h2' := eventually_disjoint_triangle hS ha hS0 ha0 hK h2
  by_cases hYK : Y ∈ K
  · filter_upwards [h2', hY hYK] with p hp hp' x hx
    exact ⟨fun h => Or.inl (hp' x hx h), fun h => absurd hx (Set.disjoint_left.1 hp h)⟩
  · have h1 : Disjoint (segment ℝ t Y) K :=
      Set.disjoint_left.2 fun x hx hxK =>
        (hs x hx hxK).elim (fun h => hYK (h ▸ hxK)) fun h => htK (h ▸ hxK)
    filter_upwards [h2', eventually_disjoint_triangle hS (D := fun _ => Y) continuous_const hS0
      rfl hK h1] with p hp hp' x hx
    exact ⟨fun h => absurd hx (Set.disjoint_left.1 hp' h),
      fun h => absurd hx (Set.disjoint_left.1 hp h)⟩

/-! ### The teeth of a transverse sawtooth and the contact planes at the ends of its edge -/

/-- **A transverse tooth is on one side of the contact plane at each end of its edge.** -/
private theorem tooth_ends {Q : PolyLink n} {ts : List (R3 × ℝ)} {D : R3}
    (hs : IsTransSawtooth Q A B ts D) (hI : 0 < Knot.contactIncrement A B)
    {T : R3 × R3 × R3} (hT : T ∈ sawTeeth A B A ts D) {x : R3}
    (hx : x ∈ triangle T.1 T.2.2 T.2.1) :
    (0 ≤ Knot.contactIncrement A x ∧ (Knot.contactIncrement A x = 0 → x = A)) ∧
      (Knot.contactIncrement B x ≤ 0 ∧ (Knot.contactIncrement B x = 0 → x = B)) := by
  obtain ⟨h1, h2⟩ := hs.transverse T hT
  obtain ⟨s, r, hs0, hsr, hr1, e1, e2⟩ := exists_lineMap_of_mem_sawTeeth A B D ts 0
    (fun p hp => (hs.isSawtooth.mem_Ioo p hp).1) (fun p hp => (hs.isSawtooth.mem_Ioo p hp).2)
    zero_lt_one hs.isSawtooth.sorted T (by rwa [AffineMap.lineMap_apply_zero])
  obtain ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ := hx
  rw [e1] at h1
  rw [e2, contactIncrement_swap (AffineMap.lineMap A B r)] at h2
  rw [contactIncrement_lineMap_left] at h1 h2
  rw [e1, e2, contactIncrement_combination _ _ _ _ hsum, contactIncrement_combination _ _ _ _ hsum,
    contactIncrement_lineMap A A B s, contactIncrement_lineMap A A B r,
    contactIncrement_lineMap B A B s, contactIncrement_lineMap B A B r, contactIncrement_self,
    contactIncrement_self, contactIncrement_swap A B]
  set g₀ := Knot.contactIncrement A T.2.1
  set g₁ := Knot.contactIncrement B T.2.1
  set I := Knot.contactIncrement A B
  have hd : g₁ < g₀ := by
    by_contra h
    nlinarith [mul_nonneg (sub_pos.2 hsr).le (sub_nonneg.2 (not_lt.1 h))]
  have hg₀ : 0 < g₀ := by nlinarith [mul_nonneg hs0 (sub_pos.2 hd).le]
  have hg₁ : g₁ < 0 := by nlinarith [mul_nonneg (sub_nonneg.2 hr1) (sub_pos.2 hd).le]
  have p1 := mul_nonneg ha (mul_nonneg hs0 hI.le)
  have p2 := mul_nonneg hb (mul_nonneg (show 0 ≤ r by linarith) hI.le)
  have p3 := mul_nonneg hc hg₀.le
  have q1 := mul_nonneg ha (mul_nonneg (show 0 ≤ 1 - s by linarith) hI.le)
  have q2 := mul_nonneg hb (mul_nonneg (sub_nonneg.2 hr1) hI.le)
  have q3 := mul_nonneg hc (neg_nonneg.2 hg₁.le)
  refine ⟨⟨by linarith, fun h => ?_⟩, ⟨by linarith, fun h => ?_⟩⟩
  · have hc0 : c = 0 := (mul_eq_zero.1 (show c * g₀ = 0 by linarith)).resolve_right hg₀.ne'
    have hb0 : b = 0 := (mul_eq_zero.1 (show b * (r * I) = 0 by linarith)).resolve_right
      (mul_pos (by linarith) hI).ne'
    obtain rfl : a = 1 := by linarith
    have hsz : s = 0 := (mul_eq_zero.1 (show s * I = 0 by linarith)).resolve_right hI.ne'
    simp [hb0, hc0, hsz]
  · have hc0 : c = 0 := (mul_eq_zero.1 (show c * g₁ = 0 by linarith)).resolve_right hg₁.ne
    have ha0 : a = 0 := (mul_eq_zero.1 (show a * ((1 - s) * I) = 0 by linarith)).resolve_right
      (mul_pos (by linarith) hI).ne'
    obtain rfl : b = 1 := by linarith
    have hrz : 1 - r = 0 :=
      (mul_eq_zero.1 (show (1 - r) * I = 0 by linarith)).resolve_right hI.ne'
    simp [ha0, hc0, show r = 1 by linarith]

/-- A point of the base of a tooth lies on the edge. -/
private theorem base_subset {Q : PolyLink n} {ts : List (R3 × ℝ)} {D : R3}
    (hs : IsTransSawtooth Q A B ts D) {T : R3 × R3 × R3} (hT : T ∈ sawTeeth A B A ts D) :
    segment ℝ T.1 T.2.2 ⊆ segment ℝ A B := by
  obtain ⟨s, r, hs0, hsr, hr1, e1, e2⟩ := exists_lineMap_of_mem_sawTeeth A B D ts 0
    (fun p hp => (hs.isSawtooth.mem_Ioo p hp).1) (fun p hp => (hs.isSawtooth.mem_Ioo p hp).2)
    zero_lt_one hs.isSawtooth.sorted T (by rwa [AffineMap.lineMap_apply_zero])
  rw [e1, e2]
  exact (convex_segment A B).segment_subset (lineMap_mem_segment ℝ A B ⟨hs0, by linarith⟩)
    (lineMap_mem_segment ℝ A B ⟨by linarith, hr1⟩)

/-- The upper edges of a sawtooth are no edges of the link. -/
private theorem notMem_edges_of_mem_toothEdges {Q : PolyLink n} {ts : List (R3 × ℝ)} {D : R3}
    (hs : IsTransSawtooth Q A B ts D) (hAB : cross2 A B < 0) {e : R3 × R3}
    (he : e ∈ toothEdges (sawTeeth A B A ts D)) : e ∉ Q.edges := by
  intro heQ
  obtain ⟨T, hT, hTe⟩ := he
  obtain ⟨h1, h2⟩ := hs.isSawtooth.pos T hT
  have hDQ : T.2.1 ∈ Q.carrier := by
    rcases hTe with rfl | rfl
    exacts [right_mem_carrier heQ, left_mem_carrier heQ]
  have hbase := hs.isSawtooth.free T hT _
    ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩ hDQ
  obtain ⟨s, r, hs0, hsr, hr1, e1, e2⟩ := exists_lineMap_of_mem_sawTeeth A B D ts 0
    (fun p hp => (hs.isSawtooth.mem_Ioo p hp).1) (fun p hp => (hs.isSawtooth.mem_Ioo p hp).2)
    zero_lt_one hs.isSawtooth.sorted T (by rwa [AffineMap.lineMap_apply_zero])
  obtain ⟨v, hv0, hv1, hv⟩ := mem_segment_iff.1 hbase
  have hXY : cross2 T.1 T.2.2 < 0 := by
    rw [e1, e2, cross2_lineMap_right A B r (by linarith)]
    exact mul_neg_of_pos_of_neg (sub_pos.2 hsr) hAB
  exact ne_line_of_cross2 hXY.le h1 h2 v hv

/-! ### A sliver as a change of the link -/

/-- The data of a sliver: the link with the sliver is admissible, its edges are the old ones
other than the edge `f` and the new edges `P`, which are positive and covered by the sliver. -/
private structure IsSliverData (W X : PolyLink n) (f : R3 × R3) (P : Set (R3 × R3))
    (U : Set R3) : Prop where
  admissible : X.Admissible
  edges_eq : X.edges = P ∪ (W.edges \ {f})
  pos : ∀ e ∈ P, 0 < cross2 e.1 e.2
  covered : ∀ e ∈ P, segment ℝ e.1 e.2 ⊆ U

/-- A sliver makes no new negative edge. -/
private theorem negEdges_eq_of_path {X : PolyLink n} {f : R3 × R3} {P : Set (R3 × R3)}
    (he : X.edges = P ∪ (W.edges \ {f})) (hP : ∀ e ∈ P, 0 < cross2 e.1 e.2)
    (hf : 0 < cross2 f.1 f.2) : X.negEdges = W.negEdges := by
  ext e
  simp only [negEdges, mem_ofPred_eq, he, mem_union, Set.mem_sdiff, mem_singleton_iff]
  constructor
  · rintro ⟨h | h, hneg⟩
    · exact absurd (hP e h) (not_lt.2 hneg.le)
    · exact ⟨h.1, hneg⟩
  · rintro ⟨h, hneg⟩
    exact ⟨Or.inr ⟨h, fun h' => absurd (h' ▸ hneg) (not_lt.2 hf.le)⟩, hneg⟩

/-- An embedded link with positive transverse new edges is admissible. -/
private theorem IsSliverData.of_edges {X : PolyLink n} {f : R3 × R3} {P : Set (R3 × R3)}
    {U : Set R3} (hW : W.Admissible) (hX : X.Embedded) (hf : 0 < cross2 f.1 f.2)
    (he : X.edges = P ∪ (W.edges \ {f}))
    (hP : ∀ e ∈ P, 0 < cross2 e.1 e.2 ∧ 0 < Knot.contactIncrement e.1 e.2 ∧
      segment ℝ e.1 e.2 ⊆ U) : IsSliverData W X f P U := by
  refine ⟨⟨hX, fun e h => ?_, fun e h => ?_, ?_⟩, he, fun e h => (hP e h).1,
    fun e h => (hP e h).2.2⟩
  · rcases he ▸ h with h' | h'
    exacts [(hP e h').2.1, hW.transverse e h'.1]
  · rcases he ▸ h with h' | h'
    exacts [(hP e h').1.ne', hW.axisGeneric e h'.1]
  · rw [Acyclic, negEdges_eq_of_path he (fun e h => (hP e h).1) hf]
    exact hW.acyclic

/-- **A step of a link is a step of the link with the sliver, with the same result.** -/
private theorem IsSliverData.exists_step {X X₁ W₁ : PolyLink n} {i : Fin n} {l : List R3}
    {ts : List (R3 × ℝ)} {D : R3} {f : R3 × R3} {P : Set (R3 × R3)} {U : Set R3}
    (hX : IsSliverData W X f P U) (hW : W.Admissible) (hrot : (W i).IsRotated (A :: B :: l))
    (hAB : cross2 A B < 0) (hs : IsTransSawtooth W A B ts D) (hun : W.Unshaded (A, B))
    (hW₁ : W₁ = Function.update W i (A :: (sawInner A B ts D ++ B :: l)))
    (hX₁ : IsSliverData W₁ X₁ f P U) (hf : f ∈ W.edges) (hfpos : 0 < cross2 f.1 f.2)
    (hsep : ∀ T ∈ sawTeeth A B A ts D, ∀ x ∈ triangle T.1 T.2.2 T.2.1, x ∈ U → x ∈ W.carrier)
    (hvX : ∀ k, ∀ v ∈ W k, v ∈ X k) (hvX₁ : ∀ k, ∀ v ∈ W₁ k, v ∈ X₁ k) :
    ∃ V, X.TStep V ∧ V.Rot X₁ := by
  have hXe := hX.admissible.embedded
  have hneAB : (A, B) ≠ f := fun h => by
    subst h
    exact absurd hfpos (not_lt.2 hAB.le)
  obtain ⟨j, l', hrot'⟩ := hXe.exists_isRotated (A := A) (B := B)
    (by rw [hX.edges_eq]; exact Or.inr ⟨mem_edges_of_isRotated hrot, hneAB⟩)
  have hsX : IsTransSawtooth X A B ts D := by
    refine ⟨⟨hs.isSawtooth.sorted, hs.isSawtooth.mem_Ioo, hs.isSawtooth.pos,
      fun T hT x hx hxX => ?_, hs.isSawtooth.disjoint⟩, hs.transverse⟩
    obtain ⟨e, he, hxe⟩ := hxX
    rw [hX.edges_eq] at he
    rcases he with he | he
    · exact hs.isSawtooth.free T hT x hx (hsep T hT x hx (hX.covered e he hxe))
    · exact hs.isSawtooth.free T hT x hx ⟨e, he.1, hxe⟩
  have hunX : X.Unshaded (A, B) := fun V hV =>
    hun V (negEdges_eq_of_path hX.edges_eq hX.pos hfpos ▸ hV)
  refine ⟨_, ⟨j, A, B, l', ts, D, hrot', hAB, hsX, hunX, rfl⟩, ?_⟩
  refine rot_of_edges (hsX.isSawtooth.embedded_update hXe hrot' hAB) hX₁.admissible.embedded
    ?_ fun k => ?_
  · rw [hsX.isSawtooth.edges_update hXe hrot' hAB, hX.edges_eq, hX₁.edges_eq, hW₁,
      hs.isSawtooth.edges_update hW.embedded hrot hAB]
    ext e
    have hPne : e ∈ P → e ≠ (A, B) := fun h he =>
      absurd (hX.pos e h) (not_lt.2 (he ▸ hAB.le))
    have hfne : e ∈ toothEdges (sawTeeth A B A ts D) → e ≠ f := fun h he =>
      notMem_edges_of_mem_toothEdges hs hAB h (he ▸ hf)
    simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
    tauto
  · obtain ⟨v, hv⟩ : ∃ v, v ∈ W k := by
      have h3 := hW.embedded.three_le k
      match hm : W k, h3 with
      | v :: _, _ => exact ⟨v, by simp⟩
    refine ⟨v, mem_update_mid hrot' _ (hvX k v hv), hvX₁ k v ?_⟩
    rw [hW₁]
    exact mem_update_mid hrot _ hv

/-! ### The sliver before a vertex -/

/-- The corner of a sliver before `t`. -/
private def cornerBefore (t u : R3) (p : ℝ × ℝ) : R3 := t - p.1 • u

/-- The apex of a sliver before `t`. -/
private def tipBefore (t u : R3) (p : ℝ × ℝ) : R3 := apexAt p.2 (t - (p.1 / 2) • u)

/-- The corner of a sliver after `t`. -/
private def cornerAfter (t u : R3) (p : ℝ × ℝ) : R3 := t + p.1 • u

/-- The apex of a sliver after `t`. -/
private def tipAfter (t u : R3) (p : ℝ × ℝ) : R3 := apexAt p.2 (t + (p.1 / 2) • u)

/-- A standard apex over a moving point depends continuously on the parameters. -/
private theorem continuous_apexAt {g : ℝ × ℝ → R3} (hg : Continuous g) :
    Continuous fun p : ℝ × ℝ => apexAt p.2 (g p) := by
  have h := continuous_axisPt_height
  simp only [apexAt]
  fun_prop

/-- The sliver before `t` is a short transverse tooth below `t`. -/
private theorem sliverBefore_spec (hu : IsRising t u) {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    cross2 (cornerBefore t u p) t < 0 ∧ 0 < Knot.contactIncrement (cornerBefore t u p) t ∧
      (0 < cross2 (cornerBefore t u p) (tipBefore t u p) ∧
        0 < cross2 (tipBefore t u p) t) ∧
      0 < Knot.contactIncrement (cornerBefore t u p) (tipBefore t u p) ∧
        0 < Knot.contactIncrement (tipBefore t u p) t := by
  obtain ⟨hc, hd⟩ := hu
  set S := cornerBefore t u p with hS
  have hcr : cross2 S t = p.1 * cross2 t u := by
    simp [hS, cornerBefore, cross2]
    ring
  have hci : Knot.contactIncrement S t = p.1 * (u 2 + cross2 t u) := by
    rw [Knot.contactIncrement, hcr]
    simp [hS, cornerBefore]
    ring
  have hneg : cross2 S t < 0 := hcr ▸ mul_neg_of_pos_of_neg hp.1 hc
  have hI : 0 < Knot.contactIncrement S t := hci ▸ mul_pos hp.1 hd
  have htip : tipBefore t u p = apexAt p.2 (AffineMap.lineMap S t (1 / 2 : ℝ)) := by
    rw [tipBefore]
    congr 1
    simp only [hS, cornerBefore, AffineMap.lineMap_apply_module]
    module
  have h := pos_standardTooth hI hneg hp.2 (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, ← htip] at h
  exact ⟨hneg, hI, h⟩

/-- The sliver after `t` is a short transverse tooth above `t`. -/
private theorem sliverAfter_spec (hu : IsRising t u) {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    cross2 t (cornerAfter t u p) < 0 ∧ 0 < Knot.contactIncrement t (cornerAfter t u p) ∧
      (0 < cross2 t (tipAfter t u p) ∧
        0 < cross2 (tipAfter t u p) (cornerAfter t u p)) ∧
      0 < Knot.contactIncrement t (tipAfter t u p) ∧
        0 < Knot.contactIncrement (tipAfter t u p) (cornerAfter t u p) := by
  obtain ⟨hc, hd⟩ := hu
  set S := cornerAfter t u p with hS
  have hcr : cross2 t S = p.1 * cross2 t u := by
    simp [hS, cornerAfter, cross2]
    ring
  have hci : Knot.contactIncrement t S = p.1 * (u 2 + cross2 t u) := by
    rw [Knot.contactIncrement, hcr]
    simp [hS, cornerAfter]
    ring
  have hneg : cross2 t S < 0 := hcr ▸ mul_neg_of_pos_of_neg hp.1 hc
  have hI : 0 < Knot.contactIncrement t S := hci ▸ mul_pos hp.1 hd
  have htip : tipAfter t u p = apexAt p.2 (AffineMap.lineMap t S (1 / 2 : ℝ)) := by
    rw [tipAfter]
    congr 1
    simp only [hS, cornerAfter, AffineMap.lineMap_apply_module]
    module
  have h := pos_standardTooth hI hneg hp.2 (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, ← htip] at h
  exact ⟨hneg, hI, h⟩

/-- The limit conditions of slivers. -/
private theorem sliver_limit (t u : R3) :
    (cornerBefore t u (0, 0) = t ∧ tipBefore t u (0, 0) = axisPt (t 2)) ∧
      (cornerAfter t u (0, 0) = t ∧ tipAfter t u (0, 0) = axisPt (t 2)) := by
  simp [cornerBefore, tipBefore, cornerAfter, tipAfter, apexAt]

/-- The corner before `t` moves continuously. -/
private theorem continuous_cornerBefore : Continuous (cornerBefore t u) := by
  unfold cornerBefore
  fun_prop

/-- The apex before `t` moves continuously. -/
private theorem continuous_tipBefore : Continuous (tipBefore t u) :=
  continuous_apexAt (g := fun p => t - (p.1 / 2) • u) (by fun_prop)

/-- The corner after `t` moves continuously. -/
private theorem continuous_cornerAfter : Continuous (cornerAfter t u) := by
  unfold cornerAfter
  fun_prop

/-- The apex after `t` moves continuously. -/
private theorem continuous_tipAfter : Continuous (tipAfter t u) :=
  continuous_apexAt (g := fun p => t + (p.1 / 2) • u) (by fun_prop)

/-- The corner before `t` follows `Y` counterclockwise and transversely. -/
private theorem eventually_cornerBefore_pos (hpos : 0 < cross2 Y t)
    (hI : 0 < Knot.contactIncrement Y t) :
    ∀ᶠ p in sliverFilter, 0 < cross2 Y (cornerBefore t u p) ∧
      0 < Knot.contactIncrement Y (cornerBefore t u p) := by
  have hS : Continuous (cornerBefore t u) := continuous_cornerBefore
  have h0 := (sliver_limit t u).1.1
  have c1 : Continuous fun p => cross2 Y (cornerBefore t u p) :=
    continuous_cross2 continuous_const hS
  have c2 : Continuous fun p => Knot.contactIncrement Y (cornerBefore t u p) :=
    (((PiLp.continuous_apply 2 _ 2).comp hS).sub continuous_const).add c1
  exact sliverFilter_le_nhds
    ((c1.continuousAt.eventually (lt_mem_nhds (by simpa only [h0] using hpos))).and
      (c2.continuousAt.eventually (lt_mem_nhds (by simpa only [h0] using hI))))

/-- The corner after `t` precedes `Y` counterclockwise and transversely. -/
private theorem eventually_cornerAfter_pos (hpos : 0 < cross2 t Y)
    (hI : 0 < Knot.contactIncrement t Y) :
    ∀ᶠ p in sliverFilter, 0 < cross2 (cornerAfter t u p) Y ∧
      0 < Knot.contactIncrement (cornerAfter t u p) Y := by
  have hS : Continuous (cornerAfter t u) := continuous_cornerAfter
  have h0 := (sliver_limit t u).2.1
  have c1 : Continuous fun p => cross2 (cornerAfter t u p) Y :=
    continuous_cross2 hS continuous_const
  have c2 : Continuous fun p => Knot.contactIncrement (cornerAfter t u p) Y :=
    (continuous_const.sub ((PiLp.continuous_apply 2 _ 2).comp hS)).add c1
  exact sliverFilter_le_nhds
    ((c1.continuousAt.eventually (lt_mem_nhds (by simpa only [h0] using hpos))).and
      (c2.continuousAt.eventually (lt_mem_nhds (by simpa only [h0] using hI))))

/-- The cyclic permutations of the corners of a triangle. -/
private theorem mem_triangle_rotate {X Y Z x : R3} (h : x ∈ triangle X Y Z) :
    x ∈ triangle Y Z X := by
  obtain ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ := h
  exact ⟨b, c, a, hb, hc, ha, by linarith, by abel⟩

/-- **The sliver before `t` is on the near side of the contact plane at `t`.** -/
private theorem eq_of_mem_sliverBefore (hu : IsRising t u) {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2)
    (hI : 0 < Knot.contactIncrement Y t) {x : R3}
    (hx : x ∈ sliverSet (cornerBefore t u p) (tipBefore t u p) t Y)
    (h : 0 ≤ Knot.contactIncrement t x) : x = t := by
  obtain ⟨-, hIS, -, -, hIa⟩ := sliverBefore_spec hu hp
  rcases hx with hx | hx
  exacts [eq_of_mem_triangle_of_contactIncrement_nonneg hI hIS (mem_triangle_rotate hx) h,
    eq_of_mem_triangle_of_contactIncrement_nonneg hIa hIS (mem_triangle_rotate hx) h]

/-- **The sliver after `t` is on the far side of the contact plane at `t`.** -/
private theorem eq_of_mem_sliverAfter (hu : IsRising t u) {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2)
    (hI : 0 < Knot.contactIncrement t Y) {x : R3}
    (hx : x ∈ sliverSet (cornerAfter t u p) (tipAfter t u p) t Y)
    (h : Knot.contactIncrement t x ≤ 0) : x = t := by
  obtain ⟨-, hIS, -, hIa, -⟩ := sliverAfter_spec hu hp
  rcases hx with hx | hx
  exacts [eq_of_mem_triangle_of_contactIncrement_nonpos hI hIS (mem_triangle_rotate hx) h,
    eq_of_mem_triangle_of_contactIncrement_nonpos hIa hIS (mem_triangle_rotate hx) h]

/-- What meets the segment and the needle of a clear vertex in an edge of the link. -/
private theorem edge_meets (hW : W.Embedded) (hc : W.Clear t) {f : R3 × R3} (hf : f ∈ W.edges)
    {e : R3 × R3} (he : e ∈ W.edges) (hne : e ≠ f) :
    (∀ y ∈ needle t, y ∈ segment ℝ e.1 e.2 → y = t) ∧
      (∀ x ∈ segment ℝ f.1 f.2, x ∈ segment ℝ e.1 e.2 →
        (x = f.1 ∨ x = f.2) ∧ (x = e.1 ∨ x = e.2)) :=
  ⟨fun x hx hxe => hc x hx ⟨e, he, hxe⟩, fun x hx hxe =>
    (hW.inter e he f hf hne x hxe hx).symm⟩

/-- **The corner of a short sliver before a clear vertex can be inserted, and the tooth above
the new edge is free.** -/
private theorem eventually_free_before (hW : W.Admissible) {i : Fin n} {l : List R3}
    (hrot : (W i).IsRotated (Y :: t :: l)) (hpos : 0 < cross2 Y t) (hc : W.Clear t)
    (hu : IsRising t u) :
    ∀ᶠ p in sliverFilter, (0 < cross2 Y (cornerBefore t u p) ∧
        0 < Knot.contactIncrement Y (cornerBefore t u p)) ∧
      (cornerBefore t u p, t) ∉ W.edges ∧
      Embedded (Function.update W i (Y :: cornerBefore t u p :: t :: l)) ∧
      ∀ x ∈ triangle (cornerBefore t u p) t (tipBefore t u p),
        x ∈ carrier (Function.update W i (Y :: cornerBefore t u p :: t :: l)) →
          x ∈ segment ℝ (cornerBefore t u p) t := by
  have hQ := hW.embedded
  have hf : (Y, t) ∈ W.edges := mem_edges_of_isRotated hrot
  have hI : 0 < Knot.contactIncrement Y t := hW.transverse _ hf
  have hmeet : ∀ᶠ p in sliverFilter, ∀ e ∈ W.edges, e ≠ (Y, t) → ∀ x ∈ segment ℝ e.1 e.2,
      (x ∈ triangle (cornerBefore t u p) t Y → x = Y ∨ x = t) ∧
        (x ∈ triangle (cornerBefore t u p) t (tipBefore t u p) → x = t) := by
    rw [eventually_all_finite W.finite_edges]
    intro e he
    by_cases hne : e = (Y, t)
    · exact Eventually.of_forall fun p h => absurd hne h
    obtain ⟨hn, hs⟩ := edge_meets hQ hc hf he hne
    refine (eventually_meet_only_ends continuous_cornerBefore continuous_tipBefore
      (sliver_limit t u).1.1 (sliver_limit t u).1.2 (isClosed_segment e.1 e.2) hn
      (fun x hx hxe => (hs x (segment_symm ℝ t Y ▸ hx) hxe).1) (fun hte => ?_)
      fun hYe => ?_).mono fun p hp _ => hp
    · have he1 : e.1 = t := by
        rcases (hs t (right_mem_segment ℝ Y t) hte).2 with h | h
        · exact h.symm
        · exact absurd (Prod.ext (hQ.eq_of_edge_snd (A := t) (by rw [h]; exact he) hf) h.symm) hne
      filter_upwards [eventually_pos_params] with p hp x hxe hx
      exact eq_of_mem_sliverBefore hu hp hI hx
        (contactIncrement_nonneg_of_mem_segment (he1 ▸ hW.transverse e he).le (he1 ▸ hxe))
    · have he2 : e.2 = Y := by
        rcases (hs Y (left_mem_segment ℝ Y t) hYe).2 with h | h
        · exact absurd (Prod.ext h.symm (hQ.eq_of_edge_fst (A := Y) (by rw [h]; exact he) hf)) hne
        · exact h.symm
      filter_upwards [eventually_cornerBefore_pos (u := u) hpos hI] with p hp x hxe hx
      exact eq_of_mem_triangle_of_contactIncrement_nonpos hp.2 hI
        (mem_triangle_rotate (mem_triangle_rotate hx))
        (contactIncrement_nonpos_of_mem_segment (he2 ▸ hW.transverse e he).le (he2 ▸ hxe))
  filter_upwards [hmeet, eventually_pos_params, eventually_cornerBefore_pos (u := u) hpos hI]
    with p hmeet hp hYS
  obtain ⟨hneg, hIS, ⟨hca, hat⟩, hIca, hIat⟩ := sliverBefore_spec hu hp
  set S := cornerBefore t u p with hS
  set a := tipBefore t u p with ha
  have hline : ∀ r : ℝ, S ≠ Y + r • (t - Y) := by
    intro r h
    have h1 : cross2 t S = -(p.1 * cross2 t u) := by
      simp [hS, cornerBefore, cross2]
      ring
    have h2 : Knot.contactIncrement t S = -(p.1 * (u 2 + cross2 t u)) := by
      simp [hS, cornerBefore, Knot.contactIncrement, cross2]
      ring
    have h3 : cross2 t S = (r - 1) * cross2 Y t := by
      rw [h]
      simp [cross2]
      ring
    have h4 : Knot.contactIncrement t S = (r - 1) * Knot.contactIncrement Y t := by
      rw [h]
      simp [Knot.contactIncrement, cross2]
      ring
    have h5 : r - 1 < 0 := by
      by_contra h'
      nlinarith [mul_pos hp.1 hu.2, mul_nonneg (not_lt.1 h') hI.le]
    nlinarith [mul_neg_of_pos_of_neg hp.1 hu.1, mul_neg_of_neg_of_pos h5 hpos]
  -- the corner
  have hT₁ : ∀ x ∈ triangle Y t S, x ∈ W.carrier → x ∈ segment ℝ Y t := by
    rintro x hx ⟨e, he, hxe⟩
    by_cases hne : e = (Y, t)
    · subst hne; exact hxe
    rcases (hmeet e he hne x hxe).1 (mem_triangle_swap₁₃ hx) with rfl | rfl
    exacts [left_mem_segment ℝ x t, right_mem_segment ℝ Y x]
  set W' : PolyLink n := Function.update W i (Y :: S :: t :: l) with hW'
  have hW'e : W'.Embedded := hQ.insert_of_triangle hrot hline hT₁
  have hW'r : (W' i).IsRotated ([Y] ++ S :: t :: l) := by
    rw [hW', Function.update_self]
    exact List.IsRotated.refl _
  -- the apex
  have hT₂ : ∀ x ∈ triangle S t a, x ∈ W'.carrier → x ∈ segment ℝ S t := by
    rintro x hx ⟨e, he, hxe⟩
    rcases (mem_edges_insert hQ hrot S).1 he with rfl | rfl | ⟨he', hne⟩
    · rw [eq_of_mem_triangle_of_contactIncrement_nonpos hIS hIca hx
        (contactIncrement_nonpos_of_mem_segment hYS.2.le hxe)]
      exact left_mem_segment ℝ S t
    · exact hxe
    · rw [(hmeet e he' hne x hxe).2 hx]
      exact right_mem_segment ℝ S t
  refine ⟨hYS, fun h => ?_, hW'e, hT₂⟩
  obtain ⟨r, -, -, hr⟩ := mem_segment_iff.1 (hT₁ S
    (segment_left_subset_triangle Y t S (right_mem_segment ℝ Y S))
    (left_mem_carrier (e := (S, t)) h))
  exact hline r hr

/-- **Short slivers before a clear vertex give admissible links.** -/
private theorem eventually_isSliverData_before (hW : W.Admissible) {i : Fin n} {l : List R3}
    (hrot : (W i).IsRotated (Y :: t :: l)) (hpos : 0 < cross2 Y t) (hc : W.Clear t)
    (hu : IsRising t u) :
    ∀ᶠ p in sliverFilter, IsSliverData W
      (Function.update W i (Y :: (sliverBefore p.2 p.1 t u ++ t :: l))) (Y, t)
      {(Y, cornerBefore t u p), (cornerBefore t u p, tipBefore t u p), (tipBefore t u p, t)}
      (sliverSet (cornerBefore t u p) (tipBefore t u p) t Y) := by
  have hQ := hW.embedded
  filter_upwards [eventually_free_before hW hrot hpos hc hu, eventually_pos_params]
    with p ⟨hYS, hSt, hW'e, hT₂⟩ hp
  obtain ⟨hneg, hIS, ⟨hca, hat⟩, hIca, hIat⟩ := sliverBefore_spec hu hp
  set S := cornerBefore t u p with hS
  set a := tipBefore t u p with ha
  set W' : PolyLink n := Function.update W i (Y :: S :: t :: l) with hW'
  have hW'r : (W' i).IsRotated ([Y] ++ S :: t :: l) := by
    rw [hW', Function.update_self]
    exact List.IsRotated.refl _
  have hX : Function.update W i (Y :: (sliverBefore p.2 p.1 t u ++ t :: l)) =
      Function.update W' i ([Y] ++ S :: a :: t :: l) := by
    rw [hW', Function.update_idem]
    simp [sliverBefore, hS, ha, cornerBefore, tipBefore]
  rw [hX]
  refine IsSliverData.of_edges hW (hW'e.insert_mid_of_triangle hW'r
    (ne_line_of_cross2 hneg.le hca hat) hT₂) hpos ?_ ?_
  · rw [edges_insert_mid hW'e hW'r a]
    ext e
    simp only [hW', mem_union, mem_insert_iff, mem_singleton_iff, Set.mem_sdiff,
      mem_edges_insert hQ hrot S]
    have h1 : (Y, S) ≠ (S, t) := fun h => by
      rw [(Prod.mk.inj h).1, cross2_self] at hYS
      exact lt_irrefl _ hYS.1
    have h2 : e ∈ W.edges → e ≠ (S, t) := fun h he => hSt (he ▸ h)
    constructor
    · rintro ((rfl | rfl) | ⟨(rfl | rfl | h), hne⟩)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inl (Or.inl rfl)
      · exact absurd rfl hne
      · exact Or.inr h
    · rintro ((rfl | rfl | rfl) | h)
      · exact Or.inr ⟨Or.inl rfl, h1⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨Or.inr (Or.inr h), h2 h.1⟩
  · rintro e (rfl | rfl | rfl)
    · exact ⟨hYS.1, hYS.2, fun x hx =>
        Or.inl (segment_left_subset_triangle S t Y (segment_symm ℝ Y S ▸ hx))⟩
    · exact ⟨hca, hIca, fun x hx => Or.inr (segment_left_subset_triangle S t a hx)⟩
    · exact ⟨hat, hIat, fun x hx => Or.inr (segment_right_subset_triangle S t a hx)⟩

/-- **The teeth of a step stay off short slivers before a clear vertex.** -/
private theorem eventually_sep_before (hW : W.Admissible) {i : Fin n} {l : List R3}
    (hrot : (W i).IsRotated (Y :: t :: l)) (hpos : 0 < cross2 Y t) (hu : IsRising t u)
    (hAB : (A, B) ∈ W.negEdges) {ts : List (R3 × ℝ)} {D : R3}
    (hs : IsTransSawtooth W A B ts D)
    (hn : ∀ T ∈ sawTeeth A B A ts D, ∀ x ∈ needle t, x ∈ triangle T.1 T.2.2 T.2.1 → x = t) :
    ∀ᶠ p in sliverFilter, ∀ T ∈ sawTeeth A B A ts D, ∀ x ∈ triangle T.1 T.2.2 T.2.1,
      x ∈ sliverSet (cornerBefore t u p) (tipBefore t u p) t Y → x ∈ W.carrier := by
  have hQ := hW.embedded
  have hf : (Y, t) ∈ W.edges := mem_edges_of_isRotated hrot
  have hI : 0 < Knot.contactIncrement Y t := hW.transverse _ hf
  have hIAB : 0 < Knot.contactIncrement A B := hW.transverse _ hAB.1
  have hne : (A, B) ≠ (Y, t) := fun h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact absurd hpos (not_lt.2 hAB.2.le)
  refine (eventually_all_finite (sawTeeth A B A ts D).finite_toSet).2 fun T hT => ?_
  have hend : ∀ x ∈ segment ℝ t Y, x ∈ triangle T.1 T.2.2 T.2.1 →
      (x = Y ∨ x = t) ∧ (x = A ∨ x = B) := fun x hx hxT => by
    have hxAB := base_subset hs hT
      (hs.isSawtooth.free T hT x hxT ⟨(Y, t), hf, segment_symm ℝ t Y ▸ hx⟩)
    exact (hQ.inter _ hAB.1 _ hf hne x hxAB (segment_symm ℝ t Y ▸ hx)).symm
  refine (eventually_meet_only_ends continuous_cornerBefore continuous_tipBefore
    (sliver_limit t u).1.1 (sliver_limit t u).1.2 (isCompact_triangle _ _ _).isClosed (hn T hT)
    (fun x hx hxT => (hend x hx hxT).1) (fun htT => ?_) fun hYT => ?_).mono
      fun p hp x hx hxU => ?_
  · have hA : A = t := by
      rcases (hend t (left_mem_segment ℝ t Y) htT).2 with h | h
      · exact h.symm
      · exact absurd (Prod.ext (hQ.eq_of_edge_snd (A := t) (by rw [h]; exact hAB.1) hf) h.symm)
          hne
    filter_upwards [eventually_pos_params] with p hp x hxT hx
    exact eq_of_mem_sliverBefore hu hp hI hx (hA ▸ (tooth_ends hs hIAB hT hxT).1.1)
  · have hB : B = Y := by
      rcases (hend Y (right_mem_segment ℝ t Y) hYT).2 with h | h
      · exact absurd (Prod.ext h.symm (hQ.eq_of_edge_fst (A := Y) (by rw [h]; exact hAB.1) hf))
          hne
      · exact h.symm
    filter_upwards [eventually_cornerBefore_pos (u := u) hpos hI] with p hp x hxT hx
    exact eq_of_mem_triangle_of_contactIncrement_nonpos hp.2 hI
      (mem_triangle_rotate (mem_triangle_rotate hx)) (hB ▸ (tooth_ends hs hIAB hT hxT).2.1)
  · rcases hxU with h | h
    · rcases (hp x hx).1 h with rfl | rfl
      exacts [left_mem_carrier hf, right_mem_carrier hf]
    · rw [(hp x hx).2 h]
      exact right_mem_carrier hf

/-! ### The sliver after a vertex -/

/-- **Short slivers after a clear vertex give admissible links.** -/
private theorem eventually_isSliverData_after (hW : W.Admissible) {i : Fin n} {l : List R3}
    (hrot : (W i).IsRotated (t :: Y :: l)) (hpos : 0 < cross2 t Y) (hc : W.Clear t)
    (hu : IsRising t u) :
    ∀ᶠ p in sliverFilter, IsSliverData W
      (Function.update W i (t :: (sliverAfter p.2 p.1 t u ++ Y :: l))) (t, Y)
      {(t, tipAfter t u p), (tipAfter t u p, cornerAfter t u p), (cornerAfter t u p, Y)}
      (sliverSet (cornerAfter t u p) (tipAfter t u p) t Y) := by
  have hQ := hW.embedded
  have hf : (t, Y) ∈ W.edges := mem_edges_of_isRotated hrot
  have hI : 0 < Knot.contactIncrement t Y := hW.transverse _ hf
  have hmeet : ∀ᶠ p in sliverFilter, ∀ e ∈ W.edges, e ≠ (t, Y) → ∀ x ∈ segment ℝ e.1 e.2,
      (x ∈ triangle (cornerAfter t u p) t Y → x = Y ∨ x = t) ∧
        (x ∈ triangle (cornerAfter t u p) t (tipAfter t u p) → x = t) := by
    rw [eventually_all_finite W.finite_edges]
    intro e he
    by_cases hne : e = (t, Y)
    · exact Eventually.of_forall fun p h => absurd hne h
    obtain ⟨hn, hs⟩ := edge_meets hQ hc hf he hne
    refine (eventually_meet_only_ends continuous_cornerAfter continuous_tipAfter
      (sliver_limit t u).2.1 (sliver_limit t u).2.2 (isClosed_segment e.1 e.2) hn
      (fun x hx hxe => (hs x hx hxe).1.symm) (fun hte => ?_) fun hYe => ?_).mono fun p hp _ => hp
    · have he2 : e.2 = t := by
        rcases (hs t (left_mem_segment ℝ t Y) hte).2 with h | h
        · exact absurd (Prod.ext h.symm (hQ.eq_of_edge_fst (A := t) (by rw [h]; exact he) hf)) hne
        · exact h.symm
      filter_upwards [eventually_pos_params] with p hp x hxe hx
      exact eq_of_mem_sliverAfter hu hp hI hx
        (contactIncrement_nonpos_of_mem_segment (he2 ▸ hW.transverse e he).le (he2 ▸ hxe))
    · have he1 : e.1 = Y := by
        rcases (hs Y (right_mem_segment ℝ t Y) hYe).2 with h | h
        · exact h.symm
        · exact absurd (Prod.ext (hQ.eq_of_edge_snd (A := Y) (by rw [h]; exact he) hf) h.symm) hne
      filter_upwards [eventually_cornerAfter_pos (u := u) hpos hI] with p hp x hxe hx
      exact eq_of_mem_triangle_of_contactIncrement_nonneg hp.2 hI
        (mem_triangle_rotate (mem_triangle_rotate hx))
        (contactIncrement_nonneg_of_mem_segment (he1 ▸ hW.transverse e he).le (he1 ▸ hxe))
  filter_upwards [hmeet, eventually_pos_params, eventually_cornerAfter_pos (u := u) hpos hI]
    with p hmeet hp hYS
  obtain ⟨hneg, hIS, ⟨hca, hat⟩, hIca, hIat⟩ := sliverAfter_spec hu hp
  set S := cornerAfter t u p with hS
  set a := tipAfter t u p with ha
  have hline : ∀ r : ℝ, S ≠ t + r • (Y - t) := by
    intro r h
    have h3 : cross2 t S = r * cross2 t Y := by
      rw [h, cross2_line_right]
    have h4 : Knot.contactIncrement t S = r * Knot.contactIncrement t Y := by
      rw [h]
      simp [Knot.contactIncrement, cross2]
      ring
    have h5 : 0 < r := by
      by_contra h'
      nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h')) hI.le]
    nlinarith [mul_pos h5 hpos]
  -- the corner
  have hT₁ : ∀ x ∈ triangle t Y S, x ∈ W.carrier → x ∈ segment ℝ t Y := by
    rintro x hx ⟨e, he, hxe⟩
    by_cases hne : e = (t, Y)
    · subst hne; exact hxe
    rcases (hmeet e he hne x hxe).1 (mem_triangle_rotate (mem_triangle_rotate hx)) with rfl | rfl
    exacts [right_mem_segment ℝ t x, left_mem_segment ℝ x Y]
  set W' : PolyLink n := Function.update W i (t :: S :: Y :: l) with hW'
  have hW'e : W'.Embedded := hQ.insert_of_triangle hrot hline hT₁
  have hW'r : (W' i).IsRotated ([] ++ t :: S :: (Y :: l)) := by
    rw [hW', Function.update_self]
    exact List.IsRotated.refl _
  -- the apex
  have hT₂ : ∀ x ∈ triangle t S a, x ∈ W'.carrier → x ∈ segment ℝ t S := by
    rintro x hx ⟨e, he, hxe⟩
    rcases (mem_edges_insert hQ hrot S).1 he with rfl | rfl | ⟨he', hne⟩
    · exact hxe
    · rw [eq_of_mem_triangle_of_contactIncrement_nonneg hIS hIat (mem_triangle_swap₁₂ hx)
        (contactIncrement_nonneg_of_mem_segment hYS.2.le hxe)]
      exact right_mem_segment ℝ t S
    · rw [(hmeet e he' hne x hxe).2 (mem_triangle_swap₁₂ hx)]
      exact left_mem_segment ℝ t S
  have hX : Function.update W i (t :: (sliverAfter p.2 p.1 t u ++ Y :: l)) =
      Function.update W' i ([] ++ t :: a :: S :: (Y :: l)) := by
    rw [hW', Function.update_idem]
    simp [sliverAfter, hS, ha, cornerAfter, tipAfter]
  rw [hX]
  refine IsSliverData.of_edges hW (hW'e.insert_mid_of_triangle hW'r
    (ne_line_of_cross2 hneg.le hca hat) hT₂) hpos ?_ ?_
  · rw [edges_insert_mid hW'e hW'r a]
    ext e
    simp only [hW', mem_union, mem_insert_iff, mem_singleton_iff, Set.mem_sdiff,
      mem_edges_insert hQ hrot S]
    have h1 : (S, Y) ≠ (t, S) := fun h => by
      rw [(Prod.mk.inj h).2, cross2_self] at hYS
      exact lt_irrefl _ hYS.1
    have h2 : e ∈ W.edges → e ≠ (t, S) := fun h he => by
      have := hT₁ S (segment_left_subset_triangle t Y S (right_mem_segment ℝ t S))
        (right_mem_carrier (e := (t, S)) (he ▸ h))
      obtain ⟨r, -, -, hr⟩ := mem_segment_iff.1 this
      exact hline r hr
    constructor
    · rintro ((rfl | rfl) | ⟨(rfl | rfl | h), hne⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact absurd rfl hne
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inr h
    · rintro ((rfl | rfl | rfl) | h)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨Or.inr (Or.inl rfl), h1⟩
      · exact Or.inr ⟨Or.inr (Or.inr h), h2 h.1⟩
  · rintro e (rfl | rfl | rfl)
    · exact ⟨hca, hIca, fun x hx =>
        Or.inr (segment_right_subset_triangle S t a (segment_symm ℝ t a ▸ hx))⟩
    · exact ⟨hat, hIat, fun x hx =>
        Or.inr (segment_left_subset_triangle S t a (segment_symm ℝ a S ▸ hx))⟩
    · exact ⟨hYS.1, hYS.2, fun x hx => Or.inl (segment_left_subset_triangle S t Y hx)⟩

/-- **The teeth of a step stay off short slivers after a clear vertex.** -/
private theorem eventually_sep_after (hW : W.Admissible) {i : Fin n} {l : List R3}
    (hrot : (W i).IsRotated (t :: Y :: l)) (hpos : 0 < cross2 t Y) (hu : IsRising t u)
    (hAB : (A, B) ∈ W.negEdges) {ts : List (R3 × ℝ)} {D : R3}
    (hs : IsTransSawtooth W A B ts D)
    (hn : ∀ T ∈ sawTeeth A B A ts D, ∀ x ∈ needle t, x ∈ triangle T.1 T.2.2 T.2.1 → x = t) :
    ∀ᶠ p in sliverFilter, ∀ T ∈ sawTeeth A B A ts D, ∀ x ∈ triangle T.1 T.2.2 T.2.1,
      x ∈ sliverSet (cornerAfter t u p) (tipAfter t u p) t Y → x ∈ W.carrier := by
  have hQ := hW.embedded
  have hf : (t, Y) ∈ W.edges := mem_edges_of_isRotated hrot
  have hI : 0 < Knot.contactIncrement t Y := hW.transverse _ hf
  have hIAB : 0 < Knot.contactIncrement A B := hW.transverse _ hAB.1
  have hne : (A, B) ≠ (t, Y) := fun h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact absurd hpos (not_lt.2 hAB.2.le)
  refine (eventually_all_finite (sawTeeth A B A ts D).finite_toSet).2 fun T hT => ?_
  have hend : ∀ x ∈ segment ℝ t Y, x ∈ triangle T.1 T.2.2 T.2.1 →
      (x = t ∨ x = Y) ∧ (x = A ∨ x = B) := fun x hx hxT => by
    have hxAB := base_subset hs hT (hs.isSawtooth.free T hT x hxT ⟨(t, Y), hf, hx⟩)
    exact (hQ.inter _ hAB.1 _ hf hne x hxAB hx).symm
  refine (eventually_meet_only_ends continuous_cornerAfter continuous_tipAfter
    (sliver_limit t u).2.1 (sliver_limit t u).2.2 (isCompact_triangle _ _ _).isClosed (hn T hT)
    (fun x hx hxT => (hend x hx hxT).1.symm) (fun htT => ?_) fun hYT => ?_).mono
      fun p hp x hx hxU => ?_
  · have hB : B = t := by
      rcases (hend t (left_mem_segment ℝ t Y) htT).2 with h | h
      · exact absurd (Prod.ext h.symm (hQ.eq_of_edge_fst (A := t) (by rw [h]; exact hAB.1) hf))
          hne
      · exact h.symm
    filter_upwards [eventually_pos_params] with p hp x hxT hx
    exact eq_of_mem_sliverAfter hu hp hI hx (hB ▸ (tooth_ends hs hIAB hT hxT).2.1)
  · have hA : A = Y := by
      rcases (hend Y (right_mem_segment ℝ t Y) hYT).2 with h | h
      · exact h.symm
      · exact absurd (Prod.ext (hQ.eq_of_edge_snd (A := Y) (by rw [h]; exact hAB.1) hf) h.symm)
          hne
    filter_upwards [eventually_cornerAfter_pos (u := u) hpos hI] with p hp x hxT hx
    exact eq_of_mem_triangle_of_contactIncrement_nonneg hp.2 hI
      (mem_triangle_rotate (mem_triangle_rotate hx)) (hA ▸ (tooth_ends hs hIAB hT hxT).1.1)
  · rcases hxU with h | h
    · rcases (hp x hx).1 h with rfl | rfl
      exacts [right_mem_carrier hf, left_mem_carrier hf]
    · rw [(hp x hx).2 h]
      exact left_mem_carrier hf

/-! ### The induction -/

/-- Slivers with the properties established above keep the transverse class: induction on the
number of negative edges. -/
private theorem tSameClass_of_isSliverData {E : PolyLink n → PolyLink n → Prop}
    (hE : TMarkovRel E) {f : R3 × R3} (hf : 0 < cross2 f.1 f.2) {mid : ℝ × ℝ → List R3}
    {P : ℝ × ℝ → Set (R3 × R3)} {U : ℝ × ℝ → Set R3}
    (hins : ∀ {W : PolyLink n} {i : Fin n} {l : List R3}, W.Admissible →
      (W i).IsRotated (f.1 :: f.2 :: l) → W.Clear t → ∀ᶠ p in sliverFilter,
        IsSliverData W (Function.update W i (f.1 :: (mid p ++ f.2 :: l))) f (P p) (U p))
    (hsep : ∀ {W : PolyLink n} {i : Fin n} {l : List R3} {A B : R3} {ts : List (R3 × ℝ)}
      {D : R3}, W.Admissible → (W i).IsRotated (f.1 :: f.2 :: l) → (A, B) ∈ W.negEdges →
      IsTransSawtooth W A B ts D →
      (∀ T ∈ sawTeeth A B A ts D, ∀ x ∈ needle t, x ∈ triangle T.1 T.2.2 T.2.1 → x = t) →
      ∀ᶠ p in sliverFilter, ∀ T ∈ sawTeeth A B A ts D, ∀ x ∈ triangle T.1 T.2.2 T.2.1,
        x ∈ U p → x ∈ W.carrier)
    (hbase : ∀ {W : PolyLink n} {i : Fin n} {l : List R3}, W.Braided →
      (W i).IsRotated (f.1 :: f.2 :: l) → W.Clear t →
      ∀ᶠ p in sliverFilter, E W (Function.update W i (f.1 :: (mid p ++ f.2 :: l))))
    {W : PolyLink n} (hW : W.Admissible) {i : Fin n} {l : List R3}
    (hrot : (W i).IsRotated (f.1 :: f.2 :: l)) (hc : W.Clear t) :
    ∀ᶠ p in sliverFilter, Admissible (Function.update W i (f.1 :: (mid p ++ f.2 :: l))) ∧
      TSameClass E W (Function.update W i (f.1 :: (mid p ++ f.2 :: l))) := by
  induction hm : W.negEdges.ncard generalizing W i l with
  | zero =>
    have hempty := (ncard_eq_zero W.finite_negEdges).1 hm
    have hWp : W.Positive := (negEdges_eq_empty_iff hW.axisGeneric).1 hempty
    filter_upwards [hins hW hrot hc, hbase ⟨hW.embedded, hWp, hW.transverse⟩ hrot hc]
      with p hp hE'
    refine ⟨hp.admissible, W, _, hWp.tResolves, Positive.tResolves ?_, hE'⟩
    rw [← negEdges_eq_empty_iff hp.admissible.axisGeneric,
      negEdges_eq_of_path hp.edges_eq hp.pos hf, hempty]
  | succ m ih =>
    obtain ⟨rank, hrank⟩ := hW.acyclic
    have hne : W.negEdges.Nonempty := nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨⟨A, B⟩, hU, hmin⟩ := W.finite_negEdges.exists_minimalFor rank _ hne
    have hun : W.Unshaded (A, B) := fun V hV hs =>
      (hrank _ hU V hV hs).not_ge (hmin hV (hrank _ hU V hV hs).le)
    obtain ⟨j, l', hrot'⟩ := hW.embedded.exists_isRotated hU.1
    obtain ⟨ts, D, hs, -, hclear⟩ := exists_isTransSawtooth hW.embedded hW.transverse
      hW.axisGeneric hU.1 hU.2 hun ∅ (by simp) {t} (by simpa using hc)
    have hn : ∀ T ∈ sawTeeth A B A ts D, ∀ x ∈ needle t,
        x ∈ triangle T.1 T.2.2 T.2.1 → x = t := hclear t (Finset.mem_singleton_self t)
    set W₁ : PolyLink n := Function.update W j (A :: (sawInner A B ts D ++ B :: l')) with hW₁
    have hstep : W.TStep W₁ := ⟨j, A, B, l', ts, D, hrot', hU.2, hs, hun, rfl⟩
    have hW₁a := hstep.admissible hW
    have hfne : f ≠ (A, B) := fun h => by
      subst h
      exact absurd hf (not_lt.2 hU.2.le)
    obtain ⟨i₁, l₁, hrot₁⟩ := hW₁a.embedded.exists_isRotated (A := f.1) (B := f.2)
      (by rw [hW₁, hs.isSawtooth.edges_update hW.embedded hrot' hU.2]
          exact Or.inr ⟨mem_edges_of_isRotated hrot, hfne⟩)
    have hc₁ : W₁.Clear t := by
      rintro x hx ⟨e, he, hxe⟩
      rw [hW₁, hs.isSawtooth.edges_update hW.embedded hrot' hU.2] at he
      rcases he with ⟨T, hT, rfl | rfl⟩ | he
      · exact hn T hT x hx (segment_left_subset_triangle _ _ _ hxe)
      · exact hn T hT x hx (segment_right_subset_triangle _ _ _ hxe)
      · exact hc x hx ⟨e, he.1, hxe⟩
    filter_upwards [hins hW hrot hc, hins hW₁a hrot₁ hc₁, hsep hW hrot hU hs hn,
      ih hW₁a hrot₁ hc₁ (by
        have := TStep.ncard_negEdges hstep hW.embedded
        omega)] with p hX hX₁ hsp hclass
    obtain ⟨V, hV, hVrot⟩ := hX.exists_step hW hrot' hU.2 hs hun rfl hX₁
      (mem_edges_of_isRotated hrot) hf hsp (fun k v hv => mem_update_mid hrot _ hv)
      (fun k v hv => mem_update_mid hrot₁ _ hv)
    obtain ⟨-, R, R', hR, hR', hEE⟩ := hclass
    obtain ⟨R₀, hR₀, hrot₀⟩ := hVrot.symm.tResolves hR'
    exact ⟨hX.admissible, R, R₀, hR.head hstep, hR₀.head hV,
      hE.trans hEE (hE.rot (hR'.braided hX₁.admissible) hrot₀)⟩

/-- **A short and thin sliver before a clear vertex keeps the transverse class.** -/
theorem tSameClass_sliverBefore {E : PolyLink n → PolyLink n → Prop} (hE : TMarkovRel E)
    (hW : W.Admissible) {i : Fin n} {l : List R3} (hrot : (W i).IsRotated (Y :: t :: l))
    (hpos : 0 < cross2 Y t) (hY : Y 2 < t 2) (hc : W.Clear t) (hu : IsRising t u) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      Admissible (Function.update W i (Y :: (sliverBefore η δ t u ++ t :: l))) ∧
        TSameClass E W (Function.update W i (Y :: (sliverBefore η δ t u ++ t :: l))) :=
  eventually_curry_iff.1 <| tSameClass_of_isSliverData (f := (Y, t))
    (mid := fun p => sliverBefore p.2 p.1 t u) hE hpos
    (fun hW hrot hc => eventually_isSliverData_before hW hrot hpos hc hu)
    (fun hW hrot hAB hs hn => eventually_sep_before hW hrot hpos hu hAB hs hn)
    (fun hW hrot hc => eventually_curry_iff.2 (hE.stabBefore hW hrot hY hc hu)) hW hrot hc

/-- **A short and thin sliver after a clear vertex keeps the transverse class.** -/
theorem tSameClass_sliverAfter {E : PolyLink n → PolyLink n → Prop} (hE : TMarkovRel E)
    (hW : W.Admissible) {i : Fin n} {l : List R3} (hrot : (W i).IsRotated (t :: Y :: l))
    (hpos : 0 < cross2 t Y) (hY : t 2 < Y 2) (hc : W.Clear t) (hu : IsRising t u) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      Admissible (Function.update W i (t :: (sliverAfter η δ t u ++ Y :: l))) ∧
        TSameClass E W (Function.update W i (t :: (sliverAfter η δ t u ++ Y :: l))) :=
  eventually_curry_iff.1 <| tSameClass_of_isSliverData (f := (t, Y))
    (mid := fun p => sliverAfter p.2 p.1 t u) hE hpos
    (fun hW hrot hc => eventually_isSliverData_after hW hrot hpos hc hu)
    (fun hW hrot hAB hs hn => eventually_sep_after hW hrot hpos hu hAB hs hn)
    (fun hW hrot hc => eventually_curry_iff.2 (hE.stabAfter hW hrot hY hc hu)) hW hrot hc

/-! ### A short edge before a clear vertex -/

/-- The point at the parameter `a` of the needle of `t - r • u`. -/
private def needlePt (t u : R3) (r a : ℝ) : R3 :=
  AffineMap.lineMap (t - r • u) (axisPt ((t - r • u) 2)) a

/-- **A short edge before a clear vertex is unshaded.** -/
private theorem eventually_unshaded_before {Q : PolyLink n} (hQ : Q.Admissible) {i : Fin n}
    {l : List R3} (hrot : (Q i).IsRotated (Y :: t :: l)) (hpos : 0 < cross2 Y t) (hc : Q.Clear t)
    (hu : IsRising t u) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Q.Unshaded (t - δ • u, t) := by
  have hf : (Y, t) ∈ Q.edges := mem_edges_of_isRotated hrot
  have htof : t 0 ≠ 0 ∨ t 1 ≠ 0 := by
    by_contra! h
    simp [cross2, h.1, h.2] at hpos
  have hu2 : 0 < u 2 := by
    obtain ⟨h1, h2⟩ := hu
    linarith
  rw [show (∀ᶠ δ in 𝓝[>] (0 : ℝ), Q.Unshaded (t - δ • u, t)) ↔ ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∀ V ∈ Q.negEdges, ¬ Shades V (t - δ • u, t) from Iff.rfl,
    eventually_all_finite Q.finite_negEdges]
  rintro V ⟨hV, hneg⟩
  -- the needles of the points just before `t` miss the edge
  have key : ∀ᶠ r in 𝓝 (0 : ℝ), 0 ≤ r → ∀ a ∈ Icc (0 : ℝ) 1,
      needlePt t u r a ∈ segment ℝ V.1 V.2 → r = 0 := by
    by_cases hVt : t ∈ segment ℝ V.1 V.2
    · obtain ⟨hV', hf'⟩ := hQ.embedded.inter V hV (Y, t) hf
        (fun h => by subst h; exact absurd hneg (not_lt.2 hpos.le)) t hVt
        (right_mem_segment ℝ Y t)
      have h1 : V.1 = t := by
        rcases hV' with h | h
        · exact h.symm
        · have := hQ.embedded.eq_of_edge_snd (A := t) (B := V.1) (by rw [h]; exact hV) hf
          exact absurd (show cross2 Y t < 0 by rwa [← this, h]) (not_lt.2 hpos.le)
      filter_upwards with r hr a ha hx
      by_contra hr0
      have hx' := contactIncrement_nonneg_of_mem_segment (h1 ▸ hQ.transverse V hV).le (h1 ▸ hx)
      rw [needlePt, contactIncrement_lineMap] at hx'
      have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      have e1 : Knot.contactIncrement t (t - r • u) = -(r * (u 2 + cross2 t u)) := by
        simp [Knot.contactIncrement, cross2]
        ring
      have e2 : Knot.contactIncrement t (axisPt ((t - r • u) 2)) = -(r * u 2) := by
        simp [Knot.contactIncrement, cross2]
      rw [e1, e2] at hx'
      rcases lt_or_eq_of_le ha.2 with ha1 | rfl
      · nlinarith [mul_pos (sub_pos.2 ha1) (mul_pos hrp hu.2),
          mul_nonneg ha.1 (mul_pos hrp hu2).le]
      · nlinarith [mul_pos hrp hu2]
    · have hcont : Continuous (Function.uncurry (needlePt t u)) := by
        unfold needlePt Function.uncurry
        have := continuous_axisPt_height
        simp only [AffineMap.lineMap_apply_module]
        fun_prop
      have h0 : ∀ a ∈ Icc (0 : ℝ) 1, ∀ᶠ z in 𝓝 ((0 : ℝ), a),
          Function.uncurry (needlePt t u) z ∉ segment ℝ V.1 V.2 := by
        intro a ha
        refine hcont.continuousAt.eventually ((isClosed_segment V.1 V.2).isOpen_compl.mem_nhds ?_)
        intro hx
        have hn : needlePt t u 0 a ∈ needle t := by
          simp only [needlePt, zero_smul, sub_zero, needle]
          exact lineMap_mem_segment ℝ _ _ ha
        exact hVt (hc _ hn ⟨V, hV, hx⟩ ▸ hx)
      filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually
        (P := fun r a => needlePt t u r a ∉ segment ℝ V.1 V.2) h0] with r hr _ a ha hx
      exact absurd hx (hr a ha)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 key
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
  rintro ⟨τ, hτ, σ, hσ, x, hx, hco⟩
  set r := (1 - τ) * δ with hr
  have hp : (AffineMap.lineMap (t - δ • u) t τ : R3) = t - r • u := by
    simp only [hr, AffineMap.lineMap_apply_module]
    module
  rw [hp] at hco
  have hx' : x = needlePt t u r (1 - σ) := by
    obtain ⟨h2, h0, h1⟩ := hco
    ext k
    fin_cases k <;>
      simp only [needlePt, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, axisPt_zero, axisPt_one, axisPt_two]
    · rw [h0]; ring
    · rw [h1]; ring
    · rw [h2]; ring
  have hr0 : 0 ≤ r := mul_nonneg (sub_nonneg.2 hτ.2) hδ.1.le
  have hrz : r = 0 := hball (y := r) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr0]
    nlinarith [hτ.1, hδ.1, hδ.2]) hr0 (1 - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ (hx' ▸ hx)
  rw [hrz, zero_smul, sub_zero] at hco
  have hxn : x ∈ needle t := by
    rw [hx', hrz, needlePt, zero_smul, sub_zero]
    exact lineMap_mem_segment ℝ _ _ ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  rw [hc x hxn ⟨V, hV, hx⟩] at hco
  exact not_coincides_self htof hσ.2 hco

/-- **A short rising edge before a clear vertex keeps the transverse class.** -/
theorem tSameClass_insert_before {E : PolyLink n → PolyLink n → Prop} (hE : TMarkovRel E)
    {Q : PolyLink n} (hQ : Q.Admissible) {i : Fin n} {l : List R3}
    (hrot : (Q i).IsRotated (Y :: t :: l)) (hpos : 0 < cross2 Y t) (hY : Y 2 < t 2)
    (hc : Q.Clear t) (hu : IsRising t u) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Admissible (Function.update Q i (Y :: (t - δ • u) :: t :: l)) ∧
      TSameClass E Q (Function.update Q i (Y :: (t - δ • u) :: t :: l)) := by
  filter_upwards [eventually_curry_iff.1 (eventually_free_before hQ hrot hpos hc hu),
    tSameClass_sliverBefore hE hQ hrot hpos hY hc hu,
    eventually_unshaded_before hQ hrot hpos hc hu, self_mem_nhdsWithin]
    with δ hfree hclass hun hδ
  obtain ⟨η, ⟨⟨hYS, -, hemb, hT⟩, hadm, R, R', hR, hR', hEE⟩, hη⟩ :=
    ((hfree.and hclass).and self_mem_nhdsWithin).exists
  obtain ⟨hneg, hI, hturn, hcon⟩ := sliverBefore_spec (p := (δ, η)) hu ⟨hδ, hη⟩
  simp only [cornerBefore] at hYS hemb hT hneg hI hturn hcon
  set S := t - δ • u with hS
  set D := tipBefore t u (δ, η) with hD
  set Q' : PolyLink n := Function.update Q i (Y :: S :: t :: l) with hQ'
  have hedge : ∀ e ∈ Q'.edges, e = (Y, S) ∨ e = (S, t) ∨ e ∈ Q.edges := fun e he =>
    ((mem_edges_insert hQ.embedded hrot S).1 he).imp id fun h => h.imp id And.left
  have hnegs : ∀ e ∈ Q'.negEdges, e = (S, t) ∨ e ∈ Q.negEdges := by
    rintro e ⟨he, hlt⟩
    rcases hedge e he with rfl | rfl | h
    exacts [absurd hlt (not_lt.2 hYS.1.le), Or.inl rfl, Or.inr ⟨h, hlt⟩]
  have hun' : Q'.Unshaded (S, t) := by
    intro V hV
    rcases hnegs V hV with rfl | h
    exacts [not_shades_self hneg.ne (height_lt_of_clockwise hI hneg.le), hun V h]
  have hadm' : Q'.Admissible := by
    refine ⟨hemb, fun e he => ?_, fun e he => ?_, ?_⟩
    · rcases hedge e he with rfl | rfl | h
      exacts [hYS.2, hI, hQ.transverse e h]
    · rcases hedge e he with rfl | rfl | h
      exacts [hYS.1.ne', hneg.ne, hQ.axisGeneric e h]
    · obtain ⟨rank, hrank⟩ := hQ.acyclic
      obtain ⟨m, hm⟩ := (Q.finite_negEdges.image rank).bddBelow
      classical
      refine ⟨Function.update rank (S, t) (m - 1), fun U hU V hV hs => ?_⟩
      have hU' : U ≠ (S, t) := fun h => hun' V hV (h ▸ hs)
      have hUQ := (hnegs U hU).resolve_left hU'
      rw [Function.update_of_ne hU']
      by_cases hV' : V = (S, t)
      · rw [hV', Function.update_self]
        linarith [hm (mem_image_of_mem rank hUQ)]
      · rw [Function.update_of_ne hV']
        exact hrank U hUQ V ((hnegs V hV).resolve_left hV') hs
  have hrot' : (Q' i).IsRotated (S :: t :: (l ++ [Y])) := by
    rw [hQ', Function.update_self]
    exact ⟨1, by simp⟩
  have hs : IsTransSawtooth Q' S t [] D :=
    ⟨⟨by simp, by simp, by simpa [sawTeeth] using hturn, by simpa [sawTeeth] using hT,
      by simp [sawTeeth]⟩, by simpa [sawTeeth] using hcon⟩
  have hstep : Q'.TStep (Function.update Q' i (S :: (sawInner S t [] D ++ t :: (l ++ [Y])))) :=
    ⟨i, S, t, l ++ [Y], [], D, hrot', hneg, hs, hun', rfl⟩
  have hWp : Rot (Function.update Q i (Y :: (sliverBefore η δ t u ++ t :: l)))
      (Function.update Q' i (S :: (sawInner S t [] D ++ t :: (l ++ [Y])))) := by
    intro k
    by_cases hk : k = i
    · subst hk
      simp only [Function.update_self]
      exact ⟨1, by simp [sliverBefore, sawInner, hS, hD, tipBefore]⟩
    · simp only [hQ', Function.update_of_ne hk]
      exact List.IsRotated.refl _
  obtain ⟨R₀, hR₀, hrot₀⟩ := hWp.tResolves hR'
  exact ⟨hadm', R, R₀, hR, hR₀.head hstep, hE.trans hEE (hE.rot (hR'.braided hadm) hrot₀)⟩

end PolyLink
