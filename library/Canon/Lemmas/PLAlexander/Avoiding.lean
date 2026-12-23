/-
Alexander's braiding argument for polygonal links, away from a compact set.
-/
import Canon.Lemmas.PLAlexander.MapVertices

/-!
# Alexander's braiding argument away from a compact set

Let `Q` be a compact set of 3-space no point of which lies on a vertical line through a clockwise
edge of an embedded polygonal link `P` in general position.  Then `P` can be braided by moves on
clockwise edges whose triangles do not meet `Q` (`PolyLink.exists_braided_avoiding`): the
counterclockwise edges of `P` are kept, every new edge misses `Q`, and the new link is again in
general position.

* `PolyLink.exists_height_compact`: a triangle over an edge with a high apex misses a compact set
  that has no point on a vertical line through the edge.
* `PolyLink.exists_triangle_move_avoiding`: the triangle move that makes a clockwise edge
  counterclockwise, with a triangle that misses the compact set.
* `PolyLink.exists_moves_edge_avoiding`: removal of one clockwise edge by such moves.
* `PolyLink.exists_braided_avoiding`: the braiding argument.
-/

namespace PolyLink

variable {n : ℕ}

/-- **Key lemma for a compact set.**  Let `Q` be a compact set no point of which lies on a
vertical line through a point of the segment `A B`.  Then for every apex at height `σ * H`, `H`
large, over the projection of `C₀`, the triangle `A B C` does not meet `Q`. -/
theorem exists_height_compact {A B C₀ : R3} (hΔ : area2 A B C₀ ≠ 0) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {Q : Set R3} (hQ : IsCompact Q)
    (hQAB : ∀ x ∈ segment ℝ A B, ∀ q ∈ Q, ¬ SameProj x q) :
    ∃ H₀ : ℝ, ∀ H, H₀ ≤ H → ∀ x ∈ triangle A B (withHeight C₀ (σ * H)), x ∉ Q := by
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσabs : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  set Δ := area2 A B C₀ with hΔdef
  -- the barycentric coordinates of the projection of a point
  set a : R3 → ℝ := fun q => area2 q B C₀ / Δ with ha
  set b : R3 → ℝ := fun q => area2 A q C₀ / Δ with hb
  set c : R3 → ℝ := fun q => area2 A B q / Δ with hc
  have habc : ∀ q, a q + b q + c q = 1 := by
    intro q
    simp only [ha, hb, hc]
    rw [← add_div, ← add_div, div_eq_one_iff_eq hΔ, hΔdef]
    simp only [area2]; ring
  have hca : Continuous a := by
    simp only [ha, area2]; fun_prop
  have hcb : Continuous b := by
    simp only [hb, area2]; fun_prop
  have hcc : Continuous c := by
    simp only [hc, area2]; fun_prop
  -- the part of `Q` over the projected triangle
  set Q' : Set R3 := Q ∩ {q | 0 ≤ a q ∧ 0 ≤ b q ∧ 0 ≤ c q} with hQ'
  have hQ'c : IsCompact Q' :=
    hQ.inter_right ((isClosed_le continuous_const hca).inter
      ((isClosed_le continuous_const hcb).inter (isClosed_le continuous_const hcc)))
  -- there the coordinate with respect to the apex is positive
  have hpos : ∀ q ∈ Q', 0 < c q := by
    rintro q ⟨hqQ, haq, hbq, hcq⟩
    rcases hcq.lt_or_eq with h | hzero
    · exact h
    · exfalso
      have hab1 : a q + b q = 1 := by have := habc q; linarith
      set x : R3 := a q • A + b q • B with hx
      have hxseg : x ∈ segment ℝ A B := ⟨a q, b q, haq, hbq, hab1, rfl⟩
      have hx_coord : ∀ i, x i = a q * A i + b q * B i := fun i => by rw [hx]; simp
      have hc0 : area2 A B q = 0 := by
        have : c q = 0 := hzero.symm
        simp only [hc] at this
        exact (div_eq_zero_iff.1 this).resolve_right hΔ
      refine hQAB x hxseg q hqQ ⟨?_, ?_⟩
      · rw [hx_coord 0]
        simp only [ha, hb]
        field_simp
        simp only [area2] at hc0 ⊢
        simp only [hΔdef, area2]
        linear_combination (-(C₀ 0)) * hc0
      · rw [hx_coord 1]
        simp only [ha, hb]
        field_simp
        simp only [area2] at hc0 ⊢
        simp only [hΔdef, area2]
        linear_combination (-(C₀ 1)) * hc0
  -- a point of the triangle in `Q` lies in `Q'`, and its height is read off from its coordinates
  have hmem : ∀ H x, x ∈ triangle A B (withHeight C₀ (σ * H)) → x ∈ Q →
      x ∈ Q' ∧ ∃ a' b' : ℝ, 0 ≤ a' ∧ 0 ≤ b' ∧ a' ≤ 1 ∧ b' ≤ 1 ∧
        x 2 = a' * A 2 + b' * B 2 + c x * (σ * H) := by
    rintro H x ⟨a', b', c', ha', hb', hc', hsum, hp⟩ hxQ
    obtain ⟨h1, h2, h3⟩ := area2_of_mem_triangle hsum hp
    have hΔ' : area2 A B (withHeight C₀ (σ * H)) = Δ :=
      area2_congr (SameProj.refl A) (SameProj.refl B) (sameProj_withHeight C₀ _)
    have e2 : area2 x B (withHeight C₀ (σ * H)) = area2 x B C₀ :=
      area2_congr (SameProj.refl _) (SameProj.refl B) (sameProj_withHeight C₀ _)
    have e3 : area2 A x (withHeight C₀ (σ * H)) = area2 A x C₀ :=
      area2_congr (SameProj.refl A) (SameProj.refl _) (sameProj_withHeight C₀ _)
    rw [hΔ'] at h1 h2 h3
    rw [e2] at h2
    rw [e3] at h3
    have hcs : c x = c' := by simp only [hc]; rw [h1]; field_simp
    have has : a x = a' := by simp only [ha]; rw [h2]; field_simp
    have hbs : b x = b' := by simp only [hb]; rw [h3]; field_simp
    refine ⟨⟨hxQ, by rw [has]; exact ha', by rw [hbs]; exact hb', by rw [hcs]; exact hc'⟩,
      a', b', ha', hb', by linarith, by linarith, ?_⟩
    have hz := coord_of_mem_triangle hp 2
    rw [withHeight_two] at hz
    rw [hcs, hz]
  by_cases hne : Q'.Nonempty
  swap
  · exact ⟨0, fun H _ x hx hxQ => hne ⟨x, (hmem H x hx hxQ).1⟩⟩
  obtain ⟨q₀, hq₀, hmin⟩ := hQ'c.exists_isMinOn hne hcc.continuousOn
  have hc₀ : 0 < c q₀ := hpos q₀ hq₀
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn (f := fun q : R3 => q 2)
    (by fun_prop)
  refine ⟨(M + |A 2| + |B 2| + 1) / c q₀, fun H hH x hx hxQ => ?_⟩
  obtain ⟨hxQ', a', b', ha', hb', ha1, hb1, hz⟩ := hmem H x hx hxQ
  have hcx : c q₀ ≤ c x := hmin hxQ'
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM x hxQ)
  have hH0 : 0 ≤ H := le_trans (div_nonneg (by positivity) hc₀.le) hH
  have h1 : M + |A 2| + |B 2| + 1 ≤ c q₀ * H := by
    have := mul_le_mul_of_nonneg_left hH hc₀.le
    rwa [mul_div_cancel₀ _ hc₀.ne'] at this
  have h2 : c q₀ * H ≤ c x * H := mul_le_mul_of_nonneg_right hcx hH0
  have h3 : σ * x 2 = σ * (a' * A 2 + b' * B 2) + c x * H := by
    rw [hz]
    have : σ * (a' * A 2 + b' * B 2 + c x * (σ * H))
        = σ * (a' * A 2 + b' * B 2) + c x * H * (σ * σ) := by ring
    rw [this, hσ2, mul_one]
  have h4 : σ * x 2 ≤ M := by
    have := hM x hxQ
    rw [Real.norm_eq_abs] at this
    calc σ * x 2 ≤ |σ * x 2| := le_abs_self _
      _ = |x 2| := by rw [abs_mul, hσabs, one_mul]
      _ ≤ M := this
  have h5 : -(|A 2| + |B 2|) ≤ σ * (a' * A 2 + b' * B 2) := by
    have h6 : |σ * (a' * A 2 + b' * B 2)| ≤ |A 2| + |B 2| := by
      rw [abs_mul, hσabs, one_mul]
      calc |a' * A 2 + b' * B 2| ≤ |a' * A 2| + |b' * B 2| := abs_add_le _ _
        _ = a' * |A 2| + b' * |B 2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha', abs_of_nonneg hb']
        _ ≤ 1 * |A 2| + 1 * |B 2| := by gcongr
        _ = |A 2| + |B 2| := by ring
    linarith [neg_abs_le (σ * (a' * A 2 + b' * B 2))]
  linarith

/-- **A triangle move away from a compact set that makes a clockwise edge counterclockwise.**
Let `A B` be an edge of an embedded polygonal link in general position that runs clockwise about
the axis, suppose that every point of the link on a vertical line through the edge, apart from
the points of the edge, lies below the edge (for `σ = 1`; above for `σ = -1`), and let `Q` be a
compact set without points on the vertical lines through the edge.  Then there is an apex `C`
such that the edges `A C` and `C B` run counterclockwise, the triangle `A B C` meets the link
only in the edge `A B` and does not meet `Q`, and the link with `A B` replaced by `A C`, `C B` is
again in general position. -/
theorem exists_triangle_move_avoiding {P : PolyLink n} (hP : P.Embedded) (hG : P.Generic)
    {i : Fin n} {A B : R3} {l : List R3} (h : (P i).IsRotated (A :: B :: l))
    (hneg : cross2 A B < 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hNA : ∀ q ∈ P.carrier, q ∉ segment ℝ A B → ∀ x ∈ segment ℝ A B, SameProj q x →
      0 < σ * (x 2 - q 2))
    {Q : Set R3} (hQ : IsCompact Q) (hQAB : ∀ x ∈ segment ℝ A B, ∀ q ∈ Q, ¬ SameProj x q) :
    ∃ C : R3, 0 < cross2 A C ∧ 0 < cross2 C B ∧ area2 A B C ≠ 0 ∧
      (∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B) ∧
      (∀ x ∈ triangle A B C, x ∉ Q) ∧
      Generic (Function.update P i (A :: C :: B :: l)) := by
  have hABe : (A, B) ∈ P.edges := mem_edges_of_isRotated h
  have hR : Regular P.edges := hG.regular
  -- the lines to be avoided by the projection of the apex
  set Λ : Set (R3 × R3) := ((fun p => (A, p)) '' {p | p ∈ dbl P.carrier ∧ ¬ SameProj p A}) ∪
    ((fun p => (B, p)) '' {p | p ∈ dbl P.carrier ∧ ¬ SameProj p B}) ∪ P.edges with hΛ
  have hΛfin : Λ.Finite :=
    (((hG.finite_dbl.subset fun p hp => hp.1).image _).union
      ((hG.finite_dbl.subset fun p hp => hp.1).image _)).union (finite_edges P)
  have hΛv : ∀ ℓ ∈ Λ, ¬ SameProj ℓ.1 ℓ.2 := by
    rintro ℓ ((⟨p, ⟨-, hp⟩, rfl⟩ | ⟨p, ⟨-, hp⟩, rfl⟩) | hℓ)
    · exact fun hs => hp hs.symm
    · exact fun hs => hp hs.symm
    · exact hR.nonvert ℓ hℓ
  obtain ⟨ε, hε, hpos⟩ := exists_pos_cross2_near hneg
  obtain ⟨C₀, hC₀, -, hC₀Λ⟩ := exists_avoid_near hΛfin hΛv (-(A + B)) hε
  obtain ⟨hAC₀, hC₀B⟩ := hpos C₀ hC₀
  have hΔ₀ : area2 A B C₀ ≠ 0 := by
    rw [area2_eq_cross2, cross2_antisymm C₀ B, cross2_antisymm A C₀]
    intro h0
    linarith
  obtain ⟨H₀, hH₀⟩ := exists_height_finite hΔ₀ hσ (finite_edges P)
    (fun e he q hq => hNA q ⟨e, he, hq⟩)
  obtain ⟨H₁, hH₁⟩ := exists_height_compact hΔ₀ hσ hQ hQAB
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ, H = max H₀ H₁ := ⟨_, rfl⟩
  have hHH₀ : H₀ ≤ H := hHdef ▸ le_max_left _ _
  have hHH₁ : H₁ ≤ H := hHdef ▸ le_max_right _ _
  have hs : SameProj (withHeight C₀ (σ * H)) C₀ := sameProj_withHeight C₀ _
  set C : R3 := withHeight C₀ (σ * H) with hCdef
  have hAC : 0 < cross2 A C := by rwa [cross2_congr (SameProj.refl A) hs]
  have hCB : 0 < cross2 C B := by rwa [cross2_congr hs (SameProj.refl B)]
  have hΔ : area2 A B C ≠ 0 := by
    rwa [area2_congr (SameProj.refl A) (SameProj.refl B) hs]
  have hT : ∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B := by
    rintro x hx ⟨e, he, hxe⟩
    exact hH₀ H hHH₀ e he x hxe hx
  refine ⟨C, hAC, hCB, hΔ, hT, hH₁ H hHH₁, ?_⟩
  have hreg : Regular (insert (C, B) (insert (A, C) P.edges)) := by
    refine hR.insert_apex (left_mem_carrier hABe) (right_mem_carrier hABe) ?_ ?_ ?_ ?_ ?_ ?_
    · intro p hp hpA
      rw [area2_congr (SameProj.refl A) (SameProj.refl p) hs]
      exact hC₀Λ (A, p) (Or.inl (Or.inl ⟨p, ⟨hp, hpA⟩, rfl⟩))
    · intro p hp hpB
      rw [area2_congr (SameProj.refl B) (SameProj.refl p) hs]
      exact hC₀Λ (B, p) (Or.inl (Or.inr ⟨p, ⟨hp, hpB⟩, rfl⟩))
    · intro e he
      rw [area2_congr (SameProj.refl e.1) (SameProj.refl e.2) hs]
      exact hC₀Λ e (Or.inr he)
    · exact fun hs' => hAC.ne' (cross2_eq_zero_of_sameProj hs')
    · exact fun hs' => hCB.ne' (cross2_eq_zero_of_sameProj hs'.symm)
    · rw [area2_swap]
      exact neg_ne_zero.2 hΔ
  refine generic_of_regular (hreg.mono fun e he => ?_) fun e he => ?_
  · rcases (mem_edges_insert hP h C).1 he with rfl | rfl | ⟨he', -⟩
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ he')
  · rcases (mem_edges_insert hP h C).1 he with rfl | rfl | ⟨he', -⟩
    · exact hAC.ne'
    · exact hCB.ne'
    · exact hG.cross_ne e he'

/-- **Removing a clockwise edge away from a compact set.**  Let `Q` be a compact set without
points on the vertical lines through a clockwise edge `A B` of an embedded polygonal link `P` in
general position.  The edge can be replaced, by finitely many moves on clockwise edges that avoid
`Q`, by counterclockwise edges: the other edges of `P` are kept, every new edge is
counterclockwise and misses `Q`, and no new point of the link projects to the line through the
projections of `A` and `B`. -/
theorem exists_moves_edge_avoiding {Q : Set R3} (hQ : IsCompact Q) :
    ∀ (k : ℕ) (P : PolyLink n), P.Embedded → P.Generic →
    ∀ A B : R3, (A, B) ∈ P.edges → cross2 A B < 0 →
    (∀ x ∈ segment ℝ A B, ∀ q ∈ Q, ¬ SameProj x q) →
    (dbl P.carrier ∩ segment ℝ A B).ncard = k →
    ∃ P' : PolyLink n, Relation.ReflTransGen (NegMove Q) P P' ∧ P'.Embedded ∧ P'.Generic ∧
      (∀ e ∈ P.edges, e ≠ (A, B) → e ∈ P'.edges) ∧
      (∀ e ∈ P'.edges, (e ∈ P.edges ∧ e ≠ (A, B)) ∨
        (0 < cross2 e.1 e.2 ∧ ∀ x ∈ segment ℝ e.1 e.2, x ∉ Q)) ∧
      (∀ q ∈ P'.carrier, q ∉ P.carrier → area2 A B q ≠ 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro P hP hG A B hAB hneg hQAB hk
  obtain ⟨i, l, hrot⟩ := hP.exists_isRotated hAB
  have hABv : ¬ SameProj A B := fun hs => hneg.ne (cross2_eq_zero_of_sameProj hs)
  have hsegK : segment ℝ A B ⊆ P.carrier := segment_subset_carrier (e := (A, B)) hAB
  -- one triangle move suffices if the edge lies above, or below, all that crosses it
  have one : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      (∀ q ∈ P.carrier, q ∉ segment ℝ A B → ∀ x ∈ segment ℝ A B, SameProj q x →
        0 < σ * (x 2 - q 2)) →
      ∃ P' : PolyLink n, Relation.ReflTransGen (NegMove Q) P P' ∧ P'.Embedded ∧ P'.Generic ∧
        (∀ e ∈ P.edges, e ≠ (A, B) → e ∈ P'.edges) ∧
        (∀ e ∈ P'.edges, (e ∈ P.edges ∧ e ≠ (A, B)) ∨
          (0 < cross2 e.1 e.2 ∧ ∀ x ∈ segment ℝ e.1 e.2, x ∉ Q)) ∧
        (∀ q ∈ P'.carrier, q ∉ P.carrier → area2 A B q ≠ 0) := by
    intro σ hσ hNA
    obtain ⟨C, hAC, hCB, hΔ, hT, hTQ, hG'⟩ :=
      exists_triangle_move_avoiding hP hG hrot hneg hσ hNA hQ hQAB
    have hCline : ∀ t : ℝ, C ≠ A + t • (B - A) := by
      rintro t rfl
      apply hΔ
      rw [area2_line, area2_self_mid, area2_self_right]; ring
    have hmove : NegMove Q P (Function.update P i (A :: C :: B :: l)) :=
      ⟨i, A, B, C, l, hrot, rfl, hneg, Or.inr ⟨hCline, hT, hTQ⟩⟩
    refine ⟨_, Relation.ReflTransGen.single hmove, hmove.move.embedded hP, hG', ?_, ?_, ?_⟩
    · intro e he hne
      exact (mem_edges_insert hP hrot C).2 (Or.inr (Or.inr ⟨he, hne⟩))
    · intro e he
      rcases (mem_edges_insert hP hrot C).1 he with rfl | rfl | he'
      · exact Or.inr ⟨hAC, fun x hx => hTQ x (segment_left_subset_triangle A B C hx)⟩
      · exact Or.inr ⟨hCB, fun x hx => hTQ x (segment_right_subset_triangle A B C hx)⟩
      · exact Or.inl he'
    · intro q hq hqP
      rcases carrier_insert_subset hP hrot C hq with hq | hq | hq
      · exact absurd hq hqP
      · obtain ⟨t, -, -, rfl⟩ := mem_segment_iff.1 hq
        rw [area2_line, area2_self_mid]
        have ht : t ≠ 0 := by
          rintro rfl
          apply hqP
          rw [zero_smul, add_zero]
          exact left_mem_carrier hAB
        have := mul_ne_zero ht hΔ
        intro h0
        apply this
        linarith
      · obtain ⟨t, -, -, rfl⟩ := mem_segment_iff.1 hq
        rw [area2_line, area2_self_right]
        have ht : 1 - t ≠ 0 := by
          intro h1
          have ht1 : t = 1 := by linarith
          subst ht1
          apply hqP
          have hB : C + (1 : ℝ) • (B - C) = B := by module
          rw [hB]
          exact right_mem_carrier hAB
        have := mul_ne_zero ht hΔ
        intro h0
        apply this
        linarith
  by_cases hup : ∀ q ∈ P.carrier, q ∉ segment ℝ A B → ∀ x ∈ segment ℝ A B, SameProj q x →
      0 < (1 : ℝ) * (x 2 - q 2)
  · exact one 1 (Or.inl rfl) hup
  by_cases hdown : ∀ q ∈ P.carrier, q ∉ segment ℝ A B → ∀ x ∈ segment ℝ A B, SameProj q x →
      0 < (-1 : ℝ) * (x 2 - q 2)
  · exact one (-1) (Or.inr rfl) hdown
  push Not at hup hdown
  obtain ⟨q, hqK, hqAB, x, hxAB, hqx, hle⟩ := hup
  obtain ⟨q', hqK', hqAB', x', hxAB', hqx', hle'⟩ := hdown
  -- the two crossings lie over different points of the edge
  have hxx' : x ≠ x' := by
    rintro rfl
    have h1 : q ≠ x := fun h => hqAB (h ▸ hxAB)
    have h2 : q' ≠ x := fun h => hqAB' (h ▸ hxAB)
    rcases hG.noTriple q hqK x (hsegK hxAB) q' hqK' hqx hqx'.symm with h | h | h
    · exact h1 h
    · exact h2 h.symm
    · subst h
      exact h1 (hqx.eq_of_height (by linarith))
  have hxD : x ∈ dbl P.carrier :=
    ⟨hsegK hxAB, q, hqK, fun h => hqAB (h ▸ hxAB), hqx.symm⟩
  have hxD' : x' ∈ dbl P.carrier :=
    ⟨hsegK hxAB', q', hqK', fun h => hqAB' (h ▸ hxAB'), hqx'.symm⟩
  obtain ⟨s₁, s₂, hs0, hs12, hs1, hy₁, hy₂⟩ : ∃ s₁ s₂ : ℝ, 0 ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ 1 ∧
      A + s₁ • (B - A) ∈ dbl P.carrier ∧ A + s₂ • (B - A) ∈ dbl P.carrier := by
    obtain ⟨s, hs0, hs1, rfl⟩ := mem_segment_iff.1 hxAB
    obtain ⟨s', hs0', hs1', rfl⟩ := mem_segment_iff.1 hxAB'
    rcases lt_trichotomy s s' with h | h | h
    · exact ⟨s, s', hs0, h, hs1', hxD, hxD'⟩
    · exact absurd (by rw [h]) hxx'
    · exact ⟨s', s, hs0', h, hs1, hxD', hxD⟩
  -- subdivide between the two double points
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (s₁ + s₂) / 2 := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; linarith
  have hm1 : m < 1 := by rw [hm]; linarith
  obtain ⟨M, hMdef⟩ : ∃ M : R3, M = A + m • (B - A) := ⟨_, rfl⟩
  have hM : M ∈ openSegment ℝ A B := mem_openSegment_iff.2 ⟨m, hm0, hm1, hMdef⟩
  have hMs : M ∈ segment ℝ A B := openSegment_subset_segment ℝ A B hM
  obtain ⟨P₁, hP₁def⟩ : ∃ P₁ : PolyLink n, P₁ = Function.update P i (A :: M :: B :: l) :=
    ⟨_, rfl⟩
  have hmove₁ : NegMove Q P P₁ := ⟨i, A, B, M, l, hrot, hP₁def, hneg, Or.inl hM⟩
  have hE₁ : P₁.Embedded := hmove₁.move.embedded hP
  have hG₁ : P₁.Generic := by
    rw [hP₁def]; exact hG.insert_of_mem_openSegment hP hrot hM
  have hcar₁ : P₁.carrier = P.carrier := by
    rw [hP₁def]; exact carrier_insert_of_mem_segment hP hrot hMs
  have hedge₁ : ∀ e, e ∈ P₁.edges ↔ e = (A, M) ∨ e = (M, B) ∨ (e ∈ P.edges ∧ e ≠ (A, B)) := by
    intro e
    rw [hP₁def]; exact mem_edges_insert hP hrot M
  have hMnew : ∀ e ∈ P.edges, e.1 ≠ M ∧ e.2 ≠ M := by
    rintro e ⟨j, hj⟩
    exact ⟨fun h => hP.notMem_of_mem_openSegment hAB hM j (h ▸ fst_mem_of_mem_edgeList hj),
      fun h => hP.notMem_of_mem_openSegment hAB hM j (h ▸ snd_mem_of_mem_edgeList hj)⟩
  have hfinD : (dbl P.carrier ∩ segment ℝ A B).Finite :=
    hG.finite_dbl.subset Set.inter_subset_left
  have hsegAM : segment ℝ A M ⊆ segment ℝ A B :=
    (convex_segment A B).segment_subset (left_mem_segment ℝ A B) hMs
  have hsegMB : segment ℝ M B ⊆ segment ℝ A B :=
    (convex_segment A B).segment_subset hMs (right_mem_segment ℝ A B)
  -- the first piece
  have hAM : (A, M) ∈ P₁.edges := (hedge₁ _).2 (Or.inl rfl)
  have hnegAM : cross2 A M < 0 := by
    rw [hMdef, cross2_line_right]; exact mul_neg_of_pos_of_neg hm0 hneg
  have hcount₁ : (dbl P₁.carrier ∩ segment ℝ A M).ncard < k := by
    rw [← hk, hcar₁]
    apply Set.ncard_lt_ncard _ hfinD
    refine ⟨fun p hp => ⟨hp.1, hsegAM hp.2⟩, fun hsub => ?_⟩
    have h2 : A + s₂ • (B - A) ∈ segment ℝ A M :=
      (hsub ⟨hy₂, mem_segment_iff.2 ⟨s₂, by linarith, hs1, rfl⟩⟩).2
    rw [hMdef] at h2
    have := param_le_of_mem_segment_left hABv hm0.le h2
    rw [hm] at this; linarith
  obtain ⟨P₂, hR₁, hE₂, hG₂, hF1₂, hF3₂, hF2₂⟩ :=
    ih _ hcount₁ P₁ hE₁ hG₁ A M hAM hnegAM (fun x hx => hQAB x (hsegAM hx)) rfl
  -- the second piece
  have hMB₁ : (M, B) ∈ P₁.edges := (hedge₁ _).2 (Or.inr (Or.inl rfl))
  have hMA : M ≠ A := (noFold_of_mem_openSegment (hP.fst_ne_snd (e := (A, B)) hAB) hM).ne_left
  have hMB : (M, B) ∈ P₂.edges := hF1₂ _ hMB₁ (fun h => hMA (Prod.mk.inj h).1)
  have hnegMB : cross2 M B < 0 := by
    rw [hMdef, cross2_line_left]; exact mul_neg_of_pos_of_neg (by linarith) hneg
  have hcount₂ : (dbl P₂.carrier ∩ segment ℝ M B).ncard < k := by
    have hsub : dbl P₂.carrier ∩ segment ℝ M B ⊆ dbl P.carrier ∩ segment ℝ M B := by
      rintro p ⟨⟨hp, q, hq, hne, hs⟩, hpMB⟩
      refine ⟨⟨hsegK (hsegMB hpMB), q, ?_, hne, hs⟩, hpMB⟩
      by_contra hqK
      rw [← hcar₁] at hqK
      apply hF2₂ q hq hqK
      rw [← area2_congr (SameProj.refl A) (SameProj.refl M) hs, hMdef, area2_line_mid,
        area2_eq_zero_of_mem_segment (hsegMB hpMB), mul_zero]
    have hfin₂ : (dbl P.carrier ∩ segment ℝ M B).Finite :=
      hG.finite_dbl.subset Set.inter_subset_left
    refine lt_of_le_of_lt (Set.ncard_le_ncard hsub hfin₂) ?_
    rw [← hk]
    apply Set.ncard_lt_ncard _ hfinD
    refine ⟨fun p hp => ⟨hp.1, hsegMB hp.2⟩, fun hsub' => ?_⟩
    have h1 : A + s₁ • (B - A) ∈ segment ℝ M B :=
      (hsub' ⟨hy₁, mem_segment_iff.2 ⟨s₁, hs0, by linarith, rfl⟩⟩).2
    rw [hMdef] at h1
    have := le_param_of_mem_segment_right hABv hm1.le h1
    rw [hm] at this; linarith
  obtain ⟨P₃, hR₂, hE₃, hG₃, hF1₃, hF3₃, hF2₃⟩ :=
    ih _ hcount₂ P₂ hE₂ hG₂ M B hMB hnegMB (fun x hx => hQAB x (hsegMB hx)) rfl
  refine ⟨P₃, (Relation.ReflTransGen.single hmove₁).trans (hR₁.trans hR₂), hE₃, hG₃, ?_, ?_, ?_⟩
  · intro e he hne
    have h1 : e ∈ P₁.edges := (hedge₁ e).2 (Or.inr (Or.inr ⟨he, hne⟩))
    have h2 : e ∈ P₂.edges := hF1₂ e h1 (fun h => (hMnew e he).2 (by rw [h]))
    exact hF1₃ e h2 (fun h => (hMnew e he).1 (by rw [h]))
  · intro e he
    rcases hF3₃ e he with ⟨he₂, hne₂⟩ | hpos
    · rcases hF3₂ e he₂ with ⟨he₁, hne₁⟩ | hpos
      · rcases (hedge₁ e).1 he₁ with h | h | h
        · exact absurd h hne₁
        · exact absurd h hne₂
        · exact Or.inl h
      · exact Or.inr hpos
    · exact Or.inr hpos
  · intro q hq hqK
    by_cases hq₂ : q ∈ P₂.carrier
    · have := hF2₂ q hq₂ (by rw [hcar₁]; exact hqK)
      rw [hMdef, area2_line_mid] at this
      exact fun h0 => this (by rw [h0, mul_zero])
    · have := hF2₃ q hq hq₂
      rw [hMdef, area2_line_fst] at this
      exact fun h0 => this (by rw [h0, mul_zero])

/-- **Alexander's braiding argument away from a compact set.**  Let `P` be an embedded polygonal
link in general position with respect to the vertical axis and let `Q` be a compact set without
points on the vertical lines through the clockwise edges of `P`.  Then `P` is changed by finitely
many moves on clockwise edges that avoid `Q` into an embedded polygonal link in general position
all of whose edges run counterclockwise about the axis.  The counterclockwise edges of `P` are
kept, every new edge misses `Q`, and the new link meets `Q` only in points of `P`. -/
theorem exists_braided_avoiding (P : PolyLink n) (hE : P.Embedded) (hG : P.Generic) {Q : Set R3}
    (hQ : IsCompact Q)
    (hneg : ∀ e ∈ P.edges, cross2 e.1 e.2 < 0 →
      ∀ x ∈ segment ℝ e.1 e.2, ∀ q ∈ Q, ¬ SameProj x q) :
    ∃ P' : PolyLink n, Relation.ReflTransGen (NegMove Q) P P' ∧ P'.Embedded ∧ P'.Generic ∧
      (∀ e ∈ P'.edges, 0 < cross2 e.1 e.2) ∧
      (∀ e ∈ P.edges, 0 < cross2 e.1 e.2 → e ∈ P'.edges) ∧
      (∀ e ∈ P'.edges, e ∈ P.edges ∨ ∀ x ∈ segment ℝ e.1 e.2, x ∉ Q) ∧
      P'.carrier ∩ Q ⊆ P.carrier := by
  suffices H : ∀ (k : ℕ) (P : PolyLink n), P.Embedded → P.Generic →
      (∀ e ∈ P.edges, cross2 e.1 e.2 < 0 →
        ∀ x ∈ segment ℝ e.1 e.2, ∀ q ∈ Q, ¬ SameProj x q) →
      {e | e ∈ P.edges ∧ cross2 e.1 e.2 < 0}.ncard = k →
      ∃ P' : PolyLink n, Relation.ReflTransGen (NegMove Q) P P' ∧ P'.Embedded ∧ P'.Generic ∧
        (∀ e ∈ P'.edges, 0 < cross2 e.1 e.2) ∧
        (∀ e ∈ P.edges, 0 < cross2 e.1 e.2 → e ∈ P'.edges) ∧
        (∀ e ∈ P'.edges, e ∈ P.edges ∨ ∀ x ∈ segment ℝ e.1 e.2, x ∉ Q) by
    obtain ⟨P', hR, hE', hG', hpos, hkeep, hnew⟩ := H _ P hE hG hneg rfl
    refine ⟨P', hR, hE', hG', hpos, hkeep, hnew, ?_⟩
    rintro x ⟨⟨e, he, hxe⟩, hxQ⟩
    rcases hnew e he with h | h
    · exact ⟨e, h, hxe⟩
    · exact absurd hxQ (h x hxe)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro P hE hG hneg hk
  by_cases hex : ∃ e ∈ P.edges, cross2 e.1 e.2 < 0
  · obtain ⟨⟨A, B⟩, he, hlt⟩ := hex
    obtain ⟨P₁, hR, hE₁, hG₁, hF1, hF3, -⟩ :=
      exists_moves_edge_avoiding hQ _ P hE hG A B he hlt (hneg (A, B) he hlt) rfl
    have hfin : {e | e ∈ P.edges ∧ cross2 e.1 e.2 < 0}.Finite :=
      (finite_edges P).subset fun e he => he.1
    have hcount : {e | e ∈ P₁.edges ∧ cross2 e.1 e.2 < 0}.ncard < k := by
      rw [← hk]
      apply Set.ncard_lt_ncard _ hfin
      refine ⟨fun e ⟨he₁, hlt₁⟩ => ?_, fun hsub => ?_⟩
      · rcases hF3 e he₁ with ⟨h, -⟩ | ⟨h, -⟩
        · exact ⟨h, hlt₁⟩
        · exact absurd hlt₁ (not_lt.2 h.le)
      · have h1 := hsub ⟨he, hlt⟩
        rcases hF3 (A, B) h1.1 with ⟨-, h⟩ | ⟨h, -⟩
        · exact h rfl
        · exact absurd hlt (not_lt.2 h.le)
    have hneg₁ : ∀ e ∈ P₁.edges, cross2 e.1 e.2 < 0 →
        ∀ x ∈ segment ℝ e.1 e.2, ∀ q ∈ Q, ¬ SameProj x q := by
      intro e he₁ hlt₁
      rcases hF3 e he₁ with ⟨h, -⟩ | ⟨h, -⟩
      · exact hneg e h hlt₁
      · exact absurd hlt₁ (not_lt.2 h.le)
    obtain ⟨P₂, hR₂, hE₂, hG₂, hpos, hkeep, hnew⟩ := ih _ hcount P₁ hE₁ hG₁ hneg₁ rfl
    refine ⟨P₂, hR.trans hR₂, hE₂, hG₂, hpos, ?_, ?_⟩
    · intro e he' hpos'
      refine hkeep e (hF1 e he' ?_) hpos'
      rintro rfl
      exact absurd hlt (not_lt.2 hpos'.le)
    · intro e he₂
      rcases hnew e he₂ with h | h
      · rcases hF3 e h with ⟨h', -⟩ | ⟨-, h'⟩
        · exact Or.inl h'
        · exact Or.inr h'
      · exact Or.inr h
  · push Not at hex
    exact ⟨P, Relation.ReflTransGen.refl, hE, hG,
      fun e he => lt_of_le_of_ne (hex e he) (hG.cross_ne e he).symm, fun e he _ => he,
      fun e he => Or.inl he⟩

end PolyLink
