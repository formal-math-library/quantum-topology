import Canon.Other.Proofs.Lemmas.Manifold.PatternDisc.Filling
import Canon.Other.Proofs.Lemmas.Manifold.PlacedComplex

/-!
# The surface of a reduced pattern in an embedded complex

Filling every curve gives triangles on the points of the pattern. They meet only in common faces:
on one tetrahedron the plane of a triangle separates it from the other curves, and a point on a
face belongs to the triangles on both sides. Through a vertex map that is injective on the
barycentric coordinates carried by tetrahedra they stay embedded.

## Main definitions

* `Canon.TetraComplex.Pattern.disc`: the triangles.
* `Canon.TetraComplex.realize`: the point with given barycentric coordinates.

## Main results

* `Canon.TetraComplex.Pattern.IsReduced.isEmbedded_disc`
-/

namespace Canon.TetraComplex

variable {V : Type*} [LinearOrder V] {K : TetraComplex V}

/-- The point with given barycentric coordinates on the vertices of a complex. -/
noncomputable def realize {E : Type*} [AddCommGroup E] [Module ℝ E] (K : TetraComplex V)
    (x : V → E) (z : V → ℝ) : E :=
  ∑ v ∈ K.tets.biUnion id, z v • x v

namespace Pattern

variable {P : K.Pattern} {s : Finset V} {C C' : Finset (Finset V × ℤ)}

open Classical in
/-- The triangles filling a curve. -/
noncomputable def cells (s : Finset V) (C : Finset (Finset V × ℤ)) :
    Finset (Finset (Finset V × ℤ)) :=
  if h : ∃ T, IsTriangulation s C T then h.choose else ∅

/-- The triangles filling all the curves. -/
noncomputable def disc (P : K.Pattern) : Finset (Finset (Finset V × ℤ)) :=
  K.tets.biUnion fun s => (P.curvesIn s).biUnion (cells s)

/-- A triangle of the surface fills some curve. -/
theorem mem_disc {t : Finset (Finset V × ℤ)} :
    t ∈ P.disc ↔ ∃ s ∈ K.tets, ∃ C ∈ P.curvesIn s, t ∈ cells s C := by
  simp [disc]

/-- The curves of a reduced pattern are filled by `cells`. -/
theorem IsReduced.isTriangulation_cells (hR : P.IsReduced) (hs : s ∈ K.tets)
    (hC : C ∈ P.curvesIn s) : IsTriangulation s C (cells s C) := by
  rw [cells, dif_pos (hR.exists_triangulation hs hC)]
  exact (hR.exists_triangulation hs hC).choose_spec

/-- Two points of a curve on one face are the ends of an arc. -/
theorem IsReduced.eq_partner (hR : P.IsReduced) (hs : s ∈ K.tets) (hC : C ∈ P.curvesIn s)
    {F : Finset V} (hF : F ∈ K.triangles) (hFs : F ⊆ s) {x y : Finset V × ℤ} (hx : x ∈ C)
    (hy : y ∈ C) (hxy : x ≠ y) (hxF : x.1 ⊆ F) (hyF : y.1 ⊆ F) : y = P.partner F x := by
  by_contra hne
  obtain ⟨hmem, huniq, -, -⟩ := hR.curve_edges hs hC
  obtain ⟨x₀, rfl⟩ := (mem_curvesIn hs).1 hC
  have hcl := isClosedIn_curve hs x₀
  have hi : P.IsIncidence F x := ⟨hF, (hmem x hx).1, hxF⟩
  have hp : P.partner F x ∈ P.curve hs x₀ :=
    hcl.partner_mem x hx F (Finset.mem_filter.2 ⟨hF, hxF⟩) hFs
  have hle : {c ∈ P.curve hs x₀ | c.1 ⊆ F}.card ≤ 3 := by
    have := Finset.card_le_card_of_injOn (s := {c ∈ P.curve hs x₀ | c.1 ⊆ F})
      (t := F.powersetCard 2) Prod.fst
      (fun c hc => by
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hc
        exact Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨hc.2, P.card_fst (hmem c hc.1).1⟩))
      (fun c hc d hd e => huniq c (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).1 d
        (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).1 e)
    rwa [Finset.card_powersetCard, card_of_mem_triangles hF] at this
  have hge : ({x, y, P.partner F x} : Finset (Finset V × ℤ)) ⊆
      {c ∈ P.curve hs x₀ | c.1 ⊆ F} := by
    simp [Finset.insert_subset_iff, hx, hy, hp, hxF, hyF, hi.partner.2.2]
  have h3 := Finset.card_le_card hge
  rw [Finset.card_eq_three.2 ⟨x, y, P.partner F x, hxy, hi.partner_ne.symm, hne, rfl⟩] at h3
  have h := hcl.even_rim hF hFs
  rw [show {c ∈ P.curve hs x₀ | c.1 ⊆ F}.card = 3 by omega] at h
  exact absurd h (by decide)

/-- The linear form is negative at a point beside the curve. -/
theorem IsBeside.form_neg {W : Finset V} {γ : V → ℝ} {y : Finset V × ℤ} (hys : y.1 ⊆ s)
    (hy2 : y.1.card = 2) (hγ : ∀ v ∈ W, γ v < 0)
    (hC : ∀ c ∈ C, ∑ v ∈ s, γ v * place c v ≤ 0) (h : IsBeside C W y) :
    ∑ v ∈ s, γ v * place y v < 0 := by
  rcases h with hW | ⟨u, w, c, hu, hw, hc, hy, hce, hlt⟩
  · obtain ⟨u, w, hne, hy⟩ := Finset.card_eq_two.1 hy2
    rw [sum_mul_place hne hy hys]
    exact add_neg (mul_neg_of_neg_of_pos (hγ u (hW (by simp [hy]))) (place_pos (by simp [hy])))
      (mul_neg_of_neg_of_pos (hγ w (hW (by simp [hy]))) (place_pos (by simp [hy])))
  · have hne : u ≠ w := fun e => hw (e ▸ hu)
    have hc' := hC c hc
    rw [sum_mul_place hne hce (by rw [hce, ← hy]; exact hys)] at hc'
    rw [sum_mul_place hne hy hys]
    have hyu : 0 < place y u := place_pos (by simp [hy])
    have hyw : 0 < place y w := place_pos (by simp [hy])
    have hcu : 0 < place c u := place_pos (by simp [hce])
    rcases le_or_gt (γ w) 0 with hg | hg
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos (hγ u hu) hyu)
        (mul_nonpos_of_nonpos_of_nonneg hg hyw.le)
    · by_contra hcon
      rw [not_lt] at hcon
      have h1 := mul_lt_mul_of_pos_left hlt hg
      have h2 := mul_nonpos_of_nonpos_of_nonneg hc' hyu.le
      have h3 := mul_nonneg hcon hcu.le
      linarith

/-- If a second curve with the same part is beside the first on the far side, the first is
beside the second on the near side. -/
theorem IsReduced.isBeside_swap (hR : P.IsReduced) (hs : s ∈ K.tets) (hC : C ∈ P.curvesIn s)
    (hC' : C' ∈ P.curvesIn s) (hU : curvePart s C' = curvePart s C)
    (h : ∀ y ∈ C', IsBeside C (s \ curvePart s C) y) {c₀ : Finset V × ℤ} (hc₀ : c₀ ∈ C) :
    IsBeside C' (curvePart s C') c₀ := by
  obtain ⟨hmem, huniq, -, hedge⟩ := hR.curve_edges hs hC
  obtain ⟨-, -, -, hedge'⟩ := hR.curve_edges hs hC'
  obtain ⟨u, w, hne, hc⟩ := Finset.card_eq_two.1 (P.card_fst (hmem c₀ hc₀).1)
  have hu : u ∈ s := (hmem c₀ hc₀).2 (by simp [hc])
  have hw : w ∈ s := (hmem c₀ hc₀).2 (by simp [hc])
  have hsep := (hedge hu hw hne).1 ⟨c₀, hc₀, hc⟩
  wlog huU : u ∈ curvePart s C generalizing u w
  · exact this w u hne.symm (hc.trans (Finset.pair_comm u w)) hw hu (fun h => hsep h.symm)
      (by_contra fun hwU => hsep (iff_of_false huU hwU))
  have hwU : w ∉ curvePart s C := fun h => hsep (iff_of_true huU h)
  obtain ⟨y, hy, hye⟩ := (hedge' hu hw hne).2 (hU ▸ hsep)
  rcases h y hy with hsub | ⟨u', w', c, hu', hw', hcC, hy', hce, hlt⟩
  · exact absurd (hsub (by simp [hye] : u ∈ y.1)) (by simp [huU])
  obtain rfl : c = c₀ := huniq c hcC c₀ hc₀ (hce.trans (hy'.symm.trans (hye.trans hc.symm)))
  have hu'm : u' = u ∨ u' = w := by simpa [hye] using (show u' ∈ y.1 by simp [hy'])
  have hw'm : w' = u ∨ w' = w := by simpa [hye] using (show w' ∈ y.1 by simp [hy'])
  obtain rfl : u' = w := hu'm.resolve_left fun e => (Finset.mem_sdiff.1 hu').2 (e ▸ huU)
  obtain rfl : w' = u := hw'm.resolve_right fun e => hw' (e ▸ hu')
  exact Or.inr ⟨w', u', y, hU.symm ▸ huU, hU.symm ▸ hwU, hy, hc, hye, by linarith⟩

/-- The barycentric coordinates of a point of a triangle on the surface. -/
theorem IsReduced.isWeight_sum (hR : P.IsReduced) (hs : s ∈ K.tets) (hC : C ∈ P.curvesIn s)
    {t : Finset (Finset V × ℤ)} (ht : t ∈ cells s C) {w : Finset V × ℤ → ℝ}
    (hw : PLDisc.IsWeight t w) : PLDisc.IsWeight s (∑ y ∈ t, w y • place y) := by
  have hmem := (hR.curve_edges hs hC).1
  have hsub := ((hR.isTriangulation_cells hs hC).basic.1 t ht).1
  refine ⟨fun v => ?_, fun v hv => ?_, ?_⟩
  · simpa [Finset.sum_apply] using
      Finset.sum_nonneg fun y _ => mul_nonneg (hw.nonneg y) (place_nonneg y v)
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun y hy => by
      rw [place_of_notMem fun h => hv ((hmem y (hsub hy)).2 h), mul_zero]
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm, ← hw.sum_eq]
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨hP, hys⟩ := hmem y (hsub hy)
    rw [← Finset.mul_sum, ← Finset.sum_subset hys fun v _ hv => place_of_notMem hv,
      (isWeight_place (P.card_fst hP)).sum_eq, mul_one]

/-- On one tetrahedron a point of the surface has one weight. -/
theorem IsReduced.weight_eq_of_mem_tet (hR : P.IsReduced) (hs : s ∈ K.tets)
    (hC : C ∈ P.curvesIn s) (hC' : C' ∈ P.curvesIn s) {t t' : Finset (Finset V × ℤ)}
    (ht : t ∈ cells s C) (ht' : t' ∈ cells s C') {w w' : Finset V × ℤ → ℝ}
    (hw : PLDisc.IsWeight t w) (hw' : PLDisc.IsWeight t' w')
    (e : ∑ y ∈ t, w y • place y = ∑ y ∈ t', w' y • place y) : w = w' := by
  by_cases hne : C = C'
  · subst hne
    exact (hR.isTriangulation_cells hs hC).weight_eq ht ht' hw hw' e
  exfalso
  -- a form that vanishes on one triangle and is negative on the other curve
  have absurd_of_form : ∀ {C C' : Finset (Finset V × ℤ)} {t t' : Finset (Finset V × ℤ)}
      {w w' : Finset V × ℤ → ℝ} {W : Finset V}, C ∈ P.curvesIn s → C' ∈ P.curvesIn s →
      t ∈ cells s C → t' ∈ cells s C' → PLDisc.IsWeight t' w' →
      (W = curvePart s C ∨ W = s \ curvePart s C ∧ (cells s C).card = 1) →
      (∀ y ∈ C', IsBeside C W y) →
      ∑ y ∈ t, w y • place y = ∑ y ∈ t', w' y • place y → False := by
    intro C C' t t' w w' W hC hC' ht ht' hw' hW hside e
    obtain ⟨γ, hγ, hγC, hγt⟩ := (hR.isTriangulation_cells hs hC).exists_form ht hW
    have lin : ∀ (T : Finset (Finset V × ℤ)) (f : Finset V × ℤ → ℝ),
        ∑ v ∈ s, γ v * (∑ y ∈ T, f y • place y) v =
          ∑ y ∈ T, f y * ∑ v ∈ s, γ v * place y v := fun T f => by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun v _ => by ring
    have h0 : ∑ v ∈ s, γ v * (∑ y ∈ t, w y • place y) v = 0 := by
      rw [lin]
      exact Finset.sum_eq_zero fun y hy => by rw [hγt y hy, mul_zero]
    rw [e, lin] at h0
    have hneg : ∀ y ∈ t', ∑ v ∈ s, γ v * place y v < 0 := fun y hy => by
      have hyC := ((hR.isTriangulation_cells hs hC').basic.1 t' ht').1 hy
      obtain ⟨hP, hys⟩ := (hR.curve_edges hs hC').1 y hyC
      exact IsBeside.form_neg hys (P.card_fst hP) hγ hγC (hside y hyC)
    obtain ⟨y₀, hy₀, hpos⟩ : ∃ y ∈ t', 0 < w' y := by
      by_contra hcon
      push Not at hcon
      have := hw'.sum_eq
      rw [Finset.sum_eq_zero fun y hy => le_antisymm (hcon y hy) (hw'.nonneg y)] at this
      exact zero_ne_one this
    have : ∑ y ∈ t', w' y * ∑ v ∈ s, γ v * place y v < 0 :=
      Finset.sum_neg' (fun y hy => mul_nonpos_of_nonneg_of_nonpos (hw'.nonneg y) (hneg y hy).le)
        ⟨y₀, hy₀, mul_neg_of_pos_of_neg hpos (hneg y₀ hy₀)⟩
    linarith
  obtain ⟨W, hW, hside⟩ := hR.exists_side hs hC hC' hne
  by_cases hgood : W = curvePart s C ∨ (cells s C).card = 1
  · exact absurd_of_form hC hC' ht ht' hw'
      (hW.elim Or.inl fun h => hgood.elim Or.inl fun h1 => Or.inr ⟨h, h1⟩) hside e
  rw [not_or] at hgood
  by_cases hone : (cells s C').card = 1
  · obtain ⟨W', hW', hside'⟩ := hR.exists_side hs hC' hC (Ne.symm hne)
    exact absurd_of_form hC' hC ht' ht hw (hW'.imp id fun h => ⟨h, hone⟩) hside' e.symm
  have quad : ∀ {C : Finset (Finset V × ℤ)}, C ∈ P.curvesIn s → (cells s C).card ≠ 1 →
      (curvePart s C).card = 2 ∧ P.coord s (curvePart s C) ≠ 0 := by
    intro C hC hne1
    refine ⟨?_, Finset.card_ne_zero.2 ⟨C, Finset.mem_filter.2 ⟨hC, rfl⟩⟩⟩
    have h := hR.isTriangulation_cells hs hC
    generalize cells s C = T at h hne1
    cases h with
    | triangle hnd hs' hx hy hz hC' hU => simp at hne1
    | quadrilateral hnd hs' hp hq hr hu hC' hU hbend =>
      rw [hU, Finset.card_pair (four_ne hnd).1]
  have hU : curvePart s C' = curvePart s C :=
    hR.coord_quad hs (hR.curve_edges hs hC').2.2.1 (hR.curve_edges hs hC).2.2.1
      (quad hC' hone).1 (quad hC hgood.2).1 (quad hC' hone).2 (quad hC hgood.2).2
  obtain rfl : W = s \ curvePart s C := hW.resolve_left hgood.1
  exact absurd_of_form hC' hC ht' ht hw (Or.inl rfl)
    (fun c hc => hR.isBeside_swap hs hC hC' hU hside hc) e.symm

/-- Points of one triangle of the surface whose edges lie in a tetrahedron lie in a triangle of
that tetrahedron. -/
theorem IsReduced.exists_cell_of_subset (hR : P.IsReduced) (hs : s ∈ K.tets) {s' : Finset V}
    (hs' : s' ∈ K.tets) (hC' : C' ∈ P.curvesIn s') {t' A : Finset (Finset V × ℤ)}
    (ht' : t' ∈ cells s' C') (hA : A ⊆ t') (hAs : ∀ y ∈ A, y.1 ⊆ s) (hne : A.Nonempty) :
    ∃ C₁ ∈ P.curvesIn s, ∃ t₁ ∈ cells s C₁, A ⊆ t₁ := by
  by_cases hss : s = s'
  · subst hss
    exact ⟨C', hC', t', ht', hA⟩
  have hmem' := (hR.curve_edges hs' hC').1
  have hsub' := ((hR.isTriangulation_cells hs' hC').basic.1 t' ht').1
  have hAC : ∀ y ∈ A, y ∈ C' := fun y hy => hsub' (hA hy)
  have hAf : ∀ y ∈ A, y.1 ⊆ s ∩ s' := fun y hy =>
    Finset.subset_inter (hAs y hy) (hmem' y (hAC y hy)).2
  obtain ⟨x, hx⟩ := hne
  have hxs : x ∈ P.ptsIn s := Finset.mem_filter.2
    ⟨(hmem' x (hAC x hx)).1, fun v hv => (Finset.mem_inter.1 (hAf x hx hv)).1⟩
  set C₁ := P.curve hs ⟨x, hxs⟩
  have hC₁ : C₁ ∈ P.curvesIn s := (mem_curvesIn hs).2 ⟨_, rfl⟩
  have hx₁ : x ∈ C₁ := self_mem_curve hs ⟨x, hxs⟩
  obtain ⟨-, hcover, -⟩ := (hR.isTriangulation_cells hs hC₁).basic
  refine ⟨C₁, hC₁, ?_⟩
  by_cases hsing : A ⊆ {x}
  · obtain ⟨t₁, ht₁, hxt⟩ := hcover x hx₁
    exact ⟨t₁, ht₁, hsing.trans (Finset.singleton_subset_iff.2 hxt)⟩
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ A, y ≠ x := by
    by_contra hcon
    push Not at hcon
    exact hsing fun y hy => Finset.mem_singleton.2 (hcon y hy)
  have hle : (s ∩ s').card ≤ 3 := by
    by_contra hcon
    have h4 := K.card_of_mem s hs
    have h4' := K.card_of_mem s' hs'
    exact hss ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)))
  have hex : x.1 ≠ y.1 := fun h =>
    hyx ((hR.curve_edges hs' hC').2.1 y (hAC y hy) x (hAC x hx) h.symm)
  have hge : 3 ≤ (s ∩ s').card := by
    have hu : (x.1 ∪ y.1).card ≤ (s ∩ s').card :=
      Finset.card_le_card (Finset.union_subset (hAf x hx) (hAf y hy))
    by_contra hcon
    have h2 := P.card_fst (hmem' x (hAC x hx)).1
    have h2' := P.card_fst (hmem' y (hAC y hy)).1
    exact hex ((Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)).trans
      (Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)).symm)
  have hF : s ∩ s' ∈ K.triangles :=
    K.mem_triangles.2 ⟨s, hs, Finset.inter_subset_left, by omega⟩
  have hpart : ∀ z ∈ A, z ≠ x → z = P.partner (s ∩ s') x := fun z hz hzx =>
    hR.eq_partner hs' hC' hF Finset.inter_subset_right (hAC x hx) (hAC z hz) (Ne.symm hzx)
      (hAf x hx) (hAf z hz)
  have hy₁ : y ∈ C₁ := hpart y hy hyx ▸ (isClosedIn_curve hs _).partner_mem x hx₁ _
    (Finset.mem_filter.2 ⟨hF, hAf x hx⟩) Finset.inter_subset_left
  have hmeet : ¬ Disjoint x.1 y.1 := fun hd => by
    have := Finset.card_le_card (Finset.union_subset (hAf x hx) (hAf y hy))
    rw [Finset.card_union_of_disjoint hd, P.card_fst (hmem' x (hAC x hx)).1,
      P.card_fst (hmem' y (hAC y hy)).1] at this
    omega
  obtain ⟨t₁, ht₁⟩ := Finset.card_eq_one.1
    ((hR.isTriangulation_cells hs hC₁).pairs.1 x hx₁ y hy₁ (Ne.symm hyx) hmeet)
  have ht₁' := Finset.mem_filter.1 (ht₁ ▸ Finset.mem_singleton_self t₁)
  refine ⟨t₁, ht₁'.1, fun z hz => ?_⟩
  by_cases hzx : z = x
  · exact hzx ▸ ht₁'.2.1
  · exact (hpart z hz hzx).trans (hpart y hy hyx).symm ▸ ht₁'.2.2

/-- The surface is embedded in the space of barycentric coordinates. -/
theorem IsReduced.isEmbedded_disc_place (hR : P.IsReduced) :
    PLDisc.IsEmbedded P.disc place := by
  refine .of_weight_eq (fun t ht => ?_) fun t ht t' ht' w w' hw hw' e => ?_
  · obtain ⟨s, hs, C, hC, ht⟩ := mem_disc.1 ht
    exact ((hR.isTriangulation_cells hs hC).basic.1 t ht).2.1
  obtain ⟨s, hs, C, hC, ht⟩ := mem_disc.1 ht
  obtain ⟨s', hs', C', hC', ht'⟩ := mem_disc.1 ht'
  -- the points used lie in the first tetrahedron, so a triangle of it carries them as well
  set A := {y ∈ t' | w' y ≠ 0} with hA
  have hAs : ∀ y ∈ A, y.1 ⊆ s := fun y hy v hv => by
    rw [hA, Finset.mem_filter] at hy
    by_contra hvs
    have h0 := (hR.isWeight_sum hs hC ht hw).eq_zero v hvs
    rw [e] at h0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
    have := (Finset.sum_eq_zero_iff_of_nonneg
      (fun z _ => mul_nonneg (hw'.nonneg z) (place_nonneg z v))).1 h0 y hy.1
    exact mul_ne_zero hy.2 (place_pos hv).ne' this
  obtain ⟨C₁, hC₁, t₁, ht₁, hA₁⟩ := hR.exists_cell_of_subset hs hs' hC' ht'
    (Finset.filter_subset (fun y => w' y ≠ 0) t') hAs (Finset.nonempty_iff_ne_empty.2 fun h0 => by
      have := hw'.sum_eq
      rw [Finset.sum_eq_zero fun y hy => by_contra fun hne => Finset.notMem_empty y
        (h0 ▸ Finset.mem_filter.2 ⟨hy, hne⟩)] at this
      exact zero_ne_one this)
  obtain ⟨hwA, heA⟩ := hw'.restrict (x := place) (Finset.filter_subset (fun y => w' y ≠ 0) t')
    fun y hy hyA => by_contra fun h => hyA (Finset.mem_filter.2 ⟨hy, h⟩)
  obtain ⟨hw₁, he₁⟩ := hwA.mono (x := place) hA₁
  exact hR.weight_eq_of_mem_tet hs hC hC₁ ht ht₁ hw hw₁ (by rw [he₁, heA, e])

/-- The places of the points on the surface in a realisation of the complex. -/
theorem IsReduced.isEmbedded_disc (hR : P.IsReduced) {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x : V → E} (hx : K.IsEmbeddedAt x) : PLDisc.IsEmbedded P.disc (K.realize x ∘ place) := by
  refine hR.isEmbedded_disc_place.map (fun t _ w _ => ?_) fun t ht t' ht' a ha b hb e => ?_
  · simp only [realize, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul,
      Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
  have key : ∀ t ∈ P.disc, ∀ a ∈ convexHull ℝ (place '' (t : Set (Finset V × ℤ))),
      ∃ s ∈ K.tets, PLDisc.IsWeight s a ∧ K.realize x a = ∑ v ∈ s, a v • x v := by
    intro t ht a ha
    obtain ⟨s, hs, C, hC, ht⟩ := mem_disc.1 ht
    obtain ⟨w, hw, rfl⟩ := PLDisc.exists_weight_of_mem_convexHull ha
    have hws := hR.isWeight_sum hs hC ht hw
    exact ⟨s, hs, hws,
      (hws.mono (x := x) fun v hv => Finset.mem_biUnion.2 ⟨s, hs, hv⟩).2⟩
  obtain ⟨s, hs, hws, ea⟩ := key t ht a ha
  obtain ⟨s', hs', hws', eb⟩ := key t' ht' b hb
  exact hx s hs s' hs' a b hws hws' (by rw [← ea, ← eb, e])

end Pattern

end Canon.TetraComplex
