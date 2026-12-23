import Canon.Other.Proofs.Lemmas.Manifold.ClosedSimplex
import Canon.Other.Proofs.Lemmas.Manifold.PatternDisc.Embedded

/-!
# The surface of a pattern as a subset of the realisation

In barycentric coordinates the disc filling a curve is the zero set, in its tetrahedron, of the
largest of finitely many linear forms, one for each of its triangles; they are negative on the part
cut off and positive on the rest. So it is met once by each segment from the part to the rest. The
discs of different curves of a tetrahedron are disjoint and make up the surface there.

## Main definitions

* `Canon.TetraComplex.Pattern.curveDisc`: the union of the triangles filling a curve.
* `Canon.TetraComplex.Pattern.discSpace`: the union of all the triangles.

## Main results

* `Canon.TetraComplex.Pattern.IsReduced.exists_fold`
* `Canon.TetraComplex.Pattern.IsReduced.discSpace_inter_closedSimplex`
-/

open Set

namespace Canon.TetraComplex.Pattern

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern} {s : Finset V}
  {C C' : Finset (Finset V × ℤ)}

/-- The disc filling a curve, in barycentric coordinates. -/
def curveDisc (s : Finset V) (C : Finset (Finset V × ℤ)) : Set (V → ℝ) :=
  ⋃ t ∈ cells s C, convexHull ℝ (place '' (t : Set (Finset V × ℤ)))

/-- The surface of a pattern, in barycentric coordinates. -/
def discSpace (P : K.Pattern) : Set (V → ℝ) :=
  ⋃ t ∈ P.disc, convexHull ℝ (place '' (t : Set (Finset V × ℤ)))

/-- The surface is the union of the discs of the curves. -/
theorem discSpace_eq : P.discSpace = ⋃ s ∈ K.tets, ⋃ C ∈ P.curvesIn s, curveDisc s C := by
  ext z
  simp only [discSpace, curveDisc, mem_iUnion, mem_disc, exists_prop]
  constructor
  · rintro ⟨t, ⟨s, hs, C, hC, ht⟩, hz⟩
    exact ⟨s, hs, C, hC, t, ht, hz⟩
  · rintro ⟨s, hs, C, hC, t, ht, hz⟩
    exact ⟨t, ⟨s, hs, C, hC, ht⟩, hz⟩

/-- A point of the disc of a curve is a weight on the tetrahedron. -/
theorem IsReduced.isWeight_of_mem_curveDisc (hR : P.IsReduced) (hs : s ∈ K.tets)
    (hC : C ∈ P.curvesIn s) {z : V → ℝ} (hz : z ∈ curveDisc s C) : PLDisc.IsWeight s z := by
  simp only [curveDisc, mem_iUnion] at hz
  obtain ⟨t, ht, hz⟩ := hz
  obtain ⟨w, hw, rfl⟩ := PLDisc.exists_weight_of_mem_convexHull hz
  exact hR.isWeight_sum hs hC ht hw

/-- A linear form at a combination of places. -/
theorem sum_mul_sum_place (γ : V → ℝ) (t : Finset (Finset V × ℤ)) (w : Finset V × ℤ → ℝ) :
    ∑ v ∈ s, γ v * (∑ y ∈ t, w y • place y) v = ∑ y ∈ t, w y * ∑ v ∈ s, γ v * place y v := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring

/-- A number that two factors of one sign carry to a non-positive value and, unless that is zero,
to a non-negative one vanishes. -/
theorem eq_zero_of_planes {a b e D : ℝ} (hab : 0 < a * b) (h : a * D ≤ 0)
    (h' : a * D = 0 ∨ b * D = e) (he : 0 ≤ e) : D = 0 := by
  rcases h' with h0 | h0
  · exact (mul_eq_zero.1 h0).resolve_left (left_ne_zero_of_mul hab.ne')
  · have : a * b * (D * D) = 0 := le_antisymm (by
      linear_combination mul_nonpos_of_nonpos_of_nonneg h (he.trans h0.ge))
      (mul_nonneg hab.le (mul_self_nonneg D))
    exact mul_self_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hab.ne')

/-- Three places with non-negative coefficients which give the coordinates of a weight on the
tetrahedron span it. -/
theorem mem_convexHull_three {p q u : Finset V × ℤ} {z : V → ℝ} {α β δ : ℝ}
    (hz : PLDisc.IsWeight s z) (hp : p.1.card = 2 ∧ p.1 ⊆ s) (hq : q.1.card = 2 ∧ q.1 ⊆ s)
    (hu : u.1.card = 2 ∧ u.1 ⊆ s) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (h : ∀ v ∈ s, z v = α * place p v + β * place q v + δ * place u v) :
    z ∈ convexHull ℝ (place '' (({p, q, u} : Finset (Finset V × ℤ)) : Set (Finset V × ℤ))) := by
  have one : ∀ {y : Finset V × ℤ}, y.1.card = 2 ∧ y.1 ⊆ s → ∑ v ∈ s, place y v = 1 :=
    fun {y} hy ↦ ((isWeight_place hy.1).mono (x := fun _ : V ↦ (0 : ℝ)) hy.2).1.sum_eq
  have hsum : α + β + δ = 1 := by
    have := hz.sum_eq
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, one hp, one hq, one hu] at this
    linarith
  have heq : z = ∑ i : Fin 3, ![α, β, δ] i • ![place p, place q, place u] i := by
    funext v
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    by_cases hv : v ∈ s
    · exact h v hv
    · rw [hz.eq_zero v hv, place_of_notMem fun h ↦ hv (hp.2 h),
        place_of_notMem fun h ↦ hv (hq.2 h), place_of_notMem fun h ↦ hv (hu.2 h)]
      ring
  rw [heq]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ ?_) ?_ fun i _ ↦ subset_convexHull ℝ _ ?_
  · fin_cases i <;> simp [hα, hβ, hδ]
  · simpa [Fin.sum_univ_three] using hsum
  · fin_cases i <;> simp

/-- Each triangle of a filling has a form that vanishes on it, is non-positive on the curve,
negative on the part cut off and positive on the rest. -/
theorem IsTriangulation.exists_signed_form {T : Finset (Finset (Finset V × ℤ))}
    (h : IsTriangulation s C T) (hC : ∀ y ∈ C, y.1.card = 2 ∧ y.1 ⊆ s)
    (hsep : ∀ y ∈ C, ∃ a ∈ curvePart s C, a ∈ y.1)
    {t : Finset (Finset V × ℤ)} (ht : t ∈ T) :
    ∃ γ : V → ℝ, (∀ v ∈ curvePart s C, γ v < 0) ∧
      (∀ v ∈ s, v ∉ curvePart s C → 0 < γ v) ∧
      (∀ y ∈ C, ∑ v ∈ s, γ v * place y v ≤ 0) ∧ ∀ y ∈ t, ∑ v ∈ s, γ v * place y v = 0 := by
  obtain ⟨γ, hneg, hle, h0⟩ := h.exists_form ht (Or.inl rfl)
  refine ⟨γ, hneg, fun v hv hvU ↦ ?_, hle, h0⟩
  obtain ⟨htC, -, hcover⟩ := h.basic.1 t ht
  obtain ⟨y, hy, hvy⟩ := hcover v hv
  obtain ⟨hy2, hys⟩ := hC y (htC hy)
  obtain ⟨a, ha, hay⟩ := hsep y (htC hy)
  have hav : a ≠ v := fun e ↦ hvU (e ▸ ha)
  have hpair : y.1 = {a, v} := (Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff, hay, hvy]) (by rw [hy2, Finset.card_pair hav])).symm
  have e := h0 y hy
  rw [sum_mul_place hav hpair hys γ] at e
  have h1 : γ a * place y a < 0 := mul_neg_of_neg_of_pos (hneg a ha) (place_pos hay)
  exact pos_of_mul_pos_left (by linarith) (place_pos hvy).le

/-- A point of the tetrahedron at which no form of a filling is positive and one vanishes lies in
one of its triangles. -/
theorem IsTriangulation.exists_mem_convexHull {T : Finset (Finset (Finset V × ℤ))}
    (h : IsTriangulation s C T) (hCe : ∀ y ∈ C, y.1.card = 2 ∧ y.1 ⊆ s)
    {g : Finset (Finset V × ℤ) → V → ℝ}
    (hg : ∀ t ∈ T, (∀ v ∈ curvePart s C, g t v < 0) ∧
      (∀ v ∈ s, v ∉ curvePart s C → 0 < g t v) ∧
      (∀ y ∈ C, ∑ v ∈ s, g t v * place y v ≤ 0) ∧ ∀ y ∈ t, ∑ v ∈ s, g t v * place y v = 0)
    {z : V → ℝ} (hz : PLDisc.IsWeight s z) (hle : ∀ t ∈ T, ∑ v ∈ s, g t v * z v ≤ 0)
    (h0 : ∃ t ∈ T, ∑ v ∈ s, g t v * z v = 0) :
    ∃ t ∈ T, z ∈ convexHull ℝ (place '' (t : Set (Finset V × ℤ))) := by
  obtain ⟨t₁, ht₁T, ht₁⟩ := h0
  have hzn := hz.nonneg
  cases h with
  | @triangle a b c d x y w hnd hsd hx hy hw hCd hU =>
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := four_ne hnd
    have pxb : 0 < place x b := place_pos (by simp [hx])
    have pyc : 0 < place y c := place_pos (by simp [hy])
    have pwd : 0 < place w d := place_pos (by simp [hw])
    have ht₁' : t₁ = C := Finset.mem_singleton.1 ht₁T
    have sums : ∀ f : V → ℝ, ∑ v ∈ s, f v = f a + f b + f c + f d := fun f ↦ by
      rw [hsd, Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
        Finset.sum_pair hcd]
      ring
    refine ⟨C, by simp, ?_⟩
    rw [hCd]
    refine mem_convexHull_three hz (hCe x (by simp [hCd])) (hCe y (by simp [hCd]))
      (hCe w (by simp [hCd])) (α := z b / place x b) (β := z c / place y c)
      (δ := z d / place w d) (div_nonneg (hzn b) pxb.le) (div_nonneg (hzn c) pyc.le)
      (div_nonneg (hzn d) pwd.le) fun v hv ↦ ?_
    have ex := (hg t₁ ht₁T).2.2.2 x (ht₁' ▸ by simp [hCd])
    have ey := (hg t₁ ht₁T).2.2.2 y (ht₁' ▸ by simp [hCd])
    have ew := (hg t₁ ht₁T).2.2.2 w (ht₁' ▸ by simp [hCd])
    rw [sums] at ex ey ew ht₁
    simp only [hsd, Finset.mem_insert, Finset.mem_singleton] at hv
    simp [place_of_notMem, hx, hy, hw, hab.symm, hac.symm, had.symm, hbc, hbc.symm,
      hbd, hbd.symm, hcd, hcd.symm] at ex ey ew
    have hga := (hg t₁ ht₁T).1 a (by simp [hU])
    rcases hv with e | e | e | e <;> subst v
    rotate_left
    iterate 3
      simp [place_of_notMem, hx, hy, hw, hab.symm, hac.symm, had.symm, hbc,
        hbc.symm, hbd, hbd.symm, hcd, hcd.symm, pxb.ne', pyc.ne', pwd.ne']
    refine mul_left_cancel₀ hga.ne ?_
    field_simp
    linear_combination (place x b * place y c * place w d) * ht₁ -
      (z b * place y c * place w d) * ex - (z c * place x b * place w d) * ey -
      (z d * place x b * place y c) * ew
  | @quadrilateral a b c d p q r u hnd hsd hp hq hr hu hCd hU hbend =>
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := four_ne hnd
    have ppa : 0 < place p a := place_pos (by simp [hp])
    have ppc : 0 < place p c := place_pos (by simp [hp])
    have pqa : 0 < place q a := place_pos (by simp [hq])
    have prc : 0 < place r c := place_pos (by simp [hr])
    have pub : 0 < place u b := place_pos (by simp [hu])
    have pud : 0 < place u d := place_pos (by simp [hu])
    have sums : ∀ f : V → ℝ, ∑ v ∈ s, f v = f a + f b + f c + f d := fun f ↦ by
      rw [hsd, Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
        Finset.sum_pair hcd]
      ring
    have memC : p ∈ C ∧ q ∈ C ∧ r ∈ C ∧ u ∈ C := by simp [hCd]
    set t₁₁ : Finset (Finset V × ℤ) := {p, q, u} with h₁₁
    set t₂₂ : Finset (Finset V × ℤ) := {p, r, u} with h₂₂
    have m₁ : t₁₁ ∈ ({t₁₁, t₂₂} : Finset _) := by simp
    have m₂ : t₂₂ ∈ ({t₁₁, t₂₂} : Finset _) := by simp
    have hgd₁ : 0 < g t₁₁ d := (hg t₁₁ m₁).2.1 d (by simp [hsd]) (by simp [hU, had.symm, hbd.symm])
    have hgd₂ : 0 < g t₂₂ d := (hg t₂₂ m₂).2.1 d (by simp [hsd]) (by simp [hU, had.symm, hbd.symm])
    have hgb₁ : g t₁₁ b < 0 := (hg t₁₁ m₁).1 b (by simp [hU])
    have hgb₂ : g t₂₂ b < 0 := (hg t₂₂ m₂).1 b (by simp [hU])
    have e₁p := (hg t₁₁ m₁).2.2.2 p (by simp [h₁₁])
    have e₁q := (hg t₁₁ m₁).2.2.2 q (by simp [h₁₁])
    have e₁u := (hg t₁₁ m₁).2.2.2 u (by simp [h₁₁])
    have e₂p := (hg t₂₂ m₂).2.2.2 p (by simp [h₂₂])
    have e₂r := (hg t₂₂ m₂).2.2.2 r (by simp [h₂₂])
    have e₂u := (hg t₂₂ m₂).2.2.2 u (by simp [h₂₂])
    have l₁r := (hg t₁₁ m₁).2.2.1 r memC.2.2.1
    have l₂q := (hg t₂₂ m₂).2.2.1 q memC.2.1
    have hone : ∑ v ∈ s, g t₁₁ v * z v = 0 ∨ ∑ v ∈ s, g t₂₂ v * z v = 0 := by
      rcases Finset.mem_insert.1 ht₁T with h | h
      · exact Or.inl (h ▸ ht₁)
      · exact Or.inr (Finset.mem_singleton.1 h ▸ ht₁)
    have L₁ := hle t₁₁ m₁
    have L₂ := hle t₂₂ m₂
    simp only [sums] at e₁p e₁q e₁u e₂p e₂r e₂u l₁r l₂q hone L₁ L₂
    simp [place_of_notMem, hp, hq, hr, hu, hab, hab.symm, hac, hac.symm, had, had.symm, hbc,
      hbc.symm, hbd, hbd.symm, hcd, hcd.symm] at e₁p e₁q e₁u e₂p e₂r e₂u l₁r l₂q
    rcases le_or_gt (z c * place p a) (z a * place p c) with hδ | hδ
    · -- the triangle away from `r`
      set α := z c / place p c with hα
      set δ := z b / place u b with hδd
      set β := (z a - α * place p a) / place q a with hβd
      have hzc : z c = α * place p c := (div_mul_cancel₀ _ ppc.ne').symm
      have hzb : z b = δ * place u b := (div_mul_cancel₀ _ pub.ne').symm
      have hza : z a = α * place p a + β * place q a := by
        rw [hβd, div_mul_cancel₀ _ pqa.ne']
        ring
      have hβ : 0 ≤ β := by
        refine div_nonneg (sub_nonneg.2 (le_of_mul_le_mul_right ?_ ppc)) pqa.le
        calc α * place p a * place p c = z c * place p a := by rw [hzc]; ring
          _ ≤ z a * place p c := hδ
      have hzd : z d = β * place q d + δ * place u d := by
        rw [hza, hzb, hzc] at hone L₁
        refine sub_eq_zero.1 (eq_zero_of_planes (a := g t₁₁ d) (b := g t₂₂ d)
          (e := -(β * (g t₂₂ a * place q a + g t₂₂ d * place q d))) (by positivity) ?_ ?_
          (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hβ l₂q)))
        · linear_combination L₁ - α * e₁p - β * e₁q - δ * e₁u
        · exact hone.imp (fun h ↦ by linear_combination h - α * e₁p - β * e₁q - δ * e₁u)
            fun h ↦ by linear_combination h - α * e₂p - δ * e₂u
      refine ⟨t₁₁, m₁, mem_convexHull_three hz (hCe p memC.1) (hCe q memC.2.1)
        (hCe u memC.2.2.2) (div_nonneg (hzn c) ppc.le) hβ (div_nonneg (hzn b) pub.le)
        fun v hv ↦ ?_⟩
      simp only [hsd, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with e | e | e | e <;> subst v <;>
        simp [place_of_notMem, hp, hq, hu, hab, hab.symm, hac.symm, had, had.symm, hbc,
          hbc.symm, hbd, hcd, hcd.symm]
      all_goals assumption
    · -- the triangle away from `q`
      set α := z a / place p a with hα
      set δ := z d / place u d with hδd
      set β := (z c - α * place p c) / place r c with hβd
      have hza : z a = α * place p a := (div_mul_cancel₀ _ ppa.ne').symm
      have hzd : z d = δ * place u d := (div_mul_cancel₀ _ pud.ne').symm
      have hzc : z c = α * place p c + β * place r c := by
        rw [hβd, div_mul_cancel₀ _ prc.ne']
        ring
      have hβ : 0 ≤ β := by
        refine div_nonneg (sub_nonneg.2 (le_of_mul_le_mul_right ?_ ppa)) prc.le
        calc α * place p c * place p a = z a * place p c := by rw [hza]; ring
          _ ≤ z c * place p a := hδ.le
      have hzb : z b = β * place r b + δ * place u b := by
        rw [hza, hzc, hzd] at hone L₂
        refine sub_eq_zero.1 (eq_zero_of_planes (a := g t₂₂ b) (b := g t₁₁ b)
          (e := -(β * (g t₁₁ b * place r b + g t₁₁ c * place r c)))
          (mul_pos_of_neg_of_neg hgb₂ hgb₁) ?_ ?_
          (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hβ l₁r)))
        · linear_combination L₂ - α * e₂p - β * e₂r - δ * e₂u
        · exact hone.symm.imp (fun h ↦ by linear_combination h - α * e₂p - β * e₂r - δ * e₂u)
            fun h ↦ by linear_combination h - α * e₁p - δ * e₁u
      refine ⟨t₂₂, m₂, mem_convexHull_three hz (hCe p memC.1) (hCe r memC.2.2.1)
        (hCe u memC.2.2.2) (div_nonneg (hzn a) ppa.le) hβ (div_nonneg (hzn d) pud.le)
        fun v hv ↦ ?_⟩
      simp only [hsd, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with e | e | e | e <;> subst v <;>
        simp [place_of_notMem, hp, hr, hu, hab, hab.symm, hac, had, had.symm, hbc,
          hbc.symm, hbd.symm, hcd, hcd.symm]
      all_goals assumption

/-- In its tetrahedron the disc of a curve is the zero set of the largest of finitely many forms,
negative on the part cut off and positive on the rest. -/
theorem IsReduced.exists_fold (hR : P.IsReduced) (hs : s ∈ K.tets) (hC : C ∈ P.curvesIn s) :
    ∃ (G : Finset (V → ℝ)) (hG : G.Nonempty),
      (∀ γ ∈ G, (∀ v ∈ curvePart s C, γ v < 0) ∧ ∀ v ∈ s, v ∉ curvePart s C → 0 < γ v) ∧
      curveDisc s C =
        {z | PLDisc.IsWeight s z ∧ G.sup' hG (fun γ ↦ ∑ v ∈ s, γ v * z v) = 0} := by
  classical
  have hT := hR.isTriangulation_cells hs hC
  obtain ⟨hmem, -, -, hedge⟩ := hR.curve_edges hs hC
  have hCe : ∀ y ∈ C, y.1.card = 2 ∧ y.1 ⊆ s := fun y hy ↦
    ⟨P.card_fst (hmem y hy).1, (hmem y hy).2⟩
  have hsep : ∀ y ∈ C, ∃ a ∈ curvePart s C, a ∈ y.1 := fun y hy ↦ by
    obtain ⟨a, b, hab, e⟩ := Finset.card_eq_two.1 (hCe y hy).1
    have hmab := (hedge ((hCe y hy).2 (by simp [e])) ((hCe y hy).2 (by simp [e])) hab).1 ⟨y, hy, e⟩
    by_cases ha : a ∈ curvePart s C
    · exact ⟨a, ha, by simp [e]⟩
    · exact ⟨b, not_not.1 fun hb ↦ hmab (iff_of_false ha hb), by simp [e]⟩
  have hne : (cells s C).Nonempty := by
    obtain ⟨x, rfl⟩ := (mem_curvesIn hs).1 hC
    obtain ⟨t, ht, -⟩ := hT.basic.2.1 x (self_mem_curve hs x)
    exact ⟨t, ht⟩
  choose! g hg using fun t (ht : t ∈ cells s C) ↦ hT.exists_signed_form hCe hsep ht
  refine ⟨(cells s C).image g, hne.image g, fun γ hγ ↦ ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hγ
    exact ⟨(hg t ht).1, (hg t ht).2.1⟩
  ext z
  constructor
  · intro hz
    refine ⟨hR.isWeight_of_mem_curveDisc hs hC hz, ?_⟩
    simp only [curveDisc, mem_iUnion] at hz
    obtain ⟨t, ht, hz⟩ := hz
    obtain ⟨w, hw, rfl⟩ := PLDisc.exists_weight_of_mem_convexHull hz
    refine le_antisymm (Finset.sup'_le _ _ fun γ hγ ↦ ?_)
      ((le_of_eq ?_).trans (Finset.le_sup' _ (Finset.mem_image_of_mem g ht)))
    · obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 hγ
      rw [sum_mul_sum_place]
      exact Finset.sum_nonpos fun y hy ↦ mul_nonpos_of_nonneg_of_nonpos (hw.nonneg y)
        ((hg t' ht').2.2.1 y ((hT.basic.1 t ht).1 hy))
    · rw [sum_mul_sum_place]
      exact (Finset.sum_eq_zero fun y hy ↦ by rw [(hg t ht).2.2.2 y hy, mul_zero]).symm
  rintro ⟨hz, h0⟩
  obtain ⟨γ, hγ, hγz⟩ := Finset.exists_mem_eq_sup' (hne.image g) fun γ ↦ ∑ v ∈ s, γ v * z v
  obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.1 hγ
  simp only [curveDisc, mem_iUnion, exists_prop]
  exact hT.exists_mem_convexHull hCe hg hz (fun t ht ↦
    (Finset.le_sup' (fun γ ↦ ∑ v ∈ s, γ v * z v) (Finset.mem_image_of_mem g ht)).trans h0.le)
    ⟨t₁, ht₁, hγz.symm.trans h0⟩

/-- The discs of different curves of a tetrahedron are disjoint. -/
theorem IsReduced.disjoint_curveDisc (hR : P.IsReduced) (hs : s ∈ K.tets) (hC : C ∈ P.curvesIn s)
    (hC' : C' ∈ P.curvesIn s) (hne : C ≠ C') : Disjoint (curveDisc s C) (curveDisc s C') := by
  rw [Set.disjoint_left]
  intro z hz hz'
  simp only [curveDisc, mem_iUnion] at hz hz'
  obtain ⟨t, ht, hz⟩ := hz
  obtain ⟨t', ht', hz'⟩ := hz'
  obtain ⟨w, hw, e⟩ := PLDisc.exists_weight_of_mem_convexHull hz
  obtain ⟨w', hw', e'⟩ := PLDisc.exists_weight_of_mem_convexHull hz'
  obtain rfl := hR.weight_eq_of_mem_tet hs hC hC' ht ht' hw hw' (e.trans e'.symm)
  obtain ⟨y, hy, hpos⟩ : ∃ y ∈ t, w y ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (hw.sum_eq ▸ one_ne_zero)
  exact hne (curve_unique hs hC hC' (((hR.isTriangulation_cells hs hC).basic.1 t ht).1 hy)
    (((hR.isTriangulation_cells hs hC').basic.1 t' ht').1
      (by_contra fun h ↦ hpos (hw'.eq_zero y h))))

/-- On a tetrahedron the surface consists of the discs of its curves. -/
theorem IsReduced.discSpace_inter_closedSimplex [Fintype V] (hR : P.IsReduced) (hs : s ∈ K.tets) :
    P.discSpace ∩ closedSimplex s = ⋃ C ∈ P.curvesIn s, curveDisc s C := by
  refine Subset.antisymm ?_ fun z hz ↦ ?_
  · rintro z ⟨hz, -, hzs⟩
    simp only [discSpace, mem_iUnion] at hz
    obtain ⟨t, ht, hz⟩ := hz
    obtain ⟨s', hs', C', hC', htc⟩ := mem_disc.1 ht
    obtain ⟨w, hw, rfl⟩ := PLDisc.exists_weight_of_mem_convexHull hz
    set A := {y ∈ t | w y ≠ 0} with hA
    have hAf : ∀ y ∈ A, y.1 ⊆ s := fun y hy v hv ↦ by
      rw [hA, Finset.mem_filter] at hy
      by_contra hvs
      have h0 := hzs v hvs
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
      exact mul_ne_zero hy.2 (place_pos hv).ne' ((Finset.sum_eq_zero_iff_of_nonneg
        fun y _ ↦ mul_nonneg (hw.nonneg y) (place_nonneg y v)).1 h0 y hy.1)
    obtain ⟨x, hx⟩ : A.Nonempty := by
      obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw.sum_eq ▸ one_ne_zero)
      exact ⟨x, Finset.mem_filter.2 ⟨hx, hx0⟩⟩
    obtain ⟨C₁, hC₁, t₁, ht₁, hA₁⟩ := hR.exists_cell_of_subset hs hs' hC' htc
      (Finset.filter_subset (fun y ↦ w y ≠ 0) t) hAf ⟨x, hx⟩
    obtain ⟨hwA, heA⟩ := hw.restrict (x := place) (Finset.filter_subset (fun y ↦ w y ≠ 0) t)
      fun y hy hyA ↦ by_contra fun h ↦ hyA (Finset.mem_filter.2 ⟨hy, h⟩)
    simp only [curveDisc, mem_iUnion]
    exact ⟨C₁, hC₁, t₁, ht₁, heA ▸ convexHull_mono (image_mono hA₁) (hwA.sum_mem_convexHull _)⟩
  · simp only [mem_iUnion] at hz
    obtain ⟨C, hC, hz⟩ := hz
    have hw := hR.isWeight_of_mem_curveDisc hs hC hz
    refine ⟨?_, ⟨hw.nonneg, ?_⟩, hw.eq_zero⟩
    · rw [discSpace_eq]
      exact mem_biUnion hs (mem_biUnion hC hz)
    · rw [← hw.sum_eq]
      exact (Finset.sum_subset (Finset.subset_univ s) fun v _ hv ↦ hw.eq_zero v hv).symm

end Canon.TetraComplex.Pattern
