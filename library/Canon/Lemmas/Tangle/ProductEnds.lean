/-
The ends of the factors of a product of tangles match because the product is a tangle.
-/
import Canon.Lemmas.Tangle.CarrierJets
import Canon.Lemmas.Tangle.Product
import Canon.Lemmas.Tangle.ProductWords

/-!
# The ends of the factors of a product

A tangle does not go on beyond its end points, while it does go on on both sides of its other
points.  So if the oriented image of a tangle `T` is the union of those of `T₂` and of `T₁` moved
up by the height of `T₂`, the bottom of `T₁` is the top of `T₂`, with the same directions: the
condition on the ends in `TangleB.IsProduct` follows from the other ones.

## Main results

* `Supplements.not_eventually_mem_carrier_of_end`: a curve with the direction of a tangle at one
  of its end points leaves the tangle there.
* `Supplements.isProduct_iff_orientedCarrier_eq`: products without the condition on the ends.
-/

open Set Filter TangleB
open scoped Topology

namespace Supplements

variable {a c a₁ c₁ a₂ c₂ : ℕ}

/-- Around a parameter at which it has a positive derivative, a function is smaller before and
larger after it. -/
private theorem eventually_lt_and_lt {f : ℝ → ℝ} {d t₀ : ℝ} (h : HasDerivAt f d t₀) (hd : 0 < d) :
    ∀ᶠ t in 𝓝 t₀, (t < t₀ → f t < f t₀) ∧ (t₀ < t → f t₀ < f t) := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 h).eventually (lt_mem_nhds hd)
  rw [eventually_nhdsWithin_iff] at h1
  filter_upwards [h1] with t ht
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · have := ht hlt.ne
    rw [slope_def_field, div_pos_iff] at this
    rcases this with h2 | h2 <;> linarith [h2.1, h2.2]
  · have := ht hlt.ne'
    rw [slope_def_field, div_pos_iff] at this
    rcases this with h2 | h2 <;> linarith [h2.1, h2.2]

/-- **A tangle does not go on beyond its end points**: a curve which passes through an end point
in the direction of the tangle does not stay in the image of the tangle. -/
theorem not_eventually_mem_carrier_of_end (A : TangleB a c) {i : Fin a} {t₀ : ℝ}
    (ht₀ : t₀ = 0 ∨ t₀ = 1) {β : ℝ → ℝ × ℝ × ℝ} {s₀ k : ℝ} (hk : 0 < k)
    (hβ : HasDerivAt β (k • deriv (A.arc i) t₀) s₀) (h0 : β s₀ = A.arc i t₀) :
    ¬ ∀ᶠ s in 𝓝 s₀, β s ∈ A.carrier := by
  intro hmem
  have ht : t₀ ∈ Icc (0 : ℝ) 1 := by rcases ht₀ with rfl | rfl <;> simp
  obtain ⟨L, hL⟩ := SeparatingDual.exists_eq_one (R := ℝ) (A.arc_deriv_ne_zero i t₀ ht)
  have hα : HasDerivAt (fun t => L (A.arc i t)) 1 t₀ := by
    have := L.hasFDerivAt.comp_hasDerivAt t₀
      ((A.arc_contDiff i).differentiable (by simp) t₀).hasDerivAt
    rwa [hL] at this
  have hγ : HasDerivAt (fun s => L (β s)) k s₀ := by
    have := L.hasFDerivAt.comp_hasDerivAt s₀ hβ
    rwa [map_smul, hL, smul_eq_mul, mul_one] at this
  obtain ⟨ε, hε, hεt⟩ := Metric.eventually_nhds_iff.1 (eventually_lt_and_lt hα one_pos)
  obtain ⟨U, hU, hUa, hUc⟩ := A.arc_separated i ht hε
  have hβU : ∀ᶠ s in 𝓝 s₀, β s ∈ U := hβ.continuousAt (by rw [h0]; exact hU)
  have key : ∀ᶠ s in 𝓝 s₀, ∃ t ∈ Icc (0 : ℝ) 1, |t - t₀| < ε ∧ β s = A.arc i t := by
    filter_upwards [hβU, hmem] with s hs hsA
    rcases hsA with h | h
    · obtain ⟨i', h⟩ := mem_iUnion.1 h
      obtain ⟨t, ht, e⟩ := h
      obtain ⟨rfl, hlt⟩ := hUa i' t ht (by rw [e]; exact hs)
      exact ⟨t, ht, hlt, e.symm⟩
    · obtain ⟨j, h⟩ := mem_iUnion.1 h
      obtain ⟨t, e⟩ := h
      exact absurd (by rw [e]; exact hs) (hUc j t)
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 (key.and (eventually_lt_and_lt hγ hk))
  rcases ht₀ with rfl | rfl
  · obtain ⟨⟨t, ht, hlt, e⟩, h1, -⟩ := hδs (y := s₀ - δ / 2) (by
      rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
    have h2 := h1 (by linarith)
    rw [e, h0] at h2
    rcases ht.1.eq_or_lt with rfl | h3
    · exact lt_irrefl _ h2
    · exact lt_asymm h2 ((hεt (by rwa [Real.dist_eq])).2 h3)
  · obtain ⟨⟨t, ht, hlt, e⟩, -, h1⟩ := hδs (y := s₀ + δ / 2) (by
      rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
    have h2 := h1 (by linarith)
    rw [e, h0] at h2
    rcases ht.2.eq_or_lt with rfl | h3
    · exact lt_irrefl _ h2
    · exact lt_asymm h2 ((hεt (by rwa [Real.dist_eq])).1 h3)

/-- Through every point of a tangle which is not an end point runs a curve which stays in the
tangle, in the direction of the tangle. -/
theorem exists_curve_of_mem_orientedCarrier (T : TangleB a c) {p v : ℝ × ℝ × ℝ}
    (h : (p, v) ∈ T.orientedCarrier) (h0 : p.2.2 ≠ 0) (h1 : p.2.2 ≠ T.height) :
    ∃ (γ : ℝ → ℝ × ℝ × ℝ) (s₀ k : ℝ), 0 < k ∧ γ s₀ = p ∧ HasDerivAt γ (k • v) s₀ ∧
      ∀ᶠ s in 𝓝 s₀, γ s ∈ T.carrier := by
  rcases h with ⟨i, t, ht, k, hk, e⟩ | ⟨j, t, k, hk, e⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have hz := (T.arc_zero_mem i).2.2.2
    have hz' := (T.arc_one_mem i).2.2.2
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩
      · rintro rfl
        exact hz.elim h0 h1
      · rintro rfl
        exact hz'.elim h0 h1
    refine ⟨T.arc i, t, k⁻¹, inv_pos.2 hk, rfl, ?_, ?_⟩
    · rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
      exact ((T.arc_contDiff i).differentiable (by simp) t).hasDerivAt
    · filter_upwards [isOpen_Ioo.mem_nhds ht'] with s hs
      exact Or.inl (mem_iUnion.2 ⟨i, s, Ioo_subset_Icc_self hs, rfl⟩)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    refine ⟨T.circle j, t, k⁻¹, inv_pos.2 hk, rfl, ?_, ?_⟩
    · rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
      exact ((T.circle_contDiff j).differentiable (by simp) t).hasDerivAt
    · exact Eventually.of_forall fun s => Or.inr (mem_iUnion.2 ⟨j, s, rfl⟩)

/-- The condition on the ends in one direction: an end point `e` of a tangle `A`, moved by `u` to a
point of the tangle `T` which is not an end point of `T`, lies on the closed set `B` as well if
near this point `T` consists of points of `B` and of moved points of `A`. -/
private theorem mem_of_end {A : TangleB a c} {T : TangleB a₁ c₁} {B : Set (ℝ × ℝ × ℝ)}
    (hB : IsClosed B) {e u v : ℝ × ℝ × ℝ} (he : e.2.2 = 0 ∨ e.2.2 = A.height)
    (hA : (e, v) ∈ A.orientedCarrier) (hT : (e + u, v) ∈ T.orientedCarrier)
    (h0 : (e + u).2.2 ≠ 0) (h1 : (e + u).2.2 ≠ T.height)
    (hsub : ∀ q ∈ T.carrier, q ∈ B ∨ q - u ∈ A.carrier) : e + u ∈ B := by
  by_contra hnot
  obtain ⟨i, t, ht, rfl, k, hk, rfl⟩ := (A.mem_orientedCarrier_face_iff he).1 hA
  obtain ⟨γ, s₀, l, hl, hγ0, hγ, hmem⟩ := exists_curve_of_mem_orientedCarrier T hT h0 h1
  refine not_eventually_mem_carrier_of_end A ht (β := fun s => γ s - u) (s₀ := s₀)
    (mul_pos hl hk) ?_ (by rw [hγ0, add_sub_cancel_right]) ?_
  · rw [mul_smul]
    exact hγ.sub_const u
  · filter_upwards [hmem, hγ.continuousAt (by rw [hγ0]; exact hB.isOpen_compl.mem_nhds hnot)]
      with s hs hs'
    exact (hsub _ hs).resolve_left hs'

/-- **The ends of the factors of a product match by themselves**: if the boxes fit and the
oriented image of the tangle `T` is the union of that of `T₂` and of that of `T₁` moved up by the
height of `T₂`, then `T` is a product of `T₁` and `T₂`; the bottom of `T₁` is then the top of `T₂`,
with the same directions, because `T` has no end points inside its box. -/
theorem isProduct_iff_orientedCarrier_eq {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T : TangleB a c} :
    IsProduct T₁ T₂ T ↔
      T₁.width = T₂.width ∧ T.width = T₂.width ∧ T.height = T₁.height + T₂.height ∧
        T.orientedCarrier =
          T₂.orientedCarrier ∪ (fun q => (q.1 + (0, 0, T₂.height), q.2)) '' T₁.orientedCarrier := by
  refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩, fun ⟨hw, hw', hh, hT⟩ =>
    ⟨hw, hw', hh, fun x v => ?_, hT⟩⟩
  have e0 : ((x, 0, 0) : ℝ × ℝ × ℝ) + (0, 0, T₂.height) = (x, 0, T₂.height) := by simp
  have hsub : ∀ q ∈ T.carrier, q ∈ T₂.carrier ∨ q - (0, 0, T₂.height) ∈ T₁.carrier := by
    intro q hq
    rw [← image_fst_orientedCarrier, hT] at hq
    obtain ⟨_, hq | ⟨r, hr, rfl⟩, rfl⟩ := hq
    · exact Or.inl (T₂.image_fst_orientedCarrier ▸ mem_image_of_mem _ hq)
    · refine Or.inr (T₁.image_fst_orientedCarrier ▸ ⟨r, hr, ?_⟩)
      exact (add_sub_cancel_right _ _).symm
  have h0 : ((x, 0, T₂.height) : ℝ × ℝ × ℝ).2.2 ≠ 0 := T₂.height_pos.ne'
  have h1 : ((x, 0, T₂.height) : ℝ × ℝ × ℝ).2.2 ≠ T.height := by
    rw [hh]
    simpa using T₁.height_pos.ne'
  have hray : ∀ {n m : ℕ} {S : TangleB n m} {p q w : ℝ × ℝ × ℝ}, p ∈ S.carrier →
      (∀ w', (p, w') ∈ S.orientedCarrier → (q, w') ∈ T.orientedCarrier) →
      (q, w) ∈ T.orientedCarrier → (p, w) ∈ S.orientedCarrier := by
    intro n m S p q w hp hS hq
    rw [← image_fst_orientedCarrier] at hp
    obtain ⟨⟨_, w'⟩, hw', rfl⟩ := hp
    obtain ⟨k, hk, rfl⟩ := T.exists_pos_smul_eq_of_mem_orientedCarrier (hS w' hw') hq
    exact S.smul_mem_orientedCarrier hw' hk
  have h₁T : ∀ w, ((x, 0, 0), w) ∈ T₁.orientedCarrier →
      ((x, 0, T₂.height), w) ∈ T.orientedCarrier := fun w hw => by
    rw [hT]
    exact Or.inr ⟨_, hw, Prod.ext e0 rfl⟩
  have h₂T : ∀ w, ((x, 0, T₂.height), w) ∈ T₂.orientedCarrier →
      ((x, 0, T₂.height), w) ∈ T.orientedCarrier := fun w hw => by
    rw [hT]
    exact Or.inl hw
  constructor
  · intro hv
    refine hray ?_ h₂T (h₁T v hv)
    have := mem_of_end (T := T) T₂.isCompact_carrier.isClosed (Or.inl rfl) hv
      (u := (0, 0, T₂.height)) (by rw [e0]; exact h₁T v hv) (by rwa [e0]) (by rwa [e0]) hsub
    rwa [e0] at this
  · intro hv
    refine hray ?_ h₁T (h₂T v hv)
    have hcl : IsClosed ((fun q : ℝ × ℝ × ℝ => q - (0, 0, T₂.height)) ⁻¹' T₁.carrier) :=
      T₁.isCompact_carrier.isClosed.preimage (by fun_prop)
    have := mem_of_end (T := T) hcl (Or.inr rfl) hv (u := 0) (by rw [add_zero]; exact h₂T v hv)
      (by rwa [add_zero]) (by rwa [add_zero]) fun q hq => by
        rw [sub_zero]
        exact (hsub q hq).symm
    rwa [add_zero, mem_preimage, ← e0, add_sub_cancel_right] at this

end Supplements
