/-
Maps of space that carry edges of ribbon tangles to edges.
-/
import Canon.Lemmas.RibbonTangleFunctor.ImmersionPath
import Canon.Lemmas.RibbonTangleFunctor.NormalField
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Maps that carry edges to edges

A smooth map of space carries an edge of a ribbon tangle to an edge of another one when the
velocities and the side vectors correspond up to positive factors and multiples of the velocity.

## Main definitions

* `RibbonTangle.mapPoint F`: the action of a map `F` of space on points of edge figures.
* `RibbonTangle.CarriesEdge F c t c' t'`: the map `F` carries the edge of `c` at `t` to that of `c'`
  at `t'`.

## Main results

* `RibbonTangle.edgeFigure_eq`: the edge figure of a tangle whose edges come from other tangles.
* `RibbonTangle.carriesEdge_of_comp`: maps that carry the sheet of a component to the sheet of
  another one carry edges to edges.
* `RibbonTangle.edgeFigure_eq_of_param`: the edge figure of a tangle that is put together from other
  tangles.
-/

open Set Topology RibbonGraphB
open scoped ContDiff

noncomputable section

universe u

namespace ComparisonTheorems.RibbonTangleFunctor.RibbonTangle

open ComparisonTheorems.RibbonTangleFunctor

variable {V : Type u}

/-- The action of a map of space on points of edge figures. -/
def mapPoint (F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V :=
  (F z.1, fderiv ℝ F z.1 z.2.1, fderiv ℝ F z.1 z.2.2.1, z.2.2.2)

/-- The map `F` of space carries the edge of the component `c` of `T` at the parameter `t` to the
edge of the component `c'` of `T'` at `t'`, with its direction, its side and its colour. -/
structure CarriesEdge (F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T T' : RibbonTangle V)
    (c : Fin T.bands ⊕ Fin T.annuli) (t : ℝ) (c' : Fin T'.bands ⊕ Fin T'.annuli) (t' : ℝ) :
    Prop where
  label : T'.label c' = T.label c
  edge : F (T.edge c t) = T'.edge c' t'
  velocity : ∃ x > (0 : ℝ), fderiv ℝ F (T.edge c t) (deriv (T.edge c) t) = x • deriv (T'.edge c') t'
  side : ∃ y > (0 : ℝ), ∃ r : ℝ, fderiv ℝ F (T.edge c t) (T.side c t) =
    y • T'.side c' t' + r • deriv (T'.edge c') t'

variable {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {T T' : RibbonTangle V} {c : Fin T.bands ⊕ Fin T.annuli}
  {t : ℝ} {c' : Fin T'.bands ⊕ Fin T'.annuli} {t' : ℝ}

/-- The points of the edge figure over a parameter of an edge. -/
theorem CarriesEdge.mem_iff (h : CarriesEdge F T T' c t c' t')
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V) :
    (∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ r : ℝ, z = (T'.edge c' t', x • deriv (T'.edge c') t',
      y • T'.side c' t' + r • deriv (T'.edge c') t', T'.label c')) ↔
    ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ r : ℝ, z = mapPoint F (T.edge c t, x • deriv (T.edge c) t,
      y • T.side c t + r • deriv (T.edge c) t, T.label c) := by
  obtain ⟨x₀, hx₀, h1⟩ := h.velocity
  obtain ⟨y₀, hy₀, r₀, h2⟩ := h.side
  have h3 : ∀ x y r : ℝ, mapPoint F (T.edge c t, x • deriv (T.edge c) t,
      y • T.side c t + r • deriv (T.edge c) t, T.label c) = (T'.edge c' t',
        (x * x₀) • deriv (T'.edge c') t', (y * y₀) • T'.side c' t' +
          (y * r₀ + r * x₀) • deriv (T'.edge c') t', T'.label c') := fun x y r => by
    simp only [mapPoint, map_smul, map_add, h1, h2, h.edge, h.label]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · simp only [smul_smul]
    · simp only [smul_add, smul_smul, add_smul, add_assoc]
  constructor
  · rintro ⟨x, hx, y, hy, r, rfl⟩
    refine ⟨x / x₀, div_pos hx hx₀, y / y₀, div_pos hy hy₀, (r - y / y₀ * r₀) / x₀, ?_⟩
    rw [h3]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · simp only [div_mul_cancel₀ _ hx₀.ne']
    · simp only [div_mul_cancel₀ _ hx₀.ne', div_mul_cancel₀ _ hy₀.ne', add_sub_cancel]
  · rintro ⟨x, hx, y, hy, r, rfl⟩
    exact ⟨x * x₀, mul_pos hx hx₀, y * y₀, mul_pos hy hy₀, _, h3 x y r⟩

/-- **The edge figure of a tangle whose edges come from other tangles.** -/
theorem edgeFigure_eq {ι : Type*} {S : ι → RibbonTangle V} {G : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : ∀ c', ∀ t' ∈ Icc (0 : ℝ) 1, ∃ i c, ∃ t ∈ Icc (0 : ℝ) 1,
      CarriesEdge (G i) (S i) T' c t c' t')
    (h' : ∀ i c, ∀ t ∈ Icc (0 : ℝ) 1, ∃ c', ∃ t' ∈ Icc (0 : ℝ) 1,
      CarriesEdge (G i) (S i) T' c t c' t') :
    T'.edgeFigure = ⋃ i, mapPoint (G i) '' (S i).edgeFigure := by
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨c', t', ht', hz⟩
    obtain ⟨i, c, t, ht, hc⟩ := h c' t' ht'
    obtain ⟨x, hx, y, hy, r, rfl⟩ := (hc.mem_iff z).1 hz
    exact ⟨i, _, ⟨c, t, ht, x, hx, y, hy, r, rfl⟩, rfl⟩
  · rintro ⟨i, _, ⟨c, t, ht, x, hx, y, hy, r, rfl⟩, rfl⟩
    obtain ⟨c', t', ht', hc⟩ := h' i c t ht
    exact ⟨c', t', ht', (hc.mem_iff _).2 ⟨x, hx, y, hy, r, rfl⟩⟩

/-- **Maps that carry a component to a component carry edges to edges.**  The paths `q₁` and `q₂`
are the images in the parameters of `c'` of the paths along and across the edge of `c`. -/
theorem carriesEdge_of_comp (hl : T'.label c' = T.label c) (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : (t', (0 : ℝ)) ∈ T'.strip c') (hF : DifferentiableAt ℝ F (T.edge c t))
    (hF' : Function.Injective (fderiv ℝ F (T.edge c t))) {q₁ : ℝ → ℝ} {q₂ : ℝ → ℝ × ℝ}
    (h₁ : ContinuousWithinAt q₁ (Icc 0 1) t) (hm : MonotoneOn q₁ (Icc 0 1)) (h₁t : q₁ t = t')
    (he₁ : ∀ s ∈ Icc (0 : ℝ) 1, F (T.edge c s) = T'.edge c' (q₁ s))
    (h₂ : ContinuousWithinAt q₂ (Icc 0 1) 0) (hp : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (q₂ s).2)
    (h₂t : q₂ 0 = (t', 0)) (he₂ : ∀ s ∈ Icc (0 : ℝ) 1, F (T.surf c (t, s)) = T'.surf c' (q₂ s)) :
    CarriesEdge F T T' c t c' t' := by
  have hstrict : HasStrictFDerivAt (T'.surf c') (fderiv ℝ (T'.surf c') (t', 0)) (t', 0) :=
    (T'.contDiff_surf c').contDiffAt.hasStrictFDerivAt (by simp)
  have hinj := T'.injective_fderiv_surf ht'
  have hind := linearIndependent_pair_map hF'
    (T.linearIndependent_edge (T.mem_strip_of_mem (c := c) ht ⟨le_rfl, zero_le_one⟩))
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- along the edge
  obtain ⟨x, hx, hx'⟩ : ∃ x : ℝ, 0 ≤ x ∧
      fderiv ℝ F (T.edge c t) (deriv (T.edge c) t) = x • deriv (T'.edge c') t' := by
    have hγ : HasDerivAt (T.edge c) (deriv (T.edge c) t) t :=
      ((T.contDiff_edge c).differentiable (by simp) t).hasDerivAt
    have h3 : HasDerivWithinAt (fun s => T'.surf c' (q₁ s, 0))
        (fderiv ℝ F (T.edge c t) (deriv (T.edge c) t)) (Icc 0 1) t :=
      (hF.hasFDerivAt.comp_hasDerivAt t hγ).hasDerivWithinAt.congr (fun s hs => (he₁ s hs).symm)
        (he₁ t ht).symm
    obtain ⟨k, hk, hk'⟩ := exists_hasDerivWithinAt_of_comp (q := fun s => (q₁ s, (0 : ℝ)))
      (uniqueDiffOn_Icc_zero_one t ht) (by rw [h₁t]; exact hstrict) hinj
      (h₁.prodMk continuousWithinAt_const) h3
    have h4 : HasDerivWithinAt q₁ k.1 (Icc 0 1) t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hk
    have h5 : HasDerivWithinAt (fun _ => (0 : ℝ)) k.2 (Icc 0 1) t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hk
    have h6 : k.2 = 0 :=
      (uniqueDiffOn_Icc_zero_one t ht).eq_deriv _ h5 (hasDerivWithinAt_const t _ (0 : ℝ))
    refine ⟨k.1, ?_, ?_⟩
    · rw [← h4.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
      exact hm.derivWithin_nonneg
    · rw [← hk', fderiv_surf_apply, h6, zero_smul, add_zero]
  -- across the edge
  obtain ⟨y, hy, r, hy'⟩ : ∃ y : ℝ, 0 ≤ y ∧ ∃ r : ℝ,
      fderiv ℝ F (T.edge c t) (T.side c t) = y • T'.side c' t' + r • deriv (T'.edge c') t' := by
    have hσ : HasDerivAt (fun s => T.surf c (t, s)) (T.side c t) 0 :=
      ((T.contDiff_surf c).differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt 0
        (HasDerivAt.prodMk (hasDerivAt_const _ t) (hasDerivAt_id (0 : ℝ)))
    have h3 : HasDerivWithinAt (fun s => T'.surf c' (q₂ s))
        (fderiv ℝ F (T.edge c t) (T.side c t)) (Icc 0 1) 0 :=
      (HasFDerivAt.comp_hasDerivAt (0 : ℝ) hF.hasFDerivAt hσ).hasDerivWithinAt.congr
        (fun s hs => (he₂ s hs).symm) (he₂ 0 h01).symm
    obtain ⟨k, hk, hk'⟩ := exists_hasDerivWithinAt_of_comp (uniqueDiffOn_Icc_zero_one 0 h01)
      (by rw [h₂t]; exact hstrict) hinj h₂ h3
    have h4 : HasDerivWithinAt (fun s => (q₂ s).2) k.2 (Icc 0 1) 0 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 hk
    refine ⟨k.2, ?_, k.1, ?_⟩
    · have h5 : IsLocalMinOn (fun s => (q₂ s).2) (Icc 0 1) 0 := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [h₂t]
        exact hp s hs
      have h6 := h5.hasFDerivWithinAt_nonneg h4.hasFDerivWithinAt
        (mem_posTangentConeAt_of_segment_subset (y := (1 : ℝ)) (by simp [segment_eq_Icc]))
      simpa using h6
    · rw [← hk', fderiv_surf_apply, add_comm]
  rw [hx', hy', LinearIndependent.pair_iff] at hind
  refine ⟨hl, (he₁ t ht).trans (by rw [h₁t]), ⟨x, hx.lt_of_ne' ?_, hx'⟩, y, hy.lt_of_ne' ?_, r, hy'⟩
  · rintro rfl
    exact one_ne_zero (hind 1 0 (by simp)).1
  · rintro rfl
    by_cases hx0 : x = 0
    · subst hx0
      exact one_ne_zero (hind 1 0 (by simp)).1
    · refine one_ne_zero (hind (-(r / x)) 1 ?_).2
      simp only [zero_smul, zero_add, smul_smul, one_mul]
      rw [neg_mul, div_mul_cancel₀ _ hx0, neg_smul, neg_add_cancel]

/-- On an annulus the parameter of an edge counts up to integers. -/
theorem CarriesEdge.add_int {j' : Fin T'.annuli} (h : CarriesEdge F T T' c t (.inr j') t') (n : ℤ) :
    CarriesEdge F T T' c t (.inr j') (t' + n) := by
  have h1 : T'.edge (.inr j') (t' + n) = T'.edge (.inr j') t' := by
    simpa using (T'.periodic_edge j').int_mul n t'
  have h2 : T'.side (.inr j') (t' + n) = T'.side (.inr j') t' := by
    simpa using (T'.periodic_side j').int_mul n t'
  have h3 : deriv (T'.edge (.inr j')) (t' + n) = deriv (T'.edge (.inr j')) t' := by
    simpa using (T'.periodic_deriv_edge j').int_mul n t'
  exact ⟨h.label, h.edge.trans h1.symm, h3 ▸ h.velocity, h3 ▸ h2 ▸ h.side⟩

/-- A map that carries the component `c` into the component `c'`, with the same parameter across the
components, carries the edge to the edge. -/
theorem carriesEdge_of_param (hl : T'.label c' = T.label c) (hF : Differentiable ℝ F)
    (hF' : ∀ p, Function.Injective (fderiv ℝ F p)) {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (hm : MonotoneOn q (Icc 0 1))
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, (q t, s) ∈ T'.strip c')
    (he : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, F (T.sheet c (t, s)) = T'.sheet c' (q t, s))
    (ht : t ∈ Icc (0 : ℝ) 1) : CarriesEdge F T T' c t c' (q t) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have he' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      F (T.surf c (t, s)) = T'.surf c' (q t, s) := fun t ht s hs' => by
    rw [T.surf_eq (T.mem_strip_of_mem ht hs'), T'.surf_eq (hs t ht s hs'), he t ht s hs']
  exact carriesEdge_of_comp hl ht (hs t ht 0 h0) (hF _) (hF' _) (hq t ht) hm rfl
    (fun s hs' => he' s hs' 0 h0) (continuousWithinAt_const.prodMk continuousWithinAt_id)
    (fun s hs' => hs'.1) rfl (he' t ht)

/-- **The edge figure of a tangle that is put together from other tangles.**  Every component `c` of
the tangle `S i` is carried by `G i` into a component of `T'`, with the same parameter across the
components, and these pieces cover the edges of `T'`. -/
theorem edgeFigure_eq_of_param {ι : Type*} {S : ι → RibbonTangle V}
    {G : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hG : ∀ i, Differentiable ℝ (G i))
    (hG' : ∀ i p, Function.Injective (fderiv ℝ (G i) p))
    (h : ∀ i c, ∃ c' q, T'.label c' = (S i).label c ∧ ContinuousOn q (Icc 0 1) ∧
      MonotoneOn q (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, (q t, s) ∈ T'.strip c' ∧
        G i ((S i).sheet c (t, s)) = T'.sheet c' (q t, s))
    (hcov : ∀ c', ∀ t' ∈ Icc (0 : ℝ) 1, ∃ i c, ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1,
      G i ((S i).sheet c (t, s)) = T'.sheet c' (t', 0)) :
    T'.edgeFigure = ⋃ i, mapPoint (G i) '' (S i).edgeFigure := by
  choose c' q hl hq hm he using h
  have h1 : ∀ i c, ∀ t ∈ Icc (0 : ℝ) 1, CarriesEdge (G i) (S i) T' c t (c' i c) (q i c t) :=
    fun i c t ht => carriesEdge_of_param (hl i c) (hG i) (hG' i) (hq i c) (hm i c)
      (fun t ht s hs => (he i c t ht s hs).1) (fun t ht s hs => (he i c t ht s hs).2) ht
  have h2 : ∀ i c, ∀ t ∈ Icc (0 : ℝ) 1, ∀ n : ℤ, (n = 0 ∨ (c' i c).isRight = true) →
      CarriesEdge (G i) (S i) T' c t (c' i c) (q i c t + n) := fun i c t ht n hn => by
    rcases hn with rfl | hn
    · simpa using h1 i c t ht
    · obtain ⟨j, hj⟩ := Sum.isRight_iff.1 hn
      have h3 := h1 i c t ht
      rw [hj] at h3 ⊢
      exact h3.add_int n
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine edgeFigure_eq (fun b t' ht' => ?_) fun i c t ht => ?_
  · obtain ⟨i, c, t, ht, s, hs, h3⟩ := hcov b t' ht'
    rw [(he i c t ht s hs).2] at h3
    obtain ⟨rfl, h4, n, h5, h6⟩ := T'.sheet_injective (he i c t ht s hs).1
      (T'.mem_strip_of_mem ht' h0) h3
    refine ⟨i, c, t, ht, ?_⟩
    have h7 := h2 i c t ht (-n) (h6.imp_left (by simp))
    replace h5 : q i c t = t' + n := h5
    rwa [h5, Int.cast_neg, add_neg_cancel_right] at h7
  · rcases hc : c' i c with b | j
    · have h3 := h1 i c t ht
      have h4 := (he i c t ht 0 h0).1
      rw [hc] at h3 h4
      exact ⟨_, _, h4.1, h3⟩
    · have h3 := h2 i c t ht (-⌊q i c t⌋) (Or.inr (by rw [hc]; rfl))
      refine ⟨_, _, ?_, h3⟩
      push_cast
      constructor
      · linarith [Int.floor_le (q i c t)]
      · linarith [Int.lt_floor_add_one (q i c t)]

end ComparisonTheorems.RibbonTangleFunctor.RibbonTangle
