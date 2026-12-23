/-
A system of discs of the core of another makes with it one system.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscMove

/-!
# Appending systems of discs

A system of discs in what another leaves may run over the ends of the bands of the other.  Pushed
off these ends it joins the other to one system, whose core is that of the second, colours
included.

## Main results

* `LowDimensionalTopology.DiscSystem.exists_pushed_off_ends`.
* `LowDimensionalTopology.DiscSystem.exists_append`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Topology Function
open Canon (manifoldBoundary IsTopologicalManifoldWithBoundary)

noncomputable section

namespace LowDimensionalTopology

open CylinderPush (Disc Cylinder)

namespace DiscSystem

variable {X : Type} [TopologicalSpace X] (D : DiscSystem X)

/-- The ends are numbered by the disc and the side. -/
abbrev Side : Type := Fin D.num × Bool

/-- The height of an end. -/
def height : Bool → ℝ := fun b => if b then 1 else -1

theorem abs_height (b : Bool) : |height b| = 1 := by cases b <;> simp [height]

/-- The product beside an end in the core. -/
def endCylinder (k : D.Side) (p : Cylinder) : D.core :=
  ⟨D.band (k.1, p.1, height k.2 * (1 + (p.2 : ℝ))), D.band_mem_core_iff.2 (by
    rw [abs_mul, abs_height, one_mul, abs_of_nonneg (by linarith [p.2.2.1])]
    linarith [p.2.2.1])⟩

/-- The product beside an end is embedded. -/
theorem isEmbedding_endCylinder [T2Space X] (k : D.Side) : IsEmbedding (D.endCylinder k) := by
  refine (Continuous.isClosedEmbedding ?_ fun p q h => ?_).isEmbedding
  · exact (D.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _
  · have h' := D.isOpenEmbedding.injective (congrArg Subtype.val h)
    simp only [Prod.mk.injEq, true_and, mul_eq_mul_left_iff] at h'
    exact Prod.ext h'.1 (Subtype.ext (by
      have := h'.2.resolve_right fun h => by simpa [h] using abs_height k.2
      linarith))

/-- Products beside two ends are disjoint. -/
theorem endCylinder_eq {k l : D.Side} {p q : Cylinder}
    (h : D.endCylinder k p = D.endCylinder l q) : k = l := by
  have h' := D.isOpenEmbedding.injective (congrArg Subtype.val h)
  simp only [Prod.mk.injEq] at h'
  obtain ⟨h1, -, h3⟩ := h'
  rcases k with ⟨i, a⟩
  rcases l with ⟨j, b⟩
  obtain rfl : i = j := h1
  cases a <;> cases b <;> simp only [height, if_true, Bool.false_eq_true, if_false] at h3 <;>
    first | rfl | linarith [p.2.2.1, q.2.2.1]

/-- The product beside an end is open but for its far end. -/
theorem isOpen_endCylinder (k : D.Side) :
    IsOpen (D.endCylinder k '' {p | (p.2 : ℝ) < 1}) := by
  have h : D.endCylinder k '' {p | (p.2 : ℝ) < 1} = Subtype.val ⁻¹'
      (D.band '' {p | p.1 = k.1 ∧ height k.2 * p.2.2 ∈ Ioo (0 : ℝ) 2}) := by
    have hsq : height k.2 * height k.2 = 1 := by cases k.2 <;> simp [height]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨_, ⟨rfl, ?_⟩, rfl⟩
      show height k.2 * (height k.2 * (1 + (p.2 : ℝ))) ∈ _
      rw [← mul_assoc, hsq, one_mul]
      exact ⟨by linarith [p.2.2.1], by linarith [show (p.2 : ℝ) < 1 from hp]⟩
    · rintro ⟨⟨i, z, t⟩, ⟨rfl : i = k.1, h0, h2⟩, hx⟩
      simp only at h0 h2 hx
      have h1 : 1 ≤ height k.2 * t := by
        have := D.band_mem_core_iff.1 (hx ▸ x.2)
        simp only at this
        rwa [show |t| = height k.2 * t by rw [← abs_of_pos h0,
          abs_mul, abs_height, one_mul]] at this
      refine ⟨(z, ⟨height k.2 * t - 1, by linarith, by linarith⟩),
        show height k.2 * t - 1 < 1 by linarith, Subtype.ext ?_⟩
      show D.band (k.1, z, height k.2 * (1 + (height k.2 * t - 1))) = x
      rw [← hx, add_sub_cancel, ← mul_assoc, hsq, one_mul]
  rw [h]
  exact (D.isOpenEmbedding.isOpenMap _ ((isOpen_discrete {k.1}).preimage continuous_fst |>.inter
    (isOpen_Ioo.preimage (f := fun p : Fin D.num × Disc × ℝ => height k.2 * p.2.2)
      (by fun_prop)))).preimage continuous_subtype_val

/-- Every boundary point beside an end has the colour of the rim. -/
theorem endCylinder_mem_coreColour_iff (hX : IsTopologicalManifoldWithBoundary 3 X) {ι : Type}
    [Finite ι] {col : ι → Set X} (hc : IsBoundaryColouring col) (k : D.Side) {p : Cylinder}
    (hp : D.endCylinder k p ∈ manifoldBoundary 3 D.core) (j : ι) :
    D.endCylinder k p ∈ D.coreColour col j ↔ D.base k.1 ∈ col j := by
  set x := D.band (k.1, p.1, height k.2 * (1 + (p.2 : ℝ))) with hx
  constructor
  · rintro (h | ⟨q, -, hq, e⟩)
    · exact (D.band_mem_iff hc ((D.band_mem_boundary _).1
        (hc.iUnion_eq.le (mem_iUnion.2 ⟨j, h⟩)))).1 h
    · rwa [D.isOpenEmbedding.injective (e : D.band q = x)] at hq
  · intro h
    rcases (D.mem_manifoldBoundary_core_iff hX).1 hp with hb | ⟨q, hq, e⟩
    · exact Or.inl ((D.band_mem_iff hc ((D.band_mem_boundary _).1 hb)).2 h)
    · refine Or.inr ⟨q, hq, ?_, e⟩
      rwa [D.isOpenEmbedding.injective (e : D.band q = x)]

/-- **A system of the core is pushed off the ends.**  A small band of it avoids after the push
a neighbourhood of the ends, and every colour is kept. -/
theorem exists_pushed_off_ends [CompactSpace X] (hX : IsTopologicalManifoldWithBoundary 3 X)
    (E : DiscSystem D.core) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ φ : D.core ≃ₜ D.core,
      (∀ (ι : Type) (_ : Finite ι) (col : ι → Set X), IsBoundaryColouring col →
        ∀ j x, φ x ∈ D.coreColour col j ↔ x ∈ D.coreColour col j) ∧
      ∀ q : Fin E.num × Disc × ℝ, |q.2.2| ≤ δ →
        (φ (E.band q) : X) ∉ D.band '' {p | |p.2.2| ≤ 3 / 2} := by
  classical
  have := hX.t2Space
  -- a point of each end off the discs
  let bot : D.Side → Disc → D.core := fun k z =>
    D.endCylinder k (z, ⟨0, left_mem_Icc.2 zero_le_one⟩)
  have hpt : ∀ k : D.Side, ∃ z, bot k z ∉ E.band '' {q | q.2.2 = 0} := by
    intro k
    by_contra! hno
    obtain ⟨q, hq0, hq⟩ := hno ⟨0, mem_closedBall_self zero_le_one⟩
    let W : Set D.core := Subtype.val ⁻¹' (D.band ''
      {p | p.1 = k.1 ∧ ‖(p.2.1 : ℂ)‖ < 1 ∧ 0 < height k.2 * p.2.2})
    have hW : IsOpen W := (D.isOpenEmbedding.isOpenMap _
      ((((isOpen_discrete {k.1}).preimage continuous_fst).inter
        ((isOpen_lt (f := fun p : Fin D.num × Disc × ℝ => ‖(p.2.1 : ℂ)‖) (by fun_prop)
          continuous_const).inter
        (isOpen_lt continuous_const
          (g := fun p : Fin D.num × Disc × ℝ => height k.2 * p.2.2) (by fun_prop)))))).preimage
      continuous_subtype_val
    have hqW : E.band q ∈ W := by
      rw [hq]
      exact ⟨(k.1, ⟨0, mem_closedBall_self zero_le_one⟩, _), ⟨rfl, by simp, by
        rw [add_zero, mul_one]
        cases k.2 <;> simp [height]⟩, rfl⟩
    have hlim : Filter.Tendsto (fun s : ℝ => E.band (q.1, q.2.1, s)) (𝓝[≠] 0) (𝓝 (E.band q)) := by
      have hq' : q = (q.1, q.2.1, (0 : ℝ)) := by rw [← show q.2.2 = 0 from hq0]
      rw [hq']
      exact ((E.isOpenEmbedding.continuous.comp (by fun_prop)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    obtain ⟨s, hs, hs0⟩ := ((hlim.eventually (hW.mem_nhds hqW)).and
      (eventually_nhdsWithin_of_forall fun s hs => hs)).exists
    obtain ⟨⟨i, w, t⟩, ⟨rfl : i = k.1, hw, ht⟩, hx⟩ := hs
    have hb : E.band (q.1, q.2.1, s) ∈ manifoldBoundary 3 D.core :=
      (E.band_mem_boundary _).2 ((E.band_mem_boundary q).1 (by
        rw [hq]
        exact (D.mem_manifoldBoundary_core_iff hX).2 (Or.inr ⟨_, by
          show |height k.2 * (1 + 0)| = 1
          rw [add_zero, mul_one, abs_height], rfl⟩)))
    rcases (D.mem_manifoldBoundary_core_iff hX).1 hb with h | ⟨p, hp, e⟩
    · rw [← hx] at h
      exact hw.ne ((D.band_mem_boundary _).1 h)
    · rw [← hx, D.isOpenEmbedding.injective.eq_iff] at e
      subst e
      have ht1 : t = height k.2 := by
        rcases k with ⟨i, b⟩
        rcases (abs_eq zero_le_one).1 (show |t| = 1 from hp) with rfl | rfl <;> cases b <;>
          simp only [height, if_true, Bool.false_eq_true, if_false] at ht ⊢ <;> linarith
      have hz : bot k w = E.band (q.1, q.2.1, s) := Subtype.ext (by
        rw [← hx]
        show D.band (k.1, w, height k.2 * (1 + 0)) = _
        rw [add_zero, mul_one, ht1])
      obtain ⟨q', hq'0, hq'⟩ := hno w
      rw [hz, E.isOpenEmbedding.injective.eq_iff] at hq'
      exact hs0 (hq' ▸ hq'0 :)
  choose z hz using hpt
  -- a height below which the bands miss these points
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k, bot k (z k) ∉ E.band '' {q | |q.2.2| ≤ δ} := by
    refine Filter.eventually_all.2 fun k => ?_
    by_cases hr : bot k (z k) ∈ range E.band
    · obtain ⟨q, hq⟩ := hr
      have hne : q.2.2 ≠ 0 := fun h => hz k ⟨q, h, hq⟩
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds (abs_pos.2 hne))] with δ hδ
      rintro ⟨q', hq', e⟩
      rw [E.isOpenEmbedding.injective (e.trans hq.symm)] at hq'
      exact (hδ.trans_le' hq').false
    · exact Filter.Eventually.of_forall fun δ h => hr (image_subset_range _ _ h)
  obtain ⟨δ, hδz, hδ0, hδ1⟩ := (hδ.and (Ioc_mem_nhdsGT one_pos)).exists
  have : CompactSpace D.core := isCompact_iff_compactSpace.1 D.isClosed_core.isCompact
  set U : Set D.core := (E.band '' {q | |q.2.2| ≤ δ})ᶜ with hUdef
  have hU : IsOpen U := by
    have h : {q : Fin E.num × Disc × ℝ | |q.2.2| ≤ δ} = {q | q.2.2 ∈ Icc (-δ) δ} := by
      ext q; exact abs_le (a := q.2.2) (b := δ)
    rw [hUdef, h]
    exact (E.isCompact_band_image isCompact_Icc).isClosed.isOpen_compl
  -- push end by end
  let C : D.Side → Set D.core := fun k => D.endCylinder k '' {p | (p.2 : ℝ) < 1}
  have hout : ∀ {k l : D.Side}, l ≠ k → ∀ p, D.endCylinder l p ∉ C k := fun hl p ⟨q, _, e⟩ =>
    hl (D.endCylinder_eq e).symm
  have key : ∀ s : Finset D.Side, ∃ φ : D.core ≃ₜ D.core,
      (∀ x, φ x = x ∨ ∃ k ∈ s, x ∈ C k ∧ φ x ∈ C k) ∧
        ∀ k ∈ s, D.endCylinder k '' {p | (p.2 : ℝ) ≤ 1 / 2} ⊆ φ '' U := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl _, fun x => Or.inl rfl, by simp⟩
    | @insert k s hks ih =>
      obtain ⟨φ, hfix, hcov⟩ := ih
      have h₀ : bot k (z k) ∈ φ '' U := by
        refine ⟨bot k (z k), hδz k, (hfix _).resolve_right ?_⟩
        rintro ⟨l, hl, hl', -⟩
        exact hout (fun e : k = l => hks (e ▸ hl)) _ hl'
      obtain ⟨φ', hfix', hcov'⟩ := exists_homeomorph_push (D.isEmbedding_endCylinder k)
        (D.isOpen_endCylinder k) (φ.isOpenMap _ hU) h₀
      refine ⟨φ.trans φ', fun x => ?_, fun l hl => ?_⟩
      · show φ' (φ x) = x ∨ _
        rcases hfix x with h | ⟨l, hl, hxl, hφl⟩
        · rw [h]
          by_cases hx : x ∈ C k
          · refine Or.inr ⟨k, Finset.mem_insert_self _ _, hx, ?_⟩
            show φ' (φ x) ∈ C k
            rw [h]
            by_contra hy
            exact hy ((φ'.injective (hfix' _ hy)).symm ▸ hx)
          · exact Or.inl (hfix' x hx)
        · refine Or.inr ⟨l, Finset.mem_insert_of_mem hl, hxl, ?_⟩
          show φ' (φ x) ∈ C l
          obtain ⟨p, -, hp⟩ := id hφl
          rwa [hfix' (φ x) (hp ▸ hout (fun e : l = k => hks (e ▸ hl)) p)]
      · show _ ⊆ (φ' ∘ φ) '' U
        rw [image_comp]
        rcases Finset.mem_insert.1 hl with rfl | hl
        · exact hcov'
        · rintro _ ⟨p, hp, rfl⟩
          exact ⟨_, hcov l hl ⟨p, hp, rfl⟩, hfix' _ (hout (fun e : l = k => hks (e ▸ hl)) p)⟩
  obtain ⟨φ, hfix, hcov⟩ := key Finset.univ
  refine ⟨δ, hδ0, hδ1, φ, fun ι _ col hc j x => ?_, ?_⟩
  · rcases hfix x with h | ⟨k, -, ⟨p, -, hp⟩, ⟨q, -, hq⟩⟩
    · rw [h]
    have hcc := D.isBoundaryColouring_coreColour hX hc
    have hb : φ x ∈ manifoldBoundary 3 D.core ↔ x ∈ manifoldBoundary 3 D.core := by
      have h := φ.injective.mem_set_image (s := manifoldBoundary 3 D.core) (a := x)
      rwa [Canon.image_manifoldBoundary] at h
    by_cases hxb : x ∈ manifoldBoundary 3 D.core
    · rw [← hq, D.endCylinder_mem_coreColour_iff hX hc k (hq ▸ hb.2 hxb), ← hp,
        D.endCylinder_mem_coreColour_iff hX hc k (hp ▸ hxb)]
    · exact iff_of_false (fun h => hxb (hb.1 (hcc.iUnion_eq.le (mem_iUnion.2 ⟨j, h⟩))))
        fun h => hxb (hcc.iUnion_eq.le (mem_iUnion.2 ⟨j, h⟩))
  · rintro q hq ⟨⟨i, w, t⟩, ht, e⟩
    simp only [mem_ofPred_eq] at ht
    have h1 : 1 ≤ |t| := D.band_mem_core_iff.1 (e ▸ (φ (E.band q)).2)
    let b : Bool := decide (0 < t)
    have hb : height b * |t| = t := by
      rcases lt_trichotomy t 0 with h | h | h
      · simp [b, height, h.not_gt, abs_of_neg h]
      · rw [h, abs_zero] at h1
        exact absurd h1 (not_le.2 one_pos)
      · simp [b, height, h, abs_of_pos h]
    obtain ⟨y, hy, hye⟩ := hcov (i, b) (Finset.mem_univ _)
      ⟨(w, ⟨|t| - 1, by linarith, by linarith⟩), show |t| - 1 ≤ 1 / 2 by linarith, rfl⟩
    have : φ y = φ (E.band q) := by
      rw [hye]
      exact Subtype.ext (by
        show D.band (i, w, height b * (1 + (|t| - 1))) = _
        rw [add_sub_cancel, hb, e])
    exact hy ⟨q, hq, (φ.injective this).symm⟩

end DiscSystem

end LowDimensionalTopology

end
