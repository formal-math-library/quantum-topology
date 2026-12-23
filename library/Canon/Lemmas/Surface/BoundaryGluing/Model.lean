/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.BoundaryGluing.BandGluing
import Canon.Lemmas.Surface.BoundaryGluing.Defs
import Canon.Lemmas.Surface.BoundaryGluing.ModelCircles

/-!
# A gluing of boundary circles, read on the disc with bands

Let `q` glue boundary circles of a surface `P` of type `(g, a + 2 b + d, 0)`
(`Surface.IsCircleGluing`): `a` folded circles, `b` tubes and `d` free circles.  By
`Surface.BandModel.exists_loneModel` the surface is the model
`Surface.BandModel.loneCarrier g (a + 2 b + d)` closed by a disc, and its boundary circles are the
small circles of the lone bands, numbered by `Surface.GluingIndex.equivFin`.

This file reads the gluing on the model.  In suitable parametrisations `δ κ` of the small
circles, which run through the eight arcs of `Surface.BandModel.holeChain8` or through the same
arcs backwards, the circle `κ` is glued to its partner by the half turn `u ↦ -u`
(`Surface.IsCircleGluing.exists_loneModel`).  The half turn moves the inner side of a band by
two thirds of its length and exchanges its middle third with the arc of the unit circle between
the two sides of the band.  Hence the image of the model in the glued space is a disc with
bands whose sides are glued in thirds (`Surface.IsCircleGluing.exists_isBandGluing`).

## Main statements

* `Surface.IsCircleGluing.exists_loneModel`: the model, its closing disc, and the fibres of the
  gluing on the model.
* `Surface.IsCircleGluing.exists_isBandGluing`: the glued space is a disc with bands glued in
  thirds (`Surface.IsBandGluing`), closed by a disc.
-/

open Set Function Metric Topology

noncomputable section

namespace Surface

open BandModel

/-- Raising to the power `1` or `-1` commutes with the half turn of the circle. -/
theorem neg_zpow_units (ε : ℤˣ) (z : Circle) :
    (-z) ^ ((ε : ℤˣ) : ℤ) = -(z ^ ((ε : ℤˣ) : ℤ)) := by
  obtain rfl | rfl := Int.units_eq_one_or ε
  · rw [Units.val_one, zpow_one, zpow_one]
  · rw [Units.val_neg, Units.val_one, zpow_neg_one, zpow_neg_one]
    refine Circle.ext ?_
    rw [Circle.coe_inv, Circle.coe_neg, Circle.coe_neg, Circle.coe_inv, neg_inv]

/-- Raising twice to the power `1` or `-1` is the identity. -/
theorem zpow_units_zpow_units (ε : ℤˣ) (z : Circle) :
    (z ^ ((ε : ℤˣ) : ℤ)) ^ ((ε : ℤˣ) : ℤ) = z := by
  rw [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] {g a b d : ℕ}
  {γfold : Fin a → Circle → P} {γtube : Fin b → Bool → Circle → P} {γfree : Fin d → Circle → P}
  {q : P → X}

/-- **A gluing of boundary circles, read on the model.**  Let `q` glue boundary circles of a
surface `P` of type `(g, a + 2 b + d, 0)`.  Then `P` contains the disc with bands
`Surface.BandModel.loneCarrier g (a + 2 b + d)` as the complement of an open disc `cap`, the
arcs of the large circle of the model being arcs of the unit circle of `cap`, and there are
parametrisations `δ κ` of the small circles of the lone bands such that two different points
of the model have the same image under `q` exactly when they are the points `δ κ u` and
`δ κ' (-u)` of a folded circle `κ = κ'` or of the two circles `κ`, `κ'` of a tube.  The
parametrisation `δ κ` maps the angle `2π (7 - 6 t) / 8` to the point `(0, t)` of the inner side
of the band of `κ`, and the angles `2π (7 + x) / 8`, `0 < x < 2`, to points of the disc on no
band; here the band of the second circle of a tube `i` is run through backwards when
`sg i = true`. -/
theorem IsCircleGluing.exists_loneModel (h : IsCircleGluing γfold γtube γfree q)
    (hP : IsOfType P g (a + 2 * b + d) 0) (hG : 0 < g + (a + 2 * b + d)) :
    ∃ (inc : C(↥(loneCarrier g (a + 2 * b + d)), P)) (cap : EuclideanSpace ℝ (Fin 2) → P)
      (sg : Fin b → Bool)
      (δ : GluingIndex a b d → Circle → ↥(loneCarrier g (a + 2 * b + d))),
      Injective inc ∧ IsOpenEmbedding cap ∧ range inc = (cap '' ball 0 1)ᶜ ∧
      (∀ (i : ℕ) (hi : i < (outerChain g (a + 2 * b + d)).length) (s : unitInterval)
        (hs : (outerChain g (a + 2 * b + d))[i] s ∈ loneCarrier g (a + 2 * b + d)),
        inc ⟨(outerChain g (a + 2 * b + d))[i] s, hs⟩ = cap (circlePlane (Circle.exp
          (2 * Real.pi * ((i : ℝ) + s) / (outerChain g (a + 2 * b + d)).length)))) ∧
      (∀ (κ : GluingIndex a b d) (t : unitInterval),
        ((δ κ (holeInner t) : ↥(loneCarrier g (a + 2 * b + d))) : ℂ × ℝ) =
          gluedBand g sg (Sum.inr κ) (0, t)) ∧
      (∀ (κ : GluingIndex a b d), ∀ x ∈ Ioo (0 : ℝ) 2,
        ((δ κ (holeRim x) : ↥(loneCarrier g (a + 2 * b + d))) : ℂ × ℝ) ∈ range disc ∧
          ∀ (j : (Fin g ⊕ Fin g) ⊕ GluingIndex a b d) z,
            gluedBand g sg j z ≠ δ κ (holeRim x)) ∧
      ∀ x y, q (inc x) = q (inc y) ↔ x = y ∨
        ∃ κ ∈ GluingIndex.glued, ∃ u, x = δ κ u ∧ y = δ (GluingIndex.partner κ) (-u) := by
  classical
  set e := GluingIndex.equivFin a b d with he
  -- the second circle of each tube is turned by a half turn
  let tw : GluingIndex a b d → Circle → Circle :=
    Sum.elim (fun _ z => z) (Sum.elim (fun p z => if p.2 then -z else z) fun _ z => z)
  have htwc : ∀ κ, Continuous (tw κ) := by
    rintro (i | ⟨i, s⟩ | i)
    · exact continuous_id
    · cases s
      · exact continuous_id
      · exact continuous_neg
    · exact continuous_id
  have htwb : ∀ κ, Bijective (tw κ) := by
    rintro (i | ⟨i, s⟩ | i)
    · exact bijective_id
    · cases s
      · exact bijective_id
      · exact (neg_involutive (G := Circle)).bijective
    · exact bijective_id
  let γ' : Fin (a + 2 * b + d) → Circle → P := fun k z =>
    gluingCircles γfold γtube γfree (e.symm k) (tw (e.symm k) z)
  have hγ'r : ∀ k, range (γ' k) = range (gluingCircles γfold γtube γfree (e.symm k)) :=
    fun k => (htwb (e.symm k)).surjective.range_comp _
  obtain ⟨Q, _, _, _, inc₀, cap₀, Φ, ε, δ₀, hinj, hcap, hrange, houter, hδ, hΦ⟩ :=
    BandModel.exists_loneModel hG hP (γ := γ')
      (fun k => (h.continuous_circle _).comp (htwc _))
      (fun k => (h.injective_circle _).comp (htwb _).injective)
      (fun k z => h.not_isPlanarAt _ _)
      (fun k l hkl => by
        show Disjoint (range (γ' k)) (range (γ' l))
        rw [hγ'r, hγ'r]
        exact h.pairwise_disjoint fun hne => hkl (e.symm.injective hne))
  have hΦinj : Injective fun x => Φ.symm (inc₀ x) := Φ.symm.injective.comp hinj
  -- the circles of the surface on the model
  have hinc : ∀ k w, Φ.symm (inc₀ (δ₀ k w)) = γ' k (w ^ ((ε k : ℤˣ) : ℤ)) := by
    intro k w
    rw [Φ.symm_apply_eq, hΦ, zpow_units_zpow_units]
  -- the orientations of the two circles of a tube and the reparametrisation
  let σ : Fin b → ℤˣ := fun i =>
    ε (e (Sum.inr (Sum.inl (i, false)))) * ε (e (Sum.inr (Sum.inl (i, true))))
  let sg : Fin b → Bool := fun i => decide (σ i = -1)
  let τ : GluingIndex a b d → ℤˣ := fun κ => if κ.isFlipped sg = true then -1 else 1
  let δ : GluingIndex a b d → Circle → ↥(loneCarrier g (a + 2 * b + d)) := fun κ w =>
    δ₀ (e κ) (w ^ ((τ κ : ℤˣ) : ℤ))
  have hτtrue : ∀ i, τ (Sum.inr (Sum.inl (i, true))) = σ i := by
    intro i
    show (if (true && decide (σ i = -1)) = true then (-1 : ℤˣ) else 1) = σ i
    rcases Int.units_eq_one_or (σ i) with h1 | h1
    · simp [h1]
    · simp [h1]
  have hfold : ∀ i u, Φ.symm (inc₀ (δ (Sum.inl i) u)) =
      γfold i (u ^ ((ε (e (Sum.inl i)) : ℤˣ) : ℤ)) := by
    intro i u
    show Φ.symm (inc₀ (δ₀ (e (Sum.inl i)) (u ^ (((1 : ℤˣ) : ℤˣ) : ℤ)))) = _
    rw [Units.val_one, zpow_one, hinc]
    simp [γ', tw]
  have hfalse : ∀ i u, Φ.symm (inc₀ (δ (Sum.inr (Sum.inl (i, false))) u)) =
      γtube i false (u ^ ((ε (e (Sum.inr (Sum.inl (i, false)))) : ℤˣ) : ℤ)) := by
    intro i u
    show Φ.symm (inc₀ (δ₀ (e (Sum.inr (Sum.inl (i, false)))) (u ^ (((1 : ℤˣ) : ℤˣ) : ℤ)))) = _
    rw [Units.val_one, zpow_one, hinc]
    simp [γ', tw]
  have htrue : ∀ i u, Φ.symm (inc₀ (δ (Sum.inr (Sum.inl (i, true))) u)) =
      γtube i true (-(u ^ ((ε (e (Sum.inr (Sum.inl (i, false)))) : ℤˣ) : ℤ))) := by
    intro i u
    show Φ.symm (inc₀ (δ₀ (e (Sum.inr (Sum.inl (i, true))))
      (u ^ ((τ (Sum.inr (Sum.inl (i, true))) : ℤˣ) : ℤ)))) = _
    rw [hτtrue, hinc]
    have hpow : (u ^ ((σ i : ℤˣ) : ℤ)) ^ ((ε (e (Sum.inr (Sum.inl (i, true)))) : ℤˣ) : ℤ) =
        u ^ ((ε (e (Sum.inr (Sum.inl (i, false)))) : ℤˣ) : ℤ) := by
      rw [← zpow_mul, ← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one]
    rw [hpow]
    simp [γ', tw]
  -- the parametrisations in coordinates
  have hB1 : ∀ k (t : unitInterval), ((δ₀ k (holeInner t) : ↥(loneCarrier g (a + 2 * b + d))) :
      ℂ × ℝ) = bandH (g + (a + 2 * b + d)) (Fin.natAdd g k) (0, t) := fun k t =>
    apply_holeInner (δ := fun w => ((δ₀ k w : ↥(loneCarrier g (a + 2 * b + d))) : ℂ × ℝ))
      (hδ k) t
  have hB2 : ∀ k, ∀ x ∈ Icc (0 : ℝ) 2,
      ((δ₀ k (holeRim x) : ↥(loneCarrier g (a + 2 * b + d))) : ℂ × ℝ) =
        rimPoint (g + (a + 2 * b + d)) (Fin.natAdd g k) x := fun k x hx =>
    apply_holeRim (δ := fun w => ((δ₀ k w : ↥(loneCarrier g (a + 2 * b + d))) : ℂ × ℝ))
      (hδ k) hx
  have hrim : ∀ (κ : GluingIndex a b d), ∀ x ∈ Ioo (0 : ℝ) 2, ∃ x' ∈ Ioo (0 : ℝ) 2,
      ((δ κ (holeRim x) : ↥(loneCarrier g (a + 2 * b + d))) : ℂ × ℝ) =
        rimPoint (g + (a + 2 * b + d)) (Fin.natAdd g (e κ)) x' := by
    intro κ x hx
    by_cases hκ : κ.isFlipped sg = true
    · have hτ : τ κ = -1 := if_pos hκ
      refine ⟨2 - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
      show ((δ₀ (e κ) (holeRim x ^ ((τ κ : ℤˣ) : ℤ)) : ↥(loneCarrier g (a + 2 * b + d))) :
        ℂ × ℝ) = _
      rw [hτ, Units.val_neg, Units.val_one, zpow_neg_one, inv_holeRim,
        hB2 _ _ ⟨by linarith [hx.2], by linarith [hx.1]⟩]
    · have hτ : τ κ = 1 := if_neg hκ
      refine ⟨x, hx, ?_⟩
      show ((δ₀ (e κ) (holeRim x ^ ((τ κ : ℤˣ) : ℤ)) : ↥(loneCarrier g (a + 2 * b + d))) :
        ℂ × ℝ) = _
      rw [hτ, Units.val_one, zpow_one, hB2 _ _ ⟨hx.1.le, hx.2.le⟩]
  refine ⟨⟨fun x => Φ.symm (inc₀ x), Φ.symm.continuous.comp inc₀.continuous⟩,
    fun v => Φ.symm (cap₀ v), sg, δ, hΦinj, Φ.symm.isOpenEmbedding.comp hcap, ?_, ?_, ?_, ?_, ?_⟩
  · -- the range
    ext p
    simp only [ContinuousMap.coe_mk, mem_range, mem_compl_iff, mem_image]
    constructor
    · rintro ⟨x, rfl⟩ ⟨v, hv, hvx⟩
      have : inc₀ x ∈ (cap₀ '' ball 0 1)ᶜ := hrange ▸ mem_range_self x
      exact this ⟨v, hv, Φ.symm.injective hvx⟩
    · intro hp
      have : Φ p ∈ range inc₀ := by
        rw [hrange]
        rintro ⟨v, hv, hvp⟩
        exact hp ⟨v, hv, by rw [hvp, Φ.symm_apply_apply]⟩
      obtain ⟨x, hx⟩ := this
      exact ⟨x, by rw [hx, Φ.symm_apply_apply]⟩
  · intro i hi s hs
    show Φ.symm (inc₀ _) = Φ.symm (cap₀ _)
    rw [houter i hi s hs]
  · -- the inner sides of the bands
    intro κ t
    by_cases hκ : κ.isFlipped sg = true
    · have hτ : τ κ = -1 := if_pos hκ
      show ((δ₀ (e κ) (holeInner t ^ ((τ κ : ℤˣ) : ℤ)) : ↥(loneCarrier g (a + 2 * b + d))) :
        ℂ × ℝ) = _
      rw [hτ, Units.val_neg, Units.val_one, zpow_neg_one, inv_holeInner,
        ← unitInterval.coe_symm_eq, hB1]
      simp only [gluedBand, if_pos hκ]
      rfl
    · have hτ : τ κ = 1 := if_neg hκ
      show ((δ₀ (e κ) (holeInner t ^ ((τ κ : ℤˣ) : ℤ)) : ↥(loneCarrier g (a + 2 * b + d))) :
        ℂ × ℝ) = _
      rw [hτ, Units.val_one, zpow_one, hB1]
      simp only [gluedBand, if_neg hκ]
      rfl
  · -- the arcs of the unit circle
    intro κ x hx
    obtain ⟨x', hx', hx''⟩ := hrim κ x hx
    rw [hx'']
    exact ⟨rimPoint_mem_range_disc _ _, fun j z => gluedBand_ne_rimPoint _ hx' j z⟩
  · -- the fibres
    intro x y
    show q (Φ.symm (inc₀ x)) = q (Φ.symm (inc₀ y)) ↔ _
    rw [h.eq_iff]
    constructor
    · rintro (hxy | ⟨i, z, hx, hy⟩ | ⟨i, s, z, hx, hy⟩)
      · exact Or.inl (hΦinj hxy)
      · refine Or.inr ⟨Sum.inl i, fun i' => by simp,
          z ^ ((ε (e (Sum.inl i)) : ℤˣ) : ℤ), hΦinj ?_, hΦinj ?_⟩
        · show Φ.symm (inc₀ x) = Φ.symm (inc₀ _)
          rw [hfold, zpow_units_zpow_units, hx]
        · show Φ.symm (inc₀ y) = Φ.symm (inc₀ (δ (Sum.inl i) _))
          rw [hfold, neg_zpow_units, zpow_units_zpow_units, hy]
      · cases s
        · refine Or.inr ⟨Sum.inr (Sum.inl (i, false)), fun i' => by simp,
            z ^ ((ε (e (Sum.inr (Sum.inl (i, false)))) : ℤˣ) : ℤ), hΦinj ?_, hΦinj ?_⟩
          · show Φ.symm (inc₀ x) = Φ.symm (inc₀ _)
            rw [hfalse, zpow_units_zpow_units, hx]
          · show Φ.symm (inc₀ y) = Φ.symm (inc₀ (δ (Sum.inr (Sum.inl (i, true))) _))
            rw [htrue, neg_zpow_units, zpow_units_zpow_units, neg_neg, hy]
            rfl
        · refine Or.inr ⟨Sum.inr (Sum.inl (i, true)), fun i' => by simp,
            -(z ^ ((ε (e (Sum.inr (Sum.inl (i, false)))) : ℤˣ) : ℤ)), hΦinj ?_, hΦinj ?_⟩
          · show Φ.symm (inc₀ x) = Φ.symm (inc₀ _)
            rw [htrue, neg_zpow_units, zpow_units_zpow_units, neg_neg, hx]
          · show Φ.symm (inc₀ y) = Φ.symm (inc₀ (δ (Sum.inr (Sum.inl (i, false))) _))
            rw [neg_neg, hfalse, zpow_units_zpow_units, hy]
            rfl
    · rintro (rfl | ⟨(i | ⟨i, s⟩ | i), hκ, u, rfl, rfl⟩)
      · exact Or.inl rfl
      · refine Or.inr (Or.inl ⟨i, u ^ ((ε (e (Sum.inl i)) : ℤˣ) : ℤ), hfold i u, ?_⟩)
        show Φ.symm (inc₀ (δ (Sum.inl i) (-u))) = _
        rw [hfold, neg_zpow_units]
      · cases s
        · refine Or.inr (Or.inr ⟨i, false,
            u ^ ((ε (e (Sum.inr (Sum.inl (i, false)))) : ℤˣ) : ℤ), hfalse i u, ?_⟩)
          show Φ.symm (inc₀ (δ (Sum.inr (Sum.inl (i, true))) (-u))) = _
          rw [htrue, neg_zpow_units, neg_neg]
          rfl
        · refine Or.inr (Or.inr ⟨i, true,
            -(u ^ ((ε (e (Sum.inr (Sum.inl (i, false)))) : ℤˣ) : ℤ)), htrue i u, ?_⟩)
          show Φ.symm (inc₀ (δ (Sum.inr (Sum.inl (i, false))) (-u))) = _
          rw [hfalse, neg_zpow_units]
          rfl
      · exact absurd rfl (hκ i)

/-- **The glued space is a disc with bands glued in thirds.**  Let `q` glue boundary circles of
a surface `P` of type `(g, a + 2 b + d, 0)` onto a Hausdorff space `X`.  Then `X` is the image
`p` of the disc with bands `Surface.BandModel.loneCarrier g (a + 2 b + d)` closed by an open
disc `D`, the arcs of the large circle of the model going to arcs of the unit circle of `D`;
the image of the disc of the model and the images `bX j` of the bands
`Surface.BandModel.gluedBand g sg j` form a disc with bands glued in thirds
(`Surface.IsBandGluing`): the glued bands are those of the folded circles and of the circles
of the tubes, each glued to the band of its partner. -/
theorem IsCircleGluing.exists_isBandGluing [T2Space X] (hG : 0 < g + (a + 2 * b + d))
    (hP : IsOfType P g (a + 2 * b + d) 0) (h : IsCircleGluing γfold γtube γfree q)
    (hq : Surjective q) :
    ∃ (p : C(↥(loneCarrier g (a + 2 * b + d)), X)) (D : EuclideanSpace ℝ (Fin 2) → X)
      (sg : Fin b → Bool), IsOpenEmbedding D ∧ range p = (D '' ball 0 1)ᶜ ∧
      (∀ (i : ℕ) (hi : i < (outerChain g (a + 2 * b + d)).length) (s : unitInterval)
        (hs : (outerChain g (a + 2 * b + d))[i] s ∈ loneCarrier g (a + 2 * b + d)),
        p ⟨(outerChain g (a + 2 * b + d))[i] s, hs⟩ = D (circlePlane (Circle.exp
          (2 * Real.pi * ((i : ℝ) + s) / (outerChain g (a + 2 * b + d)).length)))) ∧
      ∃ bX : (Fin g ⊕ Fin g) ⊕ GluingIndex a b d → C(unitInterval × unitInterval, X),
        (∀ j z (hz : gluedBand g sg j z ∈ loneCarrier g (a + 2 * b + d)),
          bX j z = p ⟨gluedBand g sg j z, hz⟩) ∧
        IsBandGluing (p '' {x | (x : ℂ × ℝ) ∈ range disc}) bX (Sum.inr '' GluingIndex.glued)
          (Sum.map id GluingIndex.partner) := by
  classical
  obtain ⟨inc, cap, sg, δ, hinj, hcap, hrange, houter, hδin, hδrim, hfib⟩ :=
    h.exists_loneModel hP hG
  have : CompactSpace P := hP.compactSpace
  have hqq : IsQuotientMap q := h.continuous.isClosedMap.isQuotientMap h.continuous hq
  -- the points of the closing disc are glued to nothing
  have hcapq : ∀ v y, q (cap v) = q y → cap v = y := by
    intro v y hvy
    have hpl : IsPlanarAt (cap v) := (isPlanarAt_euclideanSpace v).map hcap
    rcases (h.eq_iff _ _).1 hvy with h1 | ⟨i, z, h1, -⟩ | ⟨i, s, z, h1, -⟩
    · exact h1
    · have hpl' : IsPlanarAt (γfold i z) := h1 ▸ hpl
      exact absurd hpl' (h.not_isPlanarAt (Sum.inl i) z)
    · have hpl' : IsPlanarAt (γtube i s z) := h1 ▸ hpl
      exact absurd hpl' (h.not_isPlanarAt (Sum.inr (Sum.inl (i, s))) z)
  let p : C(↥(loneCarrier g (a + 2 * b + d)), X) :=
    ⟨fun x => q (inc x), h.continuous.comp inc.continuous⟩
  let D : EuclideanSpace ℝ (Fin 2) → X := fun v => q (cap v)
  have hD : IsOpenEmbedding D := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (h.continuous.comp hcap.continuous) (fun v w hvw => hcap.injective (hcapq v _ hvw))
      fun U hU => ?_
    have hpre : q ⁻¹' (D '' U) = cap '' U := by
      ext y
      constructor
      · rintro ⟨v, hv, hvy⟩
        exact ⟨v, hv, hcapq v y hvy⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hv, rfl⟩
    rw [← hqq.isOpen_preimage, hpre]
    exact hcap.isOpenMap U hU
  have hprange : range p = (D '' ball 0 1)ᶜ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩ ⟨v, hv, hvx⟩
      have hx : inc x ∈ (cap '' ball 0 1)ᶜ := hrange ▸ mem_range_self x
      exact hx ⟨v, hv, hcapq v _ hvx⟩
    · intro hy
      obtain ⟨z, rfl⟩ := hq y
      have hz : z ∈ range inc := by
        rw [hrange]
        rintro ⟨v, hv, rfl⟩
        exact hy ⟨v, hv, rfl⟩
      obtain ⟨x, rfl⟩ := hz
      exact ⟨x, rfl⟩
  -- the bands of the model, as maps into the model
  let B : (Fin g ⊕ Fin g) ⊕ GluingIndex a b d → unitInterval × unitInterval →
      ↥(loneCarrier g (a + 2 * b + d)) := fun j z =>
    ⟨gluedBand g sg j z, gluedBand_mem_loneCarrier g sg j z⟩
  have hBc : ∀ j, Continuous (B j) := fun j => (gluedBand g sg j).continuous.subtype_mk _
  have hBeq : ∀ {j j' z z'}, B j z = B j' z' ↔ j = j' ∧ z = z' := by
    intro j j' z z'
    rw [Subtype.ext_iff]
    exact gluedBand_eq_gluedBand_iff
  have hBdisc : ∀ j z, ((B j z : ↥(loneCarrier g (a + 2 * b + d))) : ℂ × ℝ) ∈ range disc ↔
      z.2 = 0 ∨ z.2 = 1 := fun j z => gluedBand_mem_range_disc_iff
  have hδB : ∀ κ (t : unitInterval), δ κ (holeInner t) = B (Sum.inr κ) (0, t) := fun κ t =>
    Subtype.ext (hδin κ t)
  have hrimB : ∀ κ, ∀ x ∈ Ioo (0 : ℝ) 2, ∀ j z, B j z ≠ δ κ (holeRim x) :=
    fun κ x hx j z he => (hδrim κ x hx).2 j z (congrArg Subtype.val he)
  -- the half turn on the inner side of a band
  have hV1 : ∀ κ (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 3), δ κ (-holeInner t) =
      B (Sum.inr κ) (0, ⟨t + 2 / 3, by linarith [t.2.1], by linarith⟩) := by
    intro κ t ht
    rw [neg_holeInner_add]
    exact hδB κ ⟨t + 2 / 3, by linarith [t.2.1], by linarith⟩
  have hV2 : ∀ κ (t : unitInterval) (ht : 2 / 3 ≤ (t : ℝ)), δ κ (-holeInner t) =
      B (Sum.inr κ) (0, ⟨t - 2 / 3, by linarith, by linarith [t.2.2]⟩) := by
    intro κ t ht
    rw [neg_holeInner_sub]
    exact hδB κ ⟨t - 2 / 3, by linarith, by linarith [t.2.2]⟩
  have hV3 : ∀ κ (t : unitInterval), 1 / 3 < (t : ℝ) → (t : ℝ) < 2 / 3 →
      ∃ x ∈ Ioo (0 : ℝ) 2, δ κ (-holeInner t) = δ κ (holeRim x) := fun κ t h1 h2 =>
    ⟨4 - 6 * t, ⟨by linarith, by linarith⟩, by rw [neg_holeInner_eq_holeRim]⟩
  have hδdisc : ∀ κ (t : unitInterval),
      ((δ κ (-holeInner t) : ↥(loneCarrier g (a + 2 * b + d))) : ℂ × ℝ) ∈ range disc ↔
        1 / 3 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 / 3 := by
    intro κ t
    rcases le_or_gt (t : ℝ) (1 / 3) with ht | ht
    · rw [hV1 κ t ht, hBdisc]
      constructor
      · rintro (h0 | h1)
        · have h0' : (t : ℝ) + 2 / 3 = 0 := congrArg Subtype.val h0
          linarith [t.2.1]
        · have h1' : (t : ℝ) + 2 / 3 = 1 := congrArg Subtype.val h1
          exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, -⟩
        exact Or.inr (Subtype.ext (by show (t : ℝ) + 2 / 3 = 1; linarith))
    · rcases le_or_gt (2 / 3) (t : ℝ) with ht' | ht'
      · rw [hV2 κ t ht', hBdisc]
        constructor
        · rintro (h0 | h1)
          · have h0' : (t : ℝ) - 2 / 3 = 0 := congrArg Subtype.val h0
            exact ⟨by linarith, by linarith⟩
          · have h1' : (t : ℝ) - 2 / 3 = 1 := congrArg Subtype.val h1
            linarith [t.2.2]
        · rintro ⟨-, h2⟩
          exact Or.inl (Subtype.ext (by show (t : ℝ) - 2 / 3 = 0; linarith))
      · obtain ⟨x, hx, hx'⟩ := hV3 κ t ht ht'
        rw [hx']
        exact iff_of_true (hδrim κ x hx).1 ⟨ht.le, ht'.le⟩
  -- the fibres of the gluing through a point of a band
  have hpB : ∀ j z (y : ↥(loneCarrier g (a + 2 * b + d))), p (B j z) = p y ↔ B j z = y ∨
      ∃ κ ∈ GluingIndex.glued, ∃ t : unitInterval, j = Sum.inr κ ∧ z = (0, t) ∧
        y = δ (GluingIndex.partner κ) (-holeInner t) := by
    intro j z y
    show q (inc (B j z)) = q (inc y) ↔ _
    rw [hfib]
    constructor
    · rintro (hxy | ⟨κ, hκ, u, hx, hy⟩)
      · exact Or.inl hxy
      · rcases exists_eq_holeInner_or_holeRim u with ⟨t, rfl⟩ | ⟨x, hx', rfl⟩
        · rw [hδB, hBeq] at hx
          exact Or.inr ⟨κ, hκ, t, hx.1, hx.2, hy⟩
        · exact absurd hx (hrimB κ x hx' j z)
    · rintro (hxy | ⟨κ, hκ, t, rfl, rfl, rfl⟩)
      · exact Or.inl hxy
      · exact Or.inr ⟨κ, hκ, holeInner t, (hδB κ t).symm, rfl⟩
  -- the disc of the model is embedded
  have hpS : InjOn p {x | (x : ℂ × ℝ) ∈ range disc} := by
    intro x hx y hy hxy
    rcases (hfib x y).1 hxy with h1 | ⟨κ, hκ, u, rfl, rfl⟩
    · exact h1
    · exfalso
      change ((δ κ u : ↥(loneCarrier g (a + 2 * b + d))) : ℂ × ℝ) ∈ range disc at hx
      change ((δ (GluingIndex.partner κ) (-u) : ↥(loneCarrier g (a + 2 * b + d))) : ℂ × ℝ) ∈
        range disc at hy
      rcases exists_eq_holeInner_or_holeRim u with ⟨t, rfl⟩ | ⟨x₀, hx₀, rfl⟩
      · have h1 := (hδdisc _ t).1 hy
        rw [hδB, hBdisc] at hx
        rcases hx with h0 | h0
        · have h0' : (t : ℝ) = 0 := congrArg Subtype.val h0
          linarith [h1.1]
        · have h0' : (t : ℝ) = 1 := congrArg Subtype.val h0
          linarith [h1.2]
      · rw [neg_holeRim] at hy
        have h1 := hδB (GluingIndex.partner κ)
          ⟨(4 - x₀) / 6, by linarith [hx₀.2], by linarith [hx₀.1]⟩
        simp only at h1
        rw [h1, hBdisc] at hy
        rcases hy with h0 | h0
        · have h0' : (4 - x₀) / 6 = 0 := congrArg Subtype.val h0
          linarith [hx₀.2]
        · have h0' : (4 - x₀) / 6 = 1 := congrArg Subtype.val h0
          linarith [hx₀.1]
  have hSc : IsCompact {x : ↥(loneCarrier g (a + 2 * b + d)) | (x : ℂ × ℝ) ∈ range disc} := by
    have hS : {x : ↥(loneCarrier g (a + 2 * b + d)) | (x : ℂ × ℝ) ∈ range disc} =
        range fun w : closedBall (0 : ℂ) 1 =>
          (⟨disc w, Or.inl (mem_range_self w)⟩ : ↥(loneCarrier g (a + 2 * b + d))) := by
      ext x
      constructor
      · rintro ⟨w, hw⟩
        exact ⟨w, Subtype.ext hw⟩
      · rintro ⟨w, rfl⟩
        exact mem_range_self w
    rw [hS]
    exact isCompact_range (disc.continuous.subtype_mk _)
  have hSs : IsSimplyConnected
      {x : ↥(loneCarrier g (a + 2 * b + d)) | (x : ℂ × ℝ) ∈ range disc} := by
    rw [← IsEmbedding.subtypeVal.isSimplyConnected_image]
    have himg : Subtype.val '' {x : ↥(loneCarrier g (a + 2 * b + d)) |
        (x : ℂ × ℝ) ∈ range disc} = range disc := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        exact ⟨⟨y, Or.inl hy⟩, hy, rfl⟩
    rw [himg]
    exact isSimplyConnected_range_disc
  refine ⟨p, D, sg, hD, hprange, fun i hi s hs => ?_,
    fun j => ⟨fun z => p (B j z), p.continuous.comp (hBc j)⟩, fun j z hz => rfl, ?_⟩
  · show q (inc _) = q (cap _)
    rw [houter i hi s hs]
  · exact
    { isCompact := hSc.image p.continuous
      isSimplyConnected := hSs.image_of_injOn hSc p.continuous.continuousOn hpS
      mapsTo := by
        rintro _ ⟨κ, hκ, rfl⟩
        refine ⟨GluingIndex.partner κ, fun i => ?_, rfl⟩
        rcases κ with i' | p' | i'
        · exact hκ i
        · exact fun e => by cases e
        · exact hκ i
      involutive := by
        rintro _ ⟨κ, -, rfl⟩
        rcases κ with i' | ⟨i', s⟩ | i'
        · rfl
        · show Sum.inr (Sum.inr (Sum.inl (i', !!s))) = _
          rw [Bool.not_not]
        · rfl
      apply_eq_apply_iff := by
        intro j j' z z'
        show p (B j z) = p (B j' z') ↔ _
        rw [hpB]
        constructor
        · rintro (hxy | ⟨κ, hκ, t, rfl, rfl, hy⟩)
          · exact Or.inl (hBeq.1 hxy)
          · right
            rcases le_or_gt (t : ℝ) (1 / 3) with ht | ht
            · rw [hV1 _ t ht, hBeq] at hy
              obtain ⟨rfl, rfl⟩ := hy
              exact ⟨⟨κ, hκ, rfl⟩, rfl, rfl, rfl, Or.inl rfl⟩
            · rcases le_or_gt (2 / 3) (t : ℝ) with ht' | ht'
              · rw [hV2 _ t ht', hBeq] at hy
                obtain ⟨rfl, rfl⟩ := hy
                exact ⟨⟨κ, hκ, rfl⟩, rfl, rfl, rfl,
                  Or.inr (by show (t : ℝ) = t - 2 / 3 + 2 / 3; ring)⟩
              · obtain ⟨x, hx, hx'⟩ := hV3 (GluingIndex.partner κ) t ht ht'
                rw [hx'] at hy
                exact absurd hy (hrimB _ x hx j' z')
        · rintro (⟨rfl, rfl⟩ | ⟨⟨κ, hκ, rfl⟩, rfl, hz1, hz'1, hzz⟩)
          · exact Or.inl rfl
          · obtain ⟨s, t⟩ := z
            obtain ⟨s', t'⟩ := z'
            obtain rfl : s = 0 := hz1
            obtain rfl : s' = 0 := hz'1
            refine Or.inr ⟨κ, hκ, t, rfl, rfl, ?_⟩
            rcases hzz with hzz | hzz
            · have hzz' : (t' : ℝ) = t + 2 / 3 := hzz
              have ht : (t : ℝ) ≤ 1 / 3 := by linarith [t'.2.2]
              rw [hV1 _ t ht]
              exact congrArg (fun w => B (Sum.inr (GluingIndex.partner κ)) (0, w))
                (Subtype.ext hzz')
            · have hzz' : (t : ℝ) = t' + 2 / 3 := hzz
              have ht : 2 / 3 ≤ (t : ℝ) := by linarith [t'.2.1]
              rw [hV2 _ t ht]
              exact congrArg (fun w => B (Sum.inr (GluingIndex.partner κ)) (0, w))
                (Subtype.ext (by show (t' : ℝ) = t - 2 / 3; linarith))
      apply_mem_iff := by
        intro j z
        show p (B j z) ∈ p '' {x | (x : ℂ × ℝ) ∈ range disc} ↔ _
        constructor
        · rintro ⟨y, hy, hpy⟩
          rcases (hpB j z y).1 hpy.symm with h1 | ⟨κ, hκ, t, rfl, rfl, rfl⟩
          · rcases (hBdisc j z).1 (h1 ▸ hy) with h0 | h0
            · exact Or.inl h0
            · exact Or.inr (Or.inl h0)
          · exact Or.inr (Or.inr ⟨⟨κ, hκ, rfl⟩, rfl, (hδdisc _ t).1 hy⟩)
        · rintro (h0 | h0 | ⟨⟨κ, hκ, rfl⟩, hz1, ht1, ht2⟩)
          · exact ⟨B j z, (hBdisc j z).2 (Or.inl h0), rfl⟩
          · exact ⟨B j z, (hBdisc j z).2 (Or.inr h0), rfl⟩
          · obtain ⟨s, t⟩ := z
            obtain rfl : s = 0 := hz1
            exact ⟨δ (GluingIndex.partner κ) (-holeInner t), (hδdisc _ t).2 ⟨ht1, ht2⟩,
              ((hpB _ _ _).2 (Or.inr ⟨κ, hκ, t, rfl, rfl, rfl⟩)).symm⟩ }

end Surface
