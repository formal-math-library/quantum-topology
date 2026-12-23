/-
A frame of lines and images made component by component.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.SeamImage
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.TorsionBases

/-!
# Frames made component by component

Lines `e₀` of the residual fields of two pieces, with the image of an identification and their
images under the differential of the seam, make a graded basis `w`.  Repeated in every component,
in coordinates, they make a frame of lines and images, whose Berezinian is the power of that of
`w` over a basis made of the coordinates.

## Main definitions

* `QuantisationTheory.BVBFV.GluedState.frameVector`: the vectors of one component.

## Main results

* `QuantisationTheory.BVBFV.GluedState.exists_componentFrame`: the frame and its Berezinian.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedState

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂} (c : ResidualBases gf) (ι : Type) [Fintype ι]
  {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
  (Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g)
  (D : ∀ g k, PairResidual P₁ P₂ g →ₗ[ℝ] PairResidual P₁ P₂ k)
  {m₀ : ℕ} (e₀ : Fin m₀ → Σ g, PairResidual P₁ P₂ g)

/-- The image of the coordinates, the lines and their images. -/
def frameVector : (Bool × c.gaugeData.Res) ⊕ Fin m₀ ⊕ Fin m₀ → Σ g, PairResidual P₁ P₂ g :=
  Sum.elim (fun y => ⟨(c.coordinateVector y).1, Φ _ (c.coordinateVector y).2⟩)
    (Sum.elim e₀ fun r => ⟨(e₀ r).1 - 1, D (e₀ r).1 ((e₀ r).1 - 1) (e₀ r).2⟩)

variable {c ι Φ D e₀}

/-- The vectors of one component have dual coordinates. -/
theorem exists_frameDuals (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂)
    (hb : IsResidualPairing P b) (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    (hD : ∀ g k, k ≠ g - 1 → D g k = 0)
    (hDQ : ∀ g h v w, pairForm b₁ b₂ (g - 1) h (D g (g - 1) v) w = G.seamBilin g h v w)
    (hiso : ∀ r s, pairForm b₁ b₂ (e₀ r).1 (e₀ s).1 (e₀ r).2 (e₀ s).2 = 0)
    (horth : ∀ r k y, pairForm b₁ b₂ (e₀ r).1 k (e₀ r).2 (Φ k y) = 0)
    (hdet : (Matrix.of fun r s =>
      G.seamBilin (e₀ r).1 (e₀ s).1 (e₀ r).2 (e₀ s).2).det ≠ 0) :
    ∃ R : (Bool × c.gaugeData.Res) ⊕ Fin m₀ ⊕ Fin m₀ → ∀ g, PairResidual P₁ P₂ g →ₗ[ℝ] ℝ,
      ∀ x x', R x (frameVector c Φ D e₀ x').1 (frameVector c Φ D e₀ x').2 =
        if x = x' then 1 else 0 := by
  have hS := isOddSymplectic_pairForm hb₁.isOddSymplectic hb₂.isOddSymplectic
  have hsym := hS.2.2.2.1
  have hΦD := G.differential_identification hb₁ hb₂ hDQ hΦ
  have hsq := G.seamDifferential_sq hb₁ hb₂ hD hDQ
  set Q : Matrix (Fin m₀) (Fin m₀) ℝ :=
    Matrix.of fun r s => G.seamBilin (e₀ r).1 (e₀ s).1 (e₀ r).2 (e₀ s).2 with hQ
  have hinv : ∀ r r', ∑ s, Q⁻¹ s r * Q r' s = if r = r' then 1 else 0 := fun r r' => by
    have h := congrFun (congrFun (Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.2 hdet)) r') r
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simpa [mul_comm, eq_comm] using h
  let R₁ : Fin m₀ → ∀ g, PairResidual P₁ P₂ g →ₗ[ℝ] ℝ := fun r g => ∑ s, Q⁻¹ s r •
    ((pairForm b₁ b₂ (g - 1) (e₀ s).1).flip (e₀ s).2).comp (D g (g - 1))
  let R₂ : Fin m₀ → ∀ g, PairResidual P₁ P₂ g →ₗ[ℝ] ℝ := fun r g =>
    ∑ s, Q⁻¹ s r • (pairForm b₁ b₂ g (e₀ s).1).flip (e₀ s).2
  have h₁ : ∀ r g v, R₁ r g v =
      ∑ s, Q⁻¹ s r * pairForm b₁ b₂ (g - 1) (e₀ s).1 (D g (g - 1) v) (e₀ s).2 := fun r g v => by
    simp [R₁]
  have h₂ : ∀ r g v, R₂ r g v = ∑ s, Q⁻¹ s r * pairForm b₁ b₂ g (e₀ s).1 v (e₀ s).2 :=
    fun r g v => by simp [R₂]
  refine ⟨Sum.elim
    (fun y g => koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (c.gaugeData.deg y.2 : ℤ))) •
      (pairForm b₁ b₂ g (c.coordinateVector (!y.1, y.2)).1).flip
        (Φ _ (c.coordinateVector (!y.1, y.2)).2))
    (Sum.elim R₁ R₂), ?_⟩
  rintro (y | r | r) (y' | r' | r')
  · show _ * pairForm b₁ b₂ (c.coordinateVector y').1 (c.coordinateVector (!y.1, y.2)).1
      (Φ _ (c.coordinateVector y').2) (Φ _ (c.coordinateVector (!y.1, y.2)).2) = _
    rw [hΦ.1]
    exact (ResidualBases.coordinateRead_coordinateVector hb y y').trans
      (if_congr Sum.inl_injective.eq_iff.symm rfl rfl)
  · show _ * pairForm b₁ b₂ (e₀ r').1 (c.coordinateVector (!y.1, y.2)).1
      (e₀ r').2 (Φ _ (c.coordinateVector (!y.1, y.2)).2) = _
    rw [horth, mul_zero, if_neg Sum.inl_ne_inr]
  · show _ * pairForm b₁ b₂ ((e₀ r').1 - 1) (c.coordinateVector (!y.1, y.2)).1
      (D _ _ (e₀ r').2) (Φ _ (c.coordinateVector (!y.1, y.2)).2) = _
    rw [hDQ, G.seamBilin_symm, ← hDQ, hΦD, map_zero, LinearMap.zero_apply, mul_zero, mul_zero,
      if_neg Sum.inl_ne_inr]
  · show R₁ r (c.coordinateVector y').1 (Φ _ (c.coordinateVector y').2) = _
    rw [h₁, hΦD, if_neg Sum.inr_ne_inl]
    simp
  · show R₁ r (e₀ r').1 (e₀ r').2 = _
    simp only [h₁, hDQ]
    exact (hinv r r').trans (if_congr (by simp) rfl rfl)
  · show R₁ r ((e₀ r').1 - 1) (D _ _ (e₀ r').2) = _
    rw [h₁, hsq, if_neg (by simp)]
    simp
  · show R₂ r (c.coordinateVector y').1 (Φ _ (c.coordinateVector y').2) = _
    rw [h₂, if_neg Sum.inr_ne_inl]
    exact Finset.sum_eq_zero fun s _ => by rw [hsym, horth, mul_zero]
  · show R₂ r (e₀ r').1 (e₀ r').2 = _
    rw [h₂, if_neg (by simp)]
    exact Finset.sum_eq_zero fun s _ => by rw [hiso, mul_zero]
  · show R₂ r ((e₀ r').1 - 1) (D _ _ (e₀ r').2) = _
    simp only [h₂, hDQ]
    exact (hinv r r').trans (if_congr (by simp) rfl rfl)

/-- **Lines made component by component, with their images, are a frame, whose Berezinian is the
power of that of their basis.** -/
theorem exists_componentFrame (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂)
    (hb : IsResidualPairing P b) (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    (hD : ∀ g k, k ≠ g - 1 → D g k = 0)
    (hDQ : ∀ g h v w, pairForm b₁ b₂ (g - 1) h (D g (g - 1) v) w = G.seamBilin g h v w)
    (hiso : ∀ r s, pairForm b₁ b₂ (e₀ r).1 (e₀ s).1 (e₀ r).2 (e₀ s).2 = 0)
    (horth : ∀ r k y, pairForm b₁ b₂ (e₀ r).1 k (e₀ r).2 (Φ k y) = 0)
    (hdet : (Matrix.of fun r s =>
      G.seamBilin (e₀ r).1 (e₀ s).1 (e₀ r).2 (e₀ s).2).det ≠ 0)
    {a : GradedBasis (ResidualFields P)} {a₁ : GradedBasis (ResidualFields P₁)}
    {a₂ : GradedBasis (ResidualFields P₂)} {a₁₂ w : GradedBasis (PairResidual P₁ P₂)}
    (ha : ∀ y, ∃ g j e, |e| = (1 : ℝ) ∧ c.coordinateVector y = ⟨g, e • a g j⟩)
    (ha' : ∀ g j, ∃ y e, |e| = (1 : ℝ) ∧ c.coordinateVector y = ⟨g, e • a g j⟩)
    (ha₁ : ∀ y, ∃ g j e, |e| = (1 : ℝ) ∧ c₁.coordinateVector y = ⟨g, e • a₁ g j⟩)
    (ha₁' : ∀ g j, ∃ y e, |e| = (1 : ℝ) ∧ c₁.coordinateVector y = ⟨g, e • a₁ g j⟩)
    (ha₂ : ∀ y, ∃ g j e, |e| = (1 : ℝ) ∧ c₂.coordinateVector y = ⟨g, e • a₂ g j⟩)
    (ha₂' : ∀ g j, ∃ y e, |e| = (1 : ℝ) ∧ c₂.coordinateVector y = ⟨g, e • a₂ g j⟩)
    (h₁₂ : ∀ g, Set.range (a₁₂ g) =
      Set.range (fun i => ((a₁ g i, 0) : PairResidual P₁ P₂ g)) ∪
        Set.range (fun i => ((0, a₂ g i) : PairResidual P₁ P₂ g)))
    (hw : ∀ k x, x ∈ Set.range (w k) ↔ (∃ i, x = Φ k (a k i)) ∨ (∃ r, e₀ r = ⟨k, x⟩) ∨
      ∃ r, (⟨(e₀ r).1 - 1, D (e₀ r).1 ((e₀ r).1 - 1) (e₀ r).2⟩ :
        Σ g, PairResidual P₁ P₂ g) = ⟨k, x⟩) :
    ∃ (m : ℕ) (de : Fin m → ℤ) (e : Fin m → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ)
      (σ : (Bool × ι × c.gaugeData.Res) ⊕ Fin m ⊕ Fin m ≃
        Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)),
      (∀ r y, coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠ de r →
        e r y = 0) ∧
      ⊤ ≤ Submodule.span ℝ (Set.range
        (imageFrame (identificationMatrix c₁ c₂ c ι Φ) (seamImage G c₁ c₂ ι) e)) ∧
      (∀ t, Even (coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (σ t)) ↔
        Even (imageDegree (coordinateDegree c.gaugeData.deg) de t)) ∧
      Fintype.card {r // Even (de r)} =
        Fintype.card {r // Even (e₀ r).1} * Fintype.card ι ∧
      Fintype.card {r // Odd (de r)} = Fintype.card {r // Odd (e₀ r).1} * Fintype.card ι ∧
      parityBerezinian (imageDegree (coordinateDegree c.gaugeData.deg) de)
          (Matrix.of fun t t' => imageFrame (identificationMatrix c₁ c₂ c ι Φ)
            (seamImage G c₁ c₂ ι) e t (σ t')) =
        |berezinian a₁₂ w| ^ Fintype.card ι := by
  have hfin := BoundaryGluing.finite_setOf_nontrivial_pairResidual (P₁ := P₁) (P₂ := P₂)
  set s := hfin.toFinset
  have hs : ∀ g, Nontrivial (PairResidual P₁ P₂ g) → g ∈ s := fun g h => hfin.mem_toFinset.2 h
  have hs' : ∀ (u : GradedBasis (PairResidual P₁ P₂)) g
      (_ : Fin (finrank ℝ (PairResidual P₁ P₂ g))), g ∈ s := fun u g j =>
    hs g (Module.nontrivial_of_finrank_pos (R := ℝ) j.pos)
  -- the vectors of a component are the members of `w`, up to sign
  obtain ⟨R, hR⟩ := exists_frameDuals (c := c) hb₁ hb₂ hb hΦ hD hDQ hiso horth hdet
  obtain ⟨ηX, εX, hεX, hηX, -⟩ := exists_readingEquiv (s := s) (v := frameVector c Φ D e₀) (r := R) w (fun x x' => by convert hR x x') (fun x => by
    rcases x with y | r | r
    · obtain ⟨g, j, e, he, hy⟩ := ha y
      obtain ⟨j', hj'⟩ := (hw g (Φ g (a g j))).2 (.inl ⟨j, rfl⟩)
      refine ⟨⟨g, hs' w g j'⟩, j', e, he, ?_⟩
      show (⟨_, Φ _ _⟩ : Σ g, PairResidual P₁ P₂ g) = ⟨g, e • w g j'⟩
      rw [hj', ← map_smul]
      exact congrArg (fun p : Σ g, ResidualFields P g =>
        (⟨p.1, Φ p.1 p.2⟩ : Σ g, PairResidual P₁ P₂ g)) hy
    · obtain ⟨j, hj⟩ := (hw _ (e₀ r).2).2 (.inr (.inl ⟨r, rfl⟩))
      exact ⟨⟨_, hs' w _ j⟩, j, 1, abs_one, by rw [one_smul, hj]; rfl⟩
    · obtain ⟨j, hj⟩ := (hw _ (D (e₀ r).1 ((e₀ r).1 - 1) (e₀ r).2)).2 (.inr (.inr ⟨r, rfl⟩))
      exact ⟨⟨_, hs' w _ j⟩, j, 1, abs_one, by rw [one_smul, hj]; rfl⟩) (fun g j => by
    rcases (hw g (w g j)).1 ⟨j, rfl⟩ with ⟨i, hi⟩ | ⟨r, hr⟩ | ⟨r, hr⟩
    · obtain ⟨y, e, he, hy⟩ := ha' g.1 i
      refine ⟨.inl y, e, he, ?_⟩
      rw [hi, ← map_smul]
      exact congrArg (fun p : Σ g, ResidualFields P g =>
        (⟨p.1, Φ p.1 p.2⟩ : Σ g, PairResidual P₁ P₂ g)) hy
    · exact ⟨.inr (.inl r), 1, abs_one, by rw [one_smul]; exact hr⟩
    · exact ⟨.inr (.inr r), 1, abs_one, by rw [one_smul]; exact hr⟩)
  -- the coordinates read the members of a product basis
  obtain ⟨ηY, εY, hεY, hηY, hread⟩ := exists_readingEquiv (s := s) (v := pairVector c₁ c₂) (r := pairRead c₁ c₂ b₁ b₂) a₁₂
    (fun y y' => by convert pairRead_pairVector hb₁ hb₂ y y') (fun y => by
      obtain ⟨inA, r | r⟩ := y
      · obtain ⟨g, j, e, he, hy⟩ := ha₁ (inA, r)
        obtain ⟨j', hj'⟩ : ((a₁ g j, 0) : PairResidual P₁ P₂ g) ∈ Set.range (a₁₂ g) := by
          rw [h₁₂]
          exact .inl ⟨j, rfl⟩
        refine ⟨⟨g, hs' a₁₂ g j'⟩, j', e, he, ?_⟩
        rw [hj', Prod.smul_mk, smul_zero]
        exact congrArg (fun p : Σ g, ResidualFields P₁ g =>
          (⟨p.1, (p.2, 0)⟩ : Σ g, PairResidual P₁ P₂ g)) hy
      · obtain ⟨g, j, e, he, hy⟩ := ha₂ (inA, r)
        obtain ⟨j', hj'⟩ : ((0, a₂ g j) : PairResidual P₁ P₂ g) ∈ Set.range (a₁₂ g) := by
          rw [h₁₂]
          exact .inr ⟨j, rfl⟩
        refine ⟨⟨g, hs' a₁₂ g j'⟩, j', e, he, ?_⟩
        rw [hj', Prod.smul_mk, smul_zero]
        exact congrArg (fun p : Σ g, ResidualFields P₂ g =>
          (⟨p.1, (0, p.2)⟩ : Σ g, PairResidual P₁ P₂ g)) hy) (fun g j => by
    rcases (h₁₂ g).subset ⟨j, rfl⟩ with ⟨i, hi⟩ | ⟨i, hi⟩
    · obtain ⟨⟨inA, r⟩, e, he, hy⟩ := ha₁' g.1 i
      refine ⟨(inA, .inl r), e, he, ?_⟩
      rw [← hi, Prod.smul_mk, smul_zero]
      exact congrArg (fun p : Σ g, ResidualFields P₁ g =>
        (⟨p.1, (p.2, 0)⟩ : Σ g, PairResidual P₁ P₂ g)) hy
    · obtain ⟨⟨inA, r⟩, e, he, hy⟩ := ha₂' g.1 i
      refine ⟨(inA, .inr r), e, he, ?_⟩
      rw [← hi, Prod.smul_mk, smul_zero]
      exact congrArg (fun p : Σ g, ResidualFields P₂ g =>
        (⟨p.1, (0, p.2)⟩ : Σ g, PairResidual P₁ P₂ g)) hy)
  -- the frame
  let q := Fintype.equivFin (Fin m₀ × ι)
  let cc := componentCoordinates (c₁ := c₁) (c₂ := c₂) (ι := ι) b₁ b₂
  let de : Fin (Fintype.card (Fin m₀ × ι)) → ℤ := fun r => (e₀ (q.symm r).1).1
  let e := fun r => cc (q.symm r).2 _ (e₀ (q.symm r).1).2
  let ρ : (Bool × ι × c.gaugeData.Res) ⊕ Fin (Fintype.card (Fin m₀ × ι)) ⊕
      Fin (Fintype.card (Fin m₀ × ι)) ≃ ((Bool × c.gaugeData.Res) ⊕ Fin m₀ ⊕ Fin m₀) × ι :=
    { toFun := Sum.elim (fun x => (.inl (x.1, x.2.2), x.2.1))
        (Sum.elim (fun r => (.inr (.inl (q.symm r).1), (q.symm r).2))
          fun r => (.inr (.inr (q.symm r).1), (q.symm r).2))
      invFun := fun z => Sum.elim (fun y => .inl (y.1, z.2, y.2))
        (Sum.elim (fun r => .inr (.inl (q (r, z.2)))) fun r => .inr (.inr (q (r, z.2)))) z.1
      left_inv := by rintro (x | r | r) <;> simp
      right_inv := by rintro ⟨y | r | r, i⟩ <;> simp }
  let π : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) ≃
      BasisIndex (PairResidual P₁ P₂) s × ι :=
    { toFun := fun y => (ηY (y.1, y.2.2), y.2.1)
      invFun := fun z => ((ηY.symm z.1).1, z.2, (ηY.symm z.1).2)
      left_inv := fun y => by simp
      right_inv := fun z => by simp }
  let τ := ρ.trans (ηX.prodCongr (Equiv.refl ι))
  have hrow : ∀ t, imageFrame (identificationMatrix c₁ c₂ c ι Φ) (seamImage G c₁ c₂ ι) e t =
      cc (ρ t).2 (frameVector c Φ D e₀ (ρ t).1).1 (frameVector c Φ D e₀ (ρ t).1).2 := by
    rintro (x | r | r)
    · exact identificationMatrix_eq hb₁ hb₂ hΦ x
    · rfl
    · exact seamImage_componentCoordinates G hb₁ hb₂ hDQ _ _
  have hdegree : ∀ t, imageDegree (coordinateDegree c.gaugeData.deg) de t = (τ t).1.1.1 := by
    intro t
    refine Eq.trans ?_ (congrArg Sigma.fst (hηX (ρ t).1))
    rcases t with x | r | r
    exacts [c.coordinateVector_degree x.2.1 (x.1, x.2.2), rfl, rfl]
  have hdegY : ∀ y, coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y =
      (π y).1.1.1 := fun y =>
    (pairVector_degree c₁ c₂ y.2.1 (y.1, y.2.2)).trans (congrArg Sigma.fst (hηY (y.1, y.2.2)))
  refine ⟨_, de, e, τ.trans π.symm,
    fun r y => componentCoordinates_eq_zero hb₁ hb₂ _ _ y, ?_, fun t => by
      rw [hdegY, hdegree, Equiv.trans_apply, Equiv.apply_symm_apply], ?_, ?_, ?_⟩
  · refine (Pi.basisFun ℝ _).span_eq.ge.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨y, rfl⟩
    rw [Pi.basisFun_apply, SetLike.mem_coe,
      ← componentCoordinates_pairVector hb₁ hb₂ y.2.1 (y.1, y.2.2)]
    show cc _ _ _ ∈ _
    rw [← (w (pairVector c₁ c₂ (y.1, y.2.2)).1).sum_repr (pairVector c₁ c₂ (y.1, y.2.2)).2,
      map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨x, hx⟩ := ηX.surjective ⟨⟨_, hs' w _ j⟩, j⟩
    have hv := hηX x
    rw [hx] at hv
    have h := congrArg (fun p : Σ g, PairResidual P₁ P₂ g => cc y.2.1 p.1 p.2) hv
    simp only [map_smul] at h
    have hmem : imageFrame (identificationMatrix c₁ c₂ c ι Φ) (seamImage G c₁ c₂ ι) e
        (ρ.symm (x, y.2.1)) = εX x • cc y.2.1 _ (w _ j) := by
      rw [hrow, Equiv.apply_symm_apply]
      exact h
    have hne : εX x * εX x = 1 := by rw [← abs_mul_abs_self, hεX, one_mul]
    rw [← one_smul ℝ (cc y.2.1 _ (w _ j)), ← hne, ← smul_smul, ← hmem]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · rw [Fintype.card_congr ((q.symm.subtypeEquiv (q := fun z => Even (e₀ z.1).1)
      fun r => Iff.rfl).trans (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun r => Even (e₀ r).1))),
      Fintype.card_prod]
  · rw [Fintype.card_congr ((q.symm.subtypeEquiv (q := fun z => Odd (e₀ z.1).1)
      fun r => Iff.rfl).trans (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun r => Odd (e₀ r).1))),
      Fintype.card_prod]
  · refine parityBerezinian_eq_berezinian_pow a₁₂ w hs τ τ (δ := fun t => εX (ρ t).1)
      (ε := fun t => εY ((π.symm (τ t)).1, (π.symm (τ t)).2.2))
      (fun t => by rw [hdegree]) (fun t => by rw [hdegree]) (fun t => hεX _) (fun t => hεY _)
      fun t t' => ?_
    rw [Matrix.of_apply, hrow, Equiv.trans_apply]
    show componentCoordinates b₁ b₂ _ _ _ _ = _
    rw [componentCoordinates_apply]
    set y := π.symm (τ t') with hy
    have hτ : τ t' = (ηY (y.1, y.2.2), y.2.1) := (π.apply_symm_apply (τ t')).symm
    have h := congrArg (fun p : Σ g, PairResidual P₁ P₂ g =>
      pairRead c₁ c₂ b₁ b₂ (y.1, y.2.2) p.1 p.2) (hηX (ρ t).1)
    simp only [map_smul, smul_eq_mul] at h
    rw [h, hread w (y.1, y.2.2) (ηX (ρ t).1), hτ, Matrix.blockDiagonal_apply']
    rw [show τ t = (ηX (ρ t).1, (ρ t).2) from rfl]
    by_cases hi : y.2.1 = (ρ t).2
    · simp [hi]
      ring
    · simp [hi, Ne.symm hi]

end QuantisationTheory.BVBFV.GluedState

end
