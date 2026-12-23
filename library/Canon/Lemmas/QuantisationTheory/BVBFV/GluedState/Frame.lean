/-
Frames of the fibre integral of a glued state, with their matching.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.FibreIntegral.Frames
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Symplectic
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Reduction

/-!
# Frames of the fibre integral of a glued state

The rows of the matrix of a compatible identification, the lines and their conjugates form a
homogeneous basis of the residual coordinates of the two pieces, so they are matched with the
coordinates by degree.  The form of the seam pairs an `A`-coordinate with a `B`-coordinate only,
so changing the sign of the `A`-coordinates changes its sign.  Its restriction to the even lines
is nondegenerate and, modulo its radical, congruent to its negative: there are evenly many even
lines.

## Main results

* `QuantisationTheory.BVBFV.GluedState.linearIndependent_frame`: a frame is independent.
* `QuantisationTheory.BVBFV.GluedState.exists_matching_frame`: the matching.
* `QuantisationTheory.BVBFV.GluedState.even_card_evenLines`: the parity of the number of lines.
* `QuantisationTheory.BVBFV.GluedState.exists_frame`: frames as a fibre integral asks for.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedState

section Matching

/-- A homogeneous basis of a space of coordinates has as many members of each degree as there
are coordinates. -/
theorem exists_matching_of_basis {X Y : Type} [Fintype X] [Fintype Y] (B : Basis X ℝ (Y → ℝ))
    {dX : X → ℤ} {dY : Y → ℤ} (h : ∀ x y, dY y ≠ dX x → B x y = 0) :
    ∃ σ : X ≃ Y, ∀ x, dY (σ x) = dX x := by
  have hcard : ∀ g : ℤ, Fintype.card {x // dX x = g} = Fintype.card {y // dY y = g} := by
    intro g
    let p : (Y → ℝ) →ₗ[ℝ] Y → ℝ :=
      LinearMap.pi fun y => if dY y = g then LinearMap.proj y else 0
    have hp : ∀ v y, p v y = if dY y = g then v y else 0 := fun v y => by
      by_cases hy : dY y = g <;> simp [p, hy]
    have h₁ : LinearMap.trace ℝ _ p = ∑ x, if dX x = g then (1 : ℝ) else 0 := by
      rw [LinearMap.trace_eq_matrix_trace ℝ B, Matrix.trace]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx : p (B x) = if dX x = g then B x else 0 := funext fun y => by
        rw [hp]
        by_cases hy : dY y = dX x
        · rw [hy]; by_cases hg : dX x = g <;> simp [hg]
        · rw [h x y hy]; by_cases hg : dX x = g <;> simp [hg, h x y hy]
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hx]
      by_cases hg : dX x = g <;> simp [hg]
    have h₂ : LinearMap.trace ℝ _ p = ∑ y, if dY y = g then (1 : ℝ) else 0 := by
      rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ Y), Matrix.trace]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [hp]
    have e := h₁.symm.trans h₂
    rw [Finset.sum_boole, Finset.sum_boole] at e
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact_mod_cast e
  exact ⟨Equiv.ofFiberEquiv fun g => Fintype.equivOfCardEq (hcard g),
    fun x => Equiv.ofFiberEquiv_map _ x⟩

variable {n : ℕ} {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ'] {deg : ρ → ℕ}
  {deg' : ρ' → ℕ} {m : ℕ} {de : Fin m → ℤ} {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ}
  {e f : Fin m → Bool × ι × ρ → ℝ}

/-- The image, the lines and their conjugates are independent. -/
theorem linearIndependent_frame {L : Type} [Fintype L] [DecidableEq L]
    {e f : L → Bool × ι × ρ → ℝ} (hind : LinearIndependent ℝ M)
    (horth : ∀ r x, coordinatePairing n deg (e r) (M x) = 0 ∧
      coordinatePairing n deg (f r) (M x) = 0)
    (hdual : ∀ r s, coordinatePairing n deg (e r) (e s) = 0 ∧
      coordinatePairing n deg (e r) (f s) = if r = s then 1 else 0) :
    LinearIndependent ℝ (Sum.elim M (Sum.elim e f)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hg
  have hc : ∀ r, g (Sum.inr (Sum.inr r)) = 0 := fun r => by
    have := congrArg (pairingForm deg n (e r)) hg
    simp only [map_add, map_sum, map_smul, map_zero, smul_eq_mul,
      show ∀ x, pairingForm deg n (e r) (M x) = 0 from fun x => (horth r x).1,
      show ∀ s, pairingForm deg n (e r) (e s) = 0 from fun s => (hdual r s).1,
      show ∀ s, pairingForm deg n (e r) (f s) = if r = s then 1 else 0 from
        fun s => (hdual r s).2] at this
    simpa using this
  have hb : ∀ r, g (Sum.inr (Sum.inl r)) = 0 := fun r => by
    have := congrArg (pairingForm deg n (f r)) hg
    simp only [hc, zero_smul, Finset.sum_const_zero, add_zero, map_add, map_sum, map_smul,
      map_zero, smul_eq_mul,
      show ∀ x, pairingForm deg n (f r) (M x) = 0 from fun x => (horth r x).2,
      show ∀ s, pairingForm deg n (f r) (e s) = if s = r then 1 else 0 from
        fun s => (coordinatePairing_symm deg _ _).trans (hdual s r).2] at this
    simpa using this
  have ha := Fintype.linearIndependent_iff.1 hind (fun x => g (Sum.inl x))
    (by simpa [hb, hc] using hg)
  rintro (x | r | r)
  exacts [ha x, hb r, hc r]

/-- **The coordinates are matched with the frame, keeping the degree.** -/
theorem exists_matching_frame (hind : LinearIndependent ℝ M)
    (hM : ∀ x y, coordinateDegree deg y ≠ coordinateDegree deg' x → M x y = 0)
    (hdeg : ∀ r y, (coordinateDegree deg y ≠ de r → e r y = 0) ∧
      (coordinateDegree deg y ≠ -1 - de r → f r y = 0))
    (horth : ∀ r x, coordinatePairing n deg (e r) (M x) = 0 ∧
      coordinatePairing n deg (f r) (M x) = 0)
    (hdual : ∀ r s, coordinatePairing n deg (e r) (e s) = 0 ∧
      coordinatePairing n deg (e r) (f s) = if r = s then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range M ∪ Set.range e ∪ Set.range f) = ⊤) :
    ∃ σ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ,
      ∀ x, coordinateDegree deg (σ x) = frameDegree deg' de x := by
  have hrange : Set.range (Sum.elim M (Sum.elim e f)) = Set.range M ∪ Set.range e ∪ Set.range f := by
    rw [Set.Sum.elim_range, Set.Sum.elim_range, Set.union_assoc]
  obtain ⟨σ, hσ⟩ := exists_matching_of_basis
    (dX := frameDegree deg' de) (dY := coordinateDegree deg)
    (Basis.mk (linearIndependent_frame hind horth hdual) (by rw [hrange, hspan]))
      fun x y hy => by
      rw [Basis.mk_apply]
      rcases x with x | r | r
      exacts [hM x y hy, (hdeg r y).1 hy, (hdeg r y).2 hy]
  exact ⟨σ, hσ⟩

end Matching

section Lines

variable {Y : Type} [Fintype Y] [DecidableEq Y] {S : Matrix Y Y ℝ} {ε : Y → ℝ} {d : Y → ℤ} {m : ℕ}
  {de : Fin m → ℤ} {e : Fin m → Y → ℝ} {q : Matrix (Fin m) (Fin m) ℝ}

/-- **On the even lines a form that a change of signs negates is congruent to its negative**: it
is nondegenerate there and vanishes on what is orthogonal to all lines. -/
theorem exists_neg_evenBlock_eq_congr (hS : ∀ y y', d y + d y' ≠ 0 → S y y' = 0)
    (hsymm : ∀ y y', Even (d y) → S y y' = S y' y)
    (hε : ∀ y y', ε y * ε y' * S y y' = -S y y')
    (he : ∀ r y, d y ≠ de r → e r y = 0)
    (hq : ∀ r s, q r s = Matrix.toBilin' S (e r) (e s)) (hdet : q.det ≠ 0)
    (hrad : ∀ v, (∀ r, Matrix.toBilin' S v (e r) = 0) → ∀ w, Matrix.toBilin' S v w = 0) :
    (q.submatrix (fun r : {r // Even (de r)} => r.1) fun r => r.1).det ≠ 0 ∧
      ∃ T : Matrix {r // Even (de r)} {r // Even (de r)} ℝ,
        -(q.submatrix (fun r : {r // Even (de r)} => r.1) fun r => r.1) =
          T * (q.submatrix (fun r : {r // Even (de r)} => r.1) fun r => r.1) * T.transpose := by
  set E := {r : Fin m // Even (de r)}
  set B := Matrix.toBilin' S with hB
  let J : (Y → ℝ) → Y → ℝ := fun v y => ε y * v y
  have hJ : ∀ v w, B (J v) (J w) = -B v w := fun v w => by
    simp only [hB, Matrix.toBilin'_apply, J, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    linear_combination (v y * w y') * hε y y'
  have hevenE : ∀ (r : E) y, ¬ Even (d y) → e r y = 0 := fun r y hy =>
    he r y fun h => hy (h ▸ r.2)
  have hevenJ : ∀ (r : E) y, ¬ Even (d y) → J (e r) y = 0 := fun r y hy => by
    simp [J, hevenE r y hy]
  have hcomm : ∀ v w, (∀ y, ¬ Even (d y) → v y = 0) → B v w = B w v := fun v w hv => by
    simp only [hB, Matrix.toBilin'_apply]
    rw [Finset.sum_comm (f := fun y y' => w y * S y y' * v y')]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    by_cases hy : Even (d y)
    · rw [hsymm y y' hy]; ring
    · simp [hv y hy]
  have hodd : ∀ v, (∀ y, ¬ Even (d y) → v y = 0) → ∀ s, ¬ Even (de s) → B v (e s) = 0 := by
    intro v hv s hs
    simp only [hB, Matrix.toBilin'_apply]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun y' _ => ?_
    by_cases hy : Even (d y)
    · by_cases hy' : d y' = de s
      · rw [hS y y' fun h => hs ?_, mul_zero, zero_mul]
        rw [← hy', eq_neg_of_add_eq_zero_right h]
        exact hy.neg
      · rw [he s y' hy', mul_zero]
    · rw [hv y hy, zero_mul, zero_mul]
  set qE : Matrix E E ℝ := Matrix.of fun r s => q r.1 s.1 with hqE
  have hqdeg : ∀ r s, Even (de r) → ¬ Even (de s) → q r s = 0 := fun r s hr hs => by
    rw [hq]
    exact hodd _ (fun y hy => he r y fun h => hy (h ▸ hr)) s hs
  have hdetE : qE.det ≠ 0 := by
    intro h0
    obtain ⟨a, ha, haq⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    refine hdet (Matrix.exists_vecMul_eq_zero_iff.1
      ⟨fun r => if h : Even (de r) then a ⟨r, h⟩ else 0, fun hz => ha ?_, ?_⟩)
    · funext r
      simpa [r.2] using congrFun hz r.1
    · funext s
      simp only [Matrix.vecMul, dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun r => Even (de r)))
        (fun r _ hr => by rw [dif_neg (by simpa using hr), zero_mul]),
        Finset.sum_subtype _ (p := fun r => Even (de r)) (fun r => by simp)]
      by_cases hs : Even (de s)
      · refine Eq.trans ?_ (congrFun haq ⟨s, hs⟩)
        exact Finset.sum_congr rfl fun r _ => by simp [r.2, hqE]
      · exact Finset.sum_eq_zero fun r _ => by rw [hqdeg r.1 s r.2 hs, mul_zero]
  let A : Matrix E E ℝ := Matrix.of fun r t => B (J (e r.1)) (e t.1)
  set T := A * qE⁻¹
  have hT : T * qE = A := Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.2 hdetE)
  have hcore : ∀ (r : E) w, B (J (e r.1)) w = ∑ s, T r s * B (e s.1) w := by
    intro r w
    have key := hrad (J (e r.1) - ∑ s, T r s • e s.1) (fun s => ?_) w
    · simpa [map_sub, map_sum, sub_eq_zero] using key
    · simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.coe_sum,
        Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul, sub_eq_zero]
      by_cases hs : Even (de s)
      · refine Eq.trans ?_ (Finset.sum_congr rfl fun u _ => by rw [← hq])
        exact (congrFun (congrFun hT r) ⟨s, hs⟩).symm
      · rw [hodd _ (hevenJ r) s hs, Finset.sum_eq_zero fun u _ => by
          rw [hodd _ (hevenE u) s hs, mul_zero]]
  have hmain : -qE = T * (T * qE).transpose := by
    ext r s
    rw [Matrix.neg_apply, Matrix.mul_apply, hqE, Matrix.of_apply, hq, ← hJ, hcore]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.transpose_apply, hT, hcomm (e t.1) _ (hevenE t)]
    rfl
  have hqsymm : qE.transpose = qE := Matrix.ext fun r s => by
    show q s.1 r.1 = q r.1 s.1
    rw [hq, hq, hcomm (e s.1) _ (hevenE s)]
  refine ⟨hdetE, T, hmain.trans ?_⟩
  rw [Matrix.transpose_mul, hqsymm, ← Matrix.mul_assoc]
  rfl

/-- **There are evenly many even lines**: on them a form that a change of signs negates is
nondegenerate, and it vanishes on what is orthogonal to all lines. -/
theorem even_card_evenLines (hS : ∀ y y', d y + d y' ≠ 0 → S y y' = 0)
    (hsymm : ∀ y y', Even (d y) → S y y' = S y' y)
    (hε : ∀ y y', ε y * ε y' * S y y' = -S y y')
    (he : ∀ r y, d y ≠ de r → e r y = 0)
    (hq : ∀ r s, q r s = Matrix.toBilin' S (e r) (e s)) (hdet : q.det ≠ 0)
    (hrad : ∀ v, (∀ r, Matrix.toBilin' S v (e r) = 0) → ∀ w, Matrix.toBilin' S v w = 0) :
    Even (Fintype.card {r // Even (de r)}) := by
  obtain ⟨hdetE, T, hT⟩ := exists_neg_evenBlock_eq_congr hS hsymm hε he hq hdet hrad
  have h := congrArg Matrix.det hT
  rw [Matrix.det_neg, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
  have hsign : (-1 : ℝ) ^ Fintype.card {r // Even (de r)} = T.det * T.det :=
    mul_right_cancel₀ hdetE (h.trans (by ring))
  rcases Nat.even_or_odd (Fintype.card {r // Even (de r)}) with h' | h'
  · exact h'
  · exfalso
    rw [h'.neg_one_pow] at hsign
    nlinarith [mul_self_nonneg T.det]

end Lines

section Seam

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) (c : ResidualBases gf) {ι : Type}

/-- The form of the seam does not see the other kind of coordinate of either piece. -/
theorem seamMatrix_eq_zero_of_unseen {y : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)}
    (h : y.1 ≠ y.2.2.isLeft) (y' : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) :
    seamMatrix G c₁ c₂ y y' = 0 ∧ seamMatrix G c₁ c₂ y' y = 0 := by
  have h0 : seamPart P₁ P₂ _ (pairVector c₁ c₂ (y.1, y.2.2)).2 = 0 := by
    obtain ⟨_ | _, i, r | r⟩ := y
    · rfl
    · exact absurd rfl h
    · exact absurd rfl h
    · rfl
  constructor <;>
  · unfold seamMatrix
    split_ifs
    · exact G.seamBilin_eq_zero_of_seamPart (by tauto)
    · rfl

/-- The form of the seam pairs coordinates of different kinds. -/
theorem seamMatrix_eq_zero_of_kind {y y' : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)}
    (h : y.1 = y'.1) : seamMatrix G c₁ c₂ y y' = 0 := by
  by_cases hy : y.1 = y.2.2.isLeft
  swap
  · exact (seamMatrix_eq_zero_of_unseen G c₁ c₂ hy y').1
  by_cases hy' : y'.1 = y'.2.2.isLeft
  swap
  · exact (seamMatrix_eq_zero_of_unseen G c₁ c₂ hy' y).2
  obtain ⟨a, i, r | r⟩ := y <;> obtain ⟨a', i', r' | r'⟩ := y' <;>
    simp only [Sum.isLeft_inl, Sum.isLeft_inr] at h hy hy' <;> subst hy hy'
  · exact (seamMatrix_same G c₁ c₂ _ _ _ _).1 r r'
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact (seamMatrix_same G c₁ c₂ _ _ _ _).2 r r'

/-- The form of the seam has degree zero. -/
theorem seamMatrix_eq_zero_of_degree {y y' : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)}
    (h : coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y +
      coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y' ≠ 0) :
    seamMatrix G c₁ c₂ y y' = 0 := by
  rw [pairVector_degree c₁ c₂ y.2.1 (y.1, y.2.2),
    pairVector_degree c₁ c₂ y'.2.1 (y'.1, y'.2.2)] at h
  rw [seamMatrix]
  split_ifs
  · rw [G.seamBilin_eq_zero_of_add_ne h]; rfl
  · rfl

variable {c₁ c₂ c} [Fintype ι]
  {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}

/-- **The rows of the matrix of a compatible identification are paired as the coordinates.** -/
theorem coordinatePairing_identificationMatrix (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ) (x x' : Bool × ι × c.gaugeData.Res) :
    coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg)
      (identificationMatrix c₁ c₂ c ι Φ x') (identificationMatrix c₁ c₂ c ι Φ (!x.1, x.2)) =
      if x' = x then koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (c.gaugeData.deg x.2.2 : ℤ))) else 0 := by
  rw [identificationMatrix_eq hb₁ hb₂ hΦ, identificationMatrix_eq hb₁ hb₂ hΦ,
    coordinatePairing_componentCoordinates hb₁ hb₂, hΦ.1]
  have hd := ResidualBases.coordinateRead_coordinateVector (c := c) hb (x.1, x.2.2)
    (x'.1, x'.2.2)
  rw [ResidualBases.coordinateRead_apply] at hd
  have hb' : b (c.coordinateVector (x'.1, x'.2.2)).1 (c.coordinateVector (!x.1, x.2.2)).1
      (c.coordinateVector (x'.1, x'.2.2)).2 (c.coordinateVector (!x.1, x.2.2)).2 =
      if (x.1, x.2.2) = (x'.1, x'.2.2) then
        koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (c.gaugeData.deg x.2.2 : ℤ))) else 0 := by
    have h := congrArg
      (koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (c.gaugeData.deg x.2.2 : ℤ))) * ·) hd
    rw [← mul_assoc, coordinateSign_mul_self, one_mul] at h
    rw [h, mul_ite, mul_one, mul_zero]
  obtain ⟨a, i, r⟩ := x
  obtain ⟨a', i', r'⟩ := x'
  dsimp only at hb' ⊢
  rw [hb']
  by_cases hi : i' = i
  · simp [hi, eq_comm]
  · simp [hi]

/-- **The rows of the matrix of a compatible identification are independent.** -/
theorem linearIndependent_identificationMatrix (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ) :
    LinearIndependent ℝ (identificationMatrix c₁ c₂ c ι Φ) := by
  set deg := Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg
  rw [Fintype.linearIndependent_iff]
  intro g hg x
  have := congrArg (fun v => pairingForm deg n v
    (identificationMatrix c₁ c₂ c ι Φ (!x.1, x.2))) hg
  simp only [map_sum, map_smul, map_zero, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
    show ∀ x', pairingForm deg n (identificationMatrix c₁ c₂ c ι Φ x')
      (identificationMatrix c₁ c₂ c ι Φ (!x.1, x.2)) = _ from
        coordinatePairing_identificationMatrix G hb₁ hb₂ hb hΦ x, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  refine (mul_eq_zero.1 this).resolve_right fun h0 => ?_
  have h1 := coordinateSign_mul_self n (c.gaugeData.deg x.2.2)
  simp [h0] at h1

/-- **A vector that the form of the seam pairs to zero with all lines is in its radical.** -/
theorem seamMatrix_radical (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    {m : ℕ} {e f : Fin m → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ}
    {q : Matrix (Fin m) (Fin m) ℝ}
    (horth : ∀ r x, coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (e r)
      (identificationMatrix c₁ c₂ c ι Φ x) = 0)
    (hdual : ∀ r s,
      coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (e r) (e s) = 0 ∧
      coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (e r) (f s) =
        if r = s then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range (identificationMatrix c₁ c₂ c ι Φ) ∪ Set.range e ∪
      Set.range f) = ⊤)
    (hq : ∀ r s, q r s = Matrix.toBilin' (Matrix.of (seamMatrix G c₁ c₂)) (e r) (e s))
    (hdet : q.det ≠ 0) {v : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ}
    (hv : ∀ r, Matrix.toBilin' (Matrix.of (seamMatrix G c₁ c₂)) v (e r) = 0)
    (w : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ) :
    Matrix.toBilin' (Matrix.of (seamMatrix G c₁ c₂)) v w = 0 := by
  set deg := Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg
  set M := identificationMatrix c₁ c₂ c ι Φ
  set B := Matrix.toBilin' (Matrix.of (seamMatrix G c₁ c₂ (ι := ι))) with hB
  -- the vector whose pairing is the form on a line
  let z : Fin m → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ := fun r y =>
    koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (deg y.2.2 : ℤ))) *
      ∑ y', e r y' * seamMatrix G c₁ c₂ y' (!y.1, y.2)
  have hz₁ : ∀ r u, coordinatePairing n deg (z r) u = B (e r) u := fun r u => by
    simp only [hB, Matrix.toBilin'_apply, Matrix.of_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs : koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (deg s : ℤ))) *
        koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (deg s : ℤ))) = 1 := coordinateSign_mul_self n _
    simp only [z, Bool.not_true, Bool.not_false]
    linear_combination (u (true, i, s) * (∑ y', e r y' * seamMatrix G c₁ c₂ y' (true, i, s)) +
      u (false, i, s) * (∑ y', e r y' * seamMatrix G c₁ c₂ y' (false, i, s))) * hs
  have hz₀ : ∀ r, B v (z r) = 0 := fun r => by
    simp only [hB, Matrix.toBilin'_apply, Matrix.of_apply]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun y' _ => ?_
    by_cases hy : y'.1 = y'.2.2.isLeft
    · have hz : z r y' = 0 := mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ => by
        rw [(seamMatrix_eq_zero_of_unseen G c₁ c₂ (y := (!y'.1, y'.2))
          (by rcases y' with ⟨_ | _, i, s | s⟩ <;> simp_all) u).2, mul_zero])
      rw [hz, mul_zero]
    · rw [(seamMatrix_eq_zero_of_unseen G c₁ c₂ hy y).2, mul_zero, zero_mul]
  have hM₀ : ∀ x, B v (M x) = 0 := fun x => by
    simp only [hB, Matrix.toBilin'_apply, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [show ∑ y', seamMatrix G c₁ c₂ y y' * M x y' = 0 from (Finset.sum_congr rfl
      fun y' _ => mul_comm _ _).trans (sum_seamMatrix_identificationMatrix G hb₁ hb₂ hΦ x y).2,
      mul_zero]
  -- subtract combinations of the `z`, then only rows and lines are left
  let t : Fin m → ℝ := Matrix.vecMul (fun s => coordinatePairing n deg (e s) w) q⁻¹
  let u := w - ∑ r, t r • z r
  have hu : ∀ s, pairingForm deg n (e s) u = 0 := fun s => by
    have e' : ∀ r, pairingForm deg n (e s) (z r) = q r s := fun r =>
      (coordinatePairing_symm deg _ _).trans ((hz₁ r (e s)).trans (hq r s).symm)
    simp only [u, map_sub, map_sum, map_smul, smul_eq_mul, e', sub_eq_zero]
    show coordinatePairing n deg (e s) w = Matrix.vecMul t q s
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.vecMul_one]
  have humem : u ∈ Submodule.span ℝ (Set.range (Sum.elim M (Sum.elim e f))) := by
    rw [Set.Sum.elim_range, Set.Sum.elim_range, ← Set.union_assoc, hspan]
    exact Submodule.mem_top
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 humem
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hg
  have hf : ∀ s, g (Sum.inr (Sum.inr s)) = 0 := fun s => by
    have := hu s
    rw [← hg] at this
    simp only [map_add, map_sum, map_smul, smul_eq_mul,
      show ∀ x, pairingForm deg n (e s) (M x) = 0 from fun x => horth s x,
      show ∀ r, pairingForm deg n (e s) (e r) = 0 from fun r => (hdual s r).1,
      show ∀ r, pairingForm deg n (e s) (f r) = if s = r then 1 else 0 from
        fun r => (hdual s r).2] at this
    simpa using this
  have hBu : B v u = 0 := by
    rw [← hg]
    simp [map_sum, hM₀, hv, hf]
  simpa [u, map_sum, hz₀] using hBu

/-- **A frame of the form of the seam has a matching with the coordinates and evenly many even
lines.** -/
theorem exists_matching_seamFrame (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ) {m : ℕ} {de : Fin m → ℤ}
    {e f : Fin m → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ}
    {q : Matrix (Fin m) (Fin m) ℝ}
    (hdeg : ∀ r y, (coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠ de r →
        e r y = 0) ∧
      (coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠ -1 - de r → f r y = 0))
    (horth : ∀ r x, coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (e r)
        (identificationMatrix c₁ c₂ c ι Φ x) = 0 ∧
      coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (f r)
        (identificationMatrix c₁ c₂ c ι Φ x) = 0)
    (hdual : ∀ r s,
      coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (e r) (e s) = 0 ∧
      coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (e r) (f s) =
        if r = s then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range (identificationMatrix c₁ c₂ c ι Φ) ∪ Set.range e ∪
      Set.range f) = ⊤)
    (hdet : q.det ≠ 0)
    (hq : ∀ r s, q r s = ∑ y, ∑ y', e r y * e s y' * seamMatrix G c₁ c₂ y y') :
    ∃ σ : (Bool × ι × c.gaugeData.Res) ⊕ Fin m ⊕ Fin m ≃
        Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res),
      (∀ x, Even (coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (σ x)) ↔
        Even (frameDegree c.gaugeData.deg de x)) ∧
      Even (Fintype.card {r // Even (de r)}) := by
  set deg := Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg
  have hM : ∀ x y, coordinateDegree deg y ≠ coordinateDegree c.gaugeData.deg x →
      identificationMatrix c₁ c₂ c ι Φ x y = 0 := fun x y h => by
    rw [identificationMatrix_eq hb₁ hb₂ hΦ]
    exact componentCoordinates_eq_zero hb₁ hb₂ _ _ y
      (by rwa [← c.coordinateVector_degree x.2.1])
  obtain ⟨σ, hσ⟩ := exists_matching_frame (linearIndependent_identificationMatrix G hb₁ hb₂ hb hΦ)
    hM hdeg horth hdual hspan
  have hq' : ∀ r s, q r s = Matrix.toBilin' (Matrix.of (seamMatrix G c₁ c₂)) (e r) (e s) :=
    fun r s => by
      rw [hq, Matrix.toBilin'_apply]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by
        rw [Matrix.of_apply]; ring
  refine ⟨σ, fun x => by rw [hσ x], ?_⟩
  refine even_card_evenLines (S := Matrix.of (seamMatrix G c₁ c₂)) (d := coordinateDegree deg)
    (de := de) (e := e) (q := q)
    (ε := fun y : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) => if y.1 then -1 else 1)
    (fun y y' h => seamMatrix_eq_zero_of_degree G c₁ c₂ h) (fun y y' h => ?_) (fun y y' => ?_)
    (fun r y => (hdeg r y).1) hq' hdet fun v hv w =>
      seamMatrix_radical G hb₁ hb₂ hΦ (fun r x => (horth r x).1) hdual hspan hq' hdet hv w
  · rw [Matrix.of_apply, Matrix.of_apply, seamMatrix_symm G c₁ c₂ y y', koszulSign,
      Int.negOnePow_even _ (h.mul_right _)]
    simp
  · by_cases hk : y.1 = y'.1
    · simp [Matrix.of_apply, seamMatrix_eq_zero_of_kind G c₁ c₂ hk]
    · have hk' : (if y.1 then (-1 : ℝ) else 1) * (if y'.1 then -1 else 1) = -1 := by
        revert hk
        cases y.1 <;> cases y'.1 <;> simp
      rw [hk', neg_one_mul]

variable (c₁ c₂ c ι)

/-- **Frames as a fibre integral asks for**: those of the form of the seam have a matching with
the coordinates and evenly many even lines. -/
theorem exists_frame :
    ∃ b₁ b₂ b Φ, IsResidualPairing P₁ b₁ ∧ IsResidualPairing P₂ b₂ ∧ IsResidualPairing P b ∧
      IsCompatibleIdentification G b₁ b₂ b Φ ∧
      ∃ (m : ℕ) (de : Fin m → ℤ)
        (e f : Fin m → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ)
        (σ : (Bool × ι × c.gaugeData.Res) ⊕ Fin m ⊕ Fin m ≃
          Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res))
        (q : Matrix (Fin m) (Fin m) ℝ),
        let deg := Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg
        let M := identificationMatrix c₁ c₂ c ι Φ
        (∀ r y, (coordinateDegree deg y ≠ de r → e r y = 0) ∧
          (coordinateDegree deg y ≠ -1 - de r → f r y = 0)) ∧
        (∀ r x, coordinatePairing n deg (e r) (M x) = 0 ∧
          coordinatePairing n deg (f r) (M x) = 0) ∧
        (∀ r s, coordinatePairing n deg (e r) (e s) = 0 ∧
          coordinatePairing n deg (e r) (f s) = if r = s then 1 else 0) ∧
        Submodule.span ℝ (Set.range M ∪ Set.range e ∪ Set.range f) = ⊤ ∧
        (∀ x, Even (coordinateDegree deg (σ x)) ↔
          Even (frameDegree c.gaugeData.deg de x)) ∧
        Even (Fintype.card {r // Even (de r)}) ∧
        (∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r ∧ (de r + de s ≠ 0 → q r s = 0)) ∧
        q.det ≠ 0 ∧
        ∀ r s, q r s = ∑ y, ∑ y', e r y * e s y' * seamMatrix G c₁ c₂ y y' := by
  obtain ⟨b₁, b₂, b, Φ, hb₁, hb₂, hb, hΦ, m, de, e, f, q, hdeg, horth, hdual, hspan, hsymm,
    hdet, hq⟩ := G.exists_residualFrame c₁ c₂ c ι
  obtain ⟨σ, hσ, heven⟩ := exists_matching_seamFrame G hb₁ hb₂ hb hΦ hdeg horth hdual hspan hdet hq
  exact ⟨b₁, b₂, b, Φ, hb₁, hb₂, hb, hΦ, m, de, e, f, σ, q, hdeg, horth, hdual, hspan, hσ, heven,
    hsymm, hdet, hq⟩

end Seam

end QuantisationTheory.BVBFV.GluedState

end
