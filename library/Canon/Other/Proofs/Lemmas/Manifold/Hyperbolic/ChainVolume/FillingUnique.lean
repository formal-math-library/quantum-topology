import Canon.Other.Proofs.CharacterVariety.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.FillingHolonomy
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.NearHolonomy
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.StraightRigidity

/-!
# The volume determines the character at a filling

At the fillings along a normalised family of representations near a complete structure, a
representation with the same eigenvalues of the peripheral pair kills the slope, so it factors
through the group of the filling; if it has the same volume it is conjugate to the member of the
family in the isometry group, and the trace of the meridian fixes the sign of the lift.

## Main results

* `Canon.IsCuspData.frequently_character_eq_of_chainVolume_eq`
-/

noncomputable section

open Complex Filter Set Topology
open scoped Matrix MatrixGroups

namespace Canon

open UpperHalfSpace3 IdealTetrahedron CharacterVariety

/-- Every nonzero vector is the image of the first basis vector under a matrix of determinant
one. -/
private theorem exists_mulVec_first_eq {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    ∃ P : SL(2, ℂ), P.1 *ᵥ ![1, 0] = v := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> simp [h0, h1])
    refine ⟨⟨!![0, -(v 1)⁻¹; v 1, 0], by simp [Matrix.det_fin_two, h1]⟩, funext fun i => ?_⟩
    fin_cases i <;> simp [h0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · refine ⟨⟨!![v 0, 0; v 1, (v 0)⁻¹], by simp [Matrix.det_fin_two, h0]⟩, funext fun i => ?_⟩
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- A matrix with an eigenvector is conjugate to an upper triangular one with that eigenvalue. -/
private theorem conj_entries_of_mulVec {A P : SL(2, ℂ)} {v : Fin 2 → ℂ} {a : ℂ}
    (hP : P.1 *ᵥ ![1, 0] = v) (hA : A.1 *ᵥ v = a • v) :
    (P⁻¹ * A * P).1 0 0 = a ∧ (P⁻¹ * A * P).1 1 0 = 0 ∧
      a * (P⁻¹ * A * P).1 1 1 = 1 := by
  have h : (P⁻¹ * A * P).1 *ᵥ ![1, 0] = a • ![1, 0] := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.mulVec_mulVec, hP, ← Matrix.mulVec_mulVec, hA, ← hP, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  have h00 : (P⁻¹ * A * P).1 0 0 = a := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
  have h10 : (P⁻¹ * A * P).1 1 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1
  have hdet := (P⁻¹ * A * P).2
  rw [Matrix.det_fin_two, h00, h10, mul_zero, sub_zero] at hdet
  exact ⟨h00, h10, hdet⟩

/-- The trace of a matrix with an eigenvalue `a` is `a + a⁻¹`. -/
private theorem trace_eq_of_mulVec {A : SL(2, ℂ)} {v : Fin 2 → ℂ} {a : ℂ} (hv : v ≠ 0)
    (hA : A.1 *ᵥ v = a • v) : A.1.trace = a + a⁻¹ := by
  obtain ⟨P, hP⟩ := exists_mulVec_first_eq hv
  obtain ⟨h00, -, h11⟩ := conj_entries_of_mulVec hP hA
  have h : (P⁻¹ * A * P).1.trace = A.1.trace := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
  rw [← h, Matrix.trace_fin_two, h00, eq_inv_of_mul_eq_one_right h11]

/-- Powers keep eigenvectors. -/
private theorem mulVec_zpow {A : SL(2, ℂ)} {v : Fin 2 → ℂ} {a : ℂ} (ha : a ≠ 0)
    (hA : A.1 *ᵥ v = a • v) (n : ℤ) : (A ^ n).1 *ᵥ v = a ^ n • v := by
  have hinv : (A⁻¹).1 *ᵥ v = a⁻¹ • v := by
    have h := congrArg ((A⁻¹).1 *ᵥ ·) hA
    simp only [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_smul] at h
    rw [eq_inv_smul_iff₀ ha]
    exact h.symm
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hA,
      Matrix.mulVec_smul, ih, smul_smul, zpow_add_one₀ ha, mul_comm]
  | pred n ih =>
    rw [zpow_sub_one, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hinv,
      Matrix.mulVec_smul, ih, smul_smul, zpow_sub_one₀ ha, mul_comm]

/-- A matrix commuting with a diagonalisable one that multiplies one of its eigenvectors by a sign
is that sign, so acts trivially on hyperbolic space. -/
private theorem toIsometryEquiv_eq_one_of_commute {A S : SL(2, ℂ)} {v : Fin 2 → ℂ} {a ε : ℂ}
    (hv : v ≠ 0) (hA : A.1 *ᵥ v = a • v) (hS : S.1 *ᵥ v = ε • v) (ha : a * a ≠ 1)
    (hε : ε = 1 ∨ ε = -1) (h : Commute S A) : toIsometryEquiv S = 1 := by
  obtain ⟨P, hP⟩ := exists_mulVec_first_eq hv
  obtain ⟨a00, a10, a11⟩ := conj_entries_of_mulVec hP hA
  obtain ⟨s00, s10, s11⟩ := conj_entries_of_mulVec hP hS
  set A' := P⁻¹ * A * P
  set S' := P⁻¹ * S * P
  have hc : S' * A' = A' * S' := by
    simp only [A', S', mul_assoc, mul_inv_cancel_left]
    rw [← mul_assoc S, h.eq, mul_assoc]
  have h01 := congrArg (fun C : SL(2, ℂ) => C.1 0 1) hc
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, a00,
    s00] at h01
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> simp
  have s11' : S'.1 1 1 = ε := by linear_combination ε * s11 - S'.1 1 1 * hεε
  have hzero : S'.1 0 1 * (A'.1 1 1 - a) = 0 := by linear_combination h01 + A'.1 0 1 * s11'
  have hne : A'.1 1 1 - a ≠ 0 := fun e => ha (by linear_combination a11 - a * e)
  have s01 := (mul_eq_zero.1 hzero).resolve_right hne
  have hS' : S' = 1 ∨ S' = -1 := by
    rcases hε with rfl | rfl
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [s00, s01, s10, s11']
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp [s00, s01, s10, s11']
  have hSS : S = P * S' * P⁻¹ := by simp [S', mul_assoc]
  rcases hS' with e | e <;> rw [hSS, e] <;> simp [toIsometryEquiv_neg]

namespace CharacterVariety

variable {G : Type*} [Group G]

/-- Representations conjugate in the isometry group have one character when their traces agree,
and are not zero, at an element which generates the abelianisation. -/
theorem character_eq_of_toIsometryEquiv_eq_conj {μ : G}
    (hab : Subgroup.zpowers (Abelianization.of μ) = ⊤) {ρ σ : G →* SL(2, ℂ)} {h : SL(2, ℂ)}
    (hσ : ∀ g, toIsometryEquiv (σ g) = toIsometryEquiv (h * ρ g * h⁻¹))
    (hμ : (σ μ).1.trace = (ρ μ).1.trace) (hne : (ρ μ).1.trace ≠ 0) :
    character σ = character ρ := by
  set X : G →* SL(2, ℂ) := (MulAut.conj h).toMonoidHom.comp ρ
  have hX : ∀ g, σ g = X g ∨ σ g = -X g := fun g => eq_or_eq_neg_of_toIsometryEquiv_eq (hσ g)
  have htr : ∀ g, (X g).1.trace = (ρ g).1.trace := fun g => by
    change (h * ρ g * h⁻¹).1.trace = _
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]
  let H : Subgroup G := σ.eqLocus X
  have hμH : μ ∈ H := (hX μ).resolve_right fun e => hne (by
    rw [e, Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, htr] at hμ
    linear_combination -(1 / 2 : ℂ) * hμ)
  have hcomm : commutator G ≤ H := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    change σ (x * y * x⁻¹ * y⁻¹) = X (x * y * x⁻¹ * y⁻¹)
    simp only [map_mul, map_inv]
    rcases hX x with hx | hx <;> rcases hX y with hy | hy <;> rw [hx, hy] <;> simp
  funext g
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hab ▸ Subgroup.mem_top (Abelianization.of g))
  have hgH : g ∈ H := by
    have hker : (μ ^ n)⁻¹ * g ∈ commutator G := by
      rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hn,
        inv_mul_cancel]
    simpa using mul_mem (zpow_mem hμH n) (hcomm hker)
  change (σ g).1.trace = (ρ g).1.trace
  rw [show σ g = X g from hgH, htr]

end CharacterVariety

namespace IsCuspData

variable {G : Type*} [Group G] {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {Φ : G ≃* Γ} {μ l : G} {h : ℝ} {τ : ℂ}

/-- Along a normalised family of representations near the holonomy of a complete structure with
one cusp, there are members tending to it, not equal to it, whose character is that of every
representation with the same eigenvalues of the peripheral pair and the same volume. -/
theorem frequently_character_eq_of_chainVolume_eq
    (hD : IsCuspData Γ (fun _ : Unit => (1 : SL(2, ℂ))) (fun _ => h) (fun _ => Φ μ) (fun _ => Φ l)
      (fun _ => τ))
    {c : (Fin 4 → G) →₀ ℤ} {N : ℕ} (hc : IsPeripheralChain μ l c N) (hN : 0 < N)
    (hml : Commute μ l) (hab : Subgroup.zpowers (Abelianization.of μ) = ⊤) {U : Set ℂ}
    (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) {ρ : ℂ → G →* SL(2, ℂ)} {L : ℂ → ℂ}
    (han : ∀ g i j, AnalyticOnNhd ℂ (fun u => (ρ u g).1 i j) U) (hL : AnalyticOnNhd ℂ L U)
    (hμ : ∀ u ∈ U, (ρ u μ).1 = !![exp (u / 2), 1; 0, exp (-(u / 2))])
    (hl : ∀ u ∈ U, (ρ u l).1 *ᵥ ![1, 0] = L u • ![1, 0])
    (hρ0 : ∀ g, (Φ g).1 = toIsometryEquiv (ρ 0 g))
    (hsep : ∀ g, vecDet ![1, 0] ((ρ 0 g).1 *ᵥ ![1, 0]) = 0 → g ∈ Subgroup.closure {μ, l}) :
    ∃ᶠ u in 𝓝[≠] (0 : ℂ), u ∈ U ∧ ∀ σ : G →* SL(2, ℂ), ∀ v : Fin 2 → ℂ, v ≠ 0 →
      (σ μ).1 *ᵥ v = exp (u / 2) • v → (σ l).1 *ᵥ v = L u • v →
      chainVolume c σ v = chainVolume c (ρ u) ![1, 0] → character σ = character (ρ u) := by
  have hshape : ((ρ 0 l).1 0 1 / L 0).im ≠ 0 := by
    have hl0 : toIsometryEquiv (ρ 0 l) = toIsometryEquiv (translationMatrix τ) :=
      IsometryEquiv.ext fun p => by
        have := hD.longitude_smul () p
        rw [one_smul, one_smul] at this
        rw [← hρ0, toIsometryEquiv_apply, ← this]
        rfl
    have h00 : (ρ 0 l).1 0 0 = L 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hl 0 h0) 0
    rw [← h00]
    rcases eq_or_eq_neg_of_toIsometryEquiv_eq hl0 with e | e
    · rw [e]
      simpa [translationMatrix] using hD.tau_im_ne_zero ()
    · rw [e, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Matrix.neg_apply, neg_div_neg_eq]
      simpa [translationMatrix] using hD.tau_im_ne_zero ()
  have hev : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∈ U ∧ chainVolume c (ρ u) ![1, 0] ≠ 0 ∧
      exp (u / 2) * exp (u / 2) ≠ 1 ∧ exp (u / 2) + (exp (u / 2))⁻¹ ≠ 0 := by
    have hsum : ContinuousAt (fun u : ℂ => exp (u / 2) + (exp (u / 2))⁻¹) 0 := by
      fun_prop (disch := simp)
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds h0),
      eventually_chainVolume_ne_zero hc hN hU h0 han hL hμ hl hml hsep hshape,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos),
      nhdsWithin_le_nhds (hsum.eventually_ne (show (exp (0 / 2) + (exp (0 / 2))⁻¹ : ℂ) ≠ 0 by
        simp)),
      self_mem_nhdsWithin] with u hu hvol hball hadd hne
    refine ⟨hu, hvol, fun e => ?_, hadd⟩
    rw [← Complex.exp_add, add_halves] at e
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 e
    have hn1 : |(n : ℝ)| * (2 * Real.pi) < 1 := by
      have := mem_ball_zero_iff.1 hball
      simpa [hn, abs_of_pos Real.pi_pos] using this
    have hn0 : n = 0 := by
      by_contra hn0
      have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      nlinarith [Real.pi_gt_three]
    exact hne (by simpa [hn0] using hn)
  have hcont : ∀ g i j, ContinuousAt (fun u => (ρ u g).1 i j) 0 := fun g i j =>
    (han g i j 0 h0).continuousAt
  refine ((hD.frequently_exists_fillingHolonomy hcont hρ0
    (eventually_of_mem (hU.mem_nhds h0) hμ) (eventually_of_mem (hU.mem_nhds h0) hl)).and_eventually
      hev).mono fun u hu => ?_
  obtain ⟨⟨p, q, -, hpq, hΔ, hcpt, hker, k, -, hmap, -⟩, huU, hvol, hsq, htr0⟩ := hu
  refine ⟨huU, fun σ v hv hσμ hσl he => ?_⟩
  set π := toIsometryEquiv.comp (ρ u)
  have hne : L u ≠ 0 := by
    refine fun e0 => hv ?_
    rw [← Matrix.one_mulVec v, ← Matrix.SpecialLinearGroup.coe_one (n := Fin 2) (R := ℂ),
      ← inv_mul_cancel (σ l), Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hσl, e0,
      zero_smul, Matrix.mulVec_zero]
  have hslope : toIsometryEquiv (σ (μ ^ p * l ^ q)) = 1 := by
    refine toIsometryEquiv_eq_one_of_commute (A := σ μ) hv hσμ ?_ hsq hpq
      ((((Commute.refl μ).zpow_left p).mul_left (hml.symm.zpow_left q)).map σ)
    rw [map_mul, map_zpow, map_zpow, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
      mulVec_zpow hne hσl, Matrix.mulVec_smul, mulVec_zpow (Complex.exp_ne_zero _) hσμ, smul_smul,
      mul_comm]
  have hkill : ∀ g, π.rangeRestrict g = 1 → toIsometryEquiv (σ g) = 1 := fun g hg => by
    have hg' : g ∈ π.ker := congrArg Subtype.val hg
    rw [hker] at hg'
    exact Subgroup.normalClosure_le_normal (N := (toIsometryEquiv.comp σ).ker)
      (Set.singleton_subset_iff.2 hslope) hg'
  have hmem : ∀ g ∈ ({μ, l} : Set G), π g ∈ Subgroup.zpowers k := fun g hg =>
    hmap ▸ Subgroup.mem_map_of_mem π (Subgroup.subset_closure hg)
  have hk : k ∈ π.range := by
    obtain ⟨g, -, hg⟩ := hmap.symm ▸ Subgroup.mem_zpowers k
    exact ⟨g, hg⟩
  have hmem' : ∀ g ∈ ({μ, l} : Set G),
      π.rangeRestrict g ∈ Subgroup.zpowers (⟨k, hk⟩ : π.range) := fun g hg => by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hmem g hg)
    exact ⟨n, Subtype.ext (by simpa using hn)⟩
  have := hcpt
  obtain ⟨C, hC⟩ := hc.exists_conj_of_chainVolume_eq hΔ (ρ₁ := ρ u) (ρ₂ := σ)
    π.rangeRestrict_surjective (fun g => rfl) hkill
    ⟨_, hmem' μ (mem_insert _ _), hmem' l (mem_insert_of_mem _ (mem_singleton _))⟩
    (v₁ := ![1, 0]) (v₂ := v) (by simp) hv
    ⟨exp (u / 2), by rw [hμ u huU]; ext i; fin_cases i <;> simp⟩ ⟨L u, hl u huU⟩
    ⟨_, hσμ⟩ ⟨_, hσl⟩ hvol he
  have htrρ : (ρ u μ).1.trace = exp (u / 2) + (exp (u / 2))⁻¹ := by
    rw [hμ u huU, Matrix.trace_fin_two]
    simp [Complex.exp_neg]
  exact character_eq_of_toIsometryEquiv_eq_conj hab hC
    ((trace_eq_of_mulVec hv hσμ).trans htrρ.symm) (htrρ ▸ htr0)

end IsCuspData

end Canon

end
