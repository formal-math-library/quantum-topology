import Canon.Other.Proofs.Lemmas.Analysis.SmoothFlow
import Canon.Other.Proofs.Lemmas.CharacterVariety.SUTwo.Slice
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AmbientIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Transverse.Fields
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A family of ambient isotopies with velocities spanning the kernel of the relator

For a threshold `ε` the kernel fields, cut off where the irreducibility is below `ε`, generate
flows on the tuples. They keep the relator, commute with conjugation and fix the tuples below the
threshold, so they are ambient isotopies; their velocities at parameter zero are the fields.

## Main results

* `Canon.CassonHeegaard.Transverse.exists_isotopyFamily`
-/

noncomputable section

open Matrix Set Filter Topology Function
open scoped ContDiff

namespace Canon.CassonHeegaard.Transverse

open CharacterVariety (ofCoords toCoords ofCoords_add ofCoords_smul isSUTwoMatrix_ofCoords
  self_mul_star_suTwo star_mul_self_suTwo)
open TwistIsotopy (contDiff_mul_apply contDiff_star_apply)

variable {g : ℕ}

/-- Tangent entries with given left-translated coordinates. -/
def tangentEntries {κ : Type*} (e : κ → Fin 2 → Fin 2 → ℂ) (c : κ × Fin 3 → ℝ) :
    κ → Fin 2 → Fin 2 → ℂ :=
  fun j r s => (of (e j) * ofCoords fun l => c (j, l)) r s

theorem tangentEntries_smul {κ : Type*} (e : κ → Fin 2 → Fin 2 → ℂ) (a : ℝ)
    (c : κ × Fin 3 → ℝ) :
    tangentEntries e (a • c) = a • tangentEntries e c := by
  funext j r s
  change (of (e j) * ofCoords (a • fun l => c (j, l))) r s = a • _
  rw [ofCoords_smul, Matrix.mul_smul]
  rfl

theorem tangentEntries_zero {κ : Type*} (e : κ → Fin 2 → Fin 2 → ℂ) :
    tangentEntries e 0 = 0 := by
  simpa using tangentEntries_smul e 0 0

theorem contDiff_ofCoords_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : V → Fin 3 → ℝ} (hc : ∀ l, ContDiff ℝ ∞ fun z => c z l) (r s : Fin 2) :
    ContDiff ℝ ∞ fun z => ofCoords (c z) r s := by
  have h : ∀ l, ContDiff ℝ ∞ fun z => ((c z l : ℝ) : ℂ) := fun l =>
    Complex.ofRealCLM.contDiff.comp (hc l)
  fin_cases r <;> fin_cases s <;> simp [ofCoords] <;> fun_prop

/-- The field of parameter `p` at the entries `e`, cut off below irreducibility `ε` and outside
bounded sets. -/
def cutField (ε : ℝ) (β : Entries g → ℝ) (ρ : (FieldIndex g → ℝ) → ℝ)
    (z : Entries g × (FieldIndex g → ℝ)) : Entries g × (FieldIndex g → ℝ) :=
  ((β z.1 * ρ z.2 * Real.smoothTransition (irreducibility z.1 / ε - 1)) •
    tangentEntries z.1 (kernelField z.2 z.1), 0)

theorem contDiff_cutField (ε : ℝ) {β : Entries g → ℝ} {ρ : (FieldIndex g → ℝ) → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hρ : ContDiff ℝ ∞ ρ) : ContDiff ℝ ∞ (cutField ε β ρ) := by
  refine ((((hβ.comp contDiff_fst).mul (hρ.comp contDiff_snd)).mul
    (Real.smoothTransition.contDiff.comp (((contDiff_irreducibility.comp contDiff_fst).div_const
      ε).sub contDiff_const))).smul ?_).prodMk contDiff_const
  refine contDiff_pi.2 fun j => contDiff_pi.2 fun r => contDiff_pi.2 fun s => ?_
  simp only [tangentEntries]
  refine contDiff_mul_apply (A := fun z : Entries g × (FieldIndex g → ℝ) => of (z.1 j))
      (B := fun z => ofCoords fun l => kernelField z.2 z.1 (j, l)) (fun r s => ?_)
      (fun r s => contDiff_ofCoords_apply (fun l => ?_) r s) r s
  · exact contDiff_pi.1 (contDiff_pi.1
      ((contDiff_apply ℝ (Fin 2 → Fin 2 → ℂ) j).comp contDiff_fst) r) s
  · have h := (contDiff_kernelField (g := g) (j, l)).comp
      (f := fun z : Entries g × (FieldIndex g → ℝ) => (z.2, z.1))
      (contDiff_snd.prodMk contDiff_fst)
    exact h

theorem continuous_entries : Continuous (entries (ι := Fin g × Fin 2)) :=
  continuous_pi fun j => continuous_pi fun r => continuous_pi fun s =>
    (continuous_subtype_val.comp
      (continuous_apply j : Continuous fun x : SUTwoTuple (Fin g × Fin 2) => x j)).matrix_elem r s

/-- A curve of matrices moved on the right by elements of `su(2)` stays in `SU(2)`. -/
theorem mem_specialUnitaryGroup_of_hasDerivAt {M : ℝ → Fin 2 → Fin 2 → ℂ} {c : ℝ → Fin 3 → ℝ}
    (hM : ∀ t, HasDerivAt M (fun r s => (of (M t) * ofCoords (c t)) r s) t)
    (h0 : of (M 0) ∈ specialUnitaryGroup (Fin 2) ℂ) (t : ℝ) :
    of (M t) ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have hent : ∀ t r s, HasDerivAt (fun u => M u r s) ((of (M t) * ofCoords (c t)) r s) t :=
    fun t r s => hasDerivAt_pi.1 (hasDerivAt_pi.1 (hM t) r) s
  have hstar : ∀ r s, (of (M t) * star (of (M t))) r s =
      (of (M 0) * star (of (M 0))) r s := fun r s => by
    refine is_const_of_deriv_eq_zero (f := fun u => (of (M u) * star (of (M u))) r s) ?_ ?_ t 0
    all_goals
      have hd : ∀ u, HasDerivAt (fun v => (of (M v) * star (of (M v))) r s) 0 u := fun u => by
        have h : HasDerivAt (fun v => ∑ l, M v r l * star (M v s l))
            (∑ l, ((of (M u) * ofCoords (c u)) r l * star (M u s l) +
              M u r l * star ((of (M u) * ofCoords (c u)) s l))) u :=
          HasDerivAt.fun_sum fun l _ => (hent u r l).mul (hent u s l).star
        convert h using 1
        · funext v
          simp [Matrix.mul_apply, star_apply]
        · simp [Matrix.mul_apply, Fin.sum_univ_two, ofCoords]
          apply Complex.ext <;> simp <;> ring
    · exact fun u => (hd u).differentiableAt
    · exact fun u => (hd u).deriv
  have hdet : (of (M t)).det = (of (M 0)).det := by
    refine is_const_of_deriv_eq_zero (f := fun u => (of (M u)).det) ?_ ?_ t 0
    all_goals
      have hd : ∀ u, HasDerivAt (fun v => (of (M v)).det) 0 u := fun u => by
        have h := ((hent u 0 0).mul (hent u 1 1)).sub ((hent u 0 1).mul (hent u 1 0))
        refine (h.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)).congr_deriv ?_
        · simp [Matrix.det_fin_two]
        · simp [Matrix.mul_apply, Fin.sum_univ_two, ofCoords]
          apply Complex.ext <;> simp <;> ring
    · exact fun u => (hd u).differentiableAt
    · exact fun u => (hd u).deriv
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff] at h0 ⊢
  exact ⟨(Matrix.ext hstar).trans h0.1, hdet.trans h0.2⟩

/-- A family of ambient isotopies that fix the tuples of irreducibility at most `ε`, whose
velocities at parameter zero span the kernel of the relator where the irreducibility is at least
`2 ε`. -/
theorem exists_isotopyFamily {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : (FieldIndex g → ℝ) → ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2))
      (F : (FieldIndex g → ℝ) × Entries g → Entries g),
      ContDiff ℝ ∞ F ∧ (∀ p x, F (p, entries x) = entries (Φ p 1 x)) ∧
      (∀ p, IsAmbientIsotopy (Φ p)) ∧
      (∀ p t x, irreducibility (entries x) ≤ ε → Φ p t x = x) ∧
      (∀ x, Φ 0 1 x = x) ∧
      (∀ p, ‖p‖ ≤ 1 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, Φ p s x = Φ (s • p) 1 x) ∧
      ∀ x, 2 * ε ≤ irreducibility (entries x) → ∀ v, relatorDifferential x *ᵥ v = 0 →
        ∃ p, fderiv ℝ F (0, entries x) (p, 0) = tangentEntries (entries x) v := by
  classical
  let β : ContDiffBump (0 : Entries g) := ⟨2, 3, by norm_num, by norm_num⟩
  let ρ : ContDiffBump (0 : FieldIndex g → ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  set V := cutField ε β ρ with hV
  have hVs : ContDiff ℝ ∞ V := contDiff_cutField ε β.contDiff ρ.contDiff
  have hsupp : HasCompactSupport V := HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : Entries g) 3).prod (isCompact_closedBall 0 2)) fun z hz => by
      refine ⟨?_, ?_⟩ <;> rw [Metric.mem_closedBall] <;> by_contra h <;> refine hz ?_
      · simp [hV, cutField, β.zero_of_le_dist (le_of_not_ge h)]
      · simp [hV, cutField, ρ.zero_of_le_dist (le_of_not_ge h)]
  obtain ⟨K, hK⟩ := hVs.lipschitzWith_of_hasCompactSupport hsupp (by simp)
  obtain ⟨L, hL⟩ := hsupp.exists_bound_of_continuous hVs.continuous
  obtain ⟨Γ, hΓs, hΓ0, hΓadd, hΓd⟩ := exists_smoothFlow hK (L := L.toNNReal)
    (fun z => (hL z).trans (Real.le_coe_toNNReal L)) hVs
  have hsnd : ∀ z t, (Γ t z).2 = z.2 := fun z t => by
    have hd : ∀ u, HasDerivAt (fun v => (Γ v z).2) 0 u := fun u =>
      (hasFDerivAt_snd.comp_hasDerivAt u (hΓd z u) :)
    rw [is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t 0,
      hΓ0]
  let coef : Entries g → (FieldIndex g → ℝ) → (Fin g × Fin 2) × Fin 3 → ℝ := fun e p =>
    (β e * ρ p * Real.smoothTransition (irreducibility e / ε - 1)) • kernelField p e
  have hVeq : ∀ e p, V (e, p) = (tangentEntries e (coef e p), 0) := fun e p => by
    simp [hV, cutField, coef, tangentEntries_smul]
  have hfst : ∀ z t, HasDerivAt (fun v => (Γ v z).1)
      (tangentEntries (Γ t z).1 (coef (Γ t z).1 z.2)) t := fun z t => by
    have h := (hasFDerivAt_fst.comp_hasDerivAt t (hΓd z t) :)
    rwa [show V (Γ t z) = V ((Γ t z).1, z.2) by rw [← hsnd z t], hVeq] at h
  have hmem : ∀ (p : FieldIndex g → ℝ) (x : SUTwoTuple (Fin g × Fin 2)) t j,
      of ((Γ t (entries x, p)).1 j) ∈ specialUnitaryGroup (Fin 2) ℂ := fun p x t j =>
    mem_specialUnitaryGroup_of_hasDerivAt (M := fun v => (Γ v (entries x, p)).1 j)
      (c := fun v l => coef (Γ v (entries x, p)).1 p (j, l))
      (fun v => hasDerivAt_pi.1 (hfst _ v) j) (by rw [hΓ0]; exact (x j).2) t
  let Φ : (FieldIndex g → ℝ) → ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2) :=
    fun p t x j => ⟨of ((Γ t (entries x, p)).1 j), hmem p x t j⟩
  have hΦe : ∀ p t x, entries (Φ p t x) = (Γ t (entries x, p)).1 := fun p t x => rfl
  have hinj : Injective (entries (ι := Fin g × Fin 2)) := fun x y h => funext fun j =>
    Subtype.ext (Matrix.ext fun r s => congrFun (congrFun (congrFun h j) r) s)
  have hΓp : ∀ p t x, Γ t (entries x, p) = (entries (Φ p t x), p) := fun p t x =>
    Prod.ext rfl (hsnd _ _)
  have hgroup : ∀ p s t x, Φ p (s + t) x = Φ p s (Φ p t x) := fun p s t x => hinj <| by
    rw [hΦe, hΓadd, hΓp]
    exact (hΦe _ _ _).symm
  have hzero : ∀ p x, Φ p 0 x = x := fun p x => hinj <| by rw [hΦe, hΓ0]
  have hfix : ∀ p t x, irreducibility (entries x) ≤ ε → Φ p t x = x := fun p t x hx => hinj <| by
    have h := integralCurve_unique hK (hΓd (entries x, p)) (δ := fun _ => (entries x, p))
      (fun u => by
        have e : V (entries x, p) = 0 := by
          rw [hVeq]
          simp only [coef, Real.smoothTransition.zero_of_nonpos
            (show irreducibility (entries x) / ε - 1 ≤ 0 by rw [sub_nonpos, div_le_one hε]; exact hx),
            mul_zero, zero_smul, tangentEntries_zero]
          rfl
        rw [e]
        exact hasDerivAt_const _ _) (t₀ := 0) (hΓ0 _)
    rw [hΦe, congrFun h t]
  have htan : ∀ p x t, ∀ j, HasTangent (fun u => Φ p (t + u) x j)
      ((Φ p t x j : Matrix (Fin 2) (Fin 2) ℂ) *
        ofCoords fun l => coef (entries (Φ p t x)) p (j, l)) := fun p x t j r s => by
    have := hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hfst (entries x, p) t) j) r) s
    exact HasDerivAt.comp_const_add t 0 (by rwa [add_zero] : HasDerivAt
      (fun v => (Γ v (entries x, p)).1 j r s)
      (tangentEntries (Γ t (entries x, p)).1 (coef (Γ t (entries x, p)).1 p) j r s) (t + 0))
  have hrel : ∀ p t x, relatorValue (Φ p t x) = relatorValue x := fun p t x => by
    have hd : ∀ t r s, HasDerivAt (fun v => (relatorValue (Φ p v x) : Matrix (Fin 2) (Fin 2) ℂ) r s) 0 t :=
      fun t r s => by
        have hc : HasTangents fun u => Φ p (t + u) x := fun j => ⟨_, htan p x t j⟩
        obtain ⟨E, hE⟩ := hasTangents_wordMap
          (fun _ : Unit => SurfaceWord.orientableWord g) hc ()
        have hv : velocity (fun u => Φ p (t + u) x) = coef (entries (Φ p t x)) p :=
          funext fun ⟨j, l⟩ => by
            rw [velocity_eq (htan p x t), add_zero, ← mul_assoc, star_mul_self_suTwo, one_mul,
              CharacterVariety.toCoords_ofCoords]
        have h := velocity_wordMap (fun _ : Unit => SurfaceWord.orientableWord g)
          (u := Φ p t x) (c := fun u => Φ p (t + u) x) (by rw [add_zero]) hc
        have hz : E = 0 := by
          have h0 : toCoords (star ((relatorValue (Φ p (t + 0) x)) : Matrix (Fin 2) (Fin 2) ℂ) * E) = 0 :=
            funext fun k => by
              rw [← velocity_eq (c := fun u => fun _ : Unit => relatorValue (Φ p (t + u) x))
                (fun _ => hE) () k]
              refine (congrFun h ((), k)).trans ?_
              rw [hv, show differentialMatrix (wordMap fun _ : Unit => SurfaceWord.orientableWord g)
                (Φ p t x) = Matrix.of fun r c => relatorMatrix (entries (Φ p t x)) r.2 c by
                  rw [relatorMatrix_entries]; rfl]
              show (relatorMatrix (entries (Φ p t x)) *ᵥ coef (entries (Φ p t x)) p) k = 0
              simp only [coef, Matrix.mulVec_smul, relatorMatrix_mulVec_kernelField, smul_zero,
                Pi.zero_apply]
          have h1 := HasTangent.ofCoords_toCoords hE
          change ofCoords (toCoords (star ((relatorValue (Φ p (t + 0) x)) :
            Matrix (Fin 2) (Fin 2) ℂ) * E)) = _ at h1
          rw [h0, CharacterVariety.ofCoords_zero] at h1
          change 0 = star ((relatorValue (Φ p (t + 0) x)) : Matrix (Fin 2) (Fin 2) ℂ) * E at h1
          calc E = ((relatorValue (Φ p (t + 0) x)) : Matrix (Fin 2) (Fin 2) ℂ) *
              (star ((relatorValue (Φ p (t + 0) x)) : Matrix (Fin 2) (Fin 2) ℂ) * E) := by
                rw [← mul_assoc, self_mul_star_suTwo, one_mul]
            _ = 0 := by rw [← h1, mul_zero]
        have h2 := hE r s
        rw [hz] at h2
        have h3 : HasDerivAt (fun u => (relatorValue (Φ p (t + (u - t)) x) : Matrix (Fin 2) (Fin 2) ℂ) r s) 0 t :=
          HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact h2)
        simpa using h3
    refine Subtype.ext (Matrix.ext fun r s => ?_)
    rw [is_const_of_deriv_eq_zero (fun u => (hd u r s).differentiableAt)
      (fun u => (hd u r s).deriv) t 0, hzero]
  have hconj : ∀ p t x k, Φ p t (conjugate k x) = conjugate k (Φ p t x) := fun p t x k => hinj <| by
    have h := integralCurve_unique hK (hΓd (entries (conjugate k x), p))
      (δ := fun u => (entries (conjugate k (Φ p u x)), p)) (fun u => ?_) (t₀ := 0)
      (by rw [hΓ0, hzero])
    · rw [hΦe, congrFun h t]
    rw [hVeq]
    refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun j => hasDerivAt_pi.2 fun r =>
      hasDerivAt_pi.2 fun s => ?_) (hasDerivAt_const _ _)
    have hm : ∀ a b, HasDerivAt (fun v => (Φ p v x j : Matrix (Fin 2) (Fin 2) ℂ) a b)
        (((Φ p u x j : Matrix (Fin 2) (Fin 2) ℂ) *
          ofCoords fun l => coef (entries (Φ p u x)) p (j, l)) a b) u := fun a b =>
      hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hfst (entries x, p) u) j) a) b
    have h1 : HasDerivAt (fun v => ∑ b, (∑ a, (k : Matrix (Fin 2) (Fin 2) ℂ) r a *
          (Φ p v x j : Matrix (Fin 2) (Fin 2) ℂ) a b) * star (k : Matrix (Fin 2) (Fin 2) ℂ) b s)
        (∑ b, (∑ a, (k : Matrix (Fin 2) (Fin 2) ℂ) r a * (((Φ p u x j : Matrix (Fin 2) (Fin 2) ℂ) *
          ofCoords fun l => coef (entries (Φ p u x)) p (j, l)) a b)) *
            star (k : Matrix (Fin 2) (Fin 2) ℂ) b s) u :=
      HasDerivAt.fun_sum fun b _ =>
        (HasDerivAt.fun_sum fun a _ => (hm a b).const_mul _).mul_const _
    have hb : ∀ y : SUTwoTuple (Fin g × Fin 2), β (entries y) = 1 := fun y =>
      β.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff]; exact (norm_entries_le_one y).trans one_le_two)
    have hc : (fun l => coef (entries (conjugate k (Φ p u x))) p (j, l)) =
        adCoords k fun l => coef (entries (Φ p u x)) p (j, l) := funext fun l => by
      simp only [coef, hb, irreducibility_conjugate, kernelField_conjugate, Pi.smul_apply,
        adBlock_mulVec]
      rw [← Pi.smul_apply, ← LinearMap.map_smul_of_tower]
      rfl
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)).congr_deriv ?_
    · simp [entries, conjugate, Matrix.mul_apply, star_apply, coe_inv]
    · simp only [tangentEntries, hc, ofCoords_adCoords]
      change _ = ((((k * Φ p u x j * k⁻¹ : SUTwoGroup) : Matrix (Fin 2) (Fin 2) ℂ) * _ :
        Matrix (Fin 2) (Fin 2) ℂ)) r s
      simp only [coe_mul, coe_inv, mul_assoc]
      rw [← mul_assoc (star (k : Matrix (Fin 2) (Fin 2) ℂ)) (k : Matrix (Fin 2) (Fin 2) ℂ),
        star_mul_self_suTwo, one_mul]
      simp only [← mul_assoc]
      simp [Matrix.mul_apply]
      ring
  have hscale : ∀ (p : FieldIndex g → ℝ) (a : ℝ), ‖p‖ ≤ 1 → ‖a • p‖ ≤ 1 → ∀ t x,
      Φ (a • p) t x = Φ p (a * t) x := fun p a hp hap t x => hinj <| by
    have h := integralCurve_unique hK (hΓd (entries x, a • p))
      (δ := fun u => (entries (Φ p (a * u) x), a • p)) (fun u => ?_) (t₀ := 0)
      (by rw [hΓ0, mul_zero, hzero])
    · rw [hΦe, congrFun h t]
    rw [hVeq]
    have h1 : HasDerivAt (fun v => (Γ (a * v) (entries x, p)).1)
        (a • tangentEntries (entries (Φ p (a * u) x)) (coef (entries (Φ p (a * u) x)) p)) u :=
      (hfst (entries x, p) (a * u)).scomp u (by simpa using (hasDerivAt_id u).const_mul a)
    have hc : coef (entries (Φ p (a * u) x)) (a • p) =
        a • coef (entries (Φ p (a * u) x)) p := by
      simp only [coef, kernelField_smul, ρ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hp),
        ρ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hap), mul_one, smul_comm a]
    rw [hc, tangentEntries_smul]
    exact h1.prodMk (hasDerivAt_const _ _)
  refine ⟨Φ, fun z => (Γ 1 (z.2, z.1)).1, ?_, fun p x => rfl, fun p => ?_, hfix, fun x => ?_,
    fun p hp s hs x => ?_, fun x hx v hv => ?_⟩
  · exact contDiff_fst.comp (hΓs.comp (contDiff_const.prodMk (contDiff_snd.prodMk contDiff_fst)))
  · refine ⟨⟨fun t e => (Γ t (e, p)).1, fun t e => (Γ (-t) (e, p)).1,
      contDiff_fst.comp (hΓs.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))),
      contDiff_fst.comp (hΓs.comp (contDiff_fst.neg.prodMk (contDiff_snd.prodMk contDiff_const))),
      fun t x => ⟨rfl, by
        show entries (Φ p (-t) (Φ p t x)) = _
        rw [← hgroup, neg_add_cancel, hzero]⟩⟩,
      fun t => Function.bijective_iff_has_inverse.2 ⟨Φ p (-t),
        fun x => by rw [← hgroup, neg_add_cancel, hzero],
        fun x => by rw [← hgroup, add_neg_cancel, hzero]⟩,
      hzero p, hrel p, fun t x k => hconj p t x k, ?_⟩
    have := CharacterVariety.compactSpace_suTwo
    refine ⟨{x | ε ≤ irreducibility (entries x)}, ?_,
      fun x hx => (irreducibility_pos_iff x).1 (hε.trans_le hx), fun t x hx => hfix p t x ?_⟩
    · exact (isClosed_le continuous_const
        ((contDiff_irreducibility (g := g)).continuous.comp continuous_entries)).isCompact
    · exact le_of_not_ge hx
  · rw [← zero_smul ℝ (0 : FieldIndex g → ℝ),
      hscale 0 0 (by simp) (by simp), zero_mul, hzero]
  · rw [hscale p s hp (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_one₀ hs.2 (norm_nonneg _) hp), mul_one]
  · obtain ⟨p, hp⟩ := exists_kernelField_eq ((irreducibility_pos_iff x).1 (by linarith)) hv
    obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ‖c • p‖ ≤ 1 :=
      ⟨(‖p‖ + 1)⁻¹, by positivity, by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_one₀
          (by positivity)]
        linarith⟩
    refine ⟨p, ?_⟩
    set F := fun z : (FieldIndex g → ℝ) × Entries g => (Γ 1 (z.2, z.1)).1
    have hF : ContDiff ℝ ∞ F :=
      contDiff_fst.comp (hΓs.comp (contDiff_const.prodMk (contDiff_snd.prodMk contDiff_fst)))
    have hline : HasDerivAt (fun s : ℝ => ((s • p, entries x) : (FieldIndex g → ℝ) × Entries g))
        (p, 0) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const p).prodMk (hasDerivAt_const _ _)).congr_deriv (by simp)
    have h1 : HasDerivAt (fun s : ℝ => F (s • p, entries x))
        (fderiv ℝ F (0, entries x) (p, 0)) 0 :=
      ((hF.differentiable (by simp)) (0, entries x)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
        (by simp)
    have h2 : HasDerivAt (fun s : ℝ => (Γ (c⁻¹ * s) (entries x, c • p)).1)
        (tangentEntries (entries x) v) 0 := by
      have h := (hfst (entries x, c • p) (c⁻¹ * 0)).scomp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_mul c⁻¹)
      rw [mul_zero, hΓ0] at h
      refine h.congr_deriv ?_
      simp only [coef, β.one_of_mem_closedBall (mem_closedBall_zero_iff.2
          ((norm_entries_le_one x).trans one_le_two)),
        ρ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hc),
        Real.smoothTransition.one_of_one_le (show 1 ≤ irreducibility (entries x) / ε - 1 by
          rw [le_sub_iff_add_le, le_div_iff₀ hε]; linarith), mul_one, one_smul, kernelField_smul,
        hp, tangentEntries_smul, smul_smul]
      rw [one_mul, inv_mul_cancel₀ hc0.ne', one_smul]
    refine h1.unique (h2.congr_of_eventuallyEq ?_)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc0] with s hs
    have hs' : |s| < c := by simpa using hs
    have e : s • p = (c⁻¹ * s) • c • p := by
      rw [smul_smul]; congr 1; field_simp
    have hn : ‖(c⁻¹ * s) • c • p‖ ≤ 1 := by
      rw [norm_smul, norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc0]
      exact mul_le_one₀ (by rw [inv_mul_le_one₀ hc0]; exact hs'.le) (norm_nonneg _) hc
    show (Γ 1 (entries x, s • p)).1 = _
    rw [e, ← hΦe, hscale _ _ hc hn, mul_one]
    exact hΦe _ _ _

end Canon.CassonHeegaard.Transverse

end
