/-
The conditional expectation onto the relative commutant of the second level.
-/
import Canon.Lemmas.SharedLemmas.Switch.JonesTower.Straight
import Canon.Lemmas.Subfactor.TowerWords
import Canon.Subfactor.TraceExpectation

/-!
# The conditional expectation onto the relative commutant of level `1`

Under the identification of the relative commutants of level `0` with the levels of the planar
algebra, the trace-preserving conditional expectation of the relative commutant of level `0` in
level `i + 1` onto the relative commutant of level `1` exists and is given by closing the first
string around the left behind a new first string and dividing by `δ`.
-/

open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace SharedLemmas

open PlanarAlgebraB PlanarAlgebraB.GJS

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl}
  [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {vec : V L →ₗ[ℂ] K} {π : List (Slice L) → K →L[ℂ] K}

/-- The vector trace of the image of an element of the algebra of all boxes is its trace. -/
theorem vecTr_rep (R : IsRep Φ vec π) (h : Std Φ δ) (a : (R.data h).alg) :
    (R.data h).vecTr ((R.data h).rep a) = (R.data h).tr a :=
  (R.data h).inner_Ω_rep a

/-- The levels of the tower increase. -/
theorem tow_mono (R : IsRep Φ vec π) (h : Std Φ δ) (k : ℕ) : tow R h k ≤ tow R h (k + 1) :=
  fun _ hx => TracialData.subAlg_mono (R.lev_mono h k) hx

/-- The vector trace of the product of the images of two combinations of tangles on `k`
strings is the trace of their product. -/
theorem vecTr_rep_mul_rep (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {c b : V L}
    (hc : c ∈ Hom k k) (hb : b ∈ Hom k k) :
    (R.data h).vecTr ((R.data h).rep (R.elt h c) * (R.data h).rep (R.elt h b)) =
      tauL Φ (c * b) := by
  rw [← (R.data h).rep_mul, ← R.elt_mul h hc hb, vecTr_rep R h,
    R.tr_elt h (mul_mem_hom hc hb), tauL_of_mem h (mul_mem_hom hc hb)]

/-- The image of a combination of tangles with its first string closed behind a new first
string, divided by `δ`, has the same traces against the relative commutant of level `1` as the
image of the combination. -/
theorem vecTr_mul_capLeftL (R : IsRep Φ vec π) (h : Std Φ δ) (hδ : 1 < δ) {i : ℕ} {a : V L}
    (ha : a ∈ Hom (i + 1) (i + 1)) :
    ∀ z ∈ Subfactor.relativeCommutant (tow R h 1) (tow R h (i + 1)),
      (R.data h).vecTr (z * (R.data h).rep (R.elt h ((δ : ℂ)⁻¹ • capLeftL a))) =
        (R.data h).vecTr (z * (R.data h).rep (R.elt h a)) := by
  intro z hz
  have hδ0 : (δ : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hδ).ne'
  have hz0 : z ∈ Subfactor.relativeCommutant (tow R h 0) (tow R h (i + 1)) :=
    Subfactor.Tower.mem_relativeCommutant_of_le (tow_mono R h 0) le_rfl hz
  obtain ⟨c, hc, hzc⟩ := exists_eq_rep R h hδ ⟨z, hz0⟩
  have hzc' : z = (R.data h).rep (R.elt h c) := hzc
  rw [hzc'] at hz ⊢
  have hcap := evL_capLeftL_of_mem R h hc hz
  have hA := capLeftL_mem_hom ha
  have hC := capLeftL_mem_hom hc
  have hswap : ∀ b ∈ Hom (L := L) (i + 1) (i + 1),
      tauL Φ (capLeftL c * b) = (δ : ℂ) * tauL Φ (c * b) := by
    intro b hb
    have hδc : (δ : ℂ) • c ∈ Hom (L := L) (i + 1) (i + 1) := Submodule.smul_mem _ _ hc
    rw [tauL_of_mem h (mul_mem_hom hC hb), evL_mul Φ hC hb, hcap, ← map_smul,
      ← evL_mul Φ hδc hb, ← tauL_of_mem h (mul_mem_hom hδc hb), smul_mul_assoc, map_smul,
      smul_eq_mul]
  rw [vecTr_rep_mul_rep R h hc (Submodule.smul_mem _ _ hA), vecTr_rep_mul_rep R h hc ha,
    mul_smul_comm, map_smul, smul_eq_mul]
  have h1 := hswap _ hA
  have h2 := hswap _ ha
  have h3 : tauL Φ (capLeftL c * capLeftL a) = (δ : ℂ) * tauL Φ (capLeftL c * a) :=
    tauL_capLeft h ha hc
  have h4 : (δ : ℂ) * tauL Φ (c * capLeftL a) = (δ : ℂ) * ((δ : ℂ) * tauL Φ (c * a)) := by
    rw [← h1, ← h2]
    exact h3
  rw [mul_left_cancel₀ hδ0 h4, inv_mul_cancel_left₀ hδ0]

/-- An element of a level of the tower that has trace zero against its own adjoint is zero. -/
theorem eq_zero_of_vecTr_star_mul_self (R : IsRep Φ vec π) (h : Std Φ δ) {i : ℕ}
    {z : (R.data h).Space →L[ℂ] (R.data h).Space} (hz : z ∈ tow R h i)
    (h0 : (R.data h).vecTr (star z * z) = 0) : z = 0 := by
  have hz' : z ∈ (R.data h).vnAlg := TracialData.subAlg_le_vnAlg _ hz
  refine (R.data h).eq_zero_of_apply_Ω_eq_zero hz' ?_
  have h1 : ⟪z (R.data h).Ω, z (R.data h).Ω⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    exact h0
  exact inner_self_eq_zero.1 h1

variable {R : IsRep Φ vec π} {h : Std Φ δ}
  {Ω : ∀ i, Subfactor.relativeCommutant (tow R h 0) (tow R h i) ≃ₐ[ℂ] P i}

/-- **The conditional expectation onto the relative commutant of level `1`.** -/
theorem IsIdent.capLeft_eq (hΩ : IsIdent R h Ω) (hδ : 1 < δ) :
    ∀ i : ℕ,
      (∃ E : ((R.data h).Space →L[ℂ] (R.data h).Space) →
          ((R.data h).Space →L[ℂ] (R.data h).Space),
        Subfactor.IsTraceExpectation (R.data h).vecTr
          (Subfactor.relativeCommutant (tow R h 1) (tow R h (i + 1)))
          (Subfactor.relativeCommutant (tow R h 0) (tow R h (i + 1))) E) ∧
      ∀ E : ((R.data h).Space →L[ℂ] (R.data h).Space) →
          ((R.data h).Space →L[ℂ] (R.data h).Space),
        Subfactor.IsTraceExpectation (R.data h).vecTr
            (Subfactor.relativeCommutant (tow R h 1) (tow R h (i + 1)))
            (Subfactor.relativeCommutant (tow R h 0) (tow R h (i + 1))) E →
          ∀ (x : Subfactor.relativeCommutant (tow R h 0) (tow R h (i + 1)))
            (y : MonoidAlgebra ℂ (TangleB L false (i + 1) (i + 1))),
            Φ.toFun (i + 1) y = Ω (i + 1) x →
            ∃ x' : Subfactor.relativeCommutant (tow R h 0) (tow R h (i + 1)),
              (x' : (R.data h).Space →L[ℂ] (R.data h).Space) = E x ∧
              Ω (i + 1) x' =
                (δ : ℂ)⁻¹ • Φ.toFun (i + 1) (MonoidAlgebra.mapDomain TangleB.capLeft y) := by
  intro i
  have hle : Subfactor.relativeCommutant (tow R h 1) (tow R h (i + 1)) ≤
      Subfactor.relativeCommutant (tow R h 0) (tow R h (i + 1)) := fun z hz =>
    Subfactor.Tower.mem_relativeCommutant_of_le (tow_mono R h 0) le_rfl hz
  have hmem : ∀ a ∈ Hom (L := L) (i + 1) (i + 1),
      (R.data h).rep (R.elt h ((δ : ℂ)⁻¹ • capLeftL a)) ∈
        Subfactor.relativeCommutant (tow R h 1) (tow R h (i + 1)) := by
    intro a ha
    rw [R.elt_smul h _ (hom_le_boxes le_rfl (capLeftL_mem_hom ha)), (R.data h).rep_smul]
    exact SMulMemClass.smul_mem _ (rep_capLeftL_mem R h ha)
  have hV : ∀ z ∈ Subfactor.relativeCommutant (tow R h 0) (tow R h (i + 1)),
      z ∈ (R.data h).vnAlg := fun z hz =>
    TracialData.subAlg_le_vnAlg _ (Subfactor.Tower.mem_of_mem_relativeCommutant hz)
  constructor
  · classical
    refine ⟨fun x => if hx : x ∈ Subfactor.relativeCommutant (tow R h 0) (tow R h (i + 1)) then
      (R.data h).rep (R.elt h ((δ : ℂ)⁻¹ • capLeftL (exists_eq_rep R h hδ ⟨x, hx⟩).choose))
      else 0, hle, fun x hx => ?_,
      fun a ha b hb => (R.data h).isTrace_vnAlg.mul_comm (hV a ha) (hV b hb),
      fun y hy hy0 => ?_⟩
    · obtain ⟨ha, hxa⟩ := (exists_eq_rep R h hδ ⟨x, hx⟩).choose_spec
      simp only [dif_pos hx]
      refine ⟨hmem _ ha, fun z hz => ?_⟩
      rw [vecTr_mul_capLeftL R h hδ ha z hz, ← hxa]
    · have hne : y (R.data h).Ω ≠ 0 := fun h0 =>
        hy0 ((R.data h).eq_zero_of_apply_Ω_eq_zero (hV y hy) h0)
      exact ⟨‖y (R.data h).Ω‖ ^ 2, pow_pos (norm_pos_iff.mpr hne) 2,
        TracialData.inner_Ω_star_mul_self y⟩
  · intro E hE x y hy
    obtain ⟨a, ha, hxa⟩ := exists_eq_rep R h hδ x
    have hy' : Φ.toFun (i + 1) y = evL Φ (i + 1) a := hy.trans (hΩ (i + 1) a ha x hxa)
    obtain ⟨hEx, hEtr⟩ := hE.apply_mem x x.2
    have he := hmem a ha
    have hd : E x - (R.data h).rep (R.elt h ((δ : ℂ)⁻¹ • capLeftL a)) = 0 := by
      have hs := star_mem (sub_mem hEx he)
      refine eq_zero_of_vecTr_star_mul_self R h
        (Subfactor.Tower.mem_of_mem_relativeCommutant (sub_mem hEx he)) ?_
      rw [mul_sub, map_sub, hEtr _ hs, vecTr_mul_capLeftL R h hδ ha _ hs, hxa, sub_self]
    refine ⟨⟨E x, hle hEx⟩, rfl, ?_⟩
    rw [hΩ (i + 1) _ (Submodule.smul_mem _ _ (capLeftL_mem_hom ha)) ⟨E x, hle hEx⟩
      (sub_eq_zero.1 hd), map_smul, toFun_mapDomain_capLeft Φ y ha hy']

end SharedLemmas
