/-
A stated tangle of the half-plane with ends, all of whose states are `+`, has class zero.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Skein.BigonCounitExists
import Canon.Lemmas.Skein.BigonCoproductTheorem
import Canon.Lemmas.Skein.BigonGaugeShear
import Canon.Lemmas.Skein.BigonPunctured
import Canon.Lemmas.Skein.BigonSpanTop
import Canon.Lemmas.Skein.MullerRestrict
import Canon.Lemmas.Skein.MullerShift
import Canon.Lemmas.Skein.MullerShift.Preimage
import Canon.Lemmas.Skein.StateGrading

/-!
# Arcs of the half-plane with all states `+`

A stated tangle of the bigon without ends on the right edge is a multiple of the empty tangle,
by the counit property; its state sum is then `0`, so with all states `+` and at least one end
its class is `0`.  The half-plane without a boundary point below the tangle is a bigon, and the
gauge shear carries the identity to the half-plane.

## Main statements

* `Skein.Bigon.mk_eq_zero_of_forall_plus_left`: the case of the bigon.
* `Skein.StatedSkein.mk_eq_zero_of_forall_plus_halfPlane`: the half-plane, for tangles without
  closed components.
-/

open scoped Manifold ContDiff Topology TensorProduct
open Set

noncomputable section

namespace Skein

/-! ### The bigon -/

namespace Bigon

/-- **Left ends with all states `+`.**  A stated tangle of the bigon with an end, all of whose
ends lie on the left edge and have the state `+`, has class zero. -/
theorem mk_eq_zero_of_forall_plus_left (R : Type*) [CommRing R] (r : Rˣ)
    (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
    (hneg : T.1.2 (-1) = ∅) (hne : (T.1.2 1).Nonempty)
    (hleft : ∀ p ∈ T.1.2 1, (p.1.1 : ℝ) = 0) :
    StatedSkein.mk orientation R r T = 0 := by
  classical
  obtain ⟨T₁, δ, nL, nR, n', m', c', a', σ', hiso, h', hT₁, hcol⟩ := exists_isCollaredParam T
  have hmkeq := StatedSkein.mk_eq_of_isotopic (o := orientation) (R := R) (r := r) hiso
  obtain ⟨n, m, c, a, σ, hsm, hpar, h0, h1⟩ := hiso
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hTe : ∀ l, T.1.2 l = bandEnds (a 0) σ l := fun l => by rw [h0]
  -- the labels are `+` and the middles of the ends stay on the left edge
  have hσ : ∀ e : Fin m × Bool, σ e.1 e.2 = 1 := by
    intro e
    rcases Int.units_eq_one_or (σ e.1 e.2) with h | h
    · exact h
    · exfalso
      have hmem : a 0 e.1 (endParam e.2, 0) ∈ bandEnds (a 0) σ (-1) :=
        mem_bandEnds_iff.2 ⟨e, h, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
      rw [← hTe, hneg] at hmem
      exact hmem
  have hmid : ∀ e : Fin m × Bool, ((a 1 e.1 (endParam e.2, 0)).1.1 : ℝ) = 0 := by
    intro e
    have hmem : a 0 e.1 (endParam e.2, 0) ∈ T.1.2 1 := by
      rw [hTe]
      exact mem_bandEnds_iff.2 ⟨e, hσ e, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
    have e0 := hleft _ hmem
    have hc := IsTangleParam.connectedComponentIn_end_eq hsm hpar e ho
    rw [connectedComponentIn_boundary_strip ((hpar 0 hz).end_mem e),
      connectedComponentIn_boundary_strip ((hpar 1 ho).end_mem e), e0] at hc
    have hm : (a 1 e.1 (endParam e.2, 0)).1 ∈
        {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = ((a 1 e.1 (endParam e.2, 0)).1.1 : ℝ)} := rfl
    rw [← hc] at hm
    exact hm
  -- so the collared tangle has no right ends
  have hnR : nR = 0 := by
    by_contra hnR
    let x : Icc (0 : ℝ) 1 × ℝ := (⟨1, ho⟩, 0)
    have hx : (x, (0 : ℝ)) ∈ bandSystemSet c' a' :=
      (hcol.right (x, 0) (by show 1 - δ ≤ (1 : ℝ); linarith [hcol.pos])).2
        ⟨0, Nat.pos_of_ne_zero hnR, by simp [x], by simp⟩
    rw [show bandSystemSet c' a' = bandSystemSet (c 1) (a 1) from
      (congrArg Prod.fst hT₁).symm.trans (congrArg Prod.fst h1)] at hx
    obtain ⟨j, t, ht, s, hs, he⟩ := (hpar 1 ho).exists_end_of_mem_boundary hx
      (TangleStack.mem_boundary_prod_real_iff.2 ((mem_boundary_strip_iff x).2 (Or.inr rfl)))
    have hfst : (a 1 j (t, s)).1 = (a 1 j (t, 0)).1 := ((hpar 1 ho).2.1 j t ht s hs).2
    have h00 : ((a 1 j (t, 0)).1.1 : ℝ) = 0 := by
      rcases ht with rfl | rfl
      · exact hmid (j, false)
      · exact hmid (j, true)
    rw [← hfst, he] at h00
    exact one_ne_zero h00
  subst hnR
  -- a multiple of the empty tangle
  obtain ⟨ε, hε⟩ := exists_counit R r
  obtain ⟨Δ, hΔ⟩ := exists_isCoproduct R r
  choose Tl hTl using hcol.exists_isStdRelabel_left h' hT₁
  choose Tr hTr using hcol.exists_isStdRelabel_right h' hT₁
  have hself : Tl (fun k : Fin nL => leftState T₁ k) = T₁ :=
    (hTl _).unique (hcol.isStdRelabel_left_self (congrArg Prod.fst hT₁))
  have key := (hcol.coproduct_eq_sum_left h' hT₁ R r Δ hΔ Tl hTl).symm.trans
    (hcol.coproduct_eq_sum_right h' hT₁ R r Δ hΔ Tr hTr)
  obtain ⟨Λ, hΛ⟩ := exists_contractLeft ε
  have hc := congrArg Λ key
  simp only [map_sum, hΛ, hε] at hc
  rw [Finset.sum_eq_single (fun k : Fin nL => leftState T₁ k)
    (fun ν _ hν => by rw [if_neg (Ne.symm hν), zero_smul])
    (fun hn => absurd (Finset.mem_univ _) hn), if_pos rfl, one_smul, hself,
    Fintype.sum_unique] at hc
  unfold arcs at hc
  rw [arcs_zero] at hc
  -- the state sum
  let C : Unit → Set (Icc (0 : ℝ) 1 × ℝ) := fun _ => univ
  have hC : ∀ i, ∀ x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ), x ∈ C i →
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) x ⊆ C i :=
    fun _ _ _ _ => subset_univ _
  have hm : 0 < m := by
    obtain ⟨p, hp⟩ := hne
    rw [hTe] at hp
    obtain ⟨j, -⟩ := hp
    exact j.pos
  have hdeg : StatedTangle.stateDegree C (StatedTangle.empty ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ) ≠
      StatedTangle.stateDegree C T₁ := fun h => by
    have h2 := congrFun h ()
    simp only [StatedTangle.stateDegree, StatedTangle.stateSum_empty,
      T₁.stateSum_eq (hpar 1 ho) (congrArg Prod.snd h1)] at h2
    simp only [paramStateSum, C, mem_univ, if_true, hσ, Units.val_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h2
    simp at h2
    omega
  have hpart := StatedSkein.stateSumPart_mk_self orientation R r C hC T₁
  rw [hmkeq, ← hpart, hc, map_smul, StatedSkein.stateSumPart_mk, if_neg hdeg, smul_zero]

end Bigon

/-! ### The half-plane -/

/-- The translation of the half-plane along its boundary line by `c`. -/
private def slide (c : ℝ) (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  PuncturedHalfPlane.pt (x.val 0) (x.val 1 + c) x.2

private theorem contMDiff_slide (c : ℝ) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (slide c) := by
  refine contMDiff_halfPlane_of_val ?_
  have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) =>
      (!₂[v 0, v 1 + c] : EuclideanSpace ℝ (Fin 2)) :=
    contDiff_piLp' 2 fun i => by fin_cases i <;> simp <;> fun_prop
  exact h.comp_contMDiff (ModelWithCorners.contMDiff (𝓡∂ 2))

private theorem slide_slide (c : ℝ) (x : EuclideanHalfSpace 2) : slide (-c) (slide c x) = x :=
  PuncturedHalfPlane.ext_val (by simp [slide]) (by simp [slide])

private theorem preserves_slide (c : ℝ) :
    halfPlaneOrientation.Preserves halfPlaneOrientation (slide c) := by
  have hd : ∀ y : EuclideanSpace ℝ (Fin 2), HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin 2) => v + EuclideanSpace.single (1 : Fin 2) c)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y := fun y =>
    (hasFDerivAt_id y).add_const _
  refine (Manifold.Orientation.preserves_ofModel_iff _ (contMDiff_slide c).continuous
    (fun y => (hd y).differentiableAt) ?_).2 fun y => ?_
  · intro y hy
    obtain ⟨x, rfl⟩ := hy
    show (slide c ((𝓡∂ 2).symm ((𝓡∂ 2) x))).val = _
    rw [(𝓡∂ 2).left_inv]
    ext i
    fin_cases i <;> simp [slide]
  · rw [(hd _).fderiv]
    simp

/-- The point of the half-plane without the origin given by polar coordinates preserves the
orientations. -/
theorem preserves_toPunctured :
    Bigon.orientation.Preserves (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
      Bigon.toPunctured := by
  rcases Bigon.preserves_puncturedDiffeomorph_or
    (halfPlaneOrientation.restrictOpens puncturedHalfPlane) with h | h
  · exact h
  exfalso
  let G : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun x =>
    (Bigon.toPunctured (Bigon.leftChart 1 0 x) : EuclideanHalfSpace 2)
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v =>
    !₂[Real.exp (v 1) * Real.sin (Real.pi * (v 0 / (1 + v 0))),
      Real.exp (v 1) * Real.cos (Real.pi * (v 0 / (1 + v 0)))]
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((Real.pi • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single (0 : Fin 2) 1)) +
    ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (1 : Fin 2) 1))
  have hFd : HasFDerivAt F D 0 := by
    have h0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => v 1)
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have hφ : HasDerivAt (fun t : ℝ => Real.pi * (t / (1 + t))) Real.pi
        ((0 : EuclideanSpace ℝ (Fin 2)) 0) := by
      have := ((hasDerivAt_id (0 : ℝ)).div ((hasDerivAt_id (0 : ℝ)).const_add 1)
        (by norm_num)).const_mul Real.pi
      simpa using this
    have hang := hφ.comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 2)) h0
    refine (hasFDerivWithinAt_piLp 2).2 (fun i => ?_) |> hasFDerivWithinAt_univ.1
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · refine ((h1.exp).mul hang.sin).congr_fderiv ?_
      ext v
      simp [D]
    · refine ((h1.exp).mul hang.cos).congr_fderiv ?_
      ext v
      simp [D]
  have hpres : (halfPlaneOrientation).Preserves (-halfPlaneOrientation) G := by
    have h2 := Manifold.Orientation.restrictOpens_preserves halfPlaneOrientation puncturedHalfPlane
    intro x
    exact Manifold.Orientation.PreservesAt.comp
      (g := (Subtype.val : puncturedHalfPlane → EuclideanHalfSpace 2))
      (f := fun x => Bigon.toPunctured (Bigon.leftChart 1 0 x))
      ((Manifold.Orientation.preserves_neg_neg_iff).2 h2 _)
      (Manifold.Orientation.PreservesAt.comp (g := Bigon.toPunctured)
        (f := Bigon.leftChart 1 0) (h _) ((Bigon.isOrientedHalfDisc_leftChart one_pos 0).2.1 x)
        (Bigon.contMDiff_toPunctured.mdifferentiableAt (by simp))
        ((Bigon.isOrientedHalfDisc_leftChart one_pos 0).1.mdifferentiableAt (by simp)))
      (contMDiff_subtype_val.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
      ((Bigon.contMDiff_toPunctured.comp
        (Bigon.isOrientedHalfDisc_leftChart one_pos 0).1).mdifferentiableAt (by simp))
  have hGs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G :=
    contMDiff_subtype_val.comp (Bigon.puncturedDiffeomorph.contMDiff.comp
      (Bigon.isOrientedHalfDisc_leftChart one_pos 0).1)
  have hmf : mfderiv (𝓡∂ 2) (𝓡∂ 2) G 0 = D := by
    rw [Manifold.mfderiv_modelSpace_eq_fderivWithin (hGs.mdifferentiableAt (by simp))]
    have hz : (𝓡∂ 2) (0 : EuclideanHalfSpace 2) = 0 := rfl
    rw [hz]
    refine HasFDerivWithinAt.fderivWithin (hFd.hasFDerivWithinAt.congr ?_ ?_)
      ((𝓡∂ 2).uniqueDiffOn _ ⟨0, hz⟩)
    · rintro _ ⟨x, rfl⟩
      show (G ((𝓡∂ 2).symm ((𝓡∂ 2) x))).val = _
      rw [(𝓡∂ 2).left_inv]
      have e := Bigon.toPunctured_val (Bigon.leftChart 1 0 x)
      rw [Bigon.leftChart_fst_coe] at e
      ext i
      fin_cases i
      · exact e.1.trans (by simp [F, Bigon.leftChart])
      · exact e.2.trans (by simp [F, Bigon.leftChart])
    · show (G ((𝓡∂ 2).symm 0)).val = _
      rw [← hz, (𝓡∂ 2).left_inv]
      have e := Bigon.toPunctured_val (Bigon.leftChart 1 0 0)
      rw [Bigon.leftChart_fst_coe] at e
      ext i
      fin_cases i
      · exact e.1.trans (by simp [F, Bigon.leftChart])
      · exact e.2.trans (by simp [F, Bigon.leftChart])
  have hdet : 0 < LinearMap.det
      (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, D]
    exact Real.pi_pos
  exact (Manifold.Orientation.preservesAt_of_det_mfderiv_pos (o := halfPlaneOrientation)
    (o₂ := halfPlaneOrientation) rfl rfl hmf hdet).not_neg (hpres 0)

namespace StatedSkein

/-- **All states `+` in the half-plane.**  A stated tangle of the half-plane which consists of
rectangles, at least one, and has all states `+`, has class zero. -/
theorem mk_eq_zero_of_forall_plus_halfPlane (R : Type*) [CommRing R] (r : Rˣ) {m : ℕ} (hm : 0 < m)
    {a : Fin m → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (fun i : Fin 0 => i.elim0) a)
    (T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ℤˣ)
    (hT : T.1 = (bandSystemSet (fun i : Fin 0 => i.elim0) a, bandEnds a fun _ _ => 1)) :
    mk halfPlaneOrientation R r T = 0 := by
  classical
  obtain ⟨M, hM⟩ := T.isCompact.exists_bound_of_continuousOn
    (f := fun p : EuclideanHalfSpace 2 × ℝ => p.1.val 1)
    (((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
      (continuous_subtype_val.comp continuous_fst)).continuousOn)
  -- the point `(0, c)` lies below the tangle
  let c : ℝ := -(M + 1)
  let j : Icc (0 : ℝ) 1 × ℝ → EuclideanHalfSpace 2 := fun z =>
    slide c (Bigon.toPunctured z : EuclideanHalfSpace 2)
  let inv : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ := fun x =>
    Bigon.ofPunctured (PuncturedHalfPlane.incl (slide (-c) x))
  have hleft : ∀ z, inv (j z) = z := fun z => by
    simp only [inv, j, slide_slide, PuncturedHalfPlane.incl_coe, Bigon.ofPunctured_toPunctured]
  have hsm : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ j :=
    (contMDiff_slide c).comp (contMDiff_subtype_val.comp Bigon.contMDiff_toPunctured)
  have hne : ∀ x ∈ range j, slide (-c) x ≠ 0 := by
    rintro _ ⟨z, rfl⟩
    rw [slide_slide]
    exact (Bigon.toPunctured z).2
  have hinv : ContMDiffOn (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ inv (range j) :=
    Bigon.contMDiff_ofPunctured.comp_contMDiffOn
      (PuncturedHalfPlane.contMDiffOn_incl.comp (contMDiff_slide (-c)).contMDiffOn hne)
  have hsin : ∀ z : Icc (0 : ℝ) 1 × ℝ,
      Real.sin (Real.pi * (z.1 : ℝ)) = 0 ↔ (z.1 : ℝ) = 0 ∨ (z.1 : ℝ) = 1 := fun z => by
    refine ⟨fun h0 => ?_, ?_⟩
    · by_contra hh
      push Not at hh
      have h1 : 0 < (z.1 : ℝ) := lt_of_le_of_ne z.1.2.1 (Ne.symm hh.1)
      have h2 : (z.1 : ℝ) < 1 := lt_of_le_of_ne z.1.2.2 hh.2
      have := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h1)
        (by nlinarith [Real.pi_pos] : Real.pi * (z.1 : ℝ) < Real.pi)
      linarith
    · rintro (h0 | h0) <;> simp [h0]
  have hbd : ∀ z, j z ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔
      z ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := fun z => by
    rw [Manifold.mem_boundary_euclideanHalfSpace_iff, mem_boundary_strip_iff, ← hsin z]
    have e : (j z).val 0 = Real.exp z.2 * Real.sin (Real.pi * (z.1 : ℝ)) := by
      simp only [j, slide, PuncturedHalfPlane.pt_val_zero, (Bigon.toPunctured_val z).1]
    rw [e, mul_eq_zero]
    simp [Real.exp_ne_zero]
  have hrange : ∀ k, ∀ p ∈ bandRect, (a k p).1 ∈ range j := by
    intro k p hp
    have hmem : a k p ∈ T.1.1 := by
      rw [congrArg Prod.fst hT]
      exact Or.inr (mem_iUnion.2 ⟨k, p, hp, rfl⟩)
    have hne0 : slide (-c) (a k p).1 ≠ 0 := PuncturedHalfPlane.ne_zero_of_val (Or.inr (by
      simp only [slide, PuncturedHalfPlane.pt_val_one, c]
      have := hM _ hmem
      rw [Real.norm_eq_abs] at this
      have := (abs_le.1 this).1
      linarith))
    refine ⟨inv (a k p).1, ?_⟩
    simp only [j, inv, Bigon.toPunctured_ofPunctured, PuncturedHalfPlane.coe_incl hne0]
    have := slide_slide (-c) (a k p).1
    rwa [neg_neg] at this
  obtain ⟨a', h', ha'⟩ := h.exists_preimage_of_range hsm hinv hleft hbd hrange
  let A : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) :=
    ⟨(bandSystemSet (fun i : Fin 0 => i.elim0) a', bandEnds a' fun _ _ => 1),
      0, m, _, a', fun _ _ => 1, h', rfl, rfl⟩
  have hAends : ∀ p ∈ A.1.2 1, (p.1.1 : ℝ) = 0 := by
    intro p hp
    have hp' : p ∈ bandEnds a' (fun _ _ => (1 : ℤˣ)) 1 := hp
    obtain ⟨e, -, s, hs, rfl⟩ := mem_bandEnds_iff.1 hp'
    have hrect := endParam_mem_bandRect e.2 hs
    have hb : (a' e.1 (endParam e.2, s)).1 ∈
        ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
      (h'.2.1 e.1 (endParam e.2) (by cases e.2 <;> simp [endParam]) s hs).1
    rcases (mem_boundary_strip_iff _).1 hb with h0 | h1
    · exact h0
    exfalso
    have e1 := congrArg (fun q : EuclideanHalfSpace 2 × ℝ => q.1.val 1) (ha' e.1 _ hrect)
    have hmem : a e.1 (endParam e.2, s) ∈ T.1.1 := by
      rw [congrArg Prod.fst hT]
      exact Or.inr (mem_iUnion.2 ⟨e.1, _, hrect, rfl⟩)
    have hb1 := hM _ hmem
    rw [Real.norm_eq_abs] at hb1
    simp only [Prod.map_fst, j, slide, PuncturedHalfPlane.pt_val_one,
      (Bigon.toPunctured_val _).2, h1, mul_one, Real.cos_pi] at e1
    have := Real.exp_pos (a' e.1 (endParam e.2, s)).1.2
    have := (abs_le.1 hb1).1
    simp only [c] at e1
    nlinarith
  have hA : mk Bigon.orientation R r A = 0 := by
    refine Bigon.mk_eq_zero_of_forall_plus_left R r A (bandEnds_const_one_neg a') ?_ hAends
    exact ⟨a' ⟨0, hm⟩ (0, 0), ⟨0, hm⟩, 0, ⟨by norm_num, by norm_num⟩, Or.inl ⟨rfl, rfl⟩⟩
  -- carry the identity to the half-plane
  have hj : IsMarkedEmbedding Bigon.orientation halfPlaneOrientation
      (∅ : Set (Icc (0 : ℝ) 1 × ℝ)) (∅ : Set (EuclideanHalfSpace 2)) j :=
    ⟨hsm, Function.LeftInverse.injective hleft,
      fun x => Manifold.Orientation.PreservesAt.comp (g := slide c)
        (f := fun z => (Bigon.toPunctured z : EuclideanHalfSpace 2)) (preserves_slide c _)
        (Manifold.Orientation.PreservesAt.comp
          (g := (Subtype.val : puncturedHalfPlane → EuclideanHalfSpace 2))
          (f := Bigon.toPunctured)
              (halfPlaneOrientation.restrictOpens_preserves puncturedHalfPlane _)
          (preserves_toPunctured x)
          (contMDiff_subtype_val.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
          (Bigon.contMDiff_toPunctured.mdifferentiableAt (by simp)))
        ((contMDiff_slide c).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val.comp Bigon.contMDiff_toPunctured).mdifferentiableAt (by simp)),
      fun z hz => (hbd z).2 hz, fun _ hx => hx.elim, fun _ hx => hx.elim⟩
  obtain ⟨Φ, hΦ⟩ := Bigon.exists_linearMap_shear R r hj
  have hg : Bigon.IsLeftGauge (fun _ => (0 : ℝ)) 0 :=
    ⟨contMDiff_const, fun _ _ => rfl, fun _ _ => rfl⟩
  have hs : Bigon.IsLeftAbove A.1.1 0 := by
    intro p _ q hq _ hq1
    exfalso
    have hqb : q.1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
      (mem_boundary_strip_iff _).2 (Or.inr hq1)
    obtain ⟨l, hl⟩ := A.exists_mem_ends hq hqb
    rcases Int.units_eq_one_or l with rfl | rfl
    · linarith [hAends q hl]
    · have hl' : q ∈ bandEnds a' (fun _ _ => (1 : ℤˣ)) (-1) := hl
      rw [bandEnds_const_one_neg] at hl'
      exact hl'
  have e := hΦ A (fun _ => 0) 0 hg hs
  rw [hA, map_zero] at e
  rw [e]
  refine congrArg _ (Subtype.ext ?_)
  rw [hT, StatedTangle.shear_eq_of_eq hj hg.contMDiff (hg.isShearable j hs)
    (T := A) (c := fun i : Fin 0 => i.elim0) (a := a') (σ := fun _ _ => 1) rfl]
  have heq : ∀ k, ∀ p ∈ bandRect, shearMap j (fun _ => (0 : ℝ)) (a' k p) = a k p := by
    intro k p hp
    rw [← ha' k p hp]
    exact Prod.ext rfl (add_zero _)
  refine Prod.ext ?_ (funext fun l => ?_)
  · dsimp only
    unfold bandSystemSet arcBandSet bandSet
    congr 1
    · simp
    · exact iUnion_congr fun k => (image_congr fun p hp => (heq k p hp).symm)
  · dsimp only
    ext x
    simp only [mem_bandEnds_iff, Function.comp_apply]
    refine exists_congr fun e => and_congr_right fun _ => exists_congr fun s =>
      and_congr_right fun hs => ?_
    rw [heq _ _ (endParam_mem_bandRect e.2 hs)]

end StatedSkein

end Skein

end
