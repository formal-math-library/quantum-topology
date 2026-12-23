import Canon.Models.MirrorObstruction.SmoothEnds

noncomputable section

namespace KauffmanBracketSanity

open Set Function unitInterval
open scoped ContDiff

namespace Degree3

open Matrix

/-- The linear equivalence between the iterated product `ℝ × ℝ × ℝ` and the function space
`ℝ³ = Fin 3 → ℝ` whose underlying map is `toFin3`. -/
def toFin3Equiv :
    (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun := toFin3
  invFun v := (v 0, v 1, v 2)
  map_add' u v := by
    funext k
    fin_cases k <;> simp [toFin3]
  map_smul' c v := by
    funext k
    fin_cases k <;> simp [toFin3]
  left_inv u := by simp [toFin3]
  right_inv v := by
    funext k
    fin_cases k <;> simp [toFin3]

/-- Transport a linear endomorphism of `ℝ × ℝ × ℝ` to `ℝ³` and write down the matrix whose
columns are the images of the standard basis vectors: its determinant is that of the
endomorphism. -/
lemma det_of_conj_toFin3Equiv
    (T : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) :
    (Matrix.of fun i j =>
      ((toFin3Equiv.toContinuousLinearEquiv : (ℝ × ℝ × ℝ) →L[ℝ] (Fin 3 → ℝ)).comp
        (T.comp
          (toFin3Equiv.toContinuousLinearEquiv.symm : (Fin 3 → ℝ) →L[ℝ] (ℝ × ℝ × ℝ))))
        (Pi.single j 1) i).det =
      LinearMap.det (T : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) := by
  refine Eq.trans ?_
    (LinearMap.det_conj (T : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) toFin3Equiv)
  rw [← LinearMap.det_toMatrix']
  congr 1

/-- Suppose a continuous family of maps from the cube `[-1,1]³` to `ℝ × ℝ × ℝ` starts at a `C²`
map whose Jacobian determinant at the centre is positive and ends at a `C²` map whose Jacobian
determinant there is negative. Then some member of the family fails to be injective. -/
theorem not_injective_of_opposite_jacobians
    (G : C(unitInterval × Icc (-1 : ℝ × ℝ × ℝ) 1, ℝ × ℝ × ℝ))
    {U V : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hU : ContDiff ℝ 2 U)
    (hV : ContDiff ℝ 2 V)
    (hGU : ∀ p, G (0, p) = U p.1)
    (hGV : ∀ p, G (1, p) = V p.1)
    (hUpos : 0 < LinearMap.det (fderiv ℝ U 0 : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)))
    (hVneg : LinearMap.det (fderiv ℝ V 0 : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) < 0) :
    ∃ s, ¬ Function.Injective fun p => G (s, p) := by
  by_contra hcon
  have inj : ∀ s, Function.Injective fun p => G (s, p) := fun s =>
    Classical.byContradiction fun hs => hcon ⟨s, hs⟩
  let φ := toFin3Equiv.toContinuousLinearEquiv
  -- The family, recentred so that the centre of the cube always goes to the origin.
  let ctr : Icc (-1 : ℝ × ℝ × ℝ) 1 :=
    ⟨0, by refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> norm_num⟩
  let tm : (Fin 4 → ℝ) → unitInterval := fun y => projIcc 0 1 zero_le_one (y 0)
  let F : (Fin 4 → ℝ) → Fin 3 → ℝ := fun y =>
    toFin3 (G (tm y, cubePoint y)) - toFin3 (G (tm y, ctr))
  have htm : Continuous tm := continuous_projIcc.comp (continuous_apply 0)
  have hF : Continuous F := by
    have hmove := continuous_toFin3.comp
      (G.continuous.comp (htm.prodMk continuous_cubePoint))
    have hfix := continuous_toFin3.comp
      (G.continuous.comp (htm.prodMk (continuous_const (y := ctr))))
    exact hmove.sub hfix
  -- Its two ends, as maps of `ℝ³`.
  let A₀ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x => φ (U (φ.symm x)) - φ (U 0)
  let A₁ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x => φ (V (φ.symm x)) - φ (V 0)
  have hA₀ : ContDiff ℝ 2 A₀ :=
    (φ.contDiff.comp (hU.comp φ.symm.contDiff)).sub contDiff_const
  have hA₁ : ContDiff ℝ 2 A₁ :=
    (φ.contDiff.comp (hV.comp φ.symm.contDiff)).sub contDiff_const
  have hA₀z : A₀ 0 = 0 := by simp [A₀]
  have hA₁z : A₁ 0 = 0 := by simp [A₁]
  have hcoords : ∀ v ∈ Icc (-1 : Fin 3 → ℝ) 1, ∀ c : ℝ,
      (cubePoint (Fin.insertNth 0 c v) : ℝ × ℝ × ℝ) = (v 0, v 1, v 2) := by
    intro v hv c
    have hcl : ∀ j, clamp (v j) = v j := fun j => clamp_of_mem ⟨hv.1 j, hv.2 j⟩
    have e₁ : (Fin.insertNth 0 c v : Fin 4 → ℝ) 1 = v 0 := rfl
    have e₂ : (Fin.insertNth 0 c v : Fin 4 → ℝ) 2 = v 1 := rfl
    have e₃ : (Fin.insertNth 0 c v : Fin 4 → ℝ) 3 = v 2 := rfl
    simp only [cubePoint]
    rw [e₁, e₂, e₃, hcl 0, hcl 1, hcl 2]
  have hF0 : ∀ x ∈ Icc (-1 : Fin 3 → ℝ) 1, F (Fin.insertNth 0 0 x) = A₀ x := by
    intro x hx
    have ht : tm (Fin.insertNth 0 0 x) = 0 := by simp [tm]
    simp only [F, ht, hGU, hcoords x hx]
    rfl
  have hF1 : ∀ x ∈ Icc (-1 : Fin 3 → ℝ) 1, F (Fin.insertNth 0 1 x) = A₁ x := by
    intro x hx
    have ht : tm (Fin.insertNth 0 1 x) = 1 := by simp [tm]
    simp only [F, ht, hGV, hcoords x hx]
    rfl
  -- A map that agrees with a time slice of the family inherits injectivity on the cube.
  have hslice : ∀ (c : ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ),
      (∀ x ∈ Icc (-1 : Fin 3 → ℝ) 1, F (Fin.insertNth 0 c x) = A x) →
        InjOn A (Icc (-1 : Fin 3 → ℝ) 1) := by
    intro c A hA x hx z hz hxz
    have heq : F (Fin.insertNth 0 c x) = F (Fin.insertNth 0 c z) := by
      rw [hA x hx, hA z hz, hxz]
    have hsame : tm (Fin.insertNth 0 c x) = tm (Fin.insertNth 0 c z) := by simp [tm]
    simp only [F, hsame, sub_left_inj] at heq
    have hpt := congrArg Subtype.val (inj _ (toFin3_injective heq))
    rw [hcoords x hx, hcoords z hz] at hpt
    simp only [Prod.mk.injEq] at hpt
    obtain ⟨p, q, s⟩ := hpt
    funext k
    fin_cases k
    · exact p
    · exact q
    · exact s
  -- The chain rule at the centre, and the signs of the two Jacobians in `ℝ³`.
  have hchain : ∀ W : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ 2 W →
      HasFDerivAt (fun x => φ (W (φ.symm x)) - φ (W 0))
        ((φ : _ →L[ℝ] _).comp ((fderiv ℝ W 0).comp (φ.symm : _ →L[ℝ] _))) 0 := by
    intro W hW
    have hin : HasFDerivAt W (fderiv ℝ W 0) (φ.symm 0) := by
      rw [map_zero]
      exact (hW.differentiable (by norm_num) 0).hasFDerivAt
    exact (φ.hasFDerivAt.comp 0 (hin.comp 0 φ.symm.hasFDerivAt)).sub_const _
  have hdet₀ : 0 < (Matrix.of fun k l => fderiv ℝ A₀ 0 (Pi.single l 1) k).det := by
    rw [(hchain U hU).fderiv]
    exact hUpos.trans_eq (det_of_conj_toFin3Equiv (fderiv ℝ U 0)).symm
  have hdet₁ : (Matrix.of fun k l => fderiv ℝ A₁ 0 (Pi.single l 1) k).det < 0 := by
    rw [(hchain V hV).fderiv]
    exact (det_of_conj_toFin3Equiv (fderiv ℝ V 0)).trans_lt hVneg
  -- On the side walls of the box the recentred family stays away from the origin.
  let side : Set (Fin 4 → ℝ) :=
    Icc lo4 1 ∩ {z | ∃ i : Fin 3, z i.succ = -1 ∨ z i.succ = 1}
  have hFne : ∀ y ∈ side, F y ≠ 0 := by
    rintro y ⟨-, j, hj⟩ hy
    have hmid : cubePoint y = ctr := inj (tm y) (toFin3_injective (sub_eq_zero.1 hy))
    have hval := congrArg Subtype.val hmid
    simp only [cubePoint, ctr] at hval
    have hend : ∀ s : ℝ, s = -1 ∨ s = 1 → clamp s ≠ 0 := by
      intro s hs
      rcases hs with rfl | rfl
      all_goals norm_num [clamp]
    fin_cases j
    · exact hend _ hj (congrArg Prod.fst hval)
    · exact hend _ hj (congrArg (fun p => p.2.1) hval)
    · exact hend _ hj (congrArg (fun p => p.2.2) hval)
  have hcompact : IsCompact side := by
    have hwalls : IsClosed
        {z : Fin 4 → ℝ | ∃ i : Fin 3, z i.succ = -1 ∨ z i.succ = 1} := by
      have hone : ∀ (i : Fin 3) (a : ℝ), IsClosed {z : Fin 4 → ℝ | z i.succ = a} :=
        fun i a => isClosed_eq (continuous_apply i.succ) continuous_const
      simp_rw [ofPred_exists, ofPred_or]
      exact isClosed_iUnion_of_finite fun i => (hone i (-1)).union (hone i 1)
    exact isCompact_Icc.inter_right hwalls
  have hcorner : lo4 ∈ side :=
    ⟨⟨le_rfl, fun m => by cases m using Fin.cases <;> simp [lo4]⟩,
      0, Or.inl (by simp [lo4])⟩
  obtain ⟨w, hw, hmin⟩ :=
    hcompact.exists_isMinOn ⟨_, hcorner⟩ (continuous_norm.comp hF).continuousOn
  set δ := ‖F w‖
  have hδ : 0 < δ := norm_pos_iff.2 (hFne w hw)
  -- Smooth the family, then correct it linearly in time so that the ends are exactly `A₀`, `A₁`.
  obtain ⟨Q, hQ, hQF⟩ := exists_smooth_near F hF (isCompact_Icc (a := lo4) (b := 1))
    (by positivity : 0 < δ / 4)
  let K : (Fin 4 → ℝ) → Fin 3 → ℝ := fun y => Q y +
    (1 - y 0) • (A₀ (Fin.tail y) - Q (slice 0 y)) +
    y 0 • (A₁ (Fin.tail y) - Q (slice 1 y))
  have hK : ContDiff ℝ 2 K := by
    have hbot := (hA₀.comp contDiff_tail).sub (hQ.comp (contDiff_slice 0))
    have htop := (hA₁.comp contDiff_tail).sub (hQ.comp (contDiff_slice 1))
    exact (hQ.add ((contDiff_const.sub (contDiff_apply ℝ ℝ 0)).smul hbot)).add
      ((contDiff_apply ℝ ℝ 0).smul htop)
  have hK0 : ∀ x, K (Fin.insertNth (α := fun _ => ℝ) 0 0 x) = A₀ x := by
    intro x
    simp only [K, slice, Fin.insertNth_zero', Fin.tail_cons, Fin.cons_zero]
    simp only [add_zero, sub_zero, one_smul, zero_smul]
    abel
  have hK1 : ∀ x, K (Fin.insertNth (α := fun _ => ℝ) 0 1 x) = A₁ x := by
    intro x
    simp only [K, slice, Fin.insertNth_zero', Fin.tail_cons, Fin.cons_zero]
    simp only [add_zero, one_smul, zero_smul, sub_self]
    abel
  have hKF : ∀ z ∈ Icc lo4 1, ‖K z - F z‖ < δ / 2 := by
    intro z hz
    have hlow : 0 ≤ z 0 := by
      simpa [lo4] using hz.1 0
    have hhigh : z 0 ≤ 1 := hz.2 0
    have hco : 0 ≤ 1 - z 0 := sub_nonneg.2 hhigh
    have htail : (Fin.tail z : Fin 3 → ℝ) ∈ Icc (-1 : Fin 3 → ℝ) 1 := by
      refine ⟨fun i => ?_, fun i => hz.2 i.succ⟩
      simpa [lo4, Fin.tail] using hz.1 i.succ
    have hslab : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → slice c z ∈ Icc lo4 1 := by
      intro c hc0 hc1
      refine insertNth_mem_box 0 c ⟨?_, hc1⟩ _ ⟨fun i => ?_, fun i => ?_⟩
      · simpa [lo4] using hc0
      · simpa [lo4] using htail.1 i
      · simpa using htail.2 i
    have hbot : slice 0 z = Fin.insertNth 0 0 (Fin.tail z) := rfl
    have htop : slice 1 z = Fin.insertNth 0 1 (Fin.tail z) := rfl
    have e0 : ‖A₀ (Fin.tail z) - Q (slice 0 z)‖ < δ / 4 := by
      rw [norm_sub_rev, ← hF0 _ htail, ← hbot]
      exact hQF _ (hslab 0 le_rfl zero_le_one)
    have e1 : ‖A₁ (Fin.tail z) - Q (slice 1 z)‖ < δ / 4 := by
      rw [norm_sub_rev, ← hF1 _ htail, ← htop]
      exact hQF _ (hslab 1 zero_le_one le_rfl)
    have hsplit : K z - F z = (Q z - F z) + (1 - z 0) • (A₀ (Fin.tail z) -
        Q (slice 0 z)) + z 0 • (A₁ (Fin.tail z) - Q (slice 1 z)) := by
      simp only [K]
      abel
    rw [hsplit]
    refine (norm_add₃_le).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hco, Real.norm_of_nonneg hlow]
    have b0 := mul_le_mul_of_nonneg_left e0.le hco
    have b1 := mul_le_mul_of_nonneg_left e1.le hlow
    have b2 := hQF z hz
    nlinarith [b0, b1, b2]
  -- Compare the integrals over the two ends for a sufficiently small bump.
  have hKd : Differentiable ℝ K := hK.differentiable (by norm_num)
  obtain ⟨r₀, hr₀, hpos⟩ :=
    exists_integral_field_pos hKd 0 hA₀ hK0 (hslice 0 A₀ hF0) hA₀z hdet₀
  obtain ⟨r₁, hr₁, hneg⟩ :=
    exists_integral_field_neg hKd 1 hA₁ hK1 (hslice 1 A₁ hF1) hA₁z hdet₁
  set ρ := min (δ / 2) (min r₀ r₁)
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min hr₀ hr₁)
  have hρδ : ρ ≤ δ / 2 := min_le_left _ _
  have hρ₀ : ρ ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ₁ : ρ ≤ r₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hwall : ∀ y ∈ Icc lo4 1, ∀ j : Fin 3, (y j.succ = -1 ∨ y j.succ = 1) →
      bump ρ (K y) = 0 := by
    intro y hy j hj
    refine bump_eq_zero hρ ?_
    have hfar : δ ≤ ‖F y‖ := hmin ⟨hy, j, hj⟩
    have hnear := hKF y hy
    have htri : ‖F y‖ - ‖K y‖ ≤ ‖K y - F y‖ :=
      (norm_sub_norm_le (F y) (K y)).trans_eq (norm_sub_rev (F y) (K y))
    linarith
  have hends := integral_top_eq_bottom hK (contDiff_bump ρ) hwall
  have hbottom := hpos ρ hρ hρ₀
  have htop := hneg ρ hρ hρ₁
  linarith

end Degree3

end KauffmanBracketSanity

end
