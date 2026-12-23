/-
Positive frames of the complex plane and of the tangent spaces of its real hypersurfaces.
-/
import Canon.Lemmas.Manifold.Orientation.Coorientation
import Canon.Manifold3.SteinFillable

/-!
# Frames of the complex plane

A real hypersurface of a complex surface, oriented as a boundary, has positive frames that consist
of a multiple of a normal vector by `i` and a complex tangency with its multiple by `i`.

## Main definitions and results

* `RefinedNotions.planeVolume`: the volume form of `ℂ × ℂ`.
* `RefinedNotions.exists_complexFrame`: the frame of the hypersurface.
* `RefinedNotions.orientation_eq_of_isPositiveFrame`: one positive frame determines the orientation.
* `RefinedNotions.isPositiveFrame_of_carriesOrientation`: the boundary orientation by an orientation
  that is completed with the normal vector last.
-/

open Set Module Manifold3

noncomputable section

namespace RefinedNotions

/-- The volume form of the complex plane in its real coordinates. -/
def planeVolume : (ℂ × ℂ) [⋀^Fin 4]→ₗ[ℝ] ℝ :=
  Matrix.detRowAlternating.compLinearMap <| LinearMap.pi
    ![Complex.reLm ∘ₗ LinearMap.fst ℝ ℂ ℂ, Complex.imLm ∘ₗ LinearMap.fst ℝ ℂ ℂ,
      Complex.reLm ∘ₗ LinearMap.snd ℝ ℂ ℂ, Complex.imLm ∘ₗ LinearMap.snd ℝ ℂ ℂ]

/-- A frame is positive if the volume form is positive on it. -/
theorem isPositiveFrame_iff_planeVolume (u : Fin 4 → ℂ × ℂ) :
    IsSteinFillable.IsPositiveFrame u ↔ 0 < planeVolume u := by
  have h : Matrix.of (fun i => ![(u i).1.re, (u i).1.im, (u i).2.re, (u i).2.im]) = fun i =>
      LinearMap.pi ![Complex.reLm ∘ₗ LinearMap.fst ℝ ℂ ℂ, Complex.imLm ∘ₗ LinearMap.fst ℝ ℂ ℂ,
        Complex.reLm ∘ₗ LinearMap.snd ℝ ℂ ℂ, Complex.imLm ∘ₗ LinearMap.snd ℝ ℂ ℂ] (u i) := by
    funext i k
    fin_cases k <;> rfl
  rw [IsSteinFillable.IsPositiveFrame, h]
  rfl

/-- A complex frame is positive. -/
theorem isPositiveFrame_complex {n u : ℂ × ℂ} (h : n.1 * u.2 - n.2 * u.1 ≠ 0) :
    IsSteinFillable.IsPositiveFrame ![n, Complex.I • n, u, Complex.I • u] := by
  have h1 : (Matrix.of fun i => ![(![n, Complex.I • n, u, Complex.I • u] i).1.re,
      (![n, Complex.I • n, u, Complex.I • u] i).1.im,
      (![n, Complex.I • n, u, Complex.I • u] i).2.re,
      (![n, Complex.I • n, u, Complex.I • u] i).2.im]).det =
        Complex.normSq (n.1 * u.2 - n.2 * u.1) := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Complex.normSq_apply, Fin.succAbove]
    ring
  rw [IsSteinFillable.IsPositiveFrame, h1]
  exact Complex.normSq_pos.2 h

/-- Two vectors on which a complex functional is one and zero are independent. -/
theorem mul_sub_mul_ne_zero {L : ℂ × ℂ →ₗ[ℂ] ℂ} {n u : ℂ × ℂ} (hn : L n = 1) (hu : L u = 0)
    (hu0 : u ≠ 0) : n.1 * u.2 - n.2 * u.1 ≠ 0 := by
  intro h
  have h1 : u.1 • n = n.1 • u := by
    refine Prod.ext (mul_comm _ _) ?_
    simp only [Prod.smul_snd, smul_eq_mul]
    linear_combination -h
  have h2 : u.2 • n = n.2 • u := by
    refine Prod.ext ?_ (mul_comm _ _)
    simp only [Prod.smul_fst, smul_eq_mul]
    linear_combination h
  have h3 : u.1 = 0 := by simpa [hn, hu] using congrArg L h1
  have h4 : u.2 = 0 := by simpa [hn, hu] using congrArg L h2
  exact hu0 (Prod.ext h3 h4)

/-- The tangent space of a level set has a basis made of `i n` for a normal vector `n` and of a
complex tangency `u` with its multiple `i u`. -/
theorem exists_complexFrame {φ : ℂ × ℂ →L[ℝ] ℝ} (hφ : φ ≠ 0)
    {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ} (hD : Function.Injective D) (h0 : ∀ v, φ (D v) = 0) :
    ∃ (n u : ℂ × ℂ) (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
      (EuclideanSpace ℝ (Fin 3))), φ n = 1 ∧ φ (Complex.I • n) = 0 ∧ u ≠ 0 ∧ φ u = 0 ∧
        φ (Complex.I • u) = 0 ∧ n.1 * u.2 - n.2 * u.1 ≠ 0 ∧
        (∀ v, φ v = 0 → φ (Complex.I • v) = 0 → ∃ μ : ℂ, μ • u = v) ∧
        (fun i => D (b (finCongr finrank_euclideanSpace_fin.symm i))) =
          ![Complex.I • n, u, Complex.I • u] := by
  set L : ℂ × ℂ →L[ℂ] ℂ := StrongDual.extendRCLike (𝕜 := ℂ) φ with hL
  have hLa : ∀ w, L w = φ w - Complex.I * φ (Complex.I • w) := fun w =>
    StrongDual.extendRCLike_apply φ w
  have hL0 : (L : ℂ × ℂ →ₗ[ℂ] ℂ) ≠ 0 := fun h => hφ <| ContinuousLinearMap.ext fun w => by
    have h1 := congrArg Complex.re ((hLa w).symm.trans (DFunLike.congr_fun h w))
    simpa using h1
  obtain ⟨n, hn⟩ := LinearMap.surjective hL0 1
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (L : ℂ × ℂ →ₗ[ℂ] ℂ)) (by simp))
  have hn' := (hLa n).symm.trans hn
  have hu' := (hLa u).symm.trans hu
  have hn1 : φ n = 1 := by simpa using congrArg Complex.re hn'
  have hn2 : φ (Complex.I • n) = 0 := by simpa using congrArg Complex.im hn'
  have hu1 : φ u = 0 := by simpa using congrArg Complex.re hu'
  have hu2 : φ (Complex.I • u) = 0 := by simpa using congrArg Complex.im hu'
  have hrange : LinearMap.range (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℂ × ℂ) =
      LinearMap.ker (φ : ℂ × ℂ →ₗ[ℝ] ℝ) := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact h0 v
    · have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero (f := (φ : ℂ × ℂ →ₗ[ℝ] ℝ))
        fun h => hφ (ContinuousLinearMap.coe_injective h)
      have h2 : finrank ℝ (ℂ × ℂ) = 4 := by simp [finrank_prod, Complex.finrank_real_complex]
      rw [LinearMap.finrank_range_of_inj (f := (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℂ × ℂ)) hD,
        finrank_euclideanSpace_fin]
      omega
  have hmem : ∀ i : Fin 3, ∃ v, D v = ![Complex.I • n, u, Complex.I • u] i := fun i => by
    have h1 : φ (![Complex.I • n, u, Complex.I • u] i) = 0 := by
      fin_cases i
      exacts [hn2, hu1, hu2]
    exact hrange.ge (LinearMap.mem_ker.2 h1)
  choose e he using hmem
  have hind : LinearIndependent ℝ e := by
    refine LinearIndependent.of_comp (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℂ × ℂ) ?_
    rw [show (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℂ × ℂ) ∘ e = _ from funext he,
      Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have h1 := congrArg L hg
    have h2 : ∀ (a : ℝ) (w : ℂ × ℂ), L (a • w) = a * L w := fun a w => by
      rw [← Complex.coe_smul, map_smul, smul_eq_mul]
    have hLn : L n = 1 := hn
    have hLu : L u = 0 := hu
    rw [map_add, map_add, h2, h2, h2, map_smul, map_smul, hLn, hLu, map_zero] at h1
    have hg0 : g 0 = 0 := by simpa using h1
    rw [hg0, zero_smul, zero_add, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul,
      ← add_smul, smul_eq_zero, or_iff_left hu0] at hg
    have hg1 : g 1 = 0 := by simpa using congrArg Complex.re hg
    have hg2 : g 2 = 0 := by simpa using congrArg Complex.im hg
    intro i
    fin_cases i
    exacts [hg0, hg1, hg2]
  let b₀ := basisOfLinearIndependentOfCardEqFinrank hind (by simp)
  have hnu := mul_sub_mul_ne_zero (L := (L : ℂ × ℂ →ₗ[ℂ] ℂ)) hn hu hu0
  refine ⟨n, u, b₀.reindex (finCongr finrank_euclideanSpace_fin.symm), hn1, hn2, hu0, hu1, hu2,
    hnu, fun v hv hv' => ⟨(n.1 * v.2 - n.2 * v.1) / (n.1 * u.2 - n.2 * u.1), ?_⟩, ?_⟩
  · have h1 : (n.1 * u.2 - n.2 * u.1) • v =
        (v.1 * u.2 - v.2 * u.1) • n + (n.1 * v.2 - n.2 * v.1) • u := by
      refine Prod.ext ?_ ?_ <;>
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
    have h2 : v.1 * u.2 - v.2 * u.1 = 0 := by
      have h3 := congrArg L h1
      have hLn : L n = 1 := hn
      have hLu : L u = 0 := hu
      rw [map_add, map_smul, map_smul, map_smul, hLn, hLu, hLa v, hv, hv'] at h3
      simpa using h3.symm
    rw [h2, zero_smul, zero_add] at h1
    rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hnu, one_smul]
  funext i
  rw [Basis.reindex_apply, Equiv.symm_apply_apply, ← he i]
  exact congrArg D (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hind _) i)

/-- A basis whose image completes an outward vector to a positive frame has the orientation as the
boundary. -/
theorem orientation_eq_of_isPositiveFrame {φ : ℂ × ℂ → ℝ}
    {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ}
    {w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))}
    (h : ∀ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)),
      b.orientation = w → IsSteinFillable.IsBoundaryFrame φ fun i =>
        D (b (finCongr finrank_euclideanSpace_fin.symm i))) {n : ℂ × ℂ} (hn : 0 < φ n)
    {b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3))}
    (hb : IsSteinFillable.IsPositiveFrame (Fin.cons n fun i =>
      D (b (finCongr finrank_euclideanSpace_fin.symm i)))) : b.orientation = w := by
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨finCongr finrank_euclideanSpace_fin.symm 0⟩
  let b' := b.adjustToOrientation w
  have hb' : b'.orientation = w := b.orientation_adjustToOrientation w
  let f := ((planeVolume.curryLeft n).compLinearMap
    (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℂ × ℂ)).domDomCongr
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
  have h1 : 0 < f b' := (isPositiveFrame_iff_planeVolume _).1 (h b' hb' n hn)
  have h2 : 0 < f b := (isPositiveFrame_iff_planeVolume _).1 hb
  have h3 : f b' = f b * b.det b' := congrArg (fun g => g b') (f.eq_smul_basis_det b)
  rw [← hb']
  exact (Basis.orientation_eq_iff_det_pos b b').2 (pos_of_mul_pos_right (h3 ▸ h1) h2.le)

/-- An orientation of the complex plane, opposite to the complex one. -/
theorem exists_negative_orientation :
    ∃ w : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ))),
      ∀ (h : finrank ℝ (ℂ × ℂ) = 4) (b : Basis (Fin (finrank ℝ (ℂ × ℂ))) ℝ (ℂ × ℂ)),
        b.orientation = w → planeVolume (b ∘ finCongr h.symm) < 0 := by
  have h4 : finrank ℝ (ℂ × ℂ) = 4 := by simp [finrank_prod, Complex.finrank_real_complex]
  let f := planeVolume.domDomCongr (finCongr h4.symm)
  have : Nonempty (Fin (finrank ℝ (ℂ × ℂ))) := ⟨finCongr h4.symm 0⟩
  obtain ⟨c, hc⟩ : ∃ c : Basis (Fin (finrank ℝ (ℂ × ℂ))) ℝ (ℂ × ℂ), f c < 0 := by
    let c₀ := finBasis ℝ (ℂ × ℂ)
    have h0 : f c₀ ≠ 0 := (f.map_basis_ne_zero_iff c₀).2 fun h => by
      let u : Fin 4 → ℂ × ℂ := ![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)]
      have h1 : f (u ∘ finCongr h4) = planeVolume u := by
        simp only [f, AlternatingMap.domDomCongr_apply]
        exact congrArg planeVolume (funext fun i => rfl)
      have h2 := (isPositiveFrame_iff_planeVolume u).1
        (by simp [u, IsSteinFillable.IsPositiveFrame, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
          Fin.succAbove])
      rw [← h1, h] at h2
      exact lt_irrefl _ h2
    rcases h0.lt_or_gt with h | h
    · exact ⟨c₀, h⟩
    · refine ⟨c₀.adjustToOrientation (-c₀.orientation), ?_⟩
      have h1 : f (c₀.adjustToOrientation (-c₀.orientation)) =
          f c₀ * c₀.det (c₀.adjustToOrientation (-c₀.orientation)) :=
        congrArg (fun g => g (c₀.adjustToOrientation (-c₀.orientation))) (f.eq_smul_basis_det c₀)
      rw [h1]
      refine mul_neg_of_pos_of_neg h (lt_of_le_of_ne (not_lt.1 fun h2 => ?_)
        (c₀.isUnit_det _).ne_zero)
      have h3 := (Basis.orientation_eq_iff_det_pos _ _).2 h2
      rw [c₀.orientation_adjustToOrientation] at h3
      exact Module.Ray.ne_neg_self _ h3
  refine ⟨c.orientation, fun h b hb => ?_⟩
  have h1 : f b = f c * c.det b := congrArg (fun g => g b) (f.eq_smul_basis_det c)
  have h2 := mul_neg_of_neg_of_pos hc ((Basis.orientation_eq_iff_det_pos c b).1 hb.symm)
  exact h1.trans_lt h2

/-- An orientation of three-space which, followed by a normal vector, is opposite to the complex one
is that of the boundary, with the normal vector first. -/
theorem isPositiveFrame_of_carriesOrientation
    {R : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))}
    {c : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ} (hc : ∀ i, c i = 1)
    {w : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))}
    (hw : ∀ (h : finrank ℝ (ℂ × ℂ) = 4) (b : Basis (Fin (finrank ℝ (ℂ × ℂ))) ℝ (ℂ × ℂ)),
      b.orientation = w → planeVolume (b ∘ finCongr h.symm) < 0)
    {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ} {n : ℂ × ℂ}
    (h : Manifold.CarriesOrientation (E := EuclideanSpace ℝ (Fin 3) × ℝ) (E' := ℂ × ℂ)
      (_root_.Orientation.prod R c.orientation) w (Manifold.normalExtension D n))
    {b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3))}
    (hb : b.orientation = R) : IsSteinFillable.IsPositiveFrame
      (Fin.cons n fun i => D (b (finCongr finrank_euclideanSpace_fin.symm i))) := by
  obtain ⟨A, hA, hAo⟩ := h
  have h4 : finrank ℝ (ℂ × ℂ) = 4 := by simp [finrank_prod, Complex.finrank_real_complex]
  let B : Basis (Fin (finrank ℝ (ℂ × ℂ))) ℝ (ℂ × ℂ) :=
    (((b.prod c).reindex (_root_.Orientation.finSumFinrankEquiv ℝ _ _)).map A).reindex
      (finCongr A.finrank_eq)
  have hB : B.orientation = w := by
    rw [Basis.orientation_reindex, Basis.orientation_map,
      ← _root_.Orientation.prod_basis_orientation, hb]
    exact hAo
  let v : Fin 4 → ℂ × ℂ :=
    Fin.cons n fun i : Fin 3 => D (b (finCongr finrank_euclideanSpace_fin.symm i))
  have hBs : ∀ s, B (finCongr A.finrank_eq (_root_.Orientation.finSumFinrankEquiv ℝ _ _ s)) =
      D (b.prod c s).1 + (b.prod c s).2 • n := fun s => by
    rw [← Manifold.normalExtension_apply, ← hA]
    simp [B]
  have hBv : B ∘ finCongr h4.symm = v ∘ finRotate 4 := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h1 : finCongr h4.symm (Fin.last 3) = finCongr A.finrank_eq
          (_root_.Orientation.finSumFinrankEquiv ℝ _ _ (Sum.inr ⟨0, by simp⟩)) :=
        Fin.ext (by simp [_root_.Orientation.finSumFinrankEquiv])
      rw [Function.comp_apply, h1, hBs, Function.comp_apply, finRotate_last]
      simp [v, hc]
    · have h1 : finCongr h4.symm j.castSucc = finCongr A.finrank_eq
          (_root_.Orientation.finSumFinrankEquiv ℝ _ _
            (Sum.inl (finCongr finrank_euclideanSpace_fin.symm j))) :=
        Fin.ext (by simp [_root_.Orientation.finSumFinrankEquiv])
      have h2 : finRotate 4 j.castSucc = j.succ := by fin_cases j <;> rfl
      rw [Function.comp_apply, h1, hBs, Function.comp_apply, h2]
      simp [v]
  have h1 := hw h4 B hB
  rw [hBv, AlternatingMap.map_perm, sign_finRotate] at h1
  refine (isPositiveFrame_iff_planeVolume v).2 ?_
  simpa [Units.smul_def] using h1

end RefinedNotions
