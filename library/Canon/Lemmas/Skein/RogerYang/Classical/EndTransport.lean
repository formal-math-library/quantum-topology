/-
The matrices of the strips of links.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.ArcReverse
import Canon.Lemmas.Skein.RogerYang.Classical.EndRow

/-!
# The matrices of the strips of links

A strip of a link over the punctured surface has its matrix.  When it has one end at a puncture
only the first row or the first column is nonzero, given by the row of the strip, and when it has
both ends at punctures only the entry `0 0`, the product of the rows of its two halves.  These
matrices change to the transpose when the strip is run backwards and multiply along a strip; the
trace of a knot and the entry `0 0` of an arc are its classical values.

## Main definitions and statements

* `Skein.RogerYang.Classical.linkStripMatrix`: the matrix of a strip of a link.
* `Skein.RogerYang.Classical.linkStripMatrix_reverse`, `linkStripMatrix_mul`: the laws.
* `Skein.RogerYang.Classical.trace_linkStripMatrix`: the value of a knot.
* `Skein.RogerYang.Classical.linkStripMatrix_arc`: the value of an arc.
-/

open scoped Manifold ContDiff MatrixGroups Matrix
open UpperHalfPlane Set Topology Teichmuller FundamentalGroup Skein.FrameSign
open Skein.RibbonSurgery (IsStrip)

noncomputable section

namespace Skein.RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {U : Type*} [TopologicalSpace U] {ι : U → Sbar} {j N : Sbar → EuclideanSpace ℝ (Fin 3)}
  {p : ℍ → U} {Γ : Subgroup SL(2, ℝ)} {h : Puncture ι → ℝ}

open scoped _root_.Classical in
/-- The matrix of a strip of a link. -/
def linkStripMatrix (E : ∀ v, EndModel ι j N p Γ v (h v)) (σ : Sbar → ℍ)
    (S : ℝ × ℝ → Sbar × ℝ) (ℓ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if (S (0, 0)).1 ∈ range ι then
    if (S (ℓ, 0)).1 ∈ range ι then stripMatrix ι j N p Γ σ S ℓ
    else Matrix.vecMulVec (endRow E σ (fun q => S (ℓ - q.1, q.2)) ℓ) ![1, 0]
  else
    if (S (ℓ, 0)).1 ∈ range ι then Matrix.vecMulVec ![1, 0] (endRow E σ S ℓ)
    else (endRow E σ S (ℓ / 2) ⬝ᵥ endRow E σ (fun q => S (ℓ - q.1, q.2)) (ℓ / 2)) •
      Matrix.vecMulVec ![1, 0] ![1, 0]

variable [IsManifold (𝓡 2) ∞ Sbar] {E : ∀ v, EndModel ι j N p Γ v (h v)} {σ : Sbar → ℍ}
  {S : ℝ × ℝ → Sbar × ℝ} {ℓ : ℝ}
  (hι : IsOpenEmbedding ι) (hΓ : IsSpinGroup ι j N p Γ) (hσ : IsLiftSection ι p σ)
  (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
  (hj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
  (hN : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
include hι hΓ hσ

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The matrix of a strip of a link depends on the rectangle alone. -/
theorem linkStripMatrix_congr {S' : ℝ × ℝ → Sbar × ℝ} (hS : IsLinkStrip ι S ℓ)
    (e : EqOn S S' (Icc 0 ℓ ×ˢ Icc (-1) 1)) :
    linkStripMatrix E σ S ℓ = linkStripMatrix E σ S' ℓ := by
  have hℓ : 0 ≤ ℓ := hS.isStrip.pos.le
  have e₀ : S' (0, 0) = S (0, 0) := (e (mk_zero_mem_rect (left_mem_Icc.2 hℓ))).symm
  have e₁ : S' (ℓ, 0) = S (ℓ, 0) := (e (mk_zero_mem_rect (right_mem_Icc.2 hℓ))).symm
  have er : EqOn (fun q => S (ℓ - q.1, q.2)) (fun q => S' (ℓ - q.1, q.2))
      (Icc 0 ℓ ×ˢ Icc (-1) 1) := fun q hq =>
    e ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, hq.2⟩
  have hh : Icc 0 (ℓ / 2) ×ˢ Icc (-1 : ℝ) 1 ⊆ Icc 0 ℓ ×ˢ Icc (-1) 1 :=
    prod_mono (Icc_subset_Icc_right (by linarith)) le_rfl
  by_cases h₀ : (S (0, 0)).1 ∈ range ι <;> by_cases h₁ : (S (ℓ, 0)).1 ∈ range ι <;>
    simp only [linkStripMatrix, e₀, e₁, h₀, h₁, if_true, if_false]
  · exact stripMatrix_congr hι hΓ.isUniformization hΓ.neg_one_notMem hσ hS.isStrip
      (hS.forall_mem h₀ h₁) e
  · rw [endRow_congr hℓ er]
  · rw [endRow_congr hℓ e]
  · rw [endRow_congr (by linarith) (e.mono hh), endRow_congr (by linarith) (er.mono hh)]

include hτ

/-- **A strip of a link run backwards has the transposed matrix.** -/
theorem linkStripMatrix_reverse (hS : IsLinkStrip ι S ℓ) :
    linkStripMatrix E σ (fun q => S (ℓ - q.1, q.2)) ℓ = (linkStripMatrix E σ S ℓ)ᵀ := by
  rw [linkStripMatrix, linkStripMatrix]
  dsimp only
  rw [sub_zero, sub_self, show (fun q : ℝ × ℝ => S (ℓ - (ℓ - q.1), q.2)) = S from
    funext fun q => by rw [sub_sub_cancel]]
  by_cases h₀ : (S (0, 0)).1 ∈ range ι <;> by_cases h₁ : (S (ℓ, 0)).1 ∈ range ι <;>
    simp only [h₀, h₁, if_true, if_false]
  · exact stripMatrix_reverse hι hΓ.isUniformization hΓ.neg_one_notMem hσ hτ hS.isStrip
      (hS.forall_mem h₀ h₁)
  · rw [Matrix.transpose_vecMulVec]
  · rw [Matrix.transpose_vecMulVec]
  · rw [Matrix.transpose_smul, Matrix.transpose_vecMulVec, dotProduct_comm]

/-- A strip read with a positive speed has the matrix of the strip. -/
theorem linkStripMatrix_scale (hS : IsLinkStrip ι S ℓ) {w ℓ' : ℝ} (hw : 0 < w)
    (hℓ : w * ℓ' = ℓ) :
    linkStripMatrix E σ (fun q => S (w * q.1, q.2)) ℓ' = linkStripMatrix E σ S ℓ := by
  have hrev : (fun q : ℝ × ℝ => S (w * (ℓ' - q.1), q.2)) =
      fun q => (fun q : ℝ × ℝ => S (ℓ - q.1, q.2)) (w * q.1, q.2) :=
    funext fun q => by simp only [mul_sub, hℓ]
  have h2 : w * (ℓ' / 2) = ℓ / 2 := by rw [← hℓ]; ring
  have hh : 0 < ℓ / 2 ∧ ℓ / 2 ≤ ℓ := ⟨half_pos hS.isStrip.pos, half_le_self hS.isStrip.pos.le⟩
  rw [linkStripMatrix, linkStripMatrix]
  dsimp only
  rw [mul_zero, hℓ, hrev]
  split_ifs with h₀ h₁
  · exact stripMatrix_scale hι hΓ.isUniformization hΓ.neg_one_notMem hσ hτ hw hℓ hS.isStrip
      (hS.forall_mem h₀ h₁)
  · rw [endRow_scale hτ hS.reverse hw hℓ]
  · rw [endRow_scale hτ hS hw hℓ]
  · rw [endRow_scale hτ (hS.restrict hh.1 hh.2) hw h2,
      endRow_scale hτ (hS.reverse.restrict hh.1 hh.2) hw h2]

include hj hN

/-- The product of the rows of the two parts of a strip between punctures does not depend on the
cut. -/
theorem endRow_dotProduct_eq (hS : IsLinkStrip ι S ℓ) {c c' : ℝ} (hc : c ∈ Ioo 0 ℓ)
    (hc' : c' ∈ Ioo 0 ℓ) :
    endRow E σ S c ⬝ᵥ endRow E σ (fun q => S (ℓ - q.1, q.2)) (ℓ - c) =
      endRow E σ S c' ⬝ᵥ endRow E σ (fun q => S (ℓ - q.1, q.2)) (ℓ - c') := by
  suffices H : ∀ c d, 0 < c → 0 < d → c + d < ℓ →
      endRow E σ S c ⬝ᵥ endRow E σ (fun q => S (ℓ - q.1, q.2)) (ℓ - c) =
        endRow E σ S (c + d) ⬝ᵥ endRow E σ (fun q => S (ℓ - q.1, q.2)) (ℓ - (c + d)) by
    rcases lt_trichotomy c c' with hlt | rfl | hlt
    · simpa using H c (c' - c) hc.1 (sub_pos.2 hlt) (by simpa using hc'.2)
    · rfl
    · simpa using (H c' (c - c') hc'.1 (sub_pos.2 hlt) (by simpa using hc.2)).symm
  intro c d hc hd hcd
  have hr : IsLinkStrip ι (fun q => S (ℓ - q.1, q.2)) (ℓ - (c + d) + d) :=
    hS.reverse.restrict (by linarith) (by linarith)
  have hcU := hS.core_mem c ⟨hc, by linarith⟩
  have hdU := hS.core_mem (c + d) ⟨by linarith, hcd⟩
  have hM : stripMatrix ι j N p Γ σ (fun q => S (ℓ - (ℓ - (c + d) + q.1), q.2)) d =
      (stripMatrix ι j N p Γ σ (fun q => S (c + q.1, q.2)) d)ᵀ := by
    have hT : IsLinkStrip ι (fun q => S (c + q.1, q.2)) d := hS.shift hc.le hd hcd.le
    rw [← stripMatrix_reverse hι hΓ.isUniformization hΓ.neg_one_notMem hσ hτ hT.isStrip
      (hT.forall_mem (by simpa using hcU) hdU)]
    exact congrArg (fun T => stripMatrix ι j N p Γ σ T d)
      (funext fun q => congrArg (fun x => S (x, q.2)) (by ring))
  have h1 := endRow_add (E := E) hι hΓ hσ hτ hj hN hc hd
    (hS.restrict (by linarith) hcd.le) hdU
  have h2 := endRow_add (E := E) hι hΓ hσ hτ hj hN (a := ℓ - (c + d)) (b := d) (by linarith) hd hr
    (by simpa [show ℓ - (ℓ - (c + d) + d) = c by ring] using hcU)
  simp only [hM] at h2
  rw [show ℓ - c = ℓ - (c + d) + d by ring, h1, h2, Matrix.vecMul_transpose,
    Matrix.dotProduct_mulVec]

/-- **The matrices multiply along a strip of a link.** -/
theorem linkStripMatrix_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hS : IsLinkStrip ι S (a + b)) :
    linkStripMatrix E σ S (a + b) =
      linkStripMatrix E σ S a * linkStripMatrix E σ (fun q => S (a + q.1, q.2)) b := by
  have haI : a ∈ Ioo 0 (a + b) := ⟨ha, by linarith⟩
  have haU := hS.core_mem a haI
  have hU := hΓ.isUniformization
  have hrev : (fun q : ℝ × ℝ => S (a + (b - q.1), q.2)) = fun q => S (a + b - q.1, q.2) :=
    funext fun q => by rw [add_sub_assoc]
  rw [linkStripMatrix, linkStripMatrix, linkStripMatrix]
  dsimp only
  rw [add_zero, hrev]
  by_cases h₀ : (S (0, 0)).1 ∈ range ι <;> by_cases h₁ : (S (a + b, 0)).1 ∈ range ι <;>
    simp only [h₀, h₁, haU, if_true, if_false]
  · exact stripMatrix_mul hι hU hΓ.neg_one_notMem hσ hτ ha hb hS.isStrip (hS.forall_mem h₀ h₁)
  · have hT : IsLinkStrip ι S a := hS.restrict ha (by linarith)
    have hM : stripMatrix ι j N p Γ σ (fun q => S (a + b - (b + q.1), q.2)) a =
        (stripMatrix ι j N p Γ σ S a)ᵀ := by
      rw [← stripMatrix_reverse hι hU hΓ.neg_one_notMem hσ hτ hT.isStrip (hT.forall_mem h₀ haU)]
      exact congrArg (fun T => stripMatrix ι j N p Γ σ T a)
        (funext fun q => congrArg (fun x => S (x, q.2)) (by ring))
    have h := endRow_add (E := E) hι hΓ hσ hτ hj hN hb ha
      (S := fun q => S (a + b - q.1, q.2)) (by rw [add_comm b a]; exact hS.reverse)
      (by simpa [add_comm b a] using h₀)
    simp only [hM] at h
    rw [add_comm b a] at h
    rw [h, Matrix.vecMul_transpose, Matrix.mul_vecMulVec]
  · rw [endRow_add hι hΓ hσ hτ hj hN ha hb hS h₁, Matrix.vecMulVec_mul]
  · have h := endRow_dotProduct_eq (E := E) hι hΓ hσ hτ hj hN hS
      (c := (a + b) / 2) (c' := a) ⟨by linarith, by linarith⟩ haI
    rw [sub_half, add_sub_cancel_left] at h
    rw [h, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]

omit hτ hj hN [IsManifold (𝓡 2) ∞ Sbar] in
/-- **The trace of a knot is its value.** -/
theorem trace_linkStripMatrix {n : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    (hc : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) c) (hV : ∀ i s, (c i (s, 0)).1 ∈ range ι) (i : Fin n) :
    (((linkStripMatrix E σ (c i) 1).trace : ℝ) : ℂ) = knotValue ι j N p Γ (c i) := by
  rw [linkStripMatrix, if_pos (hV i 0), if_pos (hV i 1)]
  exact (knotValue_eq_trace_stripMatrix hι hΓ.isUniformization hΓ.neg_one_notMem hσ hΓ hc hV
    i).symm

omit hι hΓ hσ hτ hj hN [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [TopologicalSpace U] [IsManifold (𝓡 2) ∞ Sbar] in
/-- The product of two turned vectors after one orthogonal correction is their determinant. -/
theorem dotProduct_halfTurn (F : Frame) (u w : ℝ × ℝ) :
    (![-u.2, u.1] ᵥ* (halfTurn F)ᵀ) ⬝ᵥ
      (![-w.2, w.1] ᵥ* (halfTurn F * !![0, 1; -1, 0])ᵀ) = vecDet u w := by
  rw [Matrix.transpose_mul, ← Matrix.vecMul_vecMul,
    Matrix.vecMul_transpose (halfTurn F) (Matrix.vecMul _ _), Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, transpose_halfTurn_mul_self, Matrix.vecMul_one]
  simp [Matrix.vecMul, dotProduct, vecDet, Fin.sum_univ_two]
  ring

/-- **The entry of an arc is its value.** -/
theorem linkStripMatrix_arc [T2Space Sbar] (hfin : (range ι)ᶜ.Finite) {β : ℝ × ℝ → Sbar × ℝ}
    (hβ : IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => β)) :
    ((linkStripMatrix E σ β 1 0 0 : ℝ) : ℂ) = arcBandValue E β := by
  obtain ⟨-, -, hs, himm, -⟩ := id hβ
  have hS : IsLinkStrip ι β 1 := by
    refine ⟨⟨one_pos, hs 0, himm 0, mapsTo_univ _ _, fun x _ t _ h => ?_⟩, fun x hx => ?_⟩
    · simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
    · by_contra hn
      rcases (core_fst_mem_iff hβ (Ioo_subset_Icc_self hx)).1 hn with e | e
      · exact hx.1.ne' e
      · exact hx.2.ne e
  have h₀ : (β (0, 0)).1 ∉ range ι :=
    (core_fst_mem_iff hβ (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl)
  have h₁ : (β (1, 0)).1 ∉ range ι :=
    (core_fst_mem_iff hβ (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)
  have hB : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => β q.2) (univ ×ˢ bandRect) :=
    (hs 0).comp (f := fun q : ℝ × ℝ × ℝ => q.2) contDiff_snd.contMDiff.contMDiffOn
      fun q hq => hq.2
  obtain ⟨v₀, v₁, θ₀, θ₁, M₀, M₁, -, -, -, -, H⟩ :=
    exists_isArcData_family (E := E) hι.isEmbedding hfin hΓ (B := fun _ => β) hB fun _ _ => hβ
  obtain ⟨e₀, e₁, ⟨α, hα, hp, g₀, g₁⟩, -, hF₁⟩ := H 0 (left_mem_Icc.2 zero_le_one)
  -- the lift through the chosen lift of the middle
  have hU := hΓ.isUniformization
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨w, hw⟩ := hS.core_mem _ hm
  obtain ⟨g, hg, hge⟩ := (hU.2.2.2 (σ (β (1 / 2, 0)).1) (α (1 / 2))).1 (hι.injective (by
    rw [hp _ hm, ← hw, hσ w]))
  have hg' := Γ.inv_mem hg
  have hsub : Ioc (0 : ℝ) (1 / 2) ⊆ Ioo 0 1 := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hsub' : MapsTo (fun x : ℝ => 1 - x) (Ioc 0 (1 / 2)) (Ioo 0 1) := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hs₀ : stripSlope β (1 / 2) = endSlope β 0 := by
    have h := stripSlope_scale hS.isStrip one_pos (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    simp only [one_mul, Prod.mk.eta] at h
    exact h
  have hs₁ : stripSlope (fun q => β (1 - q.1, q.2)) (1 / 2) = -endSlope β 1 := by
    have h := stripVelocity_affine (c := 1) (w := -1) (ℓ' := 1 / 2) hS.isStrip (by norm_num)
      (fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩)
      (left_mem_Icc.2 (by norm_num : (0 : ℝ) ≤ 1 / 2))
    simp only [mul_zero, add_zero, neg_one_mul, ← sub_eq_add_neg] at h
    rw [stripSlope, h, neg_one_smul, Prod.fst_neg, Prod.snd_neg, norm_neg, neg_div]
    rfl
  have hu₀ : IsEndData E σ β (1 / 2) (mobVec g⁻¹
      (((punctureSign j N v₀.1 (E v₀).coord (θ₀ 0 + 0) (endSlope β 0) : ℤˣ) : ℤ) •
        mobVec M₀ (E v₀).vec)) :=
    ⟨fun x => g⁻¹ • α x, v₀, e₀, (continuous_const_smul _).comp_continuousOn (hα.mono hsub),
      fun x hx => by rw [hU.apply_smul hg', hp x (hsub hx)],
      by simp only [← hge, inv_smul_smul],
      hs₀ ▸ (g₀ 0 _).smul hg' one_half_pos fun _ _ => rfl⟩
  have hu₁ : IsEndData E σ (fun q => β (1 - q.1, q.2)) (1 / 2) (mobVec g⁻¹
      (((punctureSign j N v₁.1 (E v₁).coord (θ₁ 0 + 0) (-endSlope β 1) : ℤˣ) : ℤ) •
        mobVec M₁ (E v₁).vec)) :=
    ⟨fun x => g⁻¹ • α (1 - x), v₁, by simpa using e₁,
      (continuous_const_smul _).comp_continuousOn
        (hα.comp (Continuous.continuousOn (by fun_prop)) hsub'),
      fun x hx => by rw [hU.apply_smul hg', hp _ (hsub' hx)],
      by norm_num [← hge], hs₁ ▸ (g₁ 0 _).smul hg' one_half_pos fun _ _ => rfl⟩
  have hd : IsArcData E β (mobVec g⁻¹
      (((punctureSign j N v₀.1 (E v₀).coord (θ₀ 0 + 0) (endSlope β 0) : ℤˣ) : ℤ) •
        mobVec M₀ (E v₀).vec), mobVec g⁻¹
      (((punctureSign j N v₁.1 (E v₁).coord (θ₁ 0 + Real.pi) (endSlope β 1) : ℤˣ) : ℤ) •
        mobVec M₁ (E v₁).vec)) :=
    ⟨fun x => g⁻¹ • α x, v₀, v₁, e₀, e₁, (continuous_const_smul _).comp_continuousOn hα,
      fun x hx => by rw [hU.apply_smul hg', hp x hx],
      (g₀ 0 _).smul hg' one_half_pos fun _ _ => rfl,
      (g₁ Real.pi _).smul hg' one_half_pos fun _ _ => rfl⟩
  -- the frames
  set F : ℝ → Frame := stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) β 1
  have hFc : ContinuousOn F (Icc 0 1) := continuousOn_stripFrame hτ hS.isStrip
  have hG₀ : EqOn (stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) β
      (1 / 2)) F (uIcc 0 (1 / 2)) :=
    fun x hx => by
      have h := stripFrame_affine hτ hS.isStrip one_pos (show (0 : ℝ) < 1 / 2 by norm_num)
        (c := 0) (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)
        (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸ hx)
      simp only [zero_add, one_mul, Prod.mk.eta] at h
      exact h
  have hmap : ∀ y ∈ Icc (0 : ℝ) (1 / 2), 1 + -1 * y ∈ Icc (0 : ℝ) 1 := fun y hy =>
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hG₁ : EqOn (stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N)
      (fun q => β (1 - q.1, q.2)) (1 / 2))
      ((fun x => rot (F x) 0 2 (by decide) Real.pi) ∘ (1 + -1 * ·)) (uIcc 0 (1 / 2)) :=
    fun x hx => by
      have h := stripFrame_affine_neg hτ hS.isStrip neg_one_lt_zero (by norm_num) hmap
        (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸ hx)
      simp only [neg_one_mul, ← sub_eq_add_neg] at h ⊢
      exact h
  have hrc : ContinuousOn (fun x => rot (F x) 0 2 (by decide) Real.pi) (Icc 0 1) :=
    hFc.mul continuousOn_const
  have hseg : seg ((fun x => rot (F x) 0 2 (by decide) Real.pi) ∘ (1 + -1 * ·)) 0 (1 / 2) =
      seg F (1 / 2) 1 * halfTurnSign (F 1) * halfTurnSign (F (1 / 2)) := by
    rw [seg, segValue_comp ordConnected_Icc hrc (by fun_prop)
      (fun x hx => hmap x (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸ hx)),
      mul_zero, add_zero, show (1 : ℝ) + -1 * (1 / 2) = 1 / 2 by norm_num, ← seg,
      seg_rot_right (hFc.mono (by rw [uIcc_of_ge (by norm_num)]; gcongr; norm_num)) 0 2 _ Real.pi,
      seg_symm]
    rfl
  have hsign : punctureSign j N v₁.1 (E v₁).coord (θ₁ 0 + Real.pi) (endSlope β 1) =
      halfTurnSign (F 1) * punctureSign j N v₁.1 (E v₁).coord (θ₁ 0 + 0) (-endSlope β 1) := by
    rw [show F 1 = _ from hF₁, punctureFrame_add_pi (hj _) (hN _), halfTurnSign_rot,
      punctureSign_add_pi (hj _) (hN _) (E v₁).coord_pos, add_zero, neg_mul]
  have hprod : seg F 0 (1 / 2) * seg F (1 / 2) 1 = seg F 0 1 :=
    segValue_mul_segValue ordConnected_Icc hFc (left_mem_Icc.2 zero_le_one)
      (Ioo_subset_Icc_self hm) (right_mem_Icc.2 zero_le_one)
  have key := dotProduct_halfTurn (F (1 / 2))
  rw [linkStripMatrix, if_neg h₀, if_neg h₁, Matrix.smul_apply, Matrix.vecMulVec_apply,
    arcBandValue_eq hΓ hι.injective hj hN hd]
  change _ = (((seg F 0 1 : ℤˣ) : ℤ) : ℂ) * _
  have hc₀ : seg (stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) β (1 / 2))
      0 (1 / 2) = seg F 0 (1 / 2) := segValue_congr hG₀
  have hc₁ : seg (stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N)
      (fun q => β (1 - q.1, q.2)) (1 / 2)) 0 (1 / 2) =
      seg F (1 / 2) 1 * halfTurnSign (F 1) * halfTurnSign (F (1 / 2)) :=
    (segValue_congr hG₁).trans hseg
  simp only [endRow]
  rw [endVec_eq hΓ hι.injective hj hN one_half_pos hu₀,
    endVec_eq hΓ hι.injective hj hN one_half_pos hu₁, hc₀, hc₁, hG₀ right_mem_uIcc,
    hG₁ right_mem_uIcc, hsign, ← hprod]
  simp only [Function.comp_apply, show (1 : ℝ) + -1 * (1 / 2) = 1 / 2 by norm_num, halfTurn_rot,
    Matrix.transpose_smul, Matrix.vecMul_smul, smul_dotProduct, dotProduct_smul, key,
    Matrix.cons_val_zero, smul_eq_mul, mul_one, Units.val_mul, Int.cast_mul, mul_smul]
  generalize halfTurnSign (F 1) = a
  generalize halfTurnSign (F (1 / 2)) = b
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp [mobVec_neg, vecDet] <;> ring

end Skein.RogerYang.Classical

end
