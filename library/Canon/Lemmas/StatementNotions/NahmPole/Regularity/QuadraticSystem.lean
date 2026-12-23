/-
Quadratic systems at the boundary with a part given algebraically.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.Bootstrap
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.NormalDerivatives

/-!
# Quadratic systems at the boundary

Let `g = y (∑ⱼ P_j ∂ⱼ U + R U + B (U, U)) + f` with coefficients smooth up to the boundary, and let
`U` satisfy `y ∂_y (π U) + A (π U) = L g` and `U - π U = T g`, where `T P_j` sees only `π U`.  If
the derivatives of `U` along the boundary are `O(y ^ σ)` with `σ > -1`, then `U` is conormal and
has expansions to every order.

## Main definitions

* `KapustinWitten.systemSource`: the source `g`.
* `KapustinWitten.IsQuadraticSystem`: the hypotheses on the system.

## Main results

* `KapustinWitten.IsQuadraticSystem.isConormal`: conormality.
* `KapustinWitten.IsQuadraticSystem.hasFullExpansion`: the expansions.
-/

open Set Filter Topology Polynomial
open scoped ContDiff

noncomputable section

namespace KapustinWitten

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ} {a δ σ : ℝ} {W : Set Coord}

/-- The conormal derivative of a bilinear image. -/
theorem conormalDeriv_bilinear (B : E →L[ℝ] F →L[ℝ] H) {f : Coord → E} {g : Coord → F} {z : Coord}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) (μ : Fin 4) :
    conormalDeriv [μ] (fun w => B (f w) (g w)) z =
      B (conormalDeriv [μ] f z) (g z) + B (f z) (conormalDeriv [μ] g z) := by
  have hB := B.hasFDerivAt_of_bilinear (hf.differentiableAt (by simp)).hasFDerivAt
    (hg.differentiableAt (by simp)).hasFDerivAt
  by_cases hμ : μ = 3 <;> simp [conormalDeriv, hμ, hB.fderiv, add_comm]

/-- The conormal derivative of an application. -/
theorem conormalDeriv_apply {f : Coord → E →L[ℝ] F} {g : Coord → E} {z : Coord}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) (μ : Fin 4) :
    conormalDeriv [μ] (fun w => f w (g w)) z =
      conormalDeriv [μ] f z (g z) + f z (conormalDeriv [μ] g z) :=
  conormalDeriv_bilinear (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) hf hg μ

/-- **Solutions of `X = K + T X`** with a decaying `T` have the bounds of `K`. -/
theorem IsConormalUpTo.of_fixed_point (hW : IsOpen W) (hδ : 0 < δ) {T : Coord → E →L[ℝ] E}
    {K X : Coord → E} (hT : IsConormalUpTo n δ W T) (hK : IsConormalUpTo n a W K)
    (hX : ∀ z ∈ W ∩ upperPart, ContDiffAt ℝ ∞ X z)
    (he : EqOn X (fun z => K z + T z (X z)) (W ∩ upperPart)) : IsConormalUpTo n a W X := by
  have hO := hW.inter isOpen_upperPart
  induction n generalizing K X with
  | zero =>
    refine ⟨hX, fun l hl Q hQ hQW => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    simp only [conormalDeriv]
    obtain ⟨C, hC⟩ := hK.2 [] le_rfl Q hQ hQW
    obtain ⟨D, hD⟩ := hT.2 [] le_rfl Q hQ hQW
    simp only [conormalDeriv] at hC hD
    obtain ⟨η, hη, hη'⟩ : ∃ η > (0 : ℝ), max D 0 * η ^ δ ≤ 1 / 2 := by
      have h0 : (0 : ℝ) < max D 0 + 1 := by positivity
      refine ⟨(1 / (2 * (max D 0 + 1))) ^ δ⁻¹, by positivity, ?_⟩
      rw [Real.rpow_inv_rpow (by positivity) hδ.ne', mul_one_div, div_le_div_iff₀ (by positivity)
        two_pos]
      linarith
    have hfar : IsCompact (Q ∩ {z : Coord | η ≤ z 3}) :=
      hQ.inter_right (isClosed_le continuous_const (continuous_apply 3))
    obtain ⟨M, hM⟩ := hfar.exists_bound_of_continuousOn
      (f := fun z => ‖X z‖ * z 3 ^ (-a)) (continuousOn_of_forall_continuousAt fun z hz =>
        (hX z ⟨hQW hz.1, hη.trans_le hz.2⟩).continuousAt.norm.mul
          ((continuous_apply 3).continuousAt.rpow_const
            (Or.inl (hη.trans_le hz.2 : (0 : ℝ) < z 3).ne')))
    refine ⟨max (2 * C) M, fun z hz => ?_⟩
    have hy : 0 < z 3 := hz.2
    rcases le_or_gt η (z 3) with hle | hlt
    · have h := (le_abs_self _).trans (hM z ⟨hz.1, hle⟩)
      rw [Real.rpow_neg hy.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hy _)] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hy.le _))
    · have hsmall : ‖T z‖ ≤ 1 / 2 :=
        (hD z hz).trans ((mul_le_mul (le_max_left _ 0) (Real.rpow_le_rpow hy.le hlt.le hδ.le)
          (Real.rpow_nonneg hy.le _) (le_max_right _ _)).trans hη')
      have h1 : ‖X z‖ ≤ C * z 3 ^ a + 1 / 2 * ‖X z‖ := by
        conv_lhs => rw [he ⟨hQW hz.1, hz.2⟩]
        exact (norm_add_le _ _).trans (add_le_add (hC z hz)
          (((T z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))))
      refine le_trans (b := 2 * C * z 3 ^ a) (by linarith)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hy.le _))
  | succ n ih =>
    have hXn := ih (hT.of_le n.le_succ) (hK.of_le n.le_succ) hX he
    refine isConormalUpTo_succ.2 ⟨hXn.of_le n.zero_le, fun μ => ?_⟩
    refine ih (hT.of_le n.le_succ)
      ((hK.deriv μ).add hW ((IsConormalUpTo.bilinear hW (ContinuousLinearMap.id ℝ (E →L[ℝ] E))
        (hT.deriv μ) hXn).mono (show a ≤ δ + a by linarith)))
      (fun z hz => contDiffAt_conormalDeriv (hX z hz) _) fun z hz => ?_
    rw [conormalDeriv_congr hO he [μ] hz, conormalDeriv_add hO hK.1 (fun w hw => ?_) [μ] hz]
    · simp [conormalDeriv_apply (hT.1 z hz) (hX z hz), add_assoc]
    · exact (hT.1 w hw).clm_apply (hX w hw)

/-- Solutions of `X = K + T X` along the boundary. -/
theorem IsTangentialUpTo.of_fixed_point (hW : IsOpen W) (hδ : 0 < δ) {T : Coord → E →L[ℝ] E}
    {K X : Coord → E} (hT : IsTangentialUpTo n δ W T) (hK : IsTangentialUpTo n a W K)
    (hX : ∀ z ∈ W ∩ upperPart, ContDiffAt ℝ ∞ X z)
    (he : EqOn X (fun z => K z + T z (X z)) (W ∩ upperPart)) : IsTangentialUpTo n a W X := by
  have hO := hW.inter isOpen_upperPart
  suffices h : ∀ (m : ℕ) (K X : Coord → E),
      (∀ l : List (Fin 3), l.length ≤ m →
        IsConormalUpTo n a W (conormalDeriv (l.map Fin.castSucc) K)) →
      (∀ z ∈ W ∩ upperPart, ContDiffAt ℝ ∞ X z) →
      EqOn X (fun z => K z + T z (X z)) (W ∩ upperPart) →
      ∀ l : List (Fin 3), l.length ≤ m →
        IsConormalUpTo n a W (conormalDeriv (l.map Fin.castSucc) X) from
    fun l => h l.length K X (fun l' _ => hK l') hX he l le_rfl
  intro m
  induction m with
  | zero =>
    intro K X hK hX he l hl
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    exact IsConormalUpTo.of_fixed_point hW hδ (hT []) (hK [] le_rfl) hX he
  | succ m ih =>
    intro K X hK hX he l hl
    have hXm := ih K X (fun l' h => hK l' (h.trans m.le_succ)) hX he
    rcases List.eq_nil_or_concat l with rfl | ⟨l', j, rfl⟩
    · exact hXm [] m.zero_le
    simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hl
    simp only [List.concat_eq_append, List.map_append, List.map_cons, List.map_nil,
      conormalDeriv_append]
    refine ih (fun z => conormalDeriv [j.castSucc] K z +
      conormalDeriv [j.castSucc] T z (X z)) _ (fun l'' h => ?_)
      (fun z hz => contDiffAt_conormalDeriv (hX z hz) _) (fun z hz => ?_) l' (by omega)
    · have h1 := hK (l'' ++ [j]) (by simp; omega)
      simp only [List.map_append, List.map_cons, List.map_nil, conormalDeriv_append] at h1
      have h2 := IsTangentialUpTo.bilinear_of_length hW (ContinuousLinearMap.id ℝ (E →L[ℝ] E))
        (fun k _ => hT.deriv j k) hXm l'' h
      refine (h1.add hW (h2.mono (show a ≤ δ + a by linarith))).congr hW fun z hz => ?_
      rw [conormalDeriv_add hO (fun w hw => ?_) (fun w hw => ?_) _ hz]
      · rfl
      · exact contDiffAt_conormalDeriv ((hK [] (Nat.zero_le _)).1 w hw) _
      · exact (contDiffAt_conormalDeriv ((hT []).1 w hw) _).clm_apply (hX w hw)
    · rw [conormalDeriv_congr hO he [j.castSucc] hz,
        conormalDeriv_add hO (f := K) (fun w hw => (hK [] (Nat.zero_le _)).1 w hw)
          (fun w hw => ?_) _ hz]
      · simp only []
        rw [conormalDeriv_apply (f := T) ((hT []).1 z hz) (hX z hz), add_assoc]
      · exact ((hT []).1 w hw).clm_apply (hX w hw)

/-- The source of a quadratic system. -/
def systemSource (P : Fin 3 → Coord → H →L[ℝ] H) (R : Coord → H →L[ℝ] H)
    (B : Coord → H →L[ℝ] H →L[ℝ] H) (f U : Coord → H) (z : Coord) : H :=
  z 3 • (∑ j, P j z (conormalDeriv [j.castSucc] U z) + R z (U z) + B z (U z) (U z)) + f z

/-- A solution of a quadratic system: `π U` has a constant residue `A`, and the rest of `U` is
algebraic and sees the derivatives along the boundary of `π U` only. -/
structure IsQuadraticSystem (W : Set Coord) (S : Finset ℝ) (A π L T : H →L[ℝ] H)
    (P : Fin 3 → Coord → H →L[ℝ] H) (R : Coord → H →L[ℝ] H) (B : Coord → H →L[ℝ] H →L[ℝ] H)
    (f U : Coord → H) : Prop where
  isOpen : IsOpen W
  roots : S.Nonempty
  annihilated : aeval A (Lagrange.nodal S id) = 0
  smooth : ∀ z ∈ W ∩ upperPart, ContDiffAt ℝ ∞ U z
  symbols : ∀ j, ContDiffOn ℝ ∞ (P j) (W ∩ closedUpperPart)
  linear : ContDiffOn ℝ ∞ R (W ∩ closedUpperPart)
  quadratic : ContDiffOn ℝ ∞ B (W ∩ closedUpperPart)
  inhomogeneous : ContDiffOn ℝ ∞ f (W ∩ closedUpperPart)
  evolution : ∀ z ∈ W ∩ upperPart,
    conormalDeriv [3] (fun w => π (U w)) z + A (π (U z)) = L (systemSource P R B f U z)
  algebraic : ∀ z ∈ W ∩ upperPart, U z - π (U z) = T (systemSource P R B f U z)
  triangular : ∀ j z v, T (P j z (v - π v)) = 0

namespace IsQuadraticSystem

variable {S : Finset ℝ} {A π L T : H →L[ℝ] H} {P : Fin 3 → Coord → H →L[ℝ] H}
  {R : Coord → H →L[ℝ] H} {B : Coord → H →L[ℝ] H →L[ℝ] H} {f U : Coord → H}

/-- The source is smooth where `y > 0`. -/
theorem contDiffAt_source (h : IsQuadraticSystem W S A π L T P R B f U) {z : Coord}
    (hz : z ∈ W ∩ upperPart) : ContDiffAt ℝ ∞ (systemSource P R B f U) z := by
  have hc : ∀ {G : Type _} [NormedAddCommGroup G] [NormedSpace ℝ G] {k : Coord → G},
      ContDiffOn ℝ ∞ k (W ∩ closedUpperPart) → ContDiffAt ℝ ∞ k z :=
    fun hk => contDiffAt_of_contDiffOn_closedUpperPart h.isOpen hk hz
  have hU := h.smooth z hz
  exact ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt.smul (((ContDiffAt.sum fun j _ =>
    (hc (h.symbols j)).clm_apply (contDiffAt_conormalDeriv hU _)).add
      ((hc h.linear).clm_apply hU)).add (((hc h.quadratic).clm_apply hU).clm_apply hU))).add
    (hc h.inhomogeneous)

/-- **Conormality.** -/
theorem isConormal (h : IsQuadraticSystem W S A π L T P R B f U) (hσ : -1 < σ) (hσ0 : σ ≤ 0)
    (hU : IsTangentialUpTo 0 σ W U) : IsConormal σ W U := by
  have hW := h.isOpen
  have hO := hW.inter isOpen_upperPart
  refine isConormal_of_normal_step hW hU fun n hn => ?_
  have hP : ∀ j, IsConormal 0 W (P j) := fun j => isConormal_of_contDiffOn hW (h.symbols j)
  have hR := isConormal_of_contDiffOn hW h.linear
  have hB := isConormal_of_contDiffOn hW h.quadratic
  have hf := isConormal_of_contDiffOn hW h.inhomogeneous
  have app : ∀ {c d : ℝ} {p : Coord → H →L[ℝ] H} {v : Coord → H},
      IsTangentialUpTo n c W p → IsTangentialUpTo n d W v →
        IsTangentialUpTo n (c + d) W fun z => p z (v z) :=
    fun hp hv => hp.bilinear hW (ContinuousLinearMap.id ℝ (H →L[ℝ] H)) hv
  have app₂ : ∀ {q : Coord → H →L[ℝ] H →L[ℝ] H}, IsConormal 0 W q →
      IsTangentialUpTo n σ W fun z => q z (U z) := fun hq =>
    ((hq.isTangentialUpTo n).bilinear hW (ContinuousLinearMap.id ℝ (H →L[ℝ] H →L[ℝ] H)) hn).mono
      (zero_add σ).ge
  -- the sums in the source and in its derivative
  have body : ∀ {p : Fin 3 → Coord → H →L[ℝ] H} {r : Coord → H →L[ℝ] H}
      {q : Coord → H →L[ℝ] H →L[ℝ] H}, (∀ j, IsConormal 0 W (p j)) → IsConormal 0 W r →
      IsConormal 0 W q → IsTangentialUpTo n (σ + σ) W fun z =>
        ∑ j, p j z (conormalDeriv [j.castSucc] U z) + r z (U z) + q z (U z) (U z) :=
    fun hp hr hq => ((IsTangentialUpTo.sum hW _ fun j _ =>
      (app ((hp j).isTangentialUpTo n) (hn.deriv j)).mono (by linarith)).add hW
      ((app (hr.isTangentialUpTo n) hn).mono (by linarith))).add hW (app (app₂ hq) hn)
  set g := systemSource P R B f U
  have hg : IsTangentialUpTo n σ W g :=
    (((body hP hR hB).height_smul hW).mono (by linarith)).add hW
      ((hf.isTangentialUpTo n).mono hσ0)
  set V := fun z => L (g z) - A (π (U z))
  have hV : IsTangentialUpTo n σ W V :=
    ((hg.clm hW L).add hW ((hn.clm hW π).clm hW (-A))).congr hW fun z _ => by
      simp [V, sub_eq_add_neg]
  set Y := conormalDeriv [3] U
  have hYs : ∀ z ∈ W ∩ upperPart, ContDiffAt ℝ ∞ Y z :=
    fun z hz => contDiffAt_conormalDeriv (h.smooth z hz) _
  have hπY : EqOn (fun z => π (Y z)) V (W ∩ upperPart) := fun z hz => by
    rw [← conormalDeriv_clm hO h.smooth π [3] hz]
    exact eq_sub_of_add_eq (h.evolution z hz)
  -- `y ∂_y U` solves a linear relation with decaying coefficient
  set K := fun z => V z + T (g z - f z + conormalDeriv [3] f z +
    z 3 • ((∑ j, conormalDeriv [3] (P j) z (conormalDeriv [j.castSucc] U z) +
      conormalDeriv [3] R z (U z) + conormalDeriv [3] B z (U z) (U z)) +
      ∑ j, P j z (conormalDeriv [j.castSucc] V z)))
  set Q := fun z => (z 3) • T.comp (R z + (B z).flip (U z) + B z (U z))
  refine IsTangentialUpTo.of_fixed_point hW (show (0 : ℝ) < 1 + σ by linarith) (T := Q) (K := K)
    ?_ ?_ hYs fun z hz => ?_
  · have hflip : IsConormal 0 W fun z => (B z).flip :=
      hB.clm hW (ContinuousLinearMap.flipₗᵢ ℝ H H H).toContinuousLinearEquiv.toContinuousLinearMap
    exact ((((hR.isTangentialUpTo n).mono hσ0).add hW (app₂ hflip)).add hW (app₂ hB)).clm hW
      (ContinuousLinearMap.compL ℝ H H H T) |>.height_smul hW
  · have k1 : IsTangentialUpTo n σ W fun z => -f z :=
      (((hf.isTangentialUpTo n).mono hσ0).clm hW (-ContinuousLinearMap.id ℝ H)).congr hW
        fun z _ => by simp
    have k2 : IsTangentialUpTo n σ W (conormalDeriv [3] f) :=
      ((hf.deriv 3).isTangentialUpTo n).mono hσ0
    have k3 := (((body (fun j => (hP j).deriv 3) (hR.deriv 3) (hB.deriv 3)).add hW
      (IsTangentialUpTo.sum hW Finset.univ fun j _ =>
        (app ((hP j).isTangentialUpTo n) (hV.deriv j)).mono (show σ + σ ≤ 0 + σ by linarith))
      ).height_smul hW).mono (show σ ≤ 1 + (σ + σ) by linarith)
    refine (hV.add hW ((((hg.add hW k1).add hW k2).add hW k3).clm hW T)).congr hW fun z _ => ?_
    simp only [K, sub_eq_add_neg]
  -- the relation
  have hU' := h.smooth z hz
  have hc : ∀ {G : Type _} [NormedAddCommGroup G] [NormedSpace ℝ G] {k : Coord → G},
      ContDiffOn ℝ ∞ k (W ∩ closedUpperPart) → ContDiffAt ℝ ∞ k z :=
    fun hk => contDiffAt_of_contDiffOn_closedUpperPart hW hk hz
  have hj : ∀ j : Fin 3, conormalDeriv [3] (conormalDeriv [j.castSucc] U) z =
      conormalDeriv [j.castSucc] Y z := fun j =>
    conormalDeriv_normal_comm hO h.smooth [j] hz
  have hD : conormalDeriv [3] g z = g z - f z + conormalDeriv [3] f z +
      z 3 • ((∑ j, conormalDeriv [3] (P j) z (conormalDeriv [j.castSucc] U z) +
        conormalDeriv [3] R z (U z) + conormalDeriv [3] B z (U z) (U z)) +
        ∑ j, P j z (conormalDeriv [j.castSucc] Y z)) +
      z 3 • (R z (Y z) + B z (Y z) (U z) + B z (U z) (Y z)) := by
    have h1 : ∀ j, ContDiffAt ℝ ∞ (fun w => P j w (conormalDeriv [j.castSucc] U w)) z :=
      fun j => (hc (h.symbols j)).clm_apply (contDiffAt_conormalDeriv hU' _)
    have h2 : ContDiffAt ℝ ∞ (fun w => R w (U w)) z := (hc h.linear).clm_apply hU'
    have h3 : ContDiffAt ℝ ∞ (fun w => B w (U w)) z := (hc h.quadratic).clm_apply hU'
    have hq := h3.clm_apply hU'
    have hs : ContDiffAt ℝ ∞ (fun w => ∑ j, P j w (conormalDeriv [j.castSucc] U w)) z :=
      ContDiffAt.sum fun j _ => h1 j
    have e1 : ∀ {F₁ F₂ : Coord → H}, ContDiffAt ℝ ∞ F₁ z → ContDiffAt ℝ ∞ F₂ z →
        conormalDeriv [3] (fun w => F₁ w + F₂ w) z =
          conormalDeriv [3] F₁ z + conormalDeriv [3] F₂ z := fun k1 k2 => by
      simp [conormalDeriv, fderiv_fun_add (k1.differentiableAt (by simp))
        (k2.differentiableAt (by simp))]
    have e2 : ∀ {F : Fin 3 → Coord → H}, (∀ j, ContDiffAt ℝ ∞ (F j) z) →
        conormalDeriv [3] (fun w => ∑ j, F j w) z = ∑ j, conormalDeriv [3] (F j) z := fun k => by
      simp [conormalDeriv, fderiv_fun_sum fun j _ => (k j).differentiableAt (by simp),
        Finset.smul_sum]
    have e3 : ∀ {F : Coord → H}, ContDiffAt ℝ ∞ F z →
        conormalDeriv [3] (fun w => w 3 • F w) z = z 3 • F z + z 3 • conormalDeriv [3] F z :=
      fun k => by
      simp [conormalDeriv, fderiv_fun_smul (hasFDerivAt_apply (3 : Fin 4) z).differentiableAt
        (k.differentiableAt (by simp)), (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ)
          (3 : Fin 4) z).fderiv, smul_add, smul_smul, add_comm]
    have hb := conormalDeriv_apply h3 hU' 3
    rw [conormalDeriv_apply (hc h.quadratic) hU' 3] at hb
    have hb' : conormalDeriv [3] (fun w => ∑ j, P j w (conormalDeriv [j.castSucc] U w) +
        R w (U w) + B w (U w) (U w)) z =
        (∑ j, (conormalDeriv [3] (P j) z (conormalDeriv [j.castSucc] U z) +
          P j z (conormalDeriv [j.castSucc] Y z))) +
        (conormalDeriv [3] R z (U z) + R z (Y z)) +
        (conormalDeriv [3] B z (U z) (U z) + B z (Y z) (U z) + B z (U z) (Y z)) := by
      rw [e1 (hs.add h2) hq, e1 hs h2, hb, conormalDeriv_apply (hc h.linear) hU' 3, e2 h1]
      simp only [conormalDeriv_apply (hc (h.symbols _)) (contDiffAt_conormalDeriv hU' _) 3, hj,
        add_apply]
      rfl
    have hfst : conormalDeriv [3] g z = z 3 • (∑ j, P j z (conormalDeriv [j.castSucc] U z) +
        R z (U z) + B z (U z) (U z)) + z 3 • conormalDeriv [3] (fun w =>
          ∑ j, P j w (conormalDeriv [j.castSucc] U w) + R w (U w) + B w (U w) (U w)) z +
        conormalDeriv [3] f z :=
      (e1 (F₁ := fun w => w 3 • (∑ j, P j w (conormalDeriv [j.castSucc] U w) + R w (U w) +
          B w (U w) (U w)))
        ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt.smul ((hs.add h2).add hq))
        (hc h.inhomogeneous)).trans (by rw [e3 ((hs.add h2).add hq)])
    rw [hfst, hb', Finset.sum_add_distrib]
    simp only [g, systemSource, smul_add]
    abel
  have halg : Y z - π (Y z) = T (conormalDeriv [3] g z) := by
    have he := conormalDeriv_congr hO (f := fun w => U w - π (U w)) (g := fun w => T (g w))
      h.algebraic [3] hz
    replace he := he.trans
      (conormalDeriv_clm hO (fun w hw => h.contDiffAt_source hw) T [3] hz)
    simp only at he
    rw [← he, show π (Y z) = conormalDeriv [3] (fun w => π (U w)) z from
      (conormalDeriv_clm hO h.smooth π [3] hz).symm]
    simp [conormalDeriv, Y, fderiv_fun_sub (f := U) (g := fun w => π (U w))
      (hU'.differentiableAt (by simp))
      ((π.contDiff.contDiffAt.comp z hU').differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)),
      smul_sub]
  have hπj : ∀ j, T (P j z (conormalDeriv [j.castSucc] Y z)) =
      T (P j z (conormalDeriv [j.castSucc] V z)) := fun j => by
    rw [← conormalDeriv_congr hO hπY [j.castSucc] hz, conormalDeriv_clm hO hYs π _ hz]
    exact sub_eq_zero.1 (by rw [← map_sub, ← map_sub, h.triangular])
  rw [hD, map_add, sub_eq_iff_eq_add] at halg
  rw [halg, show π (Y z) = V z from hπY hz]
  simp only [K, Q, map_add, map_smul, map_sum, hπj, smul_apply, ContinuousLinearMap.comp_apply,
    add_apply, ContinuousLinearMap.flip_apply, smul_add]
  abel

/-- **Expansions.** -/
theorem hasFullExpansion [FiniteDimensional ℝ H] (h : IsQuadraticSystem W S A π L T P R B f U)
    (hσ : -1 < σ) (hσ0 : σ ≤ 0) (hU : IsConormal σ W U) : HasFullExpansion W U := by
  have hW := h.isOpen
  refine hasFullExpansion_of_step hW h.roots h.annihilated (show (0 : ℝ) < 1 + σ by linarith)
    (.of_isConormal hU) h.smooth (g := fun z => L (systemSource P R B f U z))
    (fun z hz => h.evolution z hz) fun M hM hUM => ?_
  have hy : HasFullExpansion W fun z : Coord => z 3 :=
    hasFullExpansion_of_contDiffOn hW (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn
  have happ : ∀ {p : Coord → H →L[ℝ] H} {v : Coord → H} {N : ℝ},
      ContDiffOn ℝ ∞ p (W ∩ closedUpperPart) → HasVectorExpansionTo W N v → IsConormal σ W v →
      HasVectorExpansionTo W N fun z => p z (v z) := fun hp hv hvc =>
    (HasVectorExpansionTo.bilinear_coeff (ContinuousLinearMap.id ℝ (H →L[ℝ] H))
      (hasFullExpansion_of_contDiffOn hW hp) (.of_isConormal (isConormal_of_contDiffOn hW hp))
      hv (.of_isConormal hvc)).mono (add_zero _).ge
  have hdj : ∀ j : Fin 3, IsConormal σ W (conormalDeriv [j.castSucc] U) := fun j =>
    hU.deriv _
  have hBU : HasVectorExpansionTo W M fun z => B z (U z) :=
    (HasVectorExpansionTo.bilinear_coeff (ContinuousLinearMap.id ℝ (H →L[ℝ] H →L[ℝ] H))
      (hasFullExpansion_of_contDiffOn hW h.quadratic)
      (.of_isConormal (isConormal_of_contDiffOn hW h.quadratic))
      hUM (.of_isConormal hU)).mono (add_zero _).ge
  have hBUc : IsConormal σ W fun z => B z (U z) :=
    ((isConormal_of_contDiffOn hW h.quadratic).bilinear hW
      (ContinuousLinearMap.id ℝ (H →L[ℝ] H →L[ℝ] H)) hU).mono (zero_add σ).ge
  have hquad : HasVectorExpansionTo W (M + σ) fun z => B z (U z) (U z) :=
    (hBU.bilinear (ContinuousLinearMap.id ℝ (H →L[ℝ] H)) (.of_isConormal hBUc) hUM
      (.of_isConormal hU) hM).mono (le_min le_rfl le_rfl)
  have hin : HasVectorExpansionTo W (M + σ) fun z =>
      ∑ j, P j z (conormalDeriv [j.castSucc] U z) + R z (U z) + B z (U z) (U z) :=
    (((HasVectorExpansionTo.sum _ fun j _ =>
      happ (h.symbols j) (hUM.deriv hW h.smooth _) (hdj j)).add
      (happ h.linear hUM hU)).mono (by linarith)).add hquad
  have hinc : IsConormal (σ + σ) W fun z =>
      ∑ j, P j z (conormalDeriv [j.castSucc] U z) + R z (U z) + B z (U z) (U z) :=
    ((IsConormal.sum hW _ fun j _ => ((isConormal_of_contDiffOn hW (h.symbols j)).bilinear hW
      (ContinuousLinearMap.id ℝ (H →L[ℝ] H)) (hdj j)).mono (by linarith)).add hW
      (((isConormal_of_contDiffOn hW h.linear).bilinear hW
        (ContinuousLinearMap.id ℝ (H →L[ℝ] H)) hU).mono (by linarith))).add hW
      (hBUc.bilinear hW (ContinuousLinearMap.id ℝ (H →L[ℝ] H)) hU)
  have hg : HasVectorExpansionTo W (M + (1 + σ)) (systemSource P R B f U) :=
    ((HasVectorExpansionTo.bilinear_coeff (ContinuousLinearMap.lsmul ℝ ℝ (E := H)) hy
      (.of_isConormal (isConormal_height hW)) hin (.of_isConormal hinc)).mono (by linarith)).add
      (.of_hasFullExpansion (hasFullExpansion_of_contDiffOn hW h.inhomogeneous))
  exact ⟨hg.clm L, (hg.clm T).congr fun z hz => (h.algebraic z ⟨hz.1.1, hz.2⟩).symm⟩

end IsQuadraticSystem

end KapustinWitten
