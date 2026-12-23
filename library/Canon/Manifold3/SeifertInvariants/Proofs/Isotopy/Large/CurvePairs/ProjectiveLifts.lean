/-
Loops of the plane less three points and their deck images.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopPower
import Canon.Lemmas.Manifold3.SeifertIsotopy.CurveClasses
import Canon.Manifold3.SeifertInvariants.Proofs.DiscPart
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.CurvePairs.Detection
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.CurvePairs.PlaneCover
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.CurvePairs.Rings

/-!
# Lifts in the plane less three points

Small loops round a puncture are powers of its lasso; the deck image of one round the middle
puncture is a power of the loop round all three.  The deck image of a circle round two
neighbouring punctures is the same circle, run forth or back.

## Main results

* `Manifold3.SeifertIsotopy.exists_conj_lasso_of_near`
* `Manifold3.SeifertIsotopy.exists_conj_prod_lasso_deckMap`
* `Manifold3.SeifertIsotopy.isConj_or_of_deckMap_ring`
* `Manifold3.SeifertIsotopy.exists_twisted_family`
* `Manifold3.SeifertIsotopy.isConj_zpow_of_isConj_or`
-/

open Set Function Topology Metric FundamentalGroup Matrix
open Canon.AxisPunctures (complement base lasso span bijective_lift_lasso)
open scoped MatrixGroups ComplexConjugate unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A small loop round a puncture is a power of its lasso. -/
theorem exists_conj_lasso_of_near {n : ℕ} (k : Fin n) {G : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hG : ContinuousOn G (closedBall 0 R)) (hG0 : G 0 = ((k : ℕ) : ℂ))
    (hGn : ∀ v ∈ closedBall (0 : ℂ) R \ {0}, G v ∈ complement n) (γ : C(Circle, complement n))
    (hγ : ∀ u, (γ u : ℂ) = G ((R : ℂ) * u)) :
    ∃ (g : FundamentalGroup (complement n) (base n)) (d : ℤ),
      RepresentsLoop (g * lasso n k ^ d * g⁻¹) γ := by
  obtain ⟨ε, hε, hεR, hεk⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ R ∧
      ∀ v ∈ closedBall (0 : ℂ) ε, G v ∈ ball ((k : ℕ) : ℂ) (1 / 4) := by
    have h0 : G ⁻¹' ball ((k : ℕ) : ℂ) (1 / 4) ∈ 𝓝 (0 : ℂ) :=
      ((hG 0 (mem_closedBall_self hR.le)).continuousAt (closedBall_mem_nhds 0 hR)).preimage_mem_nhds
        (hG0 ▸ ball_mem_nhds _ (by norm_num))
    obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.1 h0
    exact ⟨min δ R, lt_min hδ hR, min_le_right _ _,
      fun v hv => hsub (closedBall_subset_closedBall (min_le_left _ _) hv)⟩
  have hsub : closedBall (0 : ℂ) ε ⊆ closedBall 0 R := closedBall_subset_closedBall hεR
  obtain ⟨μ, g, hμ, hg⟩ := NormalSurfaces.SeifertClass.exists_conj_lasso_rim hε (hG.mono hsub) k
    hG0 hεk (fun v hv => hGn v ⟨hsub hv.1, hv.2⟩) rfl
  refine ⟨g, _, hg.of_homotopic ?_⟩
  have hmem : ∀ q : I × Circle, (((1 - (q.1 : ℝ)) * ε + q.1 * R : ℝ) : ℂ) * q.2 ∈
      closedBall (0 : ℂ) R \ {0} := fun q => by
    have h1 : ε ≤ (1 - (q.1 : ℝ)) * ε + q.1 * R := by nlinarith [q.1.2.1, q.1.2.2]
    have h2 : (1 - (q.1 : ℝ)) * ε + q.1 * R ≤ R := by nlinarith [q.1.2.1, q.1.2.2]
    refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith)) (Circle.coe_ne_zero _)⟩
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    exact h2
  exact ⟨{
    toFun := fun q => ⟨_, hGn _ (hmem q)⟩
    continuous_toFun := (hG.comp_continuous (by fun_prop) fun q => (hmem q).1).subtype_mk _
    map_zero_left := fun u => Subtype.ext (by simp [hμ])
    map_one_left := fun u => Subtype.ext (by simp [hγ]) }⟩

/-- The loop round all three punctures, that the deck map makes of the middle small circle. -/
theorem exists_conj_prod_lasso_deckMap {γ : C(Circle, complement 3)}
    {g : FundamentalGroup (complement 3) (base 3)} {d : ℤ}
    (hg : RepresentsLoop (g * lasso 3 1 ^ d * g⁻¹) γ)
    {x : FundamentalGroup (complement 3) (base 3)} (hx : RepresentsLoop x (deckMap.comp γ)) :
    IsConj x ((lasso 3 0 * lasso 3 1 * lasso 3 2) ^ d) := by
  have := NormalSurfaces.SeifertClass.pathConnectedSpace_complement 3
  let T := (fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (deckMap (base 3)) (base 3))).toMonoidHom.comp
    (FundamentalGroup.map deckMap (base 3))
  have hT : ∀ {w : FundamentalGroup (complement 3) (base 3)} {ν : C(Circle, complement 3)},
      RepresentsLoop w ν → RepresentsLoop (T w) (deckMap.comp ν) :=
    fun hw => (representsLoop_mulEquivOfPath_iff _).2 (hw.map _)
  obtain ⟨g', hg'⟩ := exists_representsLoop_centreCircle (1 : Fin 3)
  let rim : C(Circle, complement 3) := ⟨fun z => ⟨(((2 : ℕ) : ℂ) + 5) * z, fun k hk => by
    have := congrArg norm hk
    rw [norm_mul, Circle.norm_coe, Complex.norm_natCast] at this
    fin_cases k <;> norm_num at this⟩, by fun_prop⟩
  obtain ⟨c, hc⟩ := NormalSurfaces.SeifertClass.exists_path_rim 2 rim fun z => rfl
  have hrim : RepresentsLoop (List.ofFn (lasso 3)).prod rim := by
    rw [← representsLoop_mulEquivOfPath_iff c, hc]
    exact representsLoop_circleClass rim
  rw [show (List.ofFn (lasso 3)).prod = lasso 3 0 * lasso 3 1 * lasso 3 2 by
    simp [List.ofFn_succ]] at hrim
  have hmem : ∀ q : I × Circle, ((1 - (q.1 : ℝ) : ℝ) : ℂ) + ((8 - q.1 : ℝ) : ℂ) *
      (Circle.exp (Real.pi * (1 - q.1)) : ℂ) * q.2 ∈ complement 3 := fun q k hk => by
    have h : ((8 - q.1 : ℝ) : ℂ) * (Circle.exp (Real.pi * (1 - q.1)) : ℂ) * q.2 =
        ((((k : ℕ) : ℝ) - (1 - q.1) : ℝ) : ℂ) := by
      push_cast at hk ⊢
      linear_combination hk
    have := congrArg norm h
    rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (by linarith [q.1.2.2]), Real.norm_eq_abs] at this
    have hk2 : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ k.2
    rcases abs_cases (((k : ℕ) : ℝ) - (1 - q.1)) with h' | h' <;>
      linarith [q.1.2.1, q.1.2.2, (Nat.cast_nonneg k.1 : (0 : ℝ) ≤ (k : ℕ))]
  have hom : (deckMap.comp (centreCircle (1 : Fin 3))).Homotopic rim := ⟨{
    toFun := fun q => ⟨_, hmem q⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun u => Subtype.ext (by
      simp [deckMap, centreCircle, antipode, Circle.coe_exp, Complex.exp_pi_mul_I, map_ofNat,
        ← Circle.coe_inv_eq_conj]
      ring)
    map_one_left := fun u => Subtype.ext (by simp [rim]; norm_num) }⟩
  obtain ⟨u, hu⟩ := isConj_iff.1 (((hT hg').of_homotopic hom).isConj hrim)
  obtain ⟨v, hv⟩ := isConj_iff.1 (hx.isConj (hT hg))
  rw [map_mul, map_mul, map_inv] at hu
  refine isConj_iff.2 ⟨u * T g' * (T g)⁻¹ * v, ?_⟩
  rw [← hu, conj_zpow, conj_zpow]
  rw [map_mul, map_mul, map_inv, map_zpow] at hv
  calc u * T g' * (T g)⁻¹ * v * x * (u * T g' * (T g)⁻¹ * v)⁻¹
      = u * T g' * (T g)⁻¹ * (v * x * v⁻¹) * ((T g)⁻¹)⁻¹ * (T g')⁻¹ * u⁻¹ := by group
    _ = _ := by rw [hv]; group

/-- The deck image of a ring about a midpoint between punctures. -/
theorem isConj_or_of_deckMap_ring {c : ℝ} (hc : c = 1 / 2 ∨ c = 3 / 2) (γ : C(Circle, complement 3))
    (hγ : ∀ u, (γ u : ℂ) = (c : ℂ) + ((3 / 4 : ℝ) : ℂ) * u)
    {e x : FundamentalGroup (complement 3) (base 3)} (he : RepresentsLoop e γ)
    (hx : RepresentsLoop x (deckMap.comp γ)) : IsConj x e ∨ IsConj x e⁻¹ := by
  have hc2 : (c - 1) ^ 2 = 1 / 4 := by rcases hc with rfl | rfl <;> norm_num
  set b : ℝ := c - 1 with hb
  have hw0 : ∀ u : Circle, (b : ℂ) + ((3 / 4 : ℝ) : ℂ) * u ≠ 0 := fun u h => by
    have := congrArg norm (eq_neg_of_add_eq_zero_left h)
    rw [norm_neg, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)] at this
    nlinarith [sq_abs b, this]
  let f : Circle → ℂ := fun u => (5 / 12 : ℂ) *
    (antipode ((b : ℂ) + ((3 / 4 : ℝ) : ℂ) * u) - (16 / 5 * b : ℝ))
  have hf : ∀ u, ‖f u‖ = 1 := fun u => by
    set w : ℂ := (b : ℂ) + ((3 / 4 : ℝ) : ℂ) * u with hw
    have hn : Complex.normSq w = 5 / 16 + 2 * b * w.re := by
      have hu := Circle.normSq_coe u
      simp only [hw, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hu ⊢
      linear_combination (9 / 16 : ℝ) * hu - hc2
    have hcw : conj w ≠ 0 := (_root_.map_ne_zero conj).2 (hw0 u)
    have key : f u = -((5 : ℂ) + ((16 * b : ℝ) : ℂ) * conj w) / (12 * conj w) := by
      simp only [f, antipode, ← hw]
      field_simp
      push_cast
      ring
    rw [key, norm_div, norm_neg, norm_mul, Complex.norm_conj, div_eq_one_iff_eq
      (mul_ne_zero (by norm_num) (norm_ne_zero_iff.2 (show w ≠ 0 from hw0 u))), ← sq_eq_sq₀ (norm_nonneg _)
      (by positivity), mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat] at hn ⊢
    linear_combination 256 * (w.re ^ 2 + w.im ^ 2) * hc2 - 80 * hn
  let turn : C(Circle, Circle) := ⟨fun u => ⟨f u, mem_sphere_zero_iff_norm.2 (hf u)⟩, by
    refine Continuous.subtype_mk ?_ _
    show Continuous fun u => _
    simp only [antipode]
    exact continuous_const.mul ((((Complex.continuous_conj.comp (by fun_prop)).inv₀
      fun u => (_root_.map_ne_zero conj).2 (hw0 u)).neg).sub continuous_const)⟩
  have hturn : Injective turn := fun u v h => by
    have h1 : f u = f v := congrArg Subtype.val h
    simp only [f, mul_eq_mul_left_iff, sub_left_inj] at h1
    have h2 := congrArg antipode (h1.resolve_right (by norm_num))
    rw [antipode_antipode, antipode_antipode] at h2
    exact Circle.ext (mul_left_cancel₀ (by norm_num) (add_left_cancel h2))
  have hmem : ∀ q : I × Circle, ((1 + b * (16 / 5 - 11 / 5 * q.1) : ℝ) : ℂ) +
      ((12 / 5 - 33 / 20 * q.1 : ℝ) : ℂ) * q.2 ∈ complement 3 := fun q =>
    add_mul_circle_mem_complement (by linarith [q.1.2.2]) (fun k => by
      intro e
      rcases (abs_eq (by linarith [q.1.2.2])).1 e with h' | h' <;> rcases hc with rfl | rfl <;>
        fin_cases k <;> norm_num [hb] at h' <;> linarith [q.1.2.1, q.1.2.2]) q.2
  have hom : (deckMap.comp γ).Homotopic (γ.comp turn) := ⟨{
    toFun := fun q => ⟨_, hmem (q.1, turn q.2)⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun u => Subtype.ext (by
      show ((1 + b * (16 / 5 - 11 / 5 * (0 : ℝ)) : ℝ) : ℂ) +
        ((12 / 5 - 33 / 20 * (0 : ℝ) : ℝ) : ℂ) * f u = 1 + antipode ((γ u : ℂ) - 1)
      rw [hγ, show (c : ℂ) + ((3 / 4 : ℝ) : ℂ) * u - 1 = (b : ℂ) + ((3 / 4 : ℝ) : ℂ) * u by
        simp [hb]; ring]
      simp only [f]
      push_cast
      ring)
    map_one_left := fun u => Subtype.ext (by
      show ((1 + b * (16 / 5 - 11 / 5 * (1 : ℝ)) : ℝ) : ℂ) +
        ((12 / 5 - 33 / 20 * (1 : ℝ) : ℝ) : ℂ) * f u = (γ (turn u) : ℂ)
      rw [hγ]
      show _ = _ + _ * f u
      rw [hb]
      push_cast
      ring) }⟩
  have hd : turn.Homotopic ⟨fun z => z ^ Circle.degree turn, continuous_zpow _⟩ :=
    Circle.homotopic_of_degree_eq (Circle.degree_zpow _).symm
  have hx' := (hx.of_homotopic hom).of_homotopic ((ContinuousMap.Homotopic.refl γ).comp hd)
  have h := hx'.isConj (representsLoop_zpow he _)
  rcases Circle.degree_eq_one_or_neg_one_of_injective turn hturn with h1 | h1 <;> rw [h1] at h
  · exact Or.inl (by simpa using h)
  · exact Or.inr (by simpa using h)

/-- **The family of representations.** -/
theorem exists_twisted_family {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∃ (ρ : FundamentalGroup (complement 3) (base 3) →* (ℝ → PGL(2, ℂ))) (Y : ℝ → GL (Fin 2) ℂ),
      (∀ k : Fin 3, ρ (lasso 3 k) ^ (if k = 1 then a else b) = 1) ∧
      ρ (lasso 3 0 * lasso 3 1 * lasso 3 2) ^ a = 1 ∧
      ρ (lasso 3 0 * lasso 3 1) = (fun _ => ProjGenLinGroup.mk NormalSurfaces.SeifertClass.diagTwo) ∧
      ρ (lasso 3 1 * lasso 3 2) = (fun K => ProjGenLinGroup.mk (Y K)) ∧
      ∀ K, (Y K : Matrix (Fin 2) (Fin 2) ℂ).det = 1 ∧
        K ≤ ‖(Y K : Matrix (Fin 2) (Fin 2) ℂ).trace‖ := by
  choose A B C E hA hB hC hE hAB hCE hdet hK using
    fun K => NormalSurfaces.SeifertClass.exists_twisted_pairs hb ha hb ha true K
  let e := MulEquiv.ofBijective _ (bijective_lift_lasso 3)
  let ρ : FundamentalGroup (complement 3) (base 3) →* (ℝ → PGL(2, ℂ)) :=
    (FreeGroup.lift (![fun K => ProjGenLinGroup.mk (A K), fun K => ProjGenLinGroup.mk (B K),
      fun K => ProjGenLinGroup.mk (C K)])).comp e.symm.toMonoidHom
  have hρ : ∀ k, ρ (lasso 3 k) = ![fun K => ProjGenLinGroup.mk (A K),
      fun K => ProjGenLinGroup.mk (B K), fun K => ProjGenLinGroup.mk (C K)] k := fun k => by
    show FreeGroup.lift _ (e.symm (lasso 3 k)) = _
    rw [show e.symm (lasso 3 k) = FreeGroup.of k from
      e.symm_apply_eq.2 (by simp [e]), FreeGroup.lift_apply_of]
  refine ⟨ρ, fun K => B K * C K, fun k => ?_, ?_, ?_, ?_, fun K => ⟨hdet K, hK K⟩⟩
  · rw [hρ]
    fin_cases k
    exacts [funext hA, funext hB, funext hC]
  · rw [map_mul, map_mul, hρ, hρ, hρ]
    funext K
    have h : A K * B K * C K = (E K)⁻¹ := by
      rw [hAB, eq_inv_iff_mul_eq_one, mul_assoc, hCE, cond_true, mul_inv_cancel]
    show (ProjGenLinGroup.mk (A K) * ProjGenLinGroup.mk (B K) * ProjGenLinGroup.mk (C K)) ^ a = 1
    rw [← map_mul, ← map_mul, h, map_inv, inv_pow, hE, inv_one]
  · rw [map_mul, hρ, hρ]
    funext K
    show ProjGenLinGroup.mk (A K) * ProjGenLinGroup.mk (B K) = _
    rw [← map_mul, hAB]
  · rw [map_mul, hρ, hρ]
    funext K
    show ProjGenLinGroup.mk (B K) * ProjGenLinGroup.mk (C K) = _
    rw [← map_mul]

/-- The class of `diag (2, 1 / 2)` is conjugate to its inverse. -/
theorem isConj_mk_diagTwo_inv :
    IsConj (ProjGenLinGroup.mk NormalSurfaces.SeifertClass.diagTwo)
      (ProjGenLinGroup.mk NormalSurfaces.SeifertClass.diagTwo)⁻¹ := by
  let P : GL (Fin 2) ℂ := GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [det_fin_two])
  rw [← map_inv]
  refine MonoidHom.map_isConj (ProjGenLinGroup.mk (n := Fin 2) (R := ℂ))
    (isConj_iff.2 ⟨P, ?_⟩)
  rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
  refine Units.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P, NormalSurfaces.SeifertClass.diagTwo, Matrix.mul_apply, Fin.sum_univ_two]

/-- Signs do not matter against an element conjugate to its inverse. -/
theorem isConj_zpow_of_isConj_or {G : Type*} [Group G] {p q x y : G} (hp : IsConj p p⁻¹)
    (hx : IsConj x p ∨ IsConj x p⁻¹) (hy : IsConj y q ∨ IsConj y q⁻¹) {n m : ℤ}
    (h : x ^ n = y ^ m) : IsConj (p ^ n) (q ^ m) := by
  have hz : ∀ {a b : G} (k : ℤ), IsConj a b → IsConj (a ^ k) (b ^ k) := fun k hab => by
    obtain ⟨c, rfl⟩ := isConj_iff.1 hab
    exact isConj_iff.2 ⟨c, conj_zpow.symm⟩
  have hxp : IsConj (x ^ n) (p ^ n) :=
    hx.elim (hz n) fun hx => hz n (hx.trans hp.symm)
  rcases hy with hy | hy
  · exact hxp.symm.trans (h ▸ hz m hy)
  · have h1 : IsConj (p ^ n) ((q ^ m)⁻¹) := hxp.symm.trans (h ▸ inv_zpow q m ▸ hz m hy)
    have h2 : IsConj (p ^ n)⁻¹ (q ^ m) := by
      obtain ⟨c, hc⟩ := isConj_iff.1 h1
      exact isConj_iff.2 ⟨c, by rw [← conj_inv, hc, inv_inv]⟩
    exact ((inv_zpow p n) ▸ hz n hp).trans h2

end Manifold3.SeifertIsotopy

end
