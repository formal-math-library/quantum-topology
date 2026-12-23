/-
The nonlinear part of the equation for a gauge transformation that puts a nearby connection in
Coulomb gauge, and its bounds in the jet norms.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.TameEstimates
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.SliceLaplacian

/-!
# The nonlinear part of the Coulomb equation

For a gauge transformation `g = 1 + u` and a connection `α + a` the transform differs from `α` by
`d_α u` plus the imaginary part of `ū d_α u + ḡ a g`.  That part is quadratic in `u` and linear in
`a`; its top order is linear in the top order of `u` with a coefficient of the low order of `u`.

* `FarTopology.InstantonClosed.coulombTerm`: the part.
* `FarTopology.InstantonClosed.exists_jetNorm_coulombTerm_le`: the bound in each order.
* `FarTopology.InstantonClosed.exists_jetNorm_coulombTerm_sub_le`: differences.
* `FarTopology.InstantonClosed.exists_jetNorm_coulombTerm_tame`: the top order.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Module MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

/-- The conjugation of quaternions. -/
def conjugateCLM : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap (IsLinearMap.mk' (star : ℍ[ℝ] → ℍ[ℝ])
    ⟨star_add, fun r x => Quaternion.star_smul r x⟩)

/-- The product of the conjugate of a quaternion with a quaternion. -/
def starMulCLM : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  (ContinuousLinearMap.mul ℝ ℍ[ℝ]).comp conjugateCLM

/-- The value of the product with the conjugate. -/
theorem starMulCLM_apply (p q : ℍ[ℝ]) : starMulCLM p q = star p * q := rfl

/-- The imaginary part of a quaternion. -/
def imCLM : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ ℍ[ℝ] - conjugateCLM)

/-- The value of the imaginary part. -/
theorem imCLM_apply (p : ℍ[ℝ]) : imCLM p = (1 / 2 : ℝ) • (p - star p) := rfl

/-- The imaginary part has no real part. -/
theorem re_imCLM (p : ℍ[ℝ]) : (imCLM p).re = 0 := by simp [imCLM_apply]

/-- The imaginary part of an imaginary quaternion. -/
theorem imCLM_of_re_eq_zero {p : ℍ[ℝ]} (hp : p.re = 0) : imCLM p = p := by
  ext <;> simp [imCLM_apply, hp] <;> ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

variable (e) in
/-- The imaginary part of `ū d_α u + ḡ a g` for `g = 1 + u`. -/
def coulombTerm (α a : Form M) (u : M → ℍ[ℝ]) : Form M :=
  fun i x => imCLM (starMulCLM (u x) (covDeriv e α u i x) +
    starMulCLM (1 + u x) (ContinuousLinearMap.mul ℝ ℍ[ℝ] (a i x) (1 + u x)))

variable {α a : Form M} {u v : M → ℍ[ℝ]}

/-- The covariant derivative of a difference. -/
theorem covDeriv_sub' (α : Form M) (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v) (i : Fin 3) (x : M) :
    covDeriv e α (u - v) i x = covDeriv e α u i x - covDeriv e α v i x := by
  have h : e.deriv i (u - v) x = e.deriv i u x - e.deriv i v x := by
    have h1 := e.deriv_fun_add i (x := x) (p := u - v) (q := v)
      ((hu.sub hv).mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))
    simp only [Pi.sub_apply, sub_add_cancel] at h1
    exact eq_sub_of_add_eq h1.symm
  simp only [covDeriv, h, Pi.sub_apply, Ring.lie_def]
  noncomm_ring

/-- The nonlinear part is a smooth imaginary form. -/
theorem isConnection_coulombTerm (hα : IsConnection α) (ha : IsConnection a)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u) : IsConnection (coulombTerm e α a u) := fun i =>
  ⟨(ContinuousLinearMap.contMDiff (E := ℍ[ℝ]) (F := ℍ[ℝ]) imCLM).comp
    ((Manifold.contMDiff_bilin starMulCLM hu (contMDiff_covDeriv e hα hu i)).add
      (Manifold.contMDiff_bilin starMulCLM (contMDiff_const.add hu)
        (Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (ha i).1
          (contMDiff_const.add hu)))),
    fun _ => re_imCLM _⟩

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The covariant derivative costs one order, with coefficient one on the top. -/
theorem exists_jetNorm_covDeriv_le (hα : IsConnection α) {m : ℕ} (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u → ∀ i,
      jetNorm e.toFun m (covDeriv e α u i) ≤
        jetNorm e.toFun (m + 1) u + C * jetNorm e.toFun m u := by
  obtain ⟨A, hA, hAb⟩ :=
    exists_jetNorm_bilin_le e.isFrame finrank_euclideanSpace_fin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      m hm
  set N := ∑ i, jetNorm e.toFun m (α i)
  have hN : ∀ i, jetNorm e.toFun m (α i) ≤ N := fun i => Finset.single_le_sum
    (f := fun j => jetNorm e.toFun m (α j)) (fun j _ => jetNorm_nonneg m _) (Finset.mem_univ i)
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun j _ => jetNorm_nonneg m _
  refine ⟨2 * (A * N), by positivity, fun u hu i => ?_⟩
  have hl : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => α i x * u x :=
    Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hα i).1 hu
  have hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => u x * α i x :=
    Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hu (hα i).1
  have he : covDeriv e α u i = e.deriv i u + ((fun x => α i x * u x) - fun x => u x * α i x) := by
    funext x
    simp [covDeriv, Ring.lie_def]
  rw [he, mul_assoc, two_mul]
  refine (jetNorm_add_le e.isFrame m (e.contMDiff_deriv i hu) (hl.sub hr)).trans
    (add_le_add (jetNorm_frameDeriv_le m u i) ((jetNorm_sub_le e.isFrame m hl hr).trans ?_))
  have h1 := mul_le_mul_of_nonneg_left (hN i) hA
  have h2 := mul_le_mul_of_nonneg_right h1 (jetNorm_nonneg (e := e.toFun) m u)
  exact add_le_add ((hAb _ (hα i).1 _ hu).trans (by linarith))
    ((hAb _ hu _ (hα i).1).trans (by linarith))

omit [T2Space M] [ConnectedSpace M] in
/-- The order of `1 + u`. -/
theorem jetNorm_one_add_le (m : ℕ) (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u) :
    jetNorm e.toFun m (fun x => 1 + u x) ≤
      jetNorm e.toFun m (fun _ : M => (1 : ℍ[ℝ])) + jetNorm e.toFun m u :=
  jetNorm_add_le e.isFrame m contMDiff_const hu

/-- **The nonlinear part in each order.** -/
theorem exists_jetNorm_coulombTerm_le (hα : IsConnection α) {m : ℕ} (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, IsConnection a → ∀ u, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u →
      ∑ i, jetNorm e.toFun m (coulombTerm e α a u i) ≤ C * (jetNorm e.toFun (m + 1) u ^ 2 +
        (1 + jetNorm e.toFun m u) ^ 2 * ∑ i, jetNorm e.toFun m (a i)) := by
  obtain ⟨A, hA, hAb⟩ :=
    exists_jetNorm_bilin_le e.isFrame finrank_euclideanSpace_fin starMulCLM m hm
  obtain ⟨B, hB, hBb⟩ :=
    exists_jetNorm_bilin_le e.isFrame finrank_euclideanSpace_fin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      m hm
  obtain ⟨D, hD, hDb⟩ := exists_jetNorm_covDeriv_le (e := e) hα hm
  set c := jetNorm e.toFun m (fun _ : M => (1 : ℍ[ℝ]))
  have hc : 0 ≤ c := jetNorm_nonneg m _
  set L := ‖imCLM‖
  have hL : 0 ≤ L := by positivity
  refine ⟨3 * (L * (A * (1 + D) + A * B * (c + 1) ^ 2)), by positivity, fun a ha u hu => ?_⟩
  set U := jetNorm e.toFun (m + 1) u
  set U' := jetNorm e.toFun m u
  set S := ∑ i, jetNorm e.toFun m (a i)
  have hU' : 0 ≤ U' := jetNorm_nonneg m _
  have hUU : U' ≤ U := jetNorm_mono m.le_succ u
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => jetNorm_nonneg m _
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => 1 + u x := contMDiff_const.add hu
  have hG : jetNorm e.toFun m (fun x => 1 + u x) ≤ (c + 1) * (1 + U') := by
    have := jetNorm_one_add_le (e := e) m hu
    nlinarith [mul_nonneg hc hU']
  have hi : ∀ i, jetNorm e.toFun m (coulombTerm e α a u i) ≤
      L * ((A * (1 + D) + A * B * (c + 1) ^ 2) * (U ^ 2 + (1 + U') ^ 2 * S)) := fun i => by
    have hd := contMDiff_covDeriv e hα hu i
    have hag := Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (ha i).1 hg
    have h1 : jetNorm e.toFun m (fun x => starMulCLM (u x) (covDeriv e α u i x)) ≤
        A * (1 + D) * U ^ 2 := by
      refine (hAb _ hu _ hd).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hA
      calc U' * jetNorm e.toFun m (covDeriv e α u i) ≤ U * ((1 + D) * U) :=
            mul_le_mul hUU ((hDb u hu i).trans (by nlinarith)) (jetNorm_nonneg m _)
              (hU'.trans hUU)
        _ = (1 + D) * U ^ 2 := by ring
    have h2 : jetNorm e.toFun m (fun x => starMulCLM (1 + u x)
        (ContinuousLinearMap.mul ℝ ℍ[ℝ] (a i x) (1 + u x))) ≤
        A * B * (c + 1) ^ 2 * ((1 + U') ^ 2 * S) := by
      refine (hAb _ hg _ hag).trans ?_
      refine (mul_le_mul_of_nonneg_left (mul_le_mul hG ((hBb _ (ha i).1 _ hg).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul (Finset.single_le_sum
          (f := fun j => jetNorm e.toFun m (a j)) (fun j _ => jetNorm_nonneg m _)
          (Finset.mem_univ i)) hG (jetNorm_nonneg m _) hS) hB)) (jetNorm_nonneg m _)
        (by positivity)) hA).trans_eq ?_
      ring
    refine (jetNorm_clm_le e.isFrame imCLM m ((Manifold.contMDiff_bilin starMulCLM hu hd).add
      (Manifold.contMDiff_bilin starMulCLM hg hag))).trans (mul_le_mul_of_nonneg_left ?_ hL)
    refine (jetNorm_add_le e.isFrame m (Manifold.contMDiff_bilin starMulCLM hu hd)
      (Manifold.contMDiff_bilin starMulCLM hg hag)).trans ((add_le_add h1 h2).trans ?_)
    nlinarith [mul_nonneg (mul_nonneg hA (by linarith : (0 : ℝ) ≤ 1 + D))
        (mul_nonneg (sq_nonneg (1 + U')) hS),
      mul_nonneg (mul_nonneg (mul_nonneg hA hB) (sq_nonneg (c + 1))) (sq_nonneg U)]
  refine (Finset.sum_le_sum fun i _ => hi i).trans_eq ?_
  simp
  ring

/-- **The differences of the nonlinear part** in the third order. -/
theorem exists_jetNorm_coulombTerm_sub_le (hα : IsConnection α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, IsConnection a → ∀ u v, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v →
      ∑ i, jetNorm e.toFun 3 ((coulombTerm e α a u - coulombTerm e α a v) i) ≤
        C * (jetNorm e.toFun 4 u + jetNorm e.toFun 4 v +
          (1 + jetNorm e.toFun 4 u + jetNorm e.toFun 4 v) * ∑ i, jetNorm e.toFun 3 (a i)) *
          jetNorm e.toFun 4 (u - v) := by
  obtain ⟨A, hA, hAb⟩ :=
    exists_jetNorm_bilin_le e.isFrame finrank_euclideanSpace_fin starMulCLM 3 (by norm_num)
  obtain ⟨B, hB, hBb⟩ :=
    exists_jetNorm_bilin_le e.isFrame finrank_euclideanSpace_fin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      3 (by norm_num)
  obtain ⟨D, hD, hDb⟩ := exists_jetNorm_covDeriv_le (e := e) hα (m := 3) (by norm_num)
  set c := jetNorm e.toFun 3 (fun _ : M => (1 : ℍ[ℝ]))
  have hc : 0 ≤ c := jetNorm_nonneg 3 _
  set L := ‖imCLM‖
  have hL : 0 ≤ L := by positivity
  refine ⟨3 * (L * (A * (1 + D) + 2 * (A * B * (c + 1)))), by positivity,
    fun a ha u v hu hv => ?_⟩
  set U := jetNorm e.toFun 4 u
  set W := jetNorm e.toFun 4 v
  set d := jetNorm e.toFun 4 (u - v)
  set S := ∑ i, jetNorm e.toFun 3 (a i)
  have hU : 0 ≤ U := jetNorm_nonneg _ _
  have hW : 0 ≤ W := jetNorm_nonneg _ _
  have hd : 0 ≤ d := jetNorm_nonneg _ _
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => jetNorm_nonneg _ _
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (u - v) := hu.sub hv
  have hgu : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => 1 + u x := contMDiff_const.add hu
  have hgv : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => 1 + v x := contMDiff_const.add hv
  have hG : ∀ {w : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ w → jetNorm e.toFun 4 w ≤ U + W →
      jetNorm e.toFun 3 (fun x => 1 + w x) ≤ (c + 1) * (1 + U + W) := fun {w} hw' hle => by
    have := jetNorm_one_add_le (e := e) 3 hw'
    have := (jetNorm_mono (e := e.toFun) (show 3 ≤ 4 by norm_num) w).trans hle
    nlinarith [mul_nonneg hc (add_nonneg hU hW)]
  have h3 : jetNorm e.toFun 3 (u - v) ≤ d := jetNorm_mono (by norm_num) _
  have hi : ∀ i, jetNorm e.toFun 3 ((coulombTerm e α a u - coulombTerm e α a v) i) ≤
      L * ((A * (1 + D) + 2 * (A * B * (c + 1))) * (U + W + (1 + U + W) * S) * d) := fun i => by
    set p := ContinuousLinearMap.mul ℝ ℍ[ℝ]
    have hsa : jetNorm e.toFun 3 (a i) ≤ S := Finset.single_le_sum
      (f := fun j => jetNorm e.toFun 3 (a j)) (fun j _ => jetNorm_nonneg _ _) (Finset.mem_univ i)
    have he : (coulombTerm e α a u - coulombTerm e α a v) i = fun x => imCLM
        ((starMulCLM ((u - v) x) (covDeriv e α u i x) +
            starMulCLM (v x) (covDeriv e α (u - v) i x)) +
          (starMulCLM ((u - v) x) (p (a i x) (1 + u x)) +
            starMulCLM (1 + v x) (p (a i x) ((u - v) x)))) := by
      funext x
      simp only [Pi.sub_apply, coulombTerm, ← map_sub, covDeriv_sub' α hu hv]
      simp only [map_sub, map_add, sub_apply, add_apply, p]
      abel_nf
    have h1 := Manifold.contMDiff_bilin starMulCLM hw (contMDiff_covDeriv e hα hu i)
    have h2 := Manifold.contMDiff_bilin starMulCLM hv (contMDiff_covDeriv e hα hw i)
    have hp1 := Manifold.contMDiff_bilin p (ha i).1 hgu
    have hp2 := Manifold.contMDiff_bilin p (ha i).1 hw
    have h3' := Manifold.contMDiff_bilin starMulCLM hw hp1
    have h4 := Manifold.contMDiff_bilin starMulCLM hgv hp2
    rw [he]
    refine (jetNorm_clm_le e.isFrame imCLM 3 ((h1.add h2).add (h3'.add h4))).trans
      (mul_le_mul_of_nonneg_left ?_ hL)
    refine (jetNorm_add_le e.isFrame 3 (h1.add h2) (h3'.add h4)).trans ((add_le_add
      (jetNorm_add_le e.isFrame 3 h1 h2) (jetNorm_add_le e.isFrame 3 h3' h4)).trans ?_)
    have b1 : jetNorm e.toFun 3 (fun x => starMulCLM ((u - v) x) (covDeriv e α u i x)) ≤
        A * (1 + D) * U * d := by
      refine (hAb _ hw _ (contMDiff_covDeriv e hα hu i)).trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul h3 ((hDb u hu i).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (jetNorm_mono (show 3 ≤ 4 by norm_num) u) hD))) (jetNorm_nonneg _ _) hd) hA).trans_eq ?_)
      ring
    have b2 : jetNorm e.toFun 3 (fun x => starMulCLM (v x) (covDeriv e α (u - v) i x)) ≤
        A * (1 + D) * W * d := by
      refine (hAb _ hv _ (contMDiff_covDeriv e hα hw i)).trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul (jetNorm_mono (show 3 ≤ 4 by norm_num) v) ((hDb _ hw i).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 hD))) (jetNorm_nonneg _ _) hW)
            hA).trans_eq ?_)
      ring
    have b3 : jetNorm e.toFun 3 (fun x => starMulCLM ((u - v) x) (p (a i x) (1 + u x))) ≤
        A * B * (c + 1) * ((1 + U + W) * S) * d := by
      refine (hAb _ hw _ hp1).trans ((mul_le_mul_of_nonneg_left (mul_le_mul h3
        ((hBb _ (ha i).1 _ hgu).trans (mul_le_mul_of_nonneg_left (mul_le_mul hsa
          (hG hu (le_add_of_nonneg_right hW)) (jetNorm_nonneg _ _) hS) hB))
        (jetNorm_nonneg _ _) hd) hA).trans_eq ?_)
      ring
    have b4 : jetNorm e.toFun 3 (fun x => starMulCLM (1 + v x) (p (a i x) ((u - v) x))) ≤
        A * B * (c + 1) * ((1 + U + W) * S) * d := by
      refine (hAb _ hgv _ hp2).trans ((mul_le_mul_of_nonneg_left (mul_le_mul
        (hG hv (le_add_of_nonneg_left hU)) ((hBb _ (ha i).1 _ hw).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul hsa h3 (jetNorm_nonneg _ _) hS) hB))
        (jetNorm_nonneg _ _) (by positivity)) hA).trans_eq ?_)
      ring
    nlinarith [mul_nonneg (mul_nonneg hA (by linarith : (0 : ℝ) ≤ 1 + D))
        (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + U + W) hS) hd),
      mul_nonneg (mul_nonneg (mul_nonneg hA hB) (by linarith : (0 : ℝ) ≤ c + 1))
        (mul_nonneg (add_nonneg hU hW) hd)]
  refine (Finset.sum_le_sum fun i _ => hi i).trans_eq ?_
  simp
  ring

/-- **The top order of the nonlinear part.** -/
theorem exists_jetNorm_coulombTerm_tame (hα : IsConnection α) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ a, IsConnection a → ∀ (k : ℕ) (B : ℝ), 0 ≤ B → ∃ C : ℝ,
      ∀ u, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u → jetNorm e.toFun (k + 4) u ≤ B →
        ∑ i, jetNorm e.toFun (k + 4) (coulombTerm e α a u i) ≤
          A * (jetNorm e.toFun 3 u * jetNorm e.toFun (k + 5) u) + C := by
  obtain ⟨A, hA, hAb⟩ :=
    exists_jetNorm_bilin_tame e.isFrame finrank_euclideanSpace_fin starMulCLM
  set L := ‖imCLM‖
  have hL : 0 ≤ L := by positivity
  refine ⟨3 * (L * A), by positivity, fun a ha k B hB => ?_⟩
  obtain ⟨C, hC, hCb⟩ := hAb k
  obtain ⟨E', hE', hEb⟩ :=
    exists_jetNorm_bilin_le e.isFrame finrank_euclideanSpace_fin starMulCLM (k + 4) (by omega)
  obtain ⟨F, hF, hFb⟩ :=
    exists_jetNorm_bilin_le e.isFrame finrank_euclideanSpace_fin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (k + 4) (by omega)
  obtain ⟨D, hD, hDb⟩ := exists_jetNorm_covDeriv_le (e := e) hα (m := k + 4) (by omega)
  obtain ⟨D', hD', hD'b⟩ := exists_jetNorm_covDeriv_le (e := e) hα (m := k + 3) (by omega)
  obtain ⟨D₃, hD₃, hD₃b⟩ := exists_jetNorm_covDeriv_le (e := e) hα (m := 3) (by norm_num)
  set c := jetNorm e.toFun (k + 4) (fun _ : M => (1 : ℍ[ℝ]))
  have hc : 0 ≤ c := jetNorm_nonneg _ _
  set S := ∑ i, jetNorm e.toFun (k + 4) (a i)
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => jetNorm_nonneg _ _
  refine ⟨3 * (L * (A * (B * ((1 + D₃) * B) + B * (D * B)) + C * (B * ((1 + D') * B)) +
    E' * ((c + B) * (F * (S * (c + B)))))), fun u hu hub => ?_⟩
  set T := jetNorm e.toFun (k + 5) u
  set U := jetNorm e.toFun 3 u
  have hU : 0 ≤ U := jetNorm_nonneg _ _
  have hUB : U ≤ B := (jetNorm_mono (by omega) u).trans hub
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => 1 + u x := contMDiff_const.add hu
  have hG : jetNorm e.toFun (k + 4) (fun x => 1 + u x) ≤ c + B :=
    (jetNorm_one_add_le (e := e) _ hu).trans (add_le_add le_rfl hub)
  have hi : ∀ i, jetNorm e.toFun (k + 4) (coulombTerm e α a u i) ≤
      L * (A * (U * T) + (A * (B * ((1 + D₃) * B) + B * (D * B)) + C * (B * ((1 + D') * B)) +
        E' * ((c + B) * (F * (S * (c + B)))))) := fun i => by
    have hd := contMDiff_covDeriv e hα hu i
    have hag := Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (ha i).1 hg
    refine (jetNorm_clm_le e.isFrame imCLM _ ((Manifold.contMDiff_bilin starMulCLM hu hd).add
      (Manifold.contMDiff_bilin starMulCLM hg hag))).trans (mul_le_mul_of_nonneg_left ?_ hL)
    refine (jetNorm_add_le e.isFrame _ (Manifold.contMDiff_bilin starMulCLM hu hd)
      (Manifold.contMDiff_bilin starMulCLM hg hag)).trans ((add_le_add (hCb _ hu _ hd)
        (hEb _ hg _ hag)).trans ?_)
    have h3 : jetNorm e.toFun 3 (covDeriv e α u i) ≤ (1 + D₃) * B := by
      refine (hD₃b u hu i).trans ?_
      have := (jetNorm_mono (show 4 ≤ k + 4 by omega) u).trans hub
      nlinarith
    have h4 : jetNorm e.toFun (k + 3) (covDeriv e α u i) ≤ (1 + D') * B := by
      refine (hD'b u hu i).trans ?_
      have := (jetNorm_mono (show k + 3 ≤ k + 4 by omega) u).trans hub
      nlinarith
    have h5 : jetNorm e.toFun (k + 4) (covDeriv e α u i) ≤ T + D * B :=
      (hDb u hu i).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hub hD))
    have b1 : jetNorm e.toFun (k + 4) u * jetNorm e.toFun 3 (covDeriv e α u i) +
        U * jetNorm e.toFun (k + 4) (covDeriv e α u i) ≤
          U * T + (B * ((1 + D₃) * B) + B * (D * B)) := by
      have := mul_le_mul hub h3 (jetNorm_nonneg _ _) hB
      have := mul_le_mul_of_nonneg_left h5 hU
      nlinarith [mul_le_mul_of_nonneg_right hUB (mul_nonneg hD hB)]
    have b2 : jetNorm e.toFun (k + 3) u * jetNorm e.toFun (k + 3) (covDeriv e α u i) ≤
        B * ((1 + D') * B) :=
      mul_le_mul ((jetNorm_mono (by omega) u).trans hub) h4 (jetNorm_nonneg _ _) hB
    have b3 : jetNorm e.toFun (k + 4) (fun x => 1 + u x) * jetNorm e.toFun (k + 4)
        (fun x => ContinuousLinearMap.mul ℝ ℍ[ℝ] (a i x) (1 + u x)) ≤
          (c + B) * (F * (S * (c + B))) :=
      mul_le_mul hG ((hFb _ (ha i).1 _ hg).trans (mul_le_mul_of_nonneg_left (mul_le_mul
        (Finset.single_le_sum (f := fun j => jetNorm e.toFun (k + 4) (a j))
          (fun j _ => jetNorm_nonneg _ _) (Finset.mem_univ i)) hG (jetNorm_nonneg _ _) hS) hF))
        (jetNorm_nonneg _ _) (by positivity)
    linarith [mul_le_mul_of_nonneg_left b1 hA, mul_le_mul_of_nonneg_left b2 hC,
      mul_le_mul_of_nonneg_left b3 hE']
  refine (Finset.sum_le_sum fun i _ => hi i).trans_eq ?_
  simp
  ring

end FarTopology.InstantonClosed
