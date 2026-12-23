import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons.Covering
import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons.InvariantDirection
import Canon.Other.Proofs.Lemmas.Manifold.ChernSimonsWinding.ColumnReduction
import Canon.Other.Proofs.Lemmas.Manifold.PeriodicSurface.CyclicCover
import Canon.Other.Proofs.Lemmas.Manifold.PeriodicSurface.LineGauge
import Canon.Other.Proofs.Lemmas.Manifold.PeriodicSurface.MonodromyLogarithm
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Chern–Simons invariants of flat connections on the mapping torus of a periodic map

For a map `f` of a connected surface with `f ^ m = 1` the product with the circle covers the
mapping torus `L = m n` times. There a flat `SU(n)`-connection becomes, after the gauge of
transport along the circle straightened by a logarithm of the monodromy, independent of the angle,
so has invariant zero. Hence `L` times the invariant of the connection is an integer.

## Main results

* `Canon.IsMappingTorusProjection.exists_int_mul_chernSimons`
* `Canon.IsMappingTorusProjection.finite_chernSimons`
* `Canon.exists_flatConnection_chernSimons_zero`
-/

noncomputable section

open Set Filter Matrix Function Module
open scoped Manifold Topology ContDiff

namespace Canon

variable {S : ClosedOrientedManifold 2} {n : ℕ}

/-- A gauge transformation of the surface times the line with period `L` descends to the surface
times the circle. -/
theorem exists_circleDescent {L : ℕ} (hL : 0 < L)
    {u : S.carrier × ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hu : IsGaugeTransformation ((𝓡 2).prod 𝓘(ℝ, ℝ)) u)
    (hper : ∀ x t, u (x, t + L) = u (x, t)) :
    ∃ v : S.carrier × Circle → Matrix (Fin n) (Fin n) ℂ,
      IsGaugeTransformation ((𝓡 2).prod (𝓡 1)) v ∧
        ∀ x t, v (x, Circle.exp (2 * Real.pi * t / L)) = u (x, t) := by
  have hLr : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  set v : S.carrier × Circle → Matrix (Fin n) (Fin n) ℂ :=
    fun q ↦ u (q.1, L / (2 * Real.pi) * Complex.arg q.2)
  have hv : ∀ x t, v (x, Circle.exp (2 * Real.pi * t / L)) = u (x, t) := by
    intro x t
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
      (Circle.exp_arg (Circle.exp (2 * Real.pi * t / L))).symm
    show u (x, L / (2 * Real.pi) * _) = _
    generalize Complex.arg (Circle.exp (2 * Real.pi * t / L) : ℂ) = A at hk ⊢
    have hp : Function.Periodic (fun s ↦ u (x, s)) (L : ℝ) := hper x
    have h := hp.int_mul k (L / (2 * Real.pi) * A)
    refine h.symm.trans (congrArg (fun s ↦ u (x, s)) ?_)
    field_simp at hk ⊢
    linarith
  refine ⟨v, ⟨fun q ↦ hu.mem _, fun i j ↦ fun q ↦ ?_⟩, hv⟩
  obtain ⟨t, ht⟩ : ∃ t, Circle.exp (2 * Real.pi * t / L) = q.2 :=
    ⟨L / (2 * Real.pi) * Complex.arg q.2, by
      conv_rhs => rw [← Circle.exp_arg q.2]
      congr 1
      field_simp⟩
  have he := isLocalDiffeomorph_circleWinding (S := S) hL (q.1, t)
  have hq : (q.1, Circle.exp (2 * Real.pi * t / L)) = q := Prod.ext rfl ht
  have hs := he.localInverse_mem_source
  have hc := he.localInverse.contMDiffOn_toFun.contMDiffAt (he.localInverse.open_source.mem_nhds hs)
  have h := ((hu.smooth i j) _).comp _ hc
  rw [← hq]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [he.localInverse.open_source.mem_nhds hs] with y hy
  have hy' := he.localInverse_right_inv hy
  conv_lhs => rw [← hy']
  exact congrFun (congrFun (hv _ _) i) j

/-- **A multiple of the invariant of a flat connection is an integer.** -/
theorem IsMappingTorusProjection.exists_int_mul_chernSimons [ConnectedSpace S.carrier]
    {M : ClosedOrientedManifold 3} {f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier}
    {π : S.carrier × ℝ → M.carrier} (hπ : IsMappingTorusProjection f π) {m : ℕ} (hm : 0 < m)
    (hfm : (f.toEquiv : Equiv.Perm S.carrier) ^ m = 1)
    {A : MatrixOneForm (𝓡 3) M.carrier n} {s : ℝ} (hflat : IsFlatConnection A)
    (hs : IsChernSimonsInvariant M.orientation A s) :
    ∃ d : ℤ, ((m * n : ℕ) : ℝ) * s = d := by
  obtain ⟨hn, hA, -⟩ := id hs
  have hL : 0 < m * n := Nat.mul_pos hm (by omega)
  have hLr : ((m * n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  have hπs : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ π := hπ.2.1.contMDiff
  have hperπ : ∀ x t, π (x, t + m) = π (x, t) := fun x t ↦
    ((hπ.2.2.2 _ _ _ _).2 ⟨m, by rw [zpow_natCast, hfm]; rfl, by push_cast; rfl⟩).symm
  obtain ⟨g, P, hG, hP, hgP, hPc, hC⟩ := hA.exists_lineGauge hflat hπs hperπ
  obtain ⟨Ξ, W, hΞ, hW, hWm, hWd, hWper, hWc⟩ := hP.exists_monodromyLogarithm hPc hL
  -- the gauge on the product with the line
  set W' : S.carrier × ℝ → Matrix (Fin n) (Fin n) ℂ := fun z ↦ W z.1 z.2
  have hW' : IsGaugeTransformation ((𝓡 2).prod 𝓘(ℝ, ℝ)) W' := ⟨fun z ↦ hWm _ _, hW⟩
  have hW'd : ∀ i j, MDifferentiable ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) fun z ↦ W' z i j := fun i j ↦
    (hW i j).mdifferentiable (by simp)
  set u : S.carrier × ℝ → Matrix (Fin n) (Fin n) ℂ := fun z ↦ g z.1 z.2 * W' z
  have hu : IsGaugeTransformation ((𝓡 2).prod 𝓘(ℝ, ℝ)) u := hG.mul hW'
  have hgk : ∀ (k : ℕ) x t, g x (t + k * m) = g x t * P x ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro x t
      rw [pow_succ, ← mul_assoc, ← ih x t, ← hgP]
      congr 1
      push_cast
      ring
  have huper : ∀ x t, u (x, t + (m * n : ℕ)) = u (x, t) := fun x t ↦ by
    show g x (t + (m * n : ℕ)) * W x (t + (m * n : ℕ)) = g x t * W x t
    rw [← hWper x t, ← mul_assoc, ← hgk]
    congr 2
    push_cast
    ring
  set A₀ := A.comap (𝓡 2) fun x ↦ π (x, 0) with hA₀
  have hB : ∀ (z : S.carrier × ℝ) (w : EuclideanSpace ℝ (Fin 2) × ℝ),
      gaugeTransform u (A.comap ((𝓡 2).prod 𝓘(ℝ, ℝ)) π) z w =
        A₀ z.1 w.1 + w.2 • -Ξ z.1 := by
    rintro ⟨x, t⟩ ⟨v, r⟩
    let D : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
      matrixDifferential ((𝓡 2).prod 𝓘(ℝ, ℝ)) W' (x, t)
    have h1 : D (v, 0) = matrixDifferential (𝓡 2) (fun y ↦ W y t) x v := by
      have hp : MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun y : S.carrier ↦ (y, t)) x :=
        mdifferentiableAt_id.prodMk mdifferentiableAt_const
      refine ((matrixDifferential_comp (g := W') (fun i j ↦ hW'd i j _) hp v).trans ?_).symm
      exact congrArg D (congrArg (fun L ↦ L v) (mfderiv_prod_left (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ))
        (x₀ := x) (y₀ := t)) :)
    have h2 : D (0, 1) = -(W x t * Ξ x) := by
      have hp : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun r : ℝ ↦ (x, r)) t :=
        mdifferentiableAt_const.prodMk mdifferentiableAt_id
      have h := matrixDifferential_comp (g := W') (fun i j ↦ hW'd i j _) hp (1 : ℝ)
      have h' : matrixDifferential 𝓘(ℝ, ℝ) (fun r ↦ W x r) t (1 : ℝ) = -(W x t * Ξ x) := by
        ext i j
        exact (congrArg (fun L ↦ L (1 : ℝ)) (hWd x t i j).hasFDerivAt.hasMFDerivAt.mfderiv :).trans
          (one_smul ℝ _)
      rw [← h']
      refine Eq.trans ?_ h.symm
      exact congrArg D (congrArg (fun L ↦ L (1 : ℝ)) (mfderiv_prod_right (I := 𝓡 2)
        (I' := 𝓘(ℝ, ℝ)) (x₀ := x) (y₀ := t)) :).symm
    have h3 : D (v, r) = matrixDifferential (𝓡 2) (fun y ↦ W y t) x v + r • -(W x t * Ξ x) := by
      rw [← h1, ← h2, ← map_smul, ← map_add]
      simp
    have h4 : A₀ x v * W x t + matrixDifferential (𝓡 2) (fun y ↦ W y t) x v = W x t * A₀ x v := by
      have h := (covariantDifferential_apply A₀ (fun y ↦ W y t) x v).symm.trans
        (congrArg (fun B ↦ B x v) (hWc t) :)
      rw [← sub_eq_zero]
      refine Eq.trans ?_ h
      abel
    rw [show gaugeTransform u (A.comap ((𝓡 2).prod 𝓘(ℝ, ℝ)) π) =
        gaugeTransform W' (gaugeTransform (fun z : S.carrier × ℝ ↦ g z.1 z.2)
          (A.comap ((𝓡 2).prod 𝓘(ℝ, ℝ)) π)) from gaugeTransform_mul hG hW' _]
    refine (gaugeTransform_apply _ _ _ _).trans ?_
    rw [hC (x, t) (v, r)]
    show (W x t)ᴴ * (A₀ x v * W x t + D (v, r)) = A₀ x v + r • -Ξ x
    rw [h3, ← add_assoc, h4, mul_add, mul_smul_comm, mul_neg, ← mul_assoc, ← mul_assoc,
      show (W x t)ᴴ * W x t = 1 from hW'.conjTranspose_mul (x, t), one_mul, one_mul]
  -- down to the product with the circle
  obtain ⟨v, hv, hve⟩ := exists_circleDescent hL hu huper
  have hfL : (f.toEquiv : Equiv.Perm S.carrier) ^ (m * n) = 1 := by rw [pow_mul, hfm, one_pow]
  obtain ⟨p, o', hp, hor, hinj, hfib, hpπ⟩ := hπ.exists_cyclicCover hL hfL
  set e : S.carrier × ℝ → S.carrier × Circle :=
    fun z ↦ (z.1, Circle.exp (2 * Real.pi * z.2 / (m * n : ℕ)))
  have hed : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod (𝓡 1)) ∞ e :=
    isLocalDiffeomorph_circleWinding hL
  set Y := A.comap ((𝓡 2).prod (𝓡 1)) p
  set a := gaugeTransform v Y
  have hY : IsSUConnection Y := hA.comap hp
  have ha : IsSUConnection a := hv.isSUConnection_gaugeTransform hY
  have haflat : IsFlatConnection a :=
    hv.isFlatConnection_gaugeTransform hY (hflat.comap hA hp)
  have hae : a.comap ((𝓡 2).prod 𝓘(ℝ, ℝ)) e =
      gaugeTransform u (A.comap ((𝓡 2).prod 𝓘(ℝ, ℝ)) π) := by
    rw [MatrixOneForm.comap_gaugeTransform _ (fun i j ↦ (hv.smooth i j).mdifferentiable (by simp))
        (hed.contMDiff.mdifferentiable (by simp)),
      MatrixOneForm.comap_comap _ (hp.mdifferentiable (by simp))
        (hed.contMDiff.mdifferentiable (by simp)),
      show p ∘ e = π from funext fun z ↦ hpπ z.1 z.2,
      show (fun z ↦ v (e z)) = u from funext fun z ↦ hve z.1 z.2]
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = 3 := by simp
  have hA₀s : IsSUConnection A₀ :=
    hA.comap (hπs.comp (contMDiff_id.prodMk contMDiff_const))
  have hYs := hs.comap h3 hp hor hinj hL hfib
  obtain ⟨D, hD, -⟩ := existsUnique_isChernSimonsInvariant o' h3 hn
    (hv.isSUConnection_gaugeTransform (isSUConnection_zero (n := n)))
  obtain ⟨d, rfl⟩ := hv.exists_int_chernSimons h3 hD
  refine ⟨-d, ?_⟩
  have key : ((m * n : ℕ) : ℝ) * s + d = 0 := by
    have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    refine (hYs.gaugeTransform hv hD).eq_zero_of_invariant_direction h3
      (η := fun q ↦ -Ξ q.1) (ζ := fun q ↦ (q.2 : ℂ)) (c := 2 * Real.pi / (m * n : ℕ))
      (fun {W Ψ} hWo hΨ w hw u v ↦
        haflat.curvature_pullback (hΨ.contMDiffAt (hWo.mem_nhds hw)) u v)
      (fun i j ↦ ((hΞ i j).neg).comp contMDiff_fst)
      ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_snd)
      (fun q ↦ ?_) (div_ne_zero Real.two_pi_pos.ne' hLr) ?_
    · rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
    intro q
    obtain ⟨x, z⟩ := q
    obtain ⟨t, ht⟩ : ∃ t, Circle.exp (2 * Real.pi * t / (m * n : ℕ)) = z :=
      ⟨(m * n : ℕ) / (2 * Real.pi) * Complex.arg z, by
        conv_rhs => rw [← Circle.exp_arg z]
        congr 1
        field_simp⟩
    set χ := extChartAt (𝓡 2) x
    set pr : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i.castSucc)
    set ψ : (Fin 3 → ℝ) → S.carrier × ℝ := fun w ↦ (χ.symm (pr w), w 2)
    set U := pr ⁻¹' χ.target
    have hU : IsOpen U := (isOpen_extChartAt_target x).preimage pr.continuous
    have hψ1 : ∀ w ∈ U, ContMDiffAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 2) ∞ (fun w ↦ χ.symm (pr w)) w :=
      fun w hw ↦ ((contMDiffOn_extChartAt_symm x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds hw)).comp w pr.contMDiff.contMDiffAt
    have hψ2 : ∀ w : Fin 3 → ℝ, ContMDiffAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) ∞ (fun w ↦ w 2) w :=
      fun w ↦ (contDiff_apply ℝ ℝ (2 : Fin 3)).contMDiff.contMDiffAt
    have hψ : ∀ w ∈ U, ContMDiffAt 𝓘(ℝ, Fin 3 → ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ ψ w :=
      fun w hw ↦ (hψ1 w hw).prodMk (hψ2 w)
    have hval : ∀ w ∈ U, ∀ b, a.pullback (e ∘ ψ) w b =
        A₀.pullback χ.symm (pr w) (pr b) + b 2 • -Ξ (χ.symm (pr w)) := by
      intro w hw b
      rw [← MatrixOneForm.pullback_comap (hed.contMDiff.mdifferentiable (by simp) _)
        ((hψ w hw).mdifferentiableAt (by simp)), hae]
      show gaugeTransform u _ (ψ w) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ψ w b) = _
      have hd := congrArg (fun L ↦ L b) (mfderiv_prodMk ((hψ1 w hw).mdifferentiableAt (by simp))
        ((hψ2 w).mdifferentiableAt (by simp)))
      refine ((congrArg _ hd :).trans (hB _ _)).trans ?_
      have h1 : A₀.pullback (χ.symm ∘ pr) w b = A₀.pullback χ.symm (pr w) (pr b) := by
        rw [MatrixOneForm.pullback_comp A₀
          (((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
            ((isOpen_extChartAt_target x).mem_nhds hw)).mdifferentiableAt (by simp))
          pr.differentiableAt, pr.fderiv]
      have h2 : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) (fun w : Fin 3 → ℝ ↦ w 2) w b = b 2 := by
        rw [mfderiv_eq_fderiv, (hasFDerivAt_apply (2 : Fin 3) w).fderiv]
        rfl
      rw [← h1]
      exact congrArg₂ (· + ·) rfl (congrArg (· • -Ξ (χ.symm (pr w))) h2)
    set back : EuclideanSpace ℝ (Fin 2) → ℝ → Fin 3 → ℝ := fun y r ↦ ![y 0, y 1, r]
    have hprb : ∀ y r, pr (back y r) = y := fun y r ↦ by
      ext i
      fin_cases i <;> simp [pr, back]
    set σ := (hed (x, t)).localInverse
    have hz : e (x, t) = (x, z) := Prod.ext rfl ht
    have hσ : σ (x, z) = (x, t) := by
      rw [← hz]
      exact (hed (x, t)).localInverse_left_inv (hed (x, t)).localInverse_mem_target
    set O := σ.source ∩ σ ⁻¹' (χ.source ×ˢ univ)
    refine ⟨U, e ∘ ψ, O, fun y ↦ back (χ (σ y).1) (σ y).2, ⟨hU, fun w hw ↦
        (hed.contMDiff.contMDiffAt.comp w (hψ w hw)).contMDiffWithinAt, fun w _ ↦ ?_,
          fun w hw ↦ ?_, fun w hw k ↦ ?_⟩,
      σ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage σ.open_source
        ((isOpen_extChartAt_source x).prod isOpen_univ), ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · show (Circle.exp (2 * Real.pi * w 2 / (m * n : ℕ)) : ℂ) = _
      rw [Circle.coe_exp]
      congr 1
      push_cast
      ring
    · rw [hval w hw, show pr (coordinateVector 2) = 0 by
        ext i; fin_cases i <;> simp [pr, coordinateVector],
        show A₀.pullback χ.symm (pr w) 0 = 0 from
          ((A₀ (χ.symm (pr w))).comp (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) χ.symm
            (pr w)).toLinearMap).map_zero, zero_add]
      simp [coordinateVector]
      rfl
    · ext i j
      set h : EuclideanSpace ℝ (Fin 2) → ℂ := fun y ↦ A₀.pullback χ.symm y (pr (coordinateVector k))
        i j + (coordinateVector k 2 : ℝ) • -Ξ (χ.symm y) i j
      have he : (fun z ↦ a.pullback (e ∘ ψ) z (coordinateVector k) i j) =ᶠ[𝓝 w] h ∘ pr :=
        eventually_of_mem (hU.mem_nhds hw) fun z hz ↦
          congrFun (congrFun (hval z hz (coordinateVector k)) i) j
      have hsymm := (contMDiffOn_extChartAt_symm (I := 𝓡 2) (n := ∞) x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds hw)
      have hh : DifferentiableAt ℝ h (pr w) :=
        ((hA₀s.contDiffOn.contDiffAt_pullback hsymm _ i j).differentiableAt (by simp)).add
          ((((hΞ i j _).comp _ hsymm).contDiffAt.differentiableAt (by simp)).neg.const_smul
            (coordinateVector k 2 : ℝ) :)
      simp only [directionalDerivative, Matrix.of_apply, Matrix.zero_apply, he.fderiv_eq,
        fderiv_comp w hh pr.differentiableAt, pr.fderiv]
      rw [ContinuousLinearMap.comp_apply, show pr (coordinateVector 2) = 0 by
        ext i; fin_cases i <;> simp [pr, coordinateVector], map_zero]
    · refine ⟨hz ▸ (hed (x, t)).localInverse_mem_source, ?_⟩
      rw [mem_preimage, hσ]
      exact ⟨mem_extChartAt_source x, trivial⟩
    · have hσy := (σ.contMDiffOn_toFun.contMDiffAt (σ.open_source.mem_nhds hy.1))
      have hb : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ back p.1 p.2 := by
        refine contDiff_pi.2 fun i ↦ ?_
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst
        · exact contDiff_snd
      have hχ : ContMDiffAt (𝓡 2) (𝓡 2) ∞ χ (σ y).1 :=
        contMDiffAt_extChartAt' (by rw [← extChartAt_source (𝓡 2)]; exact hy.2.1)
      exact (hb.contMDiff.contMDiffAt.comp y ((hχ.comp y (hσy.fst)).prodMk_space
        hσy.snd)).contMDiffWithinAt
    · refine ⟨show pr (back _ _) ∈ χ.target by rw [hprb]; exact χ.map_source hy.2.1, ?_⟩
      show e (χ.symm (pr (back _ _)), _) = y
      rw [hprb, χ.left_inv hy.2.1]
      exact (hed (x, t)).localInverse_right_inv hy.1
  push_cast at key ⊢
  linarith

/-- **Finitely many Chern–Simons invariants of flat connections.** -/
theorem IsMappingTorusProjection.finite_chernSimons [ConnectedSpace S.carrier]
    {M : ClosedOrientedManifold 3} {f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier}
    {π : S.carrier × ℝ → M.carrier} (hπ : IsMappingTorusProjection f π) {m : ℕ} (hm : 0 < m)
    (hfm : (f.toEquiv : Equiv.Perm S.carrier) ^ m = 1) (n : ℕ) :
    Set.Finite {u : UnitAddCircle | ∃ (A : MatrixOneForm (𝓡 3) M.carrier n) (s : ℝ),
      IsSUConnection A ∧ IsFlatConnection A ∧ IsChernSimonsInvariant M.orientation A s ∧
        (s : UnitAddCircle) = u} := by
  refine (Set.finite_range fun j : Fin (m * n) ↦
    (((((j : ℕ) : ℝ) / (m * n : ℕ)) : ℝ) : UnitAddCircle)).subset ?_
  rintro u ⟨A, s, -, hflat, hs, rfl⟩
  obtain ⟨d, hd⟩ := hπ.exists_int_mul_chernSimons hm hfm hflat hs
  have hL : 0 < m * n := Nat.mul_pos hm (by have := hs.1; omega)
  have hL' : (0 : ℤ) < (m * n : ℕ) := by exact_mod_cast hL
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg d hL'.ne')
  have hjL : j < m * n := by exact_mod_cast hj ▸ Int.emod_lt_of_pos d hL'
  refine ⟨⟨j, hjL⟩, ?_⟩
  show ((((j : ℕ) : ℝ) / (m * n : ℕ) : ℝ) : UnitAddCircle) = (s : UnitAddCircle)
  have hsd : s = ((d / (m * n : ℕ) : ℤ) : ℝ) + (j : ℝ) / (m * n : ℕ) := by
    have h : (d : ℝ) = (m * n : ℕ) * ((d / (m * n : ℕ) : ℤ) : ℝ) + j := by
      exact_mod_cast (hj ▸ Int.mul_ediv_add_emod d (m * n : ℕ)).symm
    have hne : ((m * n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
    rw [h] at hd
    generalize ((m * n : ℕ) : ℝ) = L at hne hd ⊢
    field_simp
    linarith
  rw [hsd, AddCircle.coe_add, (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).2
    ⟨d / (m * n : ℕ), zsmul_one _⟩, zero_add]

/-- The trivial connection is flat with invariant zero. -/
theorem exists_flatConnection_chernSimons_zero (M : ClosedOrientedManifold 3) (hn : 2 ≤ n) :
    ∃ A : MatrixOneForm (𝓡 3) M.carrier n,
      IsSUConnection A ∧ IsFlatConnection A ∧ IsChernSimonsInvariant M.orientation A 0 := by
  have h0 := isSUConnection_zero (I := 𝓡 3) (M := M.carrier) (n := n)
  have hp : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (F : V → M.carrier) (z v : V),
      (0 : MatrixOneForm (𝓡 3) M.carrier n).pullback F z v = 0 := fun _ _ _ ↦ rfl
  refine ⟨0, h0, ⟨h0.contDiffOn, fun x y _ u v ↦ ?_⟩, ?_⟩
  · ext i j
    simp [curvature, directionalDerivative, hp]
  obtain ⟨S, hS, -⟩ := existsUnique_isChernSimonsInvariant M.orientation (by simp) hn h0
  obtain ⟨-, -, m, U, g, ρ, -, -, -, rfl⟩ := id hS
  suffices h : ∑ i, chernSimonsIntegral (0 : MatrixOneForm (𝓡 3) M.carrier n) (U i) (g i) (ρ i) = 0
    by rwa [h] at hS
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [chernSimonsIntegral, chernSimonsDensity, directionalDerivative, hp]

end Canon

end
