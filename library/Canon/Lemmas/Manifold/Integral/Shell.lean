/-
Stokes' theorem on a shell about an interior point.
-/
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Canon.Lemmas.Manifold.Integral.ProductStokes
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.Manifold.Integral.Segment
import Canon.Lemmas.Manifold.Integral.TransferEmbedding
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.MorseGeneric
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Sphere.Basic
import Canon.Lemmas.Manifold.Orientation.UniformSign

/-!
# Stokes' theorem on a shell

A top form supported in a spherical shell of the chart at an interior point, where it is `dθ`,
integrates to the difference of the integrals of `θ` over the two bounding spheres, with the sign
of the chart.

* `Manifold.preservesAt_extChartAt_symm`: the orientation which the chart at a point carries.
* `Manifold.preservesAt_polar`: polar coordinates and orientations.
* `Manifold.integral_eq_sub_of_shell`: Stokes' theorem on a shell.
-/

open Set Filter Module Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {n : ℕ}

section Polar

variable {a b : ℝ} [Fact (a < b)]

/-- The differential of polar coordinates. -/
theorem mfderiv_polar (c₀ : EuclideanSpace ℝ (Fin (n + 1)))
    (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (t : Icc a b) (ht : (t : ℝ) < b)
    (v : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin 1)) :
    (mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡 (n + 1))
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Icc a b =>
        c₀ + (q.2 : ℝ) • (q.1 : EuclideanSpace ℝ (Fin (n + 1)))) (u, t) (v, w) :
        EuclideanSpace ℝ (Fin (n + 1))) =
      (t : ℝ) • mvfderiv (𝓡 n) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) u v + w 0 • (u : EuclideanSpace ℝ (Fin (n + 1))) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have h₁ : HasMFDerivAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡 (n + 1))
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Icc a b =>
        (q.1 : EuclideanSpace ℝ (Fin (n + 1)))) (u, t)
      ((mfderiv (𝓡 n) (𝓡 (n + 1)) (Subtype.val :
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) u).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin 1)))) :=
    ((contMDiff_coe_sphere (n := n) (m := ∞) u).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp (u, t) (hasMFDerivAt_fst (I := 𝓡 n) (I' := 𝓡∂ 1) (u, t))
  have h₂ : HasMFDerivAt ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ)
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Icc a b => (q.2 : ℝ)) (u, t)
      ((EuclideanSpace.proj (0 : Fin 1)).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin 1)))) :=
    (hasMFDerivAt_subtypeVal_Icc_of_lt a b ht).comp (u, t)
      (hasMFDerivAt_snd (I := 𝓡 n) (I' := 𝓡∂ 1) (u, t))
  have hΨ : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => c₀ + z.1 • z.2)
      ((t : ℝ) • ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (n + 1))) +
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (n + 1)))).smulRight
          (u : EuclideanSpace ℝ (Fin (n + 1))))
      ((t : ℝ), (u : EuclideanSpace ℝ (Fin (n + 1)))) := by
    have hf := hasFDerivAt_fst (𝕜 := ℝ) (p := ((t : ℝ), (u : EuclideanSpace ℝ (Fin (n + 1)))))
    have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := ((t : ℝ), (u : EuclideanSpace ℝ (Fin (n + 1)))))
    exact (hf.fun_smul hs).const_add c₀
  have h₁₂ : HasMFDerivAt ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1)))
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Icc a b =>
        ((q.2 : ℝ), (q.1 : EuclideanSpace ℝ (Fin (n + 1))))) (u, t)
      (((EuclideanSpace.proj (0 : Fin 1)).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin 1)))).prod
        ((mfderiv (𝓡 n) (𝓡 (n + 1)) (Subtype.val :
          sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) u).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace ℝ (Fin 1))))) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact HasMFDerivAt.prodMk h₂ h₁
  have h := HasMFDerivAt.comp (u, t) hΨ.hasMFDerivAt h₁₂
  rw [show (mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡 (n + 1))
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Icc a b =>
        c₀ + (q.2 : ℝ) • (q.1 : EuclideanSpace ℝ (Fin (n + 1)))) (u, t)) = _ from h.mfderiv]
  rfl

/-- Polar coordinates about a point of Euclidean space preserve or reverse the orientations
according to the parity of the dimension of the sphere. -/
theorem preservesAt_polar (c₀ : EuclideanSpace ℝ (Fin (n + 1)))
    (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (t : Icc a b)
    (ht₀ : 0 < (t : ℝ)) (ht : (t : ℝ) < b) :
    ((sphereOrientation n).prod (Orientation.icc a b)).PreservesAt
      (if Even n then Orientation.euclidean (n + 1) else -Orientation.euclidean (n + 1))
      (fun q => c₀ + (q.2 : ℝ) • (q.1 : EuclideanSpace ℝ (Fin (n + 1)))) (u, t) := by
  classical
  have hS : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hI : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  let bS : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
    finBasis ℝ (EuclideanSpace ℝ (Fin n))
  let bI : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex (finCongr hI.symm)
  let σ := _root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin 1))
  let B := (bS.prod bI).reindex σ
  set L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) := (mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡 (n + 1))
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Icc a b =>
        c₀ + (q.2 : ℝ) • (q.1 : EuclideanSpace ℝ (Fin (n + 1)))) (u, t)).toLinearMap with hL
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) =
      finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by simp
  let e := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  let e' := e.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1)).symm)
  -- the determinant of the image frame
  set D : ℝ := sphereForm n u bS with hD
  have hD0 : D ≠ 0 :=
    AlternatingMap.apply_basis_ne_zero bS (sphereForm n u) (sphereForm_ne_zero n u)
  set C : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun i => L (B (Fin.cast hd.symm i))
  have hC : e'.det C = (-1 : ℝ) ^ n * (t : ℝ) ^ n * D := by
    rw [Basis.det_reindex]
    set w : Fin n → EuclideanSpace ℝ (Fin (n + 1)) := fun j =>
      mvfderiv (𝓡 n) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) u (bS (finCongr hS.symm j))
    have hfr : C ∘ finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1)).symm =
        Fin.snoc ((t : ℝ) • w) (u : EuclideanSpace ℝ (Fin (n + 1))) := by
      funext i
      induction i using Fin.lastCases with
      | last =>
        have hi : σ.symm (Fin.cast hd.symm (finCongr finrank_euclideanSpace_fin.symm
            (Fin.last n))) = Sum.inr (Fin.cast hI.symm 0) := by
          rw [Equiv.symm_apply_eq]
          apply Fin.ext
          simp [σ, _root_.Orientation.finSumFinrankEquiv]
        rw [Fin.snoc_last]
        show L (B _) = _
        rw [Basis.reindex_apply, hi, Basis.prod_apply]
        refine (mfderiv_polar c₀ u t ht _ _).trans ?_
        simp only [bI]
        simp
        refine Eq.trans (congrArg (· + (u : EuclideanSpace ℝ (Fin (n + 1)))) ?_) (zero_add _)
        exact smul_eq_zero_of_right (t : ℝ) (mvfderiv (𝓡 n) (Subtype.val :
          sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) u).map_zero
      | cast i =>
        have hi : σ.symm (Fin.cast hd.symm (finCongr finrank_euclideanSpace_fin.symm
            i.castSucc)) = Sum.inl (Fin.cast hS.symm i) := by
          rw [Equiv.symm_apply_eq]
          apply Fin.ext
          simp [σ, _root_.Orientation.finSumFinrankEquiv]
        rw [Fin.snoc_castSucc]
        show L (B _) = _
        rw [Basis.reindex_apply, hi, Basis.prod_apply]
        refine (mfderiv_polar c₀ u t ht _ _).trans ?_
        simp [w]
        rfl
    rw [hfr, Basis.det_snoc_eq, mul_assoc]
    refine congrArg ((-1 : ℝ) ^ n * ·) ?_
    show _ = _ * e.det (Fin.cons (u : EuclideanSpace ℝ (Fin (n + 1))) w)
    have hcons : (Fin.cons (u : EuclideanSpace ℝ (Fin (n + 1))) ((t : ℝ) • w) :
        Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) =
        fun i => (Fin.cons 1 fun _ => (t : ℝ) : Fin (n + 1) → ℝ) i •
          (Fin.cons (u : EuclideanSpace ℝ (Fin (n + 1))) w : Fin (n + 1) → _) i := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [hcons, AlternatingMap.map_smul_univ, Fin.prod_univ_succ]
    simp [w]
  have hC0 : e'.det C ≠ 0 := by
    rw [hC]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ ht₀.ne')) hD0
  obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det e').2 (isUnit_iff_ne_zero.2 hC0)
  let c := Basis.mk hli hsp.ge
  have hc : ∀ i, c i = C i := Basis.mk_apply hli hsp.ge
  let A := B.equiv c (finCongr hd)
  have hA : ∀ v, A v = L v := fun v => LinearMap.congr_fun (B.ext fun i => by
    simp [A, hc, C] : (A : _ →ₗ[ℝ] _) = L) v
  refine ⟨A, hA, ?_⟩
  have hAB : _root_.Orientation.reindex ℝ _ (finCongr A.finrank_eq)
      (_root_.Orientation.map _ A B.orientation) = c.orientation := by
    rw [← Basis.orientation_map, ← Basis.orientation_reindex]
    refine congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => ?_)
    rw [Basis.reindex_apply, Basis.map_apply, hA, hc]
    rfl
  have hbI : bI.orientation = (Orientation.icc a b).toFun t :=
    (Orientation.icc_toFun_of_lt ht).symm
  have hc_pos : ∀ _ : 0 < e'.det C, c.orientation =
      (Orientation.euclidean (n + 1)).toFun (c₀ + (t : ℝ) • (u : _)) := fun h => by
    refine ((Basis.orientation_eq_iff_det_pos e' c).2 ?_).symm.trans
      (Basis.orientation_reindex _ _)
    rwa [show ⇑c = C from funext hc]
  have hc_neg : ∀ _ : e'.det C < 0, c.orientation =
      -(Orientation.euclidean (n + 1)).toFun (c₀ + (t : ℝ) • (u : _)) := fun h => by
    rw [show (Orientation.euclidean (n + 1)).toFun (c₀ + (t : ℝ) • (u : _)) = e'.orientation
      from (Basis.orientation_reindex _ _).symm]
    refine (c.orientation_eq_or_eq_neg e'.orientation).elim (fun he => ?_) fun he => ?_
    · have := (Basis.orientation_eq_iff_det_pos e' c).1 he
      rw [show ⇑c = C from funext hc] at this
      exact absurd this h.not_gt
    · rw [he]
      exact (_root_.Orientation.neg_neg_eq _).symm
  have htn : 0 < (t : ℝ) ^ n := pow_pos ht₀ n
  show _root_.Orientation.reindex ℝ _ _ (_root_.Orientation.map _ A
    (_root_.Orientation.prod ((sphereOrientation n).toFun u) ((Orientation.icc a b).toFun t))) = _
  rw [← hbI]
  rcases hD0.lt_or_gt with hneg | hpos
  · have hu : (sphereOrientation n).toFun u = -bS.orientation := by
      rcases bS.orientation_eq_or_eq_neg ((sphereOrientation n).toFun u) with h | h
      · have := (basis_orientation_eq_sphereOrientation_iff n u bS).1 h.symm
        rw [← sphereForm_apply] at this
        exact absurd this hneg.not_gt
      · exact h
    rw [hu, _root_.Orientation.prod_neg_left, _root_.Orientation.prod_basis_orientation]
    refine (Orientation.reindex_map_neg A.finrank_eq A _).trans ?_
    refine (congrArg (-·) hAB).trans ?_
    rcases Nat.even_or_odd n with hn | hn
    · rw [if_pos hn, hc_neg (by rw [hC, hn.neg_one_pow, one_mul]; nlinarith)]
      exact neg_neg _
    · rw [if_neg (Nat.not_even_iff_odd.2 hn),
        hc_pos (by rw [hC, hn.neg_one_pow]; nlinarith)]
      rfl
  · have hu : (sphereOrientation n).toFun u = bS.orientation := by
      refine ((basis_orientation_eq_sphereOrientation_iff n u bS).2 ?_).symm
      rw [← sphereForm_apply]
      exact hpos
    rw [hu, _root_.Orientation.prod_basis_orientation]
    refine hAB.trans ?_
    rcases Nat.even_or_odd n with hn | hn
    · rw [if_pos hn, hc_pos (by rw [hC, hn.neg_one_pow, one_mul]; positivity)]
    · rw [if_neg (Nat.not_even_iff_odd.2 hn),
        hc_neg (by rw [hC, hn.neg_one_pow]; nlinarith)]
      rfl

end Polar

/-- Reversing the orientation changes the sign of the integral. -/
theorem integral_orientation_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] [T2Space X] [SigmaCompactSpace X] (o : Orientation I X) {k : ℕ}
    (α : (y : X) → TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ) :
    integral I (-o) α = -integral I o α := by
  by_cases h : k = finrank ℝ E
  · rw [integral, integral, dif_pos h, dif_pos h]
    exact chartSum_neg_orientation _ o α h _ _ _ id
  · rw [integral, integral, dif_neg h, dif_neg h, neg_zero]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] (oM : Orientation (𝓡∂ (n + 1)) M) {x : M}

/-- The inverse of the chart at an interior point has the identity as differential at the
coordinates of the point. -/
theorem mfderiv_extChartAt_symm_self
    (hx : extChartAt (𝓡∂ (n + 1)) x x ∈ interior (extChartAt (𝓡∂ (n + 1)) x).target)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    (mfderiv (𝓡 (n + 1)) (𝓡∂ (n + 1)) (extChartAt (𝓡∂ (n + 1)) x).symm
      (extChartAt (𝓡∂ (n + 1)) x x) v : EuclideanSpace ℝ (Fin (n + 1))) = v := by
  set e := extChartAt (𝓡∂ (n + 1)) x
  have hs : MDifferentiableAt (𝓡 (n + 1)) (𝓡∂ (n + 1)) e.symm (e x) :=
    ((isLocalDiffeomorphAt_extChartAt_symm x hx).contMDiffAt).mdifferentiableAt (by simp)
  have he : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡 (n + 1)) e (e.symm (e x)) := by
    rw [e.left_inv (mem_extChartAt_source x)]
    exact mdifferentiableAt_extChartAt (mem_chart_source _ x)
  have hid : (e ∘ e.symm) =ᶠ[𝓝 (e x)] id := by
    filter_upwards [isOpen_interior.mem_nhds hx] with z hz
    exact e.right_inv (interior_subset hz)
  have h := congrArg (fun L => L v) ((mfderiv_comp (e x) he hs).symm.trans hid.mfderiv_eq)
  rw [mfderiv_id] at h
  have key : ∀ y, y = x → ∀ w : EuclideanSpace ℝ (Fin (n + 1)),
      (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) e y w : EuclideanSpace ℝ (Fin (n + 1))) = w := by
    rintro y rfl w
    exact congrArg (fun L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) =>
      L w) mfderiv_extChartAt_self
  exact ((key _ (e.left_inv (mem_extChartAt_source x)) _).symm.trans h)

/-- The orientation which the chart at an interior point carries to its neighbourhood. -/
theorem preservesAt_extChartAt_symm {V : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hV : IsPreconnected V) (hVt : V ⊆ interior (extChartAt (𝓡∂ (n + 1)) x).target)
    (hxV : extChartAt (𝓡∂ (n + 1)) x x ∈ V) {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ V) :
    (Orientation.euclidean (n + 1)).PreservesAt
      (if frameSign (oM.toFun x) (fun i =>
          (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
            EuclideanSpace ℝ (Fin (n + 1)))) = 1 then oM else -oM)
      (extChartAt (𝓡∂ (n + 1)) x).symm z := by
  classical
  set e := extChartAt (𝓡∂ (n + 1)) x
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
      (EuclideanSpace ℝ (Fin (n + 1))) :=
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1)).symm)
  have hb : (fun i => (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
      EuclideanSpace ℝ (Fin (n + 1)))) = ⇑b := by
    funext i
    simp [b]
  set o' := if frameSign (oM.toFun x) (fun i =>
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
        EuclideanSpace ℝ (Fin (n + 1)))) = 1 then oM else -oM with ho'
  have ho : o'.toFun x = b.orientation := by
    rw [ho', hb]
    rcases b.orientation_eq_or_eq_neg (oM.toFun x) with h | h
    · rw [if_pos (show frameSign (oM.toFun x) ⇑b = 1 from if_pos ⟨b, rfl, h.symm⟩)]
      exact h
    · have hne : ¬ frameSign (oM.toFun x) ⇑b = 1 := by
        rw [h]
        intro h1
        have := (frameSign_neg_orientation_basis b).symm.trans h1
        norm_num at this
      rw [if_neg hne]
      show -oM.toFun x = _
      rw [h]
      exact _root_.Orientation.neg_neg_eq _
  have hfin : (Orientation.euclidean (n + 1)).toFun (e x) = b.orientation :=
    (Basis.orientation_reindex _ _).symm
  have key : ∀ y, y = x → ∀ A : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)), (∀ w, A w = w) →
      _root_.Orientation.reindex ℝ _ (finCongr A.finrank_eq)
        (_root_.Orientation.map _ A ((Orientation.euclidean (n + 1)).toFun (e x))) =
          o'.toFun y := by
    rintro y rfl A hA
    rw [ho, hfin, ← Basis.orientation_map, ← Basis.orientation_reindex]
    refine congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => ?_)
    rw [Basis.reindex_apply, Basis.map_apply, hA]
    rfl
  have hx : e x ∈ interior e.target := hVt hxV
  have h₀ : (Orientation.euclidean (n + 1)).PreservesAt o' e.symm (e x) :=
    ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (n + 1))),
      fun w => (mfderiv_extChartAt_symm_self hx w).symm,
      key _ (e.left_inv (mem_extChartAt_source x)) _ fun _ => rfl⟩
  exact h₀.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hV
    (fun y hy => isLocalDiffeomorphAt_extChartAt_symm x (hVt hy)) hxV hz

variable [T2Space M] [CompactSpace M]

/-- **Stokes' theorem on a shell.** -/
theorem integral_eq_sub_of_shell {a a' b' b : ℝ} (ha : 0 < a) (haa : a < a') (hbb : b' < b)
    (hab : a < b)
    (hball : closedBall (extChartAt (𝓡∂ (n + 1)) x x) b ⊆
      interior (extChartAt (𝓡∂ (n + 1)) x).target)
    {α : (y : M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡∂ (n + 1)) α)
    {θ : (y : M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin n]→L[ℝ] ℝ}
    (hθ : IsSmoothForm (𝓡∂ (n + 1)) θ)
    (hαθ : ∀ z, dist z (extChartAt (𝓡∂ (n + 1)) x x) ∈ Icc a b →
      α ((extChartAt (𝓡∂ (n + 1)) x).symm z) =
        extDeriv (𝓡∂ (n + 1)) θ ((extChartAt (𝓡∂ (n + 1)) x).symm z))
    (hsupp : ∀ y, (∀ z, dist z (extChartAt (𝓡∂ (n + 1)) x x) ∈ Icc a' b' →
      y ≠ (extChartAt (𝓡∂ (n + 1)) x).symm z) → α y = 0) :
    integral (𝓡∂ (n + 1)) oM α =
      frameSign (oM.toFun x) (fun i =>
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
          EuclideanSpace ℝ (Fin (n + 1)))) *
      (integral (𝓡 n) (sphereOrientation n)
          (pullback (𝓡 n) (𝓡∂ (n + 1)) (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
            (extChartAt (𝓡∂ (n + 1)) x).symm (extChartAt (𝓡∂ (n + 1)) x x +
              b • (u : EuclideanSpace ℝ (Fin (n + 1))))) θ) -
        integral (𝓡 n) (sphereOrientation n)
          (pullback (𝓡 n) (𝓡∂ (n + 1)) (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
            (extChartAt (𝓡∂ (n + 1)) x).symm (extChartAt (𝓡∂ (n + 1)) x x +
              a • (u : EuclideanSpace ℝ (Fin (n + 1))))) θ)) := by
  classical
  have hfact : Fact (a < b) := ⟨hab⟩
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  set e := extChartAt (𝓡∂ (n + 1)) x
  set c₀ := e x
  set A : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Icc a b →
      EuclideanSpace ℝ (Fin (n + 1)) :=
    fun q => c₀ + (q.2 : ℝ) • (q.1 : EuclideanSpace ℝ (Fin (n + 1))) with hA
  have hdist : ∀ q, dist (A q) c₀ = (q.2 : ℝ) := fun q => by
    rw [hA, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere q.1, mul_one,
      Real.norm_eq_abs, abs_of_pos (ha.trans_le q.2.2.1)]
  have hAt : ∀ q, A q ∈ interior e.target := fun q =>
    hball (mem_closedBall.2 ((hdist q).le.trans q.2.2.2))
  have hAs : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) (𝓡 (n + 1)) ∞ A := by
    have h₂ : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
        fun q : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Icc a b => (q.2 : ℝ) :=
      contMDiff_subtypeVal_Icc.comp contMDiff_snd
    exact contMDiff_const.add (h₂.smul (contMDiff_coe_sphere.comp contMDiff_fst))
  set P := fun q => e.symm (A q) with hP
  have hPs : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) ∞ P :=
    (contMDiffOn_extChartAt_symm x).comp_contMDiff hAs fun q => interior_subset (hAt q)
  set U : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Icc a b) :=
    {q | a < (q.2 : ℝ) ∧ (q.2 : ℝ) < b}
  have hU : IsOpen U := (isOpen_lt continuous_const
    (continuous_subtype_val.comp continuous_snd)).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  set K : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Icc a b) :=
    {q | a' ≤ (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ b'}
  have hK : IsCompact K := ((isClosed_le continuous_const
    (continuous_subtype_val.comp continuous_snd)).inter
      (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)).isCompact
  have hKU : K ⊆ U := fun q hq => ⟨haa.trans_le hq.1, hq.2.trans_lt hbb⟩
  have hint : ∀ q ∈ U, ((𝓡 n).prod (𝓡∂ 1)).IsInteriorPoint q := fun q hq => by
    show q ∈ ((𝓡 n).prod (𝓡∂ 1)).interior _
    rw [ModelWithCorners.interior_prod]
    exact ⟨BoundarylessManifold.isInteriorPoint, Icc_isInteriorPoint_interior hq⟩
  have hinj : InjOn P U := fun q hq q' hq' h => by
    have hA' : A q = A q' := e.symm.injOn (interior_subset (hAt q)) (interior_subset (hAt q')) h
    have ht : (q.2 : ℝ) = q'.2 := by rw [← hdist q, hA', hdist q']
    have hu : (q.1 : EuclideanSpace ℝ (Fin (n + 1))) = q'.1 := by
      have h1 := add_left_cancel hA'
      rw [ht] at h1
      exact smul_right_injective _ (ha.trans_le q'.2.2.1).ne' h1
    exact Prod.ext (Subtype.ext hu) (Subtype.ext ht)
  -- the orientation
  set s := frameSign (oM.toFun x) (fun i =>
    (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
      EuclideanSpace ℝ (Fin (n + 1)))) with hs
  have hsc : s = 1 ∨ s = -1 := by
    rw [hs]; unfold frameSign; split_ifs <;> simp
  set o₁ := if s = 1 then oM else -oM
  set o₂ := if Even n then o₁ else -o₁
  have hV : IsPreconnected (ball c₀ b) := (convex_ball c₀ b).isPreconnected
  have hor : ∀ q ∈ U, ((sphereOrientation n).prod (Orientation.icc a b)).PreservesAt o₂ P q := by
    intro q hq
    have hchart := preservesAt_extChartAt_symm oM hV (ball_subset_closedBall.trans hball)
      (mem_ball_self (ha.trans hab)) (z := A q) (mem_ball.2 ((hdist q).le.trans_lt hq.2))
    have hpol := preservesAt_polar c₀ q.1 q.2 (ha.trans hq.1) hq.2
    have hd₁ : MDifferentiableAt (𝓡 (n + 1)) (𝓡∂ (n + 1)) e.symm (A q) :=
      ((isLocalDiffeomorphAt_extChartAt_symm x (hAt q)).contMDiffAt).mdifferentiableAt (by simp)
    have hd₂ := hAs.mdifferentiable (show (∞ : WithTop ℕ∞) ≠ 0 by simp) q
    by_cases hn : Even n
    · rw [if_pos hn] at hpol
      simp only [o₂, if_pos hn]
      exact Orientation.PreservesAt.comp hchart hpol hd₁ hd₂
    · rw [if_neg hn] at hpol
      simp only [o₂, if_neg hn]
      exact Orientation.PreservesAt.comp (Orientation.preservesAt_neg_neg_iff.2 hchart) hpol hd₁
        hd₂
  have hzero : ∀ q ∉ K, pullback ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) P α q = 0 := by
    intro q hq
    ext v
    rw [pullback_apply, hsupp (P q) fun z hz he => hq ?_]
    · rfl
    · have hzt : z ∈ e.target := interior_subset
        (hball (mem_closedBall.2 (hz.2.trans hbb.le)))
      have := e.symm.injOn (interior_subset (hAt q)) hzt he
      show a' ≤ (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ b'
      rw [← hdist q, this]
      exact hz
  have himage : ∀ y ∉ P '' K, α y = 0 := fun y hy => by
    refine hsupp y fun z hz he => hy ?_
    have hz0 : z - c₀ ≠ 0 := fun h => by
      rw [dist_eq_norm, h, norm_zero] at hz
      exact absurd hz.1 (ha.trans haa).not_ge
    have hn1 : ‖(‖z - c₀‖⁻¹ • (z - c₀))‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hz0
    have hmem : dist z c₀ ∈ Icc a b := ⟨haa.le.trans hz.1, hz.2.trans hbb.le⟩
    refine ⟨(⟨_, mem_sphere_zero_iff_norm.2 hn1⟩, ⟨dist z c₀, hmem⟩), hz, ?_⟩
    rw [he]
    show e.symm (c₀ + dist z c₀ • (‖z - c₀‖⁻¹ • (z - c₀))) = e.symm z
    rw [dist_eq_norm, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz0), one_smul,
      add_sub_cancel]
  have htr := integral_eq_integral_of_injOn ((sphereOrientation n).prod (Orientation.icc a b)) o₂
    hU hK hKU hint hPs.contMDiffOn hinj hor hα
    (b := pullback ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) P α) (fun q _ => rfl) hzero himage
  -- Stokes on the product
  have hd : pullback ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) P α =
      extDeriv ((𝓡 n).prod (𝓡∂ 1)) (pullback ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) P θ) := by
    rw [extDeriv_pullback hθ hPs]
    funext q
    ext v
    rw [pullback_apply, pullback_apply, hαθ (A q) (by rw [hdist q]; exact q.2.2)]
  let : ChartedSpace (EuclideanHalfSpace (0 + 1)) (Icc a b) :=
    inferInstanceAs (ChartedSpace (EuclideanHalfSpace 1) (Icc a b))
  have : IsManifold (𝓡∂ (0 + 1)) ∞ (Icc a b) :=
    inferInstanceAs (IsManifold (𝓡∂ 1) ∞ (Icc a b))
  let za : Icc a b := ⟨a, left_mem_Icc.2 hab.le⟩
  let zb : Icc a b := ⟨b, right_mem_Icc.2 hab.le⟩
  set j₀ := Sum.elim (fun _ : EuclideanSpace ℝ (Fin 0) => za)
    (fun _ : EuclideanSpace ℝ (Fin 0) => zb)
  have hbd := Orientation.isBoundary_endpoints_icc a b (z₀ := za) (z₁ := zb) rfl rfl
  have hj₀ : ContMDiff (𝓡 0) (𝓡∂ 1) ∞ j₀ := ContMDiff.sumElim contMDiff_const contMDiff_const
  have hSdim : n = finrank ℝ (EuclideanSpace ℝ (Fin n)) := finrank_euclideanSpace_fin.symm
  have hm : n + 1 = finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) := by simp
  have hmQ : n = finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 0)) := by simp
  have hst := integral_extDeriv_prod_eq_right (oM := sphereOrientation n)
    (oN := Orientation.icc a b)
    (oQ := (-Orientation.euclidean 0).sum (Orientation.euclidean 0)) (j := j₀) hj₀ (a := n) (l := 0)
    (fun k hk η hη => integral_extDeriv_eq_zero _ (by simpa using hk) hη)
    (fun η hη => hbd.integral_extDeriv_eq hj₀ hη) hSdim finrank_euclideanSpace_fin.symm
    finrank_euclideanSpace_fin.symm hm (hθ.pullback hPs)
  set g : ℝ → ℝ := fun r => integral (𝓡 n) (sphereOrientation n)
    (pullback (𝓡 n) (𝓡∂ (n + 1)) (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      e.symm (c₀ + r • (u : EuclideanSpace ℝ (Fin (n + 1))))) θ)
  have hQ : integral ((𝓡 n).prod (𝓡 0)) ((sphereOrientation n).prod
      ((-Orientation.euclidean 0).sum (Orientation.euclidean 0)))
      (pullback ((𝓡 n).prod (𝓡 0)) ((𝓡 n).prod (𝓡∂ 1)) (Prod.map id j₀)
        (pullback ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) P θ)) = g b - g a := by
    have hid : ContMDiff ((𝓡 n).prod (𝓡 0)) ((𝓡 n).prod (𝓡∂ 1)) ∞
        (Prod.map id j₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × _ → _) :=
      contMDiff_id.prodMap hj₀
    rw [← pullback_comp (hPs.mdifferentiable (by simp)) (hid.mdifferentiable (by simp))]
    rw [integral_prod_eq_integral_integral_swap _ _ hSdim finrank_euclideanSpace_fin.symm hmQ
      ((hθ.pullback (hPs.comp hid)).continuousInCharts _)
      (α := fun q => ContinuousAlternatingMap.constOfIsEmpty ℝ
        (TangentSpace (𝓡 0) q) (Fin 0) (g (j₀ q : ℝ)))
      (β := fun q _ => pullback (𝓡 n) (𝓡∂ (n + 1))
        (fun u => e.symm (c₀ + (j₀ q : ℝ) • (u : EuclideanSpace ℝ (Fin (n + 1))))) θ)
      (fun u q v w => ?_) (fun q w => rfl), integral_endpoints]
    · rfl
    · have hmkq : MDifferentiable (𝓡 n) ((𝓡 n).prod (𝓡 0))
          (fun u' : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => (u', q)) :=
        (contMDiff_id.prodMk contMDiff_const :
          ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 0)) ∞
            (fun u' : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => (u', q))).mdifferentiable
          (by simp)
      rw [show (fun u' : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
            e.symm (c₀ + (j₀ q : ℝ) • (u' : EuclideanSpace ℝ (Fin (n + 1))))) =
          (P ∘ Prod.map id j₀) ∘ (fun u' => (u', q)) from rfl,
        pullback_comp ((hPs.comp hid).mdifferentiable (by simp)) hmkq]
      rw [pullback_apply (f := fun u' => (u', q))]
      refine congrArg _ (funext fun i => ?_)
      rw [mfderiv_prod_left]
      rw [show concatFrame v w (Fin.cast hmQ i) = _ from congrFun (concatFrame_eq_elimVectors v w
        (Nat.add_zero n) hSdim finrank_euclideanSpace_fin.symm hmQ) i]
      show Sum.elim _ _ ((ContinuousAlternatingMap.appendSlots (Nat.add_zero n)).symm i) = _
      rw [show (ContinuousAlternatingMap.appendSlots (Nat.add_zero n)).symm i = Sum.inl i from by
        rw [Equiv.symm_apply_eq]; rfl]
      rfl
  rw [← hd, htr, hQ, smul_eq_mul] at hst
  have hpar : integral (𝓡∂ (n + 1)) oM α = s * ((-1 : ℝ) ^ n * integral (𝓡∂ (n + 1)) o₂ α) := by
    have h₁ : integral (𝓡∂ (n + 1)) o₁ α = s * integral (𝓡∂ (n + 1)) oM α := by
      by_cases h1 : s = 1
      · rw [show o₁ = oM from if_pos h1, h1, one_mul]
      · have hm1 : s = -1 := hsc.resolve_left h1
        rw [show o₁ = -oM from if_neg h1, hm1, integral_orientation_neg, neg_one_mul]
    have hs2 : s * s = 1 := by
      rcases hsc with h | h <;> rw [h] <;> norm_num
    rcases Nat.even_or_odd n with hn | hn
    · rw [show o₂ = o₁ from if_pos hn, hn.neg_one_pow, one_mul, h₁, ← mul_assoc, hs2, one_mul]
    · rw [show o₂ = -o₁ from if_neg (Nat.not_even_iff_odd.2 hn), hn.neg_one_pow,
        integral_orientation_neg, h₁, neg_one_mul, neg_neg, ← mul_assoc, hs2, one_mul]
  rw [hpar, hst, ← mul_assoc ((-1 : ℝ) ^ n), ← pow_add, Even.neg_one_pow ⟨n, rfl⟩, one_mul]

end Manifold
