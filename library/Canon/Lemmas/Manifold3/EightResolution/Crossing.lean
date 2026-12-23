/-
The dual class of a sphere has value one, up to sign, on the sphere it is plumbed to.
-/
import Canon.Lemmas.Manifold3.EightResolution.CoreClass

/-!
# Two plumbed spheres

The sphere number `k` of an arm meets its parent once, where its fibre over `0` is the trace of
the parent.  Hence its dual class has value `1` or `-1` on the cycle of the parent.

* `Manifold3.EightResolution.Stage.value_coreCycle_parent`
-/

open CategoryTheory Simplicial Opposite Set Topology Filter Module AlgebraicTopology
  ComplexConjugate
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

namespace EightResolution

/-- A triangle around the origin. -/
def centredTriangle : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[-1, -1], !₂[1, 0], !₂[0, 1]]

/-- A map of the plane to the sphere with an ambient left inverse at `p` has invertible derivative
there in the chart. -/
theorem exists_hasFDerivAt_extChartAt_of_leftInverse
    (g : C(EuclideanSpace ℝ (Fin 2), Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hg : ContDiff ℝ ∞ fun u => (g u : EuclideanSpace ℝ (Fin 3))) (p : EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) (hh : DifferentiableAt ℝ h (g p).1)
    (hinv : ∀ u, h (g u).1 = u) :
    ∃ L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun u => extChartAt (𝓡 2) (g p) (g u))
        (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) p := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hgm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ g :=
    ContMDiff.codRestrict_sphere hg.contMDiff fun u => (g u).2
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u =>
    extChartAt (𝓡 2) (g p) (g u)
  have hfd : DifferentiableAt ℝ f p := by
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ f p :=
      (contMDiffAt_extChartAt.comp p (hgm p) :)
    exact h1.contDiffAt.differentiableAt (by simp)
  let H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y =>
    h (((extChartAt (𝓡 2) (g p)).symm y).1)
  have hHd : DifferentiableAt ℝ H (f p) := by
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞
        (extChartAt (𝓡 2) (g p)).symm (f p) :=
      (contMDiffOn_extChartAt_symm (g p)).contMDiffAt
        (extChartAt_target_mem_nhds' (mem_extChartAt_source (g p) |> (extChartAt (𝓡 2) (g p)).map_source))
    have h2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun y => (((extChartAt (𝓡 2) (g p)).symm y).1 : EuclideanSpace ℝ (Fin 3))) (f p) :=
      (contMDiff_coe_sphere _).comp (f p) h1
    have h3 : DifferentiableAt ℝ
        (fun y => (((extChartAt (𝓡 2) (g p)).symm y).1 : EuclideanSpace ℝ (Fin 3))) (f p) :=
      h2.contDiffAt.differentiableAt (by simp)
    have hp : ((extChartAt (𝓡 2) (g p)).symm (f p)).1 = (g p).1 := by
      simp [f]
    exact (hp ▸ hh : DifferentiableAt ℝ h ((extChartAt (𝓡 2) (g p)).symm (f p)).1).comp (f p) h3
  have hid : (fderiv ℝ H (f p)).comp (fderiv ℝ f p) = ContinuousLinearMap.id ℝ _ := by
    refine (hHd.hasFDerivAt.comp p hfd.hasFDerivAt).unique
      ((hasFDerivAt_id p).congr_of_eventuallyEq ?_)
    filter_upwards [g.continuous.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓡 2) (g p))] with u hu
    simp only [Function.comp_apply, H, f]
    rw [(extChartAt (𝓡 2) (g p)).left_inv hu]
    exact hinv u
  have hinj : Function.Injective (fderiv ℝ f p) := fun v w hvw => by
    have := congrArg (fderiv ℝ H (f p)) hvw
    rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hid] at this
  exact ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ f p).toLinearMap hinj).toContinuousLinearEquiv,
    hfd.hasFDerivAt⟩

/-- **A fundamental cycle near a point is a triangle, up to sign.** -/
theorem exists_homologousRel_triangle
    {o : Manifold.Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    {μ : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2}
    (hμ : Manifold.IsFundamentalCycle o μ)
    (g : C(EuclideanSpace ℝ (Fin 2), Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (huniq : ∀ u, g u = g 0 → u = 0)
    (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hL : HasFDerivAt (fun u => extChartAt (𝓡 2) (g 0) (g u))
      (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ HomologousRel {g 0}ᶜ μ
      (Finsupp.single (SingularSimplex.affineSimplex g centredTriangle) s) := by
  have hx : (𝓡 2).IsInteriorPoint (g 0) := BoundarylessManifold.isInteriorPoint
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have ha : LinearIndependent ℝ
      ![centredTriangle 1 - centredTriangle 0, centredTriangle 2 - centredTriangle 0] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hst
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hst
    simp [centredTriangle] at h0 h1
    exact ⟨by linarith, by linarith⟩
  have hedge : ∀ j : Fin 2, ![centredTriangle 1 - centredTriangle 0,
      centredTriangle 2 - centredTriangle 0] j = centredTriangle j.succ - centredTriangle 0 :=
    fun j => by fin_cases j <;> rfl
  have hli : LinearIndependent ℝ fun i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) =>
      L (![centredTriangle 1 - centredTriangle 0, centredTriangle 2 - centredTriangle 0]
        (finCongr hfin i)) :=
    (ha.map' (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (LinearMap.ker_eq_bot.2 L.injective)).comp _ (finCongr hfin).injective
  have hne : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨⟨0, by rw [hfin]; norm_num⟩⟩
  have hfd : FiniteDimensional ℝ (TangentSpace (𝓡 2) (g 0)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) (g 0)) :=
    (basisOfLinearIndependentOfCardEqFinrank hli (Fintype.card_fin _) :
      Basis _ ℝ (EuclideanSpace ℝ (Fin 2)))
  have hb : ∀ (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) (k : Fin 3),
      (k : ℕ) = i + 1 → b i = L (centredTriangle k - centredTriangle 0) := by
    intro i k hk
    have hk' : k = (finCongr hfin i).succ := Fin.ext (by simpa using hk)
    have hbi : b i = L (![centredTriangle 1 - centredTriangle 0,
        centredTriangle 2 - centredTriangle 0] (finCongr hfin i)) :=
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli (Fintype.card_fin _)) i
    rw [hbi, hedge, hk']
  obtain ⟨s, hs1, hs⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (b.orientation = o.toFun (g 0) ∧ s = 1 ∨
      b.orientation = -o.toFun (g 0) ∧ s = -1) := by
    rcases _root_.Orientation.eq_or_eq_neg b.orientation (o.toFun (g 0))
      (Fintype.card_fin _) with h | h
    · exact ⟨1, Or.inl rfl, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨-1, Or.inr rfl, Or.inr ⟨h, rfl⟩⟩
  refine ⟨s, hs1, ?_⟩
  refine Manifold.IsLocalCycleAt.homologousRel hfin hx (hμ.2.2 _ hx) ?_
  exact Manifold.isLocalCycleAt_single_affineSimplexOn (o := o) hfin
    (g.continuous.continuousOn (s := Set.univ)) Filter.univ_mem hx (fun q _ h => huniq q h) L hL
    centredTriangle (fun _ => Set.mem_univ _) stdSimplex.barycenter
    (fun k => lt_of_lt_of_eq (by positivity)
      (stdSimplex.barycenter_apply (𝕜 := ℝ) (X := Fin 3) k).symm)
    (by
      have hbar : ∀ k : Fin 3, (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) k = (3 : ℝ)⁻¹ :=
        fun k => (stdSimplex.barycenter_apply (𝕜 := ℝ) (X := Fin 3) k).trans (by simp)
      rw [SingularSimplex.affine_apply, Fin.sum_univ_three, hbar, hbar, hbar]
      ext j
      fin_cases j <;> simp [centredTriangle]) b hb s hs

/-- The coordinate of a fibre. -/
def fibreCoord (u : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((u 0 / 32 : ℝ) : ℂ) - ((u 1 / 32 : ℝ) : ℂ) * Complex.I

/-- The inverse of the coordinate of a fibre. -/
def fibreCoordInv (a : ℂ) : EuclideanSpace ℝ (Fin 2) := !₂[32 * a.re, -(32 * a.im)]

/-- The inverse undoes the coordinate. -/
theorem fibreCoordInv_fibreCoord (u : EuclideanSpace ℝ (Fin 2)) :
    fibreCoordInv (fibreCoord u) = u := by
  ext i
  fin_cases i <;> simp [fibreCoordInv, fibreCoord] <;> ring

/-- The trace of a fibre on the parent is an affine coordinate of the parent sphere. -/
theorem crossing_cases (i : Fin 3) (k : ℕ) :
    (∃ c : ℂ, ∀ a, crossing i k a = Ruled.inr (0, a + c)) ∨
      ∀ a, crossing i k a = Ruled.inl (a, 0) := by
  cases k with
  | succ k => exact Or.inr fun _ => rfl
  | zero =>
    fin_cases i
    · exact Or.inl ⟨0, fun a => by simp [crossing]⟩
    · exact Or.inl ⟨1, fun a => by simp [crossing]⟩
    · exact Or.inr fun a => by simp [crossing]

/-- The trace of a fibre lies on the zero section. -/
theorem crossing_mem_zeroSection (i : Fin 3) (k : ℕ) (a : ℂ) :
    crossing i k a ∈ Ruled.zeroSection := by
  rcases crossing_cases i k with ⟨c, h⟩ | h <;> rw [h]
  · exact Ruled.inr_mem_zeroSection.2 rfl
  · exact Ruled.inl_mem_zeroSection.2 rfl

/-- The trace of a fibre depends continuously on the point. -/
theorem continuous_crossing (i : Fin 3) (k : ℕ) : Continuous (crossing i k) := by
  rcases crossing_cases i k with ⟨c, h⟩ | h <;> rw [funext h]
  · exact Ruled.isOpenEmbedding_inr.continuous.comp (by fun_prop)
  · exact Ruled.isOpenEmbedding_inl.continuous.comp (by fun_prop)

/-- The trace of a fibre in the sphere. -/
def crossingParam (i : Fin 3) (k : ℕ) :
    C(EuclideanSpace ℝ (Fin 2), Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨fun u => Ruled.baseMap (crossing i k (fibreCoord u)),
    Ruled.baseMap.continuous.comp ((continuous_crossing i k).comp (by unfold fibreCoord; fun_prop))⟩

/-- A point of the sphere with given stereographic coordinate, as a smooth function of it. -/
theorem contDiff_chartVec : ContDiff ℝ ∞ Ruled.zeroChartVec ∧ ContDiff ℝ ∞ Ruled.inftyChartVec := by
  have hn : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq z := by
    rw [show (fun z : ℂ => Complex.normSq z) = fun z => z.re * z.re + z.im * z.im from
      funext Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hi : ContDiff ℝ ∞ fun z : ℂ => (1 + Complex.normSq z)⁻¹ :=
    (contDiff_const.add hn).inv fun z =>
      (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg z)).ne'
  refine ⟨hi.smul ?_, hi.smul ?_⟩ <;>
  · refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [sectionPoint] <;>
      first
        | exact contDiff_const.mul Complex.reCLM.contDiff
        | exact contDiff_const.mul Complex.imCLM.contDiff
        | exact (contDiff_const.mul Complex.imCLM.contDiff).neg
        | exact hn.sub contDiff_const
        | exact contDiff_const.sub hn

/-- The trace of a fibre in the sphere is smooth and has an ambient left inverse. -/
theorem exists_leftInverse_crossingParam (i : Fin 3) (k : ℕ) :
    ContDiff ℝ ∞ (fun u => (crossingParam i k u : EuclideanSpace ℝ (Fin 3))) ∧
      ∃ h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2),
        DifferentiableAt ℝ h (crossingParam i k 0).1 ∧ ∀ u, h (crossingParam i k u).1 = u := by
  have hf : ContDiff ℝ ∞ fibreCoord := by
    have hj : ∀ j : Fin 2, ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 2) =>
        ((u j / 32 : ℝ) : ℂ) := fun j =>
      Complex.ofRealCLM.contDiff.comp ((by fun_prop :
        ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 2) => u j / 32))
    exact (hj 0).sub ((hj 1).mul contDiff_const)
  have hinv : Differentiable ℝ fibreCoordInv := by
    refine differentiable_euclidean.2 fun j => ?_
    fin_cases j <;> simp [fibreCoordInv] <;>
      first
        | exact Complex.reCLM.differentiable.const_mul 32
        | exact Complex.imCLM.differentiable.const_mul 32
  have hy2 : ∀ y : EuclideanSpace ℝ (Fin 3),
      DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => y 2) y := fun y =>
    (PiLp.hasFDerivAt_apply 2 y 2).differentiableAt
  rcases crossing_cases i k with ⟨c, hc⟩ | hc
  · have hval : (fun u => (crossingParam i k u : EuclideanSpace ℝ (Fin 3))) =
        fun u => Ruled.zeroChartVec (fibreCoord u + c) := funext fun u => by
      show Ruled.baseVec _ = _
      rw [hc, Ruled.baseVec_inr]
    refine ⟨hval ▸ contDiff_chartVec.1.comp (hf.add contDiff_const), fun y =>
      fibreCoordInv (((1 - y 2)⁻¹ : ℝ) * planeCoord y - c), ?_, fun u => ?_⟩
    · refine hinv.differentiableAt.comp _ (DifferentiableAt.sub_const ?_ c)
      refine (Complex.ofRealCLM.differentiableAt.comp _ (((hy2 _).const_sub 1).inv ?_)).mul
        planeCoord.differentiableAt
      rw [congrFun hval 0]
      exact sub_ne_zero.2 (Ne.symm (Ruled.zeroChartVec_two_ne_one _))
    · dsimp only
      rw [congrFun hval u]
      rw [Ruled.planeCoord_zeroChartVec, ← mul_assoc, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm (Ruled.zeroChartVec_two_ne_one _))),
        Complex.ofReal_one, one_mul, add_sub_cancel_right, fibreCoordInv_fibreCoord]
  · have hval : (fun u => (crossingParam i k u : EuclideanSpace ℝ (Fin 3))) =
        fun u => Ruled.inftyChartVec (fibreCoord u) := funext fun u => by
      show Ruled.baseVec _ = _
      rw [hc, Ruled.baseVec_inl]
    have hne : ∀ a : ℂ, 1 + Ruled.inftyChartVec a 2 = 2 * (1 + Complex.normSq a)⁻¹ := fun a => by
      have hp := (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg a)).ne'
      simp [Ruled.inftyChartVec]
      field_simp
      ring
    have hp : ∀ a : ℂ, 2 * (1 + Complex.normSq a)⁻¹ ≠ 0 := fun a =>
      mul_ne_zero two_ne_zero
        (inv_ne_zero (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg a)).ne')
    refine ⟨hval ▸ contDiff_chartVec.2.comp hf, fun y =>
      fibreCoordInv (((1 + y 2)⁻¹ : ℝ) * conj (planeCoord y)), ?_, fun u => ?_⟩
    · refine hinv.differentiableAt.comp _ ?_
      refine (Complex.ofRealCLM.differentiableAt.comp _ (((hy2 _).const_add 1).inv ?_)).mul
        (Complex.conjCLE.differentiableAt.comp _ planeCoord.differentiableAt)
      rw [congrFun hval 0, hne]
      exact hp _
    · rw [congrFun hval u]
      dsimp only
      rw [hne]
      conv_rhs => rw [← fibreCoordInv_fibreCoord u]
      congr 1
      rw [Ruled.inftyChartVec, map_smul, planeCoord_sectionPoint, Complex.real_smul]
      have hn := (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg (fibreCoord u))).ne'
      have hn' : (1 + (Complex.normSq (fibreCoord u) : ℂ)) ≠ 0 := by exact_mod_cast hn
      simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal, map_ofNat]
      push_cast
      field_simp

namespace Stage

variable (S : Stage)

/-- **The dual class of a sphere on its parent.** -/
theorem value_coreCycle_parent (C : Calibration) {i : Fin 3} {k : ℕ} (hk : k < S.m i)
    {κ : singularCochain S.carrier ℝ 2} (hκ : singularCoboundary ℝ S.carrier ℝ 2 κ = 0)
    (hv : IsVanishingOn κ (S.core (some (i, k)))ᶜ)
    (hpull : singularCochainMap ℝ ℝ 2 (S.sphereMap (some (i, k))) κ =
      singularCochainMap ℝ ℝ 2 Ruled.pairMap C.θ) :
    Finsupp.linearCombination ℤ κ (S.coreCycle (parent i k) C) = 1 ∨
      Finsupp.linearCombination ℤ κ (S.coreCycle (parent i k) C) = -1 := by
  set g := crossingParam i k with hg
  obtain ⟨hgs, h, hh, hinv⟩ := exists_leftInverse_crossingParam i k
  have huniq : ∀ u, g u = g 0 → u = 0 := fun u hu => by rw [← hinv u, hu, hinv 0]
  obtain ⟨L, hL⟩ := exists_hasFDerivAt_extChartAt_of_leftInverse g hgs 0 h hh hinv
  obtain ⟨s, hs, hrel⟩ := exists_homologousRel_triangle C.isFundamentalCycle g huniq L hL
  have hnode : IsNode S.m (some (i, k)) := hk
  have hpar : IsNode S.m (parent i k) := by
    cases k with
    | zero => trivial
    | succ k => exact show k < S.m i by omega
  have hsec : ∀ u, Ruled.sectionMap (g u) = crossing i k (fibreCoord u) := fun u =>
    Ruled.sectionMap_baseMap (crossing_mem_zeroSection i k _)
  have hne : parent i k ≠ some (i, k) := by
    cases k with
    | zero => simp [parent]
    | succ k => simp [parent]
  -- only one point of the parent lies on the sphere
  have honly : ∀ y, S.coreMap (parent i k) y ∈ S.core (some (i, k)) → y = g 0 := by
    rintro y ⟨x', hx', he⟩
    obtain ⟨i', k', hpt, hc⟩ := S.inter_spheres _ _ hpar hnode hne (Ruled.sectionMap y)
      (Ruled.sectionMap_mem y) x' hx' he.symm
    rcases hc with ⟨h1, h2⟩ | ⟨h1, -⟩
    · cases k with
      | zero => simp [parent] at h1
      | succ k =>
        cases k' with
        | zero => simp [parent] at h2
        | succ k' =>
          simp [parent] at h1 h2
          omega
    · obtain ⟨rfl, rfl⟩ : i = i' ∧ k = k' := by simpa using h1
      have h2 : S.sphere (parent i k) (Ruled.sectionMap y) =
          S.sphere (parent i k) (Ruled.sectionMap (g 0)) := by
        rw [hpt, hsec, show fibreCoord 0 = 0 by simp [fibreCoord], ← S.sphere_crossing i k 0 hk]
        rfl
      have h3 := congrArg Ruled.baseMap (S.injective_sphere _ h2)
      rwa [Ruled.baseMap_sectionMap, Ruled.baseMap_sectionMap] at h3
  -- the cycle is a triangle in the fibre, up to sign
  have hfib : ∀ u, Ruled.pairMap (Ruled.inr (fibreCoord u, 0)) =
      verticalSphere Quadric.southPole (Quadric.poleParam 0 1 (by norm_num : (1 : ℝ) ^ 2 = 1) u) := by
    intro u
    have hb : Ruled.baseVec (Ruled.inr (fibreCoord u, 0)) = sectionPoint 0 (-1) := by
      rw [Ruled.baseVec_inr]
      simp [Ruled.zeroChartVec]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change Ruled.baseVec _ = _
      rw [hb]
      ext j
      fin_cases j <;> simp [verticalSphere, Quadric.southPole, sectionPoint]
    · change Ruled.tiltVec _ = (Quadric.poleParam 0 1 (by norm_num : (1 : ℝ) ^ 2 = 1) u :
          EuclideanSpace ℝ (Fin 3))
      have e : Ruled.tangentVec (Ruled.inr (fibreCoord u, 0)) -
          Ruled.baseVec (Ruled.inr (fibreCoord u, 0)) = Quadric.poleVec 0 1 u := by
        rw [hb, Ruled.tangentVec_inr, Quadric.poleVec_apply]
        ext j
        fin_cases j <;> simp [sectionPoint, fibreCoord, map_ofNat] <;> ring
      rw [Ruled.tiltVec, e, Quadric.poleParam_val]
  let fib : C(EuclideanSpace ℝ (Fin 2), Ruled) :=
    ⟨fun u => Ruled.inr (fibreCoord u, 0),
      Ruled.isOpenEmbedding_inr.continuous.comp (by unfold fibreCoord; fun_prop)⟩
  have hsimp : singularSimplexMap 2 (S.coreMap (parent i k))
      (SingularSimplex.affineSimplex g centredTriangle) =
      singularSimplexMap 2 (S.sphereMap (some (i, k)))
        (SingularSimplex.affineSimplex fib centredTriangle) := by
    refine SingularSimplex.ext_toMap fun t => ?_
    simp only [toMap_singularSimplexMap]
    change S.sphere (parent i k) (Ruled.sectionMap (g (SingularSimplex.affine centredTriangle t))) =
      S.sphere (some (i, k)) (Ruled.inr (fibreCoord (SingularSimplex.affine centredTriangle t), 0))
    rw [hsec, S.sphere_crossing i k _ hk]
  obtain ⟨w, u, hu, hw⟩ := hrel
  have hrel' : HomologousRel (S.core (some (i, k)))ᶜ (S.coreCycle (parent i k) C)
      (singularChainPush 2 (S.coreMap (parent i k))
        (Finsupp.single (SingularSimplex.affineSimplex g centredTriangle) s)) := by
    refine ⟨singularChainPush 3 (S.coreMap (parent i k)) w,
      singularChainPush 2 (S.coreMap (parent i k)) u,
      singularChainPush_mem_singularChainsIn 2 _ (T := (S.core (some (i, k)))ᶜ)
        (fun y (hy : y ≠ g 0) hy' => hy (honly y hy')) hu, ?_⟩
    rw [singularChainBoundary_singularChainPush]
    change singularChainPush 2 _ (singularChainBoundary _ 3 w) = _
    rw [hw, map_sub, map_sub]
    rfl
  rw [hrel'.linearCombination_eq hv hκ, singularChainPush_single, hsimp,
    ← singularChainPush_single, ← linearCombination_singularCochainMap_eq (R := ℝ), hpull,
    linearCombination_singularCochainMap_eq, singularChainPush_single]
  -- the same triangle in a vertical sphere
  set gP := Quadric.poleParam (0 : EuclideanSpace ℝ (Fin 2)) 1 (by norm_num) with hgP
  have hgP0 : (gP 0 : EuclideanSpace ℝ (Fin 3)) = (1 : ℝ) • EuclideanSpace.single 2 1 :=
    Quadric.poleParam_self _ (by norm_num)
  obtain ⟨L', hL'⟩ := Quadric.exists_hasFDerivAt_extChartAt_poleParam 0
    (by norm_num : (1 : ℝ) ^ 2 = 1) (gP 0) hgP0
  obtain ⟨s', hs', hrelP⟩ := exists_homologousRel_triangle C.isFundamentalCycle gP
    (fun v hv' => Quadric.eq_of_poleParam_eq _ (by norm_num : (1 : ℝ) ^ 2 = 1)
      (by rw [hv']; exact hgP0)) L' hL'
  obtain ⟨w', u', hu', hw'⟩ := hrelP
  have hrelV : HomologousRel Manifold.antidiagonalCompl
      (singularChainPush 2 (verticalSphere Quadric.southPole) C.μ)
      (singularChainPush 2 (verticalSphere Quadric.southPole)
        (Finsupp.single (SingularSimplex.affineSimplex gP centredTriangle) s')) := by
    refine ⟨singularChainPush 3 (verticalSphere Quadric.southPole) w',
      singularChainPush 2 (verticalSphere Quadric.southPole) u',
      singularChainPush_mem_singularChainsIn 2 _ (T := Manifold.antidiagonalCompl)
        (fun y (hy : y ≠ gP 0) hy' => hy ?_) hu', ?_⟩
    · refine Subtype.ext ?_
      rw [hgP0]
      simpa [verticalSphere, Quadric.southPole] using hy'
    · rw [singularChainBoundary_singularChainPush]
      change singularChainPush 2 _ (singularChainBoundary _ 3 w') = _
      rw [hw', map_sub, map_sub]
  have h1 := hrelV.linearCombination_eq C.vanishing_θ C.coboundary_θ
  rw [C.θ_vertical, singularChainPush_single, Finsupp.linearCombination_single] at h1
  have hsimp' : singularSimplexMap 2 Ruled.pairMap
      (SingularSimplex.affineSimplex fib centredTriangle) =
      singularSimplexMap 2 (verticalSphere Quadric.southPole)
        (SingularSimplex.affineSimplex gP centredTriangle) := by
    refine SingularSimplex.ext_toMap fun t => ?_
    simp only [toMap_singularSimplexMap]
    exact hfib _
  rw [hsimp', Finsupp.linearCombination_single]
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;>
    simp only [one_smul, neg_smul] at h1 ⊢ <;> first
      | exact Or.inl (by linarith)
      | exact Or.inr (by linarith)

end Stage

end EightResolution

end Manifold3
