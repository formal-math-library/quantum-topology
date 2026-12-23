import Canon.Other.Proofs.Lemmas.Manifold.Circle.InPlane
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchBox
import Canon.Other.Proofs.Manifold.Oriented
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Charts in which a knot is an axis

A smoothly embedded circle in a manifold of dimension three has, at each of its points, a chart
in which it is the first axis, run through by the angle from that point.

## Main definitions

* `IsAxisChart K q φ`: such a chart at `K q`.

## Main results

* `exists_isAxisChart`: these charts exist.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

open MorseDynamics

/-- The points of the circle on the real axis are `1` and `-1`. -/
theorem circle_eq_one_or_eq_neg_one_of_im_eq_zero {z : Circle} (h : (z : ℂ).im = 0) :
    z = 1 ∨ z = -1 := by
  have hre := Circle.normSq_coe z
  rw [Complex.normSq_apply, h, mul_zero, add_zero] at hre
  rcases mul_self_eq_one_iff.1 hre with e | e
  · exact Or.inl (Circle.ext (Complex.ext (by simp [e]) (by simp [h])))
  · exact Or.inr (Circle.ext (Complex.ext (by simp [e]) (by simp [h])))

/-- The line times the plane as three-space. -/
def lineTimesPlane :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.1 0, p.2 0, p.2 1]
      invFun := fun v => (!₂[v 0], !₂[v 1, v 2])
      map_add' := fun p q => by ext l; fin_cases l <;> simp
      map_smul' := fun c p => by ext l; fin_cases l <;> simp
      left_inv := fun p => by
        refine Prod.ext ?_ ?_ <;> ext l <;> fin_cases l <;> simp
      right_inv := fun v => by ext l; fin_cases l <;> simp }

/-- A vector has no part off the first axis when its other coordinates vanish. -/
theorem perp_eq_zero_iff (y : EuclideanSpace ℝ (Fin 3)) : perp y = 0 ↔ y 1 = 0 ∧ y 2 = 0 := by
  constructor
  · intro h
    have h1 := congrArg (fun v => v 1) h
    have h2 := congrArg (fun v => v 2) h
    simp [perp] at h1 h2
    exact ⟨h1, h2⟩
  · intro h
    ext l
    fin_cases l <;> simp [perp, h.1, h.2]

/-- The axis is the line. -/
theorem perp_lineTimesPlane_eq_zero_iff
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) :
    perp (lineTimesPlane p) = 0 ↔ p.2 = 0 := by
  rw [perp_eq_zero_iff]
  simp [lineTimesPlane, PiLp.ext_iff, Fin.forall_fin_two]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A chart at `K q` in which the curve is the first axis and its angle from `q` the coordinate
along it. -/
structure IsAxisChart (K : Circle → M) (q : Circle)
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) : Prop where
  mem_atlas : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M
  mem_source : K q ∈ φ.source
  mem_angle : ∀ z, K z ∈ φ.source → z ∈ (angleChart q).source
  apply_curve : ∀ z, K z ∈ φ.source →
    φ (K z) = EuclideanSpace.single 0 (angleChart q z 0)
  mem_range_iff : ∀ x ∈ φ.source, x ∈ range K ↔ perp (φ x) = 0

/-- The angle of `q` from itself is zero. -/
theorem angleChart_self (q : Circle) : angleChart q q = 0 := by
  ext l
  simp [angleChart]

/-- A point is in the domain of its angle chart. -/
theorem mem_angleChart_source (q : Circle) : q ∈ (angleChart q).source := by
  show (q : ℂ) * ((q⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane
  rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  exact Complex.one_mem_slitPlane

/-- In an axis chart the point of the curve is the origin. -/
theorem IsAxisChart.map_center {K : Circle → M} {q : Circle}
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} (h : IsAxisChart K q φ) :
    φ (K q) = 0 := by
  rw [h.apply_curve q h.mem_source, angleChart_self]
  simp

variable [IsManifold (𝓡 3) ∞ M]

/-- A smoothly embedded circle has an axis chart at each of its points. -/
theorem exists_isAxisChart {K : Circle → M} (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    (q : Circle) : ∃ φ, IsAxisChart K q φ := by
  have hx := hK.isImmersion.isImmersionAt q
  have h := hx.isImmersionAtOfComplement_complement
  set F := hx.complement
  have : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1) × F) :=
    h.equiv.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ F :=
    FiniteDimensional.of_surjective (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) F)
      LinearMap.snd_surjective
  have hrank : Module.finrank ℝ F = 2 := by
    have := h.equiv.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at this
    change Module.finrank ℝ hx.complement = 2
    omega
  let e : F ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq (by
    rw [hrank, finrank_euclideanSpace_fin])
  set ψ := h.codChart
  set d := h.domChart
  set a := angleChart q
  set T := d.symm.trans a with hT
  set O : Set Circle := d.source ∩ a.source
  obtain ⟨V, hV, hVeq⟩ :=
    hK.isEmbedding.isInducing.isOpen_iff.1 (d.open_source.inter a.open_source : IsOpen O)
  set S : EuclideanSpace ℝ (Fin 3) ≃ₜ (EuclideanSpace ℝ (Fin 1) × F) :=
    h.equiv.symm.toHomeomorph with hS
  set L : (EuclideanSpace ℝ (Fin 1) × F) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ((ContinuousLinearEquiv.refl ℝ _).prodCongr e).trans lineTimesPlane
  set φ := (((ψ.restrOpen V hV).transHomeomorph S).trans
    (T.prod (OpenPartialHomeomorph.refl F))).transHomeomorph L.toHomeomorph with hφ
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := h.codChart_mem_maximalAtlas
  have hd : d ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Circle := h.domChart_mem_maximalAtlas
  have ha := angleChart_mem_maximalAtlas q
  have hwr : ∀ w ∈ d.target, ψ (K (d.symm w)) = h.equiv (w, 0) := fun w hw => by
    have := h.writtenInCharts (show w ∈ (d.extend (𝓡 1)).target by simpa [d] using hw)
    simpa [ψ, d, Function.comp_def] using this
  have hsrc : ∀ x, x ∈ φ.source ↔
      x ∈ ψ.source ∧ x ∈ V ∧ (h.equiv.symm (ψ x)).1 ∈ T.source := fun x => by
    simp [hφ, hS, and_assoc]
  have happ : ∀ x, φ x = L (T (h.equiv.symm (ψ x)).1, (h.equiv.symm (ψ x)).2) := fun x => by
    simp [hφ, hS]
  have hcurve : ∀ z, K z ∈ V → K z ∈ ψ.source ∧ z ∈ a.source ∧
      h.equiv.symm (ψ (K z)) = (d z, 0) ∧ d z ∈ T.source := fun z hz => by
    have hzO : z ∈ O := by
      have : z ∈ K ⁻¹' V := hz
      rwa [hVeq] at this
    have hval : ψ (K z) = h.equiv (d z, 0) := by
      simpa [d.left_inv hzO.1] using hwr (d z) (d.map_source hzO.1)
    refine ⟨h.source_subset_preimage_source hzO.1, hzO.2, by rw [hval]; simp, ?_⟩
    refine ⟨d.map_source hzO.1, ?_⟩
    simpa [d.left_inv hzO.1] using hzO.2
  refine ⟨φ, ⟨?_, ?_, fun z hz => ((hcurve z ((hsrc _).1 hz).2.1).2.1), fun z hz => ?_,
    fun x hx => ?_⟩⟩
  · have hTd : ContDiffOn ℝ ∞ T T.source :=
      contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas ha).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hd).mono inter_subset_left) fun w hw => hw.2)
    have hTd' : ContDiffOn ℝ ∞ T.symm T.target :=
      contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas hd).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas ha).mono inter_subset_left) fun w hw => hw.2)
    refine φ.mem_maximalAtlas_of_contMDiffOn (fun x hx => ?_) fun y hy => ?_
    · obtain ⟨h1, -, h3⟩ := (hsrc x).1 hx
      have hp : ContDiffAt ℝ ∞ (fun v => L (T (h.equiv.symm v).1, (h.equiv.symm v).2)) (ψ x) :=
        L.contDiff.contDiffAt.comp _ (((hTd.contDiffAt (T.open_source.mem_nhds h3)).comp (ψ x)
          (contDiff_fst.comp h.equiv.symm.contDiff).contDiffAt).prodMk
            (contDiff_snd.comp h.equiv.symm.contDiff).contDiffAt)
      refine (((hp.contMDiffAt).comp x ((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt
        (ψ.open_source.mem_nhds h1))).congr_of_eventuallyEq
        (.of_forall happ)).contMDiffWithinAt
    · have hy' : ∀ y ∈ φ.target, (L.symm y).1 ∈ T.target ∧
          h.equiv (T.symm (L.symm y).1, (L.symm y).2) ∈ ψ.target := fun y hy => by
        simp [hφ, hS] at hy
        exact ⟨hy.1, hy.2.1⟩
      obtain ⟨h1, h2⟩ := hy' y hy
      have hp : ContDiffAt ℝ ∞
          (fun v => h.equiv (T.symm (L.symm v).1, (L.symm v).2)) y :=
        h.equiv.contDiff.contDiffAt.comp _ (((hTd'.contDiffAt (T.open_target.mem_nhds h1)).comp y
          (contDiff_fst.comp L.symm.contDiff).contDiffAt).prodMk
            (contDiff_snd.comp L.symm.contDiff).contDiffAt)
      refine ((((contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt
        (ψ.open_target.mem_nhds h2)).comp y hp.contMDiffAt).congr_of_eventuallyEq
        (.of_forall fun v => ?_)).contMDiffWithinAt
      simp [hφ, hS]
  · have hqV : K q ∈ V := by
      have : q ∈ K ⁻¹' V := hVeq.symm ▸ ⟨h.mem_domChart_source, mem_angleChart_source q⟩
      exact this
    obtain ⟨h1, -, h3, h4⟩ := hcurve q hqV
    exact (hsrc _).2 ⟨h1, hqV, by rw [h3]; exact h4⟩
  · obtain ⟨-, hzV, -⟩ := (hsrc _).1 hz
    obtain ⟨-, -, h3, -⟩ := hcurve z hzV
    rw [happ, h3]
    have hzO : z ∈ O := by
      have : z ∈ K ⁻¹' V := hzV
      rwa [hVeq] at this
    ext l
    fin_cases l <;> simp [L, lineTimesPlane, hT, d.left_inv hzO.1, a]
  · obtain ⟨h1, h2, h3⟩ := (hsrc x).1 hx
    rw [happ, show ∀ p : EuclideanSpace ℝ (Fin 1) × F, L p = lineTimesPlane (p.1, e p.2) from
      fun p => rfl, perp_lineTimesPlane_eq_zero_iff]
    constructor
    · rintro ⟨z, rfl⟩
      simp [(hcurve z h2).2.2.1]
    · intro h0
      replace h0 : (h.equiv.symm (ψ x)).2 = 0 := e.map_eq_zero_iff.1 h0
      set w := (h.equiv.symm (ψ x)).1 with hw
      have hwt : w ∈ d.target := h3.1
      refine ⟨d.symm w, ψ.injOn
        (h.source_subset_preimage_source (d.map_target hwt)) h1 ?_⟩
      rw [hwr w hwt, ← h0, hw, Prod.mk.eta, h.equiv.apply_symm_apply]

end Canon

end
