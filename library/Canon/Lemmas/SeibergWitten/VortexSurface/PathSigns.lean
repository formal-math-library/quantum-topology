/-
The signs of the linear equations of a current, on the way from one structure to another.
-/
import Canon.Lemmas.Analysis.SmoothWave
import Canon.Lemmas.EmbeddedContact.Nearby.TranslationSign
import Canon.Lemmas.FloerApplications.Taubes.Systems.SlowSystems
import Canon.Lemmas.SeibergWitten.VortexSurface.CurrentPath
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitChange
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitPotential
import Canon.Lemmas.SeibergWitten.VortexSurface.UnionSystems

/-!
# Signs on the way from `J` to `X`

A current consists of a curve and of cylinders over closed orbits. On the way from the structure `J`
to `X` the limits of their linearised equations at the punctures change. So the sign of the equation
is multiplied by the signs of these changes. Both ends of a cylinder change in the same way, and
their signs cancel.

## Main result

* `SeibergWitten.VortexSurface.exists_isRegular_weight`: **the signs** of the equations for `J` and
  for `X`.
-/

open Complex EmbeddedContact EmbeddedContact.Ends EmbeddedContact.Flat FarFloer.Taubes Filter
open Function Manifold Manifold3 MeasureTheory Set SeibergWitten.VortexLine
open FurtherProofs.InstantonKnot (BorderFunction)
open FurtherProofs.MonopoleKnot (DataPath)
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexSurface

attribute [local instance] circleBorel borelSpace_circle

attribute [local instance] NormalGraph.compactSpace NormalGraph.t2Space NormalGraph.isManifold

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : FarFloer.Taubes.OrientationData α J}
  {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {dg : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2}

/-- There are functions that grow slowly from `0` to `N`. -/
private theorem exists_slow_function {N c : ℝ} (hN : 0 < N) (hc : 0 < c) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x ≤ 0, φ x = 0) ∧ (∀ᶠ x in atTop, φ x = N) ∧
      ∀ x, 0 ≤ deriv φ x ∧ deriv φ x ≤ c := by
  let ε := c / (15 * N)
  have hε : 0 < ε := by positivity
  refine ⟨fun x => N * Real.smoothTransition (ε * x), by fun_prop, fun x hx => ?_, ?_, fun x => ?_⟩
  · exact mul_eq_zero_of_right N
      (Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hε.le hx))
  · filter_upwards [eventually_ge_atTop ε⁻¹] with x hx
    rw [Real.smoothTransition.one_of_one_le, mul_one]
    rwa [inv_le_iff_one_le_mul₀' hε] at hx
  · have h1 : HasDerivAt (fun x => N * Real.smoothTransition (ε * x))
        (N * (deriv Real.smoothTransition (ε * x) * ε)) x :=
      ((Real.hasDerivAt_smoothTransition _).comp x (by
        simpa using (hasDerivAt_id x).const_mul ε)).const_mul N
    rw [h1.deriv]
    have h2 := Real.deriv_smoothTransition_nonneg (ε * x)
    refine ⟨by positivity, ?_⟩
    have h3 := mul_le_mul_of_nonneg_right (Real.deriv_smoothTransition_le (ε * x))
      (mul_pos hN hε).le
    have h4 : 15 * (N * ε) = c := by simp only [ε]; field_simp
    linarith

/-- The way from `J` to `X` for the cylinder over a closed orbit. -/
private theorem IsOrbitGraph.exists_isSlowChange_flow (hP : IsFlatPath P o α α' v L₁ T)
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T)
    {C : NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition} {i : ι} {p q : C.curve.Domain}
    (h : IsOrbitGraph C (T i) (framedLoop (T i).period 0 1 fun t => R.flow i (1, t)) p q)
    (hσ : AreLoopSigns σ₀ dg) {N : ℝ} (hN : 0 < N) (δ : ℝ) :
    ∃ (A : ℝ → ℝ → ℂ →L[ℝ] ℂ) (E : ℝ → ℤ), AreSlowSigns σ₀ (Icc 0 N) A E ∧
      (∀ x, IsSymmetricLoop (A x) ∧ IsNondegeneratePotential (A x)) ∧
      (A 0 = framedLoop (T i).period 0 1 fun t => R.flow i (0, t)) ∧
      (A N = framedLoop (T i).period 0 1 fun t => R.flow i (1, t)) ∧
      (∀ hB : IsBoundedTerm C.curve fun z => -(C.potential z).comp (.fst ℝ ℂ (ℂ × ℂ)),
        Bijective (termOperator C.isFramedCurve.isSurfaceField hB)) ∧
      ∃ c > 0, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∀ x ≤ 0, φ x = 0) → (∀ᶠ x in atTop, φ x = N) →
        (∀ x, 0 ≤ deriv φ x ∧ deriv φ x ≤ c) → ∀ r ≥ 0, ∃ D,
          IsSlowChange C.side C.turn (fun _ => A) N φ r
            (fun z => -(C.potential z).comp (.fst ℝ ℂ (ℂ × ℂ)))
            (deformedTerm α J (leftMul (P.isLocalFrameOn 0) v) R.addition C.curve C.frame C.field
              C.function δ 0) D ∧
            ∀ x ∈ Icc (0 : ℝ) 1, ∀ hD : IsBoundedTerm C.curve (D x),
              Bijective (termOperator C.isFramedCurve.isSurfaceField hD) := by
  let A (x t : ℝ) : ℂ →L[ℝ] ℂ := framedLoop (T i).period 0 1 (fun t => R.flow i (x / N, t)) t
  have hA (x t : ℝ) : A x t = (T i).period • R.flow i (x / N, (T i).period * t) := by
    ext
    simp [A, framedLoop_apply]
  have hA0 : A 0 = framedLoop (T i).period 0 1 fun t => R.flow i (0, t) := by
    simp only [A, zero_div]
  have hAN : A N = framedLoop (T i).period 0 1 fun t => R.flow i (1, t) := by
    simp only [A, div_self hN.ne']
  have h1 (x : ℝ) : IsSymmetricLoop (A x) ∧ IsNondegeneratePotential (A x) := by
    have h2 := isNondegeneratePotential_framedLoop (T i).period_pos
      (R.isNondegenerateLoop i (x / N)) one_pos 0 (u := 1) contDiff_const (fun t => rfl)
        fun t => by simp
    rwa [Nat.cast_one, one_mul] at h2
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => A x.1 x.2 := by
    simp only [hA]
    exact ((R.contDiff_flow i).comp ((contDiff_fst.div_const N).prodMk
      (contDiff_const.mul contDiff_snd))).const_smul _
  obtain ⟨E, hE⟩ := hσ.exists_areSlowSigns isCompact_Icc (convex_Icc 0 N) h2.continuous.continuousOn
    fun x _ => h1 x
  have h3 (z) (hz : z ∈ C.curve.interior) :
      C.potential z = A 0 (endCoordinate C.curve p 1 z).im := by
    have h3 : p ∈ (C.curve.punctures : Set C.curve.Domain) := h.punctures_eq ▸ .inl rfl
    rw [h.potential_eq z hz, h.limit_eq hP hα hn hJ R h3, hA0]
  refine ⟨A, E, hE, h1, hA0, hAN, fun hB => ?_, h.exists_isSlowChange h2
    (fun x => (h1 x).1.periodic) hE (fun z hz => by rw [h3 z hz])
    fun z hz => ContinuousLinearMap.ext fun w => ?_⟩
  · obtain ⟨c, hc, h4⟩ := hE.2
    obtain ⟨h5, -⟩ := h4 (fun _ => 0) (fun _ => 0) contDiff_const
      (fun s => ⟨left_mem_Icc.2 hN.le, by simpa using hc.le⟩) ⟨0, fun _ _ _ => rfl⟩
    obtain ⟨K, hK⟩ := isBounded_iff_forall_norm_le.1
      ((h1 0).1.periodic.isBounded_of_continuous one_ne_zero (h1 0).1.contDiff.continuous)
    exact h.bijective_termOperator h5 ⟨K, fun x => hK _ (mem_range_self _)⟩ hB
      fun z hz => by rw [h3 z hz]
  · have h4 := h.fderiv_eq z w hz
    rw [deformedTerm, h.function_eq, fieldJet_zero, Pi.zero_apply,
      zero_smul ℝ (_ : ℂ × ℂ × ℂ →L[ℝ] ℂ), add_zero, h4, hAN]
    rfl

/-- **Signs on the way from `J` to `X`.** The integral of the normal field of the curve against the
weight is a further equation. With it the linearised equations for `J` and for `X` are uniquely
solvable, and their signs differ by those of the changes of the limits at the ends of the curve. -/
theorem exists_isRegular_weight (hP : IsFlatPath P o α α' v L₁ T) (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) {R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T}
    (hJ : IsRegularStructure α J) (hX : IsInvariantStructure (leftMul (P.isLocalFrameOn 0) v))
    (k : Fin R.card) {n : ℕ}
    {G : Fin n → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition} {i : Fin n → ι}
    (hG : ∀ j, ∃ p q, IsOrbitGraph (G j) (T (i j))
      (framedLoop (T (i j)).period 0 1 fun t => R.flow (i j) (1, t)) p q)
    (hσ : AreLoopSigns σ₀ dg) (δ : ℝ) :
    let G' : Fin (n + 1) → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition :=
      Fin.cons ((R.current k).toNormalGraph hα hJ.1 hX) G
    ∀ N : OrbitEnds G' T,
      N.orbit = onSum (.refl _) (Fin.cases (R.current k).orbit fun j _ => i j) →
      N.cover = onSum (.refl _) (Fin.cases (R.current k).cover fun _ _ => 1) →
      N.phase = onSum (.refl _) (Fin.cases (R.current k).phase fun _ _ => 0) →
      N.twist = onSum (.refl _) (Fin.cases (R.current k).twist fun _ _ => 1) →
      ∀ {O : Type} [LinearOrder O] {r : (graphsCurve G').Domain → O} {ν},
      AreSurfaceSigns σ₀ dg (isSurfaceField_graphs G') r ν → ∀ {E : _ → ℝ → ℤ},
      (∀ p ∈ (R.current k).curve.punctures, AreSlowSigns σ₀ (Icc (0 : ℝ) (R.steps.length + 1))
        (limitPath R k p) (E p)) →
      let b : ValueBorder (graphsCurve G').Domain := ⟨0, 1, Fin.elim0, fun _ => onSum (.refl _)
        (Fin.cases (fun z => conj ((R.current k).weight z)) fun _ _ => 0)⟩
      let S : SurfaceSystem (graphsCurve G') :=
        ⟨fun z => -(onSum (.refl _) (fun j => (G' j).potential) z).comp (.fst ℝ ℂ (ℂ × ℂ)),
          onSum (.refl _) fun j => (G' j).limit, b⟩
      let S' : SurfaceSystem (graphsCurve G') :=
        ⟨graphsTerm G' δ 0, fun p => N.limit p fun i t => R.flow i (1, t), b⟩
      ∃ κ, S.IsRegular (isSurfaceField_graphs G') κ ∧ S'.IsRegular (isSurfaceField_graphs G') κ ∧
        ν S' = ν S * ∏ p ∈ (R.current k).curve.punctures, E p 0 * E p (R.steps.length + 1) := by
  intro G' N hNo hNc hNp hNt O _ r ν hν E hE b S S'
  let C := R.current k
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = R.steps.length + 1 := ⟨_, rfl⟩
  rw [← hm] at hE ⊢
  have hm0 : 0 < m := by
    rw [hm]
    positivity
  choose p q hpq using hG
  choose A₁ E₁ hE₁ hA₁ hA₁0 hA₁m hb₁ c₁ hc₁ h₁ using fun j =>
    (hpq j).exists_isSlowChange_flow hP hα hn hJ.1 R hσ hm0 δ
  obtain ⟨c₀, hc₀, h₀⟩ := exists_isSlowChange_limitPath hP hα hn hJ hX k
  let A : (k : Fin (n + 1)) → (G' k).curve.Domain → ℝ → ℝ → ℂ →L[ℝ] ℂ :=
    Fin.cases (limitPath R k) fun j _ => A₁ j
  let E' : (k : Fin (n + 1)) → (G' k).curve.Domain → ℝ → ℤ := Fin.cases E fun j _ => E₁ j
  obtain ⟨c₂, hc₂, h₂⟩ := hν.exists_slow (N := m) (A := onSum (.refl _) A) (E := onSum (.refl _) E')
    (by
      rintro ⟨j, x⟩ hx
      have hx' := toSum_mem_punctures.1 hx
      induction j using Fin.cases with
      | zero => exact hE x hx'
      | succ j => exact hE₁ j)
  obtain ⟨c₃, hc₃, hc₃0⟩ : ∃ c : ℝ, (∀ j, c ≤ c₁ j) ∧ 0 < c :=
    ((eventually_all.2 fun j => Filter.mem_of_superset (Ioc_mem_nhdsGT (hc₁ j)) fun c hc =>
      hc.2).and self_mem_nhdsWithin).exists
  obtain ⟨φ, hφ, hφ0, hφm, hφc⟩ := exists_slow_function hm0 (lt_min hc₃0 (lt_min hc₀ hc₂))
  -- the limits
  have hA (j) (x) (hx : x ∈ (G' j).curve.punctures) (y : ℝ) :
      IsSymmetricLoop (A j x y) ∧ IsNondegeneratePotential (A j x y) := by
    induction j using Fin.cases with
    | zero => exact isNondegeneratePotential_limitPath hP hα hn hJ hX k hx y
    | succ j => exact hA₁ j y
  have hA0 (j) (x) (hx : x ∈ (G' j).curve.punctures) : (G' j).limit x = A j x 0 := by
    induction j using Fin.cases with
    | zero => exact (C.limit_eq x hx).trans limitPath_zero.symm
    | succ j => exact ((hpq j).limit_eq hP hα hn hJ.1 R hx).trans (hA₁0 j).symm
  have hAm (x) (hx : x ∈ (graphsCurve G').punctures) :
      N.limit x (fun i t => R.flow i (1, t)) = onSum (.refl _) A x m := by
    obtain ⟨j, x⟩ := x
    change framedLoop (N.cover _ * (T (N.orbit _)).period) (N.phase _) (N.twist _)
      (fun t => R.flow (N.orbit _) (1, t)) = _
    rw [hNo, hNc, hNp, hNt]
    induction j using Fin.cases with
    | zero =>
      have h4 := limitPath_last (R := R) (k := k) (p := x)
      rw [← hm] at h4
      exact h4.symm
    | succ j =>
      refine Eq.trans ?_ (hA₁m j).symm
      exact congrArg (framedLoop · 0 1 fun t => R.flow (i j) (1, t))
        ((congrArg (· * _) Nat.cast_one).trans (one_mul _))
  -- the systems
  have hreg {B : (j : Fin (n + 1)) → (G' j).curve.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} {y : ℝ}
      (hB : ∀ j, IsBoundedTerm (G' j).curve (B j))
      (hB' : ∀ j, ∀ z ∈ (G' j).curve.interior, ∀ P, ‖B j z (0, P)‖ ≤ 1 / 4 * ‖P‖)
      (hE : ∀ j, HasEndLoops (G' j).side (G' j).turn (fun x => A j x y) (B j))
      (h0 : IsRegularTerm C.isFramedCurve.isSurfaceField C.weight (B 0))
      (h1 : ∀ j, Bijective (termOperator (G j).isFramedCurve.isSurfaceField (hB j.succ))) :
      ∃ κ, SurfaceSystem.IsRegular (v := graphsCurve G')
        ⟨onSum (.refl _) B, fun x => onSum (.refl _) A x y, b⟩ (isSurfaceField_graphs G') κ := by
    have _ : CompactSpace (sumCurve (.refl _) fun j => (G' j).curve).Domain :=
      inferInstanceAs (CompactSpace (graphsCurve G').Domain)
    have _ : T2Space (sumCurve (.refl _) fun j => (G' j).curve).Domain :=
      inferInstanceAs (T2Space (graphsCurve G').Domain)
    have _ : IsManifold 𝓘(ℂ) ω (sumCurve (.refl _) fun j => (G' j).curve).Domain :=
      inferInstanceAs (IsManifold 𝓘(ℂ) ω (graphsCurve G').Domain)
    exact exists_isRegular_onSum (k₀ := 0) (θ := C.weight)
      (f := Fin.cases (fun z => conj (C.weight z)) fun _ _ => 0)
      (fun j => (G' j).isFramedCurve.isSurfaceField) (isSurfaceField_graphs G') hB hB'
      (fun j x hx => hA j x hx y) hE C.continuous_weight C.tsupport_subset h0
      (Fin.cases (absurd rfl) fun j _ => h1 j) rfl (Fin.cases (absurd rfl) fun _ _ => rfl)
  have hT (j) : IsSurfacePotential (G' j).curve (G' j).side (G' j).turn (G' j).potential
    (G' j).limit := (G' j).isFramedCurve.isSurfacePotential
  obtain ⟨κ, hS⟩ : ∃ κ, S.IsRegular (isSurfaceField_graphs G') κ := by
    obtain ⟨κ, h⟩ := hreg (y := 0)
      (B := fun j z => -((G' j).potential z).comp (.fst ℝ ℂ (ℂ × ℂ)))
      (fun j => (hT j).isBoundedTerm) (fun j z _ P => by simp) (fun j x hx => by
        have h4 := (hT j).hasEndLoops x hx
        rwa [hA0 j x hx] at h4) C.isRegularTerm fun j => hb₁ j _
    exact ⟨κ, h.congr_limit fun x hx => hA0 x.1 x.2 (toSum_mem_punctures.1 hx)⟩
  have hb (x) (hx : x ∈ (graphsCurve G').punctures) : ∀ᶠ z in 𝓝[≠] x,
      (∀ i, b.unknown i z = 0) ∧ ∀ i, b.equation i z = 0 := by
    obtain ⟨j, x⟩ := x
    change ∀ᶠ z in 𝓝[≠] toSum (.refl _) (fun j => (G' j).curve) j x, _
    rw [nhdsNE_toSum, eventually_map]
    have hx' := toSum_mem_punctures.1 hx
    induction j using Fin.cases with
    | zero =>
      filter_upwards [nhdsWithin_le_nhds (notMem_tsupport_iff_eventuallyEq.1 fun h =>
        C.tsupport_subset h hx')] with z hz
      exact ⟨fun i => i.elim0, fun _ => (congrArg conj hz).trans (map_zero _)⟩
    | succ j => exact .of_forall fun z => ⟨fun i => i.elim0, fun _ => rfl⟩
  obtain ⟨R₀, h₃⟩ := h₂ φ hφ hφ0 hφm (fun x => ⟨(hφc x).1, (hφc x).2.trans (by simp)⟩) hS
    (fun x hx => hA0 x.1 x.2 (toSum_mem_punctures.1 hx)) hb
  obtain ⟨r₀, h₀⟩ := h₀ φ hφ hφ0 (hm ▸ hφm) fun x => ⟨(hφc x).1, (hφc x).2.trans (by simp)⟩
  obtain ⟨ρ, hρ, hρ₀, hρ0⟩ : ∃ ρ, R₀ ≤ ρ ∧ r₀ ≤ ρ ∧ 0 ≤ ρ := ⟨max R₀ (max r₀ 0), by simp⟩
  obtain ⟨D₀, hD₀, hD₀'⟩ := h₀ ρ hρ₀
  choose D₁ hD₁ hD₁' using fun j => h₁ j φ hφ hφ0 hφm
    (fun x => ⟨(hφc x).1, (hφc x).2.trans ((min_le_left _ _).trans (hc₃ j))⟩) ρ hρ0
  let D : (j : Fin (n + 1)) → ℝ → (G' j).curve.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ :=
    Fin.cases D₀ fun j => D₁ j
  have hD (j) : IsSlowChange (G' j).side (G' j).turn (A j) m φ ρ
      (fun z => -((G' j).potential z).comp (.fst ℝ ℂ (ℂ × ℂ)))
      (deformedTerm α J (leftMul (P.isLocalFrameOn 0) v) R.addition (G' j).curve (G' j).frame
        (G' j).field (G' j).function δ 0) (D j) := by
    induction j using Fin.cases with
    | zero =>
      have h4 : deformedTerm α J (leftMul (P.isLocalFrameOn 0) v) R.addition C.curve C.frame C.field
          C.function δ 0 = fun z => fderiv ℝ (graphTerm α J (leftMul (P.isLocalFrameOn 0) v)
            R.addition C.curve C.frame C.field z) (fieldJet C.field C.function z) := by
        funext z
        rw [deformedTerm, Pi.zero_apply, zero_smul ℝ (_ : ℂ × ℂ × ℂ →L[ℝ] ℂ), add_zero]
      rw [← h4, ← hm] at hD₀
      exact hD₀
    | succ j => exact hD₁ j
  obtain ⟨κ', hS', hν'⟩ := h₃ ρ hρ (isSlowChange_onSum hD) (fun x hx => hreg
    (fun j => (hD j).isBoundedTerm x hx) (fun j z hz P => (hD j).norm_le x z P hx hz)
    (fun j => (hD j).hasEndLoops x hx) (hD₀' x hx) fun j => hD₁' j x hx _) hAm
  refine ⟨min κ κ', { hS with
      pos := lt_min hS.pos hS'.pos
      le_norm := fun x => (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg x)).trans
        (hS.le_norm x) }, { hS' with
      pos := lt_min hS.pos hS'.pos
      le_norm := fun x => (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg x)).trans
        (hS'.le_norm x) }, hν'.trans (congrArg _ ?_)⟩
  -- the signs
  have h4 (j) : ∏ x ∈ (G j).curve.punctures, E₁ j 0 * E₁ j m = 1 := by
    have h5 : p j ≠ q j := fun h => by
      have h6 := (hpq j).side_eq.2
      rw [← h, (hpq j).side_eq.1] at h6
      exact absurd h6 (by decide)
    have h7 : (G j).curve.punctures.card = 2 := by
      rw [← Set.ncard_coe_finset, (hpq j).punctures_eq, Set.ncard_pair h5]
    rw [Finset.prod_const, h7, mul_pow, sq, sq, (hE₁ j).1 0 (left_mem_Icc.2 hm0.le),
      (hE₁ j).1 m (right_mem_Icc.2 hm0.le), one_mul]
  refine (Finset.prod_sigma _ _ _).trans ((Fin.prod_univ_succ _).trans ?_)
  exact (congrArg _ (Finset.prod_eq_one fun j _ => h4 j)).trans (mul_one _)

end SeibergWitten.VortexSurface
