/-
Limits of the flow lines between the monopoles of a contact form.
-/
import Canon.Lemmas.MonopoleFloer.Height
import Canon.Lemmas.MonopoleFloer.Levels.ConstantPerturbation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.HalfLines
import Canon.Lemmas.SeibergWitten.SpinorFlow.BrokenDegree
import Canon.Lemmas.SeibergWitten.SpinorFlow.Proofs.ModelFlow
import Canon.Lemmas.SeibergWitten.VortexSurface.CurrentIndex
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatIndex
import Canon.Lemmas.SeibergWitten.VortexSurface.LineEnds

/-!
# Limits of flow lines

For the flat data of a contact form and large perturbations there is a monopole for each generator
of embedded contact homology of bounded action. The zeros of a sequence of flow lines between these
monopoles have a broken holomorphic current as limit. The flow is the sum of the indices of its
levels. If it is at most one, then there is only one level, and this is a rigid current.

## Main results

* `SeibergWitten.VortexSurface.IsFlatPath.exists_isBrokenLimit`: the broken limits.
* `SeibergWitten.VortexSurface.IsFlatPath.eventually_flow_eq_sum`: the flow.
* `SeibergWitten.VortexSurface.IsFlatPath.exists_hasCurrentLimit`: flow lines of flow at most one
  converge to rigid currents.
-/

open EmbeddedContact EmbeddedContact.Flat Filter Manifold Manifold3 MeasureTheory MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.PlaneVortex
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

/-- Constant paths tend to their value. -/
private theorem tendsToField_const {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
    (l : Filter ℝ) (x : MonopoleFloer.Field Y) : TendsToField e l (fun _ => x) x :=
  ⟨fun w ε hε => .of_forall fun t y => by simpa using hε,
    fun w ε hε => .of_forall fun t y => by simpa using hε⟩

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {v : Y → Fin 3 → ℝ} {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ c : ℝ} {ι : Type*} [Fintype ι]
  {T : ι → LinearTube (P.frame 0)} {g : ℕ → ℂ → ℝ}
  {x : ℝ → GeneratorBelow α Γ L → MonopoleFloer.Field Y} {k : GeneratorBelow α Γ L → ℤ}

/-- **The zeros of flow lines** between the monopoles have broken limits. -/
theorem IsFlatPath.exists_isBrokenLimit (hα : IsContactForm o α) (hP : IsFlatPath P o α α' v L₁ T)
    (hL : L < L₁) (hc : IsZeroEnergy P α' v c) (hx : IsVortexFamily P α' v c T g x k) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {p m : GeneratorBelow α Γ L} {y : ℕ → ℝ → MonopoleFloer.Field Y}
    {D : ℝ} (hy : ∀ n, ∃ f, IsLineBetween P (r n) (x (r n) m) (x (r n) p) f (y n))
    (hD : ∀ n t, (P.datum (r n)).functional (x (r n) m) ≤
      (P.datum (r n)).functional (y n t) + D * r n) {κ : ℕ → (ℂ → ℝ × Y) → ℤ}
    {τ : ℕ → ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ} :
    let z (n : ℕ) (t : ℝ) : MonopoleFloer.Field Y := ((y n t).1, (√(r n))⁻¹ • (y n t).2)
    let Z (n : ℕ) : Set (ℝ × Y) := smallSet (P.isLocalFrameOn 0) (P.datum 0).field v (z n)
    (∀ n, IsWindingForm (P.isLocalFrameOn 0) (P.datum 0).field v (z n) (τ n) ∧
      IsDiscCount (Z n) (κ n) ∧ IsCountingForm (Z n) (κ n) (τ n)) →
    ∃ (φ : ℕ → ℕ) (K : ℕ) (a : ℕ → Fin K → ℝ) (𝒞 : Fin K → Set (ℝ × Y) →₀ ℕ)
      (q : Fin (K + 1) → Set Y →₀ ℕ), StrictMono φ ∧ q 0 = m.1.1 ∧ q (Fin.last K) = p.1.1 ∧
        IsBrokenLimit α' (leftMul (P.isLocalFrameOn 0) v) (Z ∘ φ) (κ ∘ φ) a 𝒞 q := by
  intro z Z hκ
  borelize Y
  have hα' := hP.isReebFrame
  have horb (m : GeneratorBelow α Γ L) (C : Set Y) (hC : C ∈ m.1.1.support) :=
    hP.exists_orbit_eq_of_mem hα m.1.2.1.1 (m.2.trans hL) hC
  have hLm (m : GeneratorBelow α Γ L) : ∑ i, m.1.1 (T i).orbit * (T i).period < L₁ :=
    (hP.action_eq_sum_period hα m.1.2.1.1 (m.2.trans hL)).symm.trans_lt (m.2.trans hL)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.eventually (hx.eventually_isPath hP m p))
  have hN (n : ℕ) := let ⟨f, hf⟩ := hy (n + N); hN (n + N) (Nat.le_add_left N n) f _ hf
  have hrN : Tendsto (fun n => r (n + N)) atTop atTop := hr.comp (tendsto_add_atTop_nat N)
  have hb0 (y : Y) : FrameHodge.codifferential (P.isLocalFrameOn 0)
      (fun k y => (0 : Y → Fin 3 → ℝ) y k) y = 0 := by
    simp only [FrameHodge.codifferential, Pi.zero_apply, FrameHodge.frameDeriv_constant, mul_zero,
      add_zero, Finset.sum_const_zero, neg_zero]
  obtain ⟨Λ₁, h₁⟩ := hx.exists_forall_isNearOrbits hP hc p
  obtain ⟨Λ₀, h₀⟩ := hx.exists_forall_isNearOrbits hP hc m
  have hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (direction (P.isLocalFrameOn 0) (P.datum 0).field) :=
    contMDiff_direction _ _ (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero
  have hn (y : Y) : direction (P.isLocalFrameOn 0) (P.datum 0).field y ⬝ᵥ
      direction (P.isLocalFrameOn 0) (P.datum 0).field y = 1 :=
    dotProduct_direction_self _ _ ((P.datum 0).field_ne_zero y)
  obtain ⟨φ, K, a, 𝒞, q, hφ, hq0, hqK, hqT, h, -⟩ := exists_isBrokenLimit_of_isPath hdir hn
    contMDiff_const hb0 hrN
    (fun n => (hN n).1) (fun n => (hN n).2.1) (D := 4 * D)
    (fun n s => ((hN n).2.2 (D * r (n + N)) (hD (n + N)) s).trans_eq (by ring))
    (fun n => (hκ (n + N)).1) (fun n => (hκ (n + N)).2) hP.isAdapted hP.isFlatBelow.disjoint hα'
    (hP.isFlatBelow.isNondegenerateBelow hα') (hLm p) (hLm m) (Λ := max Λ₀ Λ₁)
    (fun δ hδ hδT => (hrN.eventually (h₁ δ hδ hδT)).mono fun n h => by
      obtain ⟨f, γ, hγ, hy, -⟩ := hy (n + N)
      exact (h γ hγ atTop _ (isSmoothField_slice hy.smooth) hy.tendsto_atTop).mono fun s h =>
        ⟨h.1, h.2.trans (le_max_right _ _)⟩)
    (fun δ hδ hδT => (hrN.eventually (h₀ δ hδ hδT)).mono fun n h => by
      obtain ⟨f, γ, hγ, hy, -⟩ := hy (n + N)
      exact (h _ (const_mem_gaugeGroup norm_one) atBot _ (isSmoothField_slice hy.smooth)
        (Eq.mpr (congrArg (TendsToField _ atBot _) (gaugeField_one _)) hy.tendsto_atBot)).mono
          fun s h =>
          ⟨h.1, h.2.trans (le_max_left _ _)⟩)
  have heq (m : GeneratorBelow α Γ L) (j : Fin (K + 1)) (hj : j = 0 ∨ j = Fin.last K)
      (h : ∀ i, q j (T i).orbit = m.1.1 (T i).orbit) : q j = m.1.1 := by
    ext C
    by_cases hC : ∃ i, (T i).orbit = C
    · obtain ⟨i, rfl⟩ := hC
      exact h i
    · rw [Finsupp.notMem_support_iff.1 fun h => hC ((hqT j hj C h).imp fun i h => h.symm),
        Finsupp.notMem_support_iff.1 fun h => hC (horb m C h)]
  exact ⟨fun n => φ n + N, K, a, 𝒞, q, fun i j hij => Nat.add_lt_add_right (hφ hij) N,
    heq m 0 (Or.inl rfl) hq0, heq p _ (Or.inr rfl) hqK, h⟩

/-- **The ends of flow lines** have degrees, and these compute the flow to large spinors. -/
theorem IsVortexFamily.eventually_flow_eq (hα : IsContactForm o α)
    (hP : IsFlatPath P o α α' v L₁ T) (hL : L < L₁) (hc : IsZeroEnergy P α' v c)
    (hx : IsVortexFamily P α' v c T g x k) (m : GeneratorBelow α Γ L) {Φ : ι → ℝ → ℂ →L[ℝ] ℂ}
    (hΦ0 : ∀ i, Φ i 0 = ContinuousLinearMap.id ℝ ℂ) (hΦ : ∀ i t z, HasDerivAt (fun s => Φ i s z)
      (VortexLine.flow ((T i).rotation t) ((T i).shear t) (Φ i t z)) t) [MeasurableSpace Y]
    [BorelSpace Y] {β : Y → ℍ[ℝ]} (hβ : SpinorFlow.IsTubeSection hP.isReebFrame.orientedFrame T v
      (direction (P.isLocalFrameOn 0) (P.datum 0).field) β) :
    ∀ᶠ r in atTop, ∀ γ ∈ gaugeGroup Y, ∀ (l : Filter ℝ) (y : ℝ → MonopoleFloer.Field Y),
      (∀ t, IsSmoothField (y t)) → TendsToField (P.datum r).frame l y
        (gaugeField (P.datum r).isLocalFrameOn (P.datum r).field γ (x r m)) → ∀ᶠ s in l, ∃ χ k,
        SpinorFlow.HasTubeDegree hP.isReebFrame.orientedFrame T v
          (direction (P.isLocalFrameOn 0) (P.datum 0).field) β (alphaPath (P.isLocalFrameOn 0)
            (P.datum 0).field v (fun t => ((y t).1, (√r)⁻¹ • (y t).2)) s) χ k ∧
        ∀ z, IsSmoothField z → (∀ y, z.2 y ≠ 0) → ∃ t₀ : ℝ, ∀ t ≥ t₀,
          ((P.datum r).flow (gaugeField (P.datum r).isLocalFrameOn (P.datum r).field γ (x r m))
            (z.1, t • z.2) : ℝ) = k - SpinorFlow.spinorDegree hP.isReebFrame.orientedFrame z.2 -
              (∑ i, (m.1.1 (T i).orbit * χ i + ∑ k ∈ Finset.Icc 1 (m.1.1 (T i).orbit),
                conleyZehnderIndex (Φ i) (k * (T i).period)) : ℤ) := by
  borelize Y
  obtain ⟨e, he, n, h₁, h₂, h₃, h₄, h₅, rfl⟩ := hP.toIsReebPath.exists_eq
  let P : DataPath Y := ⟨fun _ => e, fun _ => he, h₁, n, h₂, h₃, fun t y => t • v y, h₄, h₅⟩
  have hR : IsReebFrame o he α' v := hP.isReebFrame
  have hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he (P.datum 0).field) :=
    contMDiff_direction he _ (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero
  have hn1 (y : Y) : direction he (P.datum 0).field y ⬝ᵥ direction he (P.datum 0).field y = 1 :=
    dotProduct_direction_self he _ ((P.datum 0).field_ne_zero y)
  have hper (r : ℝ) : (P.datum r).perturbation = perturbation v 0 r := by
    funext x
    exact Prod.ext (funext fun y => funext fun k => (sub_zero _).symm) rfl
  obtain ⟨M, C, hM⟩ := hx.exists_isApproximate m
  obtain ⟨Λ, hΛ⟩ := hx.exists_forall_isNearOrbits hP hc m
  have hmL : ∑ i, m.1.1 (T i).orbit * (T i).period < L₁ :=
    (hP.action_eq_sum_period hα m.1.2.1.1 (m.2.trans hL)).symm.trans_lt (m.2.trans hL)
  obtain ⟨δ, hδ, hδT⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => 0)
    (y := fun i => (T i).radius / 4) fun i => div_pos (T i).radius_pos (by norm_num)
  simp only [zero_add] at hδT
  have hδT' (i : ι) : δ < (T i).radius := by linarith [hδT i, (T i).radius_pos]
  have h1 := M.eventually_flow_eq (P.datum 0) rfl hR hP.isFlatBelow hP.isAdapted hx.isRadialVortex
    hmL (Λ := Λ) (w := fun r => x r m) (C := C) (by
      filter_upwards [hM, hx.eventually_isMonopole m, hΛ δ hδ hδT'] with r h1 h2 h3
      have h4 : gaugeField (P.datum r).isLocalFrameOn (P.datum r).field (fun _ => 1) (x r m) =
        x r m := gaugeField_one _
      exact ⟨hper r ▸ h2.1.1, h1, ((h3 _ (const_mem_gaugeGroup norm_one) atTop (fun _ => x r m)
        (fun _ => h2.1.smooth) (h4.symm ▸ tendsToField_const _ _ _)).exists).choose_spec.2⟩) hΦ0 hΦ
  have hT1 (i : ι) : ∀ y ∈ (T i).image (T i).radius, v y = ![1, 0, 0] := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hP.isAdapted i).field_eq p hp
  filter_upwards [h1, hΛ δ hδ hδT', hx.eventually_isMonopole m, eventually_gt_atTop 0]
    with r h1 h2 hm hr γ hγ l y hy hl
  have hr0 : 0 < √r := Real.sqrt_pos.2 hr
  filter_upwards [h2 γ hγ l y hy hl, hl.2 [] (√r / 16) (by positivity)] with s h3 h4
  let ζ : MonopoleFloer.Field Y := ((y s).1, (√r)⁻¹ • (y s).2)
  have hζ : IsSmoothField ζ :=
    ⟨(hy s).1, ((√r)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (hy s).2⟩
  obtain ⟨χ, k, hk⟩ := hβ.exists_hasTubeDegree hT1 hP.isFlatBelow.disjoint hR.contMDiff hn
    hR.dotProduct_self hn1 (A := alphaPath he (P.datum 0).field v (fun _ => ζ) 0)
    ((isSmoothFunctionFamily_alphaPath hn hR.contMDiff
      ⟨hζ.1.comp contMDiff_snd, hζ.2.comp contMDiff_snd⟩).contMDiff 0).continuous
    (fun y => imQ_mul_alphaPart (hR.dotProduct_self y) (hn1 y)) fun q hq h0 => by
      have h5 := h3.1.le_norm_sq q fun i ⟨p, hp, hpq⟩ => hq i ⟨p, hp.trans (hδT i), hpq⟩
      have h6 : ‖alphaPath he (P.datum 0).field v (fun _ => ζ) 0 q‖ ^ 2 = 0 := by simp [h0]
      exact absurd (h5.trans_eq h6) (by norm_num)
  refine ⟨χ, k, hk, fun z hz hz0 => ?_⟩
  obtain ⟨t₀, ht₀⟩ := h1 γ hγ ζ (fun q => by
    change ‖(√r)⁻¹ • (y s).2 q - (√r)⁻¹ • _‖ ≤ 1 / 16
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_le_iff₀ hr0]
    exact (h4 q).le.trans_eq (by ring)) β χ k hβ hk z hz hz0
  refine ⟨t₀, fun t ht => ?_⟩
  have h5 := SliceDatum.flow_eq_of_const (D := P.datum 0) (c := (P.datum 0).perturbation 0) rfl
    (c' := (P.datum r).perturbation 0) (P.datum r).isTame
    (isSmoothField_gaugeField hn hγ hm.1.smooth) (y := (z.1, t • z.2))
    ⟨hz.1, (t • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hz.2⟩
  exact (congrArg (Int.cast (R := ℝ)) h5).trans (ht₀ t ht)

/-- **The flow of lines** between the monopoles is the sum of the indices of the levels of their
broken limit. -/
theorem IsFlatPath.eventually_flow_eq_sum (hα : IsContactForm o α)
    {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    (hJ : IsCompatibleStructure α J) (hP : IsFlatPath P o α α' v L₁ T) (hL : L < L₁)
    (hc : IsZeroEnergy P α' v c) (hx : IsVortexFamily P α' v c T g x k) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {p m : GeneratorBelow α Γ L} {y : ℕ → ℝ → MonopoleFloer.Field Y}
    {f : ℕ → ℤ} (hy : ∀ n, IsLineBetween P (r n) (x (r n) m) (x (r n) p) (f n) (y n))
    {κ : ℕ → (ℂ → ℝ × Y) → ℤ} {τ : ℕ → ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
    {K : ℕ} {a : ℕ → Fin K → ℝ} {𝒞 : Fin K → Set (ℝ × Y) →₀ ℕ} {q : Fin (K + 1) → Set Y →₀ ℕ}
    {I : Fin K → ℤ} :
    let z (n : ℕ) (t : ℝ) : MonopoleFloer.Field Y := ((y n t).1, (√(r n))⁻¹ • (y n t).2)
    let Z (n : ℕ) : Set (ℝ × Y) := smallSet (P.isLocalFrameOn 0) (P.datum 0).field v (z n)
    (∀ n, IsWindingForm (P.isLocalFrameOn 0) (P.datum 0).field v (z n) (τ n) ∧
      IsCountingForm (Z n) (κ n) (τ n)) →
    IsBrokenLimit α' (leftMul (P.isLocalFrameOn 0) v) Z κ a 𝒞 q → q 0 = m.1.1 →
    q (Fin.last K) = p.1.1 → (∀ i, HasTamedIndex α J α' (leftMul (P.isLocalFrameOn 0) v) (q i.succ)
      (q i.castSucc) (𝒞 i) (I i)) → ∀ᶠ n in atTop, f n = ∑ i, I i := by
  intro z Z hκ h hq0 hqK hI
  borelize Y
  have hR := hP.isReebFrame
  have hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (direction (P.isLocalFrameOn 0) (P.datum 0).field) :=
    contMDiff_direction _ _ (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero
  have hn1 (y : Y) : direction (P.isLocalFrameOn 0) (P.datum 0).field y ⬝ᵥ
      direction (P.isLocalFrameOn 0) (P.datum 0).field y = 1 :=
    dotProduct_direction_self _ _ ((P.datum 0).field_ne_zero y)
  have hT1 (i : ι) : ∀ y ∈ (T i).image (T i).radius, v y = ![1, 0, 0] := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hP.isAdapted i).field_eq p hp
  have hqL : action α (q (Fin.last K)) < L₁ := hqK ▸ p.2.trans hL
  have hq (j : Fin (K + 1)) := hP.isOrbitSet_of_isBrokenLimit hα (hqK ▸ p.1.2.1.1) hqL h j
  choose Φ hΦ0 hΦ using fun i => (T i).exists_linearFlow
  obtain ⟨ψ, hψ, hψα, hψT⟩ := hP.isFlatBelow.exists_section hR
  choose w c' q' hw hc' hq' hI' using fun i =>
    hP.exists_eq_of_hasTamedIndex hα hJ hψ hψα hψT hΦ0 hΦ ((hq i.succ).2.trans_lt hqL) (hI i)
  obtain ⟨M, -⟩ := hx.exists_isApproximate m
  have hβ : SpinorFlow.IsTubeSection hR.orientedFrame T v
      (direction (P.isLocalFrameOn 0) (P.datum 0).field) fun y => star (M.turn y) :=
    ⟨contMDiff_star_quaternion M.contMDiff_turn, fun i y hy =>
      SpinorFlow.imQ_mul_star (M.isVortexSet.isAdapted i) M.normSq_turn M.imQ_direction hy⟩
  have hz (n : ℕ) : IsSmoothFamily (z n) :=
    let ⟨_, _, hy, _⟩ := hy n
    ⟨hy.smooth.1, ((√(r n))⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hy.smooth.2⟩
  obtain ⟨b, b', hb⟩ := SpinorFlow.exists_forall_sub_eq_sum hR hn hn1 hT1 hP.isFlatBelow.disjoint
    hψ hψα hψT h (fun j C hC => (hP.exists_orbit_eq_of_mem hα (hq j).1 ((hq j).2.trans_lt hqL)
      hC).imp fun i h => h.symm) hw
    (fun i => ⟨c' i, q' i, hc' i, hq' i, rfl⟩) (fun n => SpinorFlow.countsZeros_alphaPath hn hn1
      hR.contMDiff hR.dotProduct_self (hz n) (hκ n).1 (hκ n).2) hβ
  filter_upwards [hb, hr.eventually (hx.eventually_flow_eq hα hP hL hc m hΦ0 hΦ hβ),
    hr.eventually (hx.eventually_flow_eq hα hP hL hc p hΦ0 hΦ hβ),
    hr.eventually (hx.eventually_isMonopole m), hr.eventually (hx.eventually_isMonopole p)]
    with n h1 h2 h3 hm hp
  obtain ⟨γ, hγ, hy, hf⟩ := hy n
  have h4 : gaugeField (P.datum (r n)).isLocalFrameOn (P.datum (r n)).field (fun _ => 1)
    (x (r n) m) = x (r n) m := gaugeField_one _
  have h2 := h2 _ (const_mem_gaugeGroup norm_one) atBot _ (isSmoothField_slice hy.smooth)
    (h4.symm ▸ hy.tendsto_atBot)
  have h3 := h3 γ hγ atTop _ (isSmoothField_slice hy.smooth) hy.tendsto_atTop
  obtain ⟨t, ⟨χ, k, hk, h2⟩, ht⟩ := (h2.and (eventually_le_atBot (b n))).exists
  obtain ⟨t', ⟨χ', k', hk', h3⟩, ht'⟩ := (h3.and (eventually_ge_atTop (b' n))).exists
  obtain ⟨t₀, h2⟩ := h2 (0, fun _ => 1) ⟨contMDiff_const, contMDiff_const⟩ fun _ => one_ne_zero
  obtain ⟨t₁, h3⟩ := h3 (0, fun _ => 1) ⟨contMDiff_const, contMDiff_const⟩ fun _ => one_ne_zero
  have h1 := h1 t ht t' ht' χ χ' k k' hk hk'
  have h2 := h2 (max t₀ t₁) (le_max_left _ _)
  have h3 := h3 (max t₀ t₁) (le_max_right _ _)
  have h5 := SliceDatum.flow_add (D := P.datum (r n)) hm.1.smooth
    (isSmoothField_gaugeField (contMDiff_direction (P.datum (r n)).isLocalFrameOn _
      (P.datum (r n)).contMDiff_field (P.datum (r n)).field_ne_zero) hγ hp.1.smooth)
    (z := (0, max t₀ t₁ • fun _ => 1)) ⟨contMDiff_const, contMDiff_const⟩
  have h2 := (congrArg (fun w => ((P.datum (r n)).flow w (0, max t₀ t₁ • fun _ => 1) : ℝ))
    h4).symm.trans h2
  -- the indices of the orbits
  let S (j : Fin (K + 1)) : ℤ := ∑ i, ∑ k ∈ Finset.Icc 1 (q j (T i).orbit),
    conleyZehnderIndex (Φ i) (k * (T i).period)
  have h6 : ∑ i, I i = ∑ i, (∑ k : ↥(𝒞 i).support, (𝒞 i k : ℤ) * c' i k +
      ∑ k : ↥(𝒞 i).support, ∑ l : ↥(𝒞 i).support, (𝒞 i k : ℤ) * 𝒞 i l * q' i k l) +
        (S (Fin.last K) - S 0) := by
    have h7 := (Fin.sum_univ_succ S).symm.trans (Fin.sum_univ_castSucc S)
    rw [Finset.sum_congr rfl fun i _ => hI' i, Finset.sum_add_distrib]
    simp only [Finset.sum_sub_distrib]
    change _ + (∑ i : Fin K, S i.succ - ∑ i : Fin K, S i.castSucc) = _
    linarith
  have h7 := congrArg (Int.cast (R := ℝ)) h5
  simp only [S, hqK, hq0, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h1 h2 h3 h6
  simp only [Int.cast_add, Int.cast_sub] at h1 h2 h3 h7
  have h8 : (f n : ℝ) = (∑ i, I i : ℤ) := by
    rw [h6, ← hf]
    simp only [Int.cast_add, Int.cast_sub]
    linarith
  exact Int.cast_injective h8

/-- **Flow lines of flow at most one** converge to rigid currents. -/
theorem IsFlatPath.exists_hasCurrentLimit (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hP : IsFlatPath P o α α' v L₁ T) (hL : L < L₁) (hc : IsZeroEnergy P α' v c)
    (hx : IsVortexFamily P α' v c T g x k)
    {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (hJ : IsRegularStructure α J)
    {d : FarFloer.Taubes.OrientationData α J}
    (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {p m : GeneratorBelow α Γ L} {y : ℕ → ℝ → MonopoleFloer.Field Y}
    {D : ℝ} (hy : ∀ n, ∃ f ≤ 1, IsLineBetween P (r n) (x (r n) m) (x (r n) p) f (y n))
    (hD : ∀ n t, (P.datum (r n)).functional (x (r n) m) ≤
      (P.datum (r n)).functional (y n t) + D * r n) (h0 : ∀ n, ∃ t, y n t ≠ x (r n) m) :
    ∃ (φ : ℕ → ℕ) (k : Fin R.card), StrictMono φ ∧ R.lower k = m ∧ R.upper k = p ∧
      HasCurrentLimit P α' v (r ∘ φ) (y ∘ φ) p.1.1 m.1.1 (R.current k).toCurrent := by
  have hR := hP.isReebFrame
  have hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (direction (P.isLocalFrameOn 0) (P.datum 0).field) :=
    contMDiff_direction _ _ (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero
  have hn1 (y : Y) : direction (P.isLocalFrameOn 0) (P.datum 0).field y ⬝ᵥ
      direction (P.isLocalFrameOn 0) (P.datum 0).field y = 1 :=
    dotProduct_direction_self _ _ ((P.datum 0).field_ne_zero y)
  choose f hf hy using hy
  -- the forms of the zeros
  have h1 (n : ℕ) : ∃ τ κ, IsWindingForm (P.isLocalFrameOn 0) (P.datum 0).field v
      (fun t => ((y n t).1, (√(r n))⁻¹ • (y n t).2)) τ ∧
      IsDiscCount (smallSet (P.isLocalFrameOn 0) (P.datum 0).field v
        fun t => ((y n t).1, (√(r n))⁻¹ • (y n t).2)) κ ∧
      IsCountingForm (smallSet (P.isLocalFrameOn 0) (P.datum 0).field v
        fun t => ((y n t).1, (√(r n))⁻¹ • (y n t).2)) κ τ := by
    obtain ⟨_, _, h1, _⟩ := hy n
    have hz : IsSmoothFamily (Y := Y) fun t => ((y n t).1, (√(r n))⁻¹ • (y n t).2) :=
      ⟨h1.smooth.1, ((√(r n))⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp h1.smooth.2⟩
    obtain ⟨τ, hτ⟩ := exists_isWindingForm hdir hn1 hR.contMDiff hz
    obtain ⟨κ, h2, h3, -⟩ := hτ.exists_isDiscCount hdir hn1 hR.contMDiff hR.dotProduct_self hz
    exact ⟨τ, κ, hτ, h2, h3⟩
  choose τ κ hκ using h1
  obtain ⟨φ, K, a, 𝒞, q, hφ, hq0, hqK, h⟩ :=
    hP.exists_isBrokenLimit hα hL hc hx hr (fun n => ⟨_, hy n⟩) hD hκ
  -- the indices of the levels
  have hqL : action α (q (Fin.last K)) < L := hqK ▸ p.2
  have hq (j : Fin (K + 1)) :=
    hP.isOrbitSet_of_isBrokenLimit hα (hqK ▸ p.1.2.1.1) (hqL.trans hL) h j
  choose I hI using fun i : Fin K => hP.exists_hasTamedIndex hα hn hJ.1 (hq i.succ).1
    ((hq i.succ).2.trans_lt (hqL.trans hL)) (h.isTamedCurrent i)
  have h1 (i : Fin K) : 1 ≤ I i := (R.one_le ((hq i.succ).2.trans_lt hqL)
    (hI i)).resolve_left fun h' => (h.action_lt i).ne (congrArg _ h'.1).symm
  have hrφ := hr.comp hφ.tendsto_atTop
  have h2 := hP.eventually_flow_eq_sum hα hJ.1 hL hc hx hrφ (fun n => hy (φ n))
    (fun n => ⟨(hκ (φ n)).1, (hκ (φ n)).2.2⟩) h hq0 hqK hI
  have hK : K ≤ 1 := by
    obtain ⟨n, hn⟩ := h2.exists
    have h3 := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i).trans
      (hn.symm.trans_le (hf (φ n)))
    simpa using h3
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hK with rfl | rfl
  · obtain rfl : m = p := Subtype.ext (Subtype.ext (hq0.symm.trans hqK))
    obtain ⟨n, hn, hm⟩ := (h2.and (hrφ.eventually (hx.eventually_isMonopole m))).exists
    obtain ⟨γ, hγ, h3, h4⟩ := hy (φ n)
    have hm : IsSmoothField (x (r (φ n)) m) := hm.1.smooth
    have h5 := SliceDatum.flow_gaugeField (D := P.datum (r (φ n))) hγ hm
    have h6 := isSmoothField_gaugeField (contMDiff_direction (P.datum (r (φ n))).isLocalFrameOn _
      (P.datum (r (φ n))).contMDiff_field (P.datum (r (φ n))).field_ne_zero) hγ hm
    rw [show (P.datum (r (φ n))).flow _ _ = 0 from h4.trans (hn.trans (Finset.sum_empty)),
      Int.cast_zero, mul_zero] at h5
    obtain ⟨t, ht⟩ := h0 (φ n)
    have h7 := (P.datum (r (φ n))).eq_of_functional_eq hm h6 h3 (sub_eq_zero.1 h5.symm)
    refine absurd (TendsToField.eq (l := atBot) ?_ h3.tendsto_atBot) ht
    rw [show y (φ n) = fun _ => y (φ n) t from funext fun s => (h7 s).trans (h7 t).symm]
    exact tendsToField_const _ _ _
  · have h3 : I 0 = 1 := by
      obtain ⟨n, hn⟩ := h2.exists
      exact ((Fin.sum_univ_one I).symm.trans_le (hn.symm.trans_le (hf (φ n)))).antisymm (h1 0)
    obtain ⟨k, b, hk, hk', h𝒞⟩ := R.exists_eq (p := p) (m := m) (𝒞 := 𝒞 0) (by
      rw [← hqK, ← hq0, ← h3]
      exact hI 0)
    refine ⟨φ, k, hφ, hk', hk, κ ∘ φ, τ ∘ φ, fun n => a n 0 + b, fun n => hκ (φ n), ?_⟩
    have h4 := h.add hR.isContactForm (fun n => (hκ (φ n)).2.1) (b := fun _ _ => b)
      (s := fun _ => b) fun _ => tendsto_const_nhds
    convert h4 using 1
    · rfl
    · exact funext fun n => funext fun i => by rw [Subsingleton.elim i 0]
    · funext i
      have h5 := translate_translate_neg (-b) (R.current k).toCurrent
      rw [neg_neg, ← h𝒞] at h5
      exact h5.symm.trans (congrArg (EmbeddedContact.translate (-b) ∘ 𝒞) (Subsingleton.elim 0 i))
    · funext i
      fin_cases i
      exacts [hq0.symm, hqK.symm]

end SeibergWitten.VortexSurface
