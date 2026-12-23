/-
The frame exponent of glued subgroups on nearly unchanged curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.MapBlocks
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.MapClasses
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.MapCup
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.MapCutOff
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.MapEnergy
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.MapForms
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Surface

/-!
# The frame exponent of glued subgroups

When the collapse of a glued surface is holomorphic off a small neighbourhood of the two glued
points, harmonic forms cut off near these points pull back to closed forms of the same energy and
periods, and their holomorphic parts give a symplectic map of the holomorphic forms which
lengthens little.  So the frame exponent of the glued subgroups tends to the exponent of the
subgroups.

## Main results

* `FarTopology.ConformalBlocks.exists_linearMap_collapse`: the map of holomorphic forms.
* `FarTopology.ConformalBlocks.exists_isOpen_norm_frameExponent_sub_lt`: the limit.
-/

noncomputable section

open Set Filter AlgebraicTopology BordismB BordismB.MarkedSurface StableMappingClass.Moduli Module
open scoped Manifold ContDiff Topology ComplexConjugate

namespace FarTopology.ConformalBlocks

variable {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- The exact form of a real function has the energy of its `∂̄`. -/
theorem formEnergy_dbar_ofReal {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [CompactSpace X] {H : X → ℝ} (hH : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H) :
    formEnergy (dbar fun x => (H x : ℂ)) = formEnergy (del fun x => (H x : ℂ)) := by
  simp [formEnergy, dbar_ofReal hH, Complex.normSq_conj]

/-- The energy of real combinations is carried along the collapse where it is holomorphic. -/
theorem formEnergy_sum_eq_of_collapse (G : S.Glueing p q g S') (C : ComplexStructure S.surface)
    (C' : ComplexStructure S'.surface) {K : Set S.surface.carrier} (hK : IsCompact K)
    (hpK : (p : S.surface.carrier) ∉ K) (hqK : (q : S.surface.carrier) ∉ K)
    (hol : ∀ y, G.collapse y ∈ K →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C'.Curve) (M' := C.Curve) G.collapse y)
    {ι : Type*} [Fintype ι] (r : ι → ℝ) {η : ι → CovectorField S.surface.carrier}
    (hsupp : ∀ k, ∀ x ∉ K, η k x = 0) {η' : ι → CovectorField S'.surface.carrier}
    (hpull : ∀ k, ∀ y ∉ range G.seam,
      η' k y = (η k (G.collapse y)).comp (mfderiv (𝓡 2) (𝓡 2) G.collapse y))
    (hseam : ∀ k, ∀ y ∈ range G.seam, η' k y = 0)
    {a : ι → atlas ℂ C.Curve → ℂ → ℂ} (ha : ∀ k, a k ∈ realClosedForms C.Curve)
    (hcoef : ∀ k, ∀ e : atlas ℂ C.Curve, ∀ x : S.surface.carrier, x ∈ e.1.source → ∀ v,
      η k x v = (2 * (a k e (e.1 x) *
        coordinateDifferential (X := S.surface.carrier) e.1 x v).re : ℝ))
    {a' : ι → atlas ℂ C'.Curve → ℂ → ℂ} (ha' : ∀ k, a' k ∈ realClosedForms C'.Curve)
    (hcoef' : ∀ k, ∀ e : atlas ℂ C'.Curve, ∀ y : S'.surface.carrier, y ∈ e.1.source → ∀ v,
      η' k y v = (2 * (a' k e (e.1 y) *
        coordinateDifferential (X := S'.surface.carrier) e.1 y v).re : ℝ)) :
    formEnergy (∑ k, r k • a' k) = formEnergy (∑ k, r k • a k) := by
  have key : ∀ (c : ι → ℂ) (d : ℂ),
      ∑ k, (r k : ℂ) * ((2 * (c k * d).re : ℝ) : ℂ) =
        ((2 * ((∑ k, r k • c k) * d).re : ℝ) : ℂ) := fun c d => by
    simp [Finset.sum_mul, Finset.sum_sub_distrib, Finset.mul_sum, Complex.real_smul, mul_sub,
      mul_assoc, mul_left_comm]
  refine formEnergy_eq_of_collapse G C C' hK hpK hqK hol (η := fun x => ∑ k, (r k : ℂ) • η k x) ?_
    (η' := fun y => ∑ k, (r k : ℂ) • η' k y) ?_ ?_
    (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ (r k) (ha k)) ?_
    (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ (r k) (ha' k)) ?_
  · exact fun x hx => ContinuousLinearMap.ext fun v => by simp [hsupp _ x hx]
  · exact fun y hy => ContinuousLinearMap.ext fun v => by simp [hpull _ y hy]
  · exact fun y hy => ContinuousLinearMap.ext fun v => by simp [hseam _ y hy]
  · intro e x hx v
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      hcoef _ e x hx, Finset.sum_apply, Pi.smul_apply]
    exact key _ _
  · intro e y hy v
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      hcoef' _ e y hy, Finset.sum_apply, Pi.smul_apply]
    exact key _ _

/-- **Holomorphic forms along the collapse**: near the two points there is a neighbourhood off
which holomorphy of the collapse gives a real map of the holomorphic forms which keeps the
pairings with the classes of the pinched surface and increases the energy little. -/
theorem exists_linearMap_collapse (G : S.Glueing p q g S') (C : ComplexStructure S.surface)
    {ε : ℝ} (hε : 0 < ε) :
    letI := C.chartedSpace
    letI := C.isRiemannSurface
    ∀ (Θ : singularCohomologyB ℤ S.surface.carrier ℤ 1 →+
      RiemannSurface.holomorphicOneForms S.surface.carrier),
    (∀ a, ∀ h ∈ RiemannSurface.holomorphicOneForms S.surface.carrier,
      ∀ hc : IsClosedField (covectorOfForm h),
        hc.periodMap a = -2 * Complex.I * formPairing (fun e z => conj ((Θ a).1 e z)) h) →
    ∃ U : Set S.surface.carrier, IsOpen U ∧ (p : S.surface.carrier) ∈ U ∧
      (q : S.surface.carrier) ∈ U ∧
      ∀ C' : ComplexStructure S'.surface,
        (∀ y, G.collapse y ∉ U →
          MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C'.Curve) (M' := C.Curve) G.collapse y) →
        (letI := C'.chartedSpace
         letI := C'.isRiemannSurface
         ∀ (Θ' : singularCohomologyB ℤ S'.surface.carrier ℤ 1 →+
            RiemannSurface.holomorphicOneForms S'.surface.carrier),
          (∀ a, ∀ h ∈ RiemannSurface.holomorphicOneForms S'.surface.carrier,
            ∀ hc : IsClosedField (covectorOfForm h),
              hc.periodMap a = -2 * Complex.I * formPairing (fun e z => conj ((Θ' a).1 e z)) h) →
          ∃ L : RiemannSurface.holomorphicOneForms S.surface.carrier →ₗ[ℝ]
              RiemannSurface.holomorphicOneForms S'.surface.carrier,
            (∀ x, formEnergy (L x).1 ≤ (1 + ε) * formEnergy x.1) ∧
            ∀ b x, (formPairing (fun e z => conj ((Θ' (singularCohomologyB.map ℤ ℤ 1
                (⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y), G.continuous_pinch⟩ :
                  C(S'.surface.carrier, Pinch (p : S.surface.carrier) q)) b)).1 e z)) (L x).1).im =
              (formPairing (fun e z => conj ((Θ (singularCohomologyB.map ℤ ℤ 1
                (pinchMap (p : S.surface.carrier) q) b)).1 e z)) x.1).im) := by
  classical
  let := C.chartedSpace
  have := C.isRiemannSurface
  let V := RiemannSurface.holomorphicOneForms S.surface.carrier
  let cd : InnerProductSpace.Core ℂ V := holomorphicCore
  let : NormedAddCommGroup V := cd.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore cd.toCore
  intro Θ hper
  let : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  obtain ⟨m, ⟨o⟩⟩ : ∃ m, Nonempty (OrthonormalBasis (Fin m) ℝ V) :=
    ⟨_, ⟨stdOrthonormalBasis ℝ V⟩⟩
  have hε₁ : 0 < ε / (m + 1) := by positivity
  choose N F η hN hQN hF hη hη0 hηeq hE using fun k => exists_cutOff_realField C
    {(p : S.surface.carrier), (q : S.surface.carrier)} hε₁ (o k).1 (o k).2
  have hFs : ∀ k, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (F k) := fun k => by
    simpa [Function.comp_def] using
      Complex.reCLM.contMDiff.comp (contMDiff_of_isSmoothFunction (hF k))
  let a : Fin m → atlas ℂ S.surface.carrier → ℂ → ℂ := fun k =>
    (o k).1 + del fun x => (F k x : ℂ)
  have ha : ∀ k, a k ∈ realClosedForms S.surface.carrier := fun k =>
    add_mem (holomorphicOneForms_le_realClosedForms (o k).2) (del_mem_realClosedForms (hFs k))
  have hcoef : ∀ k, ∀ e : atlas ℂ S.surface.carrier, ∀ x ∈ e.1.source, ∀ v,
      η k x v = (2 * (a k e (e.1 x) * coordinateDifferential e.1 x v).re : ℝ) :=
    fun k e x hx v => by
    rw [hηeq k, ← map_add]
    exact realField_apply_chart C (ha k) e x hx v
  have hU : IsOpen (⋂ k, N k) := isOpen_iInter_of_finite hN
  have hpN : ∀ k, (p : S.surface.carrier) ∈ N k := fun k => hQN k (by simp)
  have hqN : ∀ k, (q : S.surface.carrier) ∈ N k := fun k => hQN k (by simp)
  refine ⟨⋂ k, N k, hU, mem_iInter.2 hpN, mem_iInter.2 hqN, fun C' hol => ?_⟩
  let := C'.chartedSpace
  have := C'.isRiemannSurface
  let V' := RiemannSurface.holomorphicOneForms S'.surface.carrier
  let cd' : InnerProductSpace.Core ℂ V' := holomorphicCore
  let : NormedAddCommGroup V' := cd'.toNormedAddCommGroup
  let : InnerProductSpace ℂ V' := InnerProductSpace.ofCore cd'.toCore
  intro Θ' hper'
  have hp : ∀ k, ∀ᶠ y in 𝓝 (p : S.surface.carrier), η k y = 0 := fun k =>
    eventually_of_mem ((hN k).mem_nhds (hpN k)) (hη0 k)
  have hq : ∀ k, ∀ᶠ y in 𝓝 (q : S.surface.carrier), η k y = 0 := fun k =>
    eventually_of_mem ((hN k).mem_nhds (hqN k)) (hη0 k)
  choose η' hη' hpull hseam using fun k => exists_isClosedField_collapse G (hη k) (hp k) (hq k)
  have hreal : ∀ k y v, (η' k y v).im = 0 := fun k y v => by
    by_cases hy : y ∈ range G.seam
    · rw [hseam k y hy]
      rfl
    · rw [hpull k y hy]
      exact (congrArg Complex.im
        (hcoef k (chartMem (G.collapse y)) _ (mem_chart_source ℂ _) _)).trans (Complex.ofReal_im _)
  choose a' ha' hcoef' using fun k => exists_realClosedForm_of_isClosedField C' (hη' k) (hreal k)
  choose θ' hθ' H' hH' hsum using fun k => exists_eq_holomorphic_add_del
    (X := S'.surface.carrier) (fun σ hσ => (exists_dbar_eq_iff hσ).2) (ha' k)
  let u : Fin m → V' := fun k => ⟨θ' k, hθ' k⟩
  let L : V →ₗ[ℝ] V' := o.toBasis.constr ℝ u
  have hL : ∀ x, L x = ∑ k, o.repr x k • u k := fun x => by
    simp [L, Module.Basis.constr_apply_fintype]
  refine ⟨L, fun x => ?_, fun b x => ?_⟩
  · set r : Fin m → ℝ := fun k => o.repr x k
    obtain ⟨H, hH, heH⟩ := (exactForms S.surface.carrier).sum_mem (t := Finset.univ)
      fun k _ => (exactForms _).smul_mem (r k) (del_mem_exactForms (hFs k))
    obtain ⟨J, hJ, heJ⟩ := (exactForms S'.surface.carrier).sum_mem (t := Finset.univ)
      fun k _ => (exactForms _).smul_mem (r k) (del_mem_exactForms (hH' k))
    have hsumC : ∑ k, r k • a k = x.1 + del fun y => (H y : ℂ) := by
      rw [← heH]
      conv_rhs => rw [← o.sum_repr x]
      simp [a, r, smul_add, Finset.sum_add_distrib]
    have hsumC' : ∑ k, r k • a' k = (L x).1 + del fun y => (J y : ℂ) := by
      rw [← heJ, hL, AddSubmonoidClass.coe_finsetSum]
      exact (Finset.sum_congr rfl fun k _ => (congrArg (r k • ·) (hsum k)).trans (smul_add _ _ _))
        |>.trans Finset.sum_add_distrib
    have hrx : ∑ k, r k ^ 2 = formEnergy x.1 := by
      rw [← re_formPairing_conj_self]
      show _ = (inner ℂ x x).re
      rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, ← o.repr.norm_map x,
        EuclideanSpace.norm_sq_eq]
      simp [r, sq_abs]
    have hX0 : 0 ≤ formEnergy x.1 :=
      formEnergy_nonneg (holomorphicOneForms_le_realClosedForms x.2)
    have hK : IsCompact (⋂ k, N k)ᶜ := hU.isClosed_compl.isCompact
    have e := formEnergy_sum_eq_of_collapse G C C' hK (fun h => h (mem_iInter.2 hpN))
      (fun h => h (mem_iInter.2 hqN)) (fun y hy => hol y hy) r
      (fun k y hy => hη0 k y (mem_iInter.1 (not_not.1 hy) k)) hpull hseam ha hcoef ha' hcoef'
    have hb : formEnergy (del fun y => (H y : ℂ)) ≤ ε * formEnergy x.1 := by
      rw [← heH]
      refine (formEnergy_sum_smul_le r fun k => del_mem_realClosedForms (hFs k)).trans ?_
      rw [hrx, mul_comm ε]
      refine mul_le_mul_of_nonneg_left ?_ hX0
      refine (Finset.sum_le_card_nsmul _ _ (ε / (m + 1)) fun k _ => ?_).trans ?_
      · exact (formEnergy_dbar_ofReal (hFs k)).symm.trans_le (hE k)
      · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
          div_le_iff₀ (by positivity)]
        nlinarith
    have hJ0 : 0 ≤ formEnergy (del fun y => (J y : ℂ)) :=
      formEnergy_nonneg (del_mem_realClosedForms hJ)
    replace e := (congrArg formEnergy hsumC').symm.trans (e.trans (congrArg formEnergy hsumC))
    replace e := (formEnergy_add_del (L x).2 hJ).symm.trans (e.trans (formEnergy_add_del x.2 hH))
    rw [formEnergy_dbar_ofReal hJ, formEnergy_dbar_ofReal hH] at e
    linarith
  · set Q := singularCohomologyB.map ℤ ℤ 1
      (⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y), G.continuous_pinch⟩ :
        C(S'.surface.carrier, Pinch (p : S.surface.carrier) q)) b
    set P := singularCohomologyB.map ℤ ℤ 1 (pinchMap (p : S.surface.carrier) q) b
    have hk : ∀ k, (inner ℂ (Θ' Q) (u k)).im = (inner ℂ (Θ P) (o k)).im := fun k => by
      have h := periodMap_of_collapse G (hη k) (hη' k) (hp k) (hq k) (hpull k) (hseam k) b
      rw [periodMap_eq_im_formPairing C' (hθ' k) (hH' k) (hsum k) (hper' Q) (hη' k) (hcoef' k),
        periodMap_eq_im_formPairing C (o k).2 (hFs k) rfl (hper P) (hη k) (hcoef k),
        Complex.ofReal_inj] at h
      exact mul_left_cancel₀ four_ne_zero h
    show (inner ℂ (Θ' Q) (L x)).im = (inner ℂ (Θ P) x).im
    conv_rhs => rw [← o.sum_repr x]
    rw [hL]
    erw [inner_sum, inner_sum, Complex.im_sum, Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    erw [inner_smul_right_eq_smul, inner_smul_right_eq_smul]
    simp [hk]

/-- **The frame exponent of glued subgroups** on curves which are the old one outside a small
neighbourhood of the two points is close to the old exponent. -/
theorem exists_isOpen_norm_frameExponent_sub_lt (G : S.Glueing p q g S')
    (C : ComplexStructure S.surface)
    {A B : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hA : S.surface.IsCupLagrangian A) (hB : S.surface.IsCupLagrangian B) {Λ : ℂ}
    (hΛ : letI := C.chartedSpace; IsFrameExponent S.surface A B Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set S.surface.carrier, IsOpen U ∧ (p : S.surface.carrier) ∈ U ∧
      (q : S.surface.carrier) ∈ U ∧
      ∀ (C' : ComplexStructure S'.surface),
        (∀ y, G.collapse y ∉ U →
          MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C'.Curve) (M' := C.Curve) G.collapse y) →
        ∀ {A' B' : Submodule ℤ (singularCohomologyB ℤ S'.surface.carrier ℤ 1)},
        A' = (A.comap (singularCohomologyB.map ℤ ℤ 1 (pinchMap (p : S.surface.carrier) q))).map
            (singularCohomologyB.map ℤ ℤ 1
              (⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y), G.continuous_pinch⟩ :
                C(S'.surface.carrier, Pinch (p : S.surface.carrier) q))) →
        B' = (B.comap (singularCohomologyB.map ℤ ℤ 1 (pinchMap (p : S.surface.carrier) q))).map
            (singularCohomologyB.map ℤ ℤ 1
              (⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y), G.continuous_pinch⟩ :
                C(S'.surface.carrier, Pinch (p : S.surface.carrier) q))) →
        S'.surface.IsCupLagrangian A' → S'.surface.IsCupLagrangian B' →
        ∀ {Λ' : ℂ}, (letI := C'.chartedSpace; IsFrameExponent S'.surface A' B' Λ') →
          ‖Λ' - Λ‖ < ε := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  let V := RiemannSurface.holomorphicOneForms S.surface.carrier
  let cd : InnerProductSpace.Core ℂ V := holomorphicCore
  let : NormedAddCommGroup V := cd.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore cd.toCore
  obtain ⟨n, R, hR, -⟩ := hΛ.2.2.2
  obtain rfl := IsFrameExponent.eq_frameExponent hΛ hR
  obtain ⟨Θ, hspan, -, hβ, hper⟩ := exists_holomorphicPeriods C
  obtain ⟨a, b, ha, hsa, hb, hsb, hba⟩ :=
    exists_eq_sum_conj_smul_of_isPeriodRatio C Θ hspan hβ hper hA hR
  obtain ⟨hn, huR, huC, -⟩ := periods_of_basis_isCupLagrangian C Θ hspan hβ hA ha hsa
  obtain ⟨-, -, hvC, -⟩ := periods_of_basis_isCupLagrangian C Θ hspan hβ hB hb hsb
  have hiso : ∀ {M : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)},
      S.surface.IsCupLagrangian M → ∀ {c : Fin n → singularCohomologyB ℤ S.surface.carrier ℤ 1},
      Submodule.span ℤ (range c) = M → ∀ i j, (inner ℂ (Θ (c i)) (Θ (c j))).im = 0 := by
    intro M hM c hc i j
    have h := hβ S.cupForm S.isCupPairing_cupForm (c i) (c j)
    rw [hM.apply_eq_zero S.isCupPairing_cupForm _ (hc ▸ Submodule.subset_span (mem_range_self i))
      _ (hc ▸ Submodule.subset_span (mem_range_self j)), Int.cast_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (by norm_num)
  obtain ⟨δ, hδ, hclose⟩ := FrameCocycle.exists_pos_norm_frameExponent_sub_lt hn.symm huC hvC
    (hiso hA hsa) (hiso hB hsb) hba hε
  obtain ⟨U, hU, hpU, hqU, hmap⟩ := exists_linearMap_collapse G C hδ Θ hper
  refine ⟨U, hU, hpU, hqU, fun C' hol A' B' hA'e hB'e hA' hB' Λ' hΛ' => ?_⟩
  let := C'.chartedSpace
  have := C'.isRiemannSurface
  let V' := RiemannSurface.holomorphicOneForms S'.surface.carrier
  let cd' : InnerProductSpace.Core ℂ V' := holomorphicCore
  let : NormedAddCommGroup V' := cd'.toNormedAddCommGroup
  let : InnerProductSpace ℂ V' := InnerProductSpace.ofCore cd'.toCore
  obtain ⟨n', R₀, hR₀, -⟩ := hΛ'.2.2.2
  obtain rfl := IsFrameExponent.eq_frameExponent hΛ' hR₀
  obtain ⟨Θ', hspan', -, hβ', hper'⟩ := exists_holomorphicPeriods C'
  obtain ⟨L, hLE, hLP⟩ := hmap C' hol Θ' hper'
  set N := singularCohomologyB.map ℤ ℤ 1 (pinchMap (p : S.surface.carrier) (q : S.surface.carrier))
  set Q := singularCohomologyB.map ℤ ℤ 1
    (⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y), G.continuous_pinch⟩ :
      C(S'.surface.carrier, Pinch (p : S.surface.carrier) q))
  choose lift hlift using exists_map_pinchMap_eq (S := S) G.isGlueingMap.1
  obtain ⟨k, s, hs, hbasis⟩ := exists_basis_glued G
  obtain ⟨hα, hsα⟩ := hbasis (fun i => lift (a i)) ha fun i => hlift (a i)
  obtain ⟨hβl, hsβ⟩ := hbasis (fun i => lift (b i)) hb fun i => hlift (b i)
  rw [hsa, ← hA'e] at hsα
  rw [hsb, ← hB'e] at hsβ
  let e := (finSumFinEquiv (m := n) (n := k)).symm
  let a' : Fin (n + k) → singularCohomologyB ℤ S'.surface.carrier ℤ 1 := fun i =>
    Q (Sum.elim (fun i => lift (a i)) s (e i))
  let b' : Fin (n + k) → singularCohomologyB ℤ S'.surface.carrier ℤ 1 := fun i =>
    Q (Sum.elim (fun i => lift (b i)) s (e i))
  have hra : range a' = range fun i => Q (Sum.elim (fun i => lift (a i)) s i) :=
    e.surjective.range_comp fun i => Q (Sum.elim (fun i => lift (a i)) s i)
  have hrb : range b' = range fun i => Q (Sum.elim (fun i => lift (b i)) s i) :=
    e.surjective.range_comp fun i => Q (Sum.elim (fun i => lift (b i)) s i)
  obtain ⟨hn', -, huC', hmax⟩ := periods_of_basis_isCupLagrangian C' Θ' hspan' hβ' hA'
    (a := a') (hα.comp e e.injective) (hra ▸ hsα)
  obtain ⟨a₀, b₀, ha₀, hsa₀, hb₀, hsb₀, hba₀⟩ :=
    exists_eq_sum_conj_smul_of_isPeriodRatio C' Θ' hspan' hβ' hper' hA' hR₀
  obtain ⟨hn₀, -, hu₀, -⟩ := periods_of_basis_isCupLagrangian C' Θ' hspan' hβ' hA' ha₀ hsa₀
  obtain rfl : n' = n + k := hn₀.trans hn'.symm
  obtain ⟨R₁, hR₁, hR₁e⟩ := FrameCocycle.exists_ratio_of_span_eq Θ' hn'.symm ha₀ hb₀
    (a' := a') (b' := b') ((hra ▸ hsα).trans hsa₀.symm) ((hrb ▸ hsβ).trans hsb₀.symm) hu₀ hba₀
  have hcup : ∀ x y, (inner ℂ (Θ' (Q x)) (Θ' (Q y))).im = (inner ℂ (Θ (N x)) (Θ (N y))).im := by
    intro x y
    have h' := hβ' S'.cupForm S'.isCupPairing_cupForm (Q x) (Q y)
    have h := hβ S.cupForm S.isCupPairing_cupForm (N x) (N y)
    rw [cupForm_map_collapse G x y, h] at h'
    exact (mul_left_cancel₀ (by norm_num) h').symm
  have hsum : Sum.elim (fun i => Θ' (Q (lift (a i)))) (fun l => Θ' (Q (s l))) =
      fun i => Θ' (Q (Sum.elim (fun i => lift (a i)) s i)) := funext fun i => by cases i <;> rfl
  obtain ⟨W, π, hW, hπ, hπle, him, hfix⟩ := FrameCocycle.exists_symplectic_reduction (n := n)
    (k := k) Θ Θ' N Q (fun c => ⟨lift c, hlift c⟩) hspan L hcup hLP (α := fun i => lift (a i))
    (s := s) (fun l => (congrArg Θ (hs l)).trans (map_zero Θ)) hn'.symm
    (by
      have e : (fun i => Θ (N (lift (a i)))) = fun i => Θ (a i) :=
        funext fun i => congrArg Θ (hlift (a i))
      exact e ▸ huR)
    (by
      rw [hsum]
      simpa [a', Function.comp_def] using huC'.comp e.symm e.symm.injective)
    (fun z hz => by
      have hr : range (fun i => Θ' (a' i)) =
          range fun i => Θ' (Q (Sum.elim (fun i => lift (a i)) s i)) :=
        e.surjective.range_comp fun i => Θ' (Q (Sum.elim (fun i => lift (a i)) s i))
      rw [hsum, ← hr]
      exact hmax z fun i => hz _)
  obtain ⟨R₂, hR₂, hR₂e⟩ := FrameCocycle.exists_ratio_left_block π
    (a := fun i => Θ' (Q (Sum.elim (fun i => lift (a i)) s i)))
    (b := fun i => Θ' (Q (Sum.elim (fun i => lift (b i)) s i)))
    (by simpa [a', Function.comp_def] using huC'.comp e.symm e.symm.injective)
    (fun _ => rfl) hπ hR₁
  have hT : ∀ c, π (L (Θ c)) = π (Θ' (Q (lift c))) := fun c => by rw [← hfix (lift c), hlift]
  have hnorm : ∀ x, ‖π (L x)‖ ≤ (1 + δ) * ‖x‖ := fun x => by
    refine (hπle _).trans (le_of_sq_le_sq ?_ (by positivity))
    have h := hLE x
    rw [← re_formPairing_conj_self, ← re_formPairing_conj_self] at h
    replace h : ‖L x‖ ^ 2 ≤ (1 + δ) * ‖x‖ ^ 2 := by
      rwa [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ]
    refine h.trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  obtain ⟨hdet, hlt⟩ := hclose ((π.restrictScalars ℝ).comp L) hW him hnorm R₂ fun i => by
    simpa [hT] using hR₂ i
  rw [← hR₁e, hR₂e hdet]
  exact hlt

end FarTopology.ConformalBlocks

end
