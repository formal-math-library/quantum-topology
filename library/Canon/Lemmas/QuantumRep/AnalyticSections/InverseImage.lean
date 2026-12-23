/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Connection.GeneratorPullback
import Canon.Lemmas.FurtherTheory.AnalyticPoints
import Canon.Lemmas.QuantumRep.AnalyticSections.LineOfSections
import Canon.Lemmas.QuantumRep.BundleMaps.BundleMap

/-!
# Inverse images of analytic line bundles

Let a morphism of varieties be, on the complex points, a map from one moduli space of flat
connections to another that is holomorphic over the irreducible classes and takes the Chern form of
the line bundle of the second back to `k` times that of the first. If the analytic line bundle of a
line bundle on the second variety is the `l`-th power of the line bundle of its moduli space, then
that of the inverse image is the power of exponent `kl`.

## Main results

* `QuantumRep.SUn.QuantumModuli.exists_isAnalyticLine_pullback`: the inverse image.
-/

open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.ValuedPoints Set Filter Topology
open StatementNotions StatementNotions.SchemePoints FlatConnection FurtherTheory.AnalyticPoints
open FurtherTheory.Faithful (IrrTotal IsSmoothCurve)
open QuantumRep.AnalyticSections
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace QuantumRep.AnalyticSections

variable {X S : Over (Spec (CommRingCat.of ℂ))}

/-- The value of the inverse image of a regular function. -/
theorem evalOrZero_appLE (m : X ⟶ S) {U : S.left.Opens} {V : X.left.Opens}
    (hV : V ≤ m.left ⁻¹ᵁ U) (f : Γ(S.left, U)) {x : analyticPoints X} (hx : x ∈ pointsIn V) :
    evalOrZero (m.left.appLE U V hV f) x = evalOrZero f (FurtherTheory.AnalyticPoints.map m x) := by
  have h : FurtherTheory.AnalyticPoints.map m x ∈ pointsIn U :=
    map_mem_pointsIn.2 (pointsIn_mono hV hx)
  rw [evalOrZero_of_mem _ h, evalHom_map]
  exact (evalOrZero_res hV (m.left.app U f) hx).trans (evalOrZero_of_mem _ _)

end QuantumRep.AnalyticSections

namespace QuantumRep.SUn

/-- A holomorphic section of the `l`-th power of a line bundle is, along a map of circle bundles
that takes the connection form back to `k` times the first one, a holomorphic section of the power
of exponent `kl`. -/
theorem isHolomorphicSectionAt_comp {E H P E' H' P' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace P]
    [ChartedSpace H P] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace P'] [ChartedSpace H' P']
    {θ : Π p : P, TangentSpace I p →L[ℝ] ℝ} {θ' : Π p : P', TangentSpace I' p →L[ℝ] ℝ}
    {W W' : Type*} {dproj : E → W} {J : W → W} {dproj' : E' → W'} {J' : W' → W'} {k l : ℕ}
    {Ψ : P → P'} {p : P} (hΨ : MDifferentiableAt I I' Ψ p)
    (hθ : ∀ v : E, θ' (Ψ p) (mfderiv I I' Ψ p v) = k * θ p v) {A : W → W'}
    (hA : ∀ v : E, dproj' (mfderiv I I' Ψ p v) = A (dproj v)) (hJ : ∀ w, A (J w) = J' (A w))
    {s : P' → ℂ} (hs : MDifferentiableAt I' 𝓘(ℝ, ℂ) s (Ψ p))
    (h : IsHolomorphicSectionAt I' θ' l dproj' J' s (Ψ p)) :
    IsHolomorphicSectionAt I θ (k * l) dproj J (s ∘ Ψ) p := by
  have h1 (v : E) : covDeriv I θ (k * l) (s ∘ Ψ) p v =
      covDeriv I' θ' l s (Ψ p) (mfderiv I I' Ψ p v) := by
    have h2 := DFunLike.congr_fun (hs.hasMFDerivAt.comp p hΨ.hasMFDerivAt).mfderiv v
    refine congrArg₂ (· + ·) h2 ?_
    rw [hθ]
    push_cast
    simp only [Function.comp_apply]
    ring
  intro v w hvw
  rw [h1, h1]
  exact h _ _ (by rw [hA, hA, hvw, hJ])

namespace QuantumModuli

variable {g n n' : ℕ} {d : ZMod n} {d' : ZMod n'} {Q : QuantumModuli g n d}
  {Q' : QuantumModuli g n' d'} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h} {X S : Over (Spec (CommRingCat.of ℂ))} {L : S.left.Modules} {k l : ℕ+}

/-- **The inverse image of an analytic line bundle**: the value of the inverse image of a section is
the value of the section at the image of the point of the circle bundle. -/
theorem exists_isAnalyticLine_pullback (m : X ⟶ S) (hL : L.IsInvertible)
    (Φ : analyticPoints X ≃ₜ SpecialUnitaryModuli g n d)
    (hΦ : letI := Q.charted; IsComplexStructure (𝓡 (moduliDim g n))
      (fun m : irreducibleModuli g n d => Φ.symm m.1) (Q.J h hh))
    {x : SpecialUnitaryModuli g n' d' → analyticPoints S}
    {v : ∀ {W : S.left.Opens}, Γ(L, W) → Q'.Total → ℂ}
    (hv : Q'.IsAnalyticLine h hh (fun p => x (Q'.proj p)) L l v)
    {f : centralHolonomyVariety g _ (specialUnitaryCentre n d) →
      centralHolonomyVariety g _ (specialUnitaryCentre n' d')}
    (hfs : ∀ γ, IsSmoothCurve γ → IsSmoothCurve fun t => f (γ t))
    {φ : SpecialUnitaryModuli g n d → SpecialUnitaryModuli g n' d'} (hφ : Continuous φ)
    (hf : ∀ ρ, φ (Quotient.mk'' ρ) = Quotient.mk'' (f ρ))
    (hm : ∀ ρ, FurtherTheory.AnalyticPoints.map m (Φ.symm ρ) = x (φ ρ))
    {ψ : irreducibleModuli g n d → irreducibleModuli g n' d'} (hψφ : ∀ ρ, (ψ ρ).1 = φ ρ.1)
    (hψ : letI := Q.charted; letI := Q'.charted
      ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n')) ∞ ψ)
    (hψΩ : letI := Q.charted; letI := Q'.charted
      ∀ ρ (v w : EuclideanSpace ℝ (Fin (moduliDim g n))),
        Q'.form (ψ ρ) (mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n')) ψ ρ v)
          (mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n')) ψ ρ w) = k * Q.form ρ v w)
    (hψJ : letI := Q.charted; letI := Q'.charted
      ∀ ρ (v : EuclideanSpace ℝ (Fin (moduliDim g n))),
        mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n')) ψ ρ (Q.complexStructure h hh ρ v) =
          Q'.complexStructure h hh (ψ ρ)
            (mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n')) ψ ρ v)) :
    ∃ w : ∀ {W : X.left.Opens}, Γ((Scheme.Modules.pullback m.left).obj L, W) → Q.Total → ℂ,
      Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) ((Scheme.Modules.pullback m.left).obj L)
        (k * l) w := by
  let _ := Q.charted
  let _ := Q'.charted
  obtain ⟨Ψ, Ψ', hΨ, hΨc, hΨφ, hΨ', hΨs, hΨθ⟩ :=
    exists_powerBundleMap Q Q' (k := k) hfs hφ hf hψφ hψ hψΩ
  have hxm (p : Q.Total) : FurtherTheory.AnalyticPoints.map m (Φ.symm (Q.proj p)) =
      x (Q'.proj (Ψ p)) := by rw [hm, hΨφ]
  have hU (p : Q.Total) : ∃ (U : S.left.Opens) (e : Γ(L, U)), x (Q'.proj (Ψ p)) ∈ pointsIn U ∧
      IsGenerator L e := by
    obtain ⟨U, hU, e, he⟩ := hL.exists_isGenerator (basePoint (x (Q'.proj (Ψ p))))
    exact ⟨U, e, mem_pointsIn_iff.2 hU, he⟩
  choose U e hxU he using hU
  have he' (p : Q.Total) := (he p).pullbackSection m.left hL.isQuasicoherent
  have hxV (p : Q.Total) : Φ.symm (Q.proj p) ∈ pointsIn (m.left ⁻¹ᵁ U p) :=
    map_mem_pointsIn.1 (hxm p ▸ hxU p)
  obtain ⟨w, hw, hwe⟩ := exists_values_of_isGenerator he' hxV fun p => v (e p) (Ψ p)
  -- the value of the inverse image of any section
  have hwv {W : S.left.Opens} (b : Γ(L, W)) {p : Q.Total}
      (hp : Φ.symm (Q.proj p) ∈ pointsIn (m.left ⁻¹ᵁ W)) :
      w (pullbackSectionHom m.left L le_rfl b) p = v b (Ψ p) := by
    obtain ⟨a, ha⟩ := (he p _ (inf_le_left : U p ⊓ W ≤ U p)).2 (L.res inf_le_right b)
    dsimp only at ha
    have hp' : x (Q'.proj (Ψ p)) ∈ pointsIn (U p ⊓ W) := by
      rw [pointsIn_inf]
      exact ⟨hxU p, hxm p ▸ map_mem_pointsIn.2 hp⟩
    have hpV : Φ.symm (Q.proj p) ∈ pointsIn (m.left ⁻¹ᵁ (U p ⊓ W)) :=
      map_mem_pointsIn.1 (hxm p ▸ hp')
    have h1 : m.left.appLE _ (m.left ⁻¹ᵁ (U p ⊓ W)) le_rfl a •
        ((Scheme.Modules.pullback m.left).obj L).res (m.left.preimage_mono inf_le_left)
          (pullbackSectionHom m.left L le_rfl (e p)) =
        ((Scheme.Modules.pullback m.left).obj L).res (m.left.preimage_mono inf_le_right)
          (pullbackSectionHom m.left L le_rfl b) := by
      rw [res_pullbackSection, res_pullbackSection, ← pullbackSection_res L le_rfl inf_le_left,
        ← pullbackSection_res L le_rfl inf_le_right, ← ha, pullbackSection_smul]
    rw [value_eq_mul hw _ _ h1 hpV, hwe, evalOrZero_appLE m _ _ hpV, hxm,
      value_eq_mul hv.smul inf_le_right inf_le_left ha hp']
  have hxc : Continuous fun p : Q.Total => Φ.symm (Q.proj p) :=
    Φ.symm.continuous.comp Q.isQuotientMap_proj.continuous
  refine ⟨w, isAnalyticLine_of_exists Φ hΦ hw fun p => ⟨_, _, he' p, hxV p, ?_, fun c => ?_, ?_,
    fun hp => ?_⟩⟩
  · rw [hwe]
    exact hv.ne_zero _ (he p) _ (hxU p)
  · have hcp : Q.proj (c • p) = Q.proj p := ((Q.proj_eq_iff p _).2 ⟨c, rfl⟩).symm
    have h1 := hv.rotate _ (he p) (c ^ (k : ℕ)) (Ψ p) (hxU p)
    rw [hwe, hwv (e p) (hcp ▸ hxV p), hΨc, ← h1, PNat.mul_coe, pow_mul, Circle.coe_pow]
  · have hV := ((isOpen_pointsIn (m.left ⁻¹ᵁ U p)).preimage hxc).mem_nhds (hxV p)
    refine (((hv.continuousOn _ (he p)).comp (s := {q | Φ.symm (Q.proj q) ∈
      pointsIn (m.left ⁻¹ᵁ U p)}) hΨ.continuousOn fun q hq => ?_).continuousAt hV).congr
        (eventually_of_mem hV fun q hq => (hwv (e p) hq).symm)
    exact (congrArg (· ∈ pointsIn (U p)) (hxm q)).mp (map_mem_pointsIn.2 hq)
  · let p' : Q.CircleBundle := ⟨p, hp⟩
    have hpr : Q'.projIrr ∘ Ψ' = ψ ∘ Q.projIrr := funext fun q => Subtype.ext
      ((congrArg Q'.proj (hΨ' q)).trans ((hΨφ _).trans (hψφ (Q.projIrr q)).symm))
    have hpU : x (Q'.proj (Ψ' p').1) ∈ pointsIn (U p) := by
      rw [hΨ']
      exact hxU p
    have hs := hv.contMDiffAt _ (he p) (Ψ' p') hpU
    have hsΨ : (fun q : Q.CircleBundle => w (pullbackSectionHom m.left L le_rfl (e p)) q.1) =ᶠ[𝓝 p']
        (fun q : Q'.CircleBundle => v (e p) q.1) ∘ Ψ' := by
      filter_upwards [((isOpen_pointsIn (m.left ⁻¹ᵁ U p)).preimage
        (hxc.comp continuous_subtype_val)).mem_nhds (hxV p : _ ∈ _)] with q hq
      exact (hwv (e p) hq).trans (congrArg (v (e p)) (hΨ' q).symm)
    refine ⟨(hs.comp p' hΨs.contMDiffAt).congr_of_eventuallyEq hsΨ,
      (FurtherTheory.Faithful.isHolomorphicSectionAt_congr hsΨ).2 ?_⟩
    refine isHolomorphicSectionAt_comp (hΨs.mdifferentiableAt (by simp)) (hΨθ p')
      (A := mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n')) ψ (Q.projIrr p')) (fun v => ?_)
      (J' := Q'.complexStructure h hh (Q'.projIrr (Ψ' p'))) ?_ (hs.mdifferentiableAt (by simp))
      (hv.isHolomorphicAt _ (he p) (Ψ' p') hpU)
    · have h1 := mfderiv_comp (g := Q'.projIrr) p' (Q'.contMDiff_proj.mdifferentiableAt (by simp))
        (hΨs.mdifferentiableAt (by simp))
      have h2 := mfderiv_comp (f := Q.projIrr) p' (hψ.mdifferentiableAt (by simp))
        (Q.contMDiff_proj.mdifferentiableAt (by simp))
      rw [hpr] at h1
      exact DFunLike.congr_fun (h1.symm.trans h2) v
    · intro v
      rw [show Q'.projIrr (Ψ' p') = ψ (Q.projIrr p') from congrFun hpr p']
      exact hψJ _ v

end QuantumModuli

end QuantumRep.SUn
