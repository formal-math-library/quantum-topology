/-
Signs along the trajectories of the boundary between two neighbouring eigenvectors.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.LineForms
import Canon.Lemmas.MonopoleFloer.Reducible.LineKernel
import Canon.Lemmas.MonopoleFloer.Reducible.LineTerms
import Canon.Lemmas.MonopoleFloer.Signs.LineSignExists
import Canon.Lemmas.MonopoleFloer.Signs.TurnedLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Comparable
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ConditionSigns

/-!
# Stable signs between two neighbouring eigenvectors

Over a connection, the trajectories of the blow-up between the eigenvectors of two neighbouring
eigenvalues of the Dirac operator are a plane without its origin, and the solutions of the
linearised equations are the tangent vectors of this plane.  So the operators over the cylinder
together with the coordinates of these vectors are invertible, and their sign is the same for all
the trajectories: the late limit turns by constants, for which the signs do not jump.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_hasLineSign_eq`: **stable signs**.
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction ComplexConjugate
open Set Manifold MeasureTheory Filter MonopoleFloer
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  {a b : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation}
  {A : D.Slice → Fin 3 → ℝ} {φ ψ : D.Slice → ℍ[ℝ]}
  (hac : a.IsRepresentedBy D.isLocalFrameOn D.field D.perturbation ⟨A, 0, φ⟩)
  (hbc : b.IsRepresentedBy D.isLocalFrameOn D.field D.perturbation ⟨A, 0, ψ⟩)
  (h0 : 0 < rate D.isLocalFrameOn D.field D.perturbation ⟨A, 0, φ⟩)
  (hlt : rate D.isLocalFrameOn D.field D.perturbation ⟨A, 0, ψ⟩ <
    rate D.isLocalFrameOn D.field D.perturbation ⟨A, 0, φ⟩)
  (hgap : ∀ c, IsCriticalPoint D.isLocalFrameOn D.field D.perturbation c → c.radius = 0 →
    c.form = A → rate D.isLocalFrameOn D.field D.perturbation c ≤
        rate D.isLocalFrameOn D.field D.perturbation ⟨A, 0, ψ⟩ ∨
      rate D.isLocalFrameOn D.field D.perturbation ⟨A, 0, φ⟩ ≤
        rate D.isLocalFrameOn D.field D.perturbation c) {δ : ℝ}
  (hδ : rate D.isLocalFrameOn D.field D.perturbation ⟨A, 0, φ⟩ -
    rate D.isLocalFrameOn D.field D.perturbation ⟨A, 0, ψ⟩ = δ)
  {ρ : D.PointLabel → D.PointLabel →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  (hρ : D.IsPointLine ρ)

include hD hac hbc h0 hlt hgap hδ hρ

/-- **Stable signs** along the trajectories between neighbouring eigenvectors. -/
theorem exists_forall_hasLineSign_eq : ∃ ε : ℤ, ε * ε = 1 ∧ ∀ {z : ℂ}, z ≠ 0 →
    ∀ {x y : D.Point}, x.1 = ⟨A, 0, φ⟩ → y.1 = BlownUp.gauge (e := D.frame) D.isLocalFrameOn D.field
        (fun _ => ‖z‖⁻¹ • z) ⟨A, 0, ψ⟩ →
    ∀ {β : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)} (hn : β.n = 2), β.m = 0 →
    ∀ {s : ℤ}, D.HasLineSign (ρ (.inl y) (.inl x))
      (linePath D.isLocalFrameOn D.field A φ ψ δ z) β s →
    ∀ {w : Fin 2 → decayingPaths D.Slice} {v : Fin 2 → ℂ} {f : Fin 2 → D.Slice → ℝ},
      (∀ j, pathOperator D.isLocalFrameOn D.field D.perturbation
        (linePath D.isLocalFrameOn D.field A φ ψ δ z) (fun _ => 0) (w j) = 0) →
      (∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f j)) →
      (∀ j, toTangent D.frame (linePath D.isLocalFrameOn D.field A φ ψ δ z 0) ((w j).1 0).2 =
        lineVariation D.isLocalFrameOn D.field φ ψ δ z (v j) 0 +
          gaugeDirection (e := D.frame) D.isLocalFrameOn D.field
            (linePath D.isLocalFrameOn D.field A φ ψ δ z 0) (f j)) →
      0 < (conj (v 0) * v 1).im →
      s = SignType.sign (Matrix.of fun i j : Fin 2 => β.Q (w j) (Fin.cast hn.symm i)).det * ε := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq := D.isTame
  have hc := hac.1
  have hc' := hbc.1
  have hδ0 : 0 < δ := hδ ▸ sub_pos.2 hlt
  set x₀ : D.Point := ⟨_, hc⟩
  set y₀ : D.Point := ⟨_, hc'⟩
  set g : ℝ → D.turns := fun θ => ⟨fun _ => Circle.exp θ, contMDiff_const⟩
  obtain ⟨b', hb', hb⟩ := exists_continuous_isPointTerm hc hc' hlt δ
  obtain ⟨ℓ, hℓ, hℓ'⟩ := exists_continuous_forms hc hc' hlt δ
  obtain ⟨K, hK⟩ := hρ.exists_orientsMoving hD x₀ y₀ (g := g) fun _ _ => rfl
  have hγ (ζ : ℂ) : IsTrajectory D.isLocalFrameOn D.field D.perturbation a b
      (linePath D.isLocalFrameOn D.field A φ ψ δ (Complex.exp ζ)) :=
    hδ ▸ isTrajectory_linePath hu hu0 hq hc hc' hlt hac hbc (Complex.exp_ne_zero ζ)
  have h₀ (ζ : ℂ) : TendsToPoint D.frame atBot
      (linePath D.isLocalFrameOn D.field A φ ψ δ (Complex.exp ζ)) x₀.1 :=
    tendsToPoint_linePath_atBot hu hu0 hc.1.1.2 hc'.1.1.2 hδ0
  have hph (ζ : ℂ) : ‖Complex.exp ζ‖⁻¹ • Complex.exp ζ = Circle.exp ζ.im := by
    rw [Circle.coe_exp, Complex.norm_exp, Complex.real_smul, ← Real.exp_neg, Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp
  have h₁ (ζ : ℂ) : TendsToPoint D.frame atTop
      (linePath D.isLocalFrameOn D.field A φ ψ δ (Complex.exp ζ)) (g ζ.im • y₀).1 := by
    have h2 := tendsToPoint_linePath_atTop (he := D.isLocalFrameOn) (a := A) hu hu0 hc.1.1.2
      hc'.1.1.2 hδ0 (Complex.exp_ne_zero ζ)
    simp only [hph] at h2
    exact h2
  let L (ζ : ℂ) : D.pairs.cylinder.jets →L[ℝ] Lp SlicePair 2 D.metric.cylinder.volume :=
    D.pairs.evolution slicePairSymbol (b' ζ)
  have hL : Continuous L :=
    continuous_const.add ((D.pairs.sliceTerm.continuous.comp hb').clm_comp continuous_const)
  let S (ζ : ℂ) := withForms (L ζ) (ℓ (Complex.exp ζ))
  have hS : Continuous S := continuous_withForms hL (hℓ.comp Complex.continuous_exp)
  have hr (ζ : ℂ) := realises_decayingSpaces hD (hγ ζ) (h₀ ζ) (h₁ ζ) (hb ζ)
  -- no member of the kernel satisfies the conditions
  have hker (ζ : ℂ) (J) (hJ : L ζ J = 0) (hJ' : ℓ (Complex.exp ζ) J = 0) : J = 0 := by
    obtain ⟨w, hw, hw0⟩ := (hr ζ).exists_good J 0 (hJ.trans (map_zero _).symm)
    obtain ⟨v, f, hf, hv, h2⟩ := exists_toTangent_eq_lineVariation hu hu0 hq hD hac hbc h0 hlt hgap
      hδ (Complex.exp_ne_zero ζ) w.2.1 hw0
    have h5 := (hℓ' (Complex.exp ζ) J w hw v f hf h2).symm.trans hJ'
    have h6 : v = 0 := Complex.ext (congrFun h5 0) (congrFun h5 1)
    have h7 : w = 0 := Subtype.ext (hv h6)
    exact D.decayingSpaces.incl_injective (hw.trans (by rw [h7, map_zero, map_zero]))
  have hi {ζ₀ : ℂ} {R : D.pairs.cylinder.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp SlicePair 2 D.metric.cylinder.volume × (Fin 2 → ℝ)} (hR : R.IsInvertible)
      (hR' : corner R = L ζ₀) (ζ : ℂ) : (S ζ).IsInvertible :=
    isInvertible_withForms hL (fun ζ => isFredholm_evolution hD (hγ ζ) (h₀ ζ) (h₁ ζ) (hb ζ)) hR hR'
      hker ζ
  -- the sign of the operators with conditions
  have hK' := (hK.comap Complex.continuous_im).carried (a := D.pairJets) (b := D.pairLp)
  have hmem (ζ : ℂ) : L ζ ∈ carriedClass D.pairJets D.pairLp (D.lines (-1) (by norm_num)
      (D.pointTerm (g ζ.im • y₀).1) (D.pointTerm x₀.1)) := by
    have h1 : (D.pairLp.symm : _ →L[ℝ] _) ∘L L ζ ∘L (D.pairJets : _ →L[ℝ] _) = D.line (b' ζ) :=
      ContinuousLinearMap.ext fun J =>
        (D.pairLp.symm_apply_eq).2 (evolution_pairJets (b' ζ) J)
    exact (congrArg (· ∈ _) h1).mpr
      (line_mem_lines_of_forall_isPointTerm (hγ ζ) (h₀ ζ) (h₁ ζ) (hb ζ))
  let σ (ζ : ℂ) := (ρ (.inl (g ζ.im • y₀)) (.inl x₀)).carried D.pairJets D.pairLp
  by_cases hall : ∀ ζ, (S ζ).IsInvertible
  · refine ⟨σ 0 (S 0), (hK'.orients 0).mul_self (hmem 0) (hall 0),
      fun {z} hz {x y} hx hy {β} hn hm {s} hs {w v f} hw hf hwf hv => ?_⟩
    obtain ⟨ζ, rfl⟩ : ∃ ζ, Complex.exp ζ = z := ⟨_, Complex.exp_log hz⟩
    obtain rfl : x = x₀ := Subtype.ext hx
    obtain rfl : y = g ζ.im • y₀ := Subtype.ext (hy.trans (by simp only [hph]; rfl))
    obtain ⟨b₁, hb₁, hs⟩ := hs
    obtain rfl : b₁ = b' ζ := BoundedContinuousFunction.ext fun t => (hb₁ t).eq (hb ζ t)
    choose J hJ hJ' using fun j => (hr ζ).exists_weak (w j) 0 (hw j)
    rw [hs.eq_sign_det_mul (hK'.orients ζ) (hK'.isOperatorClass ζ) (hmem ζ) hm hn (hall ζ) hJ
      (fun j => (hJ' j).trans (map_zero _)) ?_, hK'.eq_of_continuous hS hmem hall ζ 0]
    simp only [fun j => hℓ' (Complex.exp ζ) (J j) (w j) (hJ j) _ (f j) (hf j) (hwf j)]
    refine hv.trans_eq ?_
    simp [Matrix.det_fin_two]
    ring
  · refine ⟨1, one_mul 1, fun {z} hz {x y} hx hy {β} hn hm {s} hs => (hall ?_).elim⟩
    obtain ⟨ζ, rfl⟩ : ∃ ζ, Complex.exp ζ = z := ⟨_, Complex.exp_log hz⟩
    obtain ⟨b₁, hb₁, R, hR, -⟩ := hs
    obtain rfl : b₁ = b' ζ := BoundedContinuousFunction.ext fun t => (hb₁ t).eq (hb ζ t)
    obtain ⟨m, n, ψ, Q, M⟩ := β
    obtain rfl : m = 0 := hm
    obtain rfl : n = 2 := hn
    exact hi hR.isInvertible hR.toHasVectors.corner_eq

end FurtherProofs.MonopoleKnot.SliceDatum
