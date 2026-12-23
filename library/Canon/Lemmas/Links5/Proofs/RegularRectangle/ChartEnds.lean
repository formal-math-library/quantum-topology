/-
The ends of a solution in a chart family along a rectangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Corner.DeepZone
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.SettledRep
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartFrame
import Canon.Lemmas.Links5.Proofs.PuncturedStrip.Field
import Canon.Lemmas.Links5.Proofs.RegularRectangle.ChartRep
import Canon.Lemmas.Links5.Proofs.RegularRectangle.GoodSection
import Canon.Lemmas.Links5.Proofs.RegularRectangle.SettledEnds

/-!
# Ends of solutions in chart families

Late at each of its four ends a chart family along a rectangle depends only on the abscissa of the
end.  There let the structures be those of a path, read at an abscissa that tends to the first
coordinate.  In the holomorphic coordinate of the strip at this end the frame and the potential of a
solution that decays converge, and so do the structures read in the frame.

## Main results

* `Links5.scaled_chartPotential_of_static`: the potential of a solution in a holomorphic coordinate.
* `Links5.hasEnd_of_coordinate`: **the end of a solution in a holomorphic coordinate.**
-/

open Set Metric Filter ContinuousLinearMap HeegaardFloer
open FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open FarFloer.ContactIndependence (frameStructure)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5

section Potential

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}

/-- **The potential of a solution in a holomorphic coordinate,** where the family depends on an
abscissa alone: `k` is the derivative of the coordinate and `u ↦ Re (m u)` that of the abscissa. -/
theorem scaled_chartPotential_of_static {ρ : ℝ} {p p₁ : ℝ × ℝ} {m k : ℂ}
    {P : ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
    {v : (Fin d → ℂ) → (Fin d → ℂ)} {f : ℝ × ℝ → Fin d → ℂ} (hf : ‖f p‖ < ρ)
    (hinv : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, (GLUB.fibreDeriv Φ (p₁, w)).IsInvertible)
    (hval : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, Φ (p, w) = Φ (p₁, w) ∧
      GLUB.fibreDeriv Φ (p, w) = GLUB.fibreDeriv Φ (p₁, w))
    (hbase : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, ∀ u : ℝ × ℝ, GLUB.baseDeriv Φ (p, w) u =
      (m * Complex.equivRealProdCLM.symm u).re • v w)
    (hA : DifferentiableAt ℝ (fun w => GLUB.chartA Φ (fun _ => P) (p₁, w)) (f p))
    (hB : DifferentiableAt ℝ (fun w => (GLUB.fibreDeriv Φ (p₁, w)).inverse (v w)) (f p))
    (hsq : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, ∀ u, GLUB.chartA Φ (fun _ => P) (p₁, w)
      (GLUB.chartA Φ (fun _ => P) (p₁, w) u) = -u)
    (heq : fderivWithin ℝ f strip p (1, 0) +
      GLUB.chartA Φ (fun _ => P) (p, f p) (fderivWithin ℝ f strip p (0, 1)) +
        GLUB.chartB Φ (fun _ => P) (p, f p) = 0) :
    (Punctured.cornerFactor (GLUB.chartA Φ (fun _ => P) (p₁, f p)) k).comp
        (Transverse.chartPotential Φ (fun _ => P) f p) =
      (ContinuousLinearMap.apply ℝ (Fin d → ℂ)
          (-k.im • fderivWithin ℝ f strip p (1, 0) + k.re • fderivWithin ℝ f strip p (0, 1) -
            (k * m).im • (GLUB.fibreDeriv Φ (p₁, f p)).inverse (v (f p)))).comp
        (fderiv ℝ (fun w => GLUB.chartA Φ (fun _ => P) (p₁, w)) (f p)) +
      (Punctured.cornerFactor (GLUB.chartA Φ (fun _ => P) (p₁, f p)) (k * m)).comp
        (fderiv ℝ (fun w => (GLUB.fibreDeriv Φ (p₁, w)).inverse (v w)) (f p)) := by
  have hmem : ball (0 : Fin d → ℂ) ρ ∈ 𝓝 (f p) :=
    isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hf)
  have hw := mem_ball_zero_iff.2 hf
  rw [chartPotential_eq_of_static hf hinv hval hbase hA hB]
  -- the equation in terms of the static family
  have eA : GLUB.chartA Φ (fun _ => P) (p, f p) = GLUB.chartA Φ (fun _ => P) (p₁, f p) := by
    simp only [GLUB.chartA, (hval _ hw).2, (hval _ hw).1]
    rfl
  have eB : GLUB.chartB Φ (fun _ => P) (p, f p) =
      m.re • (GLUB.fibreDeriv Φ (p₁, f p)).inverse (v (f p)) - m.im •
        GLUB.chartA Φ (fun _ => P) (p₁, f p) ((GLUB.fibreDeriv Φ (p₁, f p)).inverse (v (f p))) := by
    have hi : ∀ u, GLUB.fibreDeriv Φ (p₁, f p) ((GLUB.fibreDeriv Φ (p₁, f p)).inverse u) = u :=
      fun u => (hinv _ hw).self_apply_inverse u
    simp only [GLUB.chartB, hbase _ hw, GLUB.chartA, (hval _ hw).2, ContinuousLinearMap.comp_apply,
      (hval _ hw).1, map_add, map_smul]
    simp [Complex.equivRealProdCLM_symm_apply, sub_eq_add_neg, hi]
    rfl
  rw [eA, eB] at heq
  set A := fun w => GLUB.chartA Φ (fun _ => P) (p₁, w) with hAdef
  set b := fun w => (GLUB.fibreDeriv Φ (p₁, w)).inverse (v w) with hb
  -- the leading coefficient anticommutes with its derivative
  have hanti : ∀ h u, fderiv ℝ A (f p) h (A (f p) u) = -A (f p) (fderiv ℝ A (f p) h u) := by
    intro h u
    have he : (fun w => A w (A w u)) =ᶠ[𝓝 (f p)] fun _ => -u := by
      filter_upwards [hmem] with w hw using hsq w hw u
    have hu := hA.hasFDerivAt.clm_apply
      (hA.hasFDerivAt.clm_apply (hasFDerivAt_const u (f p)))
    have := DFunLike.congr_fun (hu.fderiv.symm.trans
      (he.fderiv_eq.trans (fderiv_const_apply (-u)))) h
    simp at this
    exact eq_neg_of_add_eq_zero_right this
  set D := fderivWithin ℝ f strip p
  have hAt : A (f p) (D (0, 1) - m.im • b (f p)) = -D (1, 0) - m.re • b (f p) := by
    rw [map_sub, map_smul, sub_eq_sub_iff_add_eq_add, ← sub_eq_zero, ← heq]
    abel
  refine ContinuousLinearMap.ext fun h => ?_
  have h1 : Punctured.cornerFactor (A (f p)) k (fderiv ℝ A (f p) h (D (0, 1) - m.im • b (f p))) =
      fderiv ℝ A (f p) h
        (-k.im • D (1, 0) + k.re • D (0, 1) - (k * m).im • b (f p)) := by
    rw [Punctured.cornerFactor_apply, ← neg_eq_iff_eq_neg.2 (hanti h _), hAt, Complex.mul_im]
    simp only [map_sub, map_add, map_smul, map_neg]
    module
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.apply_apply, map_add,
    Punctured.cornerFactor_cornerFactor (hsq _ hw)]
  exact congrArg₂ (· + ·) h1 rfl

end Potential

/-! ### The abscissas of the four ends -/

/-- The derivative of the coordinate of the end at the vertex `k`. -/
def endDeriv (h : ℝ) (k : Fin 4) (p : ℝ × ℝ) : ℂ :=
  (![1, cornerDeriv 0 (Complex.equivRealProdCLM.symm p),
    cornerDeriv 0 (Complex.equivRealProdCLM.symm (p + (0, -h))), 1] : Fin 4 → ℂ) k

/-- The abscissa of an end extends to a smooth function near the strip. -/
theorem exists_endAbscissa (h : ℝ) (k : Fin 4) : ∃ κ : ℝ × ℝ → ℝ,
    ∀ p ∈ rectangleStrip h, DifferentiableAt ℝ κ p ∧ κ p = (rectangleEndCoord h k p).1 ∧
      ∀ u, fderiv ℝ κ p u = (endDeriv h k p * Complex.equivRealProdCLM.symm u).re := by
  obtain ⟨O, κ, hO, hOs, hκs, hκ⟩ := exists_extension_abscissa
  have hd : ∀ p ∈ triangleStrip, DifferentiableAt ℝ κ p := fun p hp =>
    (hκs.contDiffAt (hO.mem_nhds (hOs hp))).differentiableAt (by simp)
  have hfst : ∀ p ∈ rectangleStrip h, DifferentiableAt ℝ Prod.fst p ∧ p.1 = p.1 ∧
      ∀ u, fderiv ℝ Prod.fst p u = ((1 : ℂ) * Complex.equivRealProdCLM.symm u).re := fun p _ =>
    ⟨differentiableAt_fst, rfl, fun u => by
      simp [fderiv_fst, Complex.equivRealProdCLM_symm_apply]⟩
  have h0 := fun p (hp : p ∈ rectangleStrip h) => mem_triangleStrip_of_rectangleStrip hp
  fin_cases k
  · exact ⟨_, hfst⟩
  · exact ⟨κ, fun p hp => ⟨hd p (h0 p hp).1, hκ p (h0 p hp).1⟩⟩
  · refine ⟨fun p => κ (p + (0, -h)), fun p hp => ⟨?_, (hκ _ (h0 p hp).2).1, fun u => ?_⟩⟩
    · exact (differentiableAt_comp_add_right _).2 (hd _ (h0 p hp).2)
    · rw [fderiv_comp_add_right]
      exact (hκ _ (h0 p hp).2).2 u
  · exact ⟨_, hfst⟩

/-- Along an end the points far down with the coordinate `(s, t)` depend smoothly on `s`. -/
theorem contDiff_rectangleEndPoint (h : ℝ) (k : Fin 4) {t : ℝ} (ht : t < 0) :
    ContDiff ℝ ∞ fun s => rectangleEndPoint h k (s, t) := by
  have hc : ∀ c : ℝ, ContDiff ℝ ∞ fun s => holoMap (cornerInv c) (s, t) := fun c =>
    contDiff_iff_contDiffAt.2 fun s => ContDiffAt.comp (g := holoMap (cornerInv c))
      (f := fun a : ℝ => (a, t)) s (Punctured.contDiffAt_cornerInv (y := (s, t)) ht)
        (contDiffAt_id.prodMk contDiffAt_const)
  fin_cases k
  exacts [contDiff_id.prodMk contDiff_const, hc 0, hc h,
    contDiff_id.prodMk (contDiff_const (c := -t))]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X} {h : ℝ} {x y z v : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {f : ℝ × ℝ → Fin d → ℂ}

/-- In the coordinates `e` the structures, read in the frame of the section `f`, have a limit at the
end `σ`; on the edges it is a value on the zero section. -/
def StructuresConverge (h : ℝ) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (f : ℝ × ℝ → Fin d → ℂ) (e : ℝ × ℝ → ℝ × ℝ)
    (σ : ℤˣ) : Prop :=
  ∃ A, EndLimit (frameStructure (triangleRep Φ K f) K ∘ e) A σ ∧ ∀ s, s = 0 ∨ s = 1 →
    ∃ p ∈ rectangleStrip h, (p.1 = 0 ∨ p.1 = 1) ∧
      A s = GLUB.chartA Φ (fun _ => K (stripPoint p)) (p, 0)

variable (hc : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R)
  (hsmall : ∀ p ∈ rectangleStrip h, ‖f p‖ < ρ)
  (heq : ∀ p ∈ rectangleStrip h, fderivWithin ℝ f strip p (1, 0) +
    GLUB.chartA Φ (fun _ => K (stripPoint p)) (p, f p) (fderivWithin ℝ f strip p (0, 1)) +
      GLUB.chartB Φ (fun _ => K (stripPoint p)) (p, f p) = 0)
include hc hsmall heq

/-- **The end of a solution in a holomorphic coordinate.**  There the structures read in the frame
have a limit, which on the edges is that of the zero section. -/
theorem hasEnd_of_coordinate {σ : ℤˣ} {e : ℝ × ℝ → ℝ × ℝ} {k : Fin 4} {S : ℝ × ℝ → ℝ}
    {ν l : ℝ × ℝ → ℂ} (hS : EndLimit S id σ) (hν : EndLimit ν (fun _ => 1) σ)
    (hF : EndLimit (f ∘ e) (fun _ => 0) σ) (hK : SettlesAt K e σ) {T : ℝ}
    (he : ∀ q ∈ strip, T ≤ ((σ : ℤ) : ℝ) * q.2 → e q ∈ rectangleStrip h ∧
      (rectangleEndCoord h k (e q)).1 = S q ∧ (rectangleEndCoord h k (e q)).2 < -(R + 1) ∧
      (q.1 = 0 ∨ q.1 = 1 → S q = q.1 ∧ ((e q).1 = 0 ∨ (e q).1 = 1)) ∧
      l q * endDeriv h k (e q) = ν q ∧ fderivWithin ℝ (f ∘ e) strip q (0, 1) =
        -(l q).im • fderivWithin ℝ f strip (e q) (1, 0) +
          (l q).re • fderivWithin ℝ f strip (e q) (0, 1)) :
    StripRep.HasEnd ((triangleRep Φ K f).map ∘ e, (triangleRep Φ K f).frame ∘ e,
        (triangleRep Φ K f).coframe ∘ e, fun q =>
          (Punctured.cornerFactor (frameStructure (triangleRep Φ K f) K (e q)) (l q)).comp
            ((triangleRep Φ K f).potential (e q))) (![x, y, z, v] k) σ ∧
      StructuresConverge h Φ K f e σ := by
  obtain ⟨J, a, T₀, hJ, ha, hKJ⟩ := hK
  obtain ⟨R₀, hR₀, hpt, -⟩ := exists_rectangleEndPoint hc.height_pos one_pos
  obtain ⟨κ, hκ⟩ := exists_endAbscissa h k
  have hR := hc.time_nonneg
  have hh := hc.height_pos
  set t₀ := -(max (R + 1) R₀)
  have ht₀ : t₀ ≤ -(R + 1) := neg_le_neg (le_max_left _ _)
  have ht₁ : t₀ ≤ -R₀ := neg_le_neg (le_max_right _ _)
  set γ : ℝ → ℝ × ℝ := fun s => rectangleEndPoint h k (s, t₀)
  have hγ : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ rectangleStrip h ∧
      rectangleEndCoord h k (γ s) = (s, t₀) := fun s hs =>
    ⟨(hpt k s hs t₀ ht₁).1, (hpt k s hs t₀ ht₁).2.1⟩
  have hγd : ContDiff ℝ ∞ γ := contDiff_rectangleEndPoint h k (by linarith)
  have hγV : ∀ s ∈ Icc (0 : ℝ) 1, (γ s, (0 : Fin d → ℂ)) ∈ V := fun s hs => hc.zero_mem (hγ s hs).1
  have hγz : ∀ s ∈ Icc (0 : ℝ) 1, Φ (γ s, 0) = ![x, y, z, v] k := fun s hs =>
    hc.zero_end (hγ s hs).1 k (by rw [(hγ s hs).2]; show t₀ < -R; linarith)
  -- in the end the chart is the one along the curve
  have hstat : ∀ p ∈ rectangleStrip h, (rectangleEndCoord h k p).2 < -(R + 1) →
      ∀ w ∈ ball (0 : Fin d → ℂ) ρ, Φ (p, w) = Φ (γ (rectangleEndCoord h k p).1, w) ∧
        GLUB.fibreDeriv Φ (p, w) = GLUB.fibreDeriv Φ (γ (rectangleEndCoord h k p).1, w) :=
    fun p hp hlt w hw => by
    obtain ⟨hm, hcm⟩ := hγ _ (rectangleEndCoord_fst_mem hp k)
    have := hc.endEquiv_static (R' := R + 1) (by linarith) hp hm
      (rectangleEndEquiv_iff.2 ⟨k, hlt.le, by rw [hcm]; exact ht₀, by rw [hcm]⟩) hw
    exact ⟨this.1, this.2.1⟩
  have hlead : ∀ q ∈ strip, max T T₀ ≤ ((σ : ℤ) : ℝ) * q.2 → ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
      GLUB.chartA Φ (fun _ => K (stripPoint (e q))) (e q, w) =
        GLUB.chartA Φ (fun _ => J (a q)) (γ (S q), w) := fun q hq hqT w hw => by
    obtain ⟨hm, hSq, hdeep, -⟩ := he q hq ((le_max_left _ _).trans hqT)
    obtain ⟨h1, h2⟩ := hSq ▸ hstat _ hm hdeep w hw
    rw [(hKJ q hq ((le_max_right _ _).trans hqT)).2.2]
    simp only [GLUB.chartA, h1, h2]
    rfl
  set F := f ∘ e with hFd
  set b : ℝ × ℝ → Fin d → ℂ := fun q => (GLUB.fibreDeriv Φ (γ (S q), F q)).inverse
    (GLUB.baseDeriv Φ (γ (S q), F q) (deriv γ (S q))) with hb
  have hbl : EndLimit b (fun _ => 0) σ :=
    endLimit_curveBase hc.isOpen_source hc.contMDiffOn hc.isInvertible hγd hγV hγz hS hF
  have hv₀ : EndLimit (fun q => fderivWithin ℝ F strip q (0, 1) - (ν q).im • b q) (fun _ => 0) σ :=
    (((hF.fderivWithin_apply (0, 1)).congr_limit (m := fun _ => 0) fun s _ => by simp).sub
      ((hν.comp_contDiff Complex.imCLM.contDiff).smul hbl)).congr_limit fun s _ => by simp
  -- late in the end
  have hlate : ∀ q ∈ strip, max T T₀ ≤ ((σ : ℤ) : ℝ) * q.2 →
      Φ (e q, f (e q)) = Φ (γ (S q), F q) ∧
      GLUB.fibreDeriv Φ (e q, f (e q)) = GLUB.fibreDeriv Φ (γ (S q), F q) ∧
      frameStructure (triangleRep Φ K f) K (e q) =
        GLUB.chartA Φ (fun _ => J (a q)) (γ (S q), F q) ∧
      (Punctured.cornerFactor (frameStructure (triangleRep Φ K f) K (e q)) (l q)).comp
        ((triangleRep Φ K f).potential (e q)) =
        (ContinuousLinearMap.apply ℝ (Fin d → ℂ)
            (fderivWithin ℝ F strip q (0, 1) - (ν q).im • b q)).comp
          (fderiv ℝ (fun w => GLUB.chartA Φ (fun _ => J (a q)) (γ (S q), w)) (F q)) +
        (Punctured.cornerFactor (GLUB.chartA Φ (fun _ => J (a q)) (γ (S q), F q)) (ν q)).comp
          (fderiv ℝ (fun w => (GLUB.fibreDeriv Φ (γ (S q), w)).inverse
            (GLUB.baseDeriv Φ (γ (S q), w) (deriv γ (S q)))) (F q)) := by
    intro q hq hqT
    obtain ⟨hm, hSq, hdeep, -, hν', hD⟩ := he q hq ((le_max_left _ _).trans hqT)
    obtain ⟨haq, -, hKq⟩ := hKJ q hq ((le_max_right _ _).trans hqT)
    have hSm : S q ∈ Icc (0 : ℝ) 1 := hSq ▸ rectangleEndCoord_fst_mem hm k
    have hγm := (hγ _ hSm).1
    have hw : f (e q) ∈ ball (0 : Fin d → ℂ) ρ := mem_ball_zero_iff.2 (hsmall _ hm)
    have hmem : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, (γ (S q), w) ∈ V := fun w hw =>
      hc.subset_source ⟨hγm, hw⟩
    have hval : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, Φ (e q, w) = Φ (γ (S q), w) ∧
        GLUB.fibreDeriv Φ (e q, w) = GLUB.fibreDeriv Φ (γ (S q), w) := fun w hw =>
      hSq ▸ hstat _ hm hdeep w hw
    have hJs : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) fun _ : ℝ => J (a q) :=
      ⟨fun _ _ z w => hJ.1 _ haq z w, hJ.2.comp ((contMDiff_const (c := a q)).prodMk
        contMDiff_snd).contMDiffOn fun c _ => ⟨haq, mem_univ _⟩⟩
    have hA : DifferentiableAt ℝ (fun w => GLUB.chartA Φ (fun _ => J (a q)) (γ (S q), w))
        (f (e q)) :=
      (((GLUB.contDiffOn_chartA_and_chartB hc.isOpen_source hc.contMDiffOn hc.isInvertible
        hJs).1.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          fun w (hw : w ∈ ball (0 : Fin d → ℂ) ρ) => ⟨hmem w hw, hγm.1.1⟩).contDiffAt
            (isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
    have hbase : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, ∀ u : ℝ × ℝ, GLUB.baseDeriv Φ (e q, w) u =
        (endDeriv h k (e q) * Complex.equivRealProdCLM.symm u).re •
          GLUB.baseDeriv Φ (γ (S q), w) (deriv γ (S q)) := fun w hw u => by
      have hev : (fun p => Φ (p, w)) =ᶠ[𝓝[rectangleStrip h] (e q)]
          fun p => Φ (γ (κ p), w) := by
        filter_upwards [self_mem_nhdsWithin,
          ((contDiffOn_rectangleEndCoord k).continuousOn.snd _ hm).eventually_lt
            continuousWithinAt_const hdeep] with p hp hlt
        rw [(hκ p hp).2.1]
        exact (hstat p hp hlt w hw).1
      have hκe : κ (e q) = S q := (hκ _ hm).2.1.trans hSq
      have hd := fun p (hp : p ∈ rectangleStrip h) =>
        mdifferentiableAt_of_contMDiffOn hc.isOpen_source hc.contMDiffOn
          (hc.subset_source (mk_mem_prod hp hw))
      rw [baseDeriv_eq_of_eventuallyEq (Published5.uniqueDiffOn_rectangleStrip _ hm) hm
        (hκ _ hm).1 (γ := γ)
        (hγd.differentiable (by simp) _) (hd _ hm) (by rw [hκe]; exact hd _ hγm) hev u,
        (hκ _ hm).2.2 u, hκe]
    have hfs : frameStructure (triangleRep Φ K f) K (e q) =
        GLUB.chartA Φ (fun _ => J (a q)) (γ (S q), F q) := by
      rw [frameStructure_triangleRep, triangleLead, trianglePoint,
        ← Orientation.stripPoint_eq_stripMap]
      exact hlead q hq hqT _ hw
    refine ⟨(hval _ hw).1, (hval _ hw).2, hfs, ?_⟩
    rw [hfs, potential_triangleRep, hKq]
    have h0 := heq _ hm
    rw [hKq] at h0
    refine (scaled_chartPotential_of_static (P := J (a q)) (m := endDeriv h k (e q))
      (v := fun w => GLUB.baseDeriv Φ (γ (S q), w) (deriv γ (S q))) (hsmall _ hm)
      (fun w hw => hc.isInvertible _ (hmem w hw)) hval hbase hA
      (differentiableAt_fibreBase hc.isOpen_source hc.contMDiffOn hc.isInvertible (hmem _ hw) _)
      (fun w hw => GLUB.chartA_chartA (fun t ht => hJs.1 t ht) hγm.1.1
        (hc.isInvertible _ (hmem _ hw))) h0).trans ?_
    rw [hν', hD]
    rfl
  constructor
  · refine FloerTheory.RectangleSigns.hasEnd_of_abscissa (F := F) hc.isOpen_source hc.contMDiffOn
      hc.isInvertible hγd hγV hγz hS hF hJ ha hv₀ (η := fun _ => 1) (EndLimit.const 1 σ) hν
      (T := max T T₀) (fun q hq hqT => (hKJ q hq ((le_max_right _ _).trans hqT)).1)
      fun q hq hqT => ?_
    obtain ⟨h1, h2, -, h4⟩ := hlate q hq hqT
    refine ⟨(map_triangleRep (K := K) _).trans h1, (frame_triangleRep (K := K) _).trans h2,
      h4.trans ?_⟩
    refine congrArg (· + _) (ContinuousLinearMap.ext fun w => ?_)
    simp [Punctured.cornerFactor_apply]
  · refine ⟨_, (FloerTheory.RectangleSigns.endLimit_comp_within ha
      (fun q hq hqT => (hKJ q hq hqT).1) (hS.prodMk hF)
      (Φ := fun b : ℝ × (ℝ × (Fin d → ℂ)) => GLUB.chartA Φ (fun _ => J b.1) (γ b.2.1, b.2.2))
      (hc.isOpen_source.preimage ((hγd.continuous.comp continuous_fst).prodMk continuous_snd))
      (contDiffOn_chartA_curve hc.isOpen_source hc.contMDiffOn hc.isInvertible hγd
        (fun _ h => h) hJ) hγV).congr fun q hq hqT => (hlate q hq hqT).2.2.1, fun s hs => ?_⟩
    set q : ℝ × ℝ := (s, ((σ : ℤ) : ℝ) * max T T₀)
    have hq : q ∈ strip := ⟨by rcases hs with rfl | rfl <;> simp [q], mem_univ _⟩
    have hqT : max T T₀ ≤ ((σ : ℤ) : ℝ) * q.2 := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [q]
    obtain ⟨hm, -, -, hedge, -⟩ := he q hq ((le_max_left _ _).trans hqT)
    refine ⟨e q, hm, (hedge hs).2, ((hlead q hq hqT 0 (mem_ball_self hc.radius_pos)).trans ?_).symm⟩
    rw [(hedge hs).1, (hKJ q hq ((le_max_right _ _).trans hqT)).2.1 hs]
    rfl

/-- **The two ends of the strip.** -/
theorem hasEnd_strip {k : Fin 4} {σ : ℤˣ} (hk : (k = 0 ∧ σ = -1) ∨ (k = 3 ∧ σ = 1))
    (hF : EndLimit f (fun _ => 0) σ) (hK : SettlesAt K id σ) :
    (triangleRep Φ K f).HasEnd (![x, y, z, v] k) σ ∧ StructuresConverge h Φ K f id σ := by
  have hR := hc.time_nonneg
  have hh := hc.height_pos
  have h := hasEnd_of_coordinate hc hsmall heq (k := k) (e := id) (S := Prod.fst)
    (ν := fun _ => 1) (l := fun _ => 1) (T := R + h + 2) (EndLimit.of_fst contDiffOn_id σ)
    (EndLimit.const 1 σ) hF hK fun q hq hqT => by
      have hm : q ∈ rectangleStrip h := ⟨hq, fun e => by
        have : q.2 = 0 ∨ q.2 = h := e.imp (congrArg Prod.snd) (congrArg Prod.snd)
        rcases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases this with e | e <;> rw [e] at hqT <;>
          simp at hqT <;> linarith⟩
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hqT <;>
        refine ⟨hm, rfl, ?_, fun h => ⟨rfl, h⟩, by simp [endDeriv], by simp⟩ <;>
        simp [rectangleEndCoord] <;> linarith
  have hp : (fun q => (Punctured.cornerFactor (frameStructure (triangleRep Φ K f) K (id q)) 1).comp
      ((triangleRep Φ K f).potential (id q))) = (triangleRep Φ K f).potential :=
    funext fun q => ContinuousLinearMap.ext fun w => by simp [Punctured.cornerFactor_apply]
  rw [hp] at h
  exact h

/-- **The two ends on the edge.** -/
theorem hasEnd_vertex {k : Fin 4} {c : ℝ} (hk : (k = 1 ∧ c = 0) ∨ (k = 2 ∧ c = h))
    (hf : ContDiffOn ℝ ∞ f (rectangleStrip h))
    (hF : EndLimit (f ∘ Published5.vertexPoint c) (fun _ => 0) (-1))
    (hK : SettlesAt K (Published5.vertexPoint c) (-1)) :
    (Published5.vertexRep (triangleRep Φ K f) K c).HasEnd (![x, y, z, v] k) (-1) ∧
      StructuresConverge h Φ K f (Published5.vertexPoint c) (-1) := by
  have hR := hc.time_nonneg
  obtain ⟨N, hN⟩ := exists_vertexPoint_mem hc.height_pos
    (show c ∈ ({0, h} : Set ℝ) by rcases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp)
  obtain ⟨T₁, -, hT₁⟩ := exists_norm_mul_inv_halfPlanePoint_le 1
  have hcd : ∀ q, rectangleEndCoord h k (Published5.vertexPoint c q) =
        cornerCoord (FarFloer.ContactIndependence.cornerPoint q) ∧
      endDeriv h k (Published5.vertexPoint c q) = cornerDeriv 0
        (Complex.equivRealProdCLM.symm (FarFloer.ContactIndependence.cornerPoint q)) := fun q => by
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [rectangleEndCoord, endDeriv, Published5.vertexPoint, cornerCoordAt, add_assoc,
        ← Prod.zero_eq_mk]
  have h := hasEnd_of_coordinate hc hsmall heq (k := k) (e := Published5.vertexPoint c)
    (S := fun q => (movedCoordinate 1 q).1)
    (ν := fun q => (1 + (FarFloer.ContactIndependence.halfPlanePoint q)⁻¹)⁻¹)
    (l := FarFloer.ContactIndependence.cornerDerivative) (T := max T₁ (max (N + 1) (R + 3)))
    (endLimit_fst_movedCoordinate 1)
    FloerTheory.RectangleSigns.endLimit_one_add_inv_halfPlanePoint.2 hF hK fun q hq hqT => by
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        max_le_iff] at hqT
      obtain ⟨hq0, hm⟩ := hN q ⟨hq, show N < _ by simp; linarith⟩
      refine ⟨hm, ?_, ?_, fun hs => ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [(hcd q).1, (cornerCoord_cornerPoint hq hq0).1, movedCoordinate, Prod.fst_add]
        refine congrArg (q.1 + ·) ((congrArg (· / Real.pi) (Complex.log_im _)).trans ?_)
        rw [← fst_equivRealProd_log]
        simp
      · rw [(hcd q).1]
        linarith [(cornerCoord_cornerPoint_le hq (by linarith)).2]
      · exact fst_movedCoordinate_edge hs (hT₁ q (by linarith))
      · refine Or.inl ?_
        obtain ⟨h0, h1⟩ := cornerPoint_edge hq0
        rw [Published5.vertexPoint, Prod.fst_add, add_zero]
        rcases hs with hs | hs <;> rw [show q = (_, q.2) from Prod.ext hs rfl]
        exacts [h0.1, h1.1]
      · rw [(hcd q).2]
        exact (cornerCoord_cornerPoint hq hq0).2
      · have hD : DifferentiableWithinAt ℝ f strip (puncturePoint c q) :=
          vertexPoint_eq_puncturePoint c ▸
            (contDiffWithinAt_strip_of_rectangle hf hm).differentiableWithinAt (by simp)
        have := fderivWithin_comp_cornerPoint hq hq0 (f := f ∘ Punctured.moveTime (-c))
          (DifferentiableWithinAt.comp _ hD
            ((contDiff_moveTime (-c) (n := 1)).differentiable_one _).differentiableWithinAt
              fun z hz => moveTime_mem_strip.2 hz) (0, 1)
        rw [fderivWithin_comp_moveTime] at this
        rw [vertexPoint_eq_puncturePoint]
        exact this.trans (by simp [puncturePoint])
  simp only [← scaleBy_conj] at h
  exact h

end Links5

end
