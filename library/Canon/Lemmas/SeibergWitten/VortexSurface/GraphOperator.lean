/-
The linearised equation of a surface near a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphSmooth
import Canon.Lemmas.EmbeddedContact.Nearby.NormalCoordinates
import Canon.Lemmas.SeibergWitten.VortexSurface.Ambient
import Canon.Lemmas.SeibergWitten.VortexSurface.FamilyOperator
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphSection

/-!
# The linearised equation of a surface near a curve

A surface near a holomorphic curve `C` is a function `f` in the discs normal to `C`. We compare two
linear equations on a complex surface where a section `σ` of the spinor line bundle is zero: that of
the section, and the derivative at `f` of the equation for functions on `C`.

## Main results

* `SeibergWitten.VortexSurface.discDeriv_eq_mfderiv`: the derivative of a section along the discs.
* `SeibergWitten.VortexSurface.inner_curveOperator_eq_discDeriv`: the comparison.
-/

open Complex EmbeddedContact EmbeddedContact.Ends FarFloer.Taubes Filter Manifold Metric
open MonopoleFloer Set SeibergWitten.LargeField
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

universe u

namespace SeibergWitten.VortexSurface

private theorem hasDerivAt_add_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a b : V) :
    HasDerivAt (fun s : ℝ => a + s • b) b 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a

/-- The planes of a family, and the term of their equation, to first order. -/
private theorem exists_hasDerivAt_plane {N : ℝ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {N' : ℂ × ℂ →L[ℝ] ℂ × ℂ}
    {P : ℝ → ℂ × ℂ} {P' : ℂ × ℂ} {t : ℂ} (hN : HasDerivAt N N' 0) (hP : HasDerivAt P P' 0)
    (ht : HasDerivAt (fun s => planeTerm (N s) (P s)) t 0) {a : ℂ}
    (ha : (N 0 (1, (P 0).1)).1 = a) : ∃ c : ℂ,
    HasDerivAt (fun s => N s (1, (P s).1) - a.re • ((1 : ℂ), (P s).1) - a.im • (I, (P s).2))
      (c.re • ((1 : ℂ), (P 0).1) + c.im • (I, (P 0).2) + (0, I * (P'.1 + I * P'.2 - t))) 0 := by
  have hP1 : HasDerivAt (fun s => (P s).1) P'.1 0 := hP.fst
  have hP2 : HasDerivAt (fun s => (P s).2) P'.2 0 := hP.snd
  have h1 : HasDerivAt (fun s => ((1 : ℂ), (P s).1)) (0, P'.1) 0 :=
    (hasDerivAt_const _ _).prodMk hP1
  have h2 : HasDerivAt (fun s => (I, (P s).2)) (0, P'.2) 0 := (hasDerivAt_const _ _).prodMk hP2
  have h3 := hN.clm_apply h1
  set x := N' (1, (P 0).1) + N 0 (0, P'.1)
  have h4 (L : ℂ →L[ℝ] ℝ) : HasDerivAt (fun s => (L (N s (1, (P s).1)).1 : ℂ)) (L x.1) 0 :=
    (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3.fst).ofReal_comp
  have h5 : HasDerivAt (fun s => (N s (1, (P s).1)).2) x.2 0 := h3.snd
  have h6 := ht.unique ((hP1.add (hP2.const_mul I)).add (((h5.sub
    ((h4 reCLM).mul hP1)).sub ((h4 imCLM).mul hP2)).const_mul I))
  refine ⟨x.1, ((h3.sub (h1.const_smul a.re)).sub (h2.const_smul a.im)).congr_deriv ?_⟩
  rw [h6]
  refine Prod.ext ?_ ?_
  · simp
  · simp [ha]
    linear_combination
      (x.2 - x.1.re * (P 0).1 - a.re * P'.1 - x.1.im * (P 0).2 - a.im * P'.2) * I_mul_I

/-- The same for vectors that depend on the parameter. -/
private theorem exists_hasDerivAt_frame {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q : ℝ → ℂ × ℂ →L[ℝ] V} (hQ : DifferentiableAt ℝ Q 0) {N : ℝ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hN : DifferentiableAt ℝ N 0) {P : ℝ → ℂ × ℂ} {P' : ℂ × ℂ} {t : ℂ} (hP : HasDerivAt P P' 0)
    (ht : HasDerivAt (fun s => planeTerm (N s) (P s)) t 0) {a : ℂ}
    (ha : N 0 (1, (P 0).1) = a.re • ((1 : ℂ), (P 0).1) + a.im • (I, (P 0).2)) : ∃ c : ℂ,
    HasDerivAt (fun s => Q s (N s (1, (P s).1)) - a.re • Q s (1, (P s).1) - a.im • Q s (I, (P s).2))
      (Q 0 (c.re • ((1 : ℂ), (P 0).1) + c.im • (I, (P 0).2) +
        (0, I * (P'.1 + I * P'.2 - t)))) 0 := by
  obtain ⟨c, hc⟩ := exists_hasDerivAt_plane hN.hasDerivAt hP ht (a := a) (by simp [ha])
  refine ⟨c, ((hQ.hasDerivAt.clm_apply hc).congr_of_eventuallyEq
    (.of_forall fun s => ?_)).congr_deriv ?_⟩
  · simp only [map_sub, map_smul]
  · rw [ha, add_sub_cancel_left, sub_self, map_zero, zero_add]

variable {Y : Type u}

/-- A coordinate whose derivative at the point is given by the vector field. -/
private theorem exists_coordinate {C : Parametrisation Y} {X : C.Domain → ℂ} {κ : ℂ → C.Domain}
    {b₀ : ℂ → ℂ} {U : Set ℂ} (hκ : IsCoordinate C X κ b₀ U) {ζ : ℂ} (hζ : ζ ∈ U) :
    ∃ k : ℂ → C.Domain, k 0 = κ ζ ∧ ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ k 0 ∧
      ∀ c, (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k 0) c = c * X (κ ζ) := by
  set β := (conj (b₀ ζ))⁻¹ with hβ
  have h0 : conj (b₀ ζ) ≠ 0 := (map_ne_zero conj).2 (hκ.ne_zero hζ)
  have hE (x : ℂ) : HasDerivAt (fun x => ζ + x * β) β x := by
    simpa using ((hasDerivAt_id x).mul_const β).const_add ζ
  have h1 := hκ.comp (E := fun x => ζ + x * β)
    (hκ.isOpen.preimage (continuous_const.add (continuous_id.mul continuous_const)))
    (fun x _ => (hE x).differentiableAt.differentiableWithinAt)
    (fun x _ => by rw [(hE x).deriv]; exact inv_ne_zero h0) fun _ hx => hx
  have h2 : (0 : ℂ) ∈ (fun x => ζ + x * β) ⁻¹' U := by simpa using hζ
  have h3 : ζ + 0 * β = ζ := by simp
  refine ⟨κ ∘ fun x => ζ + x * β, congrArg κ h3, h1.contMDiffOn.contMDiffAt (h1.isOpen.mem_nhds h2),
    fun c => (h1.mfderiv_apply h2 c).trans ?_⟩
  rw [(hE 0).deriv, Function.comp_apply, h3, map_mul, conj_conj, hβ, inv_mul_cancel₀ h0, one_mul]

private theorem fieldJet_add_smul {C : Parametrisation Y} {X f g : C.Domain → ℂ} {z : C.Domain}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z)
    (s : ℝ) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => f z + s • g z) z ∧
      fieldJet X (fun z => f z + s • g z) z = fieldJet X f z + s • fieldJet X g z := by
  have h := hf.hasMFDerivAt.add (hg.hasMFDerivAt.const_smul s)
  exact ⟨h.mdifferentiableAt, Prod.ext rfl (Prod.ext (DFunLike.congr_fun h.mfderiv (X z))
    (DFunLike.congr_fun h.mfderiv (I * X z)))⟩

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {C : Parametrisation Y}
  {b : C.Domain → ℝ × Space} {X : C.Domain → ℂ} {E : TangentBundle (𝓡 3) Y → Y}

section Graph

variable {f : C.Domain → ℂ} {z : C.Domain}
  (hG : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3))
    (fun q : C.Domain × ℂ => (constantMove α J E C b q.2).map q.1) (z, f z))

include hG

/-- The derivative of the surface `f`. -/
theorem mfderiv_moved (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) :
    let W : C.Domain → ℝ × Y := (moved E C (frameSection α J C b f ())).map
    let dW : ℂ →L[ℝ] ℝ × Space := mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z
    MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z ∧
      dW (X z) = normalDeriv α J E C b X z (f z) (1, (fieldJet X f z).2.1) ∧
      dW (I * X z) = normalDeriv α J E C b X z (f z) (I, (fieldJet X f z).2.2) := by
  intro W dW
  have h : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z :=
    MDifferentiableAt.comp (g := fun q : C.Domain × ℂ => (constantMove α J E C b q.2).map q.1) z hG
      (mdifferentiableAt_id.prodMk hf)
  have h1 := mfderiv_map (v := moved E C (frameSection α J C b f ())) h
  have h2 (c a : ℂ) (hc : X z * c = a) : dW a = normalDeriv α J E C b X z (f z)
      (c, (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) a) := by
    subst hc
    exact (h1 _).trans (curveDeriv_moved hG hf c)
  exact ⟨h, h2 _ _ (mul_one _), h2 _ _ (mul_comm _ _)⟩

/-- The tangent plane of a complex surface. -/
theorem normalStructure_of_hasComplexPlanes {S : Y → ℝ × Space →L[ℝ] ℝ × Space}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (hX : X z ≠ 0)
    (hD : (normalDeriv α J E C b X z (f z)).IsInvertible) (hz : z ∈ C.interior)
    (hS : HasComplexPlanes S (moved E C (frameSection α J C b f ()))) :
    let x := normalStructure α J S E C b X z (f z) (1, (fieldJet X f z).2.1)
    x = x.1.re • ((1 : ℂ), (fieldJet X f z).2.1) + x.1.im • (I, (fieldJet X f z).2.2) := by
  intro x
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z with hL
  have hdW := curveDeriv_moved (Y := X) hG hf
  obtain ⟨a, ha⟩ := hS z hz (X z * 1)
  rw [← mul_div_cancel₀ a hX, hdW, hdW, mul_one] at ha
  have h1 : x = (a / X z, L (X z * (a / X z))) :=
    hD.injective ((hD.self_apply_inverse _).trans ha)
  have h2 : X z * (a / X z) = (a / X z).re • X z + (a / X z).im • (I * X z) := by
    simp only [real_smul]
    linear_combination -(X z) * re_add_im (a / X z)
  rw [h1, h2, map_add, map_smul, map_smul]
  refine Prod.ext ?_ rfl
  simp

/-- The derivatives of `σ` along the normal discs. -/
theorem discDeriv_eq_mfderiv {σ : ℝ → Y → ℍ[ℝ]} {S : ℝ × Space →L[ℝ] ℍ[ℝ]}
    (hσ : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => σ p.1 p.2)
      ((constantMove α J E C b (f z)).map z) S) :
    DifferentiableAt ℝ (fun w => let p := (constantMove α J E C b w).map z; σ p.1 p.2) (f z) ∧
      ∀ d, discDeriv α J E C b σ f z d = S (normalDeriv α J E C b X z (f z) (0, d)) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (planeMap ∅ fun w => (constantMove α J E C b w).map z).map (f z) :=
    MDifferentiableAt.comp (g := fun q : C.Domain × ℂ => (constantMove α J E C b q.2).map q.1)
      (f := fun w => (z, w)) (f z) hG (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have h2 := hσ.comp (f z) h1.hasMFDerivAt
  refine ⟨h2.mdifferentiableAt.differentiableAt, fun d => ?_⟩
  have h3 : normalDeriv α J E C b X z (f z) (0, d) =
      curveDeriv (planeMap ∅ fun w => (constantMove α J E C b w).map z) (f z) d := by
    rw [normalDeriv, ContinuousLinearMap.coprod_apply, map_zero, zero_add]
  rw [h3, ← mfderiv_map h1]
  exact DFunLike.congr_fun (mfderiv_eq_fderiv.symm.trans h2.mfderiv) d

end Graph

variable {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ} {r₁ : ℝ}

/-- The derivative along the curve and its normal discs, in the frame. -/
theorem exists_contDiffOn_normalDeriv
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {x₁ : Y} {κ : ℂ → C.Domain}
    {U : Set ℂ} (hbox : IsNormalBox α J E C b X r₁ x₁ κ U) {ζ : ℂ} (hζ : ζ ∈ U) :
    ∃ Q : ℂ → ℂ × ℂ →L[ℝ] ℍ[ℝ], ContDiffOn ℝ ∞ Q (ball 0 r₁) ∧
      ∀ w ∈ ball (0 : ℂ) r₁, ∀ x, normalDeriv α J E C b X (κ ζ) w x =
        tangentVector e ((constantMove α J E C b w).map (κ ζ)) (Q w x) := by
  obtain ⟨G, hG, hGi, hGe⟩ := exists_tangentVector_inChart he x₁
  set D := normalDerivInChart α J E C b X x₁ (κ ζ) with hD
  have hm : MapsTo (fun w : ℂ => (ζ, w)) (ball 0 r₁) (U ×ˢ ball 0 r₁) := fun w hw => ⟨hζ, hw⟩
  have hDs : ContDiffOn ℝ ∞ D (ball 0 r₁) := ContDiffOn.comp (f := fun w => (ζ, w))
    (g := fun x : ℂ × ℂ => normalDerivInChart α J E C b X x₁ (κ x.1) x.2)
      hbox.isBoundedMap.contDiffOn (contDiffOn_const.prodMk contDiffOn_id) hm
  have hDm (w : ℂ) (hw : w ∈ ball 0 r₁) : (D w).1 ∈ (extChartAt (𝓡 3) x₁).target :=
    (hbox.isBoundedMap.mapsTo (hm hw)).1
  refine ⟨fun w => (G (D w).1).inverse.comp (D w).2, ?_, fun w hw x => ?_⟩
  · refine ContDiffOn.clm_comp (fun w hw => ?_) hDs.snd
    exact (hGi _ (hDm w hw)).contDiffAt_map_inverse.comp_contDiffWithinAt w
      ((hG.comp hDs.fst hDm) w hw)
  · have hp := hbox.mem_source hζ (mem_ball_zero_iff.1 hw)
    have h1 := hGe ((constantMove α J E C b w).map (κ ζ)) hp ((G (D w).1).inverse ((D w).2 x))
    have h2 : lineChange ((constantMove α J E C b w).map (κ ζ)).2 x₁
        ((constantMove α J E C b w).map (κ ζ)).2 (normalDeriv α J E C b X (κ ζ) w x) =
          G (D w).1 ((G (D w).1).inverse ((D w).2 x)) :=
      ((hGi _ (hDm w hw)).self_apply_inverse _).symm
    exact (isInvertible_lineChange (mem_extChartAt_source _) hp).injective (h2.trans h1.symm)

variable [T2Space Y] {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} (hσ : IsNormalSection he u (fun _ => v) Ω σ P B)
  [T2Space C.Domain] {ς : C.Domain → ℤˣ} {q : C.Domain → ℤ}
  {T₀ : C.Domain → ℂ →L[ℝ] ℂ} {A₀ : C.Domain → ℝ → ℂ →L[ℝ] ℂ}
  (hC : IsFramedCurve α J C ς q b X T₀ A₀) {n : ℕ} {x₀ : Fin n → Y}
  {κ : Fin n → ℂ → C.Domain} {U : Fin n → Set ℂ}
  (hbox : ∀ j, IsNormalBox α J E C b X r₁ (x₀ j) (κ j) (U j))
  (hcover : C.interior ⊆ ⋃ j, κ j '' U j) {f : C.Domain → ℂ}
  (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f C.interior)
  (hfr : ∃ r' < r₁, ∀ z ∈ C.interior, ‖fieldJet X f z‖ ≤ r')
  {W : C.Domain → ℝ × Y} (hW : W = (moved E C (frameSection α J C b f ())).map)

include hu hu0 hv hv1 hσ hC hbox hcover hf hfr hW

/-- **The linearised equation of a surface near a curve**: on the section `η` given by the function
`g`, it is the linear equation for `g`. -/
theorem inner_curveOperator_eq_discDeriv (hWJ : HasComplexPlanes (leftMul he v)
      (moved E C (frameSection α J C b f ()))) {z : C.Domain}
    (hz : z ∈ C.interior) (hΩ : W z ∈ interior Ω)
    (h0 : ∀ᶠ z' in 𝓝 z, σ (W z').1 (W z').2 = 0) {g : C.Domain → ℂ}
    (hg : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g z) {η : ℝ → Y → ℍ[ℝ]}
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η p.1 p.2)
    (hη' : ∀ t y, imQ (v y) * η t y = η t y * imQ (direction he u y))
    (hηg : ∀ᶠ z' in 𝓝 z, η (W z').1 (W z').2 = discDeriv α J E C b σ f z' (g z'))
    {h w : ℍ[ℝ]} (hh : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z (X z) =
      tangentVector e (W z) h)
    (hw : imQ (v (W z).2) * w = w * imQ (direction he u (W z).2)) :
    ⟪curveOperator he u P B σ η (W z).1 (W z).2, star h * w⟫ =
      ⟪imQ (v (W z).2) * discDeriv α J E C b σ f z (I * (surfaceOperator C X 0 g z -
        fderiv ℝ (graphTerm α J (leftMul he v) E C b X z) (fieldJet X f z) (fieldJet X g z))),
        w⟫ := by
  obtain ⟨r', hr', hfr'⟩ := hfr
  obtain ⟨-, -, -, -, hCs, -⟩ := hC.isCurve
  have hfn {z : C.Domain} (hz : z ∈ C.interior) : ‖f z‖ < r₁ :=
    (norm_fst_le (fieldJet X f z)).trans_lt ((hfr' z hz).trans_lt hr')
  have hG {z : C.Domain} (hz : z ∈ C.interior) {w : ℂ} (hw : ‖w‖ < r₁) : ContMDiffAt
      (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun q : C.Domain × ℂ => (constantMove α J E C b q.2).map q.1) (z, w) := by
    obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcover hz)
    exact (hbox j).contMDiffAt_constantMove hCs hζ hw
  have hGm {z : C.Domain} (hz : z ∈ C.interior) {w : ℂ} (hw : ‖w‖ < r₁) :=
    (hG hz hw).mdifferentiableAt (by simp)
  have hσm (p : ℝ × Y) := ((hσ.contMDiff p).mdifferentiableAt (by simp)).hasMFDerivAt
  -- a coordinate, and the derivatives along the discs in the frame
  obtain ⟨j, ζ, hζ, hζz⟩ := mem_iUnion.1 (hcover hz)
  obtain ⟨b₀, hκ, -⟩ := (hbox j).exists_isCoordinate
  obtain ⟨k, hk0, hks, hkd⟩ := exists_coordinate hκ hζ
  obtain ⟨Q, hQ, hQe⟩ := exists_contDiffOn_normalDeriv he (hbox j) hζ
  have hpt {w : ℂ} (hw : ‖w‖ < r₁) : U j ×ˢ ball (0 : ℂ) r₁ ∈ 𝓝 (ζ, w) :=
    (hbox j).isOpen.mem_nhds ⟨hζ, mem_ball_zero_iff.2 hw⟩
  have hS := Flat.contDiffOn_chartStructure_leftMul he hv (x₀ j)
  have hin (w : ℂ) : DifferentiableAt ℝ (fun w => (ζ, w)) w :=
    (differentiableAt_const ζ).prodMk differentiableAt_id
  have hNd {w : ℂ} (hw : ‖w‖ < r₁) : DifferentiableAt ℝ
      (normalStructure α J (leftMul he v) E C b X (κ j ζ)) w :=
    ((((hbox j).contDiffOn_normalStructure hS).contDiffAt (hpt hw)).differentiableAt
      (by simp)).comp (f := fun w => (ζ, w)) w (hin w)
  have hjet {q : ℂ × ℂ × ℂ} (hq : ‖q‖ < r₁) : DifferentiableAt ℝ
      (graphTerm α J (leftMul he v) E C b X (κ j ζ)) q :=
    (MDifferentiableAt.comp (f := fun q => (κ j ζ, q)) q
      (((hbox j).contMDiffAt_graphTerm hS hζ hq).mdifferentiableAt (by simp))
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)).differentiableAt
  have hD {w : ℂ} (hw : ‖w‖ < r₁) := (hbox j).isInvertible_normalDeriv hζ hw
  rw [hζz] at hk0 hkd hQe hNd hjet hD
  subst hk0
  have hint : C.interior ∈ 𝓝 (k 0) := isOpen_punctured.mem_nhds hz
  have hfz := hf.contMDiffAt hint
  have hfm := hfz.mdifferentiableAt (by simp)
  have hgm := hg.mdifferentiableAt (by simp)
  let N := normalStructure α J (leftMul he v) E C b X (k 0)
  have hNQ (w : ℂ) (hw : ‖w‖ < r₁) (x : ℂ × ℂ) :
      imQ (v ((constantMove α J E C b w).map (k 0)).2) * Q w x = Q w (N w x) := by
    refine injective_tangentVector he (p := (constantMove α J E C b w).map (k 0)) ?_
    have h1 := hQe w (mem_ball_zero_iff.2 hw)
    rw [← leftMul_tangentVector (he := he), ← h1, ← h1]
    exact ((hD hw).self_apply_inverse _).symm
  -- the family of surfaces
  let F (s : ℝ) (x : ℂ) : ℝ × Y := (constantMove α J E C b (f (k x) + s • g (k x))).map (k x)
  have hF0 (x : ℂ) : F 0 x = W (k x) :=
    (congrArg (fun w : ℂ => (constantMove α J E C b w).map (k x))
      (show f (k x) + (0 : ℝ) • g (k x) = f (k x) by simp)).trans (congrFun hW (k x)).symm
  have hF : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun x : ℝ × ℂ => F x.1 x.2) (0, 0) := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) ∞ (fun x : ℝ × ℂ => k x.2) (0, 0) :=
      ContMDiffAt.comp (g := k) ((0, 0) : ℝ × ℂ) hks contDiffAt_snd.contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) ∞ (fun x : ℝ × ℂ => f (k x.2) + x.1 • g (k x.2))
        (0, 0) :=
      (ContMDiffAt.comp (g := f) ((0, 0) : ℝ × ℂ) hfz h1).add (contDiffAt_fst.contMDiffAt.smul
        (ContMDiffAt.comp (g := g) ((0, 0) : ℝ × ℂ) hg h1))
    exact ContMDiffAt.comp_of_eq (g := fun q : C.Domain × ℂ => (constantMove α J E C b q.2).map q.1)
      (hG hz (hfn hz)) (h1.prodMk h2) (by simp)
  let q (s : ℝ) : ℂ × ℂ × ℂ := fieldJet X f (k 0) + s • fieldJet X g (k 0)
  have hq0 : q 0 = fieldJet X f (k 0) := by simp [q]
  have hq : HasDerivAt q (fieldJet X g (k 0)) 0 := hasDerivAt_add_smul _ _
  have hqr : ‖q 0‖ < r₁ := hq0 ▸ (hfr' _ hz).trans_lt hr'
  have hFd (s : ℝ) (hs : ‖(q s).1‖ < r₁) :
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F s) 0 (1 : ℂ) =
          tangentVector e (F s 0) (Q (q s).1 (1, (q s).2.1)) ∧
        mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F s) 0 I =
          tangentVector e (F s 0) (Q (q s).1 (I, (q s).2.2)) := by
    obtain ⟨h1, h2⟩ := fieldJet_add_smul (X := X) hfm hgm s
    obtain ⟨h3, h4, h5⟩ := mfderiv_moved (X := X) (hGm hz hs) h1
    have h6 := (h3.hasMFDerivAt.comp (0 : ℂ) (hks.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [h2] at h4 h5
    exact ⟨(DFunLike.congr_fun h6 (1 : ℂ)).trans ((congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (moved E C (frameSection α J C b (fun z => f z + s • g z) ())).map (k 0))
        ((hkd 1).trans (one_mul _))).trans (h4.trans (hQe _ (mem_ball_zero_iff.2 hs) _))),
      (DFunLike.congr_fun h6 I).trans ((congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (moved E C (frameSection α J C b (fun z => f z + s • g z) ())).map (k 0))
        (hkd I)).trans (h5.trans (hQe _ (mem_ball_zero_iff.2 hs) _)))⟩
  have hqn : ‖(q 0).1‖ < r₁ := (norm_fst_le _).trans_lt hqr
  have hqs : ∀ᶠ s in 𝓝 0, ‖(q s).1‖ < r₁ :=
    hq.continuousAt.fst.norm.eventually_lt continuousAt_const hqn
  -- the planes tangent to the surfaces
  obtain ⟨a, ha⟩ : ∃ a : ℂ, N (q 0).1 (1, (q 0).2.1) =
      a.re • ((1 : ℂ), (q 0).2.1) + a.im • (I, (q 0).2.2) := by
    rw [hq0]
    exact ⟨_, normalStructure_of_hasComplexPlanes (hGm hz (hfn hz)) hfm
      (hC.isSurfaceField.ne_zero _ hz) (hD (hfn hz)) hz hWJ⟩
  obtain ⟨c, hc⟩ := exists_hasDerivAt_frame (Q := fun s => Q (q s).1) (N := fun s => N (q s).1)
    (P := fun s => (q s).2)
    (((hQ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hqn))).differentiableAt
      (by simp)).comp (0 : ℝ) hq.differentiableAt.fst)
    (DifferentiableAt.comp (g := N) (f := fun s => (q s).1) (0 : ℝ) (hNd hqn)
      hq.differentiableAt.fst) hq.snd
    ((hjet hqr).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hq) ha
  have key := inner_curveOperator_eq hu hu0 (hv.comp contMDiff_snd) (fun _ => hv1) hσ hF
    (by rw [hF0]; exact hΩ)
    ((hks.continuousAt.eventually h0).mono fun x hx => by rw [hF0]; exact hx)
    (hqs.mono hFd) ((hNQ _ hqn _).trans (by rw [ha, map_add, map_smul, map_smul])) hη hη' (w := w)
    (by
      filter_upwards [hks.continuousAt.eventually hηg, hks.continuousAt.eventually_mem hint]
        with x hx hx'
      rw [hF0, hx]
      exact ((discDeriv_eq_mfderiv (X := X) (hGm hx' (hfn hx'))
        (hσm _)).1.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_add_smul (f (k x)) (g (k x)))
          (by simp)).deriv.symm) (by rw [hF0]; exact hw)
  have hd := HasDerivAt.deriv (f := fun s => imQ (v (F s 0).2) * Q (q s).1 (1, (q s).2.1) -
    a.re • Q (q s).1 (1, (q s).2.1) - a.im • Q (q s).1 (I, (q s).2.2))
    (hc.congr_of_eventuallyEq (hqs.mono fun s hs => congrArg (fun x => x -
      a.re • Q (q s).1 (1, (q s).2.1) - a.im • Q (q s).1 (I, (q s).2.2)) (hNQ _ hs _)))
  rw [hd, hF0, hq0] at key
  -- the derivatives of the section
  obtain ⟨hWm, hW1, hWI⟩ := mfderiv_moved (X := X) (hGm hz (hfn hz)) hfm
  rw [← hW] at hWm hW1 hWI
  have hWz : (constantMove α J E C b (f (k 0))).map (k 0) = W (k 0) := (congrFun hW (k 0)).symm
  obtain ⟨S, hS⟩ : ∃ S : ℝ × Space →L[ℝ] ℍ[ℝ], HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
    (fun p : ℝ × Y => σ p.1 p.2) (W (k 0)) S := ⟨_, hσm _⟩
  have hSW (a : ℂ) : S (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W (k 0) a) = 0 :=
    DFunLike.congr_fun ((hS.comp (k 0) hWm.hasMFDerivAt).mfderiv.symm.trans
      ((EventuallyEq.mfderiv_eq (f₁ := fun z => σ (W z).1 (W z).2) (f := fun _ => 0) h0).trans
        mfderiv_const)) a
  have hQW := hQe _ (mem_ball_zero_iff.2 (hfn hz))
  rw [hWz] at hQW
  have hSQ (x : ℂ × ℂ) : pathDeriv e σ (W (k 0)).1 (W (k 0)).2 (Q (f (k 0)) x) =
      S (normalDeriv α J E C b X (k 0) (f (k 0)) x) := by
    rw [pathDeriv_eq_mfderiv hS, hQW]
  have hop : surfaceOperator C X 0 g (k 0) =
      (fieldJet X g (k 0)).2.1 + I * (fieldJet X g (k 0)).2.2 := by
    obtain ⟨L', hL', h1⟩ := surfaceOperator_of_mem (X := X) (T := 0) (f := g) hz
    rw [h1, hL']
    exact add_zero _
  have hh0 : Q (f (k 0)) (1, (fieldJet X f (k 0)).2.1) = h :=
    injective_tangentVector he (p := W (k 0)) ((hQW _).symm.trans (hW1.symm.trans hh))
  have hSd := (discDeriv_eq_mfderiv (X := X) (hGm hz (hfn hz)) (hWz.symm ▸ hS)).2
  have h1 : (fieldJet X f (k 0)).1 = f (k 0) := rfl
  rw [h1, hh0, hSQ, map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    (congrArg S hW1).symm.trans (hSW _), (congrArg S hWI).symm.trans (hSW _), smul_zero, smul_zero,
    zero_add, zero_add, ← hSd, ← hop] at key
  exact key

end SeibergWitten.VortexSurface
