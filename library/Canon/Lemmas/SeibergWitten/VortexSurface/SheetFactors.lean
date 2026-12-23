/-
The coefficients of a holomorphic curve with a wide strip on its sheets.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.EdgeSheets

/-!
# Coefficients on the sheets of a wide strip

Behind the edges of a wide strip a holomorphic curve has one sheet for each component of the
functions. There the linearised equation on functions has the coefficients of these sheets.

## Main result

* `SeibergWitten.VortexSurface.EdgeSheets.IsJoined.apply_eq`: the coefficient of the derivative in
  the time.
-/

open Complex SeibergWitten.DiscSurface Set Topology
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {g : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {K K₁ r r₁ ℓ ℓ₁ : ℝ} {Z : Set ℂ}
  {p q q₁ : Fin g → Bool → ℝ} {π₀ π : ℝ × Y → ℂ}
  {L₀ L₀' L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
  {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
  {m c : Fin g → ℝ × ℝ →ᵇ ℝ} {X : EdgeSheets Y g}
  {A C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}

/-- Behind the edges the coefficient of the derivative in the time is that of the sheets. -/
theorem EdgeSheets.IsJoined.apply_eq (hj : X.IsJoined r₁ ℓ₁ q₁ π₀ L₀ L₀' π L L')
    (hL : IsWideLift r ℓ Z p q he u v Ω σ P B d foot K π L L' S m c A C) (hZ : IsClosed Z)
    {i : Fin g} {s : Bool} {U : Set ℂ} (hU : sheetPart r₁ ℓ₁ q₁ i s ⊆ U)
    (hF : IsCurveChart he u v σ P B d foot K₁ U (X.point i s) (X.field i s) (X.value i s)
      (fun _ => .mul ℝ ℂ (-I)) (fun z => .mul ℝ ℂ (X.factor i s z)) (X.term i s))
    (h0 : ∀ z ∈ sheetPart r₁ ℓ₁ q₁ i s, σ (X.point i s z).1 (X.point i s z).2 = 0) {z : ℂ}
    (hX : Function.Injective (X.value i s z)) (hz : z ∈ sheetPart r₁ ℓ₁ q₁ i s)
    (hz' : z ∈ stripPart r Z q i) (h : z.re ∉ Icc 0 1) (b : EuclideanSpace ℂ (Fin g)) :
    A z b i = X.factor i s z * b i := by
  obtain ⟨K', hK'⟩ := hL.exists_isStripLift
  have hW : IsOpen (stripPart r Z q i) :=
    hZ.isOpen_compl.inter (isOpen_Ioo.preimage continuous_re)
  -- a function on the strip
  obtain ⟨χ, hχs, hχc, hχ, -, hχz⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (hW.mem_nhds hz')
  let ψ (x : ℂ) : ℝ := χ x * (x.im - z.im)
  have hψ : ContDiff ℝ ∞ ψ := hχ.mul (imCLM.contDiff.sub contDiff_const)
  have hψs : tsupport ψ ⊆ tsupport χ := tsupport_mul_subset_left
  have hψ' : HasFDerivAt ψ imCLM z :=
    ((hχ.differentiable (by simp) z).hasFDerivAt.mul
      (imCLM.hasFDerivAt.sub (hasFDerivAt_const z.im z))).congr_fderiv (by simp [hχz])
  let a (x : ℂ) : EuclideanSpace ℂ (Fin g) := ψ x • EuclideanSpace.single i (b i)
  have haψ : ContDiff ℝ ∞ a := hψ.smul contDiff_const
  have ha (j : Fin g) : IsPlaneTest (stripPart r Z q j) fun x => a x j := by
    by_cases hij : j = i
    · subst hij
      have h1 : tsupport (fun x => a x j) ⊆ tsupport χ :=
        (closure_mono fun x => mt fun h1 => by simp [a, h1]).trans hψs
      exact ⟨contDiff_piLp 2 |>.1 haψ j, hχc.of_isClosed_subset
        (isClosed_tsupport _) h1, h1.trans hχs⟩
    · have h1 : (fun x => a x j) = 0 := by
        funext x
        simp [a, hij]
      rw [h1]
      exact ⟨contDiff_const, .zero, by simp⟩
  obtain ⟨η, w, hη, -, hηv, h1, h2⟩ := hK'.exists_field a ha
  -- its value on the sheet
  obtain ⟨h3, h4⟩ := hj.sheet i s z hz
  obtain ⟨-, h5, h6⟩ := h1 _ _ (h0 z hz)
  have h7 := hF.curveOperator_eq η hη (h2 univ fun _ _ _ => mem_univ _) hηv (fun x => a x i) z
    (hU hz) (ha i).contDiff.contDiffAt (by
      filter_upwards [(isOpen_sheetPart r₁ ℓ₁ q₁ i s).mem_nhds hz] with x hx
      obtain ⟨h7, h8⟩ := hj.sheet i s x hx
      rw [(h1 _ _ (h0 x hx)).1, h7, (h8 _).1])
  rw [← h6, h5, h3, (h4 _).2] at h7
  have h8 : fderiv ℝ a z = imCLM.smulRight (EuclideanSpace.single i (b i)) :=
    (hψ'.smul_const _).fderiv
  have h9 : fderiv ℝ (fun x => a x i) z = imCLM.smulRight (b i) := by
    have h9 : (fun x => a x i) = fun x => ψ x • b i := by simp [a]
    rw [h9]
    exact (hψ'.smul_const _).fderiv
  have h10 : a z = 0 := by simp [a, ψ]
  have h11 : A z (.single i (b i)) i = X.factor i s z * b i := by
    simpa [planeOperator, h8, h9, h10] using hX h7
  -- the other components
  have h12 : (b - .single i (b i)) i = 0 := by simp
  have h13 := (hL.norm_layer_le h i (b - .single i (b i))).1
  rw [h12, norm_zero, zero_div, norm_le_zero_iff, PiLp.sub_apply, h12, sub_zero, map_sub,
    PiLp.sub_apply, sub_eq_zero] at h13
  exact h13.trans h11

end SeibergWitten.VortexSurface
