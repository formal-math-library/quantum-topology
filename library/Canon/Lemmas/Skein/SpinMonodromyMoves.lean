/-
The spin monodromy of a framed knot under changes of its band.
-/
import Canon.Lemmas.Skein.SpinMonodromy
import Canon.Lemmas.Manifold.FrameRotationMap
import Canon.Lemmas.Manifold.FrameShearHomotopy
import Canon.Lemmas.FundamentalGroup.TorusDiagonal
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.BandLengthwise

/-!
# The spin monodromy under changes of the band

The spin monodromy of a framed knot does not depend on the point where the parametrisation of
the knot starts, nor on its direction, and it changes when the framing is given one more full
twist.  The statements are for a spin structure given at a base frame.

## Main results

* `Skein.IsBasedSpinMonodromy.shift`: the band `(t, s) ↦ b (t + c, s)` has the monodromy of `b`.
* `Skein.IsBasedSpinMonodromy.reverse`: the band `(t, s) ↦ b (-t, s)`, the same framed knot run
  in the other direction, has the monodromy of `b`.
* `Skein.IsBasedSpinMonodromy.twistFraming`: a band with the core of `b` whose framing vector
  turns once around the core with respect to the framing of `b` has the other monodromy.
* `Skein.homotopic_of_rescaled_frames`: the loops of frames obtained from a loop of frames by
  rescaling its first two vectors and adding to the second a multiple of the first, such as the
  loop of oriented orthonormal frames of a metric, are homotopic to it.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace FundamentalGroup

/-- A free loop whose base point is joined to `x₀` is represented by an element of the
fundamental group at `x₀`. -/
theorem exists_representsLoop_of_joined {X : Type*} [TopologicalSpace X] {x₀ : X}
    {γ : C(Circle, X)} (hj : Joined x₀ (γ 1)) :
    ∃ g : FundamentalGroup X x₀, RepresentsLoop g γ := by
  obtain ⟨q⟩ := hj
  exact ⟨(fundamentalGroupMulEquivOfPath q).symm (circleClass γ), q, by
    rw [MulEquiv.apply_symm_apply]; rfl⟩

end FundamentalGroup

namespace Skein

open Manifold FundamentalGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The differential of a band composed with a map of the plane that is differentiable at the
point `p`, with derivative `L`. -/
theorem mfderiv_band_comp {b : ℝ × ℝ → F × ℝ}
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ b) {f : ℝ × ℝ → ℝ × ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} {p : ℝ × ℝ} (hf : HasFDerivAt f L p) (w : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun q => b (f q)) p w =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (f p) (L w) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (f p) :=
    hb.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p :=
    hf.differentiableAt.mdifferentiableAt
  have h3 := mfderiv_comp p h1 h2
  have h4 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p = L := by
    rw [mfderiv_eq_fderiv, hf.fderiv]
  change mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (b ∘ f) p w = _
  rw [h3, h4]
  rfl

variable {o : Manifold.Orientation I F} {p₀ : OrientedFrameBundle (thickenedOrientation o)}
  {σ : {ξ : FundamentalGroup (OrientedFrameBundle (thickenedOrientation o)) p₀ →* ℤˣ //
    IsSpinClass ξ}}
  {b : ℝ × ℝ → F × ℝ} {s : ZMod 2}

/-- **The monodromy does not depend on the starting point of the parametrisation.**  If `s` is
the monodromy of the band `b`, it is the monodromy of the band `(t, s) ↦ b (t + c, s)`. -/
theorem IsBasedSpinMonodromy.shift (c : ℝ) (hs : IsBasedSpinMonodromy σ b s) :
    IsBasedSpinMonodromy σ (fun p : ℝ × ℝ => b (p.1 + c, p.2)) s := by
  obtain ⟨hb, h, φ, g, hφ, hg, hval⟩ := hs
  have hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ))
      (fun _ : Fin 1 => fun p : ℝ × ℝ => b (p.1 + c, p.2)) :=
    hb.comp_lengthwise (ρ := fun _ x => x + c) (fun _ => by fun_prop) (fun _ x => by ring)
      (fun _ x => by simp)
  let K : C(unitInterval × Circle, OrientedFrameBundle (thickenedOrientation o)) :=
    φ.comp ⟨fun x => x.2 * Circle.exp (2 * Real.pi * c * x.1), by fun_prop⟩
  let φ' : C(Circle, OrientedFrameBundle (thickenedOrientation o)) :=
    φ.comp ⟨fun z => z * Circle.exp (2 * Real.pi * c), by fun_prop⟩
  have hhom : φ.Homotopic φ' := ⟨⟨K, fun z => by simp [K], fun z => by simp [K, φ']⟩⟩
  refine ⟨hb', h, φ', g, fun t => ?_, hg.of_homotopic hhom, hval⟩
  have hz : Circle.exp (2 * Real.pi * t) * Circle.exp (2 * Real.pi * c) =
      Circle.exp (2 * Real.pi * (t + c)) := by
    rw [← Circle.exp_add, mul_add]
  have hf : HasFDerivAt (fun q : ℝ × ℝ => (q.1 + c, q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (t, 0) :=
    (hasFDerivAt_fst.add_const c).prodMk hasFDerivAt_snd
  have hq := hφ (t + c)
  have e0 : φ' (Circle.exp (2 * Real.pi * t)) = φ (Circle.exp (2 * Real.pi * (t + c))) := by
    change φ (Circle.exp (2 * Real.pi * t) * Circle.exp (2 * Real.pi * c)) = _
    rw [hz]
  rw [e0]
  constructor
  · rw [hq.1, mfderiv_band_comp (hb.1 0) hf]
    rfl
  · rw [hq.2, mfderiv_band_comp (hb.1 0) hf]
    rfl

/-- **The monodromy does not depend on the direction of the knot.**  If `s` is the monodromy of
the band `b`, it is the monodromy of the band `(t, s) ↦ b (-t, s)`, which is the same framed knot
run in the other direction.  A frame loop of the reversed band is obtained from one of `b`, run
backwards, by the half turn of the plane of the first and third vectors of its frames. -/
theorem IsBasedSpinMonodromy.reverse (hs : IsBasedSpinMonodromy σ b s) :
    IsBasedSpinMonodromy σ (fun p : ℝ × ℝ => b (-p.1, p.2)) s := by
  obtain ⟨hb, h, φ, g, hφ, hg, hval⟩ := hs
  have hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ))
      (fun _ : Fin 1 => fun p : ℝ × ℝ => b (-p.1, p.2)) := by
    have h1 := hb.mulSign (ε := fun _ => -1) (fun _ => Or.inr rfl)
    have h2 : (fun (i : Fin 1) (p : ℝ × ℝ) =>
        (fun _ : Fin 1 => b) i ((fun _ : Fin 1 => (-1 : ℝ)) i * p.1, p.2)) =
        fun _ p => b (-p.1, p.2) := by
      funext i p
      rw [neg_one_mul]
    exact h2 ▸ h1
  have h02 : Fin.cast h 0 ≠ Fin.cast h 2 := by simp
  have h10 : Fin.cast h 1 ≠ Fin.cast h 0 := by simp
  have h12 : Fin.cast h 1 ≠ Fin.cast h 2 := by simp
  let ψ : C(Circle, OrientedFrameBundle (thickenedOrientation o)) :=
    φ.comp ⟨fun z : Circle => z⁻¹, continuous_inv⟩
  let K : C(unitInterval × Circle, OrientedFrameBundle (thickenedOrientation o)) :=
    (OrientedFrameBundle.rotationMap (Fin.cast h 0) (Fin.cast h 2) h02).comp
      ⟨fun x => (Circle.exp (Real.pi * x.1), ψ x.2), by fun_prop⟩
  let φ' : C(Circle, OrientedFrameBundle (thickenedOrientation o)) :=
    (OrientedFrameBundle.rotationMap (Fin.cast h 0) (Fin.cast h 2) h02).comp
      ⟨fun z => (Circle.exp Real.pi, ψ z), by fun_prop⟩
  have hhom : ψ.Homotopic φ' := by
    refine ⟨⟨K, fun z => ?_, fun z => ?_⟩⟩
    · change OrientedFrameBundle.rotationMap (Fin.cast h 0) (Fin.cast h 2) h02
        (Circle.exp (Real.pi * ((0 : unitInterval) : ℝ)), ψ z) = ψ z
      rw [Set.Icc.coe_zero, mul_zero, Circle.exp_zero]
      exact OrientedFrameBundle.rotationMap_one _ _ _ _
    · change OrientedFrameBundle.rotationMap (Fin.cast h 0) (Fin.cast h 2) h02
        (Circle.exp (Real.pi * ((1 : unitInterval) : ℝ)), ψ z) = φ' z
      rw [Set.Icc.coe_one, mul_one]
      rfl
  refine ⟨hb', h, φ', g⁻¹, fun t => ?_, (hg.inv fun z => rfl).of_homotopic hhom, ?_⟩
  · have hz : (Circle.exp (2 * Real.pi * t))⁻¹ = Circle.exp (2 * Real.pi * -t) := by
      rw [mul_neg, Circle.exp_neg]
    have hf : HasFDerivAt (fun q : ℝ × ℝ => (-q.1, q.2))
        ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (t, 0) :=
      hasFDerivAt_fst.neg.prodMk hasFDerivAt_snd
    have hq := hφ (-t)
    have e0 : φ' (Circle.exp (2 * Real.pi * t)) =
        OrientedFrameBundle.rotationMap (Fin.cast h 0) (Fin.cast h 2) h02
          (Circle.exp Real.pi, φ (Circle.exp (2 * Real.pi * -t))) := by
      change OrientedFrameBundle.rotationMap (Fin.cast h 0) (Fin.cast h 2) h02
        (Circle.exp Real.pi, φ (Circle.exp (2 * Real.pi * t))⁻¹) = _
      rw [hz]
    rw [e0]
    constructor
    · rw [OrientedFrameBundle.rotationMap_exp_pi_snd_left, mfderiv_band_comp (hb.1 0) hf]
      have h1 := OrientedFrameBundle.totalSpace_neg_congr
        ((OrientedFrameBundle.totalSpaceMk_vec (φ (Circle.exp (2 * Real.pi * -t)))
          (Fin.cast h 0)).trans hq.1)
      have e2 : mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (-t, 0)
          (((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
            ((1 : ℝ), (0 : ℝ))) =
          -(mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (-t, 0) (1, 0)) := by
        have e1 : ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
            ((1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by
          simp
        rw [e1]
        exact map_neg _ _
      rw [h1]
      exact congrArg
        (fun w => (⟨b (-t, 0), w⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))) e2.symm
    · rw [OrientedFrameBundle.rotationMap_snd_of_ne _ _ _ _ _ h10 h12, hq.2,
        mfderiv_band_comp (hb.1 0) hf]
      have e1 : ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
          ((0 : ℝ), (1 : ℝ)) = (0, 1) := by
        simp
      rw [e1]
  · rw [map_inv, hval]
    exact Int.units_inv_eq_self _

/-- **One more full twist of the framing changes the monodromy.**  Let `φ` be a frame loop of the
band `b`, with frames `(e₁, e₂, e₃)`, and let `b'` be a band with the core and the velocity of
`b` whose framing vector at the parameter `t` is `cos (2πt) e₂ + sin (2πt) e₃`: the framing of
`b` turned once around the knot.  If `s` is the monodromy of `b`, then `s + 1` is the monodromy
of `b'`. -/
theorem IsBasedSpinMonodromy.twistFraming (hs : IsBasedSpinMonodromy σ b s) {b' : ℝ × ℝ → F × ℝ}
    (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => b'))
    {h : 3 = finrank ℝ (E × ℝ)} {φ : C(Circle, OrientedFrameBundle (thickenedOrientation o))}
    (hφ : IsBandFrameLoop o h b φ)
    (h0 : ∀ t : ℝ, (⟨b' (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b' (t, 0) (1, 0)⟩ :
      TangentBundle (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) =
        ⟨b (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (t, 0) (1, 0)⟩)
    (h1 : ∀ t : ℝ, (⟨b' (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b' (t, 0) (0, 1)⟩ :
      TangentBundle (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) =
        ⟨(φ (Circle.exp (2 * Real.pi * t))).1.1,
          Real.cos (2 * Real.pi * t) •
              OrientedFrameBundle.vec (φ (Circle.exp (2 * Real.pi * t))) (Fin.cast h 1) +
            Real.sin (2 * Real.pi * t) •
              OrientedFrameBundle.vec (φ (Circle.exp (2 * Real.pi * t))) (Fin.cast h 2)⟩) :
    IsBasedSpinMonodromy σ b' (s + 1) := by
  have hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => b) := hs.1
  obtain ⟨-, h', φ₀, g₀, hφ₀, hg₀, hval₀⟩ := hs
  have hg₁ : RepresentsLoop g₀ φ := hg₀.of_homotopic (IsBandFrameLoop.homotopic hφ₀ hφ)
  have h12 : Fin.cast h 1 ≠ Fin.cast h 2 := by simp
  have h01 : Fin.cast h 0 ≠ Fin.cast h 1 := by simp
  have h02 : Fin.cast h 0 ≠ Fin.cast h 2 := by simp
  let T : C(Circle × Circle, OrientedFrameBundle (thickenedOrientation o)) :=
    (OrientedFrameBundle.rotationMap (Fin.cast h 1) (Fin.cast h 2) h12).comp
      ⟨fun x => (x.2, φ x.1), by fun_prop⟩
  have hT1 : T.comp ⟨fun z : Circle => (z, (1 : Circle)), by fun_prop⟩ = φ := by
    ext1 z
    exact OrientedFrameBundle.rotationMap_one (Fin.cast h 1) (Fin.cast h 2) h12 (φ z)
  have hT2 : T.comp ⟨fun w : Circle => ((1 : Circle), w), by fun_prop⟩ =
      OrientedFrameBundle.rotationLoop (φ 1) (Fin.cast h 1) (Fin.cast h 2) h12 := by
    ext1 w
    rfl
  have hj : Joined p₀ (φ 1) := hg₁.joined
  have hj₂ : Joined p₀
      (OrientedFrameBundle.rotationLoop (φ 1) (Fin.cast h 1) (Fin.cast h 2) h12 1) := by
    rw [OrientedFrameBundle.rotationLoop_one]
    exact hj
  obtain ⟨g₂, hg₂⟩ := exists_representsLoop_of_joined hj₂
  have hj₃ : Joined p₀ ((T.comp ⟨fun z : Circle => (z, z), by fun_prop⟩) 1) := hj₂
  obtain ⟨g₃, hg₃⟩ := exists_representsLoop_of_joined hj₃
  refine ⟨hb', h, T.comp ⟨fun z : Circle => (z, z), by fun_prop⟩, g₃, fun t => ⟨?_, ?_⟩,
    hg₃, ?_⟩
  · exact ((OrientedFrameBundle.rotationMap_snd_of_ne _ _ h12 _ _ h01 h02).trans
      (hφ t).1).trans (h0 t).symm
  · rw [h1 t]
    change (OrientedFrameBundle.rotationMap (Fin.cast h 1) (Fin.cast h 2) h12
      (Circle.exp (2 * Real.pi * t), φ (Circle.exp (2 * Real.pi * t)))).1.2 (Fin.cast h 1) = _
    rw [OrientedFrameBundle.rotationMap_snd]
    unfold OrientedFrameBundle.rotatedVec
    rw [if_pos rfl, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · have e2 : σ.1 g₂ = -1 := σ.2 _ _ _ _ g₂ hg₂
    rw [← hT1] at hg₁
    rw [← hT2] at hg₂
    rw [RepresentsLoop.map_torus_diagonal σ.1 T hg₁ hg₂ hg₃, hval₀, e2]
    exact neg_one_pow_val_mul s 1

/-- Rescaled frames are homotopic to the frames they come from.  Let `φ` be a closed curve of
positively oriented frames of `F × ℝ`, with frames `(e₁, e₂, e₃)`, and let `φ'` be a closed curve
of positively oriented frames whose first vector is a positive multiple of `e₁` and whose second
vector is a positive multiple of `e₂` plus a multiple of `e₁`, at every point of the circle.
Then `φ` and `φ'` are homotopic. -/
theorem homotopic_of_rescaled_frames {o : Manifold.Orientation I F} {h : 3 = finrank ℝ (E × ℝ)}
    {φ φ' : C(Circle, OrientedFrameBundle (thickenedOrientation o))}
    (h0 : ∀ z : Circle, ∃ α : ℝ, 0 < α ∧ (φ' z).1.2 (Fin.cast h 0) =
      ⟨(φ z).1.1, α • OrientedFrameBundle.vec (φ z) (Fin.cast h 0)⟩)
    (h1 : ∀ z : Circle, ∃ γ δ : ℝ, 0 < γ ∧ (φ' z).1.2 (Fin.cast h 1) =
      ⟨(φ z).1.1, γ • OrientedFrameBundle.vec (φ z) (Fin.cast h 1) +
        δ • OrientedFrameBundle.vec (φ z) (Fin.cast h 0)⟩) : φ.Homotopic φ' := by
  have hι : ∀ i : Fin (finrank ℝ (E × ℝ)),
      i = Fin.cast h 0 ∨ i = Fin.cast h 1 ∨ i = Fin.cast h 2 := fun i => by
    obtain ⟨j, rfl⟩ : ∃ j : Fin 3, i = Fin.cast h j := ⟨Fin.cast h.symm i, by simp⟩
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  exact OrientedFrameBundle.homotopic_of_scaled_sheared φ φ' (i₂ := Fin.cast h 2) (by simp)
    (by simp) (by simp) hι h0 h1

end Skein
