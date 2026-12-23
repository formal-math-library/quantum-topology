/-
The values of the knots of a crossingless link are the generalized traces of their projections.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.Point
import Canon.Lemmas.Skein.RogerYang.Classical.SpinGroup
import Canon.Lemmas.Teichmuller.SimpleCurveDisc
import Canon.Skein.RogerYang.Simple

/-!
# The values of crossingless knots

The band of a knot of a crossingless link is vertical over a regular simple closed curve, so its
loop of frames has the sign of the loop of frames of the velocity of that curve.  By the sign rule
of a spin group along simple loops, the value of the knot is `-2` when the curve has a closed
lift, that is, bounds a disc free of punctures, and twice the hyperbolic cosine of half the length
of the curve otherwise.

## Main statements

* `Skein.FrameSign.bandLoop_of_vertical`: the loop of frames of a vertical band.
* `Skein.RogerYang.Classical.loopValue_of_lift`: the generalized trace of a simple closed curve
  from a lift.
* `Skein.RogerYang.Classical.knotValue_eq_loopValue`: the value of a crossingless knot.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Teichmuller Matrix FundamentalGroup Skein.FrameSign

noncomputable section

namespace Skein

section Band

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {β : ℝ × ℝ → S × ℝ} {s : ℝ}

/-- The velocity of the projection of the core of a band is the horizontal part of the
derivative of the band along it. -/
theorem mfderiv_core_apply (hβ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) β (s, 0)) :
    (mfderiv 𝓘(ℝ, ℝ) I (fun t => (β (t, 0)).1) s (1 : ℝ) : E) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) β (s, 0) (1, 0) : E × ℝ).1 := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((t, 0) : ℝ × ℝ)) s
      (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) s 0).hasMFDerivAt
  have h := ((hasMFDerivAt_fst (I := I) (I' := 𝓘(ℝ, ℝ)) (β (s, 0))).comp (s, 0)
    hβ.hasMFDerivAt).comp s h1
  exact congrArg (fun A : ℝ →L[ℝ] E => A 1) h.mfderiv

/-- The derivative across a band that is vertical near its core is vertical along the core. -/
theorem mfderiv_vertical_apply
    (hβ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) β (s, 0))
    (hv : ∀ t, |t| ≤ 1 → (β (s, t)).1 = (β (s, 0)).1) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) β (s, 0) (0, 1) : E × ℝ).1 = 0 := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((s, t) : ℝ × ℝ)) 0
      (ContinuousLinearMap.inr ℝ ℝ ℝ) :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) s 0).hasMFDerivAt
  have h := ((hasMFDerivAt_fst (I := I) (I' := 𝓘(ℝ, ℝ)) (β (s, 0))).comp (s, 0)
    hβ.hasMFDerivAt).comp (0 : ℝ) h1
  have hc : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun _ : ℝ => (β (s, 0)).1) (0 : ℝ) 0 :=
    hasMFDerivAt_const _ _
  have e := hc.congr_of_eventuallyEq (f₁ := fun t => (β (s, t)).1)
    (Filter.eventuallyEq_of_mem (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos)
      fun t ht => hv t (abs_le.2 ⟨ht.1, ht.2⟩))
  exact congrArg (fun A : ℝ →L[ℝ] E => A 1) (hasMFDerivAt_unique h e)

/-- The derivative of the height of a band is the vertical part of its derivative. -/
theorem fderiv_height_apply {q : ℝ × ℝ}
    (hβ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) β q) (w : ℝ × ℝ) :
    fderiv ℝ (fun p => (β p).2) q w =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) β q w : E × ℝ).2 := by
  have h := ((hasMFDerivAt_snd (I := I) (I' := 𝓘(ℝ, ℝ)) (β q)).comp q hβ.hasMFDerivAt).mfderiv
  rw [mfderiv_eq_fderiv] at h
  exact congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A w) h

/-- A vertical band with injective differential along its core has a regular core. -/
theorem mfderiv_core_ne_zero (hβ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) β (s, 0))
    (hv : ∀ t, |t| ≤ 1 → (β (s, t)).1 = (β (s, 0)).1)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) β (s, 0))) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t => (β (t, 0)).1) s (1 : ℝ) ≠ 0 := by
  intro h0
  have e1 := mfderiv_core_apply hβ
  rw [h0] at e1
  have e2 := mfderiv_vertical_apply hβ hv
  set A : ℝ × ℝ →L[ℝ] E × ℝ := mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) β (s, 0)
  have hb : (A (0, 1)).2 ≠ 0 := fun hb => by
    have h : A (0, 1) = A 0 := by rw [map_zero]; exact Prod.ext e2 hb
    simpa using congrArg Prod.snd (hinj h)
  have hz : A ((A (0, 1)).2 • ((1, 0) : ℝ × ℝ) - (A (1, 0)).2 • ((0, 1) : ℝ × ℝ)) = A 0 := by
    rw [map_sub, map_smul, map_smul, map_zero]
    refine Prod.ext ?_ ?_
    · have e1' : (A (1, 0)).1 = 0 := e1.symm
      have e2' : (A (0, 1)).1 = 0 := e2
      simp only [Prod.fst_sub, Prod.smul_fst, e1', e2', smul_zero, sub_zero, Prod.fst_zero]
    · simp [mul_comm]
  exact hb (by simpa using congrArg Prod.fst (hinj hz))

namespace FrameSign

variable [IsManifold I ∞ S] {j N : S → EuclideanSpace ℝ (Fin 3)}

/-- **The loop of frames of a vertical band.**  Over an immersed surface with a transverse field
the sign of the loop of frames of a band that is vertical near its core is that of the frames of
the velocity of the projection of the core. -/
theorem bandLoop_of_vertical
    (hτ : IsParallelization (I.prod 𝓘(ℝ, ℝ)) (thickenedParallelization I j N))
    (hN : Continuous N) (hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ β)
    (hper : ∀ s t, β (s + 1, t) = β (s, t))
    (hinj : ∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) β (s, 0)))
    (hv : ∀ s t, |t| ≤ 1 → (β (s, t)).1 = (β (s, 0)).1) :
    bandLoop (I.prod 𝓘(ℝ, ℝ)) (thickenedParallelization I j N) β = seg (fun s =>
      immersionFrame I j N
        ⟨(β (s, 0)).1, mfderiv 𝓘(ℝ, ℝ) I (fun t => (β (t, 0)).1) s (1 : ℝ)⟩) 0 1 := by
  have hd : ∀ q, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) β q :=
    fun q => hβ.mdifferentiableAt (by simp)
  let D : ℝ → ℝ × ℝ → E × ℝ := fun s w => mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) β (s, 0) w
  let n : ℝ → Fin 3 → ℝ := fun s => WithLp.ofLp (N (β (s, 0)).1)
  let u : ℝ → Fin 3 → ℝ := fun s => immersionDeriv I j (β (s, 0)).1 (D s (1, 0)).1
  let a : ℝ → ℝ := fun s => (D s (1, 0)).2
  let b : ℝ → ℝ := fun s => (D s (0, 1)).2
  have hV0 : ∀ s, (D s (0, 1)).1 = 0 := fun s => mfderiv_vertical_apply (hd _) (hv s)
  have hU : ∀ s, thickenedParallelization I j N
      ⟨β (s, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) β (s, 0) (1, 0)⟩ = u s + a s • n s :=
    fun s => rfl
  have hV : ∀ s, thickenedParallelization I j N
      ⟨β (s, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) β (s, 0) (0, 1)⟩ = b s • n s :=
    fun s => by
      show immersionDeriv I j (β (s, 0)).1 (D s (0, 1)).1 + b s • n s = _
      exact (congrArg (· + b s • n s) ((congrArg (immersionDeriv I j (β (s, 0)).1) (hV0 s)).trans
        (map_zero _))).trans (zero_add _)
  have hframe : ∀ s, bandFrame (I.prod 𝓘(ℝ, ℝ)) (thickenedParallelization I j N) β (s, 0) =
      flagFrame (u s + (1 : ℝ) • a s • n s) (b s • n s) := fun s => by
    rw [bandFrame, hU, hV, one_smul]
  -- continuity
  have hsnd : ContDiff ℝ ∞ fun p => (β p).2 := (contMDiff_snd.comp hβ).contDiff
  have hd2 : ∀ w, Continuous fun s : ℝ => fderiv ℝ (fun p => (β p).2) (s, 0) w := fun w =>
    ((hsnd.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
  have hac : Continuous a :=
    (hd2 (1, 0)).congr fun s => fderiv_height_apply (hd _) _
  have hbc : Continuous b :=
    (hd2 (0, 1)).congr fun s => fderiv_height_apply (hd _) _
  have hnc : Continuous n := (PiLp.continuous_ofLp 2 _).comp
    (hN.comp (continuous_fst.comp (hβ.continuous.comp (by fun_prop))))
  have huc : Continuous u := by
    have h1 : Continuous fun s : ℝ => thickenedParallelization I j N
        ⟨β (s, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) β (s, 0) (1, 0)⟩ :=
      hτ.continuous.comp ((continuous_mfderiv_apply hβ _).comp (by fun_prop))
    refine (h1.sub (hac.smul hnc)).congr fun s => ?_
    exact (eq_sub_of_add_eq (hU s).symm).symm
  -- independence
  have hcross : ∀ s (r : ℝ), (u s + r • a s • n s) ⨯₃ (b s • n s) = b s • (u s ⨯₃ n s) :=
    fun s r => by simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      cross_self, smul_smul]
  have hne : ∀ s, b s • (u s ⨯₃ n s) ≠ 0 := fun s => by
    rw [← hcross s 1, one_smul, ← hU, ← hV]
    exact hτ.cross_mfderiv_ne_zero (hinj s)
  have hb : ∀ s, b s ≠ 0 := fun s => (smul_ne_zero_iff.1 (hne s)).1
  have hun : ∀ s, u s ⨯₃ n s ≠ 0 := fun s => (smul_ne_zero_iff.1 (hne s)).2
  -- the homotopy
  let G : ℝ × ℝ → Frame := fun q => flagFrame (u q.1 + q.2 • a q.1 • n q.1) (b q.1 • n q.1)
  have hG : ContinuousOn G (uIcc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) 1) :=
    continuousOn_flagFrame_comp ((huc.comp continuous_fst).add (continuous_snd.smul
      ((hac.comp continuous_fst).smul (hnc.comp continuous_fst)))).continuousOn
      ((hbc.comp continuous_fst).smul (hnc.comp continuous_fst)).continuousOn fun q _ => by
      rw [hcross]
      exact hne q.1
  have key : ∀ w, (⟨β (0, 0), D 0 w⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) =
      ⟨β (1, 0), D 1 w⟩ := fun w => by
    have h := mfderiv_apply_add_one hβ hper 0 0 w
    rw [zero_add] at h
    exact h.symm
  let fh : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) → ℝ := fun ξ => (ξ.2 : E × ℝ).2
  have eu : u 0 = u 1 := congrArg
    (fun ξ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
      immersionDeriv I j ξ.1.1 (ξ.2 : E × ℝ).1) (key (1, 0))
  have en : n 0 = n 1 := congrArg
    (fun ξ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => WithLp.ofLp (N ξ.1.1)) (key (1, 0))
  have ea : a 0 = a 1 := congrArg fh (key (1, 0))
  have eb : b 0 = b 1 := congrArg fh (key (0, 1))
  have hper1 : ∀ r, G (0, r) = G (1, r) := fun r => by
    simp only [G, eu, en, ea, eb]
  have hhom := segValue_eq_of_homotopy_loop (φ := spin) (η := spider) hG fun r _ => hper1 r
  rw [bandLoop, funext hframe]
  refine (show seg (fun s => G (s, 1)) 0 1 = seg (fun s => G (s, 0)) 0 1 from hhom.symm).trans ?_
  have hG0 : ∀ s, G (s, 0) = flagFrame (u s) (b s • n s) := fun s => by simp [G]
  have himm : ∀ s, immersionFrame I j N
      ⟨(β (s, 0)).1, mfderiv 𝓘(ℝ, ℝ) I (fun t => (β (t, 0)).1) s (1 : ℝ)⟩ =
        flagFrame (u s) (n s) := fun s => by
    show flagFrame (immersionDeriv I j _ _) _ = _
    simp only [mfderiv_core_apply (hd (s, 0))]
    rfl
  rw [funext himm, funext hG0]
  rcases lt_or_gt_of_ne (hb 0) with h0 | h0
  · have hneg : ∀ s, b s < 0 := fun s => by
      by_contra hs
      obtain ⟨c, hc⟩ := intermediate_value_univ 0 s hbc ⟨h0.le, not_lt.1 hs⟩
      exact hb c hc
    have e : ∀ s, flagFrame (u s) (b s • n s) =
        rot (flagFrame (u s) (n s)) 1 2 (by decide) Real.pi := fun s => by
      have h := flagFrame_smul_add (u s) (-n s) one_pos 0 (neg_pos.2 (hneg s))
      simp only [one_smul, zero_smul, zero_add, neg_smul_neg] at h
      rw [h, flagFrame_neg_right (hun s)]
    rw [funext e]
    exact seg_mul_right_of_eq (continuousOn_flagFrame_comp huc.continuousOn hnc.continuousOn
      fun s _ => hun s) (congrArg₂ flagFrame eu en) _
  · have hpos : ∀ s, 0 < b s := fun s => by
      by_contra hs
      obtain ⟨c, hc⟩ := intermediate_value_univ s 0 hbc ⟨not_lt.1 hs, h0.le⟩
      exact hb c hc
    congr 1
    funext s
    have h := flagFrame_smul_add (u s) (n s) one_pos 0 (hpos s)
    simpa using h

end FrameSign

end Band

namespace RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] {S : Type*} [TopologicalSpace S] [T2Space S]
  {ι : S → Sbar} {p : ℍ → S} {Γ : Subgroup SL(2, ℝ)}

/-- **The generalized trace of a simple closed curve from a lift.**  It is `-2` when the lift is
closed, and otherwise the absolute trace of the element that moves the lift forward, or `2` when
this trace is smaller. -/
theorem loopValue_of_lift (hι : IsEmbedding ι) (hp : IsUniformization Γ p)
    {hpA : IsFiniteAreaUniformization p} {x : DecoratedSpace ι}
    (hx : FiniteAreaSpace.mk p hpA = x.forget) {l : C(ℝ, ℍ)} {k : ℝ → Sbar}
    (hl : ∀ s, ι (p (l s)) = k s) (hper : Function.Periodic k 1)
    (hinj : ∀ s t, k s = k t → ∃ m : ℤ, t = s + m) {M : SL(2, ℝ)} (hM : M ∈ Γ)
    (hMl : M • l 0 = l 1) :
    (l 1 = l 0 → loopValue x k = -2) ∧
      (l 1 ≠ l 0 → loopValue x k = ((max 2 |M 0 0 + M 1 1| : ℝ) : ℂ)) := by
  have hγper : Function.Periodic (fun s => p (l s)) 1 := fun s =>
    hι.injective (by rw [hl, hl, hper])
  have hshift : ∀ s, l (s + 1) = M • l s := congrFun
    ((isCoveringMap_of_orbits Γ p hp.2.1 hp.2.2.1 hp.2.2.2).eq_of_comp_eq
      (g₁ := fun s => l (s + 1)) (g₂ := fun s => M • l s) (by fun_prop)
      ((continuous_const_smul M).comp l.continuous)
      (funext fun s => by
        simp only [Function.comp_apply]
        rw [hp.apply_smul hM]
        exact hγper s) 0 (by simp [hMl]))
  constructor
  · intro hcl
    have hlper : Function.Periodic l 1 := fun s => by
      rw [hshift]
      exact hp.smul_eq_of_fix hM (hMl.trans hcl) _
    obtain ⟨d, hd, hdS⟩ := hp.exists_disc_of_periodic_lift hlper fun s t e =>
      hinj s t (by rw [← hl, ← hl, e])
    rw [loopValue, if_pos]
    refine ⟨⟨ι ∘ d, hι.continuous.comp d.continuous⟩, hι.comp hd, ?_, ?_⟩
    · show (ι ∘ d) '' _ = _
      rw [image_comp, hdS, ← range_comp]
      exact congrArg range (funext hl)
    · rintro _ ⟨z, -, rfl⟩
      exact mem_range_self _
  · intro hne
    rw [loopValue, if_neg]
    · have hlift : Continuous hγper.lift := by
        rw [isQuotientMap_quotient_mk'.continuous_iff]
        exact hp.2.1.continuous.comp l.continuous
      let c : C(Circle, S) := ⟨fun u => hγper.lift
        ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm u),
          hlift.comp (Homeomorph.continuous _)⟩
      have hc : ∀ s : ℝ, p (l s) = c (Circle.exp (2 * Real.pi * s)) := fun s => by
        have e : (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
            (Circle.exp (2 * Real.pi * s)) = (s : AddCircle (1 : ℝ)) := by
          rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply,
            AddCircle.toCircle_apply_mk, div_one]
        exact (congrArg hγper.lift e).symm
      have hex : ∃ c' : C(Circle, S), ∀ s, ι (c' (Circle.exp (2 * Real.pi * s))) = k s :=
        ⟨c, fun s => by rw [← hc, hl]⟩
      rw [dif_pos hex, two_cosh_lengthFunction hp hx
        (fun s => hι.injective ((hl s).trans (hex.choose_spec s).symm)) hM hMl]
    · rintro ⟨d, hd, hdS, hdI⟩
      have hmem : ∀ z, ∃ y, ι y = d z := fun z => by
        rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with h | h
        · exact hdI ⟨z, h, rfl⟩
        · obtain ⟨s, hs⟩ : d z ∈ range k := hdS ▸ mem_image_of_mem _ h
          exact ⟨p (l s), (hl s).trans hs⟩
      choose d' hd' using hmem
      have hd'c : Continuous d' :=
        hι.continuous_iff.2 (d.continuous.congr fun z => (hd' z).symm)
      have hd'e : IsEmbedding d' := .of_comp hd'c hι.continuous (by
        rw [show ι ∘ d' = d from funext hd']
        exact hd)
      have hr : range (fun s => p (l s)) ⊆ range d' := by
        rintro _ ⟨s, rfl⟩
        obtain ⟨z, -, hz⟩ : k s ∈ d '' {z | ‖(z : ℂ)‖ = 1} := hdS ▸ mem_range_self s
        exact ⟨z, hι.injective (by rw [hd', hz, hl])⟩
      refine hne ?_
      simpa using (hp.periodic_lift_of_disc (hp.2.1.continuous.comp l.continuous) hγper
        (d := ⟨d', hd'c⟩) hd'e hr fun _ => rfl) 0

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
  {j N : Sbar → EuclideanSpace ℝ (Fin 3)}

/-- **The value of a crossingless knot.**  At a point of decorated Teichmüller space over the
uniformisation of a spin group, the value of a knot of a crossingless link is the generalized
trace of its projection. -/
theorem knotValue_eq_loopValue (hΓ : IsSpinGroup ι j N p Γ) (hι : IsEmbedding ι)
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
    (hN : Continuous N) {hpA : IsFiniteAreaUniformization p} {x : DecoratedSpace ι}
    (hx : FiniteAreaSpace.mk p hpA = x.forget) {L : Link (range ι)ᶜ} {n m : ℕ}
    {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
    (hL : L.IsCrossingless c a) (i : Fin n) :
    knotValue ι j N p Γ (c i) = loopValue x fun s => (c i (s, 0)).1 := by
  obtain ⟨⟨⟨hs, hper, himm, heq, -⟩, hV, -⟩, -, hv, -, hproj⟩ := hL
  set k : ℝ → Sbar := fun s => (c i (s, 0)).1 with hk
  have hkper : Function.Periodic k 1 := fun s => congrArg Prod.fst (hper i s 0)
  have hkS : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ k :=
    contMDiff_fst.comp ((hs i).comp (contDiff_id.prodMk contDiff_const).contMDiff)
  have hcore : ∀ s, c i (s, 0) ∈ bandSet c := fun s => ⟨i, s, 0, by simp, rfl⟩
  have hmem : ∀ s, ∃ y, ι y = k s := fun s => notMem_compl_iff.1 (hV _ (hcore s))
  choose γ hγ using hmem
  have hinj : ∀ s t, k s = k t → ∃ q : ℤ, t = s + q := fun s t e =>
    (heq i i s 0 t 0 (by simp) (by simp)
      (hproj _ (Or.inl (mem_iUnion.2 ⟨i, s, rfl⟩)) _ (Or.inl (mem_iUnion.2 ⟨i, t, rfl⟩)) e
        (hV _ (hcore s)))).2.2
  have hreg : ∀ s, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) k s (1 : ℝ) ≠ 0 := fun s =>
    mfderiv_core_ne_zero ((hs i).mdifferentiableAt (by simp)) (hv i s) (himm i s 0 (by simp))
  -- a lift and its element
  have hu := hΓ.isUniformization
  obtain ⟨u₀, hu₀⟩ := hu.2.1.surjective (γ 0)
  obtain ⟨l, ⟨-, hl⟩, -⟩ :=
    (isCoveringMap_of_orbits Γ p hu.2.1 hu.2.2.1 hu.2.2.2).existsUnique_continuousMap_lifts
      ⟨γ, hι.continuous_iff.2 (hkS.continuous.congr fun s => (hγ s).symm)⟩ 0 u₀ hu₀
  have hlk : ∀ s, ι (p (l s)) = k s := fun s => (congrArg ι (congrFun hl s)).trans (hγ s)
  obtain ⟨M, hM, hMl⟩ := (hu.2.2.2 (l 0) (l 1)).1
    (hι.injective (by rw [hlk, hlk]; simpa using (hkper 0).symm))
  obtain ⟨h1, h2⟩ := loopValue_of_lift hι hu hx hlk hkper hinj hM hMl
  rw [knotValue_eq hΓ hι.injective hlk hM hMl,
    bandLoop_of_vertical hτ hN (hs i) (hper i) (fun s => himm i s 0 (by simp)) (hv i)]
  rcases hΓ.simple_loop k hkS hreg hkper hinj l M hlk hM hMl with ⟨hcl, hσ⟩ | ⟨hne, hσ⟩
  · have hM1 : M = 1 := hΓ.eq_of_smul_eq hM Γ.one_mem (z := l 0) (by rw [hMl, hcl, one_smul])
    rw [h1 hcl, hσ, hM1]
    norm_num
  · rw [h2 hne]
    revert hσ
    generalize seg (fun s => immersionFrame (𝓡 2) j N
      ⟨k s, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) k s (1 : ℝ)⟩) 0 1 = σ
    intro hσ
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simp only [Units.val_one, Int.cast_one, one_mul] at hσ ⊢
      rw [max_eq_right (hσ.trans (le_abs_self _)), abs_of_nonneg (le_trans zero_le_two hσ)]
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hσ ⊢
      rw [max_eq_right (hσ.trans (neg_le_abs _)), abs_of_nonpos (by linarith),
        Complex.ofReal_neg]

end RogerYang.Classical

end Skein
